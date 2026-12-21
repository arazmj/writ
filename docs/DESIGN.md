# Writ: design

This document explains why Writ looks the way it does: the problem, the
decisions and their reasons, how a build works, what the two derivation
engines do, and what you have to trust. The syntax and the built-in functions
are in [LANGUAGE.md](LANGUAGE.md).

## 1. The problem

AI agents now write and rewrite code faster than people can read it. The
usual answer is to review harder. That does not scale, because the thing
under review is the wrong thing.

A change made by an agent arrives as a diff of implementation. To judge it, a
reviewer has to reconstruct what the code is *supposed* to do, then decide
whether the new code does that. Four properties of ordinary languages make
this expensive:

1. **Implementation dominates.** Most changed lines say how. What the change
   means is implied, and has to be inferred by the reader.
2. **Checks live elsewhere.** Tests sit in other files and can be edited,
   weakened or deleted in the same change. A reviewer has to notice.
3. **Capabilities are invisible.** Any function body can start reading files
   or talking to the network. Nothing in a signature says so.
4. **Regeneration is not a build step.** Asking a model again gives different
   code, so generated code has to be committed, and then reviewed as code.

## 2. The idea

Every language draws a line between what people own and what the machine
produces. With a compiler the line sits at machine code: nobody reviews the
assembly, because the compiler is deterministic and its output can be trusted.

Writ moves that line up by one level. People (and agents, under review) own
the **specification** of each function: its types, its intent, and its
checks. The machine produces the **body**. For that to be acceptable the way
not reading assembly is acceptable, deriving a body must have the properties
of compiling:

- **deterministic**: the same input gives the same program, every time;
- **cheap**: it must cost little enough to run on every change;
- **dependable**: a wrong result must not get through.

A search procedure or a language model cannot be trusted the way a compiler
is. Writ therefore replaces trust with checking: *nothing derived is trusted*.
Every body, whatever produced it and however long ago, is type-checked and
verified against the spec on every build.

## 3. Decisions

### 3.1 The spec is the source

A function is a signature followed by clauses:

```writ
fn total(order: Order) -> Int
  calls subtotal, discount
  intent "The subtotal less the coupon's discount, but never below 0."
  ensures result >= 0
  example total(Order([Item("pen", 300, 2)], Flat(1000))) == 0
```

A body in braces is optional. Without one the function is *derived*. With one
it is *written*, and held to the same clauses. The clauses are not comments
and not a separate test file: they are part of the declaration, they are
checked on every build, and removing one is a change to the function that
`writ diff` reports.

### 3.2 Checks bind; intent guides

`example`, `requires`, `ensures` and `law` are code. They are the
specification, and a body that passes them is by definition acceptable.

`intent` is prose. It tells the reader what the function is for, it gives the
search engine words and constants to work with, and it is what the model
engine reads. It is never evidence that a body is right.

This split is deliberate. Natural language is where intent is easiest to
state and hardest to check; executable checks are the reverse. A language
that derived code from prose alone would be back to trusting the generator.

### 3.3 Derived code is pure and confined

A derived body:

- cannot perform an effect. The compiler refuses to derive a function that
  declares `uses`;
- can call only built-in functions, itself, and the functions named in its
  `calls` clause.

There are three reasons. A wrong derivation can compute a wrong value and do
nothing else. Candidates can be run freely at compile time, thousands of
them, because running them cannot touch anything. And two versions of a pure
function can be compared by running both on the same inputs, which is what
makes a behavioural diff possible.

For the same reason a function that takes or returns a function has to be
written: functions cannot be generated as test inputs or compared as
results, so a derived body for it could not be checked.

`calls` is also how a person steers a derivation: it names the vocabulary the
body should be written in, and it shows the reader the function's place in
the program without reading a body.

### 3.4 Effects are part of the signature

`uses io`, `uses fs`, `uses clock`, `uses random`. A function must declare
exactly the effects it performs, directly or through what it calls. Declaring
too many is an error as well, so the declaration can be read as a fact.
Effects are not allowed inside lambdas, clauses or laws.

### 3.5 A build is a function of the source and the lock

Derived bodies are pinned in `<file>.lock`, each next to a fingerprint of
the spec it was derived from. A build with a current lock derives nothing: it
reads the bodies, checks them again and uses them. A body is derived only
when no pinned body matches the function's spec, and only when the build is
allowed to (`writ build`, not `writ check`).

The lock is to derivation what `Cargo.lock` is to dependency resolution: the
expensive, possibly non-reproducible decision is made once, written down and
committed, and every later build replays it.

The project holds itself to this. On every push, CI builds and tests on
Linux, Windows and macOS, reproduces the lock of every example on each, and
then derives those locks again from nothing. A lock file that differs by one
byte from the committed one fails the build.

### 3.6 An underdetermined spec is an error

If two bodies of about the same size both pass every check and behave
differently on some input, the spec does not say which is meant. Picking one
silently would be guessing, so the build stops and prints both bodies, an
input on which they differ, and two `example` lines to choose from. `--loose`
turns this into a warning; `--llm` lets the model choose by the intent.

The compiler looks for the second body in two places. The search engine
continues one cost level past the body it found. And every derived body is
compared with its *neighbours*: the same body with one number moved by one,
or one comparison turned strict or lax. A neighbour that passes every check
means the spec does not say where a line is drawn. That is the most common
gap in a spec written from examples, and the cheapest to close.

Either way, a second body counts only if it passes full verification and
then, run side by side with the first on generated inputs, returns a
different result for one of them. That input is the one the error shows.

### 3.7 A small, canonical language

Writ has no mutation, no loops in pure code, no null, no exceptions, no
implicit conversions, no overloading by users, and one way to write most
things. Integers are 64-bit and checked. Floats are always finite. Text is
handled by character. Dictionaries iterate in key order. Values of a type
have one order, used wherever something is sorted or looked up.

This is not minimalism for its own sake. Each of these removes a source of
nondeterminism, shrinks the space the search engine has to explore, or makes
two bodies that mean the same thing more likely to look the same. And a
derived body is something a person may still have to read, in `writ show` or
in a diff, so the language it is written in should have no dark corners.

### 3.8 Everything is shown by example

A person checks a claim fastest on a concrete case. So every message Writ
produces is concrete: a failing example shows the value that came out; a
broken `ensures` or law shows the input; an ambiguous spec shows the input
that separates the two candidates; a new body comes with what it returns on
inputs *unlike* the examples; a behavioural change shows inputs, old results
and new results.

### 3.9 Files share names, and imports say what is used

A program is a root file and every file it imports from. An import lists
names: `import total, Order from "shop.writ"`. Three rules follow from what
the language is for.

*The import line is the interface.* A file may name only what it declares
and what it imports, and may import only what it names. So the top of a file
states its dependencies exactly, and a new one is a changed line in a
review. A derived body is not held to this: it is confined already, to the
built-ins and to the functions its header lists.

*Names are shared, not qualified.* The files of one program cannot declare
the same function or type twice. That is a real restriction, and it buys
three things: a name in a spec, a lock file, a diff or an error means one
thing; moving a function to another file changes nothing it means; and no
renaming syntax is needed. An import controls what a file sees, never what a
thing is called.

*A file means the same in every program.* Each file has its own lock file,
and it would be useless if building `app.writ` and building `shop.writ`
disagreed about what belongs in `shop.writ.lock`. So nothing a function's
fingerprint or its derivation depends on may come from the importing side.
The one place where it could is laws. A law is part of the spec of the
functions it mentions, and steers their derivation, only when it stands in
their own file. A law elsewhere is verified as a property of the program,
and fails the build if it does not hold, but it cannot change what an
imported function is. For the same reason a lock file speaks only for the
functions its own file declares: an entry for any other function, left over
from before that function moved, is ignored and dropped. CI holds the
examples to this: the lock of `clock.writ` has to come out the same, byte
for byte, when `trip.writ` is built and when `clock.writ` is.

### 3.10 A type parameter says what a body cannot do

`fn first_or<T>(xs: List<T>, default: T) -> T` promises more than its
examples do. Inside it nothing is known about a `T`, so a body can hand
values of it on, compare them, and pass them to the built-ins that take any
type. It cannot make one up, add to one or take a field of one. For a
reviewer this is a guarantee read off the signature. For the engines it is
a smaller space: the search never builds a body that treats a `T` as a
number, and one that a model writes fails the type checker before a single
example runs.

Type parameters carry no constraints, which keeps the rule short and leaves
two gaps. Generic code is tested with `Int` in the place of its parameters,
and a body can tell an `Int` from a value of another type after all,
through built-ins such as `to_text` that take any type. One that reads the
text of its argument as a number is right for `Int` and wrong for `Text`,
and no check notices. And where `T` stands for a function type, `==` on a
`T` compares functions by identity, which the checker refuses when it is
written out between two functions.

## 4. How a build works

```text
          shop.writ                      shop.writ.lock
              │                                │
        parse, type-check,                     │
        effect-check                           │
              │                                │
              ▼                                ▼
   for each derived function, in dependency order:
              │
              ├─ spec fingerprint matches a pinned body ──► check it again ──► use it
              │                                                  │ fails
              │                                                  ▼
              └─ no pinned body for this spec ──► (frozen? error)
                                                      │
                                    ┌─────────────────┴───────────────┐
                                    ▼                                 ▼
                              search engine  ──none found──►  model engine (--llm)
                                    │                                 │
                                    └────────► candidate body ◄───────┘
                                                      │
                             type-check as pure, confined code
                             every example · contract on generated inputs · laws
                                                      │
                                   pass: pin it          fail: next candidate,
                                                         with the counterexample
              │
              ▼
   verify written functions and every law ──► report ──► write the lock
```

**Fingerprints.** For each derived function the compiler renders two
canonical texts and hashes them (SHA-256, first 20 hex digits):

- the *ask* is the question put to an engine: the signature with aliases
  expanded, the intent, the signatures and intents of the `calls` helpers,
  and the definitions of every type involved;
- the *spec* is the ask plus everything an answer is checked against:
  `requires`, `ensures`, `example`, each law in its file that mentions the
  function, the types those involve, and what the checks stand on, which is
  the source of every other function they can reach, in any file of the
  program, and of the laws that shape the derived ones among those.

Comments, blank lines and layout are not part of either. Everything in a
fingerprint comes from the source, never from the lock, so it does not depend
on the order in which things were built.

A pinned body is used while the spec is unchanged. When the spec changed but
the ask did not, a model-derived body is tried first and kept if it still
passes, so tightening a spec that the body already meets, or editing a helper
in a way that does not break it, costs no request. Search-derived bodies are
derived again in that case, because that is free and keeps them reproducible.

**Order.** Derived functions are processed so that the functions a body may
call already have bodies. Laws are checks on every function they mention: a
candidate for `f` must satisfy each law about `f`. A law can be run only once
every function it reaches has a body, so derivation goes in rounds. While a
law about `f` is still waiting for another function, `f` is put off to the
next round, together with whatever depends on it, even if its other checks
have settled on a body: the law may be the check that turns that body down.

A law that ties two functions to each other would keep both waiting. When a
round gets nowhere, the functions that their other checks settle go ahead
without the law, and the others are then held to it. If that gets nowhere
either, the functions go ahead in order on the checks there are. The order
is that of declaration within a file. Between files it is fixed by what the
files declare, not by which of them the build started from, so a program
derives the same bodies from any of its files.

**Failure.** A failed build still writes the lock: the entries that passed
their checks in this build, and the pins it had for the rest. Progress, and
model answers that were paid for, are not lost. This is safe for one reason
only: a lock entry is never taken on trust. It is checked again by the next
build, and a build succeeds only when every function and every law has
passed.

**Frozen builds.** `writ check` derives nothing. A function without a current
pinned body is an error. This is what CI runs. `writ check --reproduce` then
builds a second time in memory, from the source and the model-derived pins
alone, and fails unless the search engine arrives at exactly the bodies the
lock credits it with. `writ build --fresh` does the same and keeps the
result: it is how to bring a lock back in line.

## 5. Verification

A body, written or derived, is accepted when all of the following hold.

1. It type-checks. For a derived body that includes purity and confinement.
2. Every `example` evaluates to `true`.
3. On each input that satisfies `requires`, the function returns without a
   fault and every `ensures` holds. The inputs are all there are when that
   is at most 10,000, and up to 200 generated ones otherwise (`--exhaustive`
   and `--cases` change the two numbers).
4. Each law that mentions the function holds on its inputs, chosen the same
   way.

A *fault* is anything that stops evaluation: division by zero, integer
overflow, an index out of range, a broken `requires` of a function it calls,
running out of fuel (1,000,000 steps per input) or nesting calls deeper than
10,000. A function therefore has to work on its whole declared domain. If it
calls a helper with a `requires`, it must establish that condition, usually by
stating its own.

Fuel is what makes it safe to run candidate bodies at compile time. Every
evaluation step costs a unit, and so does everything a built-in function does
in proportion to the size of a value: building it, comparing it, sorting it,
rendering it. A body that would run forever, or build something enormous,
is a failed candidate after a few milliseconds.

A contract that no generated input exercised is not passed in silence. If no
generated input satisfies a function's `requires`, or its inputs cannot be
generated at all because one of them is a function, the report says that the
contract rests on the examples alone. A derived function in that position
with no example is an error: any body would pass.

**Every input, where there are few.** A function over an enum has as many
inputs as the enum has values, and a function with
`requires n >= 1 && n <= 3999` has 3,999. When the parameter types are
finite (`Bool`, enums and records of finite things, `Option`, `Result` and
`Pair` of them) or are numbers that `requires` visibly confines to a range,
and no more than 10,000 combinations result, the compiler does not sample:
it runs them all, in order. The report then says `checked on all 3,999
inputs it accepts`, and for those inputs the contract is not tested but
proved, by exhaustion. Laws take `requires` clauses for the same reason: a
law about numbers from 1 to 100 can be checked on every pair of them.

**Generated inputs** are deterministic. The generator is seeded by the name
of the function or law, so the same declaration is always tested on the same
inputs. Sizes grow from empty to a dozen elements. Integers are mostly small,
both signs, with occasional large ones. Literals that appear in the
function's own clauses, and their neighbours, are mixed in, because the
interesting inputs of a function that mentions `100` are near 100. Values of
declared types are built from their constructors. For a function with type
parameters, each parameter is taken to be `Int`.

Beyond those small domains, verification is testing, not proof. It is good
at rejecting wrong bodies and it cannot certify a right one. The design
accepts that, for two reasons. It keeps the cost of a spec at "write a few
examples and a property", which is what makes the language usable. And the
alternative on offer is not proof; it is unread code.

## 6. The search engine

`search/2` is an enumerative program synthesizer. It needs no model, no
network and no training data, and it is the engine that makes the common case
free and reproducible.

**Enumeration by cost.** Terms are built bottom-up in order of an integer
cost: parameters first, then everything that can be made from them with one
operation, and so on. Every term is typed, so only well-typed programs are
ever constructed. A type parameter of the function is a type of its own
here: its values can go to the built-ins that take any type, and two of
them can be compared with `==`.

**Worlds.** The engine evaluates each term on a fixed list of inputs: the
arguments of every `example` that is a call of the function, alone or
compared with a value, plus a few generated inputs. Two terms that produce the same values on all worlds are
*observationally equivalent*, and only the cheaper one is kept. This is what
keeps the search small: `x + x` and `x * 2` occupy one slot. A term that
produces the expected value on every example world is a candidate.

**A prior made of prices.** Parameters cost 1. So do the helpers named in
`calls`, record fields, and the constants the spec itself mentions: numbers
and quoted phrases in the intent, literals in `requires` and `ensures`, and
the pieces of example outputs that no input supplies (for
`greet("Ada") == "Hello, Ada!"`, the texts `"Hello, "` and `"!"`). Operators
and built-in functions cost 2 to 4. An operation is one cheaper when the
intent contains one of its cue words: `sum` listens for "sum" and "total",
`max` for "least" and "largest", `count` for "many". The prior does not
decide what is correct. It decides what is tried first, and so which of
several correct bodies is found.

**Lambdas.** For each list-valued term the engine opens a nested search for
functions of its element, evaluated on the elements that occur in the worlds.
The results feed `map`, `filter`, `count`, `any`, `all`, `find` and `sort_by`.

**Conditionals.** Each term remembers which example worlds it gets right.
When no single term fits them all, the engine looks for a condition and two
terms that cover the worlds between them, and offers
`if cond { a } else { b }`.

**Case analysis.** When a parameter is an enum or an `Option`, the engine can
split on it: each case is solved as its own small problem with the
constructor's fields in scope, and the solutions are assembled into a
`match`. A case with no example is not guessed.

**Recursion.** A body may call the function it belongs to. The engine cannot
run such a call, because there is no body yet, so it reads the result off
the examples: with `fact(3) == 6` among them, `fact(n - 1)` is 6 where `n` is
4. Three rules keep this honest and useful.

- The call must be on arguments that are *smaller* than the function's own,
  by a fixed measure: the magnitude of a number, the length of a text or a
  list, the number of parts of a value. A call that does not get smaller
  would never end, so it has no value.
- Where no example gives the result, the engine works with a stand-in: an
  arbitrary value, always the same for the same arguments. It is never taken
  for the truth, and a term that rests on one cannot account for an example.
  It only keeps apart two bodies that use the result differently, so that
  both survive to be compared by running them.
- A body that calls itself needs a way out. An `if` with a small base case
  and its test therefore comes with the call at no extra cost, provided the
  call leads to further calls on some example. One that always lands in the
  base case is a roundabout way of writing the base case, and gets no such
  favour.

The consequence for the author: the examples of a function that should call
itself must build on one another. `fact(4)` is of use only next to `fact(3)`,
and the size of a tree only next to the sizes of its two sides. When a part
is missing, the error names it. `examples/recursion.writ` has factorial,
Fibonacci, and the size and depth of a tree, all found this way.

**Things it refuses to offer.** A body must use every parameter, and every
record field that the intent names. Terms made only of constants are not
built. These rules remove most bodies that fit the examples by accident.

**Counterexamples.** A candidate that fits the examples goes to full
verification. If a generated input breaks an `ensures` or a law, that input
becomes a new world and the search starts again, now unable to produce that
body.

**Ambiguity.** After a body is accepted, the engine searches one cost level
further for a second body that passes the same verification and differs from
the first on some world. Then the accepted body's neighbours are tried
against the full verification (section 3.6). If either turns up a body that
passes and behaves differently, the spec is underdetermined.

**Bounded in work, not time.** The budget is a number of candidate
evaluations (400,000 by default), never a duration. A slow machine takes
longer and arrives at the same body. Nothing in the engine depends on the
clock, on hash order, or on memory addresses.

**How far it reaches.** Small bodies: arithmetic and comparisons, list
pipelines, text assembly, record construction and update, `match` over
variants, and recursion over numbers and over types that contain themselves.
The five derived functions of `examples/shop.writ` take 21,178 candidates and
0.07 seconds in total; the four of `examples/recursion.writ`, 293,303
candidates and 0.6 seconds, most of it for the two calls of Fibonacci.
Functions that need an accumulator, or more than about ten operations, are
out of its reach, by design: past that size, examples no longer pin a
program down and enumeration no longer finds it.

## 7. The model engine

With `--llm`, a function that the search engine could not derive is put to a
language model.

**What is sent.** A fixed system prompt (a description of the language and
the list of pure built-ins, about 2,200 tokens) and a short request: the
types involved, the signatures and intents of the helpers, the function's
signature and clauses, and the laws about it. Nothing else from the file is
sent. `writ prompt <file> <fn>` prints the exact text.

**What comes back** is treated as untrusted input. The body is taken from the
first code block, parsed, type-checked as pure and confined code, and
verified exactly as a searched candidate is. If it fails, the compiler's own
error message is sent back and the model tries again, three attempts in total
by default.

`examples/gcd.writ` records such an exchange. Its spec says
`requires a > 0 && b > 0`. The model first answered with the textbook
`if b == 0 { a } else { gcd(b, a % b) }`. The compiler replied that
`gcd(12, 18)` cannot be evaluated because `gcd` is called outside its
contract: the recursion reaches `gcd(6, 0)`. The second answer,
`if a % b == 0 { b } else { gcd(b, a % b) }`, passed. Two requests, about
4,700 tokens in and 27 out.

A model reads the intent, so where the checks leave a choice its choice
stands. The reader is still told. If a neighbour of the model's body passes
every check, the report names the change, the input on which the two differ,
and the `example` lines that would settle it.

**Determinism.** Requests to an endpoint carry `temperature: 0` and a fixed
`seed`, which is the best a hosted model offers and is not a guarantee. Writ does not rely
on it. The guarantee comes from the lock: the model is asked once per spec,
its verified answer is pinned, and from then on every build on every machine
uses that answer without a request. A model engine is also never asked during
`writ check`.

**Cost.** One request per attempt for a function whose spec has no pinned
body: about 2,400 tokens in and at most a few hundred out, estimated at four
characters per token. In the session that produced `examples/text.writ.lock`,
a first version of the prompt lost `roman` to a syntax slip. With the prompt
corrected, `claude-haiku-4.5` derived `slug`, `roman`, `word_count` and
`is_palindrome`, each on its first attempt. After that the cost is zero until
a spec changes, and a change to one function's spec re-derives that function
only.

**What a hostile or confused model can do.** It can return a pure function
that passes every check and is still not what you meant. That is the whole
attack surface, and it is the same exposure as a weak spec with the search
engine. It cannot add an effect, call a function outside `calls`, read the
environment, or change any other function.

**A lesson from building it.** `is_palindrome` in `examples/text.writ` first
had six examples and an `ensures`. The search engine found a short body that
passed all of them and was not a palindrome test. The fix was not a cleverer engine.
It was one more line of specification, the law
`is_palindrome(c + text + reverse(c)) == is_palindrome(text)`, after which no
shortcut survives and the model's body was accepted. Writ pushes effort
toward stating properties, which is where a reviewer's attention belongs.

## 8. The semantic diff

`writ diff old new` builds both versions and compares them as programs.

- Declarations are matched by name and classified as added, removed, changed
  or unchanged. Layout and comments are invisible. A type alias that now
  stands for another type is a change.
- For a changed function it shows the clauses that were added and removed,
  the old and new intent, and the old and new body (derived bodies included,
  since the lock is part of the comparison).
- Three kinds of change are raised to the top as risks:
  **capability** (a function gains an effect), **weaker spec** (a check was
  removed, or a function now rejects inputs it used to accept, whether its
  own `requires` changed or something that `requires` calls did), and
  **behaviour** (results differ).
- Behaviour is measured, not inferred. Every pure function whose types are
  the same in both versions is run in both on the same generated inputs, and
  differing results are shown with their inputs. This includes functions
  whose source did not change but which call something that did; they are
  listed as *affected*. When both versions have few enough inputs to try
  them all, they are, and `identical on all 101 inputs` then says that the
  two versions are the same function.

`--fail-on capability,weaker,behaviour` turns any of the three into a failing
exit status, so a repository can require a human decision for exactly the
changes that deserve one.

## 9. What you have to trust

| You do not have to trust | Because |
| --- | --- |
| The search engine | Its output is type-checked and verified like any other body, and can be reproduced. |
| The language model | The same, and it is confined to pure code. |
| The lock file | Every pinned body is checked again on every build. An edited lock cannot introduce a body that breaks the spec or leaves its sandbox. |
| The author of a change | The diff reports removed checks, new capabilities and changed behaviour whatever the change description says. |

| You do have to trust | Notes |
| --- | --- |
| The loader, the parser, the type checker, the interpreter and the verifier | Under 8,000 lines with their tests. This is the trusted core. |
| Your spec | A body is exactly as right as the checks force it to be. |
| Sampling | Except where every input is tried, contracts and laws are checked on generated inputs, not proved. |

## 10. Other designs that were considered

**Ask a model on every build, at temperature 0.** Not deterministic across
model versions or hardware, costs a request per function per build, and makes
builds fail when a service is down. Pinning keeps the benefit and removes all
three.

**Ship a small model inside the compiler.** Weights are large, inference is
not bit-for-bit reproducible across machines, and a small local model is
weaker than a search that is exact for small programs. The search engine does
that job with no weights at all.

**Have a model summarize diffs.** A summary is one more thing to trust. A
semantic diff is computed from the two programs and cannot be talked into
anything.

**Full formal verification.** A proof is stronger than a test. It also asks
for specifications and proof hints that few teams will write, and it turns
"the model could not prove it" into a new kind of build failure. Writ's
checks are a subset of what a verifier would accept, so this stays open as a
later, stricter mode.

**A library or macro in an existing language.** Purity, effects and
confinement cannot be enforced from inside a language that does not have
them, and a diff cannot be semantic without owning the semantics.

## 11. Related work

Writ combines existing ideas more than it invents new ones.

- **Synthesis from examples and types.** Bottom-up enumeration with
  observational equivalence comes from TRANSIT (Udupa et al., 2013) and
  Escher (Albarghouthi et al., 2013). Building conditionals by covering
  examples follows EUSolver (Alur et al., 2017). Type-directed synthesis of
  functional programs was developed in Myth (Osera and Zdancewic, 2015), λ²
  (Feser et al., 2015) and Synquid (Polikarpova et al., 2016). FlashFill
  (Gulwani, 2011) showed that examples can be a practical interface. Guiding
  enumeration with a learned or hand-made prior appears in DeepCoder (Balog
  et al., 2017) and Probe (Barke et al., 2020).
- **Contracts and properties.** `requires` and `ensures` are design by
  contract as in Eiffel. Laws checked on generated inputs are property-based
  testing as in QuickCheck (Claessen and Hughes, 2000). Dafny shows what the
  same clauses look like when they are proved. Trying the neighbours of a
  body against its spec is mutation testing (DeMillo, Lipton and Sayward,
  1978), pointed at the spec instead of at a test suite.
- **Effects in types.** Languages such as Koka track effects far more
  precisely. Writ keeps four coarse ones because their purpose here is
  review.
- **Pinning.** Lock files as in Cargo and Nix: resolve once, record, replay.

What is specific to Writ is the combination: the specification is the unit
of source, derivation is a compiler phase with a cache that is verified
rather than trusted, and the diff is defined on meaning.

## 12. Limits, and what comes next

- **Modules.** The files of a program share one set of names. There are no
  namespaces and no packages, so two libraries that both declare `total`
  cannot be used in one program. A file with a `main` cannot be imported
  from.
- **Types.** A type parameter cannot be constrained. A function cannot ask
  for a `T` that is a number or that has a certain field, so there is no
  generic `sum`. For the same reason nothing stops a type parameter from
  standing for a function type in code that compares its values. Laws are
  stated for one type, and generic code is tested at `Int` only. There are
  no invariants on types; today an invariant is a predicate function used
  in `requires`.
- **Execution.** A tree-walking interpreter with a call depth limit and no
  tail-call elimination. A value nested millions of levels deep can exhaust
  its stack. A back end that emits Rust or JavaScript from the checked
  program is straightforward, since bodies are small pure expressions.
- **Stronger evidence.** Small domains are checked exhaustively. An SMT back
  end for contracts over unbounded numbers would turn more sampled checks
  into proofs without changing the language. Bounds are read off `requires`
  only for parameters that are numbers, not for numbers inside records.
- **Search.** Accumulators would extend its reach. So would working out
  what a body that calls itself returns on smaller inputs, instead of having
  to be shown. `--budget` and `--cases` change what the search sees, so a
  project should fix them once. A helper that has type parameters is used
  only at types that occur in the signature of the function being derived.
  Ambiguity is detected among bodies the engine can see: one cost level
  further, and one step away. A different body that is neither is not
  noticed.
- **Models.** A pinned model answer is not reproducible from nothing. If its
  lock entry is deleted, a new request may return a different body, which
  will be verified like the first.
- **Diff.** Behavioural comparison is sampling. It shows differences that
  exist; it cannot show that none do.
