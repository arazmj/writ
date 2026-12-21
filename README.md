# Writ

[![CI](https://github.com/arazmj/writ/actions/workflows/ci.yml/badge.svg)](https://github.com/arazmj/writ/actions/workflows/ci.yml)

**The reviewable spec is the source. The compiler derives the rest.**

Writ is a small programming language for a world where AI agents change code
faster than people can read it. In Writ you (or the agent) write *what* a
function must do: its types, its intent and its checks. The compiler works out
*how*, checks the result against everything you wrote, and pins it. A review
reads the part that carries meaning, and `writ diff` reports what a change
means instead of which lines moved.

```writ
type Item = { name: Text, price: Int, qty: Int }
type Coupon = Percent(off: Int) | Flat(off: Int) | NoCoupon
type Order = { items: List<Item>, coupon: Coupon }

fn total(order: Order) -> Int
  calls subtotal, discount
  intent "The subtotal less the coupon's discount, but never below 0."
  ensures result >= 0
  example total(Order([Item("pen", 300, 2)], NoCoupon)) == 600
  example total(Order([Item("pen", 300, 2)], Percent(10))) == 540
  example total(Order([Item("pen", 300, 2)], Flat(1000))) == 0
```

That function has no body, and it is complete. `writ build` derives

```writ
max(subtotal(order) - discount(order.coupon, subtotal(order)), 0)
```

checks it against the three examples, checks `ensures` on generated inputs,
checks every `law` that mentions `total`, and writes the body to a lock file
so that the next build does not have to find it again.

## Why a new language

Reading an agent's change today means reading implementation and guessing
intent. Four things make that hard, and Writ takes a position on each.

| What goes wrong today | What Writ does |
| --- | --- |
| The diff is mostly *how*; the *what* is implied. | The spec is the source. Bodies are derived, so a diff is a diff of intent, contracts and examples. |
| Tests live elsewhere and can be weakened quietly. | Checks sit on the function they constrain. Removing one is reported as `weaker spec`. |
| A body can start touching files or the network. | Effects are in the signature (`uses fs`). Gaining one is reported as `capability`. Derived code is always pure. |
| Generated code is different every time you ask. | A build is a function of the source and the lock file. With a current lock, nothing is generated at all. |

## A minute with it

[`examples/shop.writ`](examples/shop.writ) is a small order-pricing module:
three types, eight functions, two laws. Five of the functions have no body.

```console
$ writ build examples/shop.writ
  derived  line_total             search/2  item.price * item.qty
                                  so line_total(Item(name: "", price: 0, qty: 0)) is 0
                                  so line_total(Item(name: "pen,", price: -2, qty: 2)) is -4
  derived  subtotal               search/2  sum(map(order.items, line_total))
                                  so subtotal(Order(items: [], coupon: Flat(0))) is 0
                                  so subtotal(Order(items: [Item(name: "", price: -3, qty: 3)], coupon: NoCoupon)) is -9
  derived  discount               search/2  match coupon { Percent(off) => amount * off / 100, Flat(off) => off, NoCoupon => 0 }
                                  so discount(NoCoupon, 0) is 0; discount(Flat(-2), 10) is -2
  derived  total                  search/2  max(subtotal(order) - discount(order.coupon, subtotal(order)), 0)
                                  so total(Order(items: [], coupon: Percent(0))) is 0
                                  so total(Order(items: [], coupon: Flat(-3))) is 3
  derived  units                  search/2  sum(map(order.items, item => item.qty))
                                  so units(Order(items: [], coupon: Flat(0))) is 0
                                  so units(Order(items: [Item(name: "B", price: -1, qty: -1)], coupon: Flat(-654))) is -1
  written  money
  written  receipt
  written  main
  law      subtotal_adds_up       holds on 200 inputs
  law      no_coupon_no_discount  holds on 200 inputs
ok: 8 functions (5 derived), 2 laws; checked 19 examples and 1,652 generated inputs; search tried 21,178 candidates
wrote examples/shop.writ.lock
```

That took 0.07 seconds on a laptop, with no network and no model.

The `so …` lines are for the reviewer. They show what a new body does on
inputs *unlike* the examples: the other side of zero, an empty list, another
variant. `total(Order(items: [], coupon: Flat(-3))) is 3` says that this spec
lets a negative coupon raise the price. Nothing was hidden in an
implementation; the spec simply never said, and now you know to say it.

Build again and nothing is derived. Bodies come from the lock and are checked
again, because a lock file is never trusted:

```console
$ writ build examples/shop.writ
  pinned   line_total             search/2
  pinned   subtotal               search/2
  pinned   discount               search/2
  pinned   total                  search/2
  pinned   units                  search/2
  written  money
  written  receipt
  written  main
  law      subtotal_adds_up       holds on 200 inputs
  law      no_coupon_no_discount  holds on 200 inputs
ok: 8 functions (5 derived), 2 laws; checked 19 examples and 1,652 generated inputs

$ writ run examples/shop.writ
2 x pen
1 x ink
total $16.65
3 units
```

When a spec does not say enough, the build stops and says what is missing:

```console
$ cat price.writ
fn price(qty: Int, unit: Int) -> Int
  example price(2, 2) == 4

$ writ build price.writ
error: the spec of `price` does not pin down its behaviour
  --> price.writ:1:4
  |
1 | fn price(qty: Int, unit: Int) -> Int
  |    ^^^^^
  = two bodies of similar simplicity fit it:
  =     qty + unit
  =     qty * unit
  = they differ on price(0, 2): 2 with the first, 0 with the second
  = say which is meant by adding one of:
  =     example price(0, 2) == 2
  =     example price(0, 2) == 0
  = or pass --llm to let a model choose by the intent, or --loose to take the first
```

The same happens when a spec leaves a boundary open. Given `!positive(0)`,
`!positive(-5)` and `positive(100)` as examples, the compiler notices that
`x > 0` and `x > 1` both pass, and asks about `positive(1)`.

Contracts and laws are checked on generated inputs, 200 of them by default.
Where a function or a law has few enough inputs, the compiler tries them all
instead. `roman` in [`examples/text.writ`](examples/text.writ) requires
`n >= 1 && n <= 3999`, and its line in the report ends with
`(checked on all 3,999 inputs it accepts)`. For those inputs that is a proof,
not a sample.

## Reviewing a change

[`examples/shop_v2.writ`](examples/shop_v2.writ) is the same module after the
kind of change an agent makes: "cap percentage coupons at 50% and save the
receipt to a file". The textual diff is 20 lines of mixed comments, intent and
code. This is what the change *means*:

```console
$ writ diff examples/shop.writ examples/shop_v2.writ
examples/shop.writ → examples/shop_v2.writ

  ! capability    main gains fs
  ! weaker spec   discount loses `example discount(Percent(25), 1000) == 250`
  ~ behaviour     discount, total, receipt now behave differently on some inputs

changed   fn discount(coupon: Coupon, amount: Int) -> Int
    intent  "What a coupon takes off an amount: Percent(off) takes off / 100 of it, Flat(off) takes that many
            cents, NoCoupon takes nothing."
         →  "What a coupon takes off an amount: Percent(off) takes off / 100 of it, capped at 50 percent;
            Flat(off) takes that many cents, NoCoupon takes nothing."
    + example discount(Percent(80), 1000) == 500
    - example discount(Percent(25), 1000) == 250    ← check removed
    body:
      -   Percent(off) => amount * off / 100
      +   Percent(off) => amount * min(off, 50) / 100
    behaviour: differs on 17 of 200 generated inputs
        discount(Percent(81), 7): 5 → 3
        discount(Percent(301), 7): 21 → 3

changed   fn main()
    + uses fs    ← new capability
    body:
      + match write_file("receipt.txt", receipt(order)) {
      +   Ok(_) => print("saved receipt.txt")
      +   Err(why) => print("could not save the receipt: " + why)
      + }
    behaviour: not compared (it performs effects)

affected  fn total(order: Order) -> Int    (source unchanged)
    behaviour: differs on 4 of 200 generated inputs, through discount
        total(Order(items: [Item(name: "e", price: 3, qty: 501)], coupon: Percent(54))): 692 → 752
        total(Order(items: [Item(name: "e", price: 59, qty: -397)], coupon: Percent(599))): 116880 → 0
…
unchanged: 4 functions, 3 types, 2 laws
```

Three things a line diff does not tell you: the program can now write files,
a check was dropped, and two functions nobody touched now return different
results. As a gate in CI:

```console
$ writ diff --git main shop.writ --fail-on capability,weaker
```

## Programs of several files

A file says what it takes from another file, by name, and can use nothing
else of it. [`examples/trip.writ`](examples/trip.writ) begins:

```writ
import Time, minutes_of, time_of, clock from "clock.writ"

fn arrival(departs: Time, takes: Int) -> Time
  calls minutes_of, time_of
  requires minutes_of(departs) >= 0 && takes >= 0
  intent "When a trip arrives: its departure, plus the time it takes."
  example arrival(Time(8, 25), 400) == Time(15, 5)
  example arrival(Time(16, 0), 75) == Time(17, 15)
```

Building the file builds the program, which is this file and every file it
imports from:

```console
$ writ build examples/trip.writ
examples/trip.writ
  derived  arrival           search/2  time_of(takes + minutes_of(departs))
                             so arrival(Time(hour: 0, minute: 0), 0) is Time(hour: 0, minute: 0)
                             so arrival(Time(hour: 0, minute: 0), 74) is Time(hour: 1, minute: 14)
  written  main
examples/clock.writ
  derived  minutes_of        search/2  t.minute + t.hour * 60
                             so minutes_of(Time(hour: -3, minute: -1)) is -181
                             so minutes_of(Time(hour: 3, minute: 0)) is 180
  written  time_of
  written  clock
  law      minutes_and_back  holds on all 1,440 inputs
ok: 5 functions (2 derived), 1 law; checked 8 examples and 1,970 generated inputs (all there are for 1 law); search tried 2,280 candidates
wrote examples/trip.writ.lock
wrote examples/clock.writ.lock
```

- **The import line is the interface.** A name that is not on it is an error
  where it is used, and a name on it that nothing uses is an error too. A new
  dependency between files is a changed line in a review.
- **Contracts hold across files.** `time_of` in `clock.writ` requires
  `minutes >= 0`. The body derived for `arrival` calls it, so `arrival` has
  to rule out the inputs that would break that, and its `requires` does.
- **Each file has its own lock file,** with the bodies of the functions it
  declares. It is the same lock whichever program the file is built in:
  `writ check examples/clock.writ` passes on its own with the lock that
  building `trip.writ` wrote.
- **`writ diff` compares programs.** Make `time_of` in `clock.writ` wrap
  around at 24 hours, and the diff of `trip.writ` against the last commit
  reports the function that was edited and the one that stands on it:

```console
$ writ diff --git HEAD examples/trip.writ
examples/trip.writ at HEAD → examples/trip.writ

  ~ behaviour     time_of, arrival now behave differently on some inputs

changed   fn time_of(minutes: Int) -> Time
    body:
      - Time(minutes / 60, minutes % 60)
      + Time(minutes / 60 % 24, minutes % 60)
    behaviour: differs on 5 of 50 generated inputs
        time_of(772920): Time(hour: 12882, minute: 0) → Time(hour: 18, minute: 0)
        time_of(576951): Time(hour: 9615, minute: 51) → Time(hour: 15, minute: 51)

affected  fn arrival(departs: Time, takes: Int) -> Time    (source unchanged)
    behaviour: differs on 15 of 84 generated inputs, through time_of
        arrival(Time(hour: 75, minute: 0), 3): Time(hour: 75, minute: 3) → Time(hour: 3, minute: 3)
        arrival(Time(hour: 16, minute: 0), 723): Time(hour: 28, minute: 3) → Time(hour: 4, minute: 3)

unchanged: 3 functions, 1 type, 1 law
```

## Types and functions for any type

A record, an enum or a function can be declared once for every type of
value. [`examples/generic.writ`](examples/generic.writ):

```writ
type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)

fn in_order<T>(t: Tree<T>) -> List<T>
  intent "The values of the tree, from left to right."
  example in_order(Leaf) == []
  example in_order(Node(Leaf, 1, Leaf)) == [1]
  example in_order(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [1, 2]
  example in_order(Node(Node(Leaf, 1, Leaf), 2, Node(Leaf, 3, Leaf))) == [1, 2, 3]
  example in_order(Node(Leaf, 3, Leaf)) == [3]
```

The `<T>` is part of the spec, and a strong part. Inside `in_order` nothing
is known about a `T`. A value of it can be handed on, stored, compared with
`==` and given to the built-in functions that take any type. A body that
adds to one, takes a field of one or makes one up does not type-check,
whoever wrote it. So a reviewer reads off the signature what the function
cannot do, and the search engine has few bodies left to choose from. It
derives

```writ
match t {
  Leaf => []
  Node(left, value, right) => append(in_order(left), value) + in_order(right)
}
```

and a `mirror` that swaps the two sides all the way down, and checks the law
that holds the two to each other, `in_order(mirror(t)) == reverse(in_order(t))`.
Examples may use any type. Contracts and laws about generic code are checked
with `Int` in the place of `T`.

```console
$ writ run examples/generic.writ
follow the changes
changes the follow
1
0
```

## The AI in the compiler

Two engines derive bodies. Both hand their result to the same type checker and
the same verifier, and neither is trusted.

| | `search/2` | `llm:<model>` |
| --- | --- | --- |
| What it is | Enumerative program synthesis: tries bodies in order of cost, guided by the types, the examples and the words of the intent | A language model behind a command or an OpenAI-compatible endpoint |
| When it runs | Always, first | Only with `--llm`, only for what search could not derive |
| Cost | Milliseconds of CPU | One small request per function: about 2,500 tokens in, under 300 out |
| Deterministic | Yes. Same source, same body, on any machine. `writ check --reproduce` checks it | No. So its answer is pinned, and it is asked once per spec |
| Reach | Small bodies: arithmetic, list pipelines, text assembly, records, `match`, and bodies that call themselves when the examples cover the smaller inputs | Whatever the model can write: longer bodies, folds with state, parsing |

The model engine is optional in every sense. No program needs it to build,
because the lock file carries its answers:
[`examples/text.writ`](examples/text.writ) holds a slug function, Roman
numerals, a word counter and a palindrome test whose bodies were written by
`claude-haiku-4.5`, once. Building that file today makes no request.

A model's answer is a candidate like any other, and the compiler talks back.
This is the whole exchange behind [`examples/gcd.writ`](examples/gcd.writ),
whose spec says `requires a > 0 && b > 0`:

```text
model     if b == 0 { a } else { gcd(b, a % b) }
compiler  example `gcd(12, 18) == 6` cannot be evaluated
              `gcd` was called outside its contract (requires a > 0 && b > 0)
model     if a % b == 0 { b } else { gcd(b, a % b) }
compiler  accepted on attempt 2; model: 2 calls, about 4,715 tokens in, about 27 out
```

The textbook answer calls itself with a zero, which the contract forbids.
Nobody had to spot that in review.

## What deterministic means here

- **A build is a function of the source and the lock.** No clock, no network,
  no randomness, no dependence on hash order or thread timing.
- **With a current lock, nothing is derived.** Pinned bodies are type-checked
  and verified again on every build, then used.
- **The search engine is a pure function of the source.** So are the
  generated test inputs, which are seeded by the function's name. `writ check
  --reproduce` builds a second time from nothing and fails unless the search
  engine arrives at exactly the bodies the lock holds. CI does that for every
  example on Linux, Windows and macOS.
- **A body is derived again only when its spec changes.** The spec is hashed
  from the function's signature, intent and checks, the laws in its file
  that mention it, the types involved, and the source of every function
  those checks can reach, in whichever file. Comments and layout do not
  count.
- **`writ check` never derives.** In CI a missing or stale lock entry is an
  error, not a reason to call a model.

## Install

Writ is one Rust crate with no dependencies. It is built and tested with
Rust 1.97.

```console
$ git clone https://github.com/arazmj/writ && cd writ
$ cargo build --release      # the binary is target/release/writ
$ cargo test                 # 145 unit tests, 11 end-to-end tests
$ cargo install --path .     # optional: put `writ` on your PATH
```

## Commands

```text
writ build <file>             derive missing bodies, verify everything, write <file>.lock
writ check <file>             verify against the lock file; derive nothing (for CI)
writ run <file> [-- args]     build, then run `main`
writ eval <file> <expr>       build, then evaluate an expression
writ show <file>              print the program with its derived bodies in place
writ diff <old> <new>         what changed in meaning between two versions
writ diff --git <rev> <file>  the same, against a revision in git
writ prompt <file> <fn>       print what the model engine would be asked for <fn>
```

Commit `shop.writ.lock` next to `shop.writ`, the way you commit
`Cargo.lock`. A program of several files has a lock file next to each file.

## Using a model

Pass `--llm` to `writ build` and say where the model is. Either a command
that reads a prompt on standard input and writes the reply to standard output:

```console
$ export WRIT_LLM_CMD='copilot -s --no-custom-instructions --disable-builtin-mcps --no-ask-user --model claude-haiku-4.5 -p "$(cat)"'
$ export WRIT_LLM_MODEL='claude-haiku-4.5'
$ writ build examples/text.writ --llm
```

or an OpenAI-compatible chat completions endpoint:

```console
$ export WRIT_LLM_URL='https://api.example.com/v1/chat/completions'
$ export WRIT_LLM_MODEL='a-small-model'
$ export WRIT_LLM_KEY='…'
$ writ build examples/text.writ --llm
```

Requests to an endpoint are sent with `temperature` 0 and a fixed `seed`. The
key is passed to `curl` on standard input and never appears in a process
list. A reply is only a candidate: it is parsed, type-checked as pure code
that may call nothing outside `calls`, and verified. On failure the
compiler's own error is sent back, for up to three attempts in total.

## Status

Writ 0.2 is a working prototype: a complete front end with imports and type
parameters, a type and effect checker, an interpreter, two derivation
engines, verification, lock files and the semantic diff, in about 14,000
lines of Rust. Every push is built and tested on Linux, Windows and macOS.
Its limits are real ones:

- It is interpreted. There is no native or JavaScript back end.
- Verification is testing, except where a function or a law has at most
  10,000 possible inputs (enums, Bools, numbers that `requires` confines to
  a range): those are all tried. Everywhere else, contracts and laws are
  checked on 200 generated inputs, which finds most wrong bodies and cannot
  promise the absence of one.
- The search engine only finds small bodies, and a weak spec gets a body that
  fits the weak spec. A body that calls itself is found only when the
  examples also cover the smaller inputs it calls itself on. The build stops
  when it finds a second body of similar size, or one a single step away,
  that also passes and behaves differently, and the `so …` samples show
  more. Beyond that, the examples you write are the specification.
- The files of a program share one set of names. There are no namespaces
  and no packages, and a file with a `main` cannot be imported from.
- A type parameter cannot be constrained: a function cannot ask for a `T`
  that is a number, or one that has a certain field. A law takes no type
  parameters, and generic code is tested with `Int` in their place, which
  says nothing about a body that treats another type differently, as it can
  by way of `to_text`. There are no invariants on types.
- A model's answer is pinned, not reproducible. Delete its lock entry and you
  may get a different (verified) body.

## Where to look next

| | |
| --- | --- |
| [`examples/tour.writ`](examples/tour.writ) | The basics: six functions with no body, one law. |
| [`examples/shop.writ`](examples/shop.writ), [`shop_v2.writ`](examples/shop_v2.writ) | The module used above, before and after a change. |
| [`examples/shapes.writ`](examples/shapes.writ) | Enums, floats, and contracts that callers have to respect. |
| [`examples/recursion.writ`](examples/recursion.writ) | Factorial, Fibonacci and two tree functions: bodies that call themselves, found by search. |
| [`examples/trip.writ`](examples/trip.writ), [`clock.writ`](examples/clock.writ) | A program of two files: imports, and a lock file for each. |
| [`examples/generic.writ`](examples/generic.writ) | A tree of any type of value, and functions written once for every type. |
| [`examples/text.writ`](examples/text.writ), [`gcd.writ`](examples/gcd.writ) | Bodies a model derived, pinned in their lock files. |
| [`docs/DESIGN.md`](docs/DESIGN.md) | The reasoning, the pipeline, the two engines, and what you have to trust. |
| [`docs/LANGUAGE.md`](docs/LANGUAGE.md) | The language reference. |
