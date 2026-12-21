# Writ: language reference

Writ 0.2. For the reasoning behind the design see [DESIGN.md](DESIGN.md).

## 1. A program

A program is a `.writ` file and the files it imports from. A file is a list
of declarations: imports, types, functions and laws, in any order. Functions
and types may be used before they are declared.

```writ
// Comments run from two slashes to the end of the line.

type Item = { name: Text, price: Int, qty: Int }

fn line_total(item: Item) -> Int
  intent "Price times quantity, in cents."
  example line_total(Item("pen", 300, 2)) == 600

law totals_scale(item: Item) {
  line_total(item with (qty: item.qty * 2)) == line_total(item) * 2
}

fn main() uses io {
  print(line_total(Item("pen", 300, 2)))
}
```

Names of values, functions and fields start with a lower-case letter. Names
of types and constructors start with an upper-case letter.

### Imports

```writ
import Time, minutes_of, time_of, clock from "clock.writ"
```

An import names functions and types that another file declares, and makes
them usable in this one. The path is relative to the importing file and is
written with `/`.

- A file can name only what it declares and what it imports. Using anything
  else of another file is an error, and so is importing a name and not using
  it. The import lines of a file therefore say exactly what it depends on.
- Importing an enum brings its cases, and importing a record brings its
  constructor. A name given to a type (`type Money = Int`) is imported like
  a type. Laws are not imported.
- Naming is what needs the import. A value can be passed on without it:
  with `dot` imported and `Shape` not, `area(dot())` is fine and
  `let s: Shape = dot()` is not.
- The files of a program share one set of names. Two of them cannot both
  declare a function `total` or a type `Order`, whether or not anything
  imports them. An import says what a file uses; it never renames.
- A file with a `main` is a program of its own. Import from files that have
  none.
- Files may import from each other.
- `import` and `from` are ordinary names everywhere else.

The program that `writ build app.writ` builds is `app.writ` and every file
reached from it through imports. All of it is checked, and every law in it
is verified, whether `app.writ` uses it or not.

A derived body follows the rule it always did: it may call built-ins and the
functions its header lists after `calls`. Those must be declared in its file
or imported into it.

## 2. Types

| Type | Values |
| --- | --- |
| `Int` | 64-bit signed integers, from -9223372036854775808 to 9223372036854775807. Arithmetic is checked: overflow stops the program. `/` truncates toward zero and `%` takes the sign of the dividend. |
| `Float` | 64-bit floating point, always finite. A result that would be infinite or not a number stops the program. |
| `Bool` | `true`, `false` |
| `Text` | Unicode text. Lengths and positions count characters, not bytes. A character is a `Text` of length 1. |
| `Unit` | The type of a function that returns nothing. It is not written in source. |
| `List<T>` | `[1, 2, 3]`, `[]` |
| `Option<T>` | `Some(x)` or `None` |
| `Result<T, E>` | `Ok(x)` or `Err(e)` |
| `Dict<K, V>` | A dictionary. It iterates in ascending order of its keys. |
| `Pair<A, B>` | `Pair(a, b)`, with fields `.first` and `.second` |
| `(A, B) -> R` | A function. Functions are values and can be passed, but not compared. |

There are no implicit conversions. Use `to_float`, `round`, `floor`, `ceil`,
`trunc` and `to_text`. One convenience: an integer literal is a `Float` where
a `Float` is expected, so `x * 2` works for a `Float` `x`.

### Declared types

```writ
type Item = { name: Text, price: Int, qty: Int }          // a record
type Coupon = Percent(off: Int) | Flat(off: Int) | NoCoupon  // an enum
type Money = Int                                           // an alias
type Marker = | Here                                       // an enum with one case
```

A record is built with its name, by position or by field:
`Item("pen", 300, 2)` or `Item(name: "pen", price: 300, qty: 2)`. An enum case
is built the same way: `Percent(10)`, `NoCoupon`. Fields are read with a dot
(`item.price`), and `item with (qty: 3)` is a copy with fields replaced.

An alias is another name for a type; the two are interchangeable. Types may
refer to themselves (`type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)`).

### Type parameters

A record, an enum or a function can be declared for any type of value:

```writ
type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)
type Either<L, R> = Left(value: L) | Right(value: R)

fn in_order<T>(t: Tree<T>) -> List<T>
fn first_or<T>(xs: List<T>, default: T) -> T
```

Where the declaration is used, each parameter is a type. A type is written
with its arguments, as in `Tree<Int>` or `Either<Text, List<Int>>`. A
function is called as any other, and its type parameters are worked out
from its arguments: `first_or(["a"], "z")` is a `Text`.

Inside the declaration, a type parameter is a type about which nothing is
known. A value of type `T` can be passed on, returned, put in a list, a
record or an enum case, compared with `==` and `!=`, and given to the
built-in functions that take a value of any type: `to_text(x)` renders it,
`contains(xs, x)` looks for it, `sort(xs)` puts a list of them in order. It
has no `<`, no arithmetic and no fields, and a function cannot ask for a
`T` that has them.

- A type parameter starts with an upper-case letter. It cannot have the
  name of a built-in type or of a type that the program declares.
- An alias takes no type parameters, and neither does a law. A law about
  generic code is stated for one type:
  `law twice_is_same(t: Tree<Int>) { mirror(mirror(t)) == t }`.
- Generic code is tested with `Int` in the place of its type parameters.
  The generated inputs of its contracts are made that way, `writ diff`
  compares two versions that way, and the samples shown for a new body are
  of that type. An `example` can use any type. The checks say nothing
  about a type that the code treats differently from `Int`, which it can do
  through the built-ins: a body that reads `to_text(x)` as a number passes
  with `Int` and fails with `Text`.
- A type parameter can stand for a function type. `==` on two of its values
  then compares functions by identity, as `contains` does on a list of
  functions. Written out between two functions, `==` is an error.
- A value cannot be compared with `==` if its type has a function among its
  type arguments, whether or not the type has a field of that argument.
- A declared type and its type arguments nest at most 16 levels deep.

Values can be compared with `==` and `!=`, except functions and values that
hold a function. `<`, `<=`, `>` and `>=` compare `Int`, `Float` and `Text`.
`sort`, `maximum`, `minimum` and dictionary keys use a total order that
exists for every value: records compare field by field, enum cases in order
of declaration.

## 3. Functions

```writ
fn name(param: Type, …) -> ReturnType
  uses effect, …        // what it may do to the outside world
  calls helper, …       // what a derived body may call
  intent "…"            // what it is for, in words
  requires condition    // what callers must guarantee
  ensures condition     // what it guarantees; `result` is the returned value
  example condition     // a concrete case that must hold
{
  body                  // optional
}
```

Clauses may come in any order and most may be repeated. Several `intent`
lines are joined with a space. A function without `-> ReturnType` returns
nothing. Type parameters follow the name: `fn first_or<T>(xs: List<T>, default: T) -> T`.

### Written and derived

A function **with** a body is *written*. One **without** a body is *derived*:
the compiler finds a body (see [DESIGN.md](DESIGN.md)). Both kinds are held
to their clauses in the same way.

A derived function

- must return a value and must not declare `uses`;
- must have at least one `example` or `ensures`;
- cannot take or return a function, or a value that holds one;
- gets a body that may call only built-in functions, the function itself,
  and the functions listed in `calls`.

### Clauses

| Clause | Meaning | When it is checked |
| --- | --- | --- |
| `example e` | `e` is a `Bool` expression that must be true. Usually `f(args) == value`; any expression works, such as `is_valid("x")` or `!is_valid("")`. | Every build. |
| `requires e` | A condition on the parameters. Calling the function when it is false is an error in the caller. | Every call, at run time and during verification. Test inputs that do not satisfy it are skipped. |
| `ensures e` | A condition on the parameters and `result`. | On every test input during verification (a sample, or every input there is), and on every call at run time. |
| `intent "…"` | Prose. Guides the derivation engines and the reader. | Never. It is not a check. |
| `calls f, g` | The functions a derived body may use. Only for derived functions. | When a derived body is type-checked. |
| `uses io, fs` | The effects the function performs. | Type checking. |

Clauses are pure: they cannot perform effects.

### Laws

```writ
law subtotal_adds_up(a: List<Item>, b: List<Item>) {
  subtotal(Order(a + b, NoCoupon)) == subtotal(Order(a, NoCoupon)) + subtotal(Order(b, NoCoupon))
}
```

A law is a `Bool` expression that must hold for all values of its parameters.
A law is a check on every function it mentions: a body derived for any of
them must make the law hold, and the law is part of their specs.

That goes for the functions declared in the same file as the law. A law
about an imported function is verified like any other, and a build fails if
it does not hold, but it is not part of that function's spec and does not
steer its derivation: a function means the same in every program that
imports it.

A law may have `requires` clauses. It then says nothing about inputs that
break them:

```writ
law gcd_is_symmetric(a: Int, b: Int)
  requires a >= 1 && a <= 100 && b >= 1 && b <= 100
{
  gcd(a, b) == gcd(b, a)
}
```

### A sample, or every input

Contracts and laws are checked on inputs the compiler makes up: 200 of them
by default. When there are at most 10,000 possible inputs, it uses all of
them instead, and the report says so (`holds on all 10,000 inputs`). The
inputs of a function or a law can be counted when every parameter is

- a `Bool`, or an enum or record made of such types, or an `Option`,
  `Result` or `Pair` of them; or
- an `Int` that `requires` confines on both sides, in a form the compiler
  can read: `n >= 1`, `n < 100`, `0 <= n`, `n == 7`, alone or joined by
  `&&`. Other conditions in `requires` still apply; they filter.

Texts, floats, lists and dictionaries have no end, and neither has a type
that contains itself. `--exhaustive <n>` changes the limit, and `0` turns
this off.

### Effects

| Effect | Built-in functions |
| --- | --- |
| `io` | `print`, `read_line`, `args` |
| `fs` | `read_file`, `write_file` |
| `clock` | `now` |
| `random` | `random_int` |

A function that performs an effect, itself or through a function it calls,
must declare it with `uses`. Declaring an effect that is never performed is
an error too. Effects are not allowed in lambdas, clauses, laws or derived
bodies. It follows that a function with effects cannot be called in an
`example` or a law, and is never run during a build: keep such functions
thin, and put what matters in pure functions that can be checked.

`main` is where a program starts: `fn main() uses io { … }`. It takes no
parameters, returns nothing, and must be written. Command-line arguments
after `--` are available through `args()`.

## 4. Expressions

Everything is an expression. A body is a sequence of `let` bindings and
expressions, one per line; its value is the value of the last one.

```writ
let x = 3                         // bind a name; a name cannot be reassigned,
let x = x + 1                     // but a later `let` may shadow it
let ratio: Float = 3              // an optional type annotation

if n > 0 { "positive" } else if n < 0 { "negative" } else { "zero" }

match coupon {
  Percent(off) => amount * off / 100
  Flat(off) => off
  NoCoupon => 0
}

x => x + 1                        // a function of one parameter
(acc, x) => acc + x               // of two
(x: Int) => x + 1                 // annotated
x => {                            // a block as the result
  let y = x * 2
  y + 1
}

f(a, b)                           // a call
xs.map(x => x * 2).sum()          // `x.f(a)` means `f(x, a)`,
handler.run(event)                // unless `run` is a field of `handler`: then its value is called
item.price                        // a field
item with (qty: 3, price: 250)    // a copy with fields replaced
[1, 2, 3]   xs[0]                 // a list; an element (the index must be in range)
{ let a = 2; a * a }              // a block; `;` separates like a line break
```

**Operators**, from loosest to tightest:

| Operators | Operands |
| --- | --- |
| `\|\|` | `Bool`; the right side is evaluated only if needed |
| `&&` | `Bool`; the right side is evaluated only if needed |
| `==` `!=` `<` `<=` `>` `>=` | see section 2; comparisons cannot be chained |
| `+` `-` | `Int` or `Float`; `+` also joins two `Text`s or two `List`s |
| `*` `/` `%` | `Int` or `Float` |
| `-x` `!x` | negation |
| `f(x)` `x.f` `xs[i]` `x with (…)` | |

**`if`** needs an `else` when its value is used. Without `else` it is a
statement, which is only useful in a function with effects.

**`match`** arms are separated by line breaks or commas. Patterns are
constructors with sub-patterns (`Some(x)`, `Rect(w, h)`, `Pair(a, _)`),
literals (`0`, `"yes"`, `true`), names (which bind) and `_`. A `match` must
cover every case, and the compiler names one that is missing: for
`Some(true) => …` and `None => …` it reports `Some(false)`. Numbers and texts
cannot all be listed, so a `match` on those needs a catch-all arm `_ => …`.

**`for x in xs { … }`** runs a block for each element and has no value. It
exists for effects.

**Text literals** use double quotes, with the escapes `\n`, `\t`, `\"`, `\\`
and `\u{41}`. There is no interpolation; use `+` and `to_text`. Numbers may
contain underscores (`1_000_000`); `1.5`, `2e3` and `1.5e-3` are `Float`s.

**Line breaks** end a statement. An expression continues on the next line
when the line break is inside `( )` or `[ ]`, or when the next line starts
with `.`, with `with`, or with a binary operator other than `-`:

```writ
let total = base
  + shipping
  + tax
let names = people
  .filter(p => p.active)
  .map(p => p.name)
```

## 5. What stops a program

Writ has no exceptions and no null. A program, or a check during a build,
stops with a message when

- an `Int` operation overflows, or divides by zero;
- a `Float` operation has no finite result;
- a list is indexed out of range;
- a function is called with arguments that break its `requires`, or returns
  a value that breaks its `ensures`;
- a built-in function's stated condition is broken (`sqrt` of a negative
  number, `pow` with a negative exponent, `char_code` of an empty text);
- a built-in function would produce more than 268,435,456 elements or bytes
  at once;
- calls nest deeper than 10,000;
- during a build only: one evaluation takes more than 1,000,000 steps. A
  step is one expression evaluated, or one element built, compared or
  rendered by a built-in function.

For anything that can fail in normal operation, return an `Option` or a
`Result`.

During a build, a function that stops on an input its `requires` allows
fails verification. A function must work on its whole declared domain.

## 6. Built-in functions

Any function can be called with a dot: `xs.map(f)`, `text.trim().lower()`.
Type variables are written `A`, `B`, `K`, `V`, `E`.

| Function | Type | Meaning |
| --- | --- | --- |
| `abs` | `(Int) -> Int`<br>`(Float) -> Float` | absolute value |
| `min` | `(Int, Int) -> Int`<br>`(Float, Float) -> Float`<br>`(Text, Text) -> Text` | the smaller of two values |
| `max` | `(Int, Int) -> Int`<br>`(Float, Float) -> Float`<br>`(Text, Text) -> Text` | the larger of two values |
| `clamp` | `(Int, Int, Int) -> Int`<br>`(Float, Float, Float) -> Float` | clamp(x, lo, hi): x limited to lo..hi; lo must not exceed hi |
| `pow` | `(Int, Int) -> Int` | pow(base, exponent); the exponent must not be negative |
| `sqrt` | `(Float) -> Float` | square root; the argument must not be negative |
| `to_float` | `(Int) -> Float` | convert an Int to a Float |
| `round` | `(Float) -> Int` | the nearest Int; halves round away from zero |
| `floor` | `(Float) -> Int` | the largest Int not above the argument |
| `ceil` | `(Float) -> Int` | the smallest Int not below the argument |
| `trunc` | `(Float) -> Int` | drop the fractional part |
| `length` | `(List<A>) -> Int`<br>`(Text) -> Int`<br>`(Dict<K, V>) -> Int` | number of elements, characters or entries |
| `is_empty` | `(List<A>) -> Bool`<br>`(Text) -> Bool`<br>`(Dict<K, V>) -> Bool` | whether there are no elements, characters or entries |
| `upper` | `(Text) -> Text` | upper-case |
| `lower` | `(Text) -> Text` | lower-case |
| `trim` | `(Text) -> Text` | remove leading and trailing whitespace |
| `split` | `(Text, Text) -> List<Text>` | split(text, separator); an empty separator splits into characters |
| `join` | `(List<Text>, Text) -> Text` | join(texts, separator) |
| `contains` | `(List<A>, A) -> Bool`<br>`(Text, Text) -> Bool` | whether a list has an element, or a text has a substring |
| `starts_with` | `(Text, Text) -> Bool` | starts_with(text, prefix) |
| `ends_with` | `(Text, Text) -> Bool` | ends_with(text, suffix) |
| `replace` | `(Text, Text, Text) -> Text` | replace(text, from, to): replace every occurrence of from |
| `chars` | `(Text) -> List<Text>` | the characters of a text |
| `slice` | `(List<A>, Int, Int) -> List<A>`<br>`(Text, Int, Int) -> Text` | slice(xs, start, end): items from index start up to, not including, end; bounds are clamped |
| `take` | `(List<A>, Int) -> List<A>`<br>`(Text, Int) -> Text` | the first n items |
| `drop` | `(List<A>, Int) -> List<A>`<br>`(Text, Int) -> Text` | everything after the first n items |
| `index_of` | `(List<A>, A) -> Option<Int>`<br>`(Text, Text) -> Option<Int>` | position of the first occurrence, if any |
| `repeat` | `(Text, Int) -> Text` | repeat(text, n): the text n times |
| `to_text` | `(A) -> Text` | render any value as text |
| `parse_int` | `(Text) -> Option<Int>` | read a whole number such as "-42"; None if the text is not one |
| `parse_float` | `(Text) -> Option<Float>` | read a number such as "3.14"; None if the text is not one |
| `pad_left` | `(Text, Int, Text) -> Text` | pad_left(text, width, fill): prepend fill until the text has width characters |
| `pad_right` | `(Text, Int, Text) -> Text` | pad_right(text, width, fill): append fill until the text has width characters |
| `words` | `(Text) -> List<Text>` | split on runs of whitespace |
| `lines` | `(Text) -> List<Text>` | split into lines |
| `is_digit` | `(Text) -> Bool` | non-empty and every character is 0-9 |
| `is_alpha` | `(Text) -> Bool` | non-empty and every character is a letter |
| `is_space` | `(Text) -> Bool` | non-empty and every character is whitespace |
| `char_code` | `(Text) -> Int` | code point of the first character; the text must not be empty |
| `from_char_code` | `(Int) -> Text` | the character with the given code point |
| `map` | `(List<A>, (A) -> B) -> List<B>`<br>`(Option<A>, (A) -> B) -> Option<B>` | apply a function to every element (or to the value inside Some) |
| `filter` | `(List<A>, (A) -> Bool) -> List<A>` | keep the elements for which the function is true |
| `fold` | `(List<A>, B, (B, A) -> B) -> B` | fold(xs, start, (acc, x) => next): combine the elements from left to right |
| `sum` | `(List<Int>) -> Int` | sum of a list of Int; 0 if empty |
| `fsum` | `(List<Float>) -> Float` | sum of a list of Float; 0.0 if empty |
| `product` | `(List<Int>) -> Int` | product of a list of Int; 1 if empty |
| `reverse` | `(List<A>) -> List<A>`<br>`(Text) -> Text` | reverse a list or a text |
| `sort` | `(List<A>) -> List<A>` | sort ascending |
| `sort_by` | `(List<A>, (A) -> B) -> List<A>` | sort ascending by a key; ties keep their order |
| `first` | `(List<A>) -> Option<A>` | the first element, if any |
| `last` | `(List<A>) -> Option<A>` | the last element, if any |
| `get` | `(List<A>, Int) -> Option<A>`<br>`(Dict<K, V>, K) -> Option<V>` | the element at an index, or the value for a key, if present |
| `at` | `(List<A>, Int) -> A` | the element at an index, which must be in range; same as xs[i] |
| `concat` | `(List<A>, List<A>) -> List<A>`<br>`(Text, Text) -> Text` | join two lists or two texts; same as + |
| `flatten` | `(List<List<A>>) -> List<A>` | concatenate a list of lists |
| `flat_map` | `(List<A>, (A) -> List<B>) -> List<B>` | map, then flatten |
| `range` | `(Int, Int) -> List<Int>` | range(a, b): the integers from a up to, not including, b |
| `zip` | `(List<A>, List<B>) -> List<Pair<A, B>>` | pair up elements; stops at the shorter list |
| `enumerate` | `(List<A>) -> List<Pair<Int, A>>` | pair each element with its index, counting from 0 |
| `any` | `(List<A>, (A) -> Bool) -> Bool` | whether the function is true for some element |
| `all` | `(List<A>, (A) -> Bool) -> Bool` | whether the function is true for every element |
| `count` | `(List<A>, (A) -> Bool) -> Int` | number of elements for which the function is true |
| `find` | `(List<A>, (A) -> Bool) -> Option<A>` | the first element for which the function is true |
| `unique` | `(List<A>) -> List<A>` | drop repeated elements, keeping first occurrences |
| `append` | `(List<A>, A) -> List<A>` | add an element at the end |
| `prepend` | `(List<A>, A) -> List<A>` | add an element at the front |
| `maximum` | `(List<A>) -> Option<A>` | the largest element, if any |
| `minimum` | `(List<A>) -> Option<A>` | the smallest element, if any |
| `group_by` | `(List<A>, (A) -> K) -> Dict<K, List<A>>` | group elements by a key |
| `unwrap_or` | `(Option<A>, A) -> A`<br>`(Result<A, E>, A) -> A` | the value inside Some or Ok, or else the given default |
| `is_some` | `(Option<A>) -> Bool` | whether an Option holds a value |
| `is_none` | `(Option<A>) -> Bool` | whether an Option is None |
| `is_ok` | `(Result<A, E>) -> Bool` | whether a Result is Ok |
| `is_err` | `(Result<A, E>) -> Bool` | whether a Result is Err |
| `dict` | `() -> Dict<K, V>` | an empty dictionary |
| `put` | `(Dict<K, V>, K, V) -> Dict<K, V>` | put(d, key, value): a copy of the dictionary with the key set |
| `has` | `(Dict<K, V>, K) -> Bool` | whether a key is present |
| `remove` | `(Dict<K, V>, K) -> Dict<K, V>` | a copy of the dictionary without the key |
| `keys` | `(Dict<K, V>) -> List<K>` | the keys in ascending order |
| `values` | `(Dict<K, V>) -> List<V>` | the values in ascending order of their keys |
| `entries` | `(Dict<K, V>) -> List<Pair<K, V>>` | the key/value pairs in ascending order of key |
| `dict_from` | `(List<Pair<K, V>>) -> Dict<K, V>` | build a dictionary from pairs; later pairs win |

Effects:

| Function | Type | Effect | Meaning |
| --- | --- | --- | --- |
| `print` | `(A) -> Unit` | `io` | write a value and a line break to standard output |
| `read_line` | `() -> Option<Text>` | `io` | read a line from standard input; `None` at the end of input |
| `args` | `() -> List<Text>` | `io` | the program's command-line arguments |
| `read_file` | `(Text) -> Result<Text, Text>` | `fs` | the contents of a file, or an error message |
| `write_file` | `(Text, Text) -> Result<Unit, Text>` | `fs` | `write_file(path, contents)` |
| `now` | `() -> Int` | `clock` | milliseconds since 1970-01-01 UTC |
| `random_int` | `(Int, Int) -> Int` | `random` | `random_int(lo, hi)`: a random `Int` from `lo` to `hi` inclusive |

A user function cannot have the name of a built-in function.

## 7. The command line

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

`<file>` is the root of a program. Every command works on the whole program:
`build` and `check` cover each file the root imports from and each file's
lock, `diff` compares every function of the two programs, and `eval` can
call any function of any file. `show` lists the root file.

| Option | Meaning |
| --- | --- |
| `--llm` | Let a language model try what the search engine cannot derive. |
| `--frozen` | Derive nothing; fail if the lock file is not up to date. `writ check` implies it. |
| `--reproduce` | With `check`: build once more from nothing, and fail unless the search engine arrives at the bodies the lock file holds. |
| `--fresh` | Derive the search engine's bodies again, whatever the lock file holds. Model-derived bodies stay pinned. |
| `--loose` | Accept a body even when the spec leaves a choice between different ones; warn instead. |
| `--cases <n>` | Generated inputs per function and per law. Default 200. |
| `--exhaustive <n>` | Check every input of a function or law that has at most `n` of them. Default 10,000; `0` for never. |
| `--budget <n>` | Candidates the search engine may try per function. Default 400,000. |
| `--fail-on <list>` | With `diff`: exit with an error if the change includes any of `capability`, `weaker`, `behaviour`. |

The model engine is configured through the environment:

| Variable | Meaning |
| --- | --- |
| `WRIT_LLM_CMD` | A shell command that reads the prompt on standard input and writes the reply to standard output. It is run by `sh -c`, or by `cmd /C` on Windows. |
| `WRIT_LLM_URL` | An OpenAI-compatible chat completions endpoint. Used when `WRIT_LLM_CMD` is not set. |
| `WRIT_LLM_MODEL` | The model's name. Sent to the endpoint, and recorded in the lock as `llm:<name>`. |
| `WRIT_LLM_KEY` | Sent as a bearer token. Optional. |
| `WRIT_LLM_PARAMS` | A JSON object of extra request fields. Default `{"temperature":0,"seed":0}`. |
| `WRIT_LLM_TIMEOUT` | Seconds to wait for a reply. Default 120. |

## 8. The lock file

`writ build shop.writ` writes `shop.writ.lock`. Commit it.

```text
writ_lock 1

derived line_total by "search/2" spec "23d8771b1545e3de2254" ask "39476bce7cfc4b837263"
{
  item.price * item.qty
}
```

Each entry holds a derived body, the engine that produced it, and two
fingerprints: `spec` identifies everything the body was checked against, and
`ask` identifies the question the engine was asked. Both are computed from
the source alone. An entry is used only while the function's current `spec`
fingerprint equals the recorded one, and its body is type-checked and
verified again every time it is used. Editing the file by hand gains nothing:
a body that does not pass is rejected, and `writ check --reproduce` detects a
searched body that was replaced by another passing one.

When a build fails, the lock is still written, with the entries that passed
in that build and the earlier pins of the rest, so that nothing already
derived has to be derived again.

Each file of a program has a lock file of its own, next to it, with the
bodies of the functions that file declares. A build of the program reads and
writes all of them. The lock of a file does not depend on which program it
was built in: a file that three programs import from has one lock, and each
of the three builds agrees with it. An entry counts only in the lock of the
file that declares its function. When a function moves to another file, its
body is derived again there, or its entry can be moved along with it.
