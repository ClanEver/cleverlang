import Clever.Driver

/-!
# Tests for native alternatives (`@native(g) fun f`, SPEC-v1 §8.5)

Built as the executable `test-native` (lakefile.toml) and run by `tests/run.sh`:
```
lake build test-native && .lake/build/bin/test-native
```
1. `Driver.parse`: `@native` is rejected in a user file; the attribute needs a name.
2. `Core.Native.check`: what makes a pair well formed, each rule with a program it rejects.
3. Which targets call the alternative: the optimized C build only. The pair below
   disagrees on purpose (the reference returns 1, the alternative 2), so the Flow module of
   each target, run in the interpreter, says which body it calls.
4. The prelude: a program that checks UTF-8 gets `strIsUtf8Vec` with `strIsUtf8`, its C
   build calls only the alternative, and no other target's module holds it.
-/

open Clever

namespace NativeTest

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def errorHas {α : Type} (r : Except String α) (s : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e => (e.splitOn s).length > 1

/-- A program that may carry `@native` through the checks of the front end (`Driver.parse`
would reject it: only the prelude and package `std` may use the attribute). -/
def frontendOf (src : String) : Except String Core.Program := do
  Driver.checkAst (← Syntax.Parser.parseProgram src)

/-! ## 1. `Driver.parse` -/

def t1 : Unit → Bool := fun _ =>
  errorHas (Driver.parse "fun g(x: U64): U64 = x\n@native(g)\nfun f(x: U64): U64 = x")
    "reserved for the compiler's prelude and the standard library"
def t2 : Unit → Bool := fun _ =>
  errorHas (Syntax.Parser.parseProgram "@native\nfun f(x: U64): U64 = x") "needs the name of the alternative"
def t3 : Unit → Bool := fun _ =>
  errorHas (Syntax.Parser.parseProgram "@native(g)\ndata P(val x: U64)") "must be followed by `fun`"

/-! ## 2. The pair -/

/-- `f` with alternative `g`; `gDecl` is the text of `g` and `fDecl` that of `f`. -/
def pair (gDecl : String) (fDecl : String := "fun f(x: U64): U64 = x / 2u64") : String :=
  gDecl ++ "\n@native(g)\n" ++ fDecl ++ "\nexport fun run(x: U64): U64 = f(x)\n"

def t4 : Unit → Bool := fun _ =>
  isOk (frontendOf (pair "fun g(x: U64): U64 = x >> 1"))
-- the alternative exists and is another function
def t5 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun h(x: U64): U64 = x")) "is not a function of this program"
def t6 : Unit → Bool := fun _ =>
  errorHas (frontendOf "@native(f)\nfun f(x: U64): U64 = x") "cannot be its own alternative"
-- the same parameters (types and modes) and result
def t7 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U32): U64 = x.toU64()")) "signature mismatch"
def t8 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U32 = 0u32")) "signature mismatch"
def t9 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64, y: U64): U64 = x")) "signature mismatch"
def t10 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: &U64): U64 = 0u64")) "signature mismatch"
-- a plain function on both sides
def t11 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 requires x > 0u64 { x }")) "must be a plain `fun`"
def t12 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "export fun g(x: U64): U64 = x")) "must be a plain `fun`"
def t13 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "partial fun g(x: U64): U64 = x")) "must be a plain `fun`"
def t14 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 = x" "fun f(x: U64): U64 requires x > 0u64 { x }"))
    "the reference of a native alternative is a plain `fun`"
def t15 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 = x" "inline fun f(x: U64): U64 = x"))
    "must be followed by `fun`"
def t16 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 = x" "fun <T> f(x: T): T = x")) "@native"
-- no alternative of an alternative
def t17 : Unit → Bool := fun _ =>
  errorHas (frontendOf ("fun h(x: U64): U64 = x\n@native(h)\nfun g(x: U64): U64 = x\n" ++
    "@native(g)\nfun f(x: U64): U64 = x")) "must be a plain `fun`"
-- the alternative has no trap site the reference lacks (`x + 1` can overflow, `x +% 1` cannot)
def t18 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 = x + 1u64" "fun f(x: U64): U64 = x +% 1u64"))
    "can trap and `f` cannot"
def t19 : Unit → Bool := fun _ =>
  isOk (frontendOf (pair "fun g(x: U64): U64 = x +% 1u64" "fun f(x: U64): U64 = x + 1u64"))
-- the alternative does not reach the reference: the rewrite would make it call itself
def t20 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun g(x: U64): U64 = if (x < 8u64) { f(x) } else { x >> 1 }"))
    "calls `f`"
def t21 : Unit → Bool := fun _ =>
  errorHas (frontendOf (pair "fun h(x: U64): U64 = f(x)\nfun g(x: U64): U64 = h(x)")) "calls `f`"

/-! ## 3. Which target calls which body -/

/-- The reference answers 1 and the alternative 2. -/
def twoBodies : String :=
  "fun g(x: U64): U64 = 2u64\n@native(g)\nfun f(x: U64): U64 = 1u64\n" ++
  "fun viaRequires(x: U64): U64 requires f(x) == 1u64 { x }\n" ++
  "export fun run(x: U64): U64 = f(x)\nexport fun guarded(x: U64): U64 = viaRequires(x)\n"

/-- `fn(0)` of `twoBodies` in the Flow module `build` makes of it, run by the interpreter
(`trap` when it traps). -/
def answer (build : Core.Program → Except String Flow.Module) (fn : String := "run") : String :=
  match (do
    let core ← frontendOf twoBodies
    let m ← build core
    let r ← Flow.InterpFast.runFunction .fast core m fn [.uint .w64 0]
    pure r.outcome) with
  | .ok (.ok v) => toString v
  | .ok (.error _) => "trap"
  | .error e => "error: " ++ e

-- the reference: the interpreter, `--no-opt`, JS and both wasm routes
def t22 : Unit → Bool := fun _ =>
  answer (Driver.toFlow · .interp) == "1"
def t23 : Unit → Bool := fun _ =>
  answer (Driver.toFlow · .c false) == "1"
-- the alternative: the optimized C build, in bodies and in `requires` clauses alike
def t24 : Unit → Bool := fun _ =>
  answer (Core.Native.apply · |> (Driver.toFlow · .interp)) == "2"
def t25 : Unit → Bool := fun _ =>
  answer (Driver.toFlow · .interp) "guarded" == "0"
def t26 : Unit → Bool := fun _ =>
  answer (Core.Native.apply · |> (Driver.toFlow · .interp)) "guarded" == "trap"

/-- Does a function of `m` call `callee`? -/
def calls (m : Flow.Module) (callee : String) : Bool :=
  m.funcs.any fun f => (Backend.C.flatInsts f.body).any fun
    | .call _ _ c _ => c == callee
    | _ => false

/-- Does the module `build` makes of `src` hold (`has`) or call (`called`) a function? -/
def moduleOf (src : String) (build : Core.Program → Except String Flow.Module) :
    Except String Flow.Module := do build (← frontendOf src)

def has (m : Except String Flow.Module) (fn : String) : Bool :=
  match m with
  | .ok m => m.funcs.any (·.name == fn)
  | .error _ => false

def called (m : Except String Flow.Module) (fn : String) : Bool :=
  match m with
  | .ok m => calls m fn
  | .error _ => false

/-- `twoBodies` with bodies the optimizer cannot fold into their callers. -/
def loops : String :=
  "fun g(b: &Bytes): U64 { var s = 0u64\n for (x in b) { s = s +% x.toU64() }\n s }\n" ++
  "@native(g)\nfun f(b: &Bytes): U64 { var s = 0u64\n for (x in b) { s = s ^ x.toU64() }\n s }\n" ++
  "export fun run(b: &Bytes): U64 = f(b) +% f(b) +% f(b) +% f(b) +% f(b) +% f(b) +% f(b) +% f(b) +% f(b)\n"

def t27 : Unit → Bool := fun _ =>
  called (moduleOf loops (Driver.toFlow · .c)) "g" && !called (moduleOf loops (Driver.toFlow · .c)) "f"
def t28 : Unit → Bool := fun _ =>
  called (moduleOf loops (Driver.toFlow · .c false)) "f" && !called (moduleOf loops (Driver.toFlow · .c false)) "g"
def t29 : Unit → Bool := fun _ =>
  called (moduleOf loops (Driver.toFlow · .interp)) "f" && !called (moduleOf loops (Driver.toFlow · .interp)) "g"
def t30 : Unit → Bool := fun _ =>
  !called (moduleOf loops (Driver.toFlow · .w32)) "g" && isOk (moduleOf loops (Driver.toFlow · .w32))
def t31 : Unit → Bool := fun _ =>
  !called (moduleOf loops (Driver.toFlow · .wasm)) "g" && isOk (moduleOf loops (Driver.toFlow · .wasm))
def t32 : Unit → Bool := fun _ =>
  !called (moduleOf loops (Driver.toFlowWasmC ·)) "g" && isOk (moduleOf loops (Driver.toFlowWasmC ·))

/-! ## 4. The prelude's pair -/

def utf8Program : String := "export fun valid(b: Bytes): Bool = b.isUtf8()\n"

def utf8Core : Except String Core.Program := Driver.frontend utf8Program

def t33 : Unit → Bool := fun _ =>
  match utf8Core with
    | .ok c => Core.Native.pairs c == [("strIsUtf8", "strIsUtf8Vec")]
    | .error _ => false
-- C: the alternative is called and the reference is gone
def t34 : Unit → Bool := fun _ =>
  called (utf8Core >>= (Driver.toFlow · .c)) "strIsUtf8Vec"
def t35 : Unit → Bool := fun _ =>
  !called (utf8Core >>= (Driver.toFlow · .c)) "strIsUtf8"
-- JS and the LLVM wasm route: the printed module does not hold the alternative (it is
-- dead code there), so a program without a `Vec` of its own is not a SIMD module
def t36 : Unit → Bool := fun _ =>
  match Driver.compileJs utf8Program with
  | .ok js => (js.splitOn "strIsUtf8Vec").length == 1 && (js.splitOn "strIsUtf8").length > 1
  | .error _ => false
def t37 : Unit → Bool := fun _ =>
  match Driver.compileWasmC utf8Program with
  | .ok c => (c.splitOn "strIsUtf8Vec").length == 1 && (c.splitOn Backend.C.simd128Marker).length == 1
  | .error _ => false
-- the direct wasm backend: nothing calls it
def t38 : Unit → Bool := fun _ =>
  isOk (utf8Core >>= (Driver.toFlow · .wasm)) && !called (utf8Core >>= (Driver.toFlow · .wasm)) "strIsUtf8Vec"
-- a program that checks no UTF-8 gets neither function
def t39 : Unit → Bool := fun _ =>
  match Driver.frontend "export fun f(x: U64): U64 = x" with
    | .ok c => c.funcs.map (·.name) == ["f"]
    | .error _ => false

/-- Every check above, in order (each is a `Unit → Bool` so that it runs here, compiled). -/
def all : List (String × (Unit → Bool)) := [
  ("t1", t1),
  ("t2", t2),
  ("t3", t3),
  ("t4", t4),
  ("t5", t5),
  ("t6", t6),
  ("t7", t7),
  ("t8", t8),
  ("t9", t9),
  ("t10", t10),
  ("t11", t11),
  ("t12", t12),
  ("t13", t13),
  ("t14", t14),
  ("t15", t15),
  ("t16", t16),
  ("t17", t17),
  ("t18", t18),
  ("t19", t19),
  ("t20", t20),
  ("t21", t21),
  ("t22", t22),
  ("t23", t23),
  ("t24", t24),
  ("t25", t25),
  ("t26", t26),
  ("t27", t27),
  ("t28", t28),
  ("t29", t29),
  ("t30", t30),
  ("t31", t31),
  ("t32", t32),
  ("t33", t33),
  ("t34", t34),
  ("t35", t35),
  ("t36", t36),
  ("t37", t37),
  ("t38", t38),
  ("t39", t39)]

end NativeTest

def main : IO UInt32 := do
  let mut bad := 0
  for (name, t) in NativeTest.all do
    unless t () do
      IO.eprintln s!"FAIL: Clever/Tests/Native.lean: check {name}"
      bad := bad + 1
  if bad == 0 then IO.println s!"native alternatives: {NativeTest.all.length} checks, ALL OK"
  return (if bad == 0 then 0 else 1)
