module

@[expose] public section

/-!
Core definitions for the formal proof of R_4(6, 6) >= 685 via PGL(2, 683) on P^1(F_683).
Zero external dependencies; pure Lean 4 core kernel.
-/

namespace R466

def Q : Nat := 683
def TAU_MASK : Nat := 7937917272197292427189233687246062465571898521433173464486406785379586066751979384183048889033933552405410467759010757224062258634982138958661345996381851224470649744578239113079401015561785112536917284144
def TAU_MASK_BAD : Nat := 28003743312649767048927628931387178285694959903052336441698476880704034287184569190219679657915115083279020054241829555063833196924522013571482914750807665741158098790372358464681086353956032990253218075956
def INV_PACKED : Nat := 7220496895467865975735553204899968040183610524624828831676652073720169696844107333109538320742478408840659211532094451772525175983826320047835104395990351694703638043028983806467863233986504960240447403317550063503493920223765911907135933095097556866206290246199055508737892912895988841794416143610737507697790047200301996683636808645388475709556399660244625856912442306590546847658911383471781430075457627209290430014188070146799283406768063734526623759200467499443963716334087763937672283804476735402451054010689270888017317977195991892345938998011034502053518993195792769004733516586646227386311494030159614994093431507710204605331626143995418912373031834218112101192162979863232294081255693839033183575164484147867865742299043407982049622337542911795816977634790407839230798580981244697047512290586637538503869935605676897495018345158000921479912358269191443580956921477877443479787476239162504242954120478773287632240420542781247533640728757505229178942194710758367975347559350678812791761772599494568262754794276792759766580990809358319343513904918812586983069597481142680433602624731219744964970411850886135682357645801913816009212139164349324475043421759967239969998599612852045670189477984760035344672839368330252211065785266896327454376196353860298218729117117630136102981123750709801496034930311936486612365501639967488227754854254484958524142326898586899540659867834505333511803224761080040400228571806576481698677082410098266493552627088218598457027716811203997212531157975738973480081751513171365114004169142645016288003270370296335240514210831226048691926602817651082655441831537750604679235675822608039644022710740252414729938883942055884508229276527999671645266299198898462118994067323507317955872657223183886914407261311193733716322155784509131542545352770636267245169274133973440511439043895201442526339281818485126881244236939002138337133096397174927238047716929036302849353957014535643727105316767698234252420458383674620088717133106148427220683567861276120976377142492987184969344828854233199618089783295726200895060045306351857959936

abbrev Fq := Fin Q
abbrev V := Option Fq

def f0 : Fq := ⟨0, by decide⟩
def f1 : Fq := ⟨1, by decide⟩

@[inline] def tau (k : Nat) : Bool := ((TAU_MASK >>> k) &&& 1) == 1
@[inline] def tauBad (k : Nat) : Bool := ((TAU_MASK_BAD >>> k) &&& 1) == 1
@[inline] def invN (k : Nat) : Nat := (INV_PACKED >>> (10 * k)) &&& 1023
@[inline] def subN (a b : Nat) : Nat := if a >= b then a - b else a + Q - b
@[inline] def divN (a b : Nat) : Nat := (a * invN b) % Q

def fadd (a b : Fq) : Fq := ⟨(a.val + b.val) % Q, Nat.mod_lt _ (by decide)⟩
def fneg (a : Fq) : Fq := ⟨(Q - a.val) % Q, Nat.mod_lt _ (by decide)⟩
def fsub (a b : Fq) : Fq := ⟨(a.val + Q - b.val) % Q, Nat.mod_lt _ (by decide)⟩
def fmul (a b : Fq) : Fq := ⟨(a.val * b.val) % Q, Nat.mod_lt _ (by decide)⟩
def finv (a : Fq) : Fq := ⟨invN a.val % Q, Nat.mod_lt _ (by decide)⟩
def fdiv (a b : Fq) : Fq := fmul a (finv b)

/-- Cross-ratio of 4 points on P^1(F_Q) = Option (Fin Q), returning value in 0..Q-1.
    For distinct (a, b, c, d), cr(a, b, c, d) = ((d - b)(c - a)) / ((d - a)(c - b)) with standard
    projective limits when one point is none (infinity). -/
def cr (a b c d : V) : Fq :=
  match a, b, c, d with
  | none, some vb, some vc, some vd => fdiv (fsub vd vb) (fsub vc vb)
  | some va, none, some vc, some vd => fdiv (fsub vc va) (fsub vd va)
  | some va, some vb, none, some vd => fdiv (fsub vd vb) (fsub vd va)
  | some va, some vb, some vc, none => fdiv (fsub vc va) (fsub vc vb)
  | some va, some vb, some vc, some vd =>
      fdiv (fmul (fsub vd vb) (fsub vc va)) (fmul (fsub vd va) (fsub vc vb))
  | _, _, _, _ => f0

/-- The explicit 2-coloring of 4-tuples of vertices in V = P^1(F_Q). -/
def color4 (a b c d : V) : Bool := tau (cr a b c d).val

def Distinct4 (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def PairwiseDistinct6 (v1 v2 v3 v4 v5 v6 : V) : Prop :=
  v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧ v1 ≠ v6 ∧
  v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v2 ≠ v6 ∧
  v3 ≠ v4 ∧ v3 ≠ v5 ∧ v3 ≠ v6 ∧
  v4 ≠ v5 ∧ v4 ≠ v6 ∧
  v5 ≠ v6

/-- All 15 4-element subsets of {v1, v2, v3, v4, v5, v6} receive the same color c. -/
def AllSameColor6 (col : V → V → V → V → Bool) (v1 v2 v3 v4 v5 v6 : V) : Prop :=
  ∃ c : Bool,
    col v1 v2 v3 v4 = c ∧ col v1 v2 v3 v5 = c ∧ col v1 v2 v3 v6 = c ∧
    col v1 v2 v4 v5 = c ∧ col v1 v2 v4 v6 = c ∧ col v1 v2 v5 v6 = c ∧
    col v1 v3 v4 v5 = c ∧ col v1 v3 v4 v6 = c ∧ col v1 v3 v5 v6 = c ∧
    col v1 v4 v5 v6 = c ∧ col v2 v3 v4 v5 = c ∧ col v2 v3 v4 v6 = c ∧
    col v2 v3 v5 v6 = c ∧ col v2 v4 v5 v6 = c ∧ col v3 v4 v5 v6 = c

/-- Fast kernel-executable verifier for a fixed anchor x in 2..Q-1. -/
def checkPair (t : Nat → Bool) (x : Nat) (c : Bool) (y z : Nat) : Bool :=
  let c6 := t (divN y z)
  if c6 != c then true else
  let c9 := t (divN (subN y 1) (subN z 1))
  if c9 != c then true else
  let c12 := t (divN ((y * subN z 1) % Q) ((subN y 1 * z) % Q))
  if c12 != c then true else
  let c13 := t (divN (subN z x) (subN y x))
  if c13 != c then true else
  let c14 := t (divN ((y * subN z x) % Q) ((subN y x * z) % Q))
  if c14 != c then true else
  let c15 := t (divN ((subN y 1 * subN z x) % Q) ((subN y x * subN z 1) % Q))
  c15 != c

def checkYList (t : Nat → Bool) (x : Nat) (c : Bool) : List Nat → Bool
  | [] => true
  | y :: ys =>
    let rec go (zs : List Nat) : Bool :=
      match zs with
      | [] => true
      | z :: rest => if checkPair t x c y z then go rest else false
    if go ys then checkYList t x c ys else false

def filterY (t : Nat → Bool) (x : Nat) (c : Bool) (y : Nat) (acc : List Nat) : List Nat :=
  match y with
  | 0 => acc
  | y' + 1 =>
    if y' < 2 then acc
    else if y' == x then filterY t x c y' acc
    else
      let ok := t y' == c &&
                t (divN x y') == c &&
                t (divN (subN x 1) (subN y' 1)) == c &&
                t (divN ((x * subN y' 1) % Q) ((subN x 1 * y') % Q)) == c
      filterY t x c y' (if ok then y' :: acc else acc)

def checkX (t : Nat → Bool) (x : Nat) : Bool :=
  let c := t x
  let ys := filterY t x c Q []
  checkYList t x c ys

def REPS : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 59, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 108, 113, 118, 119, 124, 125, 134, 137, 138, 139, 140, 141, 144, 145, 146, 147, 151, 152, 160, 165, 168, 173, 174, 175, 176, 177, 181, 182, 183, 184, 199, 233, 237, 251, 252, 262]

end R466

end
