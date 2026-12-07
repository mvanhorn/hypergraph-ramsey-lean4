module

public import R466.Field

@[expose] public section

/-!
Soundness bridge from the fast kernel-executable checker `checkX` (across all S_3 reps `REPS`)
to the full Ramsey lower bound `∀ v1..v6 : V, PairwiseDistinct6 → ¬ AllSameColor6 color4 v1..v6`.
Pure Lean 4 core (no Mathlib, no native_decide, no sorry).
-/

namespace R466

/-! ### Symmetry helpers for PairwiseDistinct6 and AllSameColor6 -/

theorem pgl_distinct6 (g : PGLMap) {v1 v2 v3 v4 v5 v6 : V}
    (h : PairwiseDistinct6 v1 v2 v3 v4 v5 v6) :
    PairwiseDistinct6 (g.fn v1) (g.fn v2) (g.fn v3) (g.fn v4) (g.fn v5) (g.fn v6) := by
  rcases h with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  exact ⟨fun e => h12 (g.inj _ _ e), fun e => h13 (g.inj _ _ e), fun e => h14 (g.inj _ _ e),
         fun e => h15 (g.inj _ _ e), fun e => h16 (g.inj _ _ e), fun e => h23 (g.inj _ _ e),
         fun e => h24 (g.inj _ _ e), fun e => h25 (g.inj _ _ e), fun e => h26 (g.inj _ _ e),
         fun e => h34 (g.inj _ _ e), fun e => h35 (g.inj _ _ e), fun e => h36 (g.inj _ _ e),
         fun e => h45 (g.inj _ _ e), fun e => h46 (g.inj _ _ e), fun e => h56 (g.inj _ _ e)⟩

theorem pgl_allSameColor6 (g : PGLMap) {v1 v2 v3 v4 v5 v6 : V}
    (hd : PairwiseDistinct6 v1 v2 v3 v4 v5 v6)
    (hs : AllSameColor6 color4 v1 v2 v3 v4 v5 v6) :
    AllSameColor6 color4 (g.fn v1) (g.fn v2) (g.fn v3) (g.fn v4) (g.fn v5) (g.fn v6) := by
  rcases hd with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  rcases hs with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  have pc : ∀ a b d e, Distinct4 a b d e → color4 (g.fn a) (g.fn b) (g.fn d) (g.fn e) = color4 a b d e := by
    intro a b d e h4; simp only [color4, g.pres_cr a b d e h4]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc _ _ _ _ ⟨h12, h13, h14, h23, h24, h34⟩]; exact e1
  · rw [pc _ _ _ _ ⟨h12, h13, h15, h23, h25, h35⟩]; exact e2
  · rw [pc _ _ _ _ ⟨h12, h13, h16, h23, h26, h36⟩]; exact e3
  · rw [pc _ _ _ _ ⟨h12, h14, h15, h24, h25, h45⟩]; exact e4
  · rw [pc _ _ _ _ ⟨h12, h14, h16, h24, h26, h46⟩]; exact e5
  · rw [pc _ _ _ _ ⟨h12, h15, h16, h25, h26, h56⟩]; exact e6
  · rw [pc _ _ _ _ ⟨h13, h14, h15, h34, h35, h45⟩]; exact e7
  · rw [pc _ _ _ _ ⟨h13, h14, h16, h34, h36, h46⟩]; exact e8
  · rw [pc _ _ _ _ ⟨h13, h15, h16, h35, h36, h56⟩]; exact e9
  · rw [pc _ _ _ _ ⟨h14, h15, h16, h45, h46, h56⟩]; exact e10
  · rw [pc _ _ _ _ ⟨h23, h24, h25, h34, h35, h45⟩]; exact e11
  · rw [pc _ _ _ _ ⟨h23, h24, h26, h34, h36, h46⟩]; exact e12
  · rw [pc _ _ _ _ ⟨h23, h25, h26, h35, h36, h56⟩]; exact e13
  · rw [pc _ _ _ _ ⟨h24, h25, h26, h45, h46, h56⟩]; exact e14
  · rw [pc _ _ _ _ ⟨h34, h35, h36, h45, h46, h56⟩]; exact e15

theorem distinct6_swap12 {v1 v2 v3 v4 v5 v6 : V} (h : PairwiseDistinct6 v1 v2 v3 v4 v5 v6) :
    PairwiseDistinct6 v2 v1 v3 v4 v5 v6 := by
  rcases h with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  exact ⟨h12.symm, h23, h24, h25, h26, h13, h14, h15, h16, h34, h35, h36, h45, h46, h56⟩

theorem distinct6_swap23 {v1 v2 v3 v4 v5 v6 : V} (h : PairwiseDistinct6 v1 v2 v3 v4 v5 v6) :
    PairwiseDistinct6 v1 v3 v2 v4 v5 v6 := by
  rcases h with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  exact ⟨h13, h12, h14, h15, h16, h23.symm, h34, h35, h36, h24, h25, h26, h45, h46, h56⟩

theorem distinct6_swap56 {v1 v2 v3 v4 v5 v6 : V} (h : PairwiseDistinct6 v1 v2 v3 v4 v5 v6) :
    PairwiseDistinct6 v1 v2 v3 v4 v6 v5 := by
  rcases h with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  exact ⟨h12, h13, h14, h16, h15, h23, h24, h26, h25, h34, h36, h35, h46, h45, h56.symm⟩

theorem allSameColor6_swap12 {v1 v2 v3 v4 v5 v6 : V}
    (hd : PairwiseDistinct6 v1 v2 v3 v4 v5 v6)
    (hs : AllSameColor6 color4 v1 v2 v3 v4 v5 v6) :
    AllSameColor6 color4 v2 v1 v3 v4 v5 v6 := by
  rcases hd with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  rcases hs with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, e11, e12, e13, e14, e7, e8, e9, e10, e15⟩
  · rw [color4_swap12 ⟨h12, h13, h14, h23, h24, h34⟩]; exact e1
  · rw [color4_swap12 ⟨h12, h13, h15, h23, h25, h35⟩]; exact e2
  · rw [color4_swap12 ⟨h12, h13, h16, h23, h26, h36⟩]; exact e3
  · rw [color4_swap12 ⟨h12, h14, h15, h24, h25, h45⟩]; exact e4
  · rw [color4_swap12 ⟨h12, h14, h16, h24, h26, h46⟩]; exact e5
  · rw [color4_swap12 ⟨h12, h15, h16, h25, h26, h56⟩]; exact e6

theorem allSameColor6_swap23 {v1 v2 v3 v4 v5 v6 : V}
    (hd : PairwiseDistinct6 v1 v2 v3 v4 v5 v6)
    (hs : AllSameColor6 color4 v1 v2 v3 v4 v5 v6) :
    AllSameColor6 color4 v1 v3 v2 v4 v5 v6 := by
  rcases hd with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  rcases hs with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  refine ⟨c, ?_, ?_, ?_, e7, e8, e9, e4, e5, e6, e10, ?_, ?_, ?_, e15, e14⟩
  · rw [color4_swap23 ⟨h12, h13, h14, h23, h24, h34⟩]; exact e1
  · rw [color4_swap23 ⟨h12, h13, h15, h23, h25, h35⟩]; exact e2
  · rw [color4_swap23 ⟨h12, h13, h16, h23, h26, h36⟩]; exact e3
  · rw [color4_swap12 ⟨h23, h24, h25, h34, h35, h45⟩]; exact e11
  · rw [color4_swap12 ⟨h23, h24, h26, h34, h36, h46⟩]; exact e12
  · rw [color4_swap12 ⟨h23, h25, h26, h35, h36, h56⟩]; exact e13

theorem allSameColor6_swap56 {v1 v2 v3 v4 v5 v6 : V}
    (hd : PairwiseDistinct6 v1 v2 v3 v4 v5 v6)
    (hs : AllSameColor6 color4 v1 v2 v3 v4 v5 v6) :
    AllSameColor6 color4 v1 v2 v3 v4 v6 v5 := by
  rcases hd with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  rcases hs with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  refine ⟨c, e1, e3, e2, e5, e4, ?_, e8, e7, ?_, ?_, e12, e11, ?_, ?_, ?_⟩
  · rw [color4_swap34 ⟨h12, h15, h16, h25, h26, h56⟩]; exact e6
  · rw [color4_swap34 ⟨h13, h15, h16, h35, h36, h56⟩]; exact e9
  · rw [color4_swap34 ⟨h14, h15, h16, h45, h46, h56⟩]; exact e10
  · rw [color4_swap34 ⟨h23, h25, h26, h35, h36, h56⟩]; exact e13
  · rw [color4_swap34 ⟨h24, h25, h26, h45, h46, h56⟩]; exact e14
  · rw [color4_swap34 ⟨h34, h35, h36, h45, h46, h56⟩]; exact e15

/-! ### Exact correspondence between color4 on (none, some 0, some 1, some x, some y, some z) and tau/divN/subN -/

theorem color4_anchor_one (a : Fq) :
    color4 none (some f0) (some f1) (some a) = tau a.val := by
  simp only [color4, cr, fsub_zero, fdiv_one]

theorem color4_anchor_inf_zero {a b : Fq} (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (hab : a ≠ b) :
    color4 none (some f0) (some a) (some b) = tau (divN a.val b.val) := by
  have hd : Distinct4 none (some f0) (some a) (some b) := by
    refine ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), ?_, ?_, ?_⟩
    · intro h; injection h with h1; have : a.val = 0 := congrArg Fin.val h1.symm; omega
    · intro h; injection h with h1; have : b.val = 0 := congrArg Fin.val h1.symm; omega
    · intro h; injection h with h1; exact hab h1
  rw [← color4_swap34 hd]
  simp only [color4, cr, fsub_zero, fdiv_eq_divN]

theorem color4_anchor_inf_one {a b : Fq} (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (hab : a ≠ b) :
    color4 none (some f1) (some a) (some b) = tau (divN (subN a.val 1) (subN b.val 1)) := by
  have hd : Distinct4 none (some f1) (some a) (some b) := by
    refine ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), ?_, ?_, ?_⟩
    · intro h; injection h with h1; have : a.val = 1 := congrArg Fin.val h1.symm; omega
    · intro h; injection h with h1; have : b.val = 1 := congrArg Fin.val h1.symm; omega
    · intro h; injection h with h1; exact hab h1
  rw [← color4_swap34 hd]
  simp only [color4, cr, fdiv_eq_divN, fsub_eq_subN, f1]

theorem color4_anchor_zero_one {a b : Fq} (_ha : 2 ≤ a.val) (_hb : 2 ≤ b.val) (_hab : a ≠ b) :
    color4 (some f0) (some f1) (some a) (some b) =
    tau (divN ((a.val * subN b.val 1) % Q) ((subN a.val 1 * b.val) % Q)) := by
  simp only [color4, cr, fsub_zero, fdiv_eq_divN, fmul, fsub_eq_subN, f1]
  rw [Nat.mul_comm (subN b.val 1) a.val, Nat.mul_comm b.val (subN a.val 1)]

theorem color4_anchor_inf_xyz (x y z : Fq) :
    color4 none (some x) (some y) (some z) = tau (divN (subN z.val x.val) (subN y.val x.val)) := by
  simp only [color4, cr, fdiv_eq_divN, fsub_eq_subN]

theorem color4_anchor_zero_xyz (x y z : Fq) :
    color4 (some f0) (some x) (some y) (some z) =
    tau (divN ((y.val * subN z.val x.val) % Q) ((subN y.val x.val * z.val) % Q)) := by
  simp only [color4, cr, fsub_zero, fdiv_eq_divN, fmul, fsub_eq_subN]
  rw [Nat.mul_comm (subN z.val x.val) y.val, Nat.mul_comm z.val (subN y.val x.val)]

theorem color4_anchor_one_xyz (x y z : Fq) :
    color4 (some f1) (some x) (some y) (some z) =
    tau (divN ((subN y.val 1 * subN z.val x.val) % Q) ((subN y.val x.val * subN z.val 1) % Q)) := by
  simp only [color4, cr, fdiv_eq_divN, fmul, fsub_eq_subN, f1]
  rw [Nat.mul_comm (subN z.val x.val) (subN y.val 1), Nat.mul_comm (subN z.val 1) (subN y.val x.val)]

/-! ### Structural soundness of filterY, checkYList, and checkX -/

inductive Before (y z : Nat) : List Nat → Prop
  | head (ys : List Nat) : z ∈ ys → Before y z (y :: ys)
  | tail (a : Nat) (ys : List Nat) : Before y z ys → Before y z (a :: ys)

theorem before_append_left {y z : Nat} {l1 l2 : List Nat} (h : Before y z l1) :
    Before y z (l1 ++ l2) := by
  induction h with
  | head ys hz => exact Before.head (ys ++ l2) (List.mem_append_left l2 hz)
  | tail a ys _ ih => exact Before.tail a (ys ++ l2) ih

theorem before_append_right {y z : Nat} {l1 l2 : List Nat} (h : Before y z l2) :
    Before y z (l1 ++ l2) := by
  induction l1 with
  | nil => exact h
  | cons a t ih => exact Before.tail a (t ++ l2) ih

theorem before_of_mem_append {y z : Nat} {l1 l2 : List Nat} (hy : y ∈ l1) (hz : z ∈ l2) :
    Before y z (l1 ++ l2) := by
  induction l1 with
  | nil => cases hy
  | cons a t ih =>
    cases hy with
    | head => exact Before.head (t ++ l2) (List.mem_append_right t hz)
    | tail _ ht => exact Before.tail a (t ++ l2) (ih ht)

def yOk (t : Nat → Bool) (x : Nat) (c : Bool) (y : Nat) : Bool :=
  t y == c &&
  t (divN x y) == c &&
  t (divN (subN x 1) (subN y 1)) == c &&
  t (divN ((x * subN y 1) % Q) ((subN x 1 * y) % Q)) == c

theorem filterY_append (t : Nat → Bool) (x : Nat) (c : Bool) :
    ∀ (n : Nat) (acc : List Nat), filterY t x c n acc = filterY t x c n [] ++ acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ m ih =>
    intro acc
    simp only [filterY]
    split
    · rfl
    · split
      · exact ih acc
      · split
        · rw [ih, ih [m], List.append_assoc]; rfl
        · exact ih acc

theorem filterY_mem (t : Nat → Bool) (x : Nat) (c : Bool) :
    ∀ (n : Nat) (y : Nat), 2 ≤ y → y < n → y ≠ x → yOk t x c y = true →
      y ∈ filterY t x c n [] := by
  intro n
  induction n with
  | zero => intro y _ hlt; omega
  | succ m ih =>
    intro y hy hlt hne hok
    simp only [filterY]
    have hm2 : ¬ (m < 2) := by omega
    simp only [hm2, ite_false]
    by_cases hmx : (m == x) = true
    · simp only [hmx, ite_true]
      have heq : m = x := eq_of_beq hmx
      exact ih y hy (by omega) hne hok
    · simp only [hmx, Bool.false_eq_true, ite_false]
      by_cases hym : y = m
      · subst hym
        have hok' : (t y == c && t (divN x y) == c &&
                     t (divN (subN x 1) (subN y 1)) == c &&
                     t (divN ((x * subN y 1) % Q) ((subN x 1 * y) % Q)) == c) = true := hok
        simp only [hok', ite_true]
        rw [filterY_append]
        exact List.mem_append_right _ (List.Mem.head [])
      · rw [filterY_append]
        exact List.mem_append_left _ (ih y hy (by omega) hne hok)

theorem filterY_before (t : Nat → Bool) (x : Nat) (c : Bool) :
    ∀ (n : Nat) (y z : Nat), 2 ≤ y → y < z → z < n → y ≠ x → z ≠ x →
      yOk t x c y = true → yOk t x c z = true →
      Before y z (filterY t x c n []) := by
  intro n
  induction n with
  | zero => intro y z _ _ hlt; omega
  | succ m ih =>
    intro y z hy hyz hlt hny hnz hoky hokz
    simp only [filterY]
    have hm2 : ¬ (m < 2) := by omega
    simp only [hm2, ite_false]
    by_cases hmx : (m == x) = true
    · simp only [hmx, ite_true]
      have heq : m = x := eq_of_beq hmx
      exact ih y z hy hyz (by omega) hny hnz hoky hokz
    · simp only [hmx, Bool.false_eq_true, ite_false]
      by_cases hzm : z = m
      · subst hzm
        have hokz' : (t z == c && t (divN x z) == c &&
                      t (divN (subN x 1) (subN z 1)) == c &&
                      t (divN ((x * subN z 1) % Q) ((subN x 1 * z) % Q)) == c) = true := hokz
        simp only [hokz', ite_true]
        rw [filterY_append]
        exact before_of_mem_append (filterY_mem t x c z y hy hyz hny hoky) (List.Mem.head [])
      · rw [filterY_append]
        exact before_append_left (ih y z hy hyz (by omega) hny hnz hoky hokz)

theorem checkYList_go_mem (t : Nat → Bool) (x : Nat) (c : Bool) (y : Nat) :
    ∀ (zs : List Nat), checkYList.go t x c y zs = true →
      ∀ z, z ∈ zs → checkPair t x c y z = true := by
  intro zs
  induction zs with
  | nil => intro _ z hz; cases hz
  | cons a rest ih =>
    intro h z hz
    simp only [checkYList.go] at h
    cases hpa : checkPair t x c y a with
    | false => simp [hpa] at h
    | true =>
      simp [hpa] at h
      cases hz with
      | head => exact hpa
      | tail _ hr => exact ih h z hr

theorem checkYList_sound (t : Nat → Bool) (x : Nat) (c : Bool) :
    ∀ (ys : List Nat), checkYList t x c ys = true →
      ∀ y z, Before y z ys → checkPair t x c y z = true := by
  intro ys
  induction ys with
  | nil => intro _ y z hb; cases hb
  | cons a rest ih =>
    intro h y z hb
    simp only [checkYList] at h
    cases hgo : checkYList.go t x c a rest with
    | false => simp [hgo] at h
    | true =>
      simp [hgo] at h
      cases hb with
      | head _ hz => exact checkYList_go_mem t x c a rest hgo z hz
      | tail _ _ hbr => exact ih h y z hbr

theorem checkX_sound {x y z : Fq}
    (hx : 2 ≤ x.val) (hy : 2 ≤ y.val) (hz : 2 ≤ z.val)
    (hxy : y ≠ x) (hxz : z ≠ x) (hyz : y.val < z.val)
    (hchk : checkX tau x.val = true) :
    ¬ AllSameColor6 color4 none (some f0) (some f1) (some x) (some y) (some z) := by
  intro hall
  rcases hall with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  have hc : tau x.val = c := by rw [← color4_anchor_one x]; exact e1
  have hxy' : x ≠ y := fun h => hxy h.symm
  have hxz' : x ≠ z := fun h => hxz h.symm
  have hyz' : y ≠ z := fun h => by subst h; omega
  have hoky : yOk tau x.val (tau x.val) y.val = true := by
    rw [hc]
    simp only [yOk, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← color4_anchor_one y]; exact e2
    · rw [← color4_anchor_inf_zero hx hy hxy']; exact e4
    · rw [← color4_anchor_inf_one hx hy hxy']; exact e7
    · rw [← color4_anchor_zero_one hx hy hxy']; exact e11
  have hokz : yOk tau x.val (tau x.val) z.val = true := by
    rw [hc]
    simp only [yOk, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [← color4_anchor_one z]; exact e3
    · rw [← color4_anchor_inf_zero hx hz hxz']; exact e5
    · rw [← color4_anchor_inf_one hx hz hxz']; exact e8
    · rw [← color4_anchor_zero_one hx hz hxz']; exact e12
  have hbef : Before y.val z.val (filterY tau x.val (tau x.val) Q []) :=
    filterY_before tau x.val (tau x.val) Q y.val z.val hy hyz z.isLt
      (fun h => hxy (Fin.ext h)) (fun h => hxz (Fin.ext h)) hoky hokz
  have hpair : checkPair tau x.val (tau x.val) y.val z.val = true :=
    checkYList_sound tau x.val (tau x.val) _ hchk y.val z.val hbef
  have hc6  : tau (divN y.val z.val) = c := by rw [← color4_anchor_inf_zero hy hz hyz']; exact e6
  have hc9  : tau (divN (subN y.val 1) (subN z.val 1)) = c := by rw [← color4_anchor_inf_one hy hz hyz']; exact e9
  have hc12 : tau (divN ((y.val * subN z.val 1) % Q) ((subN y.val 1 * z.val) % Q)) = c := by
    rw [← color4_anchor_zero_one hy hz hyz']; exact e13
  have hc13 : tau (divN (subN z.val x.val) (subN y.val x.val)) = c := by
    rw [← color4_anchor_inf_xyz x y z]; exact e10
  have hc14 : tau (divN ((y.val * subN z.val x.val) % Q) ((subN y.val x.val * z.val) % Q)) = c := by
    rw [← color4_anchor_zero_xyz x y z]; exact e14
  have hc15 : tau (divN ((subN y.val 1 * subN z.val x.val) % Q) ((subN y.val x.val * subN z.val 1) % Q)) = c := by
    rw [← color4_anchor_one_xyz x y z]; exact e15
  simp only [checkPair, hc, hc6, hc9, hc12, hc13, hc14, hc15, bne_self_eq_false, Bool.false_eq_true, ite_false] at hpair

/-! ### S_3 reduction: every x in 2..Q-1 maps into REPS by permuting {none, some 0, some 1} -/

def inReps (k : Nat) : Bool := REPS.contains k

def s3Covered (k : Nat) : Bool :=
  if k < 2 then true
  else
    let k1 := invN k
    let k2 := subN 1 k
    let k3 := invN k2
    let k4 := subN 1 k1
    let k5 := invN k4
    inReps k || inReps k1 || inReps k2 || inReps k3 || inReps k4 || inReps k5

theorem all_s3_covered : ∀ k, k < Q → s3Covered k = true :=
  checkAll_true (n := Q) (p := s3Covered) (by decide +kernel)

/-- Given a canonical 6-clique (none, some 0, some 1, some x, some y, some z) and `all_reps_ok`,
    derive a contradiction by applying whichever S_3 anchor permutation sends x into REPS. -/
theorem canonical_no_mono6
    (hreps : ∀ r, r ∈ REPS → checkX tau r = true)
    {x y z : Fq}
    (hd : PairwiseDistinct6 none (some f0) (some f1) (some x) (some y) (some z))
    (hs : AllSameColor6 color4 none (some f0) (some f1) (some x) (some y) (some z)) :
    False := by
  -- Helper: once we have a canonical 6-clique with anchor r in REPS, order (y, z) and apply checkX_sound
  have finish : ∀ (r u w : Fq),
      r.val ∈ REPS →
      PairwiseDistinct6 none (some f0) (some f1) (some r) (some u) (some w) →
      AllSameColor6 color4 none (some f0) (some f1) (some r) (some u) (some w) →
      False := by
    intro r u w hr hd' hs'
    have hge2 : ∀ a : Fq, some f0 ≠ some a → some f1 ≠ some a → 2 ≤ a.val := by
      intro a h0 h1
      have ha0 : a.val ≠ 0 := fun e => h0 (congrArg some (Fin.ext e.symm))
      have ha1 : a.val ≠ 1 := fun e => h1 (congrArg some (Fin.ext e.symm))
      omega
    have hr2 : 2 ≤ r.val := hge2 r hd'.2.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.2.1
    have hu2 : 2 ≤ u.val := hge2 u hd'.2.2.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.2.2.1
    have hw2 : 2 ≤ w.val := hge2 w hd'.2.2.2.2.2.2.2.2.1 hd'.2.2.2.2.2.2.2.2.2.2.2.1
    have hru : u ≠ r := fun e => hd'.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg some e.symm)
    have hrw : w ≠ r := fun e => hd'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg some e.symm)
    have huw : u ≠ w := fun e => hd'.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg some e)
    have hchk : checkX tau r.val = true := hreps r.val hr
    by_cases hlt : u.val < w.val
    · exact checkX_sound hr2 hu2 hw2 hru hrw hlt hchk hs'
    · have hlt' : w.val < u.val := by
        have hne : u.val ≠ w.val := fun e => huw (Fin.ext e)
        omega
      exact checkX_sound hr2 hw2 hu2 hrw hru hlt' hchk (allSameColor6_swap56 hd' hs')

  -- Helper: apply a PGLMap that sends (v1, v2, v3) to (none, some 0, some 1) to any permutation of {none, some 0, some 1}
  have step_inv : ∀ (a b c : Fq),
      PairwiseDistinct6 none (some f0) (some f1) (some a) (some b) (some c) →
      AllSameColor6 color4 none (some f0) (some f1) (some a) (some b) (some c) →
      ∃ b' c' : Fq,
        PairwiseDistinct6 none (some f0) (some f1) (some (finv a)) (some b') (some c') ∧
        AllSameColor6 color4 none (some f0) (some f1) (some (finv a)) (some b') (some c') := by
    intro a b c hd1 hs1
    -- Swap first two anchors (none, some 0) -> (some 0, none), then apply recip!
    have hd2 := distinct6_swap12 hd1
    have hs2 := allSameColor6_swap12 hd1 hs1
    have hd3 := pgl_distinct6 PGLMap.mkRecip hd2
    have hs3 := pgl_allSameColor6 PGLMap.mkRecip hd2 hs2
    have ha0 : a ≠ f0 := fun e => hd1.2.2.2.2.2.2.1 (congrArg some e.symm)
    have hb0 : b ≠ f0 := fun e => hd1.2.2.2.2.2.2.2.1 (congrArg some e.symm)
    have hc0 : c ≠ f0 := fun e => hd1.2.2.2.2.2.2.2.2.1 (congrArg some e.symm)
    have hf1 : finv f1 = f1 := by decide
    have h1ne0 : f1 ≠ f0 := fone_ne_zero
    simp only [PGLMap.mkRecip, recip, ite_true, ite_false, ha0, hb0, hc0, h1ne0, hf1] at hd3 hs3
    exact ⟨finv b, finv c, hd3, hs3⟩

  have step_sub : ∀ (a b c : Fq),
      PairwiseDistinct6 none (some f0) (some f1) (some a) (some b) (some c) →
      AllSameColor6 color4 none (some f0) (some f1) (some a) (some b) (some c) →
      ∃ b' c' : Fq,
        PairwiseDistinct6 none (some f0) (some f1) (some (fsub f1 a)) (some b') (some c') ∧
        AllSameColor6 color4 none (some f0) (some f1) (some (fsub f1 a)) (some b') (some c') := by
    intro a b c hd1 hs1
    -- Swap anchors 2 & 3: (none, some 0, some 1) -> (none, some 1, some 0), then apply z ↦ 1 - z = trans 1 ∘ scale (-1)!
    have hd2 := distinct6_swap23 hd1
    have hs2 := allSameColor6_swap23 hd1 hs1
    have hm1 : fneg f1 ≠ f0 := by decide
    let g := (PGLMap.mkTrans f1).comp (PGLMap.mkScale (fneg f1) hm1)
    have hd3 := pgl_distinct6 g hd2
    have hs3 := pgl_allSameColor6 g hd2 hs2
    have hmap : ∀ u : Fq, g.fn (some u) = some (fsub f1 u) := by
      intro u
      simp only [g, PGLMap.comp, PGLMap.mkTrans, PGLMap.mkScale, trans, scale]
      rw [fneg_mul, fone_mul, fadd_comm, ← fsub_eq_add_neg]
    have hmap_none : g.fn none = none := rfl
    have hmap0 : g.fn (some f0) = some f1 := by rw [hmap, fsub_zero]
    have hmap1 : g.fn (some f1) = some f0 := by rw [hmap, fsub_self]
    rw [hmap_none, hmap1, hmap0, hmap a, hmap b, hmap c] at hd3 hs3
    exact ⟨fsub f1 b, fsub f1 c, hd3, hs3⟩

  -- Now inspect which of the 6 S_3 conjugates of x is in REPS!
  have hx2 : 2 ≤ x.val := by
    have h0 : x.val ≠ 0 := fun e => hd.2.2.2.2.2.2.1 (congrArg some (Fin.ext e.symm))
    have h1 : x.val ≠ 1 := fun e => hd.2.2.2.2.2.2.2.2.2.1 (congrArg some (Fin.ext e.symm))
    omega
  have hcov := all_s3_covered x.val x.isLt
  have hlt2 : ¬ (x.val < 2) := by omega
  simp only [s3Covered, hlt2, ite_false, Bool.or_eq_true, inReps, List.contains_eq_mem, decide_eq_true_eq] at hcov
  have hfinv_val : ∀ u : Fq, (finv u).val = invN u.val := by
    intro u; simp only [finv]; exact Nat.mod_eq_of_lt (invN_lt u)
  have hfsub1_val : ∀ u : Fq, (fsub f1 u).val = subN 1 u.val := by
    intro u; exact fsub_eq_subN f1 u
  rcases hcov with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact finish x y z h0 hd hs
  · rcases step_inv x y z hd hs with ⟨y1, z1, hd1, hs1⟩
    exact finish (finv x) y1 z1 (by rw [hfinv_val]; exact h1) hd1 hs1
  · rcases step_sub x y z hd hs with ⟨y1, z1, hd1, hs1⟩
    exact finish (fsub f1 x) y1 z1 (by rw [hfsub1_val]; exact h2) hd1 hs1
  · rcases step_sub x y z hd hs with ⟨y1, z1, hd1, hs1⟩
    rcases step_inv (fsub f1 x) y1 z1 hd1 hs1 with ⟨y2, z2, hd2, hs2⟩
    exact finish (finv (fsub f1 x)) y2 z2 (by rw [hfinv_val, hfsub1_val]; exact h3) hd2 hs2
  · rcases step_inv x y z hd hs with ⟨y1, z1, hd1, hs1⟩
    rcases step_sub (finv x) y1 z1 hd1 hs1 with ⟨y2, z2, hd2, hs2⟩
    exact finish (fsub f1 (finv x)) y2 z2 (by rw [hfsub1_val, hfinv_val]; exact h4) hd2 hs2
  · rcases step_inv x y z hd hs with ⟨y1, z1, hd1, hs1⟩
    rcases step_sub (finv x) y1 z1 hd1 hs1 with ⟨y2, z2, hd2, hs2⟩
    rcases step_inv (fsub f1 (finv x)) y2 z2 hd2 hs2 with ⟨y3, z3, hd3, hs3⟩
    exact finish (finv (fsub f1 (finv x))) y3 z3 (by rw [hfinv_val, hfsub1_val, hfinv_val]; exact h5) hd3 hs3

/-- Master reduction: if `checkX tau r = true` for all `r ∈ REPS`, then NO 6-subset of V = P^1(F_Q)
    is monochromatic under `color4`. -/
theorem no_mono6_of_all_reps
    (hreps : ∀ r, r ∈ REPS → checkX tau r = true)
    (v1 v2 v3 v4 v5 v6 : V)
    (hd : PairwiseDistinct6 v1 v2 v3 v4 v5 v6) :
    ¬ AllSameColor6 color4 v1 v2 v3 v4 v5 v6 := by
  intro hs
  rcases pgl_normalize v1 v2 v3 hd.1 hd.2.1 hd.2.2.2.2.2.1 with ⟨g, hg1, hg2, hg3⟩
  have hd' := pgl_distinct6 g hd
  have hs' := pgl_allSameColor6 g hd hs
  rw [hg1, hg2, hg3] at hd' hs'
  cases h4 : g.fn v4 with
  | none => exact hd'.2.2.1 h4.symm
  | some x =>
    cases h5 : g.fn v5 with
    | none => exact hd'.2.2.2.1 h5.symm
    | some y =>
      cases h6 : g.fn v6 with
      | none => exact hd'.2.2.2.2.1 h6.symm
      | some z =>
        rw [h4, h5, h6] at hd' hs'
        exact canonical_no_mono6 hreps hd' hs'

end R466

end
