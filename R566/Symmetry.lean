module

public import R566.Defs

@[expose] public section

namespace R566

theorem hQ_pos : 0 < Q := by decide
theorem hQ_ge4 : 4 <= Q := by decide
theorem hK_le4 : K <= 4 := by decide
theorem hN_eq : N = Q + K := by decide
theorem invN_one : invN 1 = 1 := by decide

def checkInvTable : Bool :=
  (List.range Q).all fun x =>
    if x == 0 then true else (x * invN x) % Q == 1 && invN x < Q && invN x > 0

theorem inv_table_ok : checkInvTable = true := by decide +kernel
theorem inv4_ok : checkInv4 = true := by decide +kernel
theorem inv3_ok : checkInv3 = true := by decide +kernel

theorem mul_invN {x : Nat} (hx0 : x ≠ 0) (hx : x < Q) : (x * invN x) % Q = 1 := by
  have h1 := List.all_eq_true.mp inv_table_ok x (List.mem_range.mpr hx)
  have hne : (x == 0) = false := beq_false_of_ne hx0
  rw [hne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
  exact beq_iff_eq.mp h1.1.1

theorem invN_lt {x : Nat} (hx0 : x ≠ 0) (hx : x < Q) : invN x < Q := by
  have h1 := List.all_eq_true.mp inv_table_ok x (List.mem_range.mpr hx)
  have hne : (x == 0) = false := beq_false_of_ne hx0
  rw [hne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1.2

theorem invN_pos {x : Nat} (hx0 : x ≠ 0) (hx : x < Q) : 0 < invN x := by
  have h1 := List.all_eq_true.mp inv_table_ok x (List.mem_range.mpr hx)
  have hne : (x == 0) = false := beq_false_of_ne hx0
  rw [hne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.2

-- Insertion sort permutation invariance -> manifest S_5 symmetry of `color5`
theorem insNat_comm (x y : Nat) (l : List Nat) :
    insNat x (insNat y l) = insNat y (insNat x l) := by
  induction l with
  | nil =>
    unfold insNat
    by_cases hxy : x <= y <;> by_cases hyx : y <= x
    · have : x = y := Nat.le_antisymm hxy hyx; subst this; simp
    · simp [insNat, hxy, hyx]
    · simp [insNat, hxy, hyx]
    · omega
  | cons z zs ih =>
    unfold insNat
    by_cases hxz : x <= z <;> by_cases hyz : y <= z
    · simp only [hxz, hyz, ↓reduceIte, insNat]
      by_cases hxy : x <= y <;> by_cases hyx : y <= x
      · have : x = y := Nat.le_antisymm hxy hyx; subst this; simp
      · simp [hxy, hyx]
      · simp [hxy, hyx]
      · omega
    · have hxy : x <= y := by omega
      have hyx : ¬(y <= x) := by omega
      simp [hxz, hyz, hxy, hyx, insNat]
    · have hyx : y <= x := by omega
      have hxy : ¬(x <= y) := by omega
      simp [hxz, hyz, hxy, hyx, insNat]
    · simp [hxz, hyz, insNat, ih]

theorem sortList_swap01 (a b : Nat) (l : List Nat) : sortList (a :: b :: l) = sortList (b :: a :: l) := by
  simp only [sortList]; exact insNat_comm a b (sortList l)
theorem sortList_swap12 (a b c : Nat) (l : List Nat) : sortList (a :: b :: c :: l) = sortList (a :: c :: b :: l) := by
  simp only [sortList]; rw [insNat_comm b c (sortList l)]
theorem sortList_swap23 (a b c d : Nat) (l : List Nat) : sortList (a :: b :: c :: d :: l) = sortList (a :: b :: d :: c :: l) := by
  simp only [sortList]; rw [insNat_comm c d (sortList l)]
theorem sortList_swap34 (a b c d e : Nat) (l : List Nat) : sortList (a :: b :: c :: d :: e :: l) = sortList (a :: b :: c :: e :: d :: l) := by
  simp only [sortList]; rw [insNat_comm d e (sortList l)]

/-- Adjacent transposition generators of S_5 preserve `color5` (proving `color5` is an undirected 5-hypergraph coloring). -/
theorem color5_swap01 (a b c d e : V) : color5 a b c d e = color5 b a c d e := by unfold color5; rw [sortList_swap01]
theorem color5_swap12 (a b c d e : V) : color5 a b c d e = color5 a c b d e := by unfold color5; rw [sortList_swap12]
theorem color5_swap23 (a b c d e : V) : color5 a b c d e = color5 a b d c e := by unfold color5; rw [sortList_swap23]
theorem color5_swap34 (a b c d e : V) : color5 a b c d e = color5 a b c e d := by unfold color5; rw [sortList_swap34]

theorem sortList_sorted5 {a b c d e : Nat}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    sortList [a, b, c, d, e] = [a, b, c, d, e] := by
  have h1' : a <= b := by omega
  have h2' : b <= c := by omega
  have h3' : c <= d := by omega
  have h4' : d <= e := by omega
  simp [sortList, insNat, h1', h2', h3', h4']

-- Modular arithmetic over F_Q
theorem subN_lt {a b : Nat} (ha : a < Q) (hb : b < Q) : subN a b < Q := by unfold subN; split <;> omega

theorem subN_add_right {x y : Nat} (hx : x < Q) (hy : y < Q) : (subN x y + y) % Q = x := by
  unfold subN; split
  · have : x - y + y = x := by omega
    rw [this, Nat.mod_eq_of_lt hx]
  · have : x + Q - y + y = x + Q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem subN_ne_zero {a b : Nat} (ha : a < Q) (hb : b < Q) (hne : a ≠ b) : subN a b ≠ 0 := by
  unfold subN; split <;> omega

theorem add_cancel_mod {x y t : Nat} (hx : x < Q) (hy : y < Q) (h : (x + t) % Q = (y + t) % Q) : x = y := by
  have h1 : ((x + t) % Q + (Q - t % Q)) % Q = ((y + t) % Q + (Q - t % Q)) % Q := by rw [h]
  have hc : ∀ z : Nat, z < Q → ((z + t) % Q + (Q - t % Q)) % Q = z := by
    intro z hz
    have htm : t % Q < Q := Nat.mod_lt _ hQ_pos
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv := Nat.div_add_mod t Q
    have hcomm : Q * (t / Q) = (t / Q) * Q := Nat.mul_comm Q (t / Q)
    have hsum : z + t + (Q - t % Q) = z + Q + (t / Q) * Q := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  rw [hc x hx, hc y hy] at h1; exact h1

theorem mul_cancel_mod {c x y : Nat} (hc0 : c ≠ 0) (hc : c < Q) (hx : x < Q) (hy : y < Q)
    (h : (c * x) % Q = (c * y) % Q) : x = y := by
  have h1 : (invN c * ((c * x) % Q)) % Q = (invN c * ((c * y) % Q)) % Q := by rw [h]
  have hci : (invN c * c) % Q = 1 := by rw [Nat.mul_comm]; exact mul_invN hc0 hc
  have hl : ∀ z : Nat, z < Q → (invN c * ((c * z) % Q)) % Q = z := by
    intro z hz
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
    rw [Nat.mul_mod (invN c * c) z, hci, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz]
  rw [hl x hx, hl y hy] at h1; exact h1

theorem subN_scale {c a b : Nat} (ha : a < Q) (hb : b < Q) :
    subN ((c * b) % Q) ((c * a) % Q) = (c * subN b a) % Q := by
  have hca : (c * a) % Q < Q := Nat.mod_lt _ hQ_pos
  have hcb : (c * b) % Q < Q := Nat.mod_lt _ hQ_pos
  have hA : subN ((c * b) % Q) ((c * a) % Q) < Q := subN_lt hcb hca
  have hB : (c * subN b a) % Q < Q := Nat.mod_lt _ hQ_pos
  have hLHS : (subN ((c * b) % Q) ((c * a) % Q) + (c * a) % Q) % Q = (c * b) % Q := subN_add_right hcb hca
  have hRHS : ((c * subN b a) % Q + (c * a) % Q) % Q = (c * b) % Q := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod, subN_add_right hb ha, Nat.mul_mod c b, Nat.mod_eq_of_lt hb]
  exact add_cancel_mod hA hB (by rw [hLHS, hRHS])

theorem subN_shift {t a b : Nat} (ha : a < Q) (hb : b < Q) (ht : t < Q) :
    subN (subN b t) (subN a t) = subN b a := by
  unfold subN; split <;> split <;> split <;> split <;> omega

theorem ratio_aff_inv {s0 c x0 x1 x2 : Nat}
    (hs0 : s0 < Q) (hc0 : c ≠ 0) (hc : c < Q)
    (hx0 : x0 < Q) (hx1 : x1 < Q) (hx2 : x2 < Q) (hne : x1 ≠ x0) :
    let f := fun z => (subN z s0 * c) % Q
    (subN (f x2) (f x0) * invN (subN (f x1) (f x0))) % Q =
    (subN x2 x0 * invN (subN x1 x0)) % Q := by
  dsimp only
  have hf : ∀ z, z < Q → (subN z s0 * c) % Q = (c * subN z s0) % Q := fun z _ => by rw [Nat.mul_comm]
  rw [hf x2 hx2, hf x0 hx0, hf x1 hx1]
  rw [subN_scale (subN_lt hx0 hs0) (subN_lt hx2 hs0)]
  rw [subN_scale (subN_lt hx0 hs0) (subN_lt hx1 hs0)]
  rw [subN_shift hx0 hx2 hs0, subN_shift hx0 hx1 hs0]
  let d1 := subN x1 x0; let d2 := subN x2 x0
  have hd1_lt : d1 < Q := subN_lt hx1 hx0
  have hd1_ne : d1 ≠ 0 := subN_ne_zero hx1 hx0 hne
  have hcd1_ne : (c * d1) % Q ≠ 0 := by
    intro h0
    exact hd1_ne (mul_cancel_mod hc0 hc hd1_lt hQ_pos (by simpa [Nat.mul_zero, Nat.zero_mod] using h0))
  have hLHS_lt : ((c * d2) % Q * invN ((c * d1) % Q)) % Q < Q := Nat.mod_lt _ hQ_pos
  have hRHS_lt : (d2 * invN d1) % Q < Q := Nat.mod_lt _ hQ_pos
  apply mul_cancel_mod hcd1_ne (Nat.mod_lt _ hQ_pos) hLHS_lt hRHS_lt
  have hL : ((c * d1) % Q * (((c * d2) % Q * invN ((c * d1) % Q)) % Q)) % Q = (c * d2) % Q := by
    rw [Nat.mul_mod ((c * d1) % Q) (((c * d2) % Q * invN ((c * d1) % Q)) % Q),
        Nat.mod_mod (((c * d2) % Q) * invN ((c * d1) % Q)) Q,
        ← Nat.mul_mod ((c * d1) % Q) (((c * d2) % Q) * invN ((c * d1) % Q))]
    have hre : (c * d1) % Q * ((c * d2) % Q * invN ((c * d1) % Q)) =
               ((c * d1) % Q * invN ((c * d1) % Q)) * ((c * d2) % Q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((c * d1) % Q) ((c * d2) % Q), Nat.mul_assoc, Nat.mul_comm ((c * d2) % Q)]
    rw [hre, Nat.mul_mod, mul_invN hcd1_ne (Nat.mod_lt _ hQ_pos), Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
  have hR : ((c * d1) % Q * ((d2 * invN d1) % Q)) % Q = (c * d2) % Q := by
    rw [← Nat.mul_mod]
    have hre : (c * d1) * (d2 * invN d1) = (d1 * invN d1) * (c * d2) := by
      calc (c * d1) * (d2 * invN d1) = c * (d1 * (d2 * invN d1)) := by rw [Nat.mul_assoc]
        _ = c * (d2 * (d1 * invN d1)) := by rw [← Nat.mul_assoc d1 d2, Nat.mul_comm d1 d2, Nat.mul_assoc]
        _ = (c * d2) * (d1 * invN d1) := by rw [← Nat.mul_assoc]
        _ = (d1 * invN d1) * (c * d2) := by rw [Nat.mul_comm]
    rw [hre, Nat.mul_mod, mul_invN hd1_ne hd1_lt, Nat.one_mul, Nat.mod_mod]
  rw [hL, hR]

theorem sort2_comm (a b : Nat) : sort2 a b = sort2 b a := by
  unfold sort2; split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem sort3_swap01 (a b c : Nat) : sort3 a b c = sort3 b a c := by unfold sort3; rw [sort2_comm a b]

theorem sort3_swap12 (a b c : Nat) : sort3 a b c = sort3 a c b := by
  unfold sort3 sort2
  by_cases hab : a <= b <;> by_cases hac : a <= c <;> by_cases hbc : b <= c <;>
    by_cases hcb : c <= b <;> by_cases hba : b <= a <;> by_cases hca : c <= a <;>
    simp [hab, hac, hbc, hcb, hba, hca] <;> first | rfl | (repeat constructor <;> omega) | omega

theorem sort3_sorted {a b c : Nat} (h1 : a < b) (h2 : b < c) : sort3 a b c = (a, b, c) := by
  unfold sort3 sort2
  have h1' : a <= b := Nat.le_of_lt h1
  have h2' : b <= c := Nat.le_of_lt h2
  simp [h1', h2']

theorem sort2_sorted {a b : Nat} (h1 : a < b) : sort2 a b = (a, b) := by
  unfold sort2; simp [Nat.le_of_lt h1]

theorem col5Ord_swap01 (a b c : Nat) : col5Ord a b c = col5Ord b a c := by unfold col5Ord; rw [sort3_swap01]
theorem col5Ord_swap12 (a b c : Nat) : col5Ord a b c = col5Ord a c b := by unfold col5Ord; rw [sort3_swap12]
theorem col4Ord_comm (i a b : Nat) : col4Ord i a b = col4Ord i b a := by unfold col4Ord; rw [sort2_comm]

theorem col5Fin_swap23 (p0 p1 p2 p3 p4 : Nat) : col5Fin p0 p1 p2 p3 p4 = col5Fin p0 p1 p3 p2 p4 := by
  unfold col5Fin; exact col5Ord_swap01 _ _ _
theorem col5Fin_swap34 (p0 p1 p2 p3 p4 : Nat) : col5Fin p0 p1 p2 p3 p4 = col5Fin p0 p1 p2 p4 p3 := by
  unfold col5Fin; exact col5Ord_swap12 _ _ _
theorem col4Fin_swap23 (i p0 p1 p2 p3 : Nat) : col4Fin i p0 p1 p2 p3 = col4Fin i p0 p1 p3 p2 := by
  unfold col4Fin; exact col4Ord_comm _ _ _

theorem col5Fin_aff {s0 c p0 p1 p2 p3 p4 : Nat}
    (hs0 : s0 < Q) (hc0 : c ≠ 0) (hc : c < Q)
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q) (hp3 : p3 < Q) (hp4 : p4 < Q) (h01 : p0 ≠ p1) :
    let f := fun z => (subN z s0 * c) % Q
    col5Fin (f p0) (f p1) (f p2) (f p3) (f p4) = col5Fin p0 p1 p2 p3 p4 := by
  dsimp only; unfold col5Fin; dsimp only
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp2 (Ne.symm h01)]
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp3 (Ne.symm h01)]
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp4 (Ne.symm h01)]

theorem col4Fin_aff {s0 c i p0 p1 p2 p3 : Nat}
    (hs0 : s0 < Q) (hc0 : c ≠ 0) (hc : c < Q)
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q) (hp3 : p3 < Q) (h01 : p0 ≠ p1) :
    let f := fun z => (subN z s0 * c) % Q
    col4Fin i (f p0) (f p1) (f p2) (f p3) = col4Fin i p0 p1 p2 p3 := by
  dsimp only; unfold col4Fin; dsimp only
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp2 (Ne.symm h01)]
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp3 (Ne.symm h01)]

theorem col3Fin_aff {s0 c i j p0 p1 p2 : Nat}
    (hs0 : s0 < Q) (hc0 : c ≠ 0) (hc : c < Q)
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q) (h01 : p0 ≠ p1) :
    let f := fun z => (subN z s0 * c) % Q
    col3Fin i j (f p0) (f p1) (f p2) = col3Fin i j p0 p1 p2 := by
  dsimp only; unfold col3Fin; dsimp only
  rw [ratio_aff_inv hs0 hc0 hc hp0 hp1 hp2 (Ne.symm h01)]

theorem col5Fin_01 {x y z : Nat} (hx : x < Q) (hy : y < Q) (hz : z < Q) :
    col5Fin 0 1 x y z = col5Ord x y z := by
  have h1 : subN 1 0 = 1 := by unfold subN; simp
  have hsub : ∀ u, u < Q → (subN u 0 * invN (subN 1 0)) % Q = u := fun u hu => by
    rw [h1, invN_one]; unfold subN; simp [Nat.mod_eq_of_lt hu]
  unfold col5Fin; dsimp only; rw [hsub x hx, hsub y hy, hsub z hz]

theorem col5Fin_0x {x y z : Nat} (hx0 : x ≠ 0) (hx : x < Q) :
    col5Fin 0 x 1 y z = col5Ord (invN x) ((y * invN x) % Q) ((z * invN x) % Q) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col5Fin; dsimp only; rw [hs x, hs 1, hs y, hs z, Nat.one_mul, Nat.mod_eq_of_lt (invN_lt hx0 hx)]

theorem col4Fin_01 {i x y : Nat} (hx : x < Q) (hy : y < Q) : col4Fin i 0 1 x y = col4Ord i x y := by
  have h1 : subN 1 0 = 1 := by unfold subN; simp
  have hsub : ∀ u, u < Q → (subN u 0 * invN (subN 1 0)) % Q = u := fun u hu => by
    rw [h1, invN_one]; unfold subN; simp [Nat.mod_eq_of_lt hu]
  unfold col4Fin; dsimp only; rw [hsub x hx, hsub y hy]

theorem col4Fin_0x {i x y : Nat} (hx0 : x ≠ 0) (hx : x < Q) :
    col4Fin i 0 x 1 y = col4Ord i (invN x) ((y * invN x) % Q) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col4Fin; dsimp only; rw [hs x, hs 1, hs y, Nat.one_mul, Nat.mod_eq_of_lt (invN_lt hx0 hx)]

theorem col3Fin_01 {i j x : Nat} (hx : x < Q) : col3Fin i j 0 1 x = col3Raw i j x := by
  have h1 : subN 1 0 = 1 := by unfold subN; simp
  unfold col3Fin; dsimp only; rw [h1, invN_one]; unfold subN; simp [Nat.mod_eq_of_lt hx]

theorem col3Fin_0x {i j x : Nat} (hx0 : x ≠ 0) (hx : x < Q) : col3Fin i j 0 x 1 = col3Raw i j (invN x) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col3Fin; dsimp only; rw [hs x, hs 1, Nat.one_mul, Nat.mod_eq_of_lt (invN_lt hx0 hx)]

-- The ONE swap we need on col5Fin, col4Fin, col3Fin: swapping slot 1 <-> slot 2!
theorem col5Fin_swap12
    (h1x_inv : ∀ x b c, 2 <= x → x < Q → 2 <= b → b < c → c < Q → b ≠ x → c ≠ x →
        col5Ord x b c = col5Ord (invN x) ((b * invN x) % Q) ((c * invN x) % Q))
    {p0 p1 p2 p3 p4 : Nat}
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q) (hp3 : p3 < Q) (hp4 : p4 < Q)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    col5Fin p0 p1 p2 p3 p4 = col5Fin p0 p2 p1 p3 p4 := by
  let d := subN p1 p0
  have hd_lt : d < Q := subN_lt hp1 hp0
  have hd_ne : d ≠ 0 := subN_ne_zero hp1 hp0 (Ne.symm h01)
  let c := invN d
  have hc_lt : c < Q := invN_lt hd_ne hd_lt
  have hc_ne : c ≠ 0 := Nat.ne_of_gt (invN_pos hd_ne hd_lt)
  let f := fun z => (subN z p0 * c) % Q
  have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
  have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
    intro x y hx hy hxy
    have h1 : (c * subN x p0) % Q = (c * subN y p0) % Q := by simpa only [f, Nat.mul_comm] using hxy
    have h2 := mul_cancel_mod hc_ne hc_lt (subN_lt hx hp0) (subN_lt hy hp0) h1
    have h3 : (subN x p0 + p0) % Q = (subN y p0 + p0) % Q := by rw [h2]
    rw [subN_add_right hx hp0, subN_add_right hy hp0] at h3; exact h3
  have hf0 : f p0 = 0 := by simp [f, subN]
  have hf1 : f p1 = 1 := by simp only [f]; exact mul_invN hd_ne hd_lt
  rw [← col5Fin_aff hp0 hc_ne hc_lt hp0 hp1 hp2 hp3 hp4 h01]
  rw [← col5Fin_aff hp0 hc_ne hc_lt hp0 hp2 hp1 hp3 hp4 h02]
  change col5Fin (f p0) (f p1) (f p2) (f p3) (f p4) = col5Fin (f p0) (f p2) (f p1) (f p3) (f p4)
  rw [hf0, hf1]
  let r0 := f p2; let r1 := f p3; let r2 := f p4
  have hr0_ge2 : 2 <= r0 := by
    have a : r0 ≠ 0 := fun h => h02 (hf_inj p0 p2 hp0 hp2 (by rw [hf0]; exact h.symm))
    have b : r0 ≠ 1 := fun h => h12 (hf_inj p1 p2 hp1 hp2 (by rw [hf1]; exact h.symm)); omega
  have hr1_ge2 : 2 <= r1 := by
    have a : r1 ≠ 0 := fun h => h03 (hf_inj p0 p3 hp0 hp3 (by rw [hf0]; exact h.symm))
    have b : r1 ≠ 1 := fun h => h13 (hf_inj p1 p3 hp1 hp3 (by rw [hf1]; exact h.symm)); omega
  have hr2_ge2 : 2 <= r2 := by
    have a : r2 ≠ 0 := fun h => h04 (hf_inj p0 p4 hp0 hp4 (by rw [hf0]; exact h.symm))
    have b : r2 ≠ 1 := fun h => h14 (hf_inj p1 p4 hp1 hp4 (by rw [hf1]; exact h.symm)); omega
  have hne01 : r0 ≠ r1 := fun h => h23 (hf_inj p2 p3 hp2 hp3 h)
  have hne02 : r0 ≠ r2 := fun h => h24 (hf_inj p2 p4 hp2 hp4 h)
  have hne12 : r1 ≠ r2 := fun h => h34 (hf_inj p3 p4 hp3 hp4 h)
  rw [col5Fin_01 (hf_lt _) (hf_lt _) (hf_lt _), col5Fin_0x (by omega) (hf_lt _)]
  by_cases h12' : r1 < r2
  · exact h1x_inv r0 r1 r2 hr0_ge2 (hf_lt _) hr1_ge2 h12' (hf_lt _) (Ne.symm hne01) (Ne.symm hne02)
  · rw [col5Ord_swap12 r0 r1 r2, col5Ord_swap12 (invN r0)]
    exact h1x_inv r0 r2 r1 hr0_ge2 (hf_lt _) hr2_ge2 (by omega) (hf_lt _) (Ne.symm hne02) (Ne.symm hne01)

theorem col4Fin_swap12 {i p0 p1 p2 p3 : Nat} (hi : i < K)
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q) (hp3 : p3 < Q)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    col4Fin i p0 p1 p2 p3 = col4Fin i p0 p2 p1 p3 := by
  let d := subN p1 p0
  have hd_lt : d < Q := subN_lt hp1 hp0
  have hd_ne : d ≠ 0 := subN_ne_zero hp1 hp0 (Ne.symm h01)
  let c := invN d
  have hc_lt : c < Q := invN_lt hd_ne hd_lt
  have hc_ne : c ≠ 0 := Nat.ne_of_gt (invN_pos hd_ne hd_lt)
  let f := fun z => (subN z p0 * c) % Q
  have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
  have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
    intro x y hx hy hxy
    have h1 : (c * subN x p0) % Q = (c * subN y p0) % Q := by simpa only [f, Nat.mul_comm] using hxy
    have h2 := mul_cancel_mod hc_ne hc_lt (subN_lt hx hp0) (subN_lt hy hp0) h1
    have h3 : (subN x p0 + p0) % Q = (subN y p0 + p0) % Q := by rw [h2]
    rw [subN_add_right hx hp0, subN_add_right hy hp0] at h3; exact h3
  have hf0 : f p0 = 0 := by simp [f, subN]
  have hf1 : f p1 = 1 := by simp only [f]; exact mul_invN hd_ne hd_lt
  rw [← col4Fin_aff hp0 hc_ne hc_lt hp0 hp1 hp2 hp3 h01]
  rw [← col4Fin_aff hp0 hc_ne hc_lt hp0 hp2 hp1 hp3 h02]
  change col4Fin i (f p0) (f p1) (f p2) (f p3) = col4Fin i (f p0) (f p2) (f p1) (f p3)
  rw [hf0, hf1]
  let r0 := f p2; let r1 := f p3
  have hr0_ge2 : 2 <= r0 := by
    have a : r0 ≠ 0 := fun h => h02 (hf_inj p0 p2 hp0 hp2 (by rw [hf0]; exact h.symm))
    have b : r0 ≠ 1 := fun h => h12 (hf_inj p1 p2 hp1 hp2 (by rw [hf1]; exact h.symm)); omega
  have hr1_ge2 : 2 <= r1 := by
    have a : r1 ≠ 0 := fun h => h03 (hf_inj p0 p3 hp0 hp3 (by rw [hf0]; exact h.symm))
    have b : r1 ≠ 1 := fun h => h13 (hf_inj p1 p3 hp1 hp3 (by rw [hf1]; exact h.symm)); omega
  have hne01 : r0 ≠ r1 := fun h => h23 (hf_inj p2 p3 hp2 hp3 h)
  have h1 := List.all_eq_true.mp inv4_ok i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 r0 (List.mem_range.mpr (hf_lt _))
  have h3 : ¬(r0 < 2) := by omega
  simp only [h3, ↓reduceIte] at h2
  have h4 := List.all_eq_true.mp h2 r1 (List.mem_range.mpr (hf_lt _))
  have h5 : (decide (r1 < 2) || (r1 == r0)) = false := by
    simp [show ¬(r1 < 2) by omega, beq_false_of_ne (Ne.symm hne01)]
  rw [h5] at h4
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  rw [col4Fin_01 (hf_lt _) (hf_lt _), col4Fin_0x (by omega) (hf_lt _)]
  exact beq_iff_eq.mp h4

theorem col3Fin_swap12 {i j p0 p1 p2 : Nat} (hi : i < K) (hj : j < K) (hij : i < j)
    (hp0 : p0 < Q) (hp1 : p1 < Q) (hp2 : p2 < Q)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    col3Fin i j p0 p1 p2 = col3Fin i j p0 p2 p1 := by
  let d := subN p1 p0
  have hd_lt : d < Q := subN_lt hp1 hp0
  have hd_ne : d ≠ 0 := subN_ne_zero hp1 hp0 (Ne.symm h01)
  let c := invN d
  have hc_lt : c < Q := invN_lt hd_ne hd_lt
  have hc_ne : c ≠ 0 := Nat.ne_of_gt (invN_pos hd_ne hd_lt)
  let f := fun z => (subN z p0 * c) % Q
  have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
  have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
    intro x y hx hy hxy
    have h1 : (c * subN x p0) % Q = (c * subN y p0) % Q := by simpa only [f, Nat.mul_comm] using hxy
    have h2 := mul_cancel_mod hc_ne hc_lt (subN_lt hx hp0) (subN_lt hy hp0) h1
    have h3 : (subN x p0 + p0) % Q = (subN y p0 + p0) % Q := by rw [h2]
    rw [subN_add_right hx hp0, subN_add_right hy hp0] at h3; exact h3
  have hf0 : f p0 = 0 := by simp [f, subN]
  have hf1 : f p1 = 1 := by simp only [f]; exact mul_invN hd_ne hd_lt
  rw [← col3Fin_aff hp0 hc_ne hc_lt hp0 hp1 hp2 h01]
  rw [← col3Fin_aff hp0 hc_ne hc_lt hp0 hp2 hp1 h02]
  change col3Fin i j (f p0) (f p1) (f p2) = col3Fin i j (f p0) (f p2) (f p1)
  rw [hf0, hf1]
  let r0 := f p2
  have hr0_ge2 : 2 <= r0 := by
    have a : r0 ≠ 0 := fun h => h02 (hf_inj p0 p2 hp0 hp2 (by rw [hf0]; exact h.symm))
    have b : r0 ≠ 1 := fun h => h12 (hf_inj p1 p2 hp1 hp2 (by rw [hf1]; exact h.symm)); omega
  have h1 := List.all_eq_true.mp inv3_ok i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  have hji : ¬(j <= i) := by omega
  simp only [hji, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 r0 (List.mem_range.mpr (hf_lt _))
  have hr : ¬(r0 < 2) := by omega
  simp only [hr, ↓reduceIte] at h3
  rw [col3Fin_01 (hf_lt _), col3Fin_0x (by omega) (hf_lt _)]
  exact beq_iff_eq.mp h3

end R566

end
