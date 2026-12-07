module

public import R466.Defs

@[expose] public section

/-!
Complete zero-dependency finite-field algebra for F_Q, PGL(2, Q) 3-transitivity,
cross-ratio invariance under Mobius generators, and S_3 permutation invariance of `color4`.
Pure Lean 4 core (no Mathlib, no native_decide, no sorry).
-/

namespace R466

def checkAll (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => if p k then go k else false
  go n

theorem checkAll_true {n : Nat} {p : Nat → Bool} (h : checkAll n p = true) :
    ∀ k, k < n → p k = true := by
  have aux : ∀ m, checkAll.go p m = true → ∀ k, k < m → p k = true := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkAll.go] at hm
      cases hpm : p m with
      | false => simp [hpm] at hm
      | true =>
        simp [hpm] at hm
        by_cases hkm : k = m
        · subst hkm; exact hpm
        · exact ih hm k (by omega)
  exact aux n h

theorem invN_lt_nat : ∀ k, k < Q → invN k < Q :=
  checkAll_true (n := Q) (p := fun k => decide (invN k < Q)) (by decide +kernel) |> fun h k hk =>
    of_decide_eq_true (h k hk)

theorem invN_lt (a : Fq) : invN a.val < Q := invN_lt_nat a.val a.isLt

theorem inv_spec_nat : ∀ k, k < Q → k ≠ 0 → (k * invN k) % Q = 1 := by
  have h := checkAll_true (n := Q) (p := fun k => decide (k = 0 ∨ (k * invN k) % Q = 1)) (by decide +kernel)
  intro k hk hne
  have h1 := of_decide_eq_true (h k hk)
  rcases h1 with h0 | hok
  · exact False.elim (hne h0)
  · exact hok

theorem inv_spec (a : Fq) (ha : a ≠ f0) : fmul a (finv a) = f1 := by
  apply Fin.ext
  simp only [fmul, finv, f1]
  rw [Nat.mod_eq_of_lt (invN_lt a)]
  exact inv_spec_nat a.val a.isLt (fun h => ha (Fin.ext h))

theorem tau_s3_inv_nat : ∀ k, k < Q → 2 ≤ k → tau k = tau (invN k) := by
  have h := checkAll_true (n := Q) (p := fun k => decide (k < 2 ∨ tau k = tau (invN k))) (by decide +kernel)
  intro k hk h2
  rcases of_decide_eq_true (h k hk) with hlt | heq
  · omega
  · exact heq

theorem tau_s3_inv (x : Fq) (hx : 2 ≤ x.val) : tau x.val = tau (finv x).val := by
  simp only [finv]
  rw [Nat.mod_eq_of_lt (invN_lt x)]
  exact tau_s3_inv_nat x.val x.isLt hx

theorem tau_s3_sub_nat : ∀ k, k < Q → 2 ≤ k → tau k = tau (subN 1 k) := by
  have h := checkAll_true (n := Q) (p := fun k => decide (k < 2 ∨ tau k = tau (subN 1 k))) (by decide +kernel)
  intro k hk h2
  rcases of_decide_eq_true (h k hk) with hlt | heq
  · omega
  · exact heq

theorem tau_s3_sub (x : Fq) (hx : 2 ≤ x.val) : tau x.val = tau (fsub f1 x).val := by
  have hsub : (fsub f1 x).val = subN 1 x.val := by
    simp only [fsub, f1, subN]
    have hxlt := x.isLt
    split
    · next h => omega
    · next h => exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  exact tau_s3_sub_nat x.val x.isLt hx

theorem fsub_eq_subN (a b : Fq) : (fsub a b).val = subN a.val b.val := by
  simp only [fsub, subN]
  have ha := a.isLt
  have hb := b.isLt
  split
  · next h =>
    have h1 : a.val + Q - b.val = (a.val - b.val) + Q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · next h =>
    exact Nat.mod_eq_of_lt (by omega)

theorem fdiv_eq_divN (a b : Fq) : (fdiv a b).val = divN a.val b.val := by
  simp only [fdiv, fmul, finv, divN]
  rw [Nat.mod_eq_of_lt (invN_lt b)]

theorem fadd_comm (a b : Fq) : fadd a b = fadd b a := by
  apply Fin.ext; simp [fadd, Nat.add_comm]

theorem fadd_assoc (a b c : Fq) : fadd (fadd a b) c = fadd a (fadd b c) := by
  apply Fin.ext; simp only [fadd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fadd_zero (a : Fq) : fadd a f0 = a := by
  apply Fin.ext; simp [fadd, f0, Nat.mod_eq_of_lt a.isLt]

theorem fzero_add (a : Fq) : fadd f0 a = a := by
  rw [fadd_comm, fadd_zero]

theorem fadd_neg_self (a : Fq) : fadd a (fneg a) = f0 := by
  apply Fin.ext; simp only [fadd, fneg, f0]
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega : Q - a.val < Q)]
    have h1 : a.val + (Q - a.val) = Q := by omega
    rw [h1, Nat.mod_self]

theorem fneg_add_self (a : Fq) : fadd (fneg a) a = f0 := by
  rw [fadd_comm, fadd_neg_self]

theorem fsub_eq_add_neg (a b : Fq) : fsub a b = fadd a (fneg b) := by
  apply Fin.ext; simp only [fsub, fadd, fneg]
  have hb := b.isLt
  by_cases h0 : b.val = 0
  · simp [h0, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : Q - b.val < Q)]
    have h1 : a.val + Q - b.val = a.val + (Q - b.val) := by omega
    rw [h1]

theorem fsub_self (a : Fq) : fsub a a = f0 := by
  rw [fsub_eq_add_neg, fadd_neg_self]

theorem fsub_zero (a : Fq) : fsub a f0 = a := by
  apply Fin.ext; simp only [fsub, f0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem fsub_add_cancel (a b : Fq) : fadd (fsub a b) b = a := by
  rw [fsub_eq_add_neg, fadd_assoc, fneg_add_self, fadd_zero]

theorem fadd_sub_cancel (a b : Fq) : fsub (fadd a b) b = a := by
  rw [fsub_eq_add_neg, fadd_assoc, fadd_neg_self, fadd_zero]

theorem fsub_eq_zero_iff (a b : Fq) : fsub a b = f0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => fadd x b) h
    rw [fsub_add_cancel, fzero_add] at h1
    exact h1
  · intro h; subst h; exact fsub_self a

theorem fsub_ne_zero (a b : Fq) (h : a ≠ b) : fsub a b ≠ f0 := by
  intro h0; exact h ((fsub_eq_zero_iff a b).mp h0)

theorem fneg_neg (a : Fq) : fneg (fneg a) = a := by
  have h1 : fadd (fneg a) (fneg (fneg a)) = f0 := fadd_neg_self (fneg a)
  have h3 := congrArg (fun x => fadd a x) h1
  rw [← fadd_assoc, fadd_neg_self, fzero_add, fadd_zero] at h3
  exact h3

theorem fneg_sub (a b : Fq) : fneg (fsub a b) = fsub b a := by
  have h1 : fadd (fsub a b) (fsub b a) = f0 := by
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fadd_assoc, ← fadd_assoc (fneg b) b,
        fneg_add_self, fzero_add, fadd_neg_self]
  have h2 := congrArg (fun x => fadd (fneg (fsub a b)) x) h1
  rw [← fadd_assoc, fneg_add_self, fzero_add, fadd_zero] at h2
  exact h2.symm

theorem fsub_fadd_cancel_right (a b c : Fq) : fsub (fadd a c) (fadd b c) = fsub a b := by
  have h1 : fadd (fsub (fadd a c) (fadd b c)) (fadd b c) = fadd a c := fsub_add_cancel _ _
  have h2 : fadd (fsub a b) (fadd b c) = fadd a c := by
    rw [← fadd_assoc, fsub_add_cancel]
  have h3 := congrArg (fun x => fsub x (fadd b c)) (h1.trans h2.symm)
  rw [fadd_sub_cancel, fadd_sub_cancel] at h3
  exact h3

theorem fmul_comm (a b : Fq) : fmul a b = fmul b a := by
  apply Fin.ext; simp [fmul, Nat.mul_comm]

theorem fmul_assoc (a b c : Fq) : fmul (fmul a b) c = fmul a (fmul b c) := by
  apply Fin.ext; simp only [fmul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fmul_one (a : Fq) : fmul a f1 = a := by
  apply Fin.ext; simp [fmul, f1, Nat.mod_eq_of_lt a.isLt]

theorem fone_mul (a : Fq) : fmul f1 a = a := by
  rw [fmul_comm, fmul_one]

theorem fmul_zero (a : Fq) : fmul a f0 = f0 := by
  apply Fin.ext; simp [fmul, f0]

theorem fzero_mul (a : Fq) : fmul f0 a = f0 := by
  rw [fmul_comm, fmul_zero]

theorem fmul_add (a b c : Fq) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := by
  apply Fin.ext; simp only [fmul, fadd]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem fadd_mul (a b c : Fq) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fmul_add, fmul_comm c a, fmul_comm c b]

theorem fmul_neg (a b : Fq) : fmul a (fneg b) = fneg (fmul a b) := by
  have h1 : fadd (fmul a b) (fmul a (fneg b)) = f0 := by
    rw [← fmul_add, fadd_neg_self, fmul_zero]
  have h2 := congrArg (fun x => fadd (fneg (fmul a b)) x) h1
  rw [← fadd_assoc, fneg_add_self, fzero_add, fadd_zero] at h2
  exact h2

theorem fneg_mul (a b : Fq) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_mul_neg (a b : Fq) : fmul (fneg a) (fneg b) = fmul a b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fmul_sub (a b c : Fq) : fmul a (fsub b c) = fsub (fmul a b) (fmul a c) := by
  rw [fsub_eq_add_neg, fsub_eq_add_neg, fmul_add, fmul_neg]

theorem fsub_mul (a b c : Fq) : fmul (fsub a b) c = fsub (fmul a c) (fmul b c) := by
  rw [fmul_comm, fmul_sub, fmul_comm c a, fmul_comm c b]

theorem fone_ne_zero : f1 ≠ f0 := by decide

theorem finv_mul_cancel (a : Fq) (ha : a ≠ f0) : fmul (finv a) a = f1 := by
  rw [fmul_comm]; exact inv_spec a ha

theorem fmul_ne_zero (a b : Fq) (ha : a ≠ f0) (hb : b ≠ f0) : fmul a b ≠ f0 := by
  intro hab
  have h1 := congrArg (fun x => fmul (finv a) x) hab
  rw [← fmul_assoc, finv_mul_cancel a ha, fone_mul, fmul_zero] at h1
  exact hb h1

theorem finv_ne_zero (a : Fq) (ha : a ≠ f0) : finv a ≠ f0 := by
  intro h0
  have h1 := inv_spec a ha
  rw [h0, fmul_zero] at h1
  exact fone_ne_zero h1.symm

theorem finv_unique (a b : Fq) (ha : a ≠ f0) (hab : fmul a b = f1) : b = finv a := by
  have h1 := congrArg (fun x => fmul (finv a) x) hab
  rw [← fmul_assoc, finv_mul_cancel a ha, fone_mul, fmul_one] at h1
  exact h1

theorem finv_inv (a : Fq) (ha : a ≠ f0) : finv (finv a) = a := by
  exact (finv_unique (finv a) a (finv_ne_zero a ha) (finv_mul_cancel a ha)).symm

theorem finv_mul (a b : Fq) (ha : a ≠ f0) (hb : b ≠ f0) : finv (fmul a b) = fmul (finv a) (finv b) := by
  symm
  apply finv_unique (fmul a b) _ (fmul_ne_zero a b ha hb)
  rw [fmul_assoc, ← fmul_assoc b (finv a), fmul_comm b (finv a), fmul_assoc (finv a),
      inv_spec b hb, fmul_one, inv_spec a ha]

theorem finv_neg (a : Fq) (ha : a ≠ f0) : finv (fneg a) = fneg (finv a) := by
  have hna : fneg a ≠ f0 := by
    intro h0; apply ha; have h1 := congrArg fneg h0; rw [fneg_neg] at h1
    exact h1.trans (by decide : fneg f0 = f0)
  symm
  apply finv_unique (fneg a) _ hna
  rw [fneg_mul_neg, inv_spec a ha]

theorem fdiv_self (a : Fq) (ha : a ≠ f0) : fdiv a a = f1 := inv_spec a ha

theorem fdiv_one (a : Fq) : fdiv a f1 = a := by
  have h1 : finv f1 = f1 := by decide
  simp [fdiv, h1, fmul_one]

theorem fdiv_mul_cancel (a b : Fq) (hb : b ≠ f0) : fmul (fdiv a b) b = a := by
  simp only [fdiv]; rw [fmul_assoc, finv_mul_cancel b hb, fmul_one]

theorem fdiv_cancel_left (c a b : Fq) (hc : c ≠ f0) (hb : b ≠ f0) :
    fdiv (fmul c a) (fmul c b) = fdiv a b := by
  simp only [fdiv]
  rw [finv_mul c b hc hb, fmul_assoc, ← fmul_assoc a (finv c), fmul_comm a (finv c),
      fmul_assoc (finv c) a, ← fmul_assoc c (finv c), inv_spec c hc, fone_mul]

theorem fdiv_cancel_right (a b c : Fq) (hb : b ≠ f0) (hc : c ≠ f0) :
    fdiv (fmul a c) (fmul b c) = fdiv a b := by
  rw [fmul_comm a c, fmul_comm b c, fdiv_cancel_left c a b hc hb]

theorem fdiv_neg_neg (a b : Fq) (hb : b ≠ f0) : fdiv (fneg a) (fneg b) = fdiv a b := by
  simp only [fdiv, finv_neg b hb, fneg_mul_neg]

theorem fdiv_inv (a b : Fq) (ha : a ≠ f0) (hb : b ≠ f0) : finv (fdiv a b) = fdiv b a := by
  simp only [fdiv]
  rw [finv_mul a (finv b) ha (finv_ne_zero b hb), finv_inv b hb, fmul_comm]

theorem fdiv_ne_zero (a b : Fq) (ha : a ≠ f0) (hb : b ≠ f0) : fdiv a b ≠ f0 :=
  fmul_ne_zero a (finv b) ha (finv_ne_zero b hb)

theorem fdiv_ne_one (a b : Fq) (hab : a ≠ b) (hb : b ≠ f0) : fdiv a b ≠ f1 := by
  intro h1
  have h2 := congrArg (fun x => fmul x b) h1
  rw [fdiv_mul_cancel a b hb, fone_mul] at h2
  exact hab h2

theorem fsub_finv (a b : Fq) (ha : a ≠ f0) (hb : b ≠ f0) :
    fsub (finv a) (finv b) = fdiv (fsub b a) (fmul a b) := by
  have hab : fmul a b ≠ f0 := fmul_ne_zero a b ha hb
  have h1 : fmul (fsub (finv a) (finv b)) (fmul a b) = fsub b a := by
    rw [fsub_mul, ← fmul_assoc (finv a) a b, finv_mul_cancel a ha, fone_mul,
        fmul_comm a b, ← fmul_assoc (finv b) b a, finv_mul_cancel b hb, fone_mul]
  have h2 := congrArg (fun x => fdiv x (fmul a b)) h1
  simp only [fdiv] at h2 ⊢
  rw [fmul_assoc, inv_spec (fmul a b) hab, fmul_one] at h2
  exact h2

theorem fdiv_fdiv (a b c d : Fq) (hb : b ≠ f0) (hc : c ≠ f0) (hd : d ≠ f0) :
    fdiv (fdiv a b) (fdiv c d) = fdiv (fmul a d) (fmul b c) := by
  simp only [fdiv]
  rw [finv_mul c (finv d) hc (finv_ne_zero d hd), finv_inv d hd, finv_mul b c hb hc]
  rw [fmul_assoc a (finv b), fmul_comm (finv c) d, ← fmul_assoc (finv b) d (finv c),
      fmul_comm (finv b) d, fmul_assoc d (finv b) (finv c), ← fmul_assoc a d]

theorem fsub_fdiv_one (a b : Fq) (hb : b ≠ f0) : fsub f1 (fdiv a b) = fdiv (fsub b a) b := by
  simp only [fdiv]
  rw [fsub_mul, inv_spec b hb]

theorem fadd_cancel_mid (x y z : Fq) :
    fadd (fadd x (fneg y)) (fadd y z) = fadd x z := by
  rw [fadd_assoc, ← fadd_assoc (fneg y) y z, fneg_add_self, fzero_add]

theorem fadd_swap23 (a b c d : Fq) :
    fadd (fadd a b) (fadd c d) = fadd (fadd a c) (fadd b d) := by
  rw [fadd_assoc, ← fadd_assoc b c d, fadd_comm b c, fadd_assoc c b d, ← fadd_assoc]

/-- Plucker identity: (d - b)(c - a) + (d - c)(a - b) = (d - a)(c - b). -/
theorem plucker_id (a b c d : Fq) :
    fadd (fmul (fsub d b) (fsub c a)) (fmul (fsub d c) (fsub a b)) =
    fmul (fsub d a) (fsub c b) := by
  have h1 : fmul (fsub d b) (fsub c a) =
      fadd (fadd (fmul d c) (fneg (fmul d a))) (fadd (fneg (fmul b c)) (fmul b a)) := by
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fadd_mul, fmul_add, fmul_add, fneg_mul, fmul_neg, fneg_mul_neg]
  have h2 : fmul (fsub d c) (fsub a b) =
      fadd (fadd (fmul d a) (fneg (fmul d b))) (fadd (fneg (fmul c a)) (fmul c b)) := by
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fadd_mul, fmul_add, fmul_add, fneg_mul, fmul_neg, fneg_mul_neg]
  have h3 : fmul (fsub d a) (fsub c b) =
      fadd (fadd (fmul d c) (fneg (fmul d b))) (fadd (fneg (fmul a c)) (fmul a b)) := by
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fadd_mul, fmul_add, fmul_add, fneg_mul, fmul_neg, fneg_mul_neg]
  rw [h1, h2, h3, fadd_swap23]
  have hc1 : fadd (fadd (fmul d c) (fneg (fmul d a))) (fadd (fmul d a) (fneg (fmul d b))) =
      fadd (fmul d c) (fneg (fmul d b)) := fadd_cancel_mid _ _ _
  have hc2 : fadd (fadd (fneg (fmul b c)) (fmul b a)) (fadd (fneg (fmul c a)) (fmul c b)) =
      fadd (fneg (fmul a c)) (fmul a b) := by
    rw [fmul_comm b c, fmul_comm b a, fmul_comm c a, fadd_comm (fneg (fmul c b)) (fmul a b),
        fadd_comm (fneg (fmul a c)) (fmul c b), fadd_swap23,
        fadd_comm (fmul a b) (fmul c b), fadd_comm (fneg (fmul c b)) (fneg (fmul a c)),
        fadd_comm (fadd (fmul c b) (fmul a b)), ← fadd_assoc, fadd_assoc (fneg (fmul a c)),
        fneg_add_self, fadd_zero]
  rw [hc1, hc2]

/-- Cross-ratio of 4 distinct points is always in 2..Q-1 (i.e. != 0 and != 1). -/
theorem cr_ge_two {a b c d : V} (hd : Distinct4 a b c d) : 2 ≤ (cr a b c d).val := by
  have hne01 : cr a b c d ≠ f0 ∧ cr a b c d ≠ f1 := by
    rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (hab rfl)
      | some vb => cases c with
        | none => exact False.elim (hac rfl)
        | some vc => cases d with
          | none => exact False.elim (had rfl)
          | some vd =>
            simp only [cr]
            have h1 : vd ≠ vb := fun h => hbd (congrArg some h.symm)
            have h2 : vc ≠ vb := fun h => hbc (congrArg some h.symm)
            have h3 : fsub vd vb ≠ fsub vc vb := fun h => by
              have h4 := congrArg (fun x => fadd x vb) h
              rw [fsub_add_cancel, fsub_add_cancel] at h4
              exact hcd (congrArg some h4.symm)
            exact ⟨fdiv_ne_zero _ _ (fsub_ne_zero _ _ h1) (fsub_ne_zero _ _ h2),
                   fdiv_ne_one _ _ h3 (fsub_ne_zero _ _ h2)⟩
    | some va =>
      cases b with
      | none => cases c with
        | none => exact False.elim (hbc rfl)
        | some vc => cases d with
          | none => exact False.elim (hbd rfl)
          | some vd =>
            simp only [cr]
            have h1 : vc ≠ va := fun h => hac (congrArg some h.symm)
            have h2 : vd ≠ va := fun h => had (congrArg some h.symm)
            have h3 : fsub vc va ≠ fsub vd va := fun h => by
              have h4 := congrArg (fun x => fadd x va) h
              rw [fsub_add_cancel, fsub_add_cancel] at h4
              exact hcd (congrArg some h4)
            exact ⟨fdiv_ne_zero _ _ (fsub_ne_zero _ _ h1) (fsub_ne_zero _ _ h2),
                   fdiv_ne_one _ _ h3 (fsub_ne_zero _ _ h2)⟩
      | some vb => cases c with
        | none => cases d with
          | none => exact False.elim (hcd rfl)
          | some vd =>
            simp only [cr]
            have h1 : vd ≠ vb := fun h => hbd (congrArg some h.symm)
            have h2 : vd ≠ va := fun h => had (congrArg some h.symm)
            have h3 : fsub vd vb ≠ fsub vd va := fun h => by
              have h4 : fsub va vb = f0 := by
                have e1 := congrArg (fun x => fsub x (fsub vd va)) h
                rw [fsub_self] at e1
                have e2 : fsub (fsub vd vb) (fsub vd va) = fsub va vb := by
                  rw [fsub_eq_add_neg (fsub vd vb), fneg_sub, fsub_eq_add_neg, fsub_eq_add_neg, fsub_eq_add_neg]
                  rw [fadd_comm (fadd vd (fneg vb)), fadd_assoc, ← fadd_assoc (fneg vd) vd, fneg_add_self, fzero_add]
                rw [e2] at e1; exact e1
              exact hab (congrArg some ((fsub_eq_zero_iff va vb).mp h4))
            exact ⟨fdiv_ne_zero _ _ (fsub_ne_zero _ _ h1) (fsub_ne_zero _ _ h2),
                   fdiv_ne_one _ _ h3 (fsub_ne_zero _ _ h2)⟩
        | some vc => cases d with
          | none =>
            simp only [cr]
            have h1 : vc ≠ va := fun h => hac (congrArg some h.symm)
            have h2 : vc ≠ vb := fun h => hbc (congrArg some h.symm)
            have h3 : fsub vc va ≠ fsub vc vb := fun h => by
              have h4 : fsub vb va = f0 := by
                have e1 := congrArg (fun x => fsub x (fsub vc vb)) h
                rw [fsub_self] at e1
                have e2 : fsub (fsub vc va) (fsub vc vb) = fsub vb va := by
                  rw [fsub_eq_add_neg (fsub vc va), fneg_sub, fsub_eq_add_neg, fsub_eq_add_neg, fsub_eq_add_neg]
                  rw [fadd_comm (fadd vc (fneg va)), fadd_assoc, ← fadd_assoc (fneg vc) vc, fneg_add_self, fzero_add]
                rw [e2] at e1; exact e1
              exact hab (congrArg some ((fsub_eq_zero_iff vb va).mp h4).symm)
            exact ⟨fdiv_ne_zero _ _ (fsub_ne_zero _ _ h1) (fsub_ne_zero _ _ h2),
                   fdiv_ne_one _ _ h3 (fsub_ne_zero _ _ h2)⟩
          | some vd =>
            simp only [cr]
            have hdb : fsub vd vb ≠ f0 := fsub_ne_zero _ _ (fun h => hbd (congrArg some h.symm))
            have hca : fsub vc va ≠ f0 := fsub_ne_zero _ _ (fun h => hac (congrArg some h.symm))
            have hda : fsub vd va ≠ f0 := fsub_ne_zero _ _ (fun h => had (congrArg some h.symm))
            have hcb : fsub vc vb ≠ f0 := fsub_ne_zero _ _ (fun h => hbc (congrArg some h.symm))
            have hdc : fsub vd vc ≠ f0 := fsub_ne_zero _ _ (fun h => hcd (congrArg some h.symm))
            have hab' : fsub va vb ≠ f0 := fsub_ne_zero _ _ (fun h => hab (congrArg some h))
            have hne : fmul (fsub vd vb) (fsub vc va) ≠ fmul (fsub vd va) (fsub vc vb) := by
              intro heq
              have hp := plucker_id va vb vc vd
              rw [heq] at hp
              have h0 := congrArg (fun x => fsub x (fmul (fsub vd va) (fsub vc vb))) hp
              rw [fadd_comm, fadd_sub_cancel, fsub_self] at h0
              exact fmul_ne_zero _ _ hdc hab' h0
            exact ⟨fdiv_ne_zero _ _ (fmul_ne_zero _ _ hdb hca) (fmul_ne_zero _ _ hda hcb),
                   fdiv_ne_one _ _ hne (fmul_ne_zero _ _ hda hcb)⟩
  have h0 : (cr a b c d).val ≠ 0 := fun h => hne01.1 (Fin.ext h)
  have h1 : (cr a b c d).val ≠ 1 := fun h => hne01.2 (Fin.ext h)
  omega

/-! ### Homogeneous coordinates on P^1(F_Q) and determinant formula for cross-ratio -/

def proj : V → Fq × Fq
  | none => (f1, f0)
  | some x => (x, f1)

def det (p q : Fq × Fq) : Fq := fsub (fmul p.1 q.2) (fmul p.2 q.1)

def smul2 (c : Fq) (p : Fq × Fq) : Fq × Fq := (fmul c p.1, fmul c p.2)

theorem det_antisym (p q : Fq × Fq) : det q p = fneg (det p q) := by
  simp only [det, fneg_sub, fmul_comm]

theorem det_smul_left (c : Fq) (p q : Fq × Fq) : det (smul2 c p) q = fmul c (det p q) := by
  simp only [det, smul2, fmul_sub, fmul_assoc]

theorem det_smul_right (c : Fq) (p q : Fq × Fq) : det p (smul2 c q) = fmul c (det p q) := by
  simp only [det, smul2, fmul_sub]
  rw [fmul_comm p.1 (fmul c q.2), fmul_assoc c q.2 p.1, fmul_comm q.2 p.1,
      fmul_comm p.2 (fmul c q.1), fmul_assoc c q.1 p.2, fmul_comm q.1 p.2]

theorem det_proj_ne_zero {u v : V} (h : u ≠ v) : det (proj u) (proj v) ≠ f0 := by
  cases u with
  | none =>
    cases v with
    | none => exact False.elim (h rfl)
    | some y =>
      simp only [proj, det, fone_mul, fzero_mul, fsub_zero]
      exact fone_ne_zero
  | some x =>
    cases v with
    | none =>
      simp only [proj, det, fmul_zero, fone_mul, fsub_eq_add_neg, fzero_add]
      intro h0
      have h1 := congrArg fneg h0
      rw [fneg_neg] at h1
      exact fone_ne_zero (h1.trans (by decide : fneg f0 = f0))
    | some y =>
      simp only [proj, det, fmul_one, fone_mul]
      exact fsub_ne_zero x y (fun hxy => h (congrArg some hxy))

theorem cr_eq_det {a b c d : V} (hd : Distinct4 a b c d) :
    cr a b c d =
      fdiv (fmul (det (proj d) (proj b)) (det (proj c) (proj a)))
           (fmul (det (proj d) (proj a)) (det (proj c) (proj b))) := by
  rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hab rfl)
    | some vb => cases c with
      | none => exact False.elim (hac rfl)
      | some vc => cases d with
        | none => exact False.elim (had rfl)
        | some vd =>
          simp only [cr, proj, det, fmul_one, fone_mul, fmul_zero]
          have hm1 : fsub f0 f1 = fneg f1 := by rw [fsub_eq_add_neg, fzero_add]
          rw [hm1, fmul_neg, fneg_mul, fmul_one, fone_mul,
              fdiv_neg_neg _ _ (fsub_ne_zero _ _ fun h => hbc (congrArg some h.symm))]
  | some va =>
    cases b with
    | none => cases c with
      | none => exact False.elim (hbc rfl)
      | some vc => cases d with
        | none => exact False.elim (hbd rfl)
        | some vd =>
          simp only [cr, proj, det, fmul_one, fone_mul, fmul_zero]
          have hm1 : fsub f0 f1 = fneg f1 := by rw [fsub_eq_add_neg, fzero_add]
          rw [hm1, fneg_mul, fmul_neg, fone_mul, fmul_one,
              fdiv_neg_neg _ _ (fsub_ne_zero _ _ fun h => had (congrArg some h.symm))]
    | some vb => cases c with
      | none => cases d with
        | none => exact False.elim (hcd rfl)
        | some vd =>
          simp only [cr, proj, det, fmul_one, fone_mul, fzero_mul, fsub_zero]
      | some vc => cases d with
        | none =>
          simp only [cr, proj, det, fmul_one, fone_mul, fzero_mul, fsub_zero]
        | some vd =>
          simp only [cr, proj, det, fmul_one, fone_mul]

/-- Plucker identity in homogeneous coordinates: det(d,b)*det(c,a) + det(d,c)*det(a,b) = det(d,a)*det(c,b). -/
theorem plucker_det (p q r s : Fq × Fq) :
    fadd (fmul (det s q) (det r p)) (fmul (det s r) (det p q)) =
    fmul (det s p) (det r q) := by
  simp only [det]
  have expand : ∀ x1 x2 y1 y2 : Fq,
      fmul (fsub x1 x2) (fsub y1 y2) =
      fadd (fadd (fmul x1 y1) (fneg (fmul x1 y2))) (fadd (fneg (fmul x2 y1)) (fmul x2 y2)) := by
    intro x1 x2 y1 y2
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fadd_mul, fmul_add, fmul_add, fneg_mul, fmul_neg, fneg_mul_neg]
  rw [expand, expand, expand]
  -- Let's match all 8 terms by commutativity/associativity
  -- s1*q2*r1*p2 - s1*q2*r2*p1 - s2*q1*r1*p2 + s2*q1*r2*p1
  -- + s1*r2*p1*q2 - s1*r2*p2*q1 - s2*r1*p1*q2 + s2*r1*p2*q1
  -- = s1*p2*r1*q2 - s1*p2*r2*q1 - s2*p1*r1*q2 + s2*p1*r2*q1
  have m4 : ∀ a b c d : Fq, fmul (fmul a b) (fmul c d) = fmul (fmul a c) (fmul b d) := by
    intro a b c d; rw [fmul_assoc, ← fmul_assoc b c d, fmul_comm b c, fmul_assoc c b d, ← fmul_assoc]
  have t1 : fmul (fmul s.1 q.2) (fmul r.1 p.2) = fmul (fmul s.1 p.2) (fmul r.1 q.2) := by
    rw [m4, fmul_comm q.2 p.2, ← m4]
  have t2 : fmul (fmul s.1 q.2) (fmul r.2 p.1) = fmul (fmul s.1 r.2) (fmul p.1 q.2) := by
    rw [m4, fmul_comm q.2 p.1, ← m4]
  have t3 : fmul (fmul s.2 q.1) (fmul r.1 p.2) = fmul (fmul s.2 r.1) (fmul p.2 q.1) := by
    rw [m4, fmul_comm q.1 p.2, ← m4]
  have t4 : fmul (fmul s.2 q.1) (fmul r.2 p.1) = fmul (fmul s.2 p.1) (fmul r.2 q.1) := by
    rw [m4, fmul_comm q.1 p.1, ← m4]
  have t5 : fmul (fmul s.1 r.2) (fmul p.2 q.1) = fmul (fmul s.1 p.2) (fmul r.2 q.1) := by
    rw [m4]
  have t6 : fmul (fmul s.2 r.1) (fmul p.1 q.2) = fmul (fmul s.2 p.1) (fmul r.1 q.2) := by
    rw [m4]
  rw [t1, t2, t3, t4, t5, t6]
  have add_comb : ∀ A B C D E F : Fq,
      fadd (fadd (fadd A (fneg B)) (fadd (fneg C) D)) (fadd (fadd B (fneg E)) (fadd (fneg F) C)) =
      fadd (fadd A (fneg E)) (fadd (fneg F) D) := by
    intro A B C D E F
    rw [fadd_swap23, fadd_cancel_mid A B (fneg E)]
    have h2 : fadd (fadd (fneg C) D) (fadd (fneg F) C) = fadd (fneg F) D := by
      rw [fadd_comm (fneg C) D, fadd_swap23, fadd_comm (fneg C) C, fadd_neg_self, fadd_zero, fadd_comm]
    rw [h2]
  exact add_comb _ _ _ _ _ _

/-! ### S_4 permutation symmetry of color4 -/

theorem cr_swap12 {a b c d : V} (hd : Distinct4 a b c d) :
    cr b a c d = finv (cr a b c d) := by
  have hd' : Distinct4 b a c d := ⟨hd.1.symm, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.1, hd.2.2.1, hd.2.2.2.2.2⟩
  rw [cr_eq_det hd, cr_eq_det hd']
  have h1 := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.2.2.1.symm) (det_proj_ne_zero hd.2.1.symm)
  have h2 := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.1.symm) (det_proj_ne_zero hd.2.2.2.1.symm)
  rw [fdiv_inv _ _ h1 h2]

theorem cr_swap34 {a b c d : V} (hd : Distinct4 a b c d) :
    cr a b d c = finv (cr a b c d) := by
  have hd' : Distinct4 a b d c := ⟨hd.1, hd.2.2.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2.symm⟩
  rw [cr_eq_det hd, cr_eq_det hd']
  have h1 := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.2.2.1.symm) (det_proj_ne_zero hd.2.1.symm)
  have h2 := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.1.symm) (det_proj_ne_zero hd.2.2.2.1.symm)
  rw [fdiv_inv _ _ h1 h2, fmul_comm (det (proj d) (proj a)) (det (proj c) (proj b)),
      fmul_comm (det (proj d) (proj b)) (det (proj c) (proj a))]

theorem cr_swap23 {a b c d : V} (hd : Distinct4 a b c d) :
    cr a c b d = fsub f1 (cr a b c d) := by
  have hd' : Distinct4 a c b d := ⟨hd.2.1, hd.1, hd.2.2.1, hd.2.2.2.1.symm, hd.2.2.2.2.2, hd.2.2.2.2.1⟩
  rw [cr_eq_det hd, cr_eq_det hd']
  have hden := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.1.symm) (det_proj_ne_zero hd.2.2.2.1.symm)
  rw [fsub_fdiv_one _ _ hden]
  have hp := plucker_det (proj a) (proj b) (proj c) (proj d)
  have hnum : fsub (fmul (det (proj d) (proj a)) (det (proj c) (proj b)))
                   (fmul (det (proj d) (proj b)) (det (proj c) (proj a))) =
              fmul (det (proj d) (proj c)) (det (proj a) (proj b)) := by
    have h1 := congrArg (fun x => fsub x (fmul (det (proj d) (proj b)) (det (proj c) (proj a)))) hp.symm
    rw [fadd_comm, fadd_sub_cancel] at h1
    exact h1
  have hden' := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.1.symm) (det_proj_ne_zero hd.2.2.2.1)
  rw [hnum, det_antisym (proj b) (proj a), det_antisym (proj b) (proj c),
      fmul_neg, fmul_neg, fdiv_neg_neg _ _ hden']

theorem color4_swap12 {a b c d : V} (hd : Distinct4 a b c d) : color4 b a c d = color4 a b c d := by
  simp only [color4, cr_swap12 hd]; exact (tau_s3_inv _ (cr_ge_two hd)).symm

theorem color4_swap34 {a b c d : V} (hd : Distinct4 a b c d) : color4 a b d c = color4 a b c d := by
  simp only [color4, cr_swap34 hd]; exact (tau_s3_inv _ (cr_ge_two hd)).symm

theorem color4_swap23 {a b c d : V} (hd : Distinct4 a b c d) : color4 a c b d = color4 a b c d := by
  simp only [color4, cr_swap23 hd]; exact (tau_s3_sub _ (cr_ge_two hd)).symm

/-! ### Master PGL(2, Q) cross-ratio invariance via homogeneous linear maps -/

theorem cr_of_proj_linear
    (f : V → V) (M : Fq × Fq → Fq × Fq) (k : Fq) (hk : k ≠ f0)
    (hdet : ∀ p q, det (M p) (M q) = fmul k (det p q))
    (lam : V → Fq) (hlam : ∀ v, lam v ≠ f0)
    (hproj : ∀ v, proj (f v) = smul2 (lam v) (M (proj v)))
    (hinj : ∀ u v, f u = f v → u = v)
    {a b c d : V} (hd : Distinct4 a b c d) :
    cr (f a) (f b) (f c) (f d) = cr a b c d := by
  have hdf : Distinct4 (f a) (f b) (f c) (f d) :=
    ⟨fun h => hd.1 (hinj _ _ h), fun h => hd.2.1 (hinj _ _ h), fun h => hd.2.2.1 (hinj _ _ h),
     fun h => hd.2.2.2.1 (hinj _ _ h), fun h => hd.2.2.2.2.1 (hinj _ _ h), fun h => hd.2.2.2.2.2 (hinj _ _ h)⟩
  rw [cr_eq_det hdf, cr_eq_det hd]
  have hd_eq : ∀ u v : V, det (proj (f u)) (proj (f v)) =
      fmul (fmul (fmul (lam u) (lam v)) k) (det (proj u) (proj v)) := by
    intro u v
    rw [hproj u, hproj v, det_smul_left, det_smul_right, hdet, ← fmul_assoc, ← fmul_assoc]
  rw [hd_eq d b, hd_eq c a, hd_eq d a, hd_eq c b]
  have m4 : ∀ x y z w : Fq, fmul (fmul x y) (fmul z w) = fmul (fmul x z) (fmul y w) := by
    intro x y z w; rw [fmul_assoc, ← fmul_assoc y z w, fmul_comm y z, fmul_assoc z y w, ← fmul_assoc]
  rw [m4 (fmul (fmul (lam d) (lam b)) k) (det (proj d) (proj b)),
      m4 (fmul (fmul (lam d) (lam a)) k) (det (proj d) (proj a))]
  have hcoef :
      fmul (fmul (fmul (lam d) (lam b)) k) (fmul (fmul (lam c) (lam a)) k) =
      fmul (fmul (fmul (lam d) (lam a)) k) (fmul (fmul (lam c) (lam b)) k) := by
    rw [m4 (fmul (lam d) (lam b)) k (fmul (lam c) (lam a)) k,
        m4 (fmul (lam d) (lam a)) k (fmul (lam c) (lam b)) k,
        m4 (lam d) (lam b) (lam c) (lam a), m4 (lam d) (lam a) (lam c) (lam b),
        fmul_comm (lam b) (lam a)]
  rw [hcoef]
  have hcne : fmul (fmul (fmul (lam d) (lam a)) k) (fmul (fmul (lam c) (lam b)) k) ≠ f0 :=
    fmul_ne_zero _ _ (fmul_ne_zero _ _ (fmul_ne_zero _ _ (hlam d) (hlam a)) hk)
                     (fmul_ne_zero _ _ (fmul_ne_zero _ _ (hlam c) (hlam b)) hk)
  have hden := fmul_ne_zero _ _ (det_proj_ne_zero hd.2.2.1.symm) (det_proj_ne_zero hd.2.2.2.1.symm)
  exact fdiv_cancel_left _ _ _ hcne hden

/-! ### Explicit Mobius generators: trans, scale, recip -/

def trans (s : Fq) : V → V
  | none => none
  | some x => some (fadd x s)

def scale (c : Fq) : V → V
  | none => none
  | some x => some (fmul c x)

def recip : V → V
  | none => some f0
  | some x => if x = f0 then none else some (finv x)

theorem trans_inj (s : Fq) {u v : V} (h : trans s u = trans s v) : u = v := by
  cases u <;> cases v <;> simp [trans] at h
  · rfl
  · have h1 := congrArg (fun x => fsub x s) h
    rw [fadd_sub_cancel, fadd_sub_cancel] at h1
    exact congrArg some h1

theorem scale_inj {c : Fq} (hc : c ≠ f0) {u v : V} (h : scale c u = scale c v) : u = v := by
  cases u <;> cases v <;> simp [scale] at h
  · rfl
  · have h1 := congrArg (fun x => fmul (finv c) x) h
    rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel c hc, fone_mul, fone_mul] at h1
    exact congrArg some h1

theorem recip_inj {u v : V} (h : recip u = recip v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y =>
      simp only [recip] at h
      split at h
      · cases h
      · next hy => injection h with h1; exact False.elim (finv_ne_zero y hy h1.symm)
  | some x =>
    cases v with
    | none =>
      simp only [recip] at h
      split at h
      · cases h
      · next hx => injection h with h1; exact False.elim (finv_ne_zero x hx h1)
    | some y =>
      simp only [recip] at h
      by_cases hx : x = f0 <;> by_cases hy : y = f0
      · subst hx; subst hy; rfl
      · simp [hx, hy] at h
      · simp [hx, hy] at h
      · simp [hx, hy] at h
        have h1 := congrArg finv h
        rw [finv_inv x hx, finv_inv y hy] at h1
        exact congrArg some h1

theorem cr_trans (s : Fq) {a b c d : V} (hd : Distinct4 a b c d) :
    cr (trans s a) (trans s b) (trans s c) (trans s d) = cr a b c d := by
  refine cr_of_proj_linear (trans s) (fun p => (fadd p.1 (fmul s p.2), p.2)) f1 fone_ne_zero ?_ (fun _ => f1) (fun _ => fone_ne_zero) ?_ (fun _ _ h => trans_inj s h) hd
  · intro p q
    simp only [det, fadd_mul, fmul_add, fone_mul]
    rw [fmul_comm p.2 (fmul s q.2), fmul_assoc s q.2 p.2, fmul_comm q.2 p.2,
        fmul_assoc s p.2 q.2, fsub_fadd_cancel_right]
  · intro v; cases v with
    | none => simp [trans, proj, smul2, fmul_zero, fadd_zero, fone_mul]
    | some x => simp [trans, proj, smul2, fmul_one, fone_mul]

theorem cr_scale {k : Fq} (hk : k ≠ f0) {a b c d : V} (hd : Distinct4 a b c d) :
    cr (scale k a) (scale k b) (scale k c) (scale k d) = cr a b c d := by
  refine cr_of_proj_linear (scale k) (fun p => (fmul k p.1, p.2)) k hk ?_ (fun v => match v with | none => finv k | some _ => f1) ?_ ?_ (fun _ _ h => scale_inj hk h) hd
  · intro p q
    simp only [det, fmul_sub]
    rw [fmul_assoc k p.1 q.2, fmul_comm p.2 (fmul k q.1), fmul_assoc k q.1 p.2, fmul_comm q.1 p.2]
  · intro v; cases v with
    | none => exact finv_ne_zero k hk
    | some _ => exact fone_ne_zero
  · intro v; cases v with
    | none => simp [scale, proj, smul2, fmul_one, fmul_zero, finv_mul_cancel k hk]
    | some x => simp [scale, proj, smul2, fone_mul]

theorem cr_recip {a b c d : V} (hd : Distinct4 a b c d) :
    cr (recip a) (recip b) (recip c) (recip d) = cr a b c d := by
  have hneg1 : fneg f1 ≠ f0 := by decide
  refine cr_of_proj_linear recip (fun p => (p.2, p.1)) (fneg f1) hneg1 ?_
    (fun v => match v with | none => f1 | some x => if x = f0 then f1 else finv x) ?_ ?_ (fun _ _ h => recip_inj h) hd
  · intro p q
    simp only [det, fneg_mul, fone_mul, fneg_sub, fmul_comm]
  · intro v; cases v with
    | none => exact fone_ne_zero
    | some x => by_cases hx : x = f0 <;> simp [hx, fone_ne_zero, finv_ne_zero]
  · intro v; cases v with
    | none => simp [recip, proj, smul2, fone_mul]
    | some x =>
      by_cases hx : x = f0
      · subst hx; simp [recip, proj, smul2, fone_mul]
      · simp [recip, proj, smul2, hx, fmul_one, finv_mul_cancel x hx]

/-- Any 3 distinct points in P^1(F_Q) can be mapped to (none, some 0, some 1) by a bijection preserving color4. -/
structure PGLMap where
  fn : V → V
  inj : ∀ u v, fn u = fn v → u = v
  pres_cr : ∀ a b c d, Distinct4 a b c d → cr (fn a) (fn b) (fn c) (fn d) = cr a b c d

def PGLMap.id : PGLMap := ⟨fun v => v, fun _ _ h => h, fun _ _ _ _ _ => rfl⟩

def PGLMap.comp (g f : PGLMap) : PGLMap :=
  ⟨fun v => g.fn (f.fn v),
   fun u v h => f.inj u v (g.inj _ _ h),
   fun a b c d hd => by
     have hdf : Distinct4 (f.fn a) (f.fn b) (f.fn c) (f.fn d) :=
       ⟨fun h => hd.1 (f.inj _ _ h), fun h => hd.2.1 (f.inj _ _ h), fun h => hd.2.2.1 (f.inj _ _ h),
        fun h => hd.2.2.2.1 (f.inj _ _ h), fun h => hd.2.2.2.2.1 (f.inj _ _ h), fun h => hd.2.2.2.2.2 (f.inj _ _ h)⟩
     exact (g.pres_cr _ _ _ _ hdf).trans (f.pres_cr a b c d hd)⟩

def PGLMap.mkTrans (s : Fq) : PGLMap :=
  ⟨trans s, fun _ _ h => trans_inj s h, fun _ _ _ _ hd => cr_trans s hd⟩

def PGLMap.mkScale (k : Fq) (hk : k ≠ f0) : PGLMap :=
  ⟨scale k, fun _ _ h => scale_inj hk h, fun _ _ _ _ hd => cr_scale hk hd⟩

def PGLMap.mkRecip : PGLMap :=
  ⟨recip, fun _ _ h => recip_inj h, fun _ _ _ _ hd => cr_recip hd⟩

theorem pgl_normalize (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : PGLMap, g.fn a = none ∧ g.fn b = some f0 ∧ g.fn c = some f1 := by
  -- Step 1: send a -> none
  have ⟨g1, hg1⟩ : ∃ g1 : PGLMap, g1.fn a = none := by
    cases a with
    | none => exact ⟨PGLMap.id, rfl⟩
    | some va =>
      refine ⟨PGLMap.mkRecip.comp (PGLMap.mkTrans (fneg va)), ?_⟩
      simp [PGLMap.comp, PGLMap.mkRecip, PGLMap.mkTrans, trans, recip, fadd_neg_self]
  have h1b : g1.fn b ≠ none := fun h => hab (g1.inj a b (hg1.trans h.symm))
  have h1c : g1.fn c ≠ none := fun h => hac (g1.inj a c (hg1.trans h.symm))
  cases hb1 : g1.fn b with
  | none => exact False.elim (h1b hb1)
  | some vb =>
    cases hc1 : g1.fn c with
    | none => exact False.elim (h1c hc1)
    | some vc =>
      have hvbc : vb ≠ vc := fun h => hbc (g1.inj b c (hb1.trans (congrArg some h |>.trans hc1.symm)))
      -- Step 2: translate by -vb so b -> some 0
      let g2 := (PGLMap.mkTrans (fneg vb)).comp g1
      have hg2a : g2.fn a = none := by simp [g2, PGLMap.comp, PGLMap.mkTrans, hg1, trans]
      have hg2b : g2.fn b = some f0 := by simp [g2, PGLMap.comp, PGLMap.mkTrans, hb1, trans, fadd_neg_self]
      have hg2c : g2.fn c = some (fadd vc (fneg vb)) := by simp [g2, PGLMap.comp, PGLMap.mkTrans, hc1, trans]
      have hvc' : fadd vc (fneg vb) ≠ f0 := by
        rw [← fsub_eq_add_neg]; exact fsub_ne_zero vc vb hvbc.symm
      -- Step 3: scale by inv(vc - vb) so c -> some 1
      let g3 := (PGLMap.mkScale (finv (fadd vc (fneg vb))) (finv_ne_zero _ hvc')).comp g2
      refine ⟨g3, ?_, ?_, ?_⟩
      · simp [g3, PGLMap.comp, PGLMap.mkScale, hg2a, scale]
      · simp [g3, PGLMap.comp, PGLMap.mkScale, hg2b, scale, fmul_zero]
      · simp [g3, PGLMap.comp, PGLMap.mkScale, hg2c, scale, finv_mul_cancel _ hvc']

end R466

end
