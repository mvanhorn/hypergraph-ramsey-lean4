module

public import R466.Sound
public import R466.Shard0
public import R466.Shard1
public import R466.Shard2
public import R466.Shard3
public import R466.Shard4
public import R466.Shard5
public import R466.Shard6
public import R466.Shard7
public import R466.Shard8
public import R466.Shard9
public import R466.Shard10
public import R466.Shard11

@[expose] public section

/-!
Complete pure-kernel Lean 4 formal proof that R_4(6, 6) >= 685.
Witness: PGL(2, 683)-invariant 2-coloring `color4` of the 4-subsets of V = P^1(F_683) (|V| = 684).
Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace R466

def shardLists : List (List Nat) :=
  [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
   [12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
   [22, 23, 24, 25, 26, 27, 28, 29, 30, 33],
   [34, 35, 41, 42, 43, 44, 45, 46, 47, 48],
   [49, 52, 53, 54, 55, 56, 59, 60, 67, 68],
   [69, 70, 71, 72, 73, 74, 75, 78, 79, 80],
   [81, 84, 85, 86, 87, 88, 89, 90, 93, 94],
   [95, 96, 97, 98, 101, 102, 103, 104, 108, 113],
   [118, 119, 124, 125, 134, 137, 138, 139, 140, 141],
   [144, 145, 146, 147, 151, 152, 160, 165, 168, 173],
   [174, 175, 176, 177, 181, 182, 183, 184, 199, 233],
   [237, 251, 252, 262]]

theorem reps_eq_flatten : REPS = shardLists.flatten := by decide +kernel

theorem list_all_append {p : Nat → Bool} {l1 l2 : List Nat}
    (h1 : l1.all p = true) (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem all_reps_bool : REPS.all (checkX tau) = true := by
  rw [reps_eq_flatten]
  simp only [shardLists, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (list_all_append shard_0 (list_all_append shard_1 (list_all_append shard_2 (list_all_append shard_3 (list_all_append shard_4 (list_all_append shard_5 (list_all_append shard_6 (list_all_append shard_7 (list_all_append shard_8 (list_all_append shard_9 (list_all_append shard_10 shard_11)))))))))))

theorem all_reps_ok : ∀ r, r ∈ REPS → checkX tau r = true := by
  intro r hr
  exact List.all_eq_true.mp all_reps_bool r hr

/-- Explicit bijection proving |V| = |Option (Fin 683)| = 684. -/
def vOfFin (i : Fin 684) : V :=
  if h : i.val < Q then some ⟨i.val, h⟩ else none

theorem vOfFin_bijective :
    (∀ i j : Fin 684, vOfFin i = vOfFin j → i = j) ∧ (∀ v : V, ∃ i : Fin 684, vOfFin i = v) := by
  constructor
  · intro i j hij
    simp only [vOfFin] at hij
    split at hij <;> split at hij
    · injection hij with h1; exact Fin.ext (congrArg (fun x : Fq => x.val) h1)
    · cases hij
    · cases hij
    · apply Fin.ext; have hi := i.isLt; have hj := j.isLt; simp only [Q] at *; omega
  · intro v
    cases v with
    | none =>
      refine ⟨⟨683, by decide⟩, ?_⟩
      simp [vOfFin, Q]
    | some x =>
      refine ⟨⟨x.val, by have := x.isLt; simp only [Q] at *; omega⟩, ?_⟩
      simp [vOfFin, x.isLt]

/-- Main World-Record Theorem: The explicit 2-coloring `color4` of 4-subsets of the 684-vertex set
    `V = P^1(F_683)` (proved undirected via `color4_swap12`, `color4_swap23`, `color4_swap34`)
    contains NO monochromatic 6-clique. Hence R_4(6, 6) >= 685. -/
theorem R4_6_6_lower_bound :
    ∀ v1 v2 v3 v4 v5 v6 : V,
      PairwiseDistinct6 v1 v2 v3 v4 v5 v6 →
      ¬ AllSameColor6 color4 v1 v2 v3 v4 v5 v6 :=
  no_mono6_of_all_reps all_reps_ok

/-- Positive control: verify a single rep passes on valid `tau`. -/
theorem control_positive : checkX tau 2 = true := by decide +kernel

/-- Negative control (planted 1-bit flip in `tauBad`): verify `checkX tauBad` catches a monochromatic K_6. -/
theorem control_negative_planted_bug : REPS.all (checkX tauBad) = false := by decide +kernel


end R466

end
