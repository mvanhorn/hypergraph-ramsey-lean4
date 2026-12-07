module

public import R566.Sound
public import R566.Shard0
public import R566.Shard1
public import R566.Shard2
public import R566.Shard3
public import R566.Shard4
public import R566.Shard5
public import R566.Shard6
public import R566.Shard7
public import R566.Shard8
public import R566.Shard9
public import R566.Shard10
public import R566.Shard11

@[expose] public section

/-!
Complete pure-kernel Lean 4 formal proof that R_5(6, 6) >= 87.
Witness: AGL(1, 83) + 3 invariant 2-coloring `color5` of the 5-subsets of V = Fin 86.
Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

namespace R566

def shardLists : List (List Nat) :=
  [[2, 25, 37, 44, 51, 70, 79],
   [3, 24, 36, 42, 56, 62, 81],
   [4, 23, 35, 40, 59, 67, 75],
   [5, 22, 34, 38, 61, 78],
   [6, 21, 33, 39, 60, 71, 82],
   [7, 20, 32, 41, 57, 66, 76],
   [8, 19, 31, 43, 54, 65, 77],
   [9, 18, 30, 45, 50, 72],
   [10, 17, 29, 46, 52, 69, 73],
   [11, 16, 28, 47, 53, 68, 74],
   [12, 15, 27, 48, 55, 64, 80],
   [13, 14, 26, 49, 58, 63]]

def allA : List Nat := (List.range Q).filter (fun a => decide (2 <= a))

theorem allA_perm_mem : ∀ a, 2 <= a → a < Q → a ∈ shardLists.flatten := by
  have h : allA.all (fun a => shardLists.flatten.contains a) = true := by decide +kernel
  intro a ha2 haQ
  have hmem : a ∈ allA := by
    unfold allA; rw [List.mem_filter]; exact ⟨List.mem_range.mpr haQ, decide_eq_true ha2⟩
  have hc := List.all_eq_true.mp h a hmem
  rw [List.contains_eq_mem] at hc
  exact of_decide_eq_true hc

theorem list_all_append {p : Nat → Bool} {l1 l2 : List Nat}
    (h1 : l1.all p = true) (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem all_inv5_bool : shardLists.flatten.all checkInv5Swap1XRow = true := by
  simp only [shardLists, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (list_all_append inv5_1x_shard_0 (list_all_append inv5_1x_shard_1 (list_all_append inv5_1x_shard_2 (list_all_append inv5_1x_shard_3 (list_all_append inv5_1x_shard_4 (list_all_append inv5_1x_shard_5 (list_all_append inv5_1x_shard_6 (list_all_append inv5_1x_shard_7 (list_all_append inv5_1x_shard_8 (list_all_append inv5_1x_shard_9 (list_all_append inv5_1x_shard_10 inv5_1x_shard_11)))))))))))

theorem all_t0_bool : shardLists.flatten.all (checkT0Row col5Raw col5Ord) = true := by
  simp only [shardLists, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (list_all_append t0_shard_0 (list_all_append t0_shard_1 (list_all_append t0_shard_2 (list_all_append t0_shard_3 (list_all_append t0_shard_4 (list_all_append t0_shard_5 (list_all_append t0_shard_6 (list_all_append t0_shard_7 (list_all_append t0_shard_8 (list_all_append t0_shard_9 (list_all_append t0_shard_10 t0_shard_11)))))))))))

theorem all_t1_bool : shardLists.flatten.all checkT1Row = true := by
  simp only [shardLists, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (list_all_append t1_shard_0 (list_all_append t1_shard_1 (list_all_append t1_shard_2 (list_all_append t1_shard_3 (list_all_append t1_shard_4 (list_all_append t1_shard_5 (list_all_append t1_shard_6 (list_all_append t1_shard_7 (list_all_append t1_shard_8 (list_all_append t1_shard_9 (list_all_append t1_shard_10 t1_shard_11)))))))))))

theorem t2_ok : checkT2 = true := by decide +kernel
theorem t3_ok : checkT3 = true := by decide +kernel
theorem t4_ok : checkT4 = true := by decide +kernel

/-- Main World-Record Theorem: The explicit undirected 2-coloring `color5` of 5-subsets of `Fin 86`
    (proved S_5-symmetric via `color5_swap01..color5_swap34`) contains NO monochromatic 6-clique.
    Hence R_5(6, 6) >= 87. -/
theorem R5_6_6_lower_bound :
    ∀ v0 v1 v2 v3 v4 v5 : Fin 86,
      PairwiseDistinct6 v0 v1 v2 v3 v4 v5 →
      ¬ AllSameColor6 color5 v0 v1 v2 v3 v4 v5 :=
  no_mono6_of_checks
    (fun a h1 h2 => List.all_eq_true.mp all_inv5_bool a (allA_perm_mem a h1 h2))
    (fun a h1 h2 => List.all_eq_true.mp all_t0_bool a (allA_perm_mem a h1 h2))
    (fun a h1 h2 => List.all_eq_true.mp all_t1_bool a (allA_perm_mem a h1 h2))
    t2_ok t3_ok t4_ok

/-- Positive control: verify row a = 2 passes on valid `col5Raw`. -/
theorem control_positive : checkT0Row col5Raw col5Ord 2 = true := by decide +kernel

/-- Negative control (planted 1-orbit flip in `col5RawBad`): verify `checkT0Row` catches a monochromatic K_6. -/
theorem control_negative_planted_bug : allA.all (checkT0Row col5RawBad col5OrdBad) = false := by decide +kernel


end R566

end
