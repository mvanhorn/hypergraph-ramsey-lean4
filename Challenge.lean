module

public section

/-!
# Hypergraph Ramsey Lower Bounds: `R_5(6, 6) >= 87` and `R_4(6, 6) >= 685`

This file states both main lower-bound theorems directly on `Fin 86` and
`Fin 684` using only core Lean 4 (zero external dependencies). Each theorem
asserts the existence of a Boolean hyperedge coloring invariant under the
adjacent transpositions generating `S_5` (respectively `S_4`), ensuring the
coloring depends only on the unordered hyperedge, such that no 6 pairwise
distinct vertices form a monochromatic `K_6^(5)` (respectively `K_6^(4)`).
-/

/-- There exists an `S_5`-symmetric red/blue 2-coloring of the 5-subsets of
    `Fin 86` containing no monochromatic `K_6^(5)`, proving `R_5(6, 6) >= 87`. -/
theorem HypergraphRamsey.R5_6_6_ge_87 :
    ∃ color5 : Fin 86 → Fin 86 → Fin 86 → Fin 86 → Fin 86 → Bool,
      (∀ a b c d e, color5 b a c d e = color5 a b c d e) ∧
      (∀ a b c d e, color5 a c b d e = color5 a b c d e) ∧
      (∀ a b c d e, color5 a b d c e = color5 a b c d e) ∧
      (∀ a b c d e, color5 a b c e d = color5 a b c d e) ∧
      (∀ v0 v1 v2 v3 v4 v5 : Fin 86,
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v0 ≠ v5 →
        v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
        v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
        v3 ≠ v4 → v3 ≠ v5 →
        v4 ≠ v5 →
        ¬ (∃ c : Bool,
            color5 v0 v1 v2 v3 v4 = c ∧
            color5 v0 v1 v2 v3 v5 = c ∧
            color5 v0 v1 v2 v4 v5 = c ∧
            color5 v0 v1 v3 v4 v5 = c ∧
            color5 v0 v2 v3 v4 v5 = c ∧
            color5 v1 v2 v3 v4 v5 = c)) := by
  sorry

/-- There exists an `S_4`-symmetric red/blue 2-coloring of the 4-subsets of
    `Fin 684` containing no monochromatic `K_6^(4)`, proving `R_4(6, 6) >= 685`. -/
theorem HypergraphRamsey.R4_6_6_ge_685 :
    ∃ color4 : Fin 684 → Fin 684 → Fin 684 → Fin 684 → Bool,
      (∀ a b c d, color4 b a c d = color4 a b c d) ∧
      (∀ a b c d, color4 a c b d = color4 a b c d) ∧
      (∀ a b c d, color4 a b d c = color4 a b c d) ∧
      (∀ v1 v2 v3 v4 v5 v6 : Fin 684,
        v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 → v1 ≠ v6 →
        v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 → v2 ≠ v6 →
        v3 ≠ v4 → v3 ≠ v5 → v3 ≠ v6 →
        v4 ≠ v5 → v4 ≠ v6 →
        v5 ≠ v6 →
        ¬ (∃ c : Bool,
            color4 v1 v2 v3 v4 = c ∧ color4 v1 v2 v3 v5 = c ∧ color4 v1 v2 v3 v6 = c ∧
            color4 v1 v2 v4 v5 = c ∧ color4 v1 v2 v4 v6 = c ∧ color4 v1 v2 v5 v6 = c ∧
            color4 v1 v3 v4 v5 = c ∧ color4 v1 v3 v4 v6 = c ∧ color4 v1 v3 v5 v6 = c ∧
            color4 v1 v4 v5 v6 = c ∧ color4 v2 v3 v4 v5 = c ∧ color4 v2 v3 v4 v6 = c ∧
            color4 v2 v3 v5 v6 = c ∧ color4 v2 v4 v5 v6 = c ∧ color4 v3 v4 v5 v6 = c)) := by
  sorry

end
