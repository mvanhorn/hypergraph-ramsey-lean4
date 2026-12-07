module

public import R566.Symmetry

@[expose] public section

namespace R566

-- Adjacent vertex swaps in a 6-tuple preserve PairwiseDistinct6 and AllSameColor6 color5!
theorem swap01_d6 {v0 v1 v2 v3 v4 v5 : V} (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) :
    PairwiseDistinct6 v1 v0 v2 v3 v4 v5 := by
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨Ne.symm h01, h12, h13, h14, h15, h02, h03, h04, h05, h23, h24, h25, h34, h35, h45⟩

theorem swap12_d6 {v0 v1 v2 v3 v4 v5 : V} (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) :
    PairwiseDistinct6 v0 v2 v1 v3 v4 v5 := by
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h02, h01, h03, h04, h05, Ne.symm h12, h23, h24, h25, h13, h14, h15, h34, h35, h45⟩

theorem swap23_d6 {v0 v1 v2 v3 v4 v5 : V} (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) :
    PairwiseDistinct6 v0 v1 v3 v2 v4 v5 := by
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h01, h03, h02, h04, h05, h13, h12, h14, h15, Ne.symm h23, h34, h35, h24, h25, h45⟩

theorem swap34_d6 {v0 v1 v2 v3 v4 v5 : V} (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) :
    PairwiseDistinct6 v0 v1 v2 v4 v3 v5 := by
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h01, h02, h04, h03, h05, h12, h14, h13, h15, h24, h23, h25, Ne.symm h34, h45, h35⟩

theorem swap45_d6 {v0 v1 v2 v3 v4 v5 : V} (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) :
    PairwiseDistinct6 v0 v1 v2 v3 v5 v4 := by
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h01, h02, h03, h05, h04, h12, h13, h15, h14, h23, h25, h24, h35, h34, Ne.symm h45⟩

theorem swap01_m6 {v0 v1 v2 v3 v4 v5 : V} (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    AllSameColor6 color5 v1 v0 v2 v3 v4 v5 := by
  rcases hm with ⟨c, h1, h2, h3, h4, h5, h6⟩
  exact ⟨c, by rw [color5_swap01]; exact h1, by rw [color5_swap01]; exact h2,
            by rw [color5_swap01]; exact h3, by rw [color5_swap01]; exact h4, h6, h5⟩

theorem swap12_m6 {v0 v1 v2 v3 v4 v5 : V} (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    AllSameColor6 color5 v0 v2 v1 v3 v4 v5 := by
  rcases hm with ⟨c, h1, h2, h3, h4, h5, h6⟩
  exact ⟨c, by rw [color5_swap12]; exact h1, by rw [color5_swap12]; exact h2,
            by rw [color5_swap12]; exact h3, h5, h4, by rw [color5_swap01]; exact h6⟩

theorem swap23_m6 {v0 v1 v2 v3 v4 v5 : V} (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    AllSameColor6 color5 v0 v1 v3 v2 v4 v5 := by
  rcases hm with ⟨c, h1, h2, h3, h4, h5, h6⟩
  exact ⟨c, by rw [color5_swap23]; exact h1, by rw [color5_swap23]; exact h2,
            h4, h3, by rw [color5_swap12]; exact h5, by rw [color5_swap12]; exact h6⟩

theorem swap34_m6 {v0 v1 v2 v3 v4 v5 : V} (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    AllSameColor6 color5 v0 v1 v2 v4 v3 v5 := by
  rcases hm with ⟨c, h1, h2, h3, h4, h5, h6⟩
  exact ⟨c, by rw [color5_swap34]; exact h1, h3, h2,
            by rw [color5_swap23]; exact h4, by rw [color5_swap23]; exact h5, by rw [color5_swap23]; exact h6⟩

theorem swap45_m6 {v0 v1 v2 v3 v4 v5 : V} (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    AllSameColor6 color5 v0 v1 v2 v3 v5 v4 := by
  rcases hm with ⟨c, h1, h2, h3, h4, h5, h6⟩
  exact ⟨c, h2, h1, by rw [color5_swap34]; exact h3,
            by rw [color5_swap34]; exact h4, by rw [color5_swap34]; exact h5, by rw [color5_swap34]; exact h6⟩

-- Sort 6 distinct Fin N vertices into s0 < s1 < s2 < s3 < s4 < s5 using bubble-up helpers
-- Clean recursive induction on bubble passes: bring minimum to front, then sort remaining 5!
theorem bubble_min6 {v0 v1 v2 v3 v4 v5 : V}
    (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    ∃ a b c d e f : V,
      a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ a.val < e.val ∧ a.val < f.val ∧
      PairwiseDistinct6 a b c d e f ∧ AllSameColor6 color5 a b c d e f := by
  have s45 : ∃ a b c d e f : V, e.val < f.val ∧ PairwiseDistinct6 a b c d e f ∧ AllSameColor6 color5 a b c d e f := by
    by_cases h : v4.val < v5.val
    · exact ⟨v0, v1, v2, v3, v4, v5, h, hd, hm⟩
    · have hne : v4.val ≠ v5.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext he)
      exact ⟨v0, v1, v2, v3, v5, v4, by omega, swap45_d6 hd, swap45_m6 hm⟩
  rcases s45 with ⟨a, b, c, d, e, f, hef, hd, hm⟩
  have s34 : ∃ a b c d e f : V, d.val < e.val ∧ d.val < f.val ∧ PairwiseDistinct6 a b c d e f ∧ AllSameColor6 color5 a b c d e f := by
    by_cases h : d.val < e.val
    · exact ⟨a, b, c, d, e, f, h, by omega, hd, hm⟩
    · have hne : d.val ≠ e.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨a, b, c, e, d, f, by omega, hef, swap34_d6 hd, swap34_m6 hm⟩
  rcases s34 with ⟨a, b, c, d, e, f, hde, hdf, hd, hm⟩
  have s23 : ∃ a b c d e f : V, c.val < d.val ∧ c.val < e.val ∧ c.val < f.val ∧ PairwiseDistinct6 a b c d e f ∧ AllSameColor6 color5 a b c d e f := by
    by_cases h : c.val < d.val
    · exact ⟨a, b, c, d, e, f, h, by omega, by omega, hd, hm⟩
    · have hne : c.val ≠ d.val := fun he => hd.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨a, b, d, c, e, f, by omega, hde, hdf, swap23_d6 hd, swap23_m6 hm⟩
  rcases s23 with ⟨a, b, c, d, e, f, hcd, hce, hcf, hd, hm⟩
  have s12 : ∃ a b c d e f : V, b.val < c.val ∧ b.val < d.val ∧ b.val < e.val ∧ b.val < f.val ∧ PairwiseDistinct6 a b c d e f ∧ AllSameColor6 color5 a b c d e f := by
    by_cases h : b.val < c.val
    · exact ⟨a, b, c, d, e, f, h, by omega, by omega, by omega, hd, hm⟩
    · have hne : b.val ≠ c.val := fun he => hd.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨a, c, b, d, e, f, by omega, hcd, hce, hcf, swap12_d6 hd, swap12_m6 hm⟩
  rcases s12 with ⟨a, b, c, d, e, f, hbc, hbd, hbe, hbf, hd, hm⟩
  by_cases h : a.val < b.val
  · exact ⟨a, b, c, d, e, f, h, by omega, by omega, by omega, by omega, hd, hm⟩
  · have hne : a.val ≠ b.val := fun he => hd.1 (Fin.ext he)
    exact ⟨b, a, c, d, e, f, by omega, hbc, hbd, hbe, hbf, swap01_d6 hd, swap01_m6 hm⟩

theorem sort6 {v0 v1 v2 v3 v4 v5 : V}
    (hd : PairwiseDistinct6 v0 v1 v2 v3 v4 v5) (hm : AllSameColor6 color5 v0 v1 v2 v3 v4 v5) :
    ∃ s0 s1 s2 s3 s4 s5 : V,
      s0.val < s1.val ∧ s1.val < s2.val ∧ s2.val < s3.val ∧ s3.val < s4.val ∧ s4.val < s5.val ∧
      PairwiseDistinct6 s0 s1 s2 s3 s4 s5 ∧ AllSameColor6 color5 s0 s1 s2 s3 s4 s5 := by
  rcases bubble_min6 hd hm with ⟨s0, b, c, d, e, f, h0b, h0c, h0d, h0e, h0f, hd, hm⟩
  -- Pass 2: bubble min of (b, c, d, e, f) to pos 1 (keeping s0 fixed & < all)
  have p2 : ∃ s1 c' d' e' f' : V,
      s0.val < s1.val ∧ s1.val < c'.val ∧ s1.val < d'.val ∧ s1.val < e'.val ∧ s1.val < f'.val ∧
      PairwiseDistinct6 s0 s1 c' d' e' f' ∧ AllSameColor6 color5 s0 s1 c' d' e' f' := by
    have s45 : ∃ e' f' : V, s0.val < e'.val ∧ s0.val < f'.val ∧ e'.val < f'.val ∧
        PairwiseDistinct6 s0 b c d e' f' ∧ AllSameColor6 color5 s0 b c d e' f' := by
      by_cases h : e.val < f.val
      · exact ⟨e, f, h0e, h0f, h, hd, hm⟩
      · have hne : e.val ≠ f.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext he)
        exact ⟨f, e, h0f, h0e, by omega, swap45_d6 hd, swap45_m6 hm⟩
    rcases s45 with ⟨e, f, h0e, h0f, hef, hd, hm⟩
    have s34 : ∃ d' e' : V, s0.val < d'.val ∧ d'.val < e'.val ∧ d'.val < f.val ∧
        PairwiseDistinct6 s0 b c d' e' f ∧ AllSameColor6 color5 s0 b c d' e' f := by
      by_cases h : d.val < e.val
      · exact ⟨d, e, h0d, h, by omega, hd, hm⟩
      · have hne : d.val ≠ e.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
        exact ⟨e, d, h0e, by omega, hef, swap34_d6 hd, swap34_m6 hm⟩
    rcases s34 with ⟨d, e, h0d, hde, hdf, hd, hm⟩
    have s23 : ∃ c' d' : V, s0.val < c'.val ∧ c'.val < d'.val ∧ c'.val < e.val ∧ c'.val < f.val ∧
        PairwiseDistinct6 s0 b c' d' e f ∧ AllSameColor6 color5 s0 b c' d' e f := by
      by_cases h : c.val < d.val
      · exact ⟨c, d, h0c, h, by omega, by omega, hd, hm⟩
      · have hne : c.val ≠ d.val := fun he => hd.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
        exact ⟨d, c, h0d, by omega, hde, hdf, swap23_d6 hd, swap23_m6 hm⟩
    rcases s23 with ⟨c, d, h0c, hcd, hce, hcf, hd, hm⟩
    by_cases h : b.val < c.val
    · exact ⟨b, c, d, e, f, h0b, h, by omega, by omega, by omega, hd, hm⟩
    · have hne : b.val ≠ c.val := fun he => hd.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨c, b, d, e, f, h0c, by omega, hcd, hce, hcf, swap12_d6 hd, swap12_m6 hm⟩
  rcases p2 with ⟨s1, c, d, e, f, h01, h1c, h1d, h1e, h1f, hd, hm⟩
  -- Pass 3: bubble min of (c, d, e, f) to pos 2
  have p3 : ∃ s2 d' e' f' : V,
      s1.val < s2.val ∧ s2.val < d'.val ∧ s2.val < e'.val ∧ s2.val < f'.val ∧
      PairwiseDistinct6 s0 s1 s2 d' e' f' ∧ AllSameColor6 color5 s0 s1 s2 d' e' f' := by
    have s45 : ∃ e' f' : V, s1.val < e'.val ∧ s1.val < f'.val ∧ e'.val < f'.val ∧
        PairwiseDistinct6 s0 s1 c d e' f' ∧ AllSameColor6 color5 s0 s1 c d e' f' := by
      by_cases h : e.val < f.val
      · exact ⟨e, f, h1e, h1f, h, hd, hm⟩
      · have hne : e.val ≠ f.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext he)
        exact ⟨f, e, h1f, h1e, by omega, swap45_d6 hd, swap45_m6 hm⟩
    rcases s45 with ⟨e, f, h1e, h1f, hef, hd, hm⟩
    have s34 : ∃ d' e' : V, s1.val < d'.val ∧ d'.val < e'.val ∧ d'.val < f.val ∧
        PairwiseDistinct6 s0 s1 c d' e' f ∧ AllSameColor6 color5 s0 s1 c d' e' f := by
      by_cases h : d.val < e.val
      · exact ⟨d, e, h1d, h, by omega, hd, hm⟩
      · have hne : d.val ≠ e.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
        exact ⟨e, d, h1e, by omega, hef, swap34_d6 hd, swap34_m6 hm⟩
    rcases s34 with ⟨d, e, h1d, hde, hdf, hd, hm⟩
    by_cases h : c.val < d.val
    · exact ⟨c, d, e, f, h1c, h, by omega, by omega, hd, hm⟩
    · have hne : c.val ≠ d.val := fun he => hd.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨d, c, e, f, h1d, by omega, hde, hdf, swap23_d6 hd, swap23_m6 hm⟩
  rcases p3 with ⟨s2, d, e, f, h12, h2d, h2e, h2f, hd, hm⟩
  -- Pass 4: bubble min of (d, e, f) to pos 3, then sort (e, f)
  have p4 : ∃ s3 e' f' : V,
      s2.val < s3.val ∧ s3.val < e'.val ∧ s3.val < f'.val ∧
      PairwiseDistinct6 s0 s1 s2 s3 e' f' ∧ AllSameColor6 color5 s0 s1 s2 s3 e' f' := by
    have s45 : ∃ e' f' : V, s2.val < e'.val ∧ s2.val < f'.val ∧ e'.val < f'.val ∧
        PairwiseDistinct6 s0 s1 s2 d e' f' ∧ AllSameColor6 color5 s0 s1 s2 d e' f' := by
      by_cases h : e.val < f.val
      · exact ⟨e, f, h2e, h2f, h, hd, hm⟩
      · have hne : e.val ≠ f.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext he)
        exact ⟨f, e, h2f, h2e, by omega, swap45_d6 hd, swap45_m6 hm⟩
    rcases s45 with ⟨e, f, h2e, h2f, hef, hd, hm⟩
    by_cases h : d.val < e.val
    · exact ⟨d, e, f, h2d, h, by omega, hd, hm⟩
    · have hne : d.val ≠ e.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (Fin.ext he)
      exact ⟨e, d, f, h2e, by omega, hef, swap34_d6 hd, swap34_m6 hm⟩
  rcases p4 with ⟨s3, e, f, h23, h3e, h3f, hd, hm⟩
  by_cases h : e.val < f.val
  · exact ⟨s0, s1, s2, s3, e, f, h01, h12, h23, h3e, h, hd, hm⟩
  · have hne : e.val ≠ f.val := fun he => hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Fin.ext he)
    exact ⟨s0, s1, s2, s3, f, e, h01, h12, h23, h3f, by omega, swap45_d6 hd, swap45_m6 hm⟩

-- Soundness of recursive loop checkers!
theorem checkInv5Swap1XRow_sound {x : Nat} (h : checkInv5Swap1XRow x = true)
    {b c : Nat} (hb2 : 2 <= b) (hbc : b < c) (hc : c < Q) (hbx : b ≠ x) (hcx : c ≠ x) :
    col5Ord x b c = col5Ord (invN x) ((b * invN x) % Q) ((c * invN x) % Q) := by
  unfold checkInv5Swap1XRow at h
  have hloopC : ∀ b' c0, checkInv5Swap1XRow.loopB.loopC x (invN x) b' ((b' * invN x) % Q) c0 = true →
      ∀ c', c0 <= c' → c' < Q → c' ≠ x →
      col5Ord x b' c' = col5Ord (invN x) ((b' * invN x) % Q) ((c' * invN x) % Q) := by
    intro b' c0 hc0 c' hle hlt hne
    -- Strong downward induction on Q - c0
    induction hn : Q - c0 generalizing c0 with
    | zero => omega
    | succ m ih =>
      unfold checkInv5Swap1XRow.loopB.loopC at hc0
      have hnotge : ¬(c0 >= Q) := by omega
      simp only [hnotge, ↓reduceIte] at hc0
      by_cases hcx0 : c0 == x
      · simp only [hcx0, ↓reduceIte] at hc0
        have hc0x : c0 = x := beq_iff_eq.mp hcx0
        have hle' : c0 + 1 <= c' := by omega
        exact ih (c0 + 1) hc0 hle' (by omega)
      · simp only [hcx0, Bool.false_eq_true, ↓reduceIte] at hc0
        split at hc0
        · cases hc0
        · rename_i hneq
          by_cases heq : c0 = c'
          · subst heq
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hneq
            exact hneq
          · exact ih (c0 + 1) hc0 (by omega) (by omega)
  have hloopB : ∀ b0, checkInv5Swap1XRow.loopB x (invN x) b0 = true →
      ∀ b' c', b0 <= b' → b' < c' → c' < Q → b' ≠ x → c' ≠ x →
      col5Ord x b' c' = col5Ord (invN x) ((b' * invN x) % Q) ((c' * invN x) % Q) := by
    intro b0 hb0 b' c' hle hbc' hlt hbx' hcx'
    induction hn : (Q - 1) - b0 generalizing b0 with
    | zero => omega
    | succ m ih =>
      unfold checkInv5Swap1XRow.loopB at hb0
      have hnotge : ¬(b0 >= Q - 1) := by omega
      simp only [hnotge, ↓reduceIte] at hb0
      by_cases hbx0 : b0 == x
      · simp only [hbx0, ↓reduceIte] at hb0
        have hb0x : b0 = x := beq_iff_eq.mp hbx0
        exact ih (b0 + 1) hb0 (by omega) (by omega)
      · simp only [hbx0, Bool.false_eq_true, ↓reduceIte] at hb0
        split at hb0
        · rename_i hCok
          by_cases heq : b0 = b'
          · subst heq; exact hloopC b0 (b0 + 1) hCok c' (by omega) hlt hcx'
          · exact ih (b0 + 1) hb0 (by omega) (by omega)
        · cases hb0
  exact hloopB 2 h b c hb2 hbc hc hbx hcx

theorem checkT0Row_sound {a : Nat} (h : checkT0Row col5Raw col5Ord a = true)
    {b c d : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < Q)
    (col : Bool)
    (h1 : col5Raw a b c = col)
    (h2 : col5Raw a b d = col)
    (h3 : col5Raw a c d = col)
    (h4 : col5Raw b c d = col)
    (h5 : col5Ord ((b * invN a) % Q) ((c * invN a) % Q) ((d * invN a) % Q) = col)
    (h6 : col5Ord (((b - 1) * invN (a - 1)) % Q) (((c - 1) * invN (a - 1)) % Q) (((d - 1) * invN (a - 1)) % Q) = col) :
    False := by
  unfold checkT0Row at h
  have hD : ∀ b' c' d0, checkT0Row.loopB.loopC.loopD col5Raw col5Ord a (invN a) (invN (a - 1)) b' ((b' * invN a) % Q) (((b' - 1) * invN (a - 1)) % Q) c' (col5Raw a b' c') ((c' * invN a) % Q) (((c' - 1) * invN (a - 1)) % Q) d0 = true →
      ∀ d', d0 <= d' → d' < Q →
      col5Raw a b' d' = col5Raw a b' c' → col5Raw a c' d' = col5Raw a b' c' → col5Raw b' c' d' = col5Raw a b' c' →
      col5Ord ((b' * invN a) % Q) ((c' * invN a) % Q) ((d' * invN a) % Q) = col5Raw a b' c' →
      col5Ord (((b' - 1) * invN (a - 1)) % Q) (((c' - 1) * invN (a - 1)) % Q) (((d' - 1) * invN (a - 1)) % Q) = col5Raw a b' c' → False := by
    intro b' c' d0 hd0 d' hle hlt e2 e3 e4 e5 e6
    induction hn : Q - d0 generalizing d0 with
    | zero => omega
    | succ m ih =>
      unfold checkT0Row.loopB.loopC.loopD at hd0
      have hng : ¬(d0 >= Q) := by omega
      simp only [hng, ↓reduceIte] at hd0
      by_cases heq : d0 = d'
      · subst heq; simp [e2, e3, e4, e5, e6] at hd0
      · split at hd0
        · exact ih (d0 + 1) hd0 (by omega) (by omega)
        · split at hd0
          · exact ih (d0 + 1) hd0 (by omega) (by omega)
          · split at hd0
            · exact ih (d0 + 1) hd0 (by omega) (by omega)
            · split at hd0
              · exact ih (d0 + 1) hd0 (by omega) (by omega)
              · split at hd0
                · exact ih (d0 + 1) hd0 (by omega) (by omega)
                · cases hd0
  have hC : ∀ b' c0, checkT0Row.loopB.loopC col5Raw col5Ord a (invN a) (invN (a - 1)) b' ((b' * invN a) % Q) (((b' - 1) * invN (a - 1)) % Q) c0 = true →
      ∀ c' d', c0 <= c' → c' < d' → d' < Q →
      col5Raw a b' d' = col5Raw a b' c' → col5Raw a c' d' = col5Raw a b' c' → col5Raw b' c' d' = col5Raw a b' c' →
      col5Ord ((b' * invN a) % Q) ((c' * invN a) % Q) ((d' * invN a) % Q) = col5Raw a b' c' →
      col5Ord (((b' - 1) * invN (a - 1)) % Q) (((c' - 1) * invN (a - 1)) % Q) (((d' - 1) * invN (a - 1)) % Q) = col5Raw a b' c' → False := by
    intro b' c0 hc0 c' d' hle hlt1 hlt2 e2 e3 e4 e5 e6
    induction hn : (Q - 1) - c0 generalizing c0 with
    | zero => omega
    | succ m ih =>
      unfold checkT0Row.loopB.loopC at hc0
      have hng : ¬(c0 >= Q - 1) := by omega
      simp only [hng, ↓reduceIte] at hc0
      split at hc0
      · rename_i hDok
        by_cases heq : c0 = c'
        · subst heq; exact hD b' c0 (c0 + 1) hDok d' (by omega) hlt2 e2 e3 e4 e5 e6
        · exact ih (c0 + 1) hc0 (by omega) (by omega)
      · cases hc0
  have hB : ∀ b0, checkT0Row.loopB col5Raw col5Ord a (invN a) (invN (a - 1)) b0 = true →
      ∀ b' c' d', b0 <= b' → b' < c' → c' < d' → d' < Q →
      col5Raw a b' d' = col5Raw a b' c' → col5Raw a c' d' = col5Raw a b' c' → col5Raw b' c' d' = col5Raw a b' c' →
      col5Ord ((b' * invN a) % Q) ((c' * invN a) % Q) ((d' * invN a) % Q) = col5Raw a b' c' →
      col5Ord (((b' - 1) * invN (a - 1)) % Q) (((c' - 1) * invN (a - 1)) % Q) (((d' - 1) * invN (a - 1)) % Q) = col5Raw a b' c' → False := by
    intro b0 hb0 b' c' d' hle h1' h2' h3' e2 e3 e4 e5 e6
    induction hn : (Q - 2) - b0 generalizing b0 with
    | zero => omega
    | succ m ih =>
      unfold checkT0Row.loopB at hb0
      have hng : ¬(b0 >= Q - 2) := by omega
      simp only [hng, ↓reduceIte] at hb0
      split at hb0
      · rename_i hCok
        by_cases heq : b0 = b'
        · subst heq; exact hC b0 (b0 + 1) hCok c' d' (by omega) h2' h3' e2 e3 e4 e5 e6
        · exact ih (b0 + 1) hb0 (by omega) (by omega)
      · cases hb0
  exact hB (a + 1) h b c d (by omega) hbc hcd hd (by rw [h1, h2]) (by rw [h1, h3]) (by rw [h1, h4]) (by rw [h1, h5]) (by rw [h1, h6])

theorem checkT1Row_sound {a : Nat} (h : checkT1Row a = true)
    {i b c : Nat} (hi : i < K) (hab : a < b) (hbc : b < c) (hc : c < Q)
    (col : Bool)
    (h1 : col5Raw a b c = col)
    (h2 : col4Raw i a b = col)
    (h3 : col4Raw i a c = col)
    (h4 : col4Raw i b c = col)
    (h5 : col4Ord i ((b * invN a) % Q) ((c * invN a) % Q) = col)
    (h6 : col4Ord i (((b - 1) * invN (a - 1)) % Q) (((c - 1) * invN (a - 1)) % Q) = col) :
    False := by
  have hi_ok := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hC : ∀ b' c0, checkT1Row.loopB.loopC a (invN a) (invN (a - 1)) i b' (col4Raw i a b') ((b' * invN a) % Q) (((b' - 1) * invN (a - 1)) % Q) c0 = true →
      ∀ c', c0 <= c' → c' < Q →
      col5Raw a b' c' = col4Raw i a b' → col4Raw i a c' = col4Raw i a b' → col4Raw i b' c' = col4Raw i a b' →
      col4Ord i ((b' * invN a) % Q) ((c' * invN a) % Q) = col4Raw i a b' →
      col4Ord i (((b' - 1) * invN (a - 1)) % Q) (((c' - 1) * invN (a - 1)) % Q) = col4Raw i a b' → False := by
    intro b' c0 hc0 c' hle hlt e1 e3 e4 e5 e6
    induction hn : Q - c0 generalizing c0 with
    | zero => omega
    | succ m ih =>
      unfold checkT1Row.loopB.loopC at hc0
      have hng : ¬(c0 >= Q) := by omega
      simp only [hng, ↓reduceIte] at hc0
      by_cases heq : c0 = c'
      · subst heq; simp [e1, e3, e4, e5, e6] at hc0
      · split at hc0
        · exact ih (c0 + 1) hc0 (by omega) (by omega)
        · split at hc0
          · exact ih (c0 + 1) hc0 (by omega) (by omega)
          · split at hc0
            · exact ih (c0 + 1) hc0 (by omega) (by omega)
            · split at hc0
              · exact ih (c0 + 1) hc0 (by omega) (by omega)
              · split at hc0
                · exact ih (c0 + 1) hc0 (by omega) (by omega)
                · cases hc0
  have hB : ∀ b0, checkT1Row.loopB a (invN a) (invN (a - 1)) i b0 = true →
      ∀ b' c', b0 <= b' → b' < c' → c' < Q →
      col5Raw a b' c' = col4Raw i a b' → col4Raw i a c' = col4Raw i a b' → col4Raw i b' c' = col4Raw i a b' →
      col4Ord i ((b' * invN a) % Q) ((c' * invN a) % Q) = col4Raw i a b' →
      col4Ord i (((b' - 1) * invN (a - 1)) % Q) (((c' - 1) * invN (a - 1)) % Q) = col4Raw i a b' → False := by
    intro b0 hb0 b' c' hle hlt1 hlt2 e1 e3 e4 e5 e6
    induction hn : (Q - 1) - b0 generalizing b0 with
    | zero => omega
    | succ m ih =>
      unfold checkT1Row.loopB at hb0
      have hng : ¬(b0 >= Q - 1) := by omega
      simp only [hng, ↓reduceIte] at hb0
      split at hb0
      · rename_i hCok
        by_cases heq : b0 = b'
        · subst heq; exact hC b0 (b0 + 1) hCok c' (by omega) hlt2 e1 e3 e4 e5 e6
        · exact ih (b0 + 1) hb0 (by omega) (by omega)
      · cases hb0
  exact hB (a + 1) hi_ok b c (by omega) hbc hc (by rw [h1, h2]) (by rw [h2, h3]) (by rw [h2, h4]) (by rw [h2, h5]) (by rw [h2, h6])

-- Helper: reorder the last 4 arguments of `col5Fin p0 x1 x2 x3 x4` into sorted `a < b < c < d`
theorem col5Fin_sort_last4
    (h1x_inv : ∀ x b c, 2 <= x → x < Q → 2 <= b → b < c → c < Q → b ≠ x → c ≠ x →
        col5Ord x b c = col5Ord (invN x) ((b * invN x) % Q) ((c * invN x) % Q))
    {p0 x1 x2 x3 x4 : Nat}
    (hp0 : p0 < Q) (hx1 : x1 < Q) (hx2 : x2 < Q) (hx3 : x3 < Q) (hx4 : x4 < Q)
    (h01 : p0 ≠ x1) (h02 : p0 ≠ x2) (h03 : p0 ≠ x3) (h04 : p0 ≠ x4)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    ∀ a b c d, a < b → b < c → c < d →
      (a = x1 ∨ a = x2 ∨ a = x3 ∨ a = x4) →
      (b = x1 ∨ b = x2 ∨ b = x3 ∨ b = x4) →
      (c = x1 ∨ c = x2 ∨ c = x3 ∨ c = x4) →
      (d = x1 ∨ d = x2 ∨ d = x3 ∨ d = x4) →
      col5Fin p0 x1 x2 x3 x4 = col5Fin p0 a b c d := by
  intro a b c d hab hbc hcd ha hb hc hd
  -- Move `a` into position 1 using at most 1 swap with x1 (via col5Fin_swap12, swap23, swap34),
  -- then the remaining 3 positions {b, c, d} are invariant under col5Fin_swap23 & col5Fin_swap34!
  have hmove_a : ∃ u v w, u < Q ∧ v < Q ∧ w < Q ∧
      p0 ≠ a ∧ p0 ≠ u ∧ p0 ≠ v ∧ p0 ≠ w ∧ a ≠ u ∧ a ≠ v ∧ a ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (b = u ∨ b = v ∨ b = w) ∧ (c = u ∨ c = v ∨ c = w) ∧ (d = u ∨ d = v ∨ d = w) ∧
      col5Fin p0 x1 x2 x3 x4 = col5Fin p0 a u v w := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨x2, x3, x4, hx2, hx3, hx4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
             by omega, by omega, by omega, rfl⟩
    · exact ⟨x1, x3, x4, hx1, hx3, hx4, h02, h01, h03, h04, Ne.symm h12, h23, h24, h13, h14, h34,
             by omega, by omega, by omega,
             col5Fin_swap12 h1x_inv hp0 hx1 hx2 hx3 hx4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    · refine ⟨x1, x2, x4, hx1, hx2, hx4, h03, h01, h02, h04, Ne.symm h13, Ne.symm h23, h34, h12, h14, h24,
              by omega, by omega, by omega, ?_⟩
      rw [col5Fin_swap23, col5Fin_swap12 h1x_inv hp0 hx1 hx3 hx2 hx4 h01 h03 h02 h04 h13 h12 h14 (Ne.symm h23) h34 h24]
    · refine ⟨x1, x2, x3, hx1, hx2, hx3, h04, h01, h02, h03, Ne.symm h14, Ne.symm h24, Ne.symm h34, h12, h13, h23,
              by omega, by omega, by omega, ?_⟩
      rw [col5Fin_swap34, col5Fin_swap23,
          col5Fin_swap12 h1x_inv hp0 hx1 hx4 hx2 hx3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23]
  rcases hmove_a with ⟨u, v, w, _, _, _, _, _, _, _, _, _, _, huv, huw, hvw, hb', hc', hd', heq⟩
  rw [heq]
  -- Now {u, v, w} = {b, c, d} as sets of 3 distinct elements; permute (u, v, w) -> (b, c, d) via swap23 & swap34!
  rcases hb' with rfl | rfl | rfl
  · rcases hc' with h1 | rfl | rfl
    · omega
    · have : d = w := by omega
      subst this; rfl
    · have : d = v := by omega
      subst this; exact col5Fin_swap34 p0 a b d c
  · rcases hc' with rfl | h1 | rfl
    · have : d = w := by omega
      subst this; exact col5Fin_swap23 p0 a c b d
    · omega
    · have : d = u := by omega
      subst this; rw [col5Fin_swap23, col5Fin_swap34]
  · rcases hc' with rfl | rfl | h1
    · have : d = v := by omega
      subst this; rw [col5Fin_swap34, col5Fin_swap23]
    · have : d = u := by omega
      subst this; rw [col5Fin_swap34, col5Fin_swap23, col5Fin_swap34]
    · omega

-- Helper: reorder the last 3 arguments of `col4Fin i p0 x1 x2 x3` into sorted `a < b < c`
theorem col4Fin_sort_last3 {i p0 x1 x2 x3 : Nat} (hi : i < K)
    (hp0 : p0 < Q) (hx1 : x1 < Q) (hx2 : x2 < Q) (hx3 : x3 < Q)
    (h01 : p0 ≠ x1) (h02 : p0 ≠ x2) (h03 : p0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    ∀ a b c, a < b → b < c →
      (a = x1 ∨ a = x2 ∨ a = x3) → (b = x1 ∨ b = x2 ∨ b = x3) → (c = x1 ∨ c = x2 ∨ c = x3) →
      col4Fin i p0 x1 x2 x3 = col4Fin i p0 a b c := by
  intro a b c hab hbc ha hb hc
  rcases ha with rfl | rfl | rfl
  · rcases hb with h1 | rfl | rfl
    · omega
    · have : c = x3 := by omega
      subst this; rfl
    · have : c = x2 := by omega
      subst this; exact col4Fin_swap23 i p0 a c b
  · rw [col4Fin_swap12 hi hp0 hx1 hx2 hx3 h01 h02 h03 h12 h13 h23]
    rcases hb with rfl | h1 | rfl
    · have : c = x3 := by omega
      subst this; rfl
    · omega
    · have : c = x1 := by omega
      subst this; exact col4Fin_swap23 i p0 a c b
  · rw [col4Fin_swap23, col4Fin_swap12 hi hp0 hx1 hx3 hx2 h01 h03 h02 h13 h12 (Ne.symm h23)]
    rcases hb with rfl | rfl | h1
    · have : c = x2 := by omega
      subst this; rfl
    · have : c = x1 := by omega
      subst this; exact col4Fin_swap23 i p0 a c b
    · omega

-- Helper: sort 4 distinct Nat values < Q into a < b < c < d
theorem sort4_nat {x1 x2 x3 x4 : Nat}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
      (a = x1 ∨ a = x2 ∨ a = x3 ∨ a = x4) ∧
      (b = x1 ∨ b = x2 ∨ b = x3 ∨ b = x4) ∧
      (c = x1 ∨ c = x2 ∨ c = x3 ∨ c = x4) ∧
      (d = x1 ∨ d = x2 ∨ d = x3 ∨ d = x4) ∧
      (x1 = a ∨ x1 = b ∨ x1 = c ∨ x1 = d) ∧
      (x2 = a ∨ x2 = b ∨ x2 = c ∨ x2 = d) ∧
      (x3 = a ∨ x3 = b ∨ x3 = c ∨ x3 = d) ∧
      (x4 = a ∨ x4 = b ∨ x4 = c ∨ x4 = d) := by
  -- 3-step sort of 4 elements
  have s3 : ∀ u v w : Nat, u ≠ v → u ≠ w → v ≠ w →
      ∃ p q r, p < q ∧ q < r ∧
        (p = u ∨ p = v ∨ p = w) ∧ (q = u ∨ q = v ∨ q = w) ∧ (r = u ∨ r = v ∨ r = w) ∧
        (u = p ∨ u = q ∨ u = r) ∧ (v = p ∨ v = q ∨ v = r) ∧ (w = p ∨ w = q ∨ w = r) := by
    intro u v w huv huw hvw
    by_cases h1 : u < v <;> by_cases h2 : v < w <;> by_cases h3 : u < w
    · exact ⟨u, v, w, h1, h2, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · omega
    · exact ⟨u, w, v, h3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨w, u, v, by omega, h1, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨v, u, w, by omega, h3, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨v, w, u, h2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · omega
    · exact ⟨w, v, u, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases s3 x2 x3 x4 h23 h24 h34 with ⟨p, q, r, hpq, hqr, hp, hq, hr, hx2, hx3, hx4⟩
  by_cases h1 : x1 < p
  · exact ⟨x1, p, q, r, h1, hpq, hqr, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h2 : x1 < q
    · exact ⟨p, x1, q, r, by omega, h2, hqr, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h3 : x1 < r
      · exact ⟨p, q, x1, r, hpq, by omega, h3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨p, q, r, x1, hpq, hqr, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sort3_nat {x1 x2 x3 : Nat} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    ∃ a b c, a < b ∧ b < c ∧
      (a = x1 ∨ a = x2 ∨ a = x3) ∧ (b = x1 ∨ b = x2 ∨ b = x3) ∧ (c = x1 ∨ c = x2 ∨ c = x3) ∧
      (x1 = a ∨ x1 = b ∨ x1 = c) ∧ (x2 = a ∨ x2 = b ∨ x2 = c) ∧ (x3 = a ∨ x3 = b ∨ x3 = c) := by
  by_cases h1 : x1 < x2 <;> by_cases h2 : x2 < x3 <;> by_cases h3 : x1 < x3
  · exact ⟨x1, x2, x3, h1, h2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · omega
  · exact ⟨x1, x3, x2, h3, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨x3, x1, x2, by omega, h1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨x2, x1, x3, by omega, h3, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨x2, x3, x1, h2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · omega
  · exact ⟨x3, x2, x1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem col5Ord_eq_raw {a b c : Nat} (hab : a < b) (hbc : b < c) : col5Ord a b c = col5Raw a b c := by
  unfold col5Ord; rw [sort3_sorted hab hbc]

theorem col4Ord_eq_raw {i a b : Nat} (hab : a < b) : col4Ord i a b = col4Raw i a b := by
  unfold col4Ord; rw [sort2_sorted hab]

theorem col5Fin_0a {a b c d : Nat} (ha : 2 <= a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < Q) :
    col5Fin 0 a b c d = col5Ord ((b * invN a) % Q) ((c * invN a) % Q) ((d * invN a) % Q) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col5Fin; dsimp only; rw [hs a, hs b, hs c, hs d]

theorem col5Fin_1a {a b c d : Nat} (ha : 2 <= a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < Q) :
    col5Fin 1 a b c d = col5Ord (((b - 1) * invN (a - 1)) % Q) (((c - 1) * invN (a - 1)) % Q) (((d - 1) * invN (a - 1)) % Q) := by
  have hs : ∀ u, 1 <= u → subN u 1 = u - 1 := fun u hu => by unfold subN; simp [hu]
  unfold col5Fin; dsimp only
  rw [hs a (by omega), hs b (by omega), hs c (by omega), hs d (by omega)]

theorem col4Fin_0a {i a b c : Nat} (ha : 2 <= a) (hab : a < b) (hbc : b < c) (hc : c < Q) :
    col4Fin i 0 a b c = col4Ord i ((b * invN a) % Q) ((c * invN a) % Q) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col4Fin; dsimp only; rw [hs a, hs b, hs c]

theorem col4Fin_1a {i a b c : Nat} (ha : 2 <= a) (hab : a < b) (hbc : b < c) (hc : c < Q) :
    col4Fin i 1 a b c = col4Ord i (((b - 1) * invN (a - 1)) % Q) (((c - 1) * invN (a - 1)) % Q) := by
  have hs : ∀ u, 1 <= u → subN u 1 = u - 1 := fun u hu => by unfold subN; simp [hu]
  unfold col4Fin; dsimp only; rw [hs a (by omega), hs b (by omega), hs c (by omega)]

theorem col3Fin_0a {i j a b : Nat} (ha : 2 <= a) (hab : a < b) (hb : b < Q) :
    col3Fin i j 0 a b = col3Raw i j ((b * invN a) % Q) := by
  have hs : ∀ u, subN u 0 = u := fun u => by unfold subN; simp
  unfold col3Fin; dsimp only; rw [hs a, hs b]

theorem col3Fin_1a {i j a b : Nat} (ha : 2 <= a) (hab : a < b) (hb : b < Q) :
    col3Fin i j 1 a b = col3Raw i j (((b - 1) * invN (a - 1)) % Q) := by
  have hs : ∀ u, 1 <= u → subN u 1 = u - 1 := fun u hu => by unfold subN; simp [hu]
  unfold col3Fin; dsimp only; rw [hs a (by omega), hs b (by omega)]

theorem col5Ord_eq_raw_of_mem {u v w p q r : Nat}
    (hu : u = p ∨ u = q ∨ u = r) (hv : v = p ∨ v = q ∨ v = r) (hw : w = p ∨ w = q ∨ w = r)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hpq : p < q) (hqr : q < r) :
    col5Ord u v w = col5Raw p q r := by
  rw [← col5Ord_eq_raw hpq hqr]
  rcases hu with rfl | rfl | rfl
  · rcases hv with h1 | rfl | rfl
    · omega
    · have : w = r := by omega
      subst this; rfl
    · have : w = q := by omega
      subst this; exact col5Ord_swap12 _ _ _
  · rcases hv with rfl | h1 | rfl
    · have : w = r := by omega
      subst this; exact col5Ord_swap01 _ _ _
    · omega
    · have : w = p := by omega
      subst this; rw [col5Ord_swap12, col5Ord_swap01, col5Ord_swap12]
  · rcases hv with rfl | rfl | h1
    · have : w = q := by omega
      subst this; rw [col5Ord_swap01, col5Ord_swap12]
    · have : w = p := by omega
      subst this; rw [col5Ord_swap01, col5Ord_swap12, col5Ord_swap01]
    · omega

theorem get3_of_4 {x1 x2 x3 x4 p q r : Nat} {col : Bool}
    (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n14 : x1 ≠ x4) (n23 : x2 ≠ x3) (n24 : x2 ≠ x4) (n34 : x3 ≠ x4)
    (hf0 : col5Ord x1 x2 x3 = col) (hf1 : col5Ord x1 x2 x4 = col)
    (hf2 : col5Ord x1 x3 x4 = col) (hf3 : col5Ord x2 x3 x4 = col)
    (hpq : p < q) (hqr : q < r)
    (hp : p = x1 ∨ p = x2 ∨ p = x3 ∨ p = x4)
    (hq : q = x1 ∨ q = x2 ∨ q = x3 ∨ q = x4)
    (hr : r = x1 ∨ r = x2 ∨ r = x3 ∨ r = x4) :
    col5Raw p q r = col := by
  by_cases e4 : x4 = p ∨ x4 = q ∨ x4 = r
  · by_cases e3 : x3 = p ∨ x3 = q ∨ x3 = r
    · by_cases e2 : x2 = p ∨ x2 = q ∨ x2 = r
      · rw [← col5Ord_eq_raw_of_mem e2 e3 e4 n23 n24 n34 hpq hqr]; exact hf3
      · rw [← col5Ord_eq_raw_of_mem (by omega) e3 e4 n13 n14 n34 hpq hqr]; exact hf2
    · rw [← col5Ord_eq_raw_of_mem (by omega) (by omega) e4 n12 n14 n24 hpq hqr]; exact hf1
  · rw [← col5Ord_eq_raw_of_mem (by omega) (by omega) (by omega) n12 n13 n23 hpq hqr]; exact hf0

-- Main soundness theorem combining all t = 0, 1, 2, 3, 4 cases!
theorem no_mono6_of_checks
    (hInv5 : ∀ a, 2 <= a → a < Q → checkInv5Swap1XRow a = true)
    (hT0 : ∀ a, 2 <= a → a < Q → checkT0Row col5Raw col5Ord a = true)
    (hT1 : ∀ a, 2 <= a → a < Q → checkT1Row a = true)
    (hT2 : checkT2 = true)
    (hT3 : checkT3 = true)
    (hT4 : checkT4 = true) :
    ∀ v0 v1 v2 v3 v4 v5 : V,
      PairwiseDistinct6 v0 v1 v2 v3 v4 v5 →
      ¬ AllSameColor6 color5 v0 v1 v2 v3 v4 v5 := by
  have h1x_inv : ∀ x b c, 2 <= x → x < Q → 2 <= b → b < c → c < Q → b ≠ x → c ≠ x →
      col5Ord x b c = col5Ord (invN x) ((b * invN x) % Q) ((c * invN x) % Q) :=
    fun x b c hx2 hx hb2 hbc hc hbx hcx => checkInv5Swap1XRow_sound (hInv5 x hx2 hx) hb2 hbc hc hbx hcx
  intro v0 v1 v2 v3 v4 v5 hd hm
  rcases sort6 hd hm with ⟨s0, s1, s2, s3, s4, s5, h01, h12, h23, h34, h45, _, hm⟩
  rcases hm with ⟨col, hf0, hf1, hf2, hf3, hf4, hf5⟩
  -- Unfold color5 on all 6 already-sorted 5-element faces!
  simp only [color5, sortList_sorted5 h01 h12 h23 h34, sortList_sorted5 h01 h12 h23 (Nat.lt_trans h34 h45),
             sortList_sorted5 h01 h12 (Nat.lt_trans h23 h34) h45,
             sortList_sorted5 h01 (Nat.lt_trans h12 h23) h34 h45,
             sortList_sorted5 (Nat.lt_trans h01 h12) h23 h34 h45,
             sortList_sorted5 h12 h23 h34 h45, color5Sorted] at hf0 hf1 hf2 hf3 hf4 hf5
  have hs5_lt : s5.val < Q + K := by have := s5.isLt; have := hN_eq; omega
  by_cases ht0 : s5.val < Q
  · -- Case t = 0: all 6 points are finite (< Q)!
    have hs0 : s0.val < Q := by omega
    have hs1 : s1.val < Q := by omega
    have hs2 : s2.val < Q := by omega
    have hs3 : s3.val < Q := by omega
    have hs4 : s4.val < Q := by omega
    simp only [ht0, hs4, ↓reduceIte] at hf0 hf1 hf2 hf3 hf4 hf5
    -- Map (s0, s1) ↦ (0, 1) via affine f(z) = (subN z s0 * invN (subN s1 s0)) % Q
    let dd := subN s1.val s0.val
    have hdd_lt : dd < Q := subN_lt hs1 hs0
    have hdd_ne : dd ≠ 0 := subN_ne_zero hs1 hs0 (by omega)
    let cc := invN dd
    have hcc_lt : cc < Q := invN_lt hdd_ne hdd_lt
    have hcc_ne : cc ≠ 0 := Nat.ne_of_gt (invN_pos hdd_ne hdd_lt)
    let f := fun z => (subN z s0.val * cc) % Q
    have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
    have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
      intro x y hx hy hxy
      have h1 : (cc * subN x s0.val) % Q = (cc * subN y s0.val) % Q := by simpa only [f, Nat.mul_comm] using hxy
      have h2 := mul_cancel_mod hcc_ne hcc_lt (subN_lt hx hs0) (subN_lt hy hs0) h1
      have h3 : (subN x s0.val + s0.val) % Q = (subN y s0.val + s0.val) % Q := by rw [h2]
      rw [subN_add_right hx hs0, subN_add_right hy hs0] at h3; exact h3
    have hfs0 : f s0.val = 0 := by simp [f, subN]
    have hfs1 : f s1.val = 1 := by simp only [f]; exact mul_invN hdd_ne hdd_lt
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 hs3 hs4 (by omega)] at hf0
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 hs3 ht0 (by omega)] at hf1
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 hs4 ht0 (by omega)] at hf2
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs3 hs4 ht0 (by omega)] at hf3
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs2 hs3 hs4 ht0 (by omega)] at hf4
    rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs1 hs2 hs3 hs4 ht0 (by omega)] at hf5
    change col5Fin (f s0.val) (f s1.val) (f s2.val) (f s3.val) (f s4.val) = col at hf0
    change col5Fin (f s0.val) (f s1.val) (f s2.val) (f s3.val) (f s5.val) = col at hf1
    change col5Fin (f s0.val) (f s1.val) (f s2.val) (f s4.val) (f s5.val) = col at hf2
    change col5Fin (f s0.val) (f s1.val) (f s3.val) (f s4.val) (f s5.val) = col at hf3
    change col5Fin (f s0.val) (f s2.val) (f s3.val) (f s4.val) (f s5.val) = col at hf4
    change col5Fin (f s1.val) (f s2.val) (f s3.val) (f s4.val) (f s5.val) = col at hf5
    rw [hfs0, hfs1] at hf0 hf1 hf2 hf3; rw [hfs0] at hf4; rw [hfs1] at hf5
    let x1 := f s2.val; let x2 := f s3.val; let x3 := f s4.val; let x4 := f s5.val
    have hx1_ge2 : 2 <= x1 := by
      have a : x1 ≠ 0 := fun h => by have := hf_inj s0.val s2.val hs0 hs2 (by rw [hfs0]; exact h.symm); omega
      have b : x1 ≠ 1 := fun h => by have := hf_inj s1.val s2.val hs1 hs2 (by rw [hfs1]; exact h.symm); omega
      omega
    have hx2_ge2 : 2 <= x2 := by
      have a : x2 ≠ 0 := fun h => by have := hf_inj s0.val s3.val hs0 hs3 (by rw [hfs0]; exact h.symm); omega
      have b : x2 ≠ 1 := fun h => by have := hf_inj s1.val s3.val hs1 hs3 (by rw [hfs1]; exact h.symm); omega
      omega
    have hx3_ge2 : 2 <= x3 := by
      have a : x3 ≠ 0 := fun h => by have := hf_inj s0.val s4.val hs0 hs4 (by rw [hfs0]; exact h.symm); omega
      have b : x3 ≠ 1 := fun h => by have := hf_inj s1.val s4.val hs1 hs4 (by rw [hfs1]; exact h.symm); omega
      omega
    have hx4_ge2 : 2 <= x4 := by
      have a : x4 ≠ 0 := fun h => by have := hf_inj s0.val s5.val hs0 ht0 (by rw [hfs0]; exact h.symm); omega
      have b : x4 ≠ 1 := fun h => by have := hf_inj s1.val s5.val hs1 ht0 (by rw [hfs1]; exact h.symm); omega
      omega
    have n12 : x1 ≠ x2 := fun h => by have := hf_inj s2.val s3.val hs2 hs3 h; omega
    have n13 : x1 ≠ x3 := fun h => by have := hf_inj s2.val s4.val hs2 hs4 h; omega
    have n14 : x1 ≠ x4 := fun h => by have := hf_inj s2.val s5.val hs2 ht0 h; omega
    have n23 : x2 ≠ x3 := fun h => by have := hf_inj s3.val s4.val hs3 hs4 h; omega
    have n24 : x2 ≠ x4 := fun h => by have := hf_inj s3.val s5.val hs3 ht0 h; omega
    have n34 : x3 ≠ x4 := fun h => by have := hf_inj s4.val s5.val hs4 ht0 h; omega
    rcases sort4_nat n12 n13 n14 n23 n24 n34 with ⟨a, b, c, d, hab, hbc, hcd, ha, hb, hc, hd', hx1m, hx2m, hx3m, hx4m⟩
    have ha2 : 2 <= a := by rcases ha with rfl | rfl | rfl | rfl <;> omega
    have hdQ : d < Q := by rcases hd' with rfl | rfl | rfl | rfl <;> exact hf_lt _
    -- Match the 4 faces {0, 1, ...} against (a,b,c), (a,b,d), (a,c,d), (b,c,d)!
    rw [col5Fin_01 (hf_lt _) (hf_lt _) (hf_lt _)] at hf0 hf1 hf2 hf3
    have e_abc := get3_of_4 n12 n13 n14 n23 n24 n34 hf0 hf1 hf2 hf3 hab hbc ha hb hc
    have e_abd := get3_of_4 n12 n13 n14 n23 n24 n34 hf0 hf1 hf2 hf3 hab (Nat.lt_trans hbc hcd) ha hb hd'
    have e_acd := get3_of_4 n12 n13 n14 n23 n24 n34 hf0 hf1 hf2 hf3 (Nat.lt_trans hab hbc) hcd ha hc hd'
    have e_bcd := get3_of_4 n12 n13 n14 n23 n24 n34 hf0 hf1 hf2 hf3 hbc hcd hb hc hd'
    -- Faces 5 and 6 via col5Fin_sort_last4!
    have e_0 := hf4
    rw [col5Fin_sort_last4 h1x_inv hQ_pos (hf_lt _) (hf_lt _) (hf_lt _) (hf_lt _)
          (by omega) (by omega) (by omega) (by omega) n12 n13 n14 n23 n24 n34 a b c d hab hbc hcd ha hb hc hd'] at e_0
    rw [col5Fin_0a ha2 hab hbc hcd hdQ] at e_0
    have e_1 := hf5
    have h1ltQ : 1 < Q := by have := hQ_ge4; omega
    rw [col5Fin_sort_last4 h1x_inv h1ltQ (hf_lt _) (hf_lt _) (hf_lt _) (hf_lt _)
          (by omega) (by omega) (by omega) (by omega) n12 n13 n14 n23 n24 n34 a b c d hab hbc hcd ha hb hc hd'] at e_1
    rw [col5Fin_1a ha2 hab hbc hcd hdQ] at e_1
    exact checkT0Row_sound (hT0 a ha2 (by omega)) hab hbc hcd hdQ col e_abc e_abd e_acd e_bcd e_0 e_1
  · by_cases ht1 : s4.val < Q
    · -- Case t = 1: 5 finite points s0..s4 < Q and 1 infinity s5 >= Q
      have hs0 : s0.val < Q := by omega
      have hs1 : s1.val < Q := by omega
      have hs2 : s2.val < Q := by omega
      have hs3 : s3.val < Q := by omega
      have hi : s5.val - Q < K := by omega
      simp only [ht0, ht1, hs3, ↓reduceIte] at hf0 hf1 hf2 hf3 hf4 hf5
      let i := s5.val - Q
      let dd := subN s1.val s0.val
      have hdd_lt : dd < Q := subN_lt hs1 hs0
      have hdd_ne : dd ≠ 0 := subN_ne_zero hs1 hs0 (by omega)
      let cc := invN dd
      have hcc_lt : cc < Q := invN_lt hdd_ne hdd_lt
      have hcc_ne : cc ≠ 0 := Nat.ne_of_gt (invN_pos hdd_ne hdd_lt)
      let f := fun z => (subN z s0.val * cc) % Q
      have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
      have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
        intro x y hx hy hxy
        have h1 : (cc * subN x s0.val) % Q = (cc * subN y s0.val) % Q := by simpa only [f, Nat.mul_comm] using hxy
        have h2 := mul_cancel_mod hcc_ne hcc_lt (subN_lt hx hs0) (subN_lt hy hs0) h1
        have h3 : (subN x s0.val + s0.val) % Q = (subN y s0.val + s0.val) % Q := by rw [h2]
        rw [subN_add_right hx hs0, subN_add_right hy hs0] at h3; exact h3
      have hfs0 : f s0.val = 0 := by simp [f, subN]
      have hfs1 : f s1.val = 1 := by simp only [f]; exact mul_invN hdd_ne hdd_lt
      rw [← col5Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 hs3 ht1 (by omega)] at hf0
      rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 hs3 (by omega)] at hf1
      rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 ht1 (by omega)] at hf2
      rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs3 ht1 (by omega)] at hf3
      rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs0 hs2 hs3 ht1 (by omega)] at hf4
      rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs1 hs2 hs3 ht1 (by omega)] at hf5
      change col5Fin (f s0.val) (f s1.val) (f s2.val) (f s3.val) (f s4.val) = col at hf0
      change col4Fin i (f s0.val) (f s1.val) (f s2.val) (f s3.val) = col at hf1
      change col4Fin i (f s0.val) (f s1.val) (f s2.val) (f s4.val) = col at hf2
      change col4Fin i (f s0.val) (f s1.val) (f s3.val) (f s4.val) = col at hf3
      change col4Fin i (f s0.val) (f s2.val) (f s3.val) (f s4.val) = col at hf4
      change col4Fin i (f s1.val) (f s2.val) (f s3.val) (f s4.val) = col at hf5
      rw [hfs0, hfs1] at hf0 hf1 hf2 hf3; rw [hfs0] at hf4; rw [hfs1] at hf5
      let x1 := f s2.val; let x2 := f s3.val; let x3 := f s4.val
      have hx1_ge2 : 2 <= x1 := by
        have a : x1 ≠ 0 := fun h => by have := hf_inj s0.val s2.val hs0 hs2 (by rw [hfs0]; exact h.symm); omega
        have b : x1 ≠ 1 := fun h => by have := hf_inj s1.val s2.val hs1 hs2 (by rw [hfs1]; exact h.symm); omega
        omega
      have hx2_ge2 : 2 <= x2 := by
        have a : x2 ≠ 0 := fun h => by have := hf_inj s0.val s3.val hs0 hs3 (by rw [hfs0]; exact h.symm); omega
        have b : x2 ≠ 1 := fun h => by have := hf_inj s1.val s3.val hs1 hs3 (by rw [hfs1]; exact h.symm); omega
        omega
      have hx3_ge2 : 2 <= x3 := by
        have a : x3 ≠ 0 := fun h => by have := hf_inj s0.val s4.val hs0 ht1 (by rw [hfs0]; exact h.symm); omega
        have b : x3 ≠ 1 := fun h => by have := hf_inj s1.val s4.val hs1 ht1 (by rw [hfs1]; exact h.symm); omega
        omega
      have n12 : x1 ≠ x2 := fun h => by have := hf_inj s2.val s3.val hs2 hs3 h; omega
      have n13 : x1 ≠ x3 := fun h => by have := hf_inj s2.val s4.val hs2 ht1 h; omega
      have n23 : x2 ≠ x3 := fun h => by have := hf_inj s3.val s4.val hs3 ht1 h; omega
      rcases sort3_nat n12 n13 n23 with ⟨a, b, c, hab, hbc, ha, hb, hc', hx1m, hx2m, hx3m⟩
      have ha2 : 2 <= a := by rcases ha with rfl | rfl | rfl <;> omega
      have hcQ : c < Q := by rcases hc' with rfl | rfl | rfl <;> exact hf_lt _
      rw [col5Fin_01 (hf_lt _) (hf_lt _) (hf_lt _)] at hf0
      rw [col4Fin_01 (hf_lt _) (hf_lt _)] at hf1 hf2 hf3
      have e_abc : col5Raw a b c = col := by
        rw [← col5Ord_eq_raw_of_mem hx1m hx2m hx3m n12 n13 n23 hab hbc]; exact hf0
      have get2 : ∀ p q, p < q → (p = x1 ∨ p = x2 ∨ p = x3) → (q = x1 ∨ q = x2 ∨ q = x3) → col4Raw i p q = col := by
        intro p q hpq hp hq
        rw [← col4Ord_eq_raw hpq]
        by_cases e3 : x3 = p ∨ x3 = q
        · by_cases e2 : x2 = p ∨ x2 = q
          · rcases e2 with rfl | rfl
            · have : q = x3 := by omega
              subst this; exact hf3
            · have : p = x3 := by omega
              subst this; rw [col4Ord_comm]; exact hf3
          · have e1 : x1 = p ∨ x1 = q := by omega
            rcases e1 with rfl | rfl
            · have : q = x3 := by omega
              subst this; exact hf2
            · have : p = x3 := by omega
              subst this; rw [col4Ord_comm]; exact hf2
        · have e1 : x1 = p ∨ x1 = q := by omega
          rcases e1 with rfl | rfl
          · have : q = x2 := by omega
            subst this; exact hf1
          · have : p = x2 := by omega
            subst this; rw [col4Ord_comm]; exact hf1
      have e_ab := get2 a b hab ha hb
      have e_ac := get2 a c (Nat.lt_trans hab hbc) ha hc'
      have e_bc := get2 b c hbc hb hc'
      have e_0 := hf4
      rw [col4Fin_sort_last3 hi hQ_pos (hf_lt _) (hf_lt _) (hf_lt _) (by omega) (by omega) (by omega) n12 n13 n23 a b c hab hbc ha hb hc'] at e_0
      rw [col4Fin_0a ha2 hab hbc hcQ] at e_0
      have e_1 := hf5
      have h1ltQ : 1 < Q := by have := hQ_ge4; omega
      rw [col4Fin_sort_last3 hi h1ltQ (hf_lt _) (hf_lt _) (hf_lt _) (by omega) (by omega) (by omega) n12 n13 n23 a b c hab hbc ha hb hc'] at e_1
      rw [col4Fin_1a ha2 hab hbc hcQ] at e_1
      exact checkT1Row_sound (hT1 a ha2 (by omega)) hi hab hbc hcQ col e_abc e_ab e_ac e_bc e_0 e_1
    · by_cases ht2 : s3.val < Q
      · -- Case t = 2: 4 finite points s0..s3 < Q and 2 infinities s4 < s5
        have hs0 : s0.val < Q := by omega
        have hs1 : s1.val < Q := by omega
        have hs2 : s2.val < Q := by omega
        have hi : s4.val - Q < K := by omega
        have hj : s5.val - Q < K := by omega
        have hij : s4.val - Q < s5.val - Q := by omega
        simp only [ht0, ht1, ht2, hs2, ↓reduceIte] at hf0 hf1 hf2 hf3 hf4 hf5
        let i := s4.val - Q; let j := s5.val - Q
        let dd := subN s1.val s0.val
        have hdd_lt : dd < Q := subN_lt hs1 hs0
        have hdd_ne : dd ≠ 0 := subN_ne_zero hs1 hs0 (by omega)
        let cc := invN dd
        have hcc_lt : cc < Q := invN_lt hdd_ne hdd_lt
        have hcc_ne : cc ≠ 0 := Nat.ne_of_gt (invN_pos hdd_ne hdd_lt)
        let f := fun z => (subN z s0.val * cc) % Q
        have hf_lt : ∀ z, f z < Q := fun z => Nat.mod_lt _ hQ_pos
        have hf_inj : ∀ x y, x < Q → y < Q → f x = f y → x = y := by
          intro x y hx hy hxy
          have h1 : (cc * subN x s0.val) % Q = (cc * subN y s0.val) % Q := by simpa only [f, Nat.mul_comm] using hxy
          have h2 := mul_cancel_mod hcc_ne hcc_lt (subN_lt hx hs0) (subN_lt hy hs0) h1
          have h3 : (subN x s0.val + s0.val) % Q = (subN y s0.val + s0.val) % Q := by rw [h2]
          rw [subN_add_right hx hs0, subN_add_right hy hs0] at h3; exact h3
        have hfs0 : f s0.val = 0 := by simp [f, subN]
        have hfs1 : f s1.val = 1 := by simp only [f]; exact mul_invN hdd_ne hdd_lt
        rw [← col4Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 ht2 (by omega)] at hf0 hf1
        rw [← col3Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 hs2 (by omega)] at hf2
        rw [← col3Fin_aff hs0 hcc_ne hcc_lt hs0 hs1 ht2 (by omega)] at hf3
        rw [← col3Fin_aff hs0 hcc_ne hcc_lt hs0 hs2 ht2 (by omega)] at hf4
        rw [← col3Fin_aff hs0 hcc_ne hcc_lt hs1 hs2 ht2 (by omega)] at hf5
        change col4Fin i (f s0.val) (f s1.val) (f s2.val) (f s3.val) = col at hf0
        change col4Fin j (f s0.val) (f s1.val) (f s2.val) (f s3.val) = col at hf1
        change col3Fin i j (f s0.val) (f s1.val) (f s2.val) = col at hf2
        change col3Fin i j (f s0.val) (f s1.val) (f s3.val) = col at hf3
        change col3Fin i j (f s0.val) (f s2.val) (f s3.val) = col at hf4
        change col3Fin i j (f s1.val) (f s2.val) (f s3.val) = col at hf5
        rw [hfs0, hfs1] at hf0 hf1 hf2 hf3; rw [hfs0] at hf4; rw [hfs1] at hf5
        let x1 := f s2.val; let x2 := f s3.val
        have hx1_ge2 : 2 <= x1 := by
          have a : x1 ≠ 0 := fun h => by have := hf_inj s0.val s2.val hs0 hs2 (by rw [hfs0]; exact h.symm); omega
          have b : x1 ≠ 1 := fun h => by have := hf_inj s1.val s2.val hs1 hs2 (by rw [hfs1]; exact h.symm); omega
          omega
        have hx2_ge2 : 2 <= x2 := by
          have a : x2 ≠ 0 := fun h => by have := hf_inj s0.val s3.val hs0 ht2 (by rw [hfs0]; exact h.symm); omega
          have b : x2 ≠ 1 := fun h => by have := hf_inj s1.val s3.val hs1 ht2 (by rw [hfs1]; exact h.symm); omega
          omega
        have n12 : x1 ≠ x2 := fun h => by have := hf_inj s2.val s3.val hs2 ht2 h; omega
        rw [col4Fin_01 (hf_lt _) (hf_lt _)] at hf0 hf1
        rw [col3Fin_01 (hf_lt _)] at hf2 hf3
        -- Order (x1, x2) into a < b!
        have hT2_pair : ∀ a b, 2 <= a → a < b → b < Q →
            col4Raw i a b = col → col4Raw j a b = col →
            col3Raw i j a = col → col3Raw i j b = col →
            col3Raw i j ((b * invN a) % Q) = col →
            col3Raw i j (((b - 1) * invN (a - 1)) % Q) = col → False := by
          intro a b ha2 hab hb e0 e1 e2 e3 e4 e5
          have h1 := List.all_eq_true.mp hT2 i (List.mem_range.mpr hi)
          have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
          simp only [show ¬(j <= i) by omega, ↓reduceIte] at h2
          have h3 := List.all_eq_true.mp h2 a (List.mem_range.mpr (by omega))
          simp only [show ¬(a < 2) by omega, ↓reduceIte] at h3
          have h4 := List.all_eq_true.mp h3 b (List.mem_range.mpr hb)
          simp [show ¬(b <= a) by omega, e0, e1, e2, e3, e4, e5] at h4
        by_cases hlt : x1 < x2
        · rw [col4Ord_eq_raw hlt] at hf0 hf1
          rw [col3Fin_0a hx1_ge2 hlt (hf_lt _)] at hf4
          rw [col3Fin_1a hx1_ge2 hlt (hf_lt _)] at hf5
          exact hT2_pair x1 x2 hx1_ge2 hlt (hf_lt _) hf0 hf1 hf2 hf3 hf4 hf5
        · have hlt' : x2 < x1 := by omega
          rw [col4Ord_comm, col4Ord_eq_raw hlt'] at hf0 hf1
          rw [col3Fin_swap12 hi hj hij hQ_pos (hf_lt _) (hf_lt _) (by omega) (by omega) n12,
              col3Fin_0a hx2_ge2 hlt' (hf_lt _)] at hf4
          have h1ltQ : 1 < Q := by have := hQ_ge4; omega
          rw [col3Fin_swap12 hi hj hij h1ltQ (hf_lt _) (hf_lt _) (by omega) (by omega) n12,
              col3Fin_1a hx2_ge2 hlt' (hf_lt _)] at hf5
          exact hT2_pair x2 x1 hx2_ge2 hlt' (hf_lt _) hf0 hf1 hf3 hf2 hf4 hf5
      · by_cases ht3 : s2.val < Q
        · -- Case t = 3: 3 finite points s0 < s1 < s2 < Q and 3 infinities s3 < s4 < s5
          have hs0 : s0.val < Q := by omega
          have hs1 : s1.val < Q := by omega
          have hi : s3.val - Q < K := by omega
          have hj : s4.val - Q < K := by omega
          have hl : s5.val - Q < K := by omega
          simp only [ht0, ht1, ht2, ht3, hs1, ↓reduceIte] at hf0 hf1 hf2 hf3 hf4 hf5
          let i := s3.val - Q; let j := s4.val - Q; let l := s5.val - Q
          -- hf0: col3Fin i j s0 s1 s2, hf1: col3Fin i l s0 s1 s2, hf2: col3Fin j l s0 s1 s2, hf3: col2Raw i j l
          let a := (subN s2.val s0.val * invN (subN s1.val s0.val)) % Q
          have ha_lt : a < Q := Nat.mod_lt _ hQ_pos
          have ha_ge2 : 2 <= a := by
            have hdd_lt := subN_lt hs1 hs0
            have hdd_ne := subN_ne_zero hs1 hs0 (by omega)
            have hcc_lt := invN_lt hdd_ne hdd_lt
            have hcc_ne := Nat.ne_of_gt (invN_pos hdd_ne hdd_lt)
            have hne0 : a ≠ 0 := by
              intro h0
              have h1 : (invN (subN s1.val s0.val) * subN s2.val s0.val) % Q = 0 := by simpa only [a, Nat.mul_comm] using h0
              have h2 := mul_cancel_mod hcc_ne hcc_lt (subN_lt ht3 hs0) hQ_pos (by simpa [Nat.mul_zero, Nat.zero_mod] using h1)
              exact subN_ne_zero ht3 hs0 (by omega) h2
            have hne1 : a ≠ 1 := by
              intro h1
              have h2 : (invN (subN s1.val s0.val) * subN s2.val s0.val) % Q =
                        (invN (subN s1.val s0.val) * subN s1.val s0.val) % Q := by
                rw [Nat.mul_comm (invN _) (subN s1.val s0.val), mul_invN hdd_ne hdd_lt, Nat.mul_comm]; exact h1
              have h3 := mul_cancel_mod hcc_ne hcc_lt (subN_lt ht3 hs0) hdd_lt h2
              have h4 : (subN s2.val s0.val + s0.val) % Q = (subN s1.val s0.val + s0.val) % Q := by rw [h3]
              rw [subN_add_right ht3 hs0, subN_add_right hs1 hs0] at h4; omega
            omega
          unfold col3Fin at hf0 hf1 hf2; dsimp only at hf0 hf1 hf2
          change col3Raw i j a = col at hf0
          change col3Raw i l a = col at hf1
          change col3Raw j l a = col at hf2
          have h1 := List.all_eq_true.mp hT3 i (List.mem_range.mpr hi)
          have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
          simp only [show ¬(j <= i) by omega, ↓reduceIte] at h2
          have h3 := List.all_eq_true.mp h2 l (List.mem_range.mpr hl)
          simp only [show ¬(l <= j) by omega, ↓reduceIte] at h3
          have h4 := List.all_eq_true.mp h3 a (List.mem_range.mpr ha_lt)
          simp [show ¬(a < 2) by omega] at h4
          change (¬col3Raw i j a = col2Raw i j l ∨ ¬col3Raw i l a = col2Raw i j l) ∨ ¬col3Raw j l a = col2Raw i j l at h4
          change col2Raw i j l = col at hf3
          simp [hf0, hf1, hf2, hf3] at h4
        · by_cases ht4 : s1.val < Q
          · -- Case t = 4: 2 finite points s0 < s1 < Q and 4 infinities s2 < s3 < s4 < s5
            have hs0 : s0.val < Q := by omega
            have ha : s2.val - Q < K := by omega
            have hb : s3.val - Q < K := by omega
            have hc : s4.val - Q < K := by omega
            have he : s5.val - Q < K := by omega
            simp only [ht0, ht1, ht2, ht3, ht4, hs0, ↓reduceIte] at hf0 hf1 hf2 hf3 hf4 hf5
            let a := s2.val - Q; let b := s3.val - Q; let c := s4.val - Q; let e := s5.val - Q
            have h1 := List.all_eq_true.mp hT4 a (List.mem_range.mpr ha)
            have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
            simp only [show ¬(b <= a) by omega, ↓reduceIte] at h2
            have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
            simp only [show ¬(c <= b) by omega, ↓reduceIte] at h3
            have h4 := List.all_eq_true.mp h3 e (List.mem_range.mpr he)
            simp [show ¬(e <= c) by omega] at h4
            dsimp only [a, b, c, e] at h4
            simp [hf0, hf1, hf2, hf3, hf4] at h4
          · -- Case t >= 5: impossible since K <= 4!
            have := hK_le4; omega

end R566

end
