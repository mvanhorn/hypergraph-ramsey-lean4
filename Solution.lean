module

public import R566.Main
public import R466.Main

public section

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
  refine ⟨R566.color5,
    fun a b c d e => (R566.color5_swap01 a b c d e).symm,
    fun a b c d e => (R566.color5_swap12 a b c d e).symm,
    fun a b c d e => (R566.color5_swap23 a b c d e).symm,
    fun a b c d e => (R566.color5_swap34 a b c d e).symm,
    ?_⟩
  intro v0 v1 v2 v3 v4 v5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 hmono
  exact R566.R5_6_6_lower_bound v0 v1 v2 v3 v4 v5
    ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
    hmono

private def finColor4 (a b c d : Fin 684) : Bool :=
  if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
    R466.color4 (R466.vOfFin a) (R466.vOfFin b) (R466.vOfFin c) (R466.vOfFin d)
  else false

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
  have hinj := R466.vOfFin_bijective.1
  have toD4 : ∀ {a b c d : Fin 684},
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      R466.Distinct4 (R466.vOfFin a) (R466.vOfFin b) (R466.vOfFin c) (R466.vOfFin d) := by
    intro a b c d ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨fun e => h1 (hinj _ _ e), fun e => h2 (hinj _ _ e), fun e => h3 (hinj _ _ e),
           fun e => h4 (hinj _ _ e), fun e => h5 (hinj _ _ e), fun e => h6 (hinj _ _ e)⟩
  refine ⟨finColor4, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    unfold finColor4
    by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
    · have h' : b ≠ a ∧ b ≠ c ∧ b ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d :=
        ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
      rw [if_pos h', if_pos h]
      exact R466.color4_swap12 (toD4 h)
    · have h' : ¬ (b ≠ a ∧ b ≠ c ∧ b ≠ d ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d) := fun h' =>
        h ⟨h'.1.symm, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.2⟩
      rw [if_neg h', if_neg h]
  · intro a b c d
    unfold finColor4
    by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
    · have h' : a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d :=
        ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩
      rw [if_pos h', if_pos h]
      exact R466.color4_swap23 (toD4 h)
    · have h' : ¬ (a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d) := fun h' =>
        h ⟨h'.2.1, h'.1, h'.2.2.1, h'.2.2.2.1.symm, h'.2.2.2.2.2, h'.2.2.2.2.1⟩
      rw [if_neg h', if_neg h]
  · intro a b c d
    unfold finColor4
    by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
    · have h' : a ≠ b ∧ a ≠ d ∧ a ≠ c ∧ b ≠ d ∧ b ≠ c ∧ d ≠ c :=
        ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩
      rw [if_pos h', if_pos h]
      exact R466.color4_swap34 (toD4 h)
    · have h' : ¬ (a ≠ b ∧ a ≠ d ∧ a ≠ c ∧ b ≠ d ∧ b ≠ c ∧ d ≠ c) := fun h' =>
        h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩
      rw [if_neg h', if_neg h]
  · intro v1 v2 v3 v4 v5 v6 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 hmono
    rcases hmono with ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
    simp only [finColor4, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56,
               ne_eq, not_false_eq_true, and_self, ↓reduceIte] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    exact R466.R4_6_6_lower_bound
      (R466.vOfFin v1) (R466.vOfFin v2) (R466.vOfFin v3)
      (R466.vOfFin v4) (R466.vOfFin v5) (R466.vOfFin v6)
      ⟨fun e => h12 (hinj _ _ e), fun e => h13 (hinj _ _ e), fun e => h14 (hinj _ _ e),
       fun e => h15 (hinj _ _ e), fun e => h16 (hinj _ _ e), fun e => h23 (hinj _ _ e),
       fun e => h24 (hinj _ _ e), fun e => h25 (hinj _ _ e), fun e => h26 (hinj _ _ e),
       fun e => h34 (hinj _ _ e), fun e => h35 (hinj _ _ e), fun e => h36 (hinj _ _ e),
       fun e => h45 (hinj _ _ e), fun e => h46 (hinj _ _ e), fun e => h56 (hinj _ _ e)⟩
      ⟨c, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩

end
