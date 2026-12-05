module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.MapState

/-!
# Affine Diagrams and State Affine Normal Form Closure

This module defines affine decohered ZX-diagrams (`main.tex:410-412`) and the state affine normal
form `sanf` (`main.tex:416-418`), together with its matrix evaluation and diagrammatic closure
under scalars, shifts, matrix arrows, wire permutations, tensor products, post-selection, and
`capN` contractions. Propositions 10 and 11 are completed in `DecZX/Affine.lean`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

open scoped Papers.arxiv_2508_04296.DecZX

/-! ### Affine diagrams (`main.tex:410-412`) and state affine normal form `sanf` -/

/-- A decohered ZX-diagram is affine if every green spider has parameter `1` and every red spider
has parameter `0` or `1` (`main.tex:410-412`). -/
inductive IsAffine : {n m : ℕ} → DecZX n m → Prop where
  | empty : IsAffine empty
  | wire : IsAffine wire
  | swap : IsAffine swap
  | cup : IsAffine cup
  | cap : IsAffine cap
  | gSpider (n m : ℕ) : IsAffine (gSpider n m 1)
  | rSpider_zero (n m : ℕ) : IsAffine (rSpider n m Prob.zero)
  | rSpider_one (n m : ℕ) : IsAffine (rSpider n m Prob.one)
  | scalar (s : ℝ≥0) : IsAffine (scalar s)
  | par {n₁ m₁ n₂ m₂ : ℕ} {D₁ : DecZX n₁ m₁} {D₂ : DecZX n₂ m₂} :
      IsAffine D₁ → IsAffine D₂ → IsAffine (par D₁ D₂)
  | seq {n k m : ℕ} {D₁ : DecZX n k} {D₂ : DecZX k m} :
      IsAffine D₁ → IsAffine D₂ → IsAffine (seq D₁ D₂)

theorem isAffine_castDiag {n m n' m' : ℕ} (hn : n = n') (hm : m = m') {D : DecZX n m}
    (h : IsAffine D) : IsAffine (castDiag hn hm D) := by
  subst hn; subst hm; exact h

theorem isAffine_rSpider_ofBit (n m : ℕ) (b : ZMod 2) :
    IsAffine (rSpider n m (Prob.ofBit b)) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [Prob.ofBit_zero]; exact .rSpider_zero n m
  · rw [Prob.ofBit_one]; exact .rSpider_one n m

theorem isAffine_scaleDiag (s : ℝ≥0) {n m : ℕ} {D : DecZX n m} (h : IsAffine D) :
    IsAffine (scaleDiag s D) :=
  isAffine_castDiag _ _ (.par (.scalar s) h)

theorem isAffine_idDiag : ∀ n : ℕ, IsAffine (idDiag n)
  | 0 => .empty
  | n + 1 => .par (isAffine_idDiag n) .wire

theorem isAffine_gDiscard : ∀ n : ℕ, IsAffine (gDiscard n)
  | 0 => .empty
  | n + 1 =>
    isAffine_castDiag rfl (by omega : 0 + 0 = 0) (.par (isAffine_gDiscard n) (.gSpider 1 0))

theorem isAffine_gStateOne : ∀ n : ℕ, IsAffine (gStateOne n)
  | 0 => .empty
  | n + 1 =>
    isAffine_castDiag (by omega : 0 + 0 = 0) rfl (.par (isAffine_gStateOne n) (.gSpider 0 1))

theorem isAffine_gUniform (n : ℕ) : IsAffine (gUniform n) :=
  isAffine_scaleDiag _ (isAffine_gStateOne n)

theorem isAffine_rZeroState : ∀ n : ℕ, IsAffine (rZeroState n)
  | 0 => .empty
  | n + 1 =>
    isAffine_castDiag (by omega : 0 + 0 = 0) rfl (.par (isAffine_rZeroState n) (.rSpider_zero 0 1))

theorem isAffine_rZeroEffect : ∀ n : ℕ, IsAffine (rZeroEffect n)
  | 0 => .empty
  | n + 1 =>
    isAffine_castDiag rfl (by omega : 0 + 0 = 0) (.par (isAffine_rZeroEffect n) (.rSpider_zero 1 0))

theorem isAffine_rShift : ∀ {n : ℕ} (x : QubitBasis n), IsAffine (rShift x)
  | 0, _ => .empty
  | _ + 1, _ => .par (isAffine_rShift _) (isAffine_rSpider_ofBit 1 1 _)

/-- State affine normal form (`sanf`, Proposition 10, `main.tex:416-418`):
`s · (gUniform k ; matArrow A ; rShift x) : 0 → n`. -/
@[expose] def sanf {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) : DecZX 0 n :=
  scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift x)))

theorem sanf_eq_scaleDiag {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) :
    sanf s A x = scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift x))) := by rfl

theorem interp_sanf {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) (u : QubitBasis n) (z : QubitBasis 0) :
    (sanf s A x).interp u z =
      s * ∑ y : QubitBasis k, if u = A.mulVec y + x then 1 else 0 := by
  simp only [sanf, interp_scaleDiag, interp_seq, interp_matArrow, interp_rShift,
    Matrix.smul_apply, smul_eq_mul, detMatNNReal_mul, Matrix.mul_apply, detMatNNReal_apply,
    Function.comp_apply, interp_gUniform, mul_one]

namespace DiagramEq

/-! ### Closure of `sanf` under scalars, shifts, matrix arrows, permutations, and `par` -/

theorem scaleDiag_empty (s : ℝ≥0) : scaleDiag s empty ≋ scalar s :=
  par_empty_right (scalar s)

theorem sanf_scale {k n : ℕ} (t s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) :
    scaleDiag t (sanf s A x) ≋ sanf (t * s) A x :=
  scaleDiag_mul t s _

theorem sanf_rShift {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x y : QubitBasis n) :
    seq (sanf s A x) (rShift y) ≋ sanf s A (x + y) := by
  unfold sanf
  calc seq (scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift x)))) (rShift y)
      ≋ scaleDiag s (seq (seq (gUniform k) (seq (matArrow A) (rShift x))) (rShift y)) :=
        scaleDiag_seq_left s _ _
    _ ≋ scaleDiag s (seq (gUniform k) (seq (matArrow A) (seq (rShift x) (rShift y)))) :=
        scaleDiag_cong s (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
    _ ≋ scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift (x + y)))) :=
        scaleDiag_cong s (seq_cong (refl _) (seq_cong (refl _) (rShift_add x y)))

theorem sanf_matArrow {k n m : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    seq (sanf s A x) (matArrow M) ≋ sanf s (M * A) (M.mulVec x) := by
  unfold sanf
  calc seq (scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift x)))) (matArrow M)
      ≋ scaleDiag s (seq (seq (gUniform k) (seq (matArrow A) (rShift x))) (matArrow M)) :=
        scaleDiag_seq_left s _ _
    _ ≋ scaleDiag s (seq (gUniform k) (seq (matArrow A) (seq (rShift x) (matArrow M)))) :=
        scaleDiag_cong s (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _)))
    _ ≋ scaleDiag s (seq (gUniform k) (seq (matArrow A)
          (seq (matArrow M) (rShift (M.mulVec x))))) :=
        scaleDiag_cong s (seq_cong (refl _) (seq_cong (refl _) (matArrow_rShift M x)))
    _ ≋ scaleDiag s (seq (gUniform k) (seq (seq (matArrow A) (matArrow M))
          (rShift (M.mulVec x)))) :=
        scaleDiag_cong s (seq_cong (refl _) (symm (seq_assoc _ _ _)))
    _ ≋ scaleDiag s (seq (gUniform k) (seq (matArrow (M * A)) (rShift (M.mulVec x)))) :=
        scaleDiag_cong s (seq_cong (refl _) (seq_cong (matArrow_mul M A) (refl _)))

theorem sanf_perm {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin n) (Fin k) (ZMod 2))
    (x : QubitBasis n) (σ : Equiv.Perm (Fin n)) :
    seq (sanf s A x) (permDiag σ) ≋ sanf s (permMat σ * A) ((permMat σ).mulVec x) :=
  trans (seq_cong (refl _) (symm (matArrow_perm σ))) (sanf_matArrow s A x (permMat σ))

theorem sanf_castDiag {k n n' : ℕ} (hn : n = n') (s : ℝ≥0)
    (A : Matrix (Fin n) (Fin k) (ZMod 2)) (x : QubitBasis n) :
    castDiag rfl hn (sanf s A x) =
      sanf s (A.reindex (finCongr hn) (Equiv.refl _)) (castBasis hn x) := by
  subst hn
  have hA : A.reindex (finCongr rfl) (Equiv.refl _) = A := by ext i j; rfl
  have hx : castBasis rfl x = x := by funext i; rw [castBasis_apply]; rfl
  rw [hA, hx]; rfl

theorem sanf_par {k₁ n₁ k₂ n₂ : ℕ} (s₁ : ℝ≥0) (A₁ : Matrix (Fin n₁) (Fin k₁) (ZMod 2))
    (x₁ : QubitBasis n₁) (s₂ : ℝ≥0) (A₂ : Matrix (Fin n₂) (Fin k₂) (ZMod 2))
    (x₂ : QubitBasis n₂) :
    castDiag (by omega : 0 + 0 = 0) rfl (par (sanf s₁ A₁ x₁) (sanf s₂ A₂ x₂)) ≋
      sanf (s₁ * s₂) (blockDiag A₁ A₂) ((splitBasis n₁ n₂).symm (x₁, x₂)) := by
  unfold sanf
  set D₁ := seq (gUniform k₁) (seq (matArrow A₁) (rShift x₁))
  set D₂ := seq (gUniform k₂) (seq (matArrow A₂) (rShift x₂))
  have hsc : castDiag (by omega : 0 + 0 = 0) rfl (par (scaleDiag s₁ D₁) (scaleDiag s₂ D₂)) ≋
      scaleDiag (s₁ * s₂) (castDiag (by omega : 0 + 0 = 0) rfl (par D₁ D₂)) := by
    calc castDiag (by omega : 0 + 0 = 0) rfl (par (scaleDiag s₁ D₁) (scaleDiag s₂ D₂))
        ≋ castDiag (by omega : 0 + 0 = 0) rfl (scaleDiag s₁ (par D₁ (scaleDiag s₂ D₂))) :=
          castDiag_cong _ rfl (scaleDiag_par_left s₁ D₁ _)
      _ ≋ castDiag (by omega : 0 + 0 = 0) rfl (scaleDiag s₁ (scaleDiag s₂ (par D₁ D₂))) :=
          castDiag_cong _ rfl (scaleDiag_cong s₁ (scaleDiag_par_right s₂ D₁ D₂))
      _ ≋ castDiag (by omega : 0 + 0 = 0) rfl (scaleDiag (s₁ * s₂) (par D₁ D₂)) :=
          castDiag_cong _ rfl (scaleDiag_mul s₁ s₂ (par D₁ D₂))
      _ = scaleDiag (s₁ * s₂) (castDiag (by omega : 0 + 0 = 0) rfl (par D₁ D₂)) :=
          (scaleDiag_cast (by omega : 0 + 0 = 0) rfl (s₁ * s₂) (par D₁ D₂)).symm
  have hbody : castDiag (by omega : 0 + 0 = 0) rfl (par D₁ D₂) ≋
      seq (gUniform (k₁ + k₂))
        (seq (matArrow (blockDiag A₁ A₂)) (rShift ((splitBasis n₁ n₂).symm (x₁, x₂)))) := by
    have h1 : par D₁ D₂ ≋
        seq (par (gUniform k₁) (gUniform k₂))
          (seq (par (matArrow A₁) (matArrow A₂)) (par (rShift x₁) (rShift x₂))) :=
      trans (symm (interchange _ _ _ _))
        (seq_cong (refl _) (symm (interchange _ _ _ _)))
    have h1c := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
    rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl] at h1c
    exact trans h1c (seq_cong (symm (gUniform_add k₁ k₂))
      (seq_cong (symm (matArrow_par A₁ A₂)) (symm (rShift_add_block x₁ x₂))))
  exact trans hsc (scaleDiag_cong (s₁ * s₂) hbody)

/-! ### Cup, cap, and green/red single-wire identities -/

theorem gSpider_zero_two_one_eq_cup : gSpider 0 2 1 ≋ cup := by
  have hb := gSpider_cup_bend 0 1 1
  have hw : par wire (gSpider 1 1 1) ≋ idDiag 2 :=
    trans (par_cong (refl wire) v1) par_wire_wire
  have hcup : castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1))
      (par cup (idDiag 0)) ≋ cup := par_empty_right cup
  exact symm (trans (symm (seq_id_right cup))
    (trans (seq_cong (symm hcup) (symm hw)) hb))

theorem rSpider_zero_two_zero_eq_cup : rSpider 0 2 Prob.zero ≋ cup := by
  have hb := rSpider_cup_bend 0 1 Prob.zero
  have hw : par wire (rSpider 1 1 Prob.zero) ≋ idDiag 2 :=
    trans (par_cong (refl wire) v2) par_wire_wire
  have hcup : castDiag (by omega : 0 + 0 = 0) (by omega : 2 + 0 = 1 + (0 + 1))
      (par cup (idDiag 0)) ≋ cup := par_empty_right cup
  exact symm (trans (symm (seq_id_right cup))
    (trans (seq_cong (symm hcup) (symm hw)) hb))

theorem rSpider_two_zero_zero_eq_cap : rSpider 2 0 Prob.zero ≋ cap := by
  have hb := rSpider_cap_bend 1 0 Prob.zero
  have hw : castDiag rfl (by omega : (0 + 1) + 1 = 0 + 2) (par (rSpider 1 1 Prob.zero) wire) ≋
      idDiag 2 := trans (par_cong v2 (refl wire)) par_wire_wire
  have hcap : castDiag rfl (by omega : 0 + 0 = 0) (par (idDiag 0) cap) ≋ cap := par_empty_left cap
  exact symm (trans (symm (seq_id_left cap)) (trans (seq_cong (symm hw) (symm hcap)) hb))

theorem cap_eq_rXor_rZeroEffect : cap ≋ seq (rSpider 2 1 Prob.zero) (rSpider 1 0 Prob.zero) := by
  have hf : seq (rSpider 2 1 Prob.zero) (rSpider 1 0 Prob.zero) ≋ rSpider 2 0 Prob.zero := by
    have h := f2 2 0 0 0 Prob.zero Prob.zero
    rw [Prob.xor_zero] at h
    exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) h
  exact trans (symm rSpider_two_zero_zero_eq_cap) (symm hf)

theorem gCopy_one_eq : gCopy 1 ≋ gSpider 1 2 1 := by
  have hp0 : pairLastPerm 0 = 1 := by
    ext i
    have h := pairLastPerm_apply 0 i
    fin_cases i <;> simp at h ⊢ <;> omega
  have hp : (pairLastPerm 0).symm = 1 := by rw [hp0]; rfl
  change seq (par empty (gSpider 1 2 1))
      (castDiag (by omega : (0 + 1) + (0 + 1) = (0 + 0) + 2) rfl
        (permDiag (pairLastPerm 0).symm)) ≋ gSpider 1 2 1
  rw [hp]
  have h1 : castDiag (Nat.zero_add 1) (Nat.zero_add 2) (par empty (gSpider 1 2 1)) ≋
      gSpider 1 2 1 := par_empty_left _
  have h2 : castDiag (by omega : (0 + 1) + (0 + 1) = (0 + 0) + 2) rfl
      (permDiag (1 : Equiv.Perm (Fin 2))) ≋ idDiag 2 := perm_id 2
  exact trans (seq_cong h1 h2) (seq_id_right _)

theorem gSpider_copy_rZeroEffect_right :
    seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))) ≋
      seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := by
  have hsw1 : seq swap (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))) ≋
      castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire) := by
    have hnat := perm_nat_par wire (rSpider 1 0 Prob.zero)
    have hsw0 := swapBlock_zero_right 1
    have h1 : seq (par wire (rSpider 1 0 Prob.zero)) (swapBlock 1 0) ≋
        castDiag rfl (by omega : 1 + 0 = 0 + 1) (par wire (rSpider 1 0 Prob.zero)) := by
      have h := seq_cong (refl (par wire (rSpider 1 0 Prob.zero))) hsw0
      rw [seq_castDiag_id_right] at h
      exact trans h (castDiag_cong rfl _ (seq_id_right _))
    have h2 := trans (symm h1) (trans hnat (seq_cong swapBlock_one_one (refl _)))
    have h3 := castDiag_cong rfl (by omega : 0 + 1 = 1) h2
    rw [castDiag_comp, castDiag_seq rfl rfl (by omega : 0 + 1 = 1)] at h3
    have h4 := seq_cong (refl swap) (symm h3)
    have hss : seq swap swap ≋ idDiag 2 :=
      trans (seq_cong (symm swapBlock_one_one) (symm swapBlock_one_one)) (swapBlock_self 1 1)
    have hL : seq swap (seq swap (castDiag rfl (by omega : 0 + 1 = 1)
        (par (rSpider 1 0 Prob.zero) wire))) ≋
        castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire) :=
      trans (symm (seq_assoc _ _ _)) (trans (seq_cong hss (refl _)) (seq_id_left _))
    exact trans (symm h4) hL
  calc seq (gSpider 1 2 1) (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))
      ≋ seq (seq (gSpider 1 2 1) swap)
          (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))) :=
        seq_cong (symm gSpider_copy_symm) (refl _)
    _ ≋ seq (gSpider 1 2 1)
          (seq swap (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))) :=
        seq_assoc _ _ _
    _ ≋ seq (gSpider 1 2 1)
          (castDiag rfl (by omega : 0 + 1 = 1) (par (rSpider 1 0 Prob.zero) wire)) :=
        seq_cong (refl _) hsw1
    _ ≋ seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero) := gSpider_copy_rZeroEffect_left

theorem gUniform_one_copy_rEffect (b : ZMod 2) :
    seq (gUniform 1) (seq (gSpider 1 2 1)
      (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 (Prob.ofBit b))))) ≋
      scaleDiag 2 (rSpider 0 1 (Prob.ofBit b)) := by
  have hg1 : gUniform 1 ≋ scaleDiag 2 (gSpider 0 1 1) := gUniform_one_eq
  have hzero : seq (gUniform 1) (seq (gSpider 1 2 1)
      (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))) ≋
      scaleDiag 2 (rSpider 0 1 Prob.zero) := by
    calc seq (gUniform 1) (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero))))
        ≋ seq (scaleDiag 2 (gSpider 0 1 1))
            (seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero)) :=
          seq_cong hg1 gSpider_copy_rZeroEffect_right
      _ ≋ scaleDiag 2 (seq (gSpider 0 1 1)
            (seq (rSpider 1 0 Prob.zero) (rSpider 0 1 Prob.zero))) :=
          scaleDiag_seq_left 2 _ _
      _ ≋ scaleDiag 2 (seq (seq (gSpider 0 1 1) (rSpider 1 0 Prob.zero))
            (rSpider 0 1 Prob.zero)) := scaleDiag_cong 2 (symm (seq_assoc _ _ _))
      _ ≋ scaleDiag 2 (seq empty (rSpider 0 1 Prob.zero)) :=
          scaleDiag_cong 2 (seq_cong b4_erase (refl _))
      _ ≋ scaleDiag 2 (rSpider 0 1 Prob.zero) := scaleDiag_cong 2 (seq_id_left _)
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [Prob.ofBit_zero]; exact hzero
  · rw [Prob.ofBit_one]
    have hshift : rShift (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≋ rSpider 1 1 Prob.one := by
      change par empty (rSpider 1 1 (Prob.ofBit ((splitBasis 0 1 (fun _ ↦ 1)).2 0))) ≋
        rSpider 1 1 Prob.one
      have h1 : (splitBasis 0 1 (fun _ : Fin 1 ↦ (1 : ZMod 2))).2 0 = 1 := by
        rw [splitBasis_apply_snd]
      rw [h1, Prob.ofBit_one]
      exact par_empty_left (rSpider 1 1 Prob.one)
    have hgu : seq (gUniform 1) (rSpider 1 1 Prob.one) ≋ gUniform 1 :=
      trans (seq_cong (refl _) (symm hshift)) (rShift_gUniform (fun _ ↦ 1))
    have hgc : seq (rSpider 1 1 Prob.one) (gSpider 1 2 1) ≋
        seq (gSpider 1 2 1) (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one)) := by
      calc seq (rSpider 1 1 Prob.one) (gSpider 1 2 1)
          ≋ seq (rShift (fun _ : Fin 1 ↦ 1)) (gCopy 1) :=
            seq_cong (symm hshift) (symm gCopy_one_eq)
        _ ≋ seq (gCopy 1) (par (rShift (fun _ : Fin 1 ↦ 1)) (rShift (fun _ : Fin 1 ↦ 1))) :=
            rShift_gCopy (fun _ ↦ 1)
        _ ≋ seq (gSpider 1 2 1) (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one)) :=
            seq_cong gCopy_one_eq (par_cong hshift hshift)
    have hr10 : rSpider 1 0 Prob.one ≋ seq (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.zero) := by
      have hf := f2 1 0 0 0 Prob.one Prob.zero
      rw [Prob.xor_zero] at hf
      exact symm (trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) hf)
    have hmid : seq (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one))
          (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.one))) ≋
        seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))
          (rSpider 1 1 Prob.one) := by
      have hA : seq (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one))
            (par wire (rSpider 1 0 Prob.one)) ≋
          par (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.zero) := by
        have hR : seq (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.one) ≋ rSpider 1 0 Prob.zero := by
          calc seq (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.one)
              ≋ seq (rSpider 1 1 Prob.one) (seq (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.zero)) :=
                seq_cong (refl _) hr10
            _ ≋ seq (seq (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one)) (rSpider 1 0 Prob.zero) :=
                symm (seq_assoc _ _ _)
            _ ≋ seq wire (rSpider 1 0 Prob.zero) := seq_cong pi_rSpider_self (refl _)
            _ ≋ rSpider 1 0 Prob.zero := seq_wire_left _
        exact trans (interchange _ _ _ _) (par_cong (seq_wire_right _) hR)
      have hB : par (rSpider 1 1 Prob.one) (rSpider 1 0 Prob.zero) ≋
          seq (par wire (rSpider 1 0 Prob.zero)) (par (rSpider 1 1 Prob.one) empty) :=
        trans (par_cong (symm (seq_wire_left _)) (symm (seq_id_right _)))
          (symm (interchange _ _ _ _))
      have hc := castDiag_cong rfl (by omega : 1 + 0 = 1) (trans hA hB)
      rw [castDiag_seq rfl rfl (by omega : 1 + 0 = 1),
        castDiag_seq rfl (by omega : 1 + 0 = 1) (by omega : 1 + 0 = 1)] at hc
      exact trans hc (seq_cong (refl _) (par_empty_right _))
    have h01 : seq (rSpider 0 1 Prob.zero) (rSpider 1 1 Prob.one) ≋ rSpider 0 1 Prob.one := by
      have hf := f2 0 0 0 1 Prob.zero Prob.one
      rw [Prob.xor_comm, Prob.xor_zero] at hf
      exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) hf
    calc seq (gUniform 1) (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.one))))
        ≋ seq (seq (gUniform 1) (rSpider 1 1 Prob.one)) (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.one)))) :=
          seq_cong (symm hgu) (refl _)
      _ ≋ seq (gUniform 1) (seq (seq (rSpider 1 1 Prob.one) (gSpider 1 2 1))
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.one)))) :=
          trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _)))
      _ ≋ seq (gUniform 1) (seq (gSpider 1 2 1)
            (seq (par (rSpider 1 1 Prob.one) (rSpider 1 1 Prob.one))
              (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.one))))) :=
          seq_cong (refl _) (trans (seq_cong hgc (refl _)) (seq_assoc _ _ _))
      _ ≋ seq (gUniform 1) (seq (gSpider 1 2 1)
            (seq (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))
              (rSpider 1 1 Prob.one))) :=
          seq_cong (refl _) (seq_cong (refl _) hmid)
      _ ≋ seq (seq (gUniform 1) (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 Prob.zero)))))
            (rSpider 1 1 Prob.one) :=
          trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
      _ ≋ seq (scaleDiag 2 (rSpider 0 1 Prob.zero)) (rSpider 1 1 Prob.one) :=
          seq_cong hzero (refl _)
      _ ≋ scaleDiag 2 (seq (rSpider 0 1 Prob.zero) (rSpider 1 1 Prob.one)) :=
          scaleDiag_seq_left 2 _ _
      _ ≋ scaleDiag 2 (rSpider 0 1 Prob.one) := scaleDiag_cong 2 h01

/-! ### Post-selection and `capN` contraction closure of `sanf` -/

private theorem matArrowRow_single_last (k : ℕ) :
    matArrowRow (Pi.single (Fin.last k) (1 : ZMod 2) : QubitBasis (k + 1)) ≋
      castDiag rfl (Nat.zero_add 1) (par (gDiscard k) wire) := by
  have hsp1 : (splitBasis k 1 (Pi.single (Fin.last k) (1 : ZMod 2))).1 = 0 := by
    funext i
    rw [splitBasis_apply_fst]
    have hne : Fin.castAdd 1 i ≠ Fin.last k := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [Pi.single_eq_of_ne hne]
  have hsp2 : (splitBasis k 1 (Pi.single (Fin.last k) (1 : ZMod 2))).2 0 ≠ 0 := by
    rw [splitBasis_apply_snd]
    have heq : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
    rw [heq]; simp
  have h1 : matArrowRow (Pi.single (Fin.last k) (1 : ZMod 2) : QubitBasis (k + 1)) =
      seq (par (matArrowRow (0 : QubitBasis k)) wire) (rSpider 2 1 Prob.zero) := by
    rw [matArrowRow_succ_one _ hsp2, hsp1]
  rw [h1]
  have h2 : par (seq (gDiscard k) (rSpider 0 1 Prob.zero)) wire ≋
      seq (par (gDiscard k) wire) (par (rSpider 0 1 Prob.zero) wire) :=
    trans (par_cong (refl _) (symm (seq_wire_left wire))) (symm (interchange _ _ _ _))
  have h3 : seq (castDiag (Nat.zero_add 1) rfl (par (rSpider 0 1 Prob.zero) wire))
      (rSpider 2 1 Prob.zero) ≋ wire := rSpider_xor_zero_left
  have h3' := castDiag_cong (Nat.zero_add 1).symm rfl h3
  rw [castDiag_seq (Nat.zero_add 1).symm rfl rfl, castDiag_comp] at h3'
  have hcast : seq (par (gDiscard k) wire) (castDiag (Nat.zero_add 1).symm rfl wire) =
      seq (castDiag rfl (Nat.zero_add 1) (par (gDiscard k) wire)) wire := by
    rw [seq_castDiag_mid (Nat.zero_add 1)]
  calc seq (par (matArrowRow (0 : QubitBasis k)) wire) (rSpider 2 1 Prob.zero)
      ≋ seq (par (seq (gDiscard k) (rSpider 0 1 Prob.zero)) wire) (rSpider 2 1 Prob.zero) :=
        seq_cong (par_cong (matArrowRow_zero_vec k) (refl wire)) (refl _)
    _ ≋ seq (par (gDiscard k) wire) (seq (par (rSpider 0 1 Prob.zero) wire)
          (rSpider 2 1 Prob.zero)) :=
        trans (seq_cong h2 (refl _)) (seq_assoc _ _ _)
    _ ≋ seq (par (gDiscard k) wire) (castDiag (Nat.zero_add 1).symm rfl wire) :=
        seq_cong (refl _) h3'
    _ = seq (castDiag rfl (Nat.zero_add 1) (par (gDiscard k) wire)) wire := hcast
    _ ≋ castDiag rfl (Nat.zero_add 1) (par (gDiscard k) wire) := seq_wire_right _

private theorem exists_isUnit_vecMul_single_last {k : ℕ} {r : Fin (k + 1) → ZMod 2}
    (hr : r ≠ 0) :
    ∃ Q : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2),
      IsUnit Q ∧ r ᵥ* Q = Pi.single (Fin.last k) 1 := by
  have hex : ∃ j₀ : Fin (k + 1), r j₀ = 1 := by
    by_contra h
    push Not at h
    apply hr
    funext j
    rcases zmod2_eq_zero_or_one (r j) with h0 | h1
    · exact h0
    · exact absurd h1 (h j)
  rcases hex with ⟨j₀, hj₀⟩
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap j₀ (Fin.last k)
  let r' : Fin (k + 1) → ZMod 2 := fun i ↦ r (σ i)
  have hr'_last : r' (Fin.last k) = 1 := by simp [r', σ, hj₀]
  let T : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = Fin.last k then r' j else 0
  have hz2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  have hTT : T * T = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = Fin.last k
    · subst hi
      by_cases hj : j = Fin.last k
      · subst hj
        rw [Finset.sum_eq_single (Fin.last k)]
        · simp [T]
        · intro l _ hl; simp [T, hl]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hne : Fin.last k ≠ j := Ne.symm hj
        rw [Finset.sum_eq_add (Fin.last k) j (by simp [hne])]
        · simp only [T, Matrix.of_apply, ↓reduceIte, hne, one_mul, mul_one, hz2]
        · intro l _ ⟨hl1, hl2⟩
          have hTl : T l j = 0 := by simp [T, hl1, hl2]
          simp [hTl]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single i]
      · simp [T, hi]
      · intro l _ hl; simp [T, hi, Ne.symm hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hPP : permMat σ * permMat σ = 1 := by
    rw [← permMat_mul, Equiv.swap_mul_self, permMat_one]
  have hP_unit : IsUnit (permMat σ) := ⟨⟨permMat σ, permMat σ, hPP, hPP⟩, rfl⟩
  have hT_unit : IsUnit T := ⟨⟨T, T, hTT, hTT⟩, rfl⟩
  refine ⟨permMat σ * T, hP_unit.mul hT_unit, ?_⟩
  funext j
  rw [← Matrix.vecMul_vecMul]
  have hrP : r ᵥ* permMat σ = r' := by
    funext i
    simp only [Matrix.vecMul, dotProduct, permMat_apply, r']
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hrP]
  simp only [Matrix.vecMul, dotProduct]
  by_cases hj : j = Fin.last k
  · subst hj
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp [T, hr'_last]
    · intro i _ hi; simp [T, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Pi.single_eq_of_ne hj]
    rw [Finset.sum_eq_add (Fin.last k) j (Ne.symm hj)]
    · simp only [T, Matrix.of_apply, Ne.symm hj, ↓reduceIte, hr'_last, one_mul, mul_one, hz2]
    · intro i _ ⟨hi1, hi2⟩
      have hTi : T i j = 0 := by simp [T, hi1, hi2]
      simp [hTi]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Post-selecting the last wire of a `sanf` by `rSpider 1 0 Prob.zero` yields a `sanf`. -/
theorem sanf_postselect_last {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin (n + 1)) (Fin k) (ZMod 2))
    (x : QubitBasis (n + 1)) :
    ∃ (k' : ℕ) (s' : ℝ≥0) (A' : Matrix (Fin n) (Fin k') (ZMod 2)) (x' : QubitBasis n),
      seq (sanf s A x) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero))) ≋
        sanf s' A' x' := by
  set xTop : QubitBasis n := (splitBasis n 1 x).1
  set b : ZMod 2 := (splitBasis n 1 x).2 0
  have hrShift_post :
      seq (rShift x) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero))) ≋
      castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))) := by
    have hfb : seq (rSpider 1 1 (Prob.ofBit b)) (rSpider 1 0 Prob.zero) ≋
        rSpider 1 0 (Prob.ofBit b) := by
      have hf := f2 1 0 0 0 (Prob.ofBit b) Prob.zero
      rw [Prob.xor_zero] at hf
      exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) hf
    have h1 : seq (par (rShift xTop) (rSpider 1 1 (Prob.ofBit b)))
          (par (idDiag n) (rSpider 1 0 Prob.zero)) ≋
        par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)) :=
      trans (interchange _ _ _ _) (par_cong (seq_id_right _) hfb)
    have hc := castDiag_cong rfl (Nat.add_zero n) h1
    rw [castDiag_seq rfl rfl (Nat.add_zero n)] at hc
    exact hc
  set r : QubitBasis k := fun j ↦ A (Fin.natAdd n 0) j
  by_cases hr : r = 0
  · set ATop : Matrix (Fin n) (Fin k) (ZMod 2) :=
      Matrix.of fun i j ↦ A (Fin.castAdd 1 i) j
    refine ⟨k, 2 * (Prob.ofBit b).compl.val * s, ATop, xTop, ?_⟩
    have hbot : seq (matArrowRow r) (rSpider 1 0 (Prob.ofBit b)) ≋
        scaleDiag (2 * (Prob.ofBit b).compl.val) (gDiscard k) := by
      have hf : seq (rSpider 0 1 Prob.zero) (rSpider 1 0 (Prob.ofBit b)) ≋
          scalar (2 * (Prob.ofBit b).compl.val) := by
        have h := f2 0 0 0 0 Prob.zero (Prob.ofBit b)
        rw [Prob.xor_comm, Prob.xor_zero] at h
        exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
          (trans h (rSpider_zero_zero (Prob.ofBit b)))
      rw [hr]
      calc seq (matArrowRow (0 : QubitBasis k)) (rSpider 1 0 (Prob.ofBit b))
          ≋ seq (seq (gDiscard k) (rSpider 0 1 Prob.zero)) (rSpider 1 0 (Prob.ofBit b)) :=
            seq_cong (matArrowRow_zero_vec k) (refl _)
        _ ≋ seq (gDiscard k) (scalar (2 * (Prob.ofBit b).compl.val)) :=
            trans (seq_assoc _ _ _) (seq_cong (refl _) hf)
        _ ≋ scaleDiag (2 * (Prob.ofBit b).compl.val) (gDiscard k) := by
            have h1 : seq (gDiscard k) (scalar (2 * (Prob.ofBit b).compl.val)) ≋
                castDiag (Nat.add_zero k) (by omega : 0 + 0 = 0)
                  (par (gDiscard k) (scalar (2 * (Prob.ofBit b).compl.val))) := by
              have hi := interchange (gDiscard k) empty empty
                (scalar (2 * (Prob.ofBit b).compl.val))
              have hc := castDiag_cong (Nat.add_zero k) (by omega : 0 + 0 = 0) hi
              rw [castDiag_seq (Nat.add_zero k) (by omega : 0 + 0 = 0) (by omega : 0 + 0 = 0)] at hc
              exact trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _)))
                (trans hc (castDiag_cong _ _ (par_cong (seq_id_right _) (seq_id_left _))))
            have h2 : castDiag (Nat.add_zero k) (by omega : 0 + 0 = 0)
                  (par (gDiscard k) (scalar (2 * (Prob.ofBit b).compl.val))) ≋
                scaleDiag (2 * (Prob.ofBit b).compl.val) (gDiscard k) := by
              have hsc := scaleDiag_par_right (2 * (Prob.ofBit b).compl.val) (gDiscard k) empty
              have hc := castDiag_cong (Nat.add_zero k) (by omega : 0 + 0 = 0)
                (trans (par_cong (refl _) (symm (scaleDiag_empty _))) hsc)
              rw [scaleDiag_cast] at hc
              exact trans hc (scaleDiag_cong _ (par_empty_right _))
            exact trans h1 h2
    have hstep :
        seq (matArrow A) (castDiag rfl (Nat.add_zero n)
          (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))) ≋
        scaleDiag (2 * (Prob.ofBit b).compl.val) (seq (matArrow ATop) (rShift xTop)) := by
      have hM : matArrow A = seq (gCopy k) (par (matArrow ATop) (matArrowRow r)) :=
        matArrow_succ A
      have hpar : castDiag rfl (Nat.add_zero n)
            (seq (par (matArrow ATop) (matArrowRow r))
              (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))) ≋
          scaleDiag (2 * (Prob.ofBit b).compl.val)
            (castDiag rfl (Nat.add_zero n)
              (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k))) := by
        have h1 : seq (par (matArrow ATop) (matArrowRow r))
              (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))) ≋
            scaleDiag (2 * (Prob.ofBit b).compl.val)
              (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k)) :=
          trans (interchange _ _ _ _)
            (trans (par_cong (refl _) hbot) (scaleDiag_par_right _ _ _))
        have hc := castDiag_cong rfl (Nat.add_zero n) h1
        rw [scaleDiag_cast] at hc
        exact hc
      have hfactor : seq (gCopy k) (castDiag rfl (Nat.add_zero n)
            (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k))) ≋
          seq (matArrow ATop) (rShift xTop) := by
        have hp : par (seq (matArrow ATop) (rShift xTop)) (gDiscard k) ≋
            seq (par (idDiag k) (gDiscard k))
              (par (seq (matArrow ATop) (rShift xTop)) empty) :=
          trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _)))
            (symm (interchange _ _ _ _))
        have hc := castDiag_cong rfl (Nat.add_zero n) hp
        rw [castDiag_seq rfl (Nat.add_zero k) (Nat.add_zero n)] at hc
        calc seq (gCopy k) (castDiag rfl (Nat.add_zero n)
                (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k)))
            ≋ seq (seq (gCopy k) (castDiag rfl (Nat.add_zero k) (par (idDiag k) (gDiscard k))))
                (castDiag (Nat.add_zero k) (Nat.add_zero n)
                  (par (seq (matArrow ATop) (rShift xTop)) empty)) :=
              trans (seq_cong (refl _) hc) (symm (seq_assoc _ _ _))
          _ ≋ seq (idDiag k) (seq (matArrow ATop) (rShift xTop)) :=
              seq_cong (gCopy_gDiscard_right k) (par_empty_right _)
          _ ≋ seq (matArrow ATop) (rShift xTop) := seq_id_left _
      have hseq_eq : seq (par (matArrow ATop) (matArrowRow r))
            (castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))) =
          castDiag rfl (Nat.add_zero n)
            (seq (par (matArrow ATop) (matArrowRow r))
              (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))) :=
        (castDiag_seq rfl rfl (Nat.add_zero n) _ _).symm
      rw [hM]
      calc seq (seq (gCopy k) (par (matArrow ATop) (matArrowRow r)))
              (castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))))
          ≋ seq (gCopy k) (castDiag rfl (Nat.add_zero n)
              (seq (par (matArrow ATop) (matArrowRow r))
                (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))))) := by
            rw [← hseq_eq]; exact seq_assoc _ _ _
        _ ≋ seq (gCopy k) (scaleDiag (2 * (Prob.ofBit b).compl.val)
              (castDiag rfl (Nat.add_zero n)
                (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k)))) :=
            seq_cong (refl _) hpar
        _ ≋ scaleDiag (2 * (Prob.ofBit b).compl.val)
              (seq (gCopy k) (castDiag rfl (Nat.add_zero n)
                (par (seq (matArrow ATop) (rShift xTop)) (gDiscard k)))) :=
            scaleDiag_seq_right _ _ _
        _ ≋ scaleDiag (2 * (Prob.ofBit b).compl.val) (seq (matArrow ATop) (rShift xTop)) :=
            scaleDiag_cong _ hfactor
    unfold sanf
    calc seq (scaleDiag s (seq (gUniform k) (seq (matArrow A) (rShift x))))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero)))
        ≋ scaleDiag s (seq (gUniform k) (seq (matArrow A)
            (seq (rShift x) (castDiag rfl (Nat.add_zero n)
              (par (idDiag n) (rSpider 1 0 Prob.zero)))))) :=
          trans (scaleDiag_seq_left s _ _)
            (scaleDiag_cong s (trans (seq_assoc _ _ _) (seq_cong (refl _) (seq_assoc _ _ _))))
      _ ≋ scaleDiag s (seq (gUniform k) (scaleDiag (2 * (Prob.ofBit b).compl.val)
            (seq (matArrow ATop) (rShift xTop)))) :=
          scaleDiag_cong s (seq_cong (refl _) (trans (seq_cong (refl _) hrShift_post) hstep))
      _ ≋ scaleDiag s (scaleDiag (2 * (Prob.ofBit b).compl.val)
            (seq (gUniform k) (seq (matArrow ATop) (rShift xTop)))) :=
          scaleDiag_cong s (scaleDiag_seq_right _ _ _)
      _ ≋ scaleDiag (2 * (Prob.ofBit b).compl.val * s)
            (seq (gUniform k) (seq (matArrow ATop) (rShift xTop))) := by
          rw [mul_comm (2 * (Prob.ofBit b).compl.val) s]; exact scaleDiag_mul _ _ _
  · cases k with
    | zero => exact absurd (funext fun j ↦ Fin.elim0 j) hr
    | succ k' =>
      obtain ⟨Q, hQ_unit, hrQ⟩ := exists_isUnit_vecMul_single_last hr
      set B : Matrix (Fin (n + 1)) (Fin (k' + 1)) (ZMod 2) := A * Q
      set BTop : Matrix (Fin n) (Fin (k' + 1)) (ZMod 2) :=
        Matrix.of fun i j ↦ B (Fin.castAdd 1 i) j
      set BLeft : Matrix (Fin n) (Fin k') (ZMod 2) :=
        Matrix.of fun i j ↦ BTop i (Fin.castAdd 1 j)
      set BCol : Matrix (Fin n) (Fin 1) (ZMod 2) :=
        Matrix.of fun i j ↦ BTop i (Fin.natAdd k' j)
      have hBTop_eq : BTop = stackCols BLeft BCol := by
        ext i j
        simp only [stackCols_apply, Matrix.of_apply, BLeft, BCol]
        by_cases hj : j.val < k'
        · simp only [hj, ↓reduceDIte]; congr 1
        · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      have hB_last : (fun j ↦ B (Fin.natAdd n 0) j) = Pi.single (Fin.last k') 1 := by
        funext j
        have h1 : B (Fin.natAdd n 0) j = (r ᵥ* Q) j := rfl
        rw [h1, hrQ]
      set vShift : QubitBasis (k' + 1) := (splitBasis k' 1).symm (0, fun _ ↦ b)
      refine ⟨k', 2 * s, BLeft, BTop.mulVec vShift + xTop, ?_⟩
      have hAQ : seq (gUniform (k' + 1)) (matArrow A) ≋
          seq (gUniform (k' + 1)) (matArrow B) :=
        calc seq (gUniform (k' + 1)) (matArrow A)
            ≋ seq (seq (gUniform (k' + 1)) (matArrow Q)) (matArrow A) :=
              seq_cong (symm (matArrow_gUniform_of_isUnit hQ_unit)) (refl _)
          _ ≋ seq (gUniform (k' + 1)) (seq (matArrow Q) (matArrow A)) := seq_assoc _ _ _
          _ ≋ seq (gUniform (k' + 1)) (matArrow B) := seq_cong (refl _) (matArrow_mul A Q)
      have hlast_eff : seq (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j))
            (rSpider 1 0 (Prob.ofBit b)) ≋
          castDiag rfl (by omega : 0 + 0 = 0) (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))) := by
        rw [hB_last]
        have h1 : seq (par (gDiscard k') wire) (par empty (rSpider 1 0 (Prob.ofBit b))) ≋
            par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)) :=
          trans (interchange _ _ _ _) (par_cong (seq_id_right _) (seq_wire_left _))
        have hc := castDiag_cong rfl (by omega : 0 + 0 = 0) h1
        rw [castDiag_seq rfl (Nat.zero_add 1) (by omega : 0 + 0 = 0)] at hc
        exact trans (seq_cong (matArrowRow_single_last k') (symm (par_empty_left _))) hc
      have hcore :
          seq (gUniform (k' + 1))
            (seq (gCopy (k' + 1))
              (castDiag rfl (Nat.add_zero (k' + 1))
                (par (idDiag (k' + 1))
                  (castDiag rfl (by omega : 0 + 0 = 0)
                    (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))))) ≋
          scaleDiag 2 (castDiag (by omega : 0 + 0 = 0) rfl
            (par (gUniform k') (rSpider 0 1 (Prob.ofBit b)))) := by
        have hgu_split : gUniform (k' + 1) ≋
            castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (gUniform 1)) :=
          gUniform_add k' 1
        have hpar_eq :
            castDiag rfl (Nat.add_zero (k' + 1))
              (par (idDiag (k' + 1))
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))) ≋
            castDiag rfl (by omega : (k' + 1) + (0 + 0) = k' + 1)
              (par (par (idDiag k') wire) (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) := by
          have hid : idDiag (k' + 1) ≋ par (idDiag k') wire :=
            trans (symm (idDiag_add k' 1)) (par_cong (refl _) idDiag_one)
          have h1 : par (idDiag (k' + 1))
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) ≋
              par (par (idDiag k') wire)
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) :=
            par_cong hid (refl _)
          have hpc : par (par (idDiag k') wire)
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) =
              castDiag rfl (by omega : (k' + 1) + (0 + 0) = (k' + 1) + 0)
                (par (par (idDiag k') wire) (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) :=
            (castDiag_par rfl rfl rfl (by omega : 0 + 0 = 0) _ _).symm
          rw [hpc] at h1
          have hc := castDiag_cong rfl (Nat.add_zero (k' + 1)) h1
          rw [castDiag_comp] at hc; exact hc
        have hsw : seq (midSwapBlock k' k' 1 1)
              (castDiag rfl (by omega : (k' + 1) + (0 + 0) = k' + 1)
                (par (par (idDiag k') wire) (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))) ≋
            par (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))
              (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 (Prob.ofBit b)))) := by
          have hnat := symm (midSwapBlock_nat (idDiag k') (gDiscard k') wire
            (rSpider 1 0 (Prob.ofBit b)))
          have hms : seq (par (par (idDiag k') (gDiscard k'))
                (par wire (rSpider 1 0 (Prob.ofBit b)))) (midSwapBlock k' 0 1 0) ≋
              castDiag rfl (by omega : (k' + 0) + (1 + 0) = (k' + 1) + (0 + 0))
                (par (par (idDiag k') (gDiscard k')) (par wire (rSpider 1 0 (Prob.ofBit b)))) := by
            have h := seq_cong
              (refl (par (par (idDiag k') (gDiscard k')) (par wire (rSpider 1 0 (Prob.ofBit b)))))
              (midSwapBlock_zero_b k' 1 0)
            rw [seq_castDiag_id_right] at h
            exact trans h (castDiag_cong rfl _ (seq_id_right _))
          have hc := castDiag_cong rfl (by omega : (k' + 1) + (0 + 0) = k' + 1) (trans hnat hms)
          rw [castDiag_seq rfl rfl (by omega : (k' + 1) + (0 + 0) = k' + 1), castDiag_comp] at hc
          have hpc := castDiag_par (rfl : k' + k' = k' + k') (Nat.add_zero k') (rfl : 1 + 1 = 1 + 1)
            (by omega : 1 + 0 = 1) (par (idDiag k') (gDiscard k'))
            (par wire (rSpider 1 0 (Prob.ofBit b)))
          rw [hpc] at hc; exact hc
        have hL1 : seq (gUniform k') (seq (gCopy k')
            (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))) ≋ gUniform k' :=
          trans (seq_cong (refl _) (gCopy_gDiscard_right k')) (seq_id_right _)
        have hR1 : seq (gUniform 1) (seq (gSpider 1 2 1)
            (castDiag rfl (by omega : 1 + 0 = 1) (par wire (rSpider 1 0 (Prob.ofBit b))))) ≋
            scaleDiag 2 (rSpider 0 1 (Prob.ofBit b)) := gUniform_one_copy_rEffect b
        have hpar_comp :
            seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (gUniform 1)))
              (seq (par (gCopy k') (gSpider 1 2 1))
                (par (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))
                  (castDiag rfl (by omega : 1 + 0 = 1)
                    (par wire (rSpider 1 0 (Prob.ofBit b)))))) ≋
            scaleDiag 2 (castDiag (by omega : 0 + 0 = 0) rfl
              (par (gUniform k') (rSpider 0 1 (Prob.ofBit b)))) := by
          have h1 : seq (par (gUniform k') (gUniform 1))
                (seq (par (gCopy k') (gSpider 1 2 1))
                  (par (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))
                    (castDiag rfl (by omega : 1 + 0 = 1)
                      (par wire (rSpider 1 0 (Prob.ofBit b)))))) ≋
              scaleDiag 2 (par (gUniform k') (rSpider 0 1 (Prob.ofBit b))) := by
            calc seq (par (gUniform k') (gUniform 1))
                    (seq (par (gCopy k') (gSpider 1 2 1))
                      (par (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))
                        (castDiag rfl (by omega : 1 + 0 = 1)
                          (par wire (rSpider 1 0 (Prob.ofBit b))))))
                ≋ seq (par (gUniform k') (gUniform 1))
                    (par (seq (gCopy k')
                        (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k'))))
                      (seq (gSpider 1 2 1)
                        (castDiag rfl (by omega : 1 + 0 = 1)
                          (par wire (rSpider 1 0 (Prob.ofBit b)))))) :=
                  seq_cong (refl _) (interchange _ _ _ _)
              _ ≋ par (seq (gUniform k') (seq (gCopy k')
                      (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))))
                    (seq (gUniform 1) (seq (gSpider 1 2 1)
                      (castDiag rfl (by omega : 1 + 0 = 1)
                        (par wire (rSpider 1 0 (Prob.ofBit b)))))) := interchange _ _ _ _
              _ ≋ par (gUniform k') (scaleDiag 2 (rSpider 0 1 (Prob.ofBit b))) :=
                  par_cong hL1 hR1
              _ ≋ scaleDiag 2 (par (gUniform k') (rSpider 0 1 (Prob.ofBit b))) :=
                  scaleDiag_par_right 2 _ _
          have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
          rw [castDiag_seq (by omega : 0 + 0 = 0) rfl rfl, castDiag_rfl, scaleDiag_cast] at hc
          exact hc
        calc seq (gUniform (k' + 1)) (seq (gCopy (k' + 1))
                (castDiag rfl (Nat.add_zero (k' + 1))
                  (par (idDiag (k' + 1))
                    (castDiag rfl (by omega : 0 + 0 = 0)
                      (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))))))
            ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (gUniform 1)))
                (seq (seq (par (gCopy k') (gSpider 1 2 1)) (midSwapBlock k' k' 1 1))
                  (castDiag rfl (by omega : (k' + 1) + (0 + 0) = k' + 1)
                    (par (par (idDiag k') wire)
                      (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))))) :=
              seq_cong hgu_split (seq_cong (gCopy_succ_eq k') hpar_eq)
          _ ≋ seq (castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (gUniform 1)))
                (seq (par (gCopy k') (gSpider 1 2 1))
                  (par (castDiag rfl (Nat.add_zero k') (par (idDiag k') (gDiscard k')))
                    (castDiag rfl (by omega : 1 + 0 = 1)
                      (par wire (rSpider 1 0 (Prob.ofBit b)))))) :=
              seq_cong (refl _) (trans (seq_assoc _ _ _) (seq_cong (refl _) hsw))
          _ ≋ scaleDiag 2 (castDiag (by omega : 0 + 0 = 0) rfl
                (par (gUniform k') (rSpider 0 1 (Prob.ofBit b)))) := hpar_comp
      have hstate_shift :
          castDiag (by omega : 0 + 0 = 0) rfl (par (gUniform k') (rSpider 0 1 (Prob.ofBit b))) ≋
          seq (seq (gUniform k') (castDiag (Nat.add_zero k') rfl
                (par (idDiag k') (rZeroState 1))))
            (rShift vShift) := by
        have hr1 : rSpider 0 1 (Prob.ofBit b) ≋
            seq (rZeroState 1) (rShift (fun _ : Fin 1 ↦ b)) := by
          have hf := f2 0 0 0 1 Prob.zero (Prob.ofBit b)
          rw [Prob.xor_comm, Prob.xor_zero] at hf
          have hrz1 : rZeroState 1 ≋ rSpider 0 1 Prob.zero := par_empty_left _
          have hrs1 : rShift (fun _ : Fin 1 ↦ b) ≋ rSpider 1 1 (Prob.ofBit b) := by
            change par empty (rSpider 1 1 (Prob.ofBit ((splitBasis 0 1 (fun _ ↦ b)).2 0))) ≋
              rSpider 1 1 (Prob.ofBit b)
            have h1 : (splitBasis 0 1 (fun _ : Fin 1 ↦ b)).2 0 = b := by
              rw [splitBasis_apply_snd]
            rw [h1]; exact par_empty_left _
          exact symm (trans (seq_cong hrz1 hrs1)
            (trans (seq_cong (symm (par_empty_right _)) (symm (par_empty_left _))) hf))
        have h1 : par (gUniform k') (rSpider 0 1 (Prob.ofBit b)) ≋
            seq (par (gUniform k') empty)
              (seq (par (idDiag k') (rZeroState 1)) (par (rShift (0 : QubitBasis k'))
                (rShift (fun _ : Fin 1 ↦ b)))) := by
          calc par (gUniform k') (rSpider 0 1 (Prob.ofBit b))
              ≋ par (seq (gUniform k') (seq (idDiag k') (rShift (0 : QubitBasis k'))))
                  (seq empty (seq (rZeroState 1) (rShift (fun _ : Fin 1 ↦ b)))) :=
                par_cong (symm (trans (seq_cong (refl _)
                    (trans (seq_id_left _) (rShift_zero k'))) (seq_id_right _)))
                  (trans hr1 (symm (seq_id_left _)))
            _ ≋ seq (par (gUniform k') empty)
                  (par (seq (idDiag k') (rShift (0 : QubitBasis k')))
                    (seq (rZeroState 1) (rShift (fun _ : Fin 1 ↦ b)))) :=
                symm (interchange _ _ _ _)
            _ ≋ seq (par (gUniform k') empty)
                  (seq (par (idDiag k') (rZeroState 1))
                    (par (rShift (0 : QubitBasis k')) (rShift (fun _ : Fin 1 ↦ b)))) :=
                seq_cong (refl _) (symm (interchange _ _ _ _))
        have hc := castDiag_cong (by omega : 0 + 0 = 0) rfl h1
        rw [castDiag_seq (by omega : 0 + 0 = 0) (Nat.add_zero k') rfl,
          castDiag_seq (Nat.add_zero k') rfl rfl] at hc
        exact trans hc (trans (seq_cong (par_empty_right _)
          (seq_cong (refl _) (symm (rShift_add_block (0 : QubitBasis k') (fun _ ↦ b)))))
          (symm (seq_assoc _ _ _)))
      have hB_pull :
          seq (gUniform (k' + 1)) (seq (matArrow B)
            (castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))))) ≋
          scaleDiag 2 (seq (gUniform k') (seq (matArrow BLeft)
            (rShift (BTop.mulVec vShift + xTop)))) := by
        have hM : matArrow B = seq (gCopy (k' + 1))
            (par (matArrow BTop) (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j))) :=
          matArrow_succ B
        have hsplit :
            seq (par (matArrow BTop) (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j)))
              (castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))) ≋
            seq (castDiag rfl (Nat.add_zero (k' + 1))
                (par (idDiag (k' + 1))
                  (castDiag rfl (by omega : 0 + 0 = 0)
                    (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))))
              (seq (matArrow BTop) (rShift xTop)) := by
          have h1 : seq (par (matArrow BTop) (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j)))
                (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b))) ≋
              par (seq (matArrow BTop) (rShift xTop))
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) :=
            trans (interchange _ _ _ _) (par_cong (refl _) hlast_eff)
          have h2 : par (seq (matArrow BTop) (rShift xTop))
                (castDiag rfl (by omega : 0 + 0 = 0)
                  (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))) ≋
              seq (par (idDiag (k' + 1))
                    (castDiag rfl (by omega : 0 + 0 = 0)
                      (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b)))))
                (par (seq (matArrow BTop) (rShift xTop)) empty) :=
            trans (par_cong (symm (seq_id_left _)) (symm (seq_id_right _)))
              (symm (interchange _ _ _ _))
          have hc := castDiag_cong rfl (Nat.add_zero n) (trans h1 h2)
          rw [castDiag_seq rfl rfl (Nat.add_zero n),
            castDiag_seq rfl (Nat.add_zero (k' + 1)) (Nat.add_zero n)] at hc
          exact trans hc (seq_cong (refl _) (par_empty_right _))
        rw [hM]
        calc seq (gUniform (k' + 1))
                (seq (seq (gCopy (k' + 1))
                    (par (matArrow BTop) (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j))))
                  (castDiag rfl (Nat.add_zero n)
                    (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))))
            ≋ seq (seq (gUniform (k' + 1)) (seq (gCopy (k' + 1))
                  (castDiag rfl (Nat.add_zero (k' + 1))
                    (par (idDiag (k' + 1))
                      (castDiag rfl (by omega : 0 + 0 = 0)
                        (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))))))
                (seq (matArrow BTop) (rShift xTop)) := by
              calc _ ≋ seq (gUniform (k' + 1)) (seq (gCopy (k' + 1))
                      (seq (par (matArrow BTop) (matArrowRow (fun j ↦ B (Fin.natAdd n 0) j)))
                        (castDiag rfl (Nat.add_zero n)
                          (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))))) :=
                    seq_cong (refl _) (seq_assoc _ _ _)
                _ ≋ seq (gUniform (k' + 1)) (seq (gCopy (k' + 1))
                      (seq (castDiag rfl (Nat.add_zero (k' + 1))
                          (par (idDiag (k' + 1))
                            (castDiag rfl (by omega : 0 + 0 = 0)
                              (par (gDiscard k') (rSpider 1 0 (Prob.ofBit b))))))
                        (seq (matArrow BTop) (rShift xTop)))) :=
                    seq_cong (refl _) (seq_cong (refl _) hsplit)
                _ ≋ _ := trans (seq_cong (refl _) (symm (seq_assoc _ _ _))) (symm (seq_assoc _ _ _))
          _ ≋ scaleDiag 2 (seq (castDiag (by omega : 0 + 0 = 0) rfl
                  (par (gUniform k') (rSpider 0 1 (Prob.ofBit b))))
                (seq (matArrow BTop) (rShift xTop))) :=
              trans (seq_cong hcore (refl _)) (scaleDiag_seq_left 2 _ _)
          _ ≋ scaleDiag 2 (seq (seq (gUniform k') (castDiag (Nat.add_zero k') rfl
                    (par (idDiag k') (rZeroState 1))))
                (seq (rShift vShift) (seq (matArrow BTop) (rShift xTop)))) :=
              scaleDiag_cong 2 (trans (seq_cong hstate_shift (refl _)) (seq_assoc _ _ _))
          _ ≋ scaleDiag 2 (seq (seq (gUniform k') (castDiag (Nat.add_zero k') rfl
                    (par (idDiag k') (rZeroState 1))))
                (seq (matArrow BTop) (rShift (BTop.mulVec vShift + xTop)))) :=
              scaleDiag_cong 2 (seq_cong (refl _)
                (trans (symm (seq_assoc _ _ _))
                  (trans (seq_cong (matArrow_rShift BTop vShift) (refl _))
                    (trans (seq_assoc _ _ _) (seq_cong (refl _) (rShift_add _ _))))))
          _ ≋ scaleDiag 2 (seq (gUniform k')
                (seq (seq (castDiag (Nat.add_zero k') rfl (par (idDiag k') (rZeroState 1)))
                    (matArrow BTop))
                  (rShift (BTop.mulVec vShift + xTop)))) :=
              scaleDiag_cong 2
                (trans (seq_assoc _ _ _) (seq_cong (refl _) (symm (seq_assoc _ _ _))))
          _ ≋ scaleDiag 2 (seq (gUniform k')
                (seq (matArrow BLeft) (rShift (BTop.mulVec vShift + xTop)))) := by
              rw [hBTop_eq]
              exact scaleDiag_cong 2 (seq_cong (refl _)
                (seq_cong (matArrow_stackCols_rZeroState_right BLeft BCol) (refl _)))
      unfold sanf
      calc seq (scaleDiag s (seq (gUniform (k' + 1)) (seq (matArrow A) (rShift x))))
              (castDiag rfl (Nat.add_zero n) (par (idDiag n) (rSpider 1 0 Prob.zero)))
          ≋ scaleDiag s (seq (seq (gUniform (k' + 1)) (matArrow A))
              (seq (rShift x) (castDiag rfl (Nat.add_zero n)
                (par (idDiag n) (rSpider 1 0 Prob.zero))))) :=
            trans (scaleDiag_seq_left s _ _)
              (scaleDiag_cong s (trans (seq_assoc _ _ _)
                (trans (seq_cong (refl _) (seq_assoc _ _ _)) (symm (seq_assoc _ _ _)))))
        _ ≋ scaleDiag s (seq (gUniform (k' + 1)) (seq (matArrow B)
              (castDiag rfl (Nat.add_zero n) (par (rShift xTop) (rSpider 1 0 (Prob.ofBit b)))))) :=
            scaleDiag_cong s (trans (seq_cong hAQ hrShift_post) (seq_assoc _ _ _))
        _ ≋ scaleDiag s (scaleDiag 2 (seq (gUniform k') (seq (matArrow BLeft)
              (rShift (BTop.mulVec vShift + xTop))))) := scaleDiag_cong s hB_pull
        _ ≋ scaleDiag (2 * s) (seq (gUniform k') (seq (matArrow BLeft)
              (rShift (BTop.mulVec vShift + xTop)))) := by
            rw [mul_comm (2 : ℝ≥0) s]; exact scaleDiag_mul s 2 _

/-- Contracting the last two wires of a `sanf` by `cap` yields a `sanf`. -/
theorem sanf_cap_last {k n : ℕ} (s : ℝ≥0) (A : Matrix (Fin (n + 2)) (Fin k) (ZMod 2))
    (x : QubitBasis (n + 2)) :
    ∃ (k' : ℕ) (s' : ℝ≥0) (A' : Matrix (Fin n) (Fin k') (ZMod 2)) (x' : QubitBasis n),
      seq (sanf s A x) (castDiag rfl (Nat.add_zero n) (par (idDiag n) cap)) ≋ sanf s' A' x' := by
  let M_xor : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hM_xor : matArrow M_xor ≋ rSpider 2 1 Prob.zero := by
    have hrow : matArrowRow (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≋ rSpider 2 1 Prob.zero := by
      have hne2 : (splitBasis 1 1 (fun _ : Fin 2 ↦ (1 : ZMod 2))).2 0 ≠ 0 := by
        rw [splitBasis_apply_snd]; decide
      have hne1 : (splitBasis 0 1 (fun _ : Fin 1 ↦ (1 : ZMod 2))).2 0 ≠ 0 := by
        rw [splitBasis_apply_snd]; decide
      have hsp : (splitBasis 1 1 (fun _ : Fin 2 ↦ (1 : ZMod 2))).1 = (fun _ : Fin 1 ↦ 1) := by
        funext i; rw [splitBasis_apply_fst]
      have h1 : matArrowRow (fun _ : Fin 2 ↦ (1 : ZMod 2)) =
          seq (par (matArrowRow (fun _ : Fin 1 ↦ (1 : ZMod 2))) wire) (rSpider 2 1 Prob.zero) := by
        rw [matArrowRow_succ_one _ hne2, hsp]
      have h2 : matArrowRow (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≋ wire := by
        rw [matArrowRow_succ_one _ hne1]
        exact rSpider_xor_zero_left
      rw [h1]
      exact trans (seq_cong (par_cong h2 (refl wire)) (refl _))
        (trans (seq_cong par_wire_wire (refl _)) (seq_id_left _))
    calc matArrow M_xor
        = seq (gCopy 2) (par (gDiscard 2) (matArrowRow (fun _ : Fin 2 ↦ 1))) := matArrow_succ M_xor
      _ ≋ seq (gCopy 2) (castDiag rfl (Nat.zero_add 1)
            (par (gDiscard 2) (rSpider 2 1 Prob.zero))) :=
          seq_cong (refl _) (par_cong (refl _) hrow)
      _ ≋ rSpider 2 1 Prob.zero := by
          have hp : par (gDiscard 2) (rSpider 2 1 Prob.zero) ≋
              seq (par (gDiscard 2) (idDiag 2)) (par empty (rSpider 2 1 Prob.zero)) :=
            trans (par_cong (symm (seq_id_right _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          have hc := castDiag_cong rfl (Nat.zero_add 1) hp
          rw [castDiag_seq rfl (Nat.zero_add 2) (Nat.zero_add 1)] at hc
          exact trans (seq_cong (refl _) hc) (trans (symm (seq_assoc _ _ _))
            (trans (seq_cong (gCopy_gDiscard_left 2) (par_empty_left _)) (seq_id_left _)))
  have hstep1 : par (idDiag n) cap ≋
      seq (matArrow (blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) M_xor))
        (par (idDiag n) (rSpider 1 0 Prob.zero)) := by
    calc par (idDiag n) cap
        ≋ par (seq (idDiag n) (idDiag n))
            (seq (rSpider 2 1 Prob.zero) (rSpider 1 0 Prob.zero)) :=
          par_cong (symm (seq_id_left _)) cap_eq_rXor_rZeroEffect
      _ ≋ seq (par (idDiag n) (rSpider 2 1 Prob.zero))
            (par (idDiag n) (rSpider 1 0 Prob.zero)) := symm (interchange _ _ _ _)
      _ ≋ seq (matArrow (blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) M_xor))
            (par (idDiag n) (rSpider 1 0 Prob.zero)) :=
          seq_cong (trans (par_cong (symm (matArrow_one n)) (symm hM_xor))
            (symm (matArrow_par _ _))) (refl _)
  have hc := castDiag_cong rfl (Nat.add_zero n) hstep1
  rw [castDiag_seq rfl rfl (Nat.add_zero n)] at hc
  obtain ⟨k', s', A', x', hpost⟩ := sanf_postselect_last s
    (blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) M_xor * A)
    ((blockDiag (1 : Matrix (Fin n) (Fin n) (ZMod 2)) M_xor).mulVec x)
  refine ⟨k', s', A', x', ?_⟩
  exact trans (seq_cong (refl _) hc) (trans (symm (seq_assoc _ _ _))
    (trans (seq_cong (sanf_matArrow s A x _) (refl _)) hpost))

/-- Contracting the last `2 * c` wires of a `sanf` by `capN c` yields a `sanf`. -/
theorem sanf_capN_last {k n c : ℕ} (s : ℝ≥0) (A : Matrix (Fin (n + (c + c))) (Fin k) (ZMod 2))
    (x : QubitBasis (n + (c + c))) :
    ∃ (k' : ℕ) (s' : ℝ≥0) (A' : Matrix (Fin n) (Fin k') (ZMod 2)) (x' : QubitBasis n),
      seq (sanf s A x) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c))) ≋
        sanf s' A' x' := by
  induction c generalizing k s with
  | zero =>
    refine ⟨k, s, A, x, ?_⟩
    exact trans (seq_cong (refl _) (par_empty_right (idDiag n))) (seq_id_right _)
  | succ c ih =>
    have hcap : castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN (c + 1))) ≋
        seq (par (idDiag n) (midSwapBlock c 1 c 1))
          (seq (castDiag (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
                (by omega : (n + (c + c)) + 0 = n + (c + c))
                (par (idDiag (n + (c + c))) cap))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c)))) := by
      have h1 : par (idDiag n) (capN (c + 1)) ≋
          seq (par (idDiag n) (midSwapBlock c 1 c 1))
            (par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN c) cap))) :=
        trans (par_cong (symm (seq_id_left _)) (capN_succ_eq c)) (symm (interchange _ _ _ _))
      have h2 : castDiag rfl (Nat.add_zero n)
            (par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN c) cap))) ≋
          seq (castDiag (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
                (by omega : (n + (c + c)) + 0 = n + (c + c))
                (par (idDiag (n + (c + c))) cap))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c))) := by
        have hpc : par (idDiag n) (castDiag rfl (by omega : 0 + 0 = 0) (par (capN c) cap)) =
            castDiag rfl (by omega : n + (0 + 0) = n + 0) (par (idDiag n) (par (capN c) cap)) :=
          (castDiag_par rfl rfl rfl (by omega : 0 + 0 = 0) _ _).symm
        rw [hpc, castDiag_comp]
        have ha := symm (par_assoc (idDiag n) (capN c) cap)
        have hsplit : par (par (idDiag n) (capN c)) cap ≋
            seq (par (par (idDiag n) (idDiag (c + c))) cap)
              (par (par (idDiag n) (capN c)) empty) := by
          have hid : par (idDiag n) (capN c) ≋
              seq (par (idDiag n) (idDiag (c + c))) (par (idDiag n) (capN c)) :=
            trans (par_cong (symm (seq_id_left _)) (symm (seq_id_left _)))
              (symm (interchange _ _ _ _))
          exact trans (par_cong hid (symm (seq_id_right cap))) (symm (interchange _ _ _ _))
        have h3 := castDiag_cong (Nat.add_assoc n (c + c) 2) (by omega : (n + 0) + 0 = n) hsplit
        have h4 := castDiag_cong rfl (by omega : n + (0 + 0) = n) ha
        rw [castDiag_comp] at h4
        rw [castDiag_seq (Nat.add_assoc n (c + c) 2) (by omega : (n + (c + c)) + 0 = n + (c + c))
          (by omega : (n + 0) + 0 = n)] at h3
        have h3L : castDiag (Nat.add_assoc n (c + c) 2)
              (by omega : (n + (c + c)) + 0 = n + (c + c))
              (par (par (idDiag n) (idDiag (c + c))) cap) ≋
            castDiag (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
              (by omega : (n + (c + c)) + 0 = n + (c + c))
              (par (idDiag (n + (c + c))) cap) :=
          castDiag_cong _ _ (par_cong (idDiag_add n (c + c)) (refl cap))
        have h3R : castDiag (by omega : (n + (c + c)) + 0 = n + (c + c))
              (by omega : (n + 0) + 0 = n) (par (par (idDiag n) (capN c)) empty) ≋
            castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c)) := by
          have hp := par_empty_right (par (idDiag n) (capN c))
          have h := castDiag_cong rfl (Nat.add_zero n) hp
          rw [castDiag_comp] at h; exact h
        exact trans h4 (trans h3 (seq_cong h3L h3R))
      have hc := castDiag_cong rfl (Nat.add_zero n) h1
      rw [castDiag_seq rfl rfl (Nat.add_zero n)] at hc
      exact trans hc (seq_cong (refl _) h2)
    have hms_perm : par (idDiag n) (midSwapBlock c 1 c 1) ≋
        castDiag rfl (by omega : n + ((c + 1) + (c + 1)) = n + ((c + c) + (1 + 1)))
          (permDiag (sumPerm (1 : Equiv.Perm (Fin n)) (midSwapPerm c 1 c 1))) :=
      trans (par_cong (symm (perm_id n)) (midSwapBlock_eq_permDiag c 1 c 1))
        (permDiag_par_cast (rfl : n = n) (by omega : (c + 1) + (c + 1) = (c + c) + (1 + 1))
          (1 : Equiv.Perm (Fin n)) (midSwapPerm c 1 c 1))
    let σ := sumPerm (1 : Equiv.Perm (Fin n)) (midSwapPerm c 1 c 1)
    let hdim : n + ((c + 1) + (c + 1)) = (n + (c + c)) + 2 := by omega
    have hstepA : seq (sanf s A x) (par (idDiag n) (midSwapBlock c 1 c 1)) ≋
        castDiag rfl (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
          (sanf s ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
            (castBasis hdim ((permMat σ).mulVec x))) := by
      have h1 : seq (sanf s A x) (par (idDiag n) (midSwapBlock c 1 c 1)) ≋
          castDiag rfl (by omega : n + ((c + 1) + (c + 1)) = n + ((c + c) + (1 + 1)))
            (sanf s (permMat σ * A) ((permMat σ).mulVec x)) := by
        have hs := seq_cong (refl (sanf s A x)) hms_perm
        have hcs : seq (sanf s A x) (castDiag rfl
              (by omega : n + ((c + 1) + (c + 1)) = n + ((c + c) + (1 + 1))) (permDiag σ)) =
            castDiag rfl (by omega : n + ((c + 1) + (c + 1)) = n + ((c + c) + (1 + 1)))
              (seq (sanf s A x) (permDiag σ)) :=
          (castDiag_seq rfl rfl _ _ _).symm
        rw [hcs] at hs
        exact trans hs (castDiag_cong rfl _ (sanf_perm s A x σ))
      have hsp : castDiag rfl (by omega : n + ((c + 1) + (c + 1)) = n + ((c + c) + (1 + 1)))
            (sanf s (permMat σ * A) ((permMat σ).mulVec x)) =
          castDiag rfl (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
            (castDiag rfl hdim (sanf s (permMat σ * A) ((permMat σ).mulVec x))) := by
        rw [castDiag_comp]
      rw [hsp, sanf_castDiag hdim] at h1
      exact h1
    obtain ⟨k₁, s₁, A₁, x₁, hcap1⟩ := sanf_cap_last s
      ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
      (castBasis hdim ((permMat σ).mulVec x))
    obtain ⟨k₂, s₂, A₂, x₂, hcap2⟩ := ih s₁ A₁ x₁
    refine ⟨k₂, s₂, A₂, x₂, ?_⟩
    have hmid_seq :
        seq (castDiag rfl (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
              (sanf s ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
                (castBasis hdim ((permMat σ).mulVec x))))
          (castDiag (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
            (by omega : (n + (c + c)) + 0 = n + (c + c))
            (par (idDiag (n + (c + c))) cap)) =
        seq (sanf s ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
              (castBasis hdim ((permMat σ).mulVec x)))
          (castDiag rfl (Nat.add_zero (n + (c + c))) (par (idDiag (n + (c + c))) cap)) := by
      rw [seq_castDiag_mid (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1))), castDiag_comp]
    calc seq (sanf s A x) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN (c + 1))))
        ≋ seq (seq (seq (sanf s A x) (par (idDiag n) (midSwapBlock c 1 c 1)))
              (castDiag (by omega : (n + (c + c)) + 2 = n + ((c + c) + (1 + 1)))
                (by omega : (n + (c + c)) + 0 = n + (c + c))
                (par (idDiag (n + (c + c))) cap)))
            (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c))) :=
          trans (seq_cong (refl _) hcap) (trans (symm (seq_assoc _ _ _)) (symm (seq_assoc _ _ _)))
      _ ≋ seq (sanf s₁ A₁ x₁) (castDiag rfl (Nat.add_zero n) (par (idDiag n) (capN c))) := by
          refine seq_cong (trans (seq_cong hstepA (refl _)) ?_) (refl _)
          rw [hmid_seq]; exact hcap1
      _ ≋ sanf s₂ A₂ x₂ := hcap2

/-- Contracting a middle `capN c` block of a `sanf` yields a `sanf` (for `nameDiag_seq`). -/
theorem sanf_capN_mid {k m c n : ℕ} (s : ℝ≥0)
    (A : Matrix (Fin ((m + (c + c)) + n)) (Fin k) (ZMod 2))
    (x : QubitBasis ((m + (c + c)) + n)) :
    ∃ (k' : ℕ) (s' : ℝ≥0) (A' : Matrix (Fin (m + n)) (Fin k') (ZMod 2))
      (x' : QubitBasis (m + n)),
      seq (sanf s A x) (castDiag rfl (by omega : (m + 0) + n = m + n)
        (par (par (idDiag m) (capN c)) (idDiag n))) ≋ sanf s' A' x' := by
  have hmove :
      castDiag rfl (by omega : (m + 0) + n = m + n) (par (par (idDiag m) (capN c)) (idDiag n)) ≋
      seq (castDiag (by omega : (m + (c + c)) + (n + 0) = (m + (c + c)) + n)
            (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
            (midSwapBlock m (c + c) n 0))
        (castDiag rfl (Nat.add_zero (m + n)) (par (idDiag (m + n)) (capN c))) := by
    have hn1 := midSwapBlock_nat (idDiag m) (capN c) (idDiag n) empty
    have hms1 : midSwapBlock m 0 n 0 ≋
        castDiag rfl (by omega : (m + 0) + (n + 0) = (m + n) + (0 + 0))
          (idDiag ((m + 0) + (n + 0))) := midSwapBlock_zero_b m n 0
    have h2 : seq (par (par (idDiag m) (capN c)) (par (idDiag n) empty)) (midSwapBlock m 0 n 0) ≋
        castDiag rfl (by omega : (m + 0) + (n + 0) = (m + n) + (0 + 0))
          (par (par (idDiag m) (capN c)) (par (idDiag n) empty)) := by
      have h := seq_cong (refl (par (par (idDiag m) (capN c)) (par (idDiag n) empty))) hms1
      rw [seq_castDiag_id_right] at h
      exact trans h (castDiag_cong rfl _ (seq_id_right _))
    have h3 := trans (symm hn1) h2
    have h3c := castDiag_cong (by omega : (m + (c + c)) + (n + 0) = (m + (c + c)) + n)
      (by omega : (m + n) + (0 + 0) = m + n) h3
    rw [castDiag_seq (by omega : (m + (c + c)) + (n + 0) = (m + (c + c)) + n)
      (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
      (by omega : (m + n) + (0 + 0) = m + n), castDiag_comp] at h3c
    have hLHS_eq : castDiag (by omega : (m + (c + c)) + (n + 0) = (m + (c + c)) + n)
          (by omega : (m + 0) + (n + 0) = m + n)
          (par (par (idDiag m) (capN c)) (par (idDiag n) empty)) ≋
        castDiag rfl (by omega : (m + 0) + n = m + n)
          (par (par (idDiag m) (capN c)) (idDiag n)) := by
      have hpc : castDiag (by omega : (m + (c + c)) + (n + 0) = (m + (c + c)) + n)
            (by omega : (m + 0) + (n + 0) = (m + 0) + n)
            (par (par (idDiag m) (capN c)) (par (idDiag n) empty)) =
          par (par (idDiag m) (capN c))
            (castDiag (Nat.add_zero n) (Nat.add_zero n) (par (idDiag n) empty)) :=
        castDiag_par (rfl : m + (c + c) = m + (c + c)) (rfl : m + 0 = m + 0)
          (Nat.add_zero n) (Nat.add_zero n) (par (idDiag m) (capN c)) (par (idDiag n) empty)
      have h := castDiag_cong rfl (by omega : (m + 0) + n = m + n)
        (par_cong (refl (par (idDiag m) (capN c))) (par_empty_right (idDiag n)))
      rw [← hpc, castDiag_comp] at h; exact h
    have hRHS_eq : castDiag (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
          (by omega : (m + n) + (0 + 0) = m + n)
          (par (par (idDiag m) (idDiag n)) (par (capN c) empty)) ≋
        castDiag rfl (Nat.add_zero (m + n)) (par (idDiag (m + n)) (capN c)) := by
      have hpc : castDiag (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
            (by omega : (m + n) + (0 + 0) = (m + n) + 0)
            (par (par (idDiag m) (idDiag n)) (par (capN c) empty)) =
          par (par (idDiag m) (idDiag n))
            (castDiag (Nat.add_zero (c + c)) (Nat.add_zero 0) (par (capN c) empty)) :=
        castDiag_par (rfl : m + n = m + n) (rfl : m + n = m + n)
          (Nat.add_zero (c + c)) (Nat.add_zero 0) (par (idDiag m) (idDiag n)) (par (capN c) empty)
      have h := castDiag_cong rfl (Nat.add_zero (m + n))
        (par_cong (idDiag_add m n) (par_empty_right (capN c)))
      rw [← hpc, castDiag_comp] at h; exact h
    exact trans (symm hLHS_eq) (trans (symm h3c) (seq_cong (refl _) hRHS_eq))
  let h_in : (m + (c + c)) + (n + 0) = (m + (c + c)) + n := by omega
  let h_out : (m + (c + c)) + (n + 0) = (m + n) + (c + c) := by omega
  let σ : Equiv.Perm (Fin ((m + (c + c)) + n)) :=
    (finCongr h_in).symm.trans ((midSwapPerm m (c + c) n 0).trans (finCongr h_in))
  have hms_perm :
      castDiag h_in (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
        (midSwapBlock m (c + c) n 0) ≋
      castDiag rfl (by omega : (m + (c + c)) + n = (m + n) + (c + c)) (permDiag σ) := by
    have h := castDiag_cong h_in (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
      (midSwapBlock_eq_permDiag m (c + c) n 0)
    rw [castDiag_comp] at h
    have hsplit : castDiag h_in h_out (permDiag (midSwapPerm m (c + c) n 0)) =
        castDiag rfl (by omega : (m + (c + c)) + n = (m + n) + (c + c))
          (castDiag h_in h_in (permDiag (midSwapPerm m (c + c) n 0))) := by rw [castDiag_comp]
    rw [hsplit, castDiag_permDiag_eq] at h; exact h
  let hdim : (m + (c + c)) + n = (m + n) + (c + c) := by omega
  have hperm_sanf :
      seq (sanf s A x)
        (castDiag h_in (by omega : (m + n) + ((c + c) + 0) = (m + n) + (c + c))
          (midSwapBlock m (c + c) n 0)) ≋
      sanf s ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
        (castBasis hdim ((permMat σ).mulVec x)) := by
    have h1 := trans (seq_cong (refl _) hms_perm)
      (by rw [← castDiag_seq rfl rfl hdim]; exact castDiag_cong rfl hdim (sanf_perm s A x σ))
    rw [sanf_castDiag hdim] at h1; exact h1
  obtain ⟨k', s', A', x', hres⟩ := sanf_capN_last s
    ((permMat σ * A).reindex (finCongr hdim) (Equiv.refl _))
    (castBasis hdim ((permMat σ).mulVec x))
  refine ⟨k', s', A', x', ?_⟩
  exact trans (seq_cong (refl _) hmove)
    (trans (symm (seq_assoc _ _ _)) (trans (seq_cong hperm_sanf (refl _)) hres))

end DiagramEq
end DecZX
end Papers.arxiv_2508_04296
