module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.OrderRelations


/-!
# Strong-Equivalence Transfer and Converse Duality

Transfer and invariance of $\mu$-dichotomy, $\mu$-bounded growth, and strong $\mu$-dichotomy
under $\lll$ and $\approx$, together with converse duality showing that $\mu$-dichotomy plus
$\omega$-bounded growth implies $\mu \lll \omega$ (and hence strong dichotomy with respect to
two rates forces $\mu \approx \omega$).

## Main declarations

- Transfer and `≈`-invariance: `HasDiscreteZMuDichotomyWith.of_almostSlower`,
  `hasDiscreteZMuDichotomy_of_tripleLE`, `HasDiscreteZMuGrowthWith.of_almostSlower`,
  `hasDiscreteZMuGrowth_of_tripleLE`, `hasDiscreteZMuDichotomy_iff_of_equiv`,
  `hasDiscreteZMuGrowth_iff_of_equiv`, `hasDiscreteZStrongMuDichotomy_iff_of_equiv`, and
  continuous counterparts `HasContUniformZMuDichotomyWith.of_almostSlower`,
  `hasContUniformZMuDichotomy_of_tripleLE`, `HasContUniformMuGrowthWith.of_almostSlower`,
  `hasContUniformMuGrowth_of_tripleLE`, `hasContUniformZMuDichotomy_iff_of_equiv`,
  `hasContUniformMuGrowth_iff_of_equiv`, `hasContUniformStrongMuDichotomy_iff_of_equiv`.
- Converse duality: `isDiscreteTripleLE_of_dichotomy_of_growth`,
  `isDiscreteEquiv_of_strongDichotomy`, `isContTripleLE_of_dichotomy_of_growth`,
  `isContEquiv_of_strongDichotomy`.

## Source correspondence

Corresponds to the transfer, invariance, and converse duality arguments underlying Theorem
`\ref{811}` in Section 5 (`manuscript.tex:1207-1215`) of `arXiv:2507.21940`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Generic comparison helpers -/

section SharedHelpers

private lemma rpow_neg_symm_Ord {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p = (b / a) ^ (-p) := by
  have hba : 0 ≤ b / a := (_root_.div_pos hb ha).le
  rw [← inv_div b a, Real.inv_rpow hba, ← Real.rpow_neg hba]

private lemma rpow_le_rescale_both {ι : Type*} [Preorder ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) {M γ₁ γ₂ : ℝ}
    (hM : 1 ≤ M) (hγ₁ : γ₁ < 0) (hγ₂ : γ₂ < 0)
    (hbd : ∀ k n : ι, n ≤ k → (f k / f n) ^ γ₁ ≤ M * (g k / g n) ^ γ₂) :
    (∀ α : ℝ, α < 0 → ∃ M' α' : ℝ, 1 ≤ M' ∧ α' < 0 ∧
      ∀ k n : ι, n ≤ k → (f k / f n) ^ α ≤ M' * (g k / g n) ^ α') ∧
    (∀ α' : ℝ, α' < 0 → ∃ M' α : ℝ, 1 ≤ M' ∧ α < 0 ∧
      ∀ k n : ι, n ≤ k → (f k / f n) ^ α ≤ M' * (g k / g n) ^ α') := by
  have hresc : ∀ c : ℝ, 0 < c → ∀ k n : ι, n ≤ k →
      (f k / f n) ^ (γ₁ * c) ≤ M ^ c * (g k / g n) ^ (γ₂ * c) := fun c hc k n hnk ↦ by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (_root_.div_pos (hf k) (hf n)).le γ₁)
      (hbd k n hnk) hc.le
    rwa [← Real.rpow_mul (_root_.div_pos (hf k) (hf n)).le,
      Real.mul_rpow (by linarith) (Real.rpow_nonneg (_root_.div_pos (hg k) (hg n)).le γ₂),
      ← Real.rpow_mul (_root_.div_pos (hg k) (hg n)).le] at h1
  refine ⟨fun α hα ↦ ?_, fun α' hα' ↦ ?_⟩
  · set c : ℝ := α / γ₁
    have hc : 0 < c := div_pos_of_neg_of_neg hα hγ₁
    refine ⟨M ^ c, γ₂ * c, by simpa using Real.rpow_le_rpow zero_le_one hM hc.le,
      mul_neg_of_neg_of_pos hγ₂ hc, fun k n hnk ↦ ?_⟩
    simpa [c, mul_div_cancel₀ _ hγ₁.ne] using hresc c hc k n hnk
  · set c : ℝ := α' / γ₂
    have hc : 0 < c := div_pos_of_neg_of_neg hα' hγ₂
    refine ⟨M ^ c, γ₁ * c, by simpa using Real.rpow_le_rpow zero_le_one hM hc.le,
      mul_neg_of_neg_of_pos hγ₁ hc, fun k n hnk ↦ ?_⟩
    simpa [c, mul_div_cancel₀ _ hγ₂.ne] using hresc c hc k n hnk

private lemma one_le_norm_of_isIdempotentElem_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (hne : P ≠ 0) :
    1 ≤ ‖P‖ := by
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hne
  have hsq : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
    calc ‖P‖ = ‖P * P‖ := by rw [hP.eq]
      _ = ‖P.comp P‖ := by rw [ContinuousLinearMap.mul_def]
      _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le P P
  exact le_of_mul_le_mul_right (by simpa using hsq) hpos

private lemma isIdempotentElem_id_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} (hP : IsIdempotentElem P) :
    IsIdempotentElem (ContinuousLinearMap.id ℝ E - P) := by
  change (1 - P) * (1 - P) = 1 - P
  have hp : P * P = P := hP.eq
  simp [sub_mul, mul_sub, hp]

private lemma rpow_pos_le_of_almostFaster_neg {ι : Type*} [Preorder ι] {μ ω : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) (hω : ∀ i, 0 < ω i) {a : ℝ} (ha : 0 < a)
    (hfast : ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ k n : ι, n ≤ k → (ω k / ω n) ^ α ≤ M * (μ k / μ n) ^ α') :
    ∃ M b : ℝ, 1 ≤ M ∧ 0 < b ∧
      (∀ k n : ι, n ≤ k → (μ k / μ n) ^ a ≤ M * (ω k / ω n) ^ b) ∧
      (∀ k n : ι, k ≤ n → (μ k / μ n) ^ (-a) ≤ M * (ω k / ω n) ^ (-b)) := by
  obtain ⟨M, α, hM, hα, hbd⟩ := hfast (-a) (neg_lt_zero.mpr ha)
  refine ⟨M, -α, hM, neg_pos.mpr hα, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · have h0 := hbd k n hnk
    have hm := Real.rpow_pos_of_pos (_root_.div_pos (hμ k) (hμ n)) a
    have hw := Real.rpow_pos_of_pos (_root_.div_pos (hω k) (hω n)) (-α)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 hm.le) hw.le
    have hμ1 : (μ k / μ n) ^ a * (μ k / μ n) ^ (-a) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hμ k) (hμ n)), add_neg_cancel, Real.rpow_zero]
    have hω1 : (ω k / ω n) ^ α * (ω k / ω n) ^ (-α) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hω k) (hω n)), add_neg_cancel, Real.rpow_zero]
    calc (μ k / μ n) ^ a
        = ((μ k / μ n) ^ a * (ω k / ω n) ^ α) * (ω k / ω n) ^ (-α) := by
            rw [mul_assoc, hω1, mul_one]
      _ ≤ ((μ k / μ n) ^ a * (M * (μ k / μ n) ^ (-a))) * (ω k / ω n) ^ (-α) := hmul
      _ = M * ((μ k / μ n) ^ a * (μ k / μ n) ^ (-a)) * (ω k / ω n) ^ (-α) := by ring
      _ = M * (ω k / ω n) ^ (-α) := by rw [hμ1, mul_one]
  · rw [rpow_neg_symm_Ord (hμ k) (hμ n), neg_neg, rpow_neg_symm_Ord (hω k) (hω n), neg_neg]
    have h0 := hbd n k hkn
    have hm := Real.rpow_pos_of_pos (_root_.div_pos (hμ n) (hμ k)) a
    have hw := Real.rpow_pos_of_pos (_root_.div_pos (hω n) (hω k)) (-α)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h0 hm.le) hw.le
    have hμ1 : (μ n / μ k) ^ a * (μ n / μ k) ^ (-a) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hμ n) (hμ k)), add_neg_cancel, Real.rpow_zero]
    have hω1 : (ω n / ω k) ^ α * (ω n / ω k) ^ (-α) = 1 := by
      rw [← Real.rpow_add (_root_.div_pos (hω n) (hω k)), add_neg_cancel, Real.rpow_zero]
    calc (μ n / μ k) ^ a
        = ((μ n / μ k) ^ a * (ω n / ω k) ^ α) * (ω n / ω k) ^ (-α) := by
            rw [mul_assoc, hω1, mul_one]
      _ ≤ ((μ n / μ k) ^ a * (M * (μ n / μ k) ^ (-a))) * (ω n / ω k) ^ (-α) := hmul
      _ = M * ((μ n / μ k) ^ a * (μ n / μ k) ^ (-a)) * (ω n / ω k) ^ (-α) := by ring
      _ = M * (ω n / ω k) ^ (-α) := by rw [hμ1, mul_one]

end SharedHelpers

/-! ### 2. Transfer and `≈`-invariance of dichotomy and bounded growth -/

section EquivTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Downward transfer of discrete `μ`-dichotomy along `ω ⋖ μ`, preserving the invariant
projector `P`. -/
theorem HasDiscreteZMuDichotomyWith.of_almostSlower {Φ : ℤ → ℤ → E →L[ℝ] E}
    {P : ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ} {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ P μ K α β)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (has : IsDiscreteAlmostSlower ω μ) :
    ∃ K' α' β' : ℝ, HasDiscreteZMuDichotomyWith Φ P ω K' α' β' := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := has α hα
  obtain ⟨M₂, β', hM₂, hβ', hbd₂⟩ := (isDiscreteAlmostSlower_iff_pos hω hμ).mp has β hβ
  set M : ℝ := max M₁ M₂
  refine ⟨K * M, α', β', hasDiscreteZMuDichotomyWith_iff.mpr
    ⟨one_le_mul_of_one_le_of_one_le hK (hM₁.trans (le_max_left _ _)),
      hα', hβ', hidem, hcomm, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩⟩
  · calc ‖(Φ k n).comp (P n)‖
        ≤ K * (μ k / μ n) ^ α := hfwd k n hnk
      _ ≤ K * (M₁ * (ω k / ω n) ^ α') := mul_le_mul_of_nonneg_left (hbd₁ k n hnk) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ α') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (hω.div_pos k n).le _)) (by linarith)
      _ = (K * M) * (ω k / ω n) ^ α' := by ring
  · calc ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
        ≤ K * (μ k / μ n) ^ β := hbwd k n hkn
      _ ≤ K * (M₂ * (ω k / ω n) ^ β') := mul_le_mul_of_nonneg_left (hbd₂ k n hkn) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ β') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (hω.div_pos k n).le _)) (by linarith)
      _ = (K * M) * (ω k / ω n) ^ β' := by ring

/-- Downward transfer of discrete `μ`-dichotomy along `ω ⋘ μ`. -/
theorem hasDiscreteZMuDichotomy_of_tripleLE {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hle : IsDiscreteTripleLE ω μ) (hd : HasDiscreteZMuDichotomy Φ μ) :
    HasDiscreteZMuDichotomy Φ ω := by
  obtain ⟨P, _, _, _, hdP⟩ := hasDiscreteZMuDichotomy_iff.mp hd
  obtain ⟨K', α', β', hd'⟩ := HasDiscreteZMuDichotomyWith.of_almostSlower hdP hμ hω hle.1
  exact hasDiscreteZMuDichotomy_iff.mpr ⟨P, K', α', β', hd'⟩

/-- Upward transfer of discrete `μ`-bounded growth along `μ ⋖ ω`. -/
theorem HasDiscreteZMuGrowthWith.of_almostSlower {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    {K a : ℝ} (hg : HasDiscreteZMuGrowthWith Φ μ K a)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (has : IsDiscreteAlmostSlower μ ω) :
    ∃ K' a' : ℝ, HasDiscreteZMuGrowthWith Φ ω K' a' := by
  have hK : 1 ≤ K := hg.1
  set a₁ : ℝ := max 1 a
  have ha₁ : 0 < a₁ := by positivity
  have hg₁ := hg.mono hμ le_rfl (le_max_right 1 a)
  obtain ⟨M, b, hM, hb, hfwd, hbwd⟩ := rpow_pos_le_of_almostFaster_neg hμ.pos hω.pos ha₁
    ((isDiscreteAlmostSlower_iff_almostFaster hω.pos hμ.pos).mp has)
  refine ⟨K * M, b, one_le_mul_of_one_le_of_one_le hK hM, hb.le, fun k n ↦ ?_⟩
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · have hsign : Real.sign (k - n : ℝ) = -1 := Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hkn))
    rw [hsign, neg_one_mul]
    calc ‖Φ k n‖ ≤ K * (μ k / μ n) ^ (-a₁) := hg₁.bound_of_ge hμ hkn.le
      _ ≤ K * (M * (ω k / ω n) ^ (-b)) := mul_le_mul_of_nonneg_left (hbwd k n hkn.le) (by linarith)
      _ = (K * M) * (ω k / ω n) ^ (-b) := by ring
  · have h0 := hg₁.2.2 k k
    simp only [sub_self, Real.sign_zero, zero_mul, Real.rpow_zero, mul_one] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_right (by linarith) hM)
  · have hsign : Real.sign (k - n : ℝ) = 1 := Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hnk))
    rw [hsign, one_mul]
    calc ‖Φ k n‖ ≤ K * (μ k / μ n) ^ a₁ := hg₁.bound_of_le hμ hnk.le
      _ ≤ K * (M * (ω k / ω n) ^ b) := mul_le_mul_of_nonneg_left (hfwd k n hnk.le) (by linarith)
      _ = (K * M) * (ω k / ω n) ^ b := by ring

/-- Upward transfer of discrete `μ`-bounded growth along `μ ⋘ ω`. -/
theorem hasDiscreteZMuGrowth_of_tripleLE {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hle : IsDiscreteTripleLE μ ω) (hg : HasDiscreteZMuGrowth Φ μ) :
    HasDiscreteZMuGrowth Φ ω := by
  obtain ⟨_, _, hg₀⟩ := hasDiscreteZMuGrowth_iff.mp hg
  obtain ⟨K', a', hg'⟩ := HasDiscreteZMuGrowthWith.of_almostSlower hg₀ hμ hω hle.1
  exact hasDiscreteZMuGrowth_iff.mpr ⟨K', a', hg'⟩

/-- Downward transfer of continuous uniform `μ`-dichotomy along `ω ⋖ μ`, preserving `P`. -/
theorem HasContUniformZMuDichotomyWith.of_almostSlower {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ} {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ P μ K α β)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (has : IsContAlmostSlower ω μ) :
    ∃ K' α' β' : ℝ, HasContUniformZMuDichotomyWith Φ P ω K' α' β' := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := has α hα
  obtain ⟨M₂, β', hM₂, hβ', hbd₂⟩ := (isContAlmostSlower_iff_pos hω hμ).mp has β hβ
  set M : ℝ := max M₁ M₂
  refine ⟨K * M, α', β', hasContUniformZMuDichotomyWith_iff.mpr
    ⟨one_le_mul_of_one_le_of_one_le hK (hM₁.trans (le_max_left _ _)),
      hα', hβ', hidem, hcomm, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩⟩
  · calc ‖(Φ t s).comp (P s)‖
        ≤ K * (μ t / μ s) ^ α := hfwd t s hst
      _ ≤ K * (M₁ * (ω t / ω s) ^ α') := mul_le_mul_of_nonneg_left (hbd₁ t s hst) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ α') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (hω.div_pos t s).le _)) (by linarith)
      _ = (K * M) * (ω t / ω s) ^ α' := by ring
  · calc ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
        ≤ K * (μ t / μ s) ^ β := hbwd t s hts
      _ ≤ K * (M₂ * (ω t / ω s) ^ β') := mul_le_mul_of_nonneg_left (hbd₂ t s hts) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ β') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (hω.div_pos t s).le _)) (by linarith)
      _ = (K * M) * (ω t / ω s) ^ β' := by ring

/-- Downward transfer of continuous uniform `μ`-dichotomy along `ω ⋘ μ`. -/
theorem hasContUniformZMuDichotomy_of_tripleLE {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hle : IsContTripleLE ω μ) (hd : HasContUniformZMuDichotomy Φ μ) :
    HasContUniformZMuDichotomy Φ ω := by
  obtain ⟨P, _, _, _, hdP⟩ := hasContUniformZMuDichotomy_iff.mp hd
  obtain ⟨K', α', β', hd'⟩ := HasContUniformZMuDichotomyWith.of_almostSlower hdP hμ hω hle.1
  exact hasContUniformZMuDichotomy_iff.mpr ⟨P, K', α', β', hd'⟩

/-- Upward transfer of continuous uniform `μ`-bounded growth along `μ ⋖ ω`. -/
theorem HasContUniformMuGrowthWith.of_almostSlower {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    {K a : ℝ} (hg : HasContUniformMuGrowthWith Φ μ K a)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (has : IsContAlmostSlower μ ω) :
    ∃ K' a' : ℝ, HasContUniformMuGrowthWith Φ ω K' a' := by
  have hK : 1 ≤ K := hg.1
  set a₁ : ℝ := max 1 a
  have ha₁ : 0 < a₁ := by positivity
  have hg₁ := hg.mono hμ le_rfl (le_max_right 1 a)
  obtain ⟨M, b, hM, hb, hfwd, hbwd⟩ := rpow_pos_le_of_almostFaster_neg hμ.pos hω.pos ha₁
    ((isContAlmostSlower_iff_almostFaster hω.pos hμ.pos).mp has)
  refine ⟨K * M, b, one_le_mul_of_one_le_of_one_le hK hM, hb.le, fun t s ↦ ?_⟩
  rw [growthRatioPower_def]
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [Real.sign_of_neg (sub_neg.mpr hts), neg_one_mul]
    calc ‖Φ t s‖ ≤ K * (μ t / μ s) ^ (-a₁) := hg₁.bound_of_ge hμ hts.le
      _ ≤ K * (M * (ω t / ω s) ^ (-b)) := mul_le_mul_of_nonneg_left (hbwd t s hts.le) (by linarith)
      _ = (K * M) * (ω t / ω s) ^ (-b) := by ring
  · have h0 := hg₁.2.2 t t
    simp only [growthRatioPower_self, mul_one, sub_self, Real.sign_zero, zero_mul,
      Real.rpow_zero] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_right (by linarith) hM)
  · rw [Real.sign_of_pos (sub_pos.mpr hst), one_mul]
    calc ‖Φ t s‖ ≤ K * (μ t / μ s) ^ a₁ := hg₁.bound_of_le hμ hst.le
      _ ≤ K * (M * (ω t / ω s) ^ b) := mul_le_mul_of_nonneg_left (hfwd t s hst.le) (by linarith)
      _ = (K * M) * (ω t / ω s) ^ b := by ring

/-- Upward transfer of continuous uniform `μ`-bounded growth along `μ ⋘ ω`. -/
theorem hasContUniformMuGrowth_of_tripleLE {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hle : IsContTripleLE μ ω) (hg : HasContUniformMuGrowth Φ μ) :
    HasContUniformMuGrowth Φ ω := by
  obtain ⟨_, _, hg₀⟩ := hasContUniformMuGrowth_iff.mp hg
  obtain ⟨K', a', hg'⟩ := HasContUniformMuGrowthWith.of_almostSlower hg₀ hμ hω hle.1
  exact hasContUniformMuGrowth_iff.mpr ⟨K', a', hg'⟩

/-- Discrete `μ`-dichotomy is invariant under equivalence `μ ≈ ω`. -/
theorem hasDiscreteZMuDichotomy_iff_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) :
    HasDiscreteZMuDichotomy Φ μ ↔ HasDiscreteZMuDichotomy Φ ω :=
  ⟨hasDiscreteZMuDichotomy_of_tripleLE hμ hω
    (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mp heq).2,
   hasDiscreteZMuDichotomy_of_tripleLE hω hμ
    (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mp heq).1⟩

/-- Discrete `μ`-bounded growth is invariant under equivalence `μ ≈ ω`. -/
theorem hasDiscreteZMuGrowth_iff_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) :
    HasDiscreteZMuGrowth Φ μ ↔ HasDiscreteZMuGrowth Φ ω :=
  ⟨hasDiscreteZMuGrowth_of_tripleLE hμ hω
    (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mp heq).1,
   hasDiscreteZMuGrowth_of_tripleLE hω hμ
    (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mp heq).2⟩

private theorem hasDiscreteZStrongMuDichotomy_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) (hs : HasDiscreteZStrongMuDichotomy Φ μ) :
    HasDiscreteZStrongMuDichotomy Φ ω := by
  rcases hs with ⟨P, K, α, β, a, hK, hα, hβ, ha, hidem, hcomm, hfwdP, hbwdQ, hbwdP, hfwdQ⟩
  set a₁ : ℝ := max 1 a
  have ha₁ : 0 < a₁ := by positivity
  have hle_a₁ : a ≤ a₁ := le_max_right 1 a
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := heq.2.1 α hα
  obtain ⟨M₂, β', hM₂, hβ', hbd₂⟩ := (isDiscreteAlmostSlower_iff_pos hω hμ).mp heq.2.1 β hβ
  obtain ⟨M₃, a', hM₃, ha', hbd_fwd, hbd_bwd⟩ := rpow_pos_le_of_almostFaster_neg hμ.pos hω.pos ha₁
    ((isDiscreteAlmostSlower_iff_almostFaster hω.pos hμ.pos).mp heq.1)
  set M : ℝ := max M₁ (max M₂ M₃)
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hM₂_le : M₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃_le : M₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, K * M, α', β', a', one_le_mul_of_one_le_of_one_le hK (hM₁.trans hM₁_le),
    hα', hβ', ha'.le, hidem, hcomm, ?_, ?_, ?_, ?_⟩
  · intro k n hnk
    calc ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ α := hfwdP k n hnk
      _ ≤ K * (M₁ * (ω k / ω n) ^ α') := mul_le_mul_of_nonneg_left (hbd₁ k n hnk) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ α') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₁_le (Real.rpow_nonneg (hω.div_pos k n).le _))
          (by linarith)
      _ = (K * M) * (ω k / ω n) ^ α' := by ring
  · intro k n hkn
    calc ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
          ≤ K * (μ k / μ n) ^ β := hbwdQ k n hkn
      _ ≤ K * (M₂ * (ω k / ω n) ^ β') := mul_le_mul_of_nonneg_left (hbd₂ k n hkn) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ β') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₂_le (Real.rpow_nonneg (hω.div_pos k n).le _))
          (by linarith)
      _ = (K * M) * (ω k / ω n) ^ β' := by ring
  · intro k n hkn
    have hμ_ge : (μ k / μ n) ^ (-a) ≤ (μ k / μ n) ^ (-a₁) :=
      Real.rpow_le_rpow_of_exponent_ge (hμ.div_pos k n) (hμ.div_le_one hkn) (neg_le_neg hle_a₁)
    calc ‖(Φ k n).comp (P n)‖ ≤ K * (μ k / μ n) ^ (-a) := hbwdP k n hkn
      _ ≤ K * (μ k / μ n) ^ (-a₁) := mul_le_mul_of_nonneg_left hμ_ge (by linarith)
      _ ≤ K * (M₃ * (ω k / ω n) ^ (-a')) :=
          mul_le_mul_of_nonneg_left (hbd_bwd k n hkn) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ (-a')) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₃_le (Real.rpow_nonneg (hω.div_pos k n).le _))
          (by linarith)
      _ = (K * M) * (ω k / ω n) ^ (-a') := by ring
  · intro k n hnk
    have hμ_le : (μ k / μ n) ^ a ≤ (μ k / μ n) ^ a₁ :=
      Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hnk) hle_a₁
    calc ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
          ≤ K * (μ k / μ n) ^ a := hfwdQ k n hnk
      _ ≤ K * (μ k / μ n) ^ a₁ := mul_le_mul_of_nonneg_left hμ_le (by linarith)
      _ ≤ K * (M₃ * (ω k / ω n) ^ a') :=
          mul_le_mul_of_nonneg_left (hbd_fwd k n hnk) (by linarith)
      _ ≤ K * (M * (ω k / ω n) ^ a') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₃_le (Real.rpow_nonneg (hω.div_pos k n).le _))
          (by linarith)
      _ = (K * M) * (ω k / ω n) ^ a' := by ring

/-- Discrete strong `μ`-dichotomy is invariant under equivalence `μ ≈ ω`. -/
theorem hasDiscreteZStrongMuDichotomy_iff_of_equiv {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (heq : IsDiscreteEquiv μ ω) :
    HasDiscreteZStrongMuDichotomy Φ μ ↔ HasDiscreteZStrongMuDichotomy Φ ω :=
  ⟨hasDiscreteZStrongMuDichotomy_of_equiv hμ hω heq,
   hasDiscreteZStrongMuDichotomy_of_equiv hω hμ heq.symm⟩

/-- Continuous uniform `μ`-dichotomy is invariant under equivalence `μ ≈ ω`. -/
theorem hasContUniformZMuDichotomy_iff_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContEquiv μ ω) :
    HasContUniformZMuDichotomy Φ μ ↔ HasContUniformZMuDichotomy Φ ω :=
  ⟨hasContUniformZMuDichotomy_of_tripleLE hμ hω
    (isContEquiv_iff_tripleLE_and_tripleLE.mp heq).2,
   hasContUniformZMuDichotomy_of_tripleLE hω hμ
    (isContEquiv_iff_tripleLE_and_tripleLE.mp heq).1⟩

/-- Continuous uniform `μ`-bounded growth is invariant under equivalence `μ ≈ ω`. -/
theorem hasContUniformMuGrowth_iff_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContEquiv μ ω) :
    HasContUniformMuGrowth Φ μ ↔ HasContUniformMuGrowth Φ ω :=
  ⟨hasContUniformMuGrowth_of_tripleLE hμ hω
    (isContEquiv_iff_tripleLE_and_tripleLE.mp heq).1,
   hasContUniformMuGrowth_of_tripleLE hω hμ
    (isContEquiv_iff_tripleLE_and_tripleLE.mp heq).2⟩

private theorem hasContUniformStrongMuDichotomy_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (heq : IsContEquiv μ ω) (hs : HasContUniformStrongMuDichotomy Φ μ) :
    HasContUniformStrongMuDichotomy Φ ω := by
  rcases hs with ⟨P, K, α, β, a, hK, hα, hβ, ha, hidem, hcomm, hfwdP, hbwdQ, hbwdP, hfwdQ⟩
  set a₁ : ℝ := max 1 a
  have ha₁ : 0 < a₁ := by positivity
  have hle_a₁ : a ≤ a₁ := le_max_right 1 a
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := heq.2.1 α hα
  obtain ⟨M₂, β', hM₂, hβ', hbd₂⟩ := (isContAlmostSlower_iff_pos hω hμ).mp heq.2.1 β hβ
  obtain ⟨M₃, a', hM₃, ha', hbd_fwd, hbd_bwd⟩ := rpow_pos_le_of_almostFaster_neg hμ.pos hω.pos ha₁
    ((isContAlmostSlower_iff_almostFaster hω.pos hμ.pos).mp heq.1)
  set M : ℝ := max M₁ (max M₂ M₃)
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hM₂_le : M₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃_le : M₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, K * M, α', β', a', one_le_mul_of_one_le_of_one_le hK (hM₁.trans hM₁_le),
    hα', hβ', ha'.le, hidem, hcomm, ?_, ?_, ?_, ?_⟩
  · intro t s hst
    calc ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α := hfwdP t s hst
      _ ≤ K * (M₁ * (ω t / ω s) ^ α') := mul_le_mul_of_nonneg_left (hbd₁ t s hst) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ α') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₁_le (Real.rpow_nonneg (hω.div_pos t s).le _))
          (by linarith)
      _ = (K * M) * (ω t / ω s) ^ α' := by ring
  · intro t s hts
    calc ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
          ≤ K * (μ t / μ s) ^ β := hbwdQ t s hts
      _ ≤ K * (M₂ * (ω t / ω s) ^ β') := mul_le_mul_of_nonneg_left (hbd₂ t s hts) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ β') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₂_le (Real.rpow_nonneg (hω.div_pos t s).le _))
          (by linarith)
      _ = (K * M) * (ω t / ω s) ^ β' := by ring
  · intro t s hts
    have hμ_ge : (μ t / μ s) ^ (-a) ≤ (μ t / μ s) ^ (-a₁) :=
      Real.rpow_le_rpow_of_exponent_ge (hμ.div_pos t s) (hμ.div_le_one hts) (neg_le_neg hle_a₁)
    calc ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ (-a) := hbwdP t s hts
      _ ≤ K * (μ t / μ s) ^ (-a₁) := mul_le_mul_of_nonneg_left hμ_ge (by linarith)
      _ ≤ K * (M₃ * (ω t / ω s) ^ (-a')) :=
          mul_le_mul_of_nonneg_left (hbd_bwd t s hts) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ (-a')) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₃_le (Real.rpow_nonneg (hω.div_pos t s).le _))
          (by linarith)
      _ = (K * M) * (ω t / ω s) ^ (-a') := by ring
  · intro t s hst
    have hμ_le : (μ t / μ s) ^ a ≤ (μ t / μ s) ^ a₁ :=
      Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hst) hle_a₁
    calc ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
          ≤ K * (μ t / μ s) ^ a := hfwdQ t s hst
      _ ≤ K * (μ t / μ s) ^ a₁ := mul_le_mul_of_nonneg_left hμ_le (by linarith)
      _ ≤ K * (M₃ * (ω t / ω s) ^ a') :=
          mul_le_mul_of_nonneg_left (hbd_fwd t s hst) (by linarith)
      _ ≤ K * (M * (ω t / ω s) ^ a') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM₃_le (Real.rpow_nonneg (hω.div_pos t s).le _))
          (by linarith)
      _ = (K * M) * (ω t / ω s) ^ a' := by ring

/-- Continuous uniform strong `μ`-dichotomy is invariant under equivalence `μ ≈ ω`. -/
theorem hasContUniformStrongMuDichotomy_iff_of_equiv {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) (heq : IsContEquiv μ ω) :
    HasContUniformStrongMuDichotomy Φ μ ↔ HasContUniformStrongMuDichotomy Φ ω :=
  ⟨hasContUniformStrongMuDichotomy_of_equiv hμ hω heq,
   hasContUniformStrongMuDichotomy_of_equiv hω hμ heq.symm⟩

end EquivTransfer

/-! ### 3. Converse duality (`μ`-dichotomy + `ω`-bounded growth implies `μ ⋘ ω`) -/

section ConverseDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Converse duality (discrete time): if `Φ` admits `μ`-dichotomy and `ω`-bounded growth on a
nontrivial space, then `μ ⋘ ω` (`IsDiscreteTripleLE μ ω`). -/
theorem isDiscreteTripleLE_of_dichotomy_of_growth [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hd : HasDiscreteZMuDichotomy Φ μ) (hg : HasDiscreteZMuGrowth Φ ω) :
    IsDiscreteTripleLE μ ω := by
  rcases hd with ⟨P, K₁, α₁, β₁, hK₁, hα₁, hβ₁, hidem, hcomm, hfwd, hbwd⟩
  rcases hg with ⟨K₂, a₂, hg₀⟩
  set a : ℝ := max 1 a₂
  have ha : 0 < a := by positivity
  have hg₁ := hg₀.mono hω le_rfl (le_max_right 1 a₂)
  have hK₁₂ : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hg₁.1
  have hbound : ∃ M γ₁ γ₂ : ℝ, 1 ≤ M ∧ γ₁ < 0 ∧ γ₂ < 0 ∧
      ∀ k n : ℤ, n ≤ k → (ω k / ω n) ^ γ₁ ≤ M * (μ k / μ n) ^ γ₂ := by
    by_cases hP0 : P 0 = 0
    · have hQ0 : ContinuousLinearMap.id ℝ E - P 0 ≠ 0 := by
        intro hQ
        rw [hP0, sub_zero] at hQ
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        exact hv (by simpa using DFunLike.congr_fun hQ v)
      have hQk : ∀ k : ℤ, ContinuousLinearMap.id ℝ E - P k ≠ 0 := fun k hk ↦ by
        apply hQ0
        have h1 : (ContinuousLinearMap.id ℝ E - P k).comp (Φ k 0) =
            (Φ k 0).comp (ContinuousLinearMap.id ℝ E - P 0) := by
          simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hcomm k 0]
        rw [hk, ContinuousLinearMap.zero_comp] at h1
        have h2 := congrArg (fun T : E →L[ℝ] E ↦ (Φ 0 k).comp T) h1.symm
        simpa only [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm 0 k,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_zero] using h2
      refine ⟨K₁ * K₂, -a, -β₁, hK₁₂, neg_lt_zero.mpr ha, neg_lt_zero.mpr hβ₁, fun k n hnk ↦ ?_⟩
      have hQ_norm : 1 ≤ ‖ContinuousLinearMap.id ℝ E - P k‖ :=
        one_le_norm_of_isIdempotentElem_ne_zero (isIdempotentElem_id_sub (hidem k)) (hQk k)
      have hfac : ContinuousLinearMap.id ℝ E - P k =
          (Φ k n).comp ((Φ n k).comp (ContinuousLinearMap.id ℝ E - P k)) := by
        rw [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm k n, ContinuousLinearMap.id_comp]
      have h1 : 1 ≤ (K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ (-β₁)) := by
        have hnb := hbwd n k hnk
        rw [rpow_neg_symm_Ord (hμ.pos n) (hμ.pos k)] at hnb
        have hmul := mul_le_mul (hg₁.bound_of_le hω hnk) hnb (norm_nonneg _)
          (mul_nonneg (by linarith [hg₁.1]) (Real.rpow_nonneg (hω.div_pos k n).le _))
        calc 1 ≤ ‖ContinuousLinearMap.id ℝ E - P k‖ := hQ_norm
          _ = ‖(Φ k n).comp ((Φ n k).comp (ContinuousLinearMap.id ℝ E - P k))‖ := by
              congr 1
          _ ≤ ‖Φ k n‖ * ‖(Φ n k).comp (ContinuousLinearMap.id ℝ E - P k)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ (-β₁)) := hmul
      have hω_nn : 0 ≤ (ω k / ω n) ^ (-a) := Real.rpow_nonneg (hω.div_pos k n).le (-a)
      have hω1 : (ω k / ω n) ^ (-a) * (ω k / ω n) ^ a = 1 := by
        rw [← Real.rpow_add (hω.div_pos k n), neg_add_cancel, Real.rpow_zero]
      calc (ω k / ω n) ^ (-a)
          = (ω k / ω n) ^ (-a) * 1 := (mul_one _).symm
        _ ≤ (ω k / ω n) ^ (-a) * ((K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ (-β₁))) :=
            mul_le_mul_of_nonneg_left h1 hω_nn
        _ = (K₁ * K₂) * ((ω k / ω n) ^ (-a) * (ω k / ω n) ^ a) * (μ k / μ n) ^ (-β₁) := by ring
        _ = (K₁ * K₂) * (μ k / μ n) ^ (-β₁) := by rw [hω1, mul_one]
    · have hPn : ∀ n : ℤ, P n ≠ 0 := fun n hn ↦ by
        apply hP0
        have h1 := hcomm n 0
        rw [hn, ContinuousLinearMap.zero_comp] at h1
        have h2 := congrArg (fun T : E →L[ℝ] E ↦ (Φ 0 n).comp T) h1.symm
        simpa only [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm 0 n,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_zero] using h2
      refine ⟨K₁ * K₂, -a, α₁, hK₁₂, neg_lt_zero.mpr ha, hα₁, fun k n hnk ↦ ?_⟩
      have hP_norm : 1 ≤ ‖P n‖ := one_le_norm_of_isIdempotentElem_ne_zero (hidem n) (hPn n)
      have hfac : P n = (Φ n k).comp ((Φ k n).comp (P n)) := by
        rw [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm n k, ContinuousLinearMap.id_comp]
      have h1 : 1 ≤ (K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ α₁) := by
        have hng := hg₁.bound_of_ge hω hnk
        rw [rpow_neg_symm_Ord (hω.pos n) (hω.pos k), neg_neg] at hng
        have hmul := mul_le_mul hng (hfwd k n hnk) (norm_nonneg _)
          (mul_nonneg (by linarith [hg₁.1]) (Real.rpow_nonneg (hω.div_pos k n).le _))
        calc 1 ≤ ‖P n‖ := hP_norm
          _ = ‖(Φ n k).comp ((Φ k n).comp (P n))‖ := by congr 1
          _ ≤ ‖Φ n k‖ * ‖(Φ k n).comp (P n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ α₁) := hmul
      have hω_nn : 0 ≤ (ω k / ω n) ^ (-a) := Real.rpow_nonneg (hω.div_pos k n).le (-a)
      have hω1 : (ω k / ω n) ^ (-a) * (ω k / ω n) ^ a = 1 := by
        rw [← Real.rpow_add (hω.div_pos k n), neg_add_cancel, Real.rpow_zero]
      calc (ω k / ω n) ^ (-a)
          = (ω k / ω n) ^ (-a) * 1 := (mul_one _).symm
        _ ≤ (ω k / ω n) ^ (-a) * ((K₂ * (ω k / ω n) ^ a) * (K₁ * (μ k / μ n) ^ α₁)) :=
            mul_le_mul_of_nonneg_left h1 hω_nn
        _ = (K₁ * K₂) * ((ω k / ω n) ^ (-a) * (ω k / ω n) ^ a) * (μ k / μ n) ^ α₁ := by ring
        _ = (K₁ * K₂) * (μ k / μ n) ^ α₁ := by rw [hω1, mul_one]
  obtain ⟨M, γ₁, γ₂, hM, hγ₁, hγ₂, hbd⟩ := hbound
  exact rpow_le_rescale_both hω.pos hμ.pos hM hγ₁ hγ₂ hbd

/-- Uniqueness up to `≈` (discrete time): any two growth rates admitting strong `μ`-dichotomy
for an invertible discrete evolution family on a nontrivial space are strongly equivalent
(`μ ≈ ω`). -/
theorem isDiscreteEquiv_of_strongDichotomy [Nontrivial E]
    {Φ : ℤ → ℤ → E →L[ℝ] E} (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hsμ : HasDiscreteZStrongMuDichotomy Φ μ) (hsω : HasDiscreteZStrongMuDichotomy Φ ω) :
    IsDiscreteEquiv μ ω := by
  obtain ⟨hdμ, hgμ⟩ := (hasDiscreteZStrongMuDichotomy_iff_evol hΦ hμ).mp hsμ
  obtain ⟨hdω, hgω⟩ := (hasDiscreteZStrongMuDichotomy_iff_evol hΦ hω).mp hsω
  exact isDiscreteEquiv_iff_tripleLE_and_tripleLE.mpr
    ⟨isDiscreteTripleLE_of_dichotomy_of_growth hΦ hμ hω hdμ hgω,
     isDiscreteTripleLE_of_dichotomy_of_growth hΦ hω hμ hdω hgμ⟩

/-- Converse duality (continuous time): if `Φ` admits uniform `μ`-dichotomy and uniform `ω`-bounded
growth on a nontrivial space, then `μ ⋘ ω` (`IsContTripleLE μ ω`). -/
theorem isContTripleLE_of_dichotomy_of_growth [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hd : HasContUniformZMuDichotomy Φ μ) (hg : HasContUniformMuGrowth Φ ω) :
    IsContTripleLE μ ω := by
  rcases hd with ⟨P, K₁, α₁, β₁, hK₁, hα₁, hβ₁, hidem, hcomm, hfwd, hbwd⟩
  rcases hg with ⟨K₂, a₂, hg₀⟩
  set a : ℝ := max 1 a₂
  have ha : 0 < a := by positivity
  have hg₁ := hg₀.mono hω le_rfl (le_max_right 1 a₂)
  have hK₁₂ : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hg₁.1
  have hbound : ∃ M γ₁ γ₂ : ℝ, 1 ≤ M ∧ γ₁ < 0 ∧ γ₂ < 0 ∧
      ∀ t s : ℝ, s ≤ t → (ω t / ω s) ^ γ₁ ≤ M * (μ t / μ s) ^ γ₂ := by
    by_cases hP0 : P 0 = 0
    · have hQ0 : ContinuousLinearMap.id ℝ E - P 0 ≠ 0 := by
        intro hQ
        rw [hP0, sub_zero] at hQ
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        exact hv (by simpa using DFunLike.congr_fun hQ v)
      have hQt : ∀ t : ℝ, ContinuousLinearMap.id ℝ E - P t ≠ 0 := fun t ht ↦ by
        apply hQ0
        have h1 : (ContinuousLinearMap.id ℝ E - P t).comp (Φ t 0) =
            (Φ t 0).comp (ContinuousLinearMap.id ℝ E - P 0) := by
          simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hcomm t 0]
        rw [ht, ContinuousLinearMap.zero_comp] at h1
        have h2 := congrArg (fun T : E →L[ℝ] E ↦ (Φ 0 t).comp T) h1.symm
        simpa only [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm 0 t,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_zero] using h2
      refine ⟨K₁ * K₂, -a, -β₁, hK₁₂, neg_lt_zero.mpr ha, neg_lt_zero.mpr hβ₁, fun t s hst ↦ ?_⟩
      have hQ_norm : 1 ≤ ‖ContinuousLinearMap.id ℝ E - P t‖ :=
        one_le_norm_of_isIdempotentElem_ne_zero (isIdempotentElem_id_sub (hidem t)) (hQt t)
      have hfac : ContinuousLinearMap.id ℝ E - P t =
          (Φ t s).comp ((Φ s t).comp (ContinuousLinearMap.id ℝ E - P t)) := by
        rw [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm t s, ContinuousLinearMap.id_comp]
      have h1 : 1 ≤ (K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ (-β₁)) := by
        have hnb := hbwd s t hst
        rw [rpow_neg_symm_Ord (hμ.pos s) (hμ.pos t)] at hnb
        have hmul := mul_le_mul (hg₁.bound_of_le hω hst) hnb (norm_nonneg _)
          (mul_nonneg (by linarith [hg₁.1]) (Real.rpow_nonneg (hω.div_pos t s).le _))
        calc 1 ≤ ‖ContinuousLinearMap.id ℝ E - P t‖ := hQ_norm
          _ = ‖(Φ t s).comp ((Φ s t).comp (ContinuousLinearMap.id ℝ E - P t))‖ := by
              congr 1
          _ ≤ ‖Φ t s‖ * ‖(Φ s t).comp (ContinuousLinearMap.id ℝ E - P t)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ (-β₁)) := hmul
      have hω_nn : 0 ≤ (ω t / ω s) ^ (-a) := Real.rpow_nonneg (hω.div_pos t s).le (-a)
      have hω1 : (ω t / ω s) ^ (-a) * (ω t / ω s) ^ a = 1 := by
        rw [← Real.rpow_add (hω.div_pos t s), neg_add_cancel, Real.rpow_zero]
      calc (ω t / ω s) ^ (-a)
          = (ω t / ω s) ^ (-a) * 1 := (mul_one _).symm
        _ ≤ (ω t / ω s) ^ (-a) * ((K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ (-β₁))) :=
            mul_le_mul_of_nonneg_left h1 hω_nn
        _ = (K₁ * K₂) * ((ω t / ω s) ^ (-a) * (ω t / ω s) ^ a) * (μ t / μ s) ^ (-β₁) := by ring
        _ = (K₁ * K₂) * (μ t / μ s) ^ (-β₁) := by rw [hω1, mul_one]
    · have hPs : ∀ s : ℝ, P s ≠ 0 := fun s hs ↦ by
        apply hP0
        have h1 := hcomm s 0
        rw [hs, ContinuousLinearMap.zero_comp] at h1
        have h2 := congrArg (fun T : E →L[ℝ] E ↦ (Φ 0 s).comp T) h1.symm
        simpa only [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm 0 s,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_zero] using h2
      refine ⟨K₁ * K₂, -a, α₁, hK₁₂, neg_lt_zero.mpr ha, hα₁, fun t s hst ↦ ?_⟩
      have hP_norm : 1 ≤ ‖P s‖ := one_le_norm_of_isIdempotentElem_ne_zero (hidem s) (hPs s)
      have hfac : P s = (Φ s t).comp ((Φ t s).comp (P s)) := by
        rw [← ContinuousLinearMap.comp_assoc, hΦ.comp_symm s t, ContinuousLinearMap.id_comp]
      have h1 : 1 ≤ (K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ α₁) := by
        have hng := hg₁.bound_of_ge hω hst
        rw [rpow_neg_symm_Ord (hω.pos s) (hω.pos t), neg_neg] at hng
        have hmul := mul_le_mul hng (hfwd t s hst) (norm_nonneg _)
          (mul_nonneg (by linarith [hg₁.1]) (Real.rpow_nonneg (hω.div_pos t s).le _))
        calc 1 ≤ ‖P s‖ := hP_norm
          _ = ‖(Φ s t).comp ((Φ t s).comp (P s))‖ := by congr 1
          _ ≤ ‖Φ s t‖ * ‖(Φ t s).comp (P s)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ α₁) := hmul
      have hω_nn : 0 ≤ (ω t / ω s) ^ (-a) := Real.rpow_nonneg (hω.div_pos t s).le (-a)
      have hω1 : (ω t / ω s) ^ (-a) * (ω t / ω s) ^ a = 1 := by
        rw [← Real.rpow_add (hω.div_pos t s), neg_add_cancel, Real.rpow_zero]
      calc (ω t / ω s) ^ (-a)
          = (ω t / ω s) ^ (-a) * 1 := (mul_one _).symm
        _ ≤ (ω t / ω s) ^ (-a) * ((K₂ * (ω t / ω s) ^ a) * (K₁ * (μ t / μ s) ^ α₁)) :=
            mul_le_mul_of_nonneg_left h1 hω_nn
        _ = (K₁ * K₂) * ((ω t / ω s) ^ (-a) * (ω t / ω s) ^ a) * (μ t / μ s) ^ α₁ := by ring
        _ = (K₁ * K₂) * (μ t / μ s) ^ α₁ := by rw [hω1, mul_one]
  obtain ⟨M, γ₁, γ₂, hM, hγ₁, hγ₂, hbd⟩ := hbound
  exact rpow_le_rescale_both hω.pos hμ.pos hM hγ₁ hγ₂ hbd

/-- Uniqueness up to `≈` (continuous time): any two growth rates admitting uniform strong
`μ`-dichotomy for an invertible whole-line evolution family on a nontrivial space satisfy
`μ ≈ ω`. -/
theorem isContEquiv_of_strongDichotomy [Nontrivial E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hsμ : HasContUniformStrongMuDichotomy Φ μ) (hsω : HasContUniformStrongMuDichotomy Φ ω) :
    IsContEquiv μ ω := by
  obtain ⟨hdμ, hgμ⟩ := (hasContUniformStrongMuDichotomy_iff_evol hΦ hμ).mp hsμ
  obtain ⟨hdω, hgω⟩ := (hasContUniformStrongMuDichotomy_iff_evol hΦ hω).mp hsω
  exact isContEquiv_iff_tripleLE_and_tripleLE.mpr
    ⟨isContTripleLE_of_dichotomy_of_growth hΦ hμ hω hdμ hgω,
     isContTripleLE_of_dichotomy_of_growth hΦ hω hμ hdω hgμ⟩

end ConverseDuality

end Papers.arxiv_2507_21940
