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

public import Papers.arxiv_2507_21940.GrowthComparisons
public import Papers.arxiv_2507_21940.ContSpectrum


/-!
# Weak Growth Rate Comparisons and Spectral Inclusion

Discrete and continuous weakly faster/slower growth rate comparison relations ($\mu \succ \omega$
and $\omega \prec \mu$), power-rate separation examples $\omega \prec \omega^\theta$ with
$\omega \not\ll \omega^\theta$, linear-ratio characterizations and monotonicity transfer for
$\mu$-dichotomy and $\mu$-bounded growth, and the half-line and signed-spectrum inclusion theorems
under standard Lean axioms on arbitrary real normed spaces.

## Main declarations

- Weak comparison predicates (`IsDiscreteWeaklyFaster`, `IsDiscreteWeaklySlower`,
  `IsContWeaklyFaster`, `IsContWeaklySlower`), positive-exponent characterizations
  (`isDiscreteWeaklyFaster_iff_pos`, `isContWeaklyFaster_iff_pos`), preorder laws
  (`isDiscreteWeaklyFaster_refl`, `isContWeaklyFaster_refl`, `IsDiscreteWeaklyFaster.trans`,
  `IsContWeaklyFaster.trans`), and implication from strong comparison
  (`IsDiscreteFaster.isDiscreteWeaklyFaster`, `IsContFaster.isContWeaklyFaster`).
- Power-rate separation witnesses (`isTwoSidedDiscreteGrowthRate_rpow`, `isContGrowthRate_rpow`,
  `isDiscreteWeaklyFaster_rpow`, `isContWeaklyFaster_rpow`, `not_isDiscreteFaster_rpow`,
  `not_isContFaster_rpow`).
- Ratio characterizations (`isDiscreteWeaklyFaster_iff_exists_mul_div_le`,
  `isDiscreteWeaklyFaster_iff_exists_ratio_le`, `isDiscreteWeaklyFaster_of_monotone_div`,
  `isContWeaklyFaster_iff_exists_mul_div_le`, `isContWeaklyFaster_iff_exists_ratio_le`,
  `isContWeaklyFaster_of_monotone_div`) and transfer of dichotomy and bounded growth
  (`HasDiscreteZMuDichotomyWith.of_weaklyFaster`, `hasDiscreteZMuDichotomy_of_weaklyFaster`,
  `HasDiscreteZMuGrowthWith.of_weaklyFaster`, `hasDiscreteZMuGrowth_of_weaklyFaster`,
  `HasContUniformZMuDichotomyWith.of_weaklyFaster`, `hasContUniformZMuDichotomy_of_weaklyFaster`,
  `HasContUniformMuGrowthWith.of_weaklyFaster`, `hasContUniformMuGrowth_of_weaklyFaster`).
- Half-line spectral inclusion (`discreteZSpectrum_subset_Iic_neg_of_weaklyFaster`,
  `discreteZSpectrum_subset_Ici_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Iic_neg_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Ici_of_weaklyFaster`).
- Signed spectra (`discreteZSpectrumPos`, `discreteZSpectrumNeg`, `contExtendedSpectrumPos`,
  `contExtendedSpectrumNeg`) and spectral shrinking toward zero
  (`discreteZSpectrumPos_subset_of_weaklyFaster`, `discreteZSpectrumNeg_subset_of_weaklyFaster`,
  `discreteZSpectrum_subset_Icc_of_weaklyFaster`,
  `contExtendedSpectrumPos_subset_of_weaklyFaster`,
  `contExtendedSpectrumNeg_subset_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Icc_of_weaklyFaster`).

## Source correspondence

Corresponds to Section 4 (`manuscript.tex`, lines 796–1070) of `arXiv:2507.21940`
(`manuscript.tex`):

- Def. `\ref{902}` (`manuscript.tex:800-808`): `IsDiscreteWeaklyFaster`,
  `IsDiscreteWeaklySlower`, `IsContWeaklyFaster`, `IsContWeaklySlower`,
  `isDiscreteWeaklyFaster_iff_pos`, `isContWeaklyFaster_iff_pos`,
  `IsDiscreteFaster.isDiscreteWeaklyFaster`, `IsContFaster.isContWeaklyFaster`.
- Ex. `\ref{810}` (`manuscript.tex:810-817`): `isTwoSidedDiscreteGrowthRate_rpow`,
  `isContGrowthRate_rpow`, `isDiscreteWeaklyFaster_rpow`, `isContWeaklyFaster_rpow`,
  `not_isDiscreteFaster_rpow`, `not_isContFaster_rpow`.
- Rem. `\ref{905}` & dichotomy/growth transfer (`manuscript.tex:823-833, 894`):
  `isDiscreteWeaklyFaster_iff_exists_mul_div_le`, `isDiscreteWeaklyFaster_iff_exists_ratio_le`,
  `isDiscreteWeaklyFaster_of_monotone_div`, `isContWeaklyFaster_iff_exists_mul_div_le`,
  `isContWeaklyFaster_iff_exists_ratio_le`, `isContWeaklyFaster_of_monotone_div`,
  `HasDiscreteZMuDichotomyWith.of_weaklyFaster`, `hasDiscreteZMuDichotomy_of_weaklyFaster`,
  `HasDiscreteZMuGrowthWith.of_weaklyFaster`, `hasDiscreteZMuGrowth_of_weaklyFaster`,
  `HasContUniformZMuDichotomyWith.of_weaklyFaster`, `hasContUniformZMuDichotomy_of_weaklyFaster`,
  `HasContUniformMuGrowthWith.of_weaklyFaster`, `hasContUniformMuGrowth_of_weaklyFaster`.
- Thm. `\ref{808}` (`manuscript.tex:870-892`):
  `discreteZSpectrum_subset_Iic_neg_of_weaklyFaster`,
  `discreteZSpectrum_subset_Ici_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Iic_neg_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Ici_of_weaklyFaster`.
- Thm. `\ref{809}` (`manuscript.tex:978-1015`): `discreteZSpectrumPos`, `discreteZSpectrumNeg`,
  `contExtendedSpectrumPos`, `contExtendedSpectrumNeg`,
  `discreteZSpectrumPos_subset_of_weaklyFaster`, `discreteZSpectrumNeg_subset_of_weaklyFaster`,
  `discreteZSpectrum_subset_Icc_of_weaklyFaster`,
  `contExtendedSpectrumPos_subset_of_weaklyFaster`,
  `contExtendedSpectrumNeg_subset_of_weaklyFaster`,
  `contExtendedSpectrum_subset_Icc_of_weaklyFaster`.

## Formalization Notes

- Remark `\ref{905}` (`manuscript.tex:830`) prints the second inequality with $\mu(t)/\omega(s)$ on
  the right-hand side instead of $\mu(t)/\omega(t)$. Formalized here with the repaired inequality
  $m \cdot (\mu(n)/\omega(n)) \le \mu(k)/\omega(k)$ (`isDiscreteWeaklyFaster_iff_exists_ratio_le`,
  `isContWeaklyFaster_iff_exists_ratio_le`); see `not_isDiscreteWeaklyFaster_of_printed_ratio_le`
  for a counterexample on genuine growth rates showing the printed inequality fails to characterize
  `IsDiscreteWeaklyFaster`.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Weak comparison predicates and preorder properties -/

section WeakComparisonsDef

/-- Discrete weakly faster comparison `μ ≻ ω`: for every `α < 0`, there exists `M ≥ 1` such that
`(μ k / μ n)^α ≤ M * (ω k / ω n)^α` for all `n ≤ k`. -/
def IsDiscreteWeaklyFaster (μ ω : ℤ → ℝ) : Prop :=
  ∀ α : ℝ, α < 0 →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
      (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α

lemma isDiscreteWeaklyFaster_def (μ ω : ℤ → ℝ) :
    IsDiscreteWeaklyFaster μ ω =
      (∀ α : ℝ, α < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
          (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α) := rfl

@[simp, grind =]
lemma isDiscreteWeaklyFaster_iff {μ ω : ℤ → ℝ} :
    IsDiscreteWeaklyFaster μ ω ↔
      ∀ α : ℝ, α < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, n ≤ k →
          (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α := Iff.rfl

/-- Discrete weakly slower comparison `ω ≺ μ`, defined as `IsDiscreteWeaklyFaster μ ω`. -/
def IsDiscreteWeaklySlower (ω μ : ℤ → ℝ) : Prop :=
  IsDiscreteWeaklyFaster μ ω

lemma isDiscreteWeaklySlower_def (ω μ : ℤ → ℝ) :
    IsDiscreteWeaklySlower ω μ = IsDiscreteWeaklyFaster μ ω := rfl

@[simp, grind =]
lemma isDiscreteWeaklySlower_iff {ω μ : ℤ → ℝ} :
    IsDiscreteWeaklySlower ω μ ↔ IsDiscreteWeaklyFaster μ ω := Iff.rfl

/-- Continuous weakly faster comparison `μ ≻ ω`: for every `α < 0`, there exists `M ≥ 1` such
that `(μ t / μ s)^α ≤ M * (ω t / ω s)^α` for all `s ≤ t`. -/
def IsContWeaklyFaster (μ ω : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, α < 0 →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
      (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α

lemma isContWeaklyFaster_def (μ ω : ℝ → ℝ) :
    IsContWeaklyFaster μ ω =
      (∀ α : ℝ, α < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
          (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α) := rfl

@[simp, grind =]
lemma isContWeaklyFaster_iff {μ ω : ℝ → ℝ} :
    IsContWeaklyFaster μ ω ↔
      ∀ α : ℝ, α < 0 →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, s ≤ t →
          (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α := Iff.rfl

/-- Continuous weakly slower comparison `ω ≺ μ`, defined as `IsContWeaklyFaster μ ω`. -/
def IsContWeaklySlower (ω μ : ℝ → ℝ) : Prop :=
  IsContWeaklyFaster μ ω

lemma isContWeaklySlower_def (ω μ : ℝ → ℝ) :
    IsContWeaklySlower ω μ = IsContWeaklyFaster μ ω := rfl

@[simp, grind =]
lemma isContWeaklySlower_iff {ω μ : ℝ → ℝ} :
    IsContWeaklySlower ω μ ↔ IsContWeaklyFaster μ ω := Iff.rfl

private lemma div_rpow_eq_symm_neg_weak {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p = (b / a) ^ (-p) := by
  have hba : 0 ≤ b / a := (_root_.div_pos hb ha).le
  rw [← inv_div b a, Real.inv_rpow hba, ← Real.rpow_neg hba]

/-- Positive-exponent characterization of `IsDiscreteWeaklyFaster` on `k ≤ n` for two-sided
discrete growth rates. -/
theorem isDiscreteWeaklyFaster_iff_pos {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteWeaklyFaster μ ω ↔
      ∀ β : ℝ, 0 < β →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ k n : ℤ, k ≤ n →
          (μ k / μ n) ^ β ≤ M * (ω k / ω n) ^ β := by
  constructor
  · intro h β hβ
    obtain ⟨M, hM, hbd⟩ := h (-β) (neg_lt_zero.mpr hβ)
    refine ⟨M, hM, fun k n hkn ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_weak (hμ.pos k) (hμ.pos n),
      div_rpow_eq_symm_neg_weak (hω.pos k) (hω.pos n)]
    exact hbd n k hkn
  · intro h α hα
    obtain ⟨M, hM, hbd⟩ := h (-α) (neg_pos.mpr hα)
    refine ⟨M, hM, fun k n hnk ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_weak (hμ.pos k) (hμ.pos n),
      div_rpow_eq_symm_neg_weak (hω.pos k) (hω.pos n)]
    exact hbd n k hnk

/-- Positive-exponent characterization of `IsContWeaklyFaster` on `t ≤ s` for continuous growth
rates. -/
theorem isContWeaklyFaster_iff_pos {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContWeaklyFaster μ ω ↔
      ∀ β : ℝ, 0 < β →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ t s : ℝ, t ≤ s →
          (μ t / μ s) ^ β ≤ M * (ω t / ω s) ^ β := by
  constructor
  · intro h β hβ
    obtain ⟨M, hM, hbd⟩ := h (-β) (neg_lt_zero.mpr hβ)
    refine ⟨M, hM, fun t s hts ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_weak (hμ.pos t) (hμ.pos s),
      div_rpow_eq_symm_neg_weak (hω.pos t) (hω.pos s)]
    exact hbd s t hts
  · intro h α hα
    obtain ⟨M, hM, hbd⟩ := h (-α) (neg_pos.mpr hα)
    refine ⟨M, hM, fun t s hst ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_weak (hμ.pos t) (hμ.pos s),
      div_rpow_eq_symm_neg_weak (hω.pos t) (hω.pos s)]
    exact hbd s t hst

/-- Reflexivity of `IsDiscreteWeaklyFaster`. -/
theorem isDiscreteWeaklyFaster_refl (μ : ℤ → ℝ) : IsDiscreteWeaklyFaster μ μ :=
  fun _ _ ↦ ⟨1, le_rfl, fun _ _ _ ↦ (one_mul _).symm.le⟩

/-- Reflexivity of `IsContWeaklyFaster`. -/
theorem isContWeaklyFaster_refl (μ : ℝ → ℝ) : IsContWeaklyFaster μ μ :=
  fun _ _ ↦ ⟨1, le_rfl, fun _ _ _ ↦ (one_mul _).symm.le⟩

/-- Transitivity of `IsDiscreteWeaklyFaster`. -/
theorem IsDiscreteWeaklyFaster.trans {μ η ω : ℤ → ℝ}
    (h₁ : IsDiscreteWeaklyFaster μ η) (h₂ : IsDiscreteWeaklyFaster η ω) :
    IsDiscreteWeaklyFaster μ ω := by
  intro α hα
  obtain ⟨M₁, hM₁, hbd₁⟩ := h₁ α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := h₂ α hα
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun k n hnk ↦ ?_⟩
  calc
    (μ k / μ n) ^ α ≤ M₁ * (η k / η n) ^ α := hbd₁ k n hnk
    _ ≤ M₁ * (M₂ * (ω k / ω n) ^ α) :=
      mul_le_mul_of_nonneg_left (hbd₂ k n hnk) (by linarith)
    _ = (M₁ * M₂) * (ω k / ω n) ^ α := by ring

/-- Transitivity of `IsContWeaklyFaster`. -/
theorem IsContWeaklyFaster.trans {μ η ω : ℝ → ℝ}
    (h₁ : IsContWeaklyFaster μ η) (h₂ : IsContWeaklyFaster η ω) :
    IsContWeaklyFaster μ ω := by
  intro α hα
  obtain ⟨M₁, hM₁, hbd₁⟩ := h₁ α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := h₂ α hα
  refine ⟨M₁ * M₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, fun t s hst ↦ ?_⟩
  calc
    (μ t / μ s) ^ α ≤ M₁ * (η t / η s) ^ α := hbd₁ t s hst
    _ ≤ M₁ * (M₂ * (ω t / ω s) ^ α) :=
      mul_le_mul_of_nonneg_left (hbd₂ t s hst) (by linarith)
    _ = (M₁ * M₂) * (ω t / ω s) ^ α := by ring

/-- Strong faster comparison implies weak faster comparison (discrete time). -/
theorem IsDiscreteFaster.isDiscreteWeaklyFaster {μ ω : ℤ → ℝ}
    (h : IsDiscreteFaster μ ω) : IsDiscreteWeaklyFaster μ ω :=
  fun α hα ↦ h α α hα hα

/-- Strong faster comparison implies weak faster comparison (continuous time). -/
theorem IsContFaster.isContWeaklyFaster {μ ω : ℝ → ℝ}
    (h : IsContFaster μ ω) : IsContWeaklyFaster μ ω :=
  fun α hα ↦ h α α hα hα

end WeakComparisonsDef

/-! ### 2. Power-rate example `ω^θ` (`θ ≥ 1`) -/

section PowerRateExample

/-- Positive real powers `k ↦ ω k ^ θ` (`θ > 0`) preserve `IsTwoSidedDiscreteGrowthRate`. -/
theorem isTwoSidedDiscreteGrowthRate_rpow {ω : ℤ → ℝ}
    (hω : IsTwoSidedDiscreteGrowthRate ω) {θ : ℝ} (hθ : 0 < θ) :
    IsTwoSidedDiscreteGrowthRate (fun k ↦ ω k ^ θ) := by
  refine ⟨fun k ↦ Real.rpow_pos_of_pos (hω.pos k) θ, ?_, fun m n hmn ↦ ?_, ?_, ?_⟩
  · simp [hω.apply_zero]
  · exact Real.rpow_le_rpow (hω.pos m).le (hω.le_of_le hmn) hθ.le
  · have hlog : Tendsto (fun k : ℤ ↦ Real.log (ω k)) atTop atTop :=
      Real.tendsto_log_atTop.comp hω.tendsto_atTop
    have hexp := Real.tendsto_exp_atTop.comp (hlog.atTop_mul_const hθ)
    exact hexp.congr fun k ↦ (Real.rpow_def_of_pos (hω.pos k) θ).symm
  · have hlog : Tendsto (fun k : ℤ ↦ Real.log (ω k)) atBot atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hω.tendsto_atBot (Eventually.of_forall hω.pos))
    have hexp := Real.tendsto_exp_atBot.comp (hlog.atBot_mul_const hθ)
    exact hexp.congr fun k ↦ (Real.rpow_def_of_pos (hω.pos k) θ).symm

/-- Positive real powers `t ↦ ω t ^ θ` (`θ > 0`) preserve `IsContGrowthRate`. -/
theorem isContGrowthRate_rpow {ω : ℝ → ℝ} (hω : IsContGrowthRate ω) {θ : ℝ} (hθ : 0 < θ) :
    IsContGrowthRate (fun t ↦ ω t ^ θ) := by
  refine ⟨fun t ↦ Real.rpow_pos_of_pos (hω.pos t) θ, ?_, fun s t hst ↦ ?_, ?_, ?_⟩
  · simp [hω.apply_zero]
  · exact Real.rpow_le_rpow (hω.pos s).le (hω.le_of_le hst) hθ.le
  · have hlog : Tendsto (fun t : ℝ ↦ Real.log (ω t)) atTop atTop :=
      Real.tendsto_log_atTop.comp hω.tendsto_atTop
    have hexp := Real.tendsto_exp_atTop.comp (hlog.atTop_mul_const hθ)
    exact hexp.congr fun t ↦ (Real.rpow_def_of_pos (hω.pos t) θ).symm
  · have hlog : Tendsto (fun t : ℝ ↦ Real.log (ω t)) atBot atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hω.tendsto_atBot (Eventually.of_forall hω.pos))
    have hexp := Real.tendsto_exp_atBot.comp (hlog.atBot_mul_const hθ)
    exact hexp.congr fun t ↦ (Real.rpow_def_of_pos (hω.pos t) θ).symm

/-- For any two-sided discrete growth rate `ω` and `θ ≥ 1`, `ω ^ θ` is weakly faster than `ω`. -/
theorem isDiscreteWeaklyFaster_rpow {ω : ℤ → ℝ} (hω : IsTwoSidedDiscreteGrowthRate ω)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    IsDiscreteWeaklyFaster (fun k ↦ ω k ^ θ) ω := by
  intro α hα
  refine ⟨1, le_rfl, fun k n hnk ↦ ?_⟩
  rw [one_mul, ← Real.div_rpow (hω.pos k).le (hω.pos n).le,
    ← Real.rpow_mul (hω.div_pos k n).le]
  exact Real.rpow_le_rpow_of_exponent_le (hω.one_le_div hnk) (by nlinarith)

/-- For any continuous growth rate `ω` and `θ ≥ 1`, `ω ^ θ` is weakly faster than `ω`. -/
theorem isContWeaklyFaster_rpow {ω : ℝ → ℝ} (hω : IsContGrowthRate ω)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    IsContWeaklyFaster (fun t ↦ ω t ^ θ) ω := by
  intro α hα
  refine ⟨1, le_rfl, fun t s hst ↦ ?_⟩
  rw [one_mul, ← Real.div_rpow (hω.pos t).le (hω.pos s).le,
    ← Real.rpow_mul (hω.div_pos t s).le]
  exact Real.rpow_le_rpow_of_exponent_le (hω.one_le_div hst) (by nlinarith)

/-- For any two-sided discrete growth rate `ω` and `θ ≥ 1`, `ω ^ θ` is not faster than `ω`. -/
theorem not_isDiscreteFaster_rpow {ω : ℤ → ℝ} (hω : IsTwoSidedDiscreteGrowthRate ω)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ IsDiscreteFaster (fun k ↦ ω k ^ θ) ω := by
  intro h
  obtain ⟨M, _, hbd⟩ := h (-1) (-2 * θ) (by norm_num) (by linarith)
  have hle : ∀ k : ℤ, 0 ≤ k → ω k ≤ M := fun k hk ↦ by
    have h1 := hbd k 0 hk
    have hpos : 0 < ω k := hω.pos k
    have hge1 : 1 ≤ ω k := hω.one_le_of_nonneg hk
    dsimp only at h1
    rw [hω.apply_zero, Real.one_rpow, div_one, div_one, ← Real.rpow_mul hpos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 * θ))
    rw [← Real.rpow_add hpos, show θ * (-1) + 2 * θ = θ by ring,
      mul_assoc M, ← Real.rpow_add hpos, show (-2 * θ) + 2 * θ = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    have hω_le : ω k ≤ ω k ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hθ
    exact hω_le.trans h2
  obtain ⟨k, hkM, hk0⟩ := ((hω.tendsto_atTop.eventually_gt_atTop M).and
    (eventually_ge_atTop (0 : ℤ))).exists
  linarith [hle k hk0]

/-- For any continuous growth rate `ω` and `θ ≥ 1`, `ω ^ θ` is not faster than `ω`. -/
theorem not_isContFaster_rpow {ω : ℝ → ℝ} (hω : IsContGrowthRate ω)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    ¬ IsContFaster (fun t ↦ ω t ^ θ) ω := by
  intro h
  obtain ⟨M, _, hbd⟩ := h (-1) (-2 * θ) (by norm_num) (by linarith)
  have hle : ∀ t : ℝ, 0 ≤ t → ω t ≤ M := fun t ht ↦ by
    have h1 := hbd t 0 ht
    have hpos : 0 < ω t := hω.pos t
    have hge1 : 1 ≤ ω t := hω.one_le_of_nonneg ht
    dsimp only at h1
    rw [hω.apply_zero, Real.one_rpow, div_one, div_one, ← Real.rpow_mul hpos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 * θ))
    rw [← Real.rpow_add hpos, show θ * (-1) + 2 * θ = θ by ring,
      mul_assoc M, ← Real.rpow_add hpos, show (-2 * θ) + 2 * θ = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    have hω_le : ω t ≤ ω t ^ θ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hθ
    exact hω_le.trans h2
  obtain ⟨t, htM, ht0⟩ := ((hω.tendsto_atTop.eventually_gt_atTop M).and
    (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hle t ht0]

end PowerRateExample

/-! ### 3. Ratio characterizations, monotone-ratio criterion, and dichotomy/growth transfer -/

section RatioCharacterizations

/-- Linear-ratio characterization of `IsDiscreteWeaklyFaster`: `μ ≻ ω` iff there exists
`m ∈ (0, 1)` such that `m * (ω k / ω n) ≤ μ k / μ n` for all `n ≤ k`. -/
theorem isDiscreteWeaklyFaster_iff_exists_mul_div_le {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteWeaklyFaster μ ω ↔
      ∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ℤ, n ≤ k → m * (ω k / ω n) ≤ μ k / μ n := by
  constructor
  · intro h
    obtain ⟨M, hM, hbd⟩ := h (-1) (by norm_num)
    refine ⟨1 / (M + 1), ⟨by positivity, by
      rw [div_lt_one (by linarith)]
      linarith⟩, fun k n hnk ↦ ?_⟩
    have h1 := hbd k n hnk
    rw [Real.rpow_neg_one, Real.rpow_neg_one] at h1
    have hinv : (1 / M) * (ω k / ω n) ≤ μ k / μ n := by
      have hdiv_μ := hμ.div_pos k n
      have hdiv_ω := hω.div_pos k n
      have h2 := mul_le_mul_of_nonneg_left h1 hdiv_μ.le
      rw [mul_inv_cancel₀ hdiv_μ.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ M))
      have h4 := mul_le_mul_of_nonneg_right h3 hdiv_ω.le
      calc (1 / M) * (ω k / ω n)
          = M⁻¹ * 1 * (ω k / ω n) := by ring
        _ ≤ M⁻¹ * (μ k / μ n * (M * (ω k / ω n)⁻¹)) * (ω k / ω n) := h4
        _ = (M⁻¹ * M) * (μ k / μ n) * ((ω k / ω n)⁻¹ * (ω k / ω n)) := by ring
        _ = μ k / μ n := by
          rw [inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ hdiv_ω.ne', one_mul, mul_one]
    have hm_le : 1 / (M + 1) ≤ 1 / M := by
      gcongr
      linarith
    exact (mul_le_mul_of_nonneg_right hm_le (hω.div_pos k n).le).trans hinv
  · rintro ⟨m, ⟨hm0, hm1⟩, hbd⟩ α hα
    refine ⟨m ^ α, ?_, fun k n hnk ↦ ?_⟩
    · simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le hα.le
    · have hpos : 0 < m * (ω k / ω n) := mul_pos hm0 (hω.div_pos k n)
      calc (μ k / μ n) ^ α
          ≤ (m * (ω k / ω n)) ^ α := Real.rpow_le_rpow_of_nonpos hpos (hbd k n hnk) hα.le
        _ = m ^ α * (ω k / ω n) ^ α := Real.mul_rpow hm0.le (hω.div_pos k n).le

/-- Equivalent ratio characterization of `IsDiscreteWeaklyFaster`: `μ ≻ ω` iff there exists
`m ∈ (0, 1)` such that `m * (μ n / ω n) ≤ μ k / ω k` for all `n ≤ k`. -/
theorem isDiscreteWeaklyFaster_iff_exists_ratio_le {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteWeaklyFaster μ ω ↔
      ∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ℤ, n ≤ k → m * (μ n / ω n) ≤ μ k / ω k := by
  rw [isDiscreteWeaklyFaster_iff_exists_mul_div_le hμ hω]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦
    forall_congr' fun k ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  rw [show m * (ω k / ω n) = (m * ω k) / ω n by ring,
    show m * (μ n / ω n) = (m * μ n) / ω n by ring,
    div_le_div_iff₀ (hω.pos n) (hμ.pos n),
    div_le_div_iff₀ (hω.pos n) (hω.pos k)]
  constructor <;> intro h <;> linarith

/-- Monotone-ratio sufficient condition: if `μ, ω > 0` and `k ↦ μ k / ω k` is monotone, then
`IsDiscreteWeaklyFaster μ ω`. -/
theorem isDiscreteWeaklyFaster_of_monotone_div {μ ω : ℤ → ℝ}
    (hμ : ∀ k : ℤ, 0 < μ k) (hω : ∀ k : ℤ, 0 < ω k)
    (hm : Monotone (fun k ↦ μ k / ω k)) :
    IsDiscreteWeaklyFaster μ ω := by
  intro α hα
  refine ⟨1, le_rfl, fun k n hnk ↦ ?_⟩
  have hle : ω k / ω n ≤ μ k / μ n := by
    have hdiv := hm hnk
    rw [div_le_div_iff₀ (hω n) (hω k)] at hdiv
    rw [div_le_div_iff₀ (hω n) (hμ n)]
    linarith
  rw [one_mul]
  exact Real.rpow_le_rpow_of_nonpos (_root_.div_pos (hω k) (hω n)) hle hα.le

/-- Counterexample showing that the misprinted inequality `m * (μ n / ω n) ≤ μ k / ω n` holds for
`μ = discretePolyZRate` and `ω = discreteExpZRate` even though `discretePolyZRate` is not weakly
faster than `discreteExpZRate`. -/
theorem not_isDiscreteWeaklyFaster_of_printed_ratio_le :
    (∃ m ∈ Ioo (0 : ℝ) 1, ∀ k n : ℤ, n ≤ k →
        m * (discretePolyZRate n / discreteExpZRate n) ≤
          discretePolyZRate k / discreteExpZRate n) ∧
      ¬ IsDiscreteWeaklyFaster discretePolyZRate discreteExpZRate := by
  have hp := isTwoSidedDiscreteGrowthRate_discretePolyZRate
  have he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  constructor
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun k n hnk ↦ ?_⟩
    have h1 : (1 / 2 : ℝ) * (discretePolyZRate n / discreteExpZRate n) ≤
        discretePolyZRate n / discreteExpZRate n := by
      have hnn : 0 ≤ discretePolyZRate n / discreteExpZRate n := (div_pos (hp.pos n) (he.pos n)).le
      linarith
    exact h1.trans (div_le_div_of_nonneg_right (hp.le_of_le hnk) (he.pos n).le)
  · intro h
    obtain ⟨m, ⟨hm0, _⟩, hbd⟩ := (isDiscreteWeaklyFaster_iff_exists_mul_div_le hp he).mp h
    have hle : ∀ k : ℤ, 0 ≤ k → m * Real.exp (k : ℝ) ≤ discretePolyZRate k := fun k hk ↦ by
      simpa [hp.apply_zero, he.apply_zero, discreteExpZRate_apply] using hbd k 0 hk
    have hm_exp : ∃ k : ℤ, 0 < k ∧ (k : ℝ) < m * Real.exp (k : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / m)
      have hk_pos : (0 : ℤ) < (N : ℤ) + 1 := by omega
      have hk_real : (0 : ℝ) < ((N : ℤ) + 1 : ℝ) := by positivity
      have hexp : 1 + ((N : ℤ) + 1 : ℝ) ^ 2 / 2 ≤ Real.exp ((N : ℤ) + 1 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg hk_real.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      refine ⟨(N : ℤ) + 1, hk_pos, ?_⟩
      have hN' : 2 / m < ((N : ℤ) + 1 : ℝ) := by
        have : (N : ℝ) < ((N : ℤ) + 1 : ℝ) := by push_cast; linarith
        linarith
      have h1 : 2 < m * ((N : ℤ) + 1 : ℝ) := (div_lt_iff₀' hm0).mp hN'
      have h2 : ((N : ℤ) + 1 : ℝ) < m * (((N : ℤ) + 1 : ℝ) ^ 2 / 2) := by
        have : 2 * ((N : ℤ) + 1 : ℝ) < (m * ((N : ℤ) + 1 : ℝ)) * ((N : ℤ) + 1 : ℝ) :=
          mul_lt_mul_of_pos_right h1 hk_real
        linarith
      have h3 : m * (1 + ((N : ℤ) + 1 : ℝ) ^ 2 / 2) ≤ m * Real.exp ((N : ℤ) + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp hm0.le
      rw [mul_add, mul_one] at h3
      push_cast at h2 h3 ⊢
      linarith
    obtain ⟨k, hk_pos, hlt⟩ := hm_exp
    have hpk : discretePolyZRate k = (k : ℝ) := discretePolyZRate_of_pos hk_pos
    have hle_k := hle k hk_pos.le
    rw [hpk] at hle_k
    linarith

/-- Linear-ratio characterization of `IsContWeaklyFaster`: `μ ≻ ω` iff there exists
`m ∈ (0, 1)` such that `m * (ω t / ω s) ≤ μ t / μ s` for all `s ≤ t`. -/
theorem isContWeaklyFaster_iff_exists_mul_div_le {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContWeaklyFaster μ ω ↔
      ∃ m ∈ Ioo (0 : ℝ) 1, ∀ t s : ℝ, s ≤ t → m * (ω t / ω s) ≤ μ t / μ s := by
  constructor
  · intro h
    obtain ⟨M, hM, hbd⟩ := h (-1) (by norm_num)
    refine ⟨1 / (M + 1), ⟨by positivity, by
      rw [div_lt_one (by linarith)]
      linarith⟩, fun t s hst ↦ ?_⟩
    have h1 := hbd t s hst
    rw [Real.rpow_neg_one, Real.rpow_neg_one] at h1
    have hinv : (1 / M) * (ω t / ω s) ≤ μ t / μ s := by
      have hdiv_μ := hμ.div_pos t s
      have hdiv_ω := hω.div_pos t s
      have h2 := mul_le_mul_of_nonneg_left h1 hdiv_μ.le
      rw [mul_inv_cancel₀ hdiv_μ.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ M))
      have h4 := mul_le_mul_of_nonneg_right h3 hdiv_ω.le
      calc (1 / M) * (ω t / ω s)
          = M⁻¹ * 1 * (ω t / ω s) := by ring
        _ ≤ M⁻¹ * (μ t / μ s * (M * (ω t / ω s)⁻¹)) * (ω t / ω s) := h4
        _ = (M⁻¹ * M) * (μ t / μ s) * ((ω t / ω s)⁻¹ * (ω t / ω s)) := by ring
        _ = μ t / μ s := by
          rw [inv_mul_cancel₀ (by linarith), inv_mul_cancel₀ hdiv_ω.ne', one_mul, mul_one]
    have hm_le : 1 / (M + 1) ≤ 1 / M := by
      gcongr
      linarith
    exact (mul_le_mul_of_nonneg_right hm_le (hω.div_pos t s).le).trans hinv
  · rintro ⟨m, ⟨hm0, hm1⟩, hbd⟩ α hα
    refine ⟨m ^ α, ?_, fun t s hst ↦ ?_⟩
    · simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le hα.le
    · have hpos : 0 < m * (ω t / ω s) := mul_pos hm0 (hω.div_pos t s)
      calc (μ t / μ s) ^ α
          ≤ (m * (ω t / ω s)) ^ α := Real.rpow_le_rpow_of_nonpos hpos (hbd t s hst) hα.le
        _ = m ^ α * (ω t / ω s) ^ α := Real.mul_rpow hm0.le (hω.div_pos t s).le

/-- Equivalent ratio characterization of `IsContWeaklyFaster`: `μ ≻ ω` iff there exists
`m ∈ (0, 1)` such that `m * (μ s / ω s) ≤ μ t / ω t` for all `s ≤ t`. -/
theorem isContWeaklyFaster_iff_exists_ratio_le {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContWeaklyFaster μ ω ↔
      ∃ m ∈ Ioo (0 : ℝ) 1, ∀ t s : ℝ, s ≤ t → m * (μ s / ω s) ≤ μ t / ω t := by
  rw [isContWeaklyFaster_iff_exists_mul_div_le hμ hω]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun s ↦ forall_congr' fun _ ↦ ?_
  rw [show m * (ω t / ω s) = (m * ω t) / ω s by ring,
    show m * (μ s / ω s) = (m * μ s) / ω s by ring,
    div_le_div_iff₀ (hω.pos s) (hμ.pos s),
    div_le_div_iff₀ (hω.pos s) (hω.pos t)]
  constructor <;> intro h <;> linarith

/-- Monotone-ratio sufficient condition: if `μ, ω > 0` and `t ↦ μ t / ω t` is monotone, then
`IsContWeaklyFaster μ ω`. -/
theorem isContWeaklyFaster_of_monotone_div {μ ω : ℝ → ℝ}
    (hμ : ∀ t : ℝ, 0 < μ t) (hω : ∀ t : ℝ, 0 < ω t)
    (hm : Monotone (fun t ↦ μ t / ω t)) :
    IsContWeaklyFaster μ ω := by
  intro α hα
  refine ⟨1, le_rfl, fun t s hst ↦ ?_⟩
  have hle : ω t / ω s ≤ μ t / μ s := by
    have hdiv := hm hst
    rw [div_le_div_iff₀ (hω s) (hω t)] at hdiv
    rw [div_le_div_iff₀ (hω s) (hμ s)]
    linarith
  rw [one_mul]
  exact Real.rpow_le_rpow_of_nonpos (_root_.div_pos (hω t) (hω s)) hle hα.le

section DichotomyAndGrowthTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Downward transfer of uniform discrete `μ`-dichotomy: if `μ` is weakly faster than `ω`, a
`μ`-dichotomy yields an `ω`-dichotomy with the same projector and exponents. -/
theorem HasDiscreteZMuDichotomyWith.of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    {P : ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ} {K α β : ℝ}
    (hd : HasDiscreteZMuDichotomyWith Φ P μ K α β)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) :
    ∃ K' : ℝ, HasDiscreteZMuDichotomyWith Φ P ω K' α β := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hwf α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isDiscreteWeaklyFaster_iff_pos hμ hω).mp hwf β hβ
  refine ⟨max M₁ M₂ * K, one_le_mul_of_one_le_of_one_le (hM₁.trans (le_max_left _ _)) hK,
    hα, hβ, hidem, hcomm, fun k n hnk ↦ ?_, fun k n hkn ↦ ?_⟩
  · calc ‖(Φ k n).comp (P n)‖
        ≤ K * (μ k / μ n) ^ α := hfwd k n hnk
      _ ≤ K * (M₁ * (ω k / ω n) ^ α) := mul_le_mul_of_nonneg_left (hbd₁ k n hnk) (by linarith)
      _ ≤ K * (max M₁ M₂ * (ω k / ω n) ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (hω.div_pos k n).le _)) (by linarith)
      _ = (max M₁ M₂ * K) * (ω k / ω n) ^ α := by ring
  · calc ‖(Φ k n).comp (ContinuousLinearMap.id ℝ E - P n)‖
        ≤ K * (μ k / μ n) ^ β := hbwd k n hkn
      _ ≤ K * (M₂ * (ω k / ω n) ^ β) := mul_le_mul_of_nonneg_left (hbd₂ k n hkn) (by linarith)
      _ ≤ K * (max M₁ M₂ * (ω k / ω n) ^ β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (hω.div_pos k n).le _)) (by linarith)
      _ = (max M₁ M₂ * K) * (ω k / ω n) ^ β := by ring

/-- Downward transfer of discrete `μ`-dichotomy along `μ ≻ ω`. -/
theorem hasDiscreteZMuDichotomy_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) (hd : HasDiscreteZMuDichotomy Φ μ) :
    HasDiscreteZMuDichotomy Φ ω :=
  let ⟨P, _, α, β, hd⟩ := hd
  let ⟨K', hd'⟩ := HasDiscreteZMuDichotomyWith.of_weaklyFaster hd hμ hω hwf
  ⟨P, K', α, β, hd'⟩

/-- Upward transfer of discrete `ω`-bounded growth: if `μ` is weakly faster than `ω`, `ω`-bounded
growth yields `μ`-bounded growth with the same exponent `a`. -/
theorem HasDiscreteZMuGrowthWith.of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    {K a : ℝ} (hg : HasDiscreteZMuGrowthWith Φ ω K a)
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) :
    ∃ K' : ℝ, HasDiscreteZMuGrowthWith Φ μ K' a := by
  obtain ⟨m, ⟨hm0, hm1⟩, hbd⟩ := (isDiscreteWeaklyFaster_iff_exists_mul_div_le hμ hω).mp hwf
  have hK : 1 ≤ K := hg.1
  have ha : 0 ≤ a := hg.2.1
  set M : ℝ := m ^ (-a)
  have hM : 1 ≤ M := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le (neg_nonpos.mpr ha)
  refine ⟨M * K, one_le_mul_of_one_le_of_one_le hM hK, ha, fun k n ↦ ?_⟩
  have hMma : M * m ^ a = 1 := by
    rw [show M = m ^ (-a) from rfl, ← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · have hsign : Real.sign (k - n : ℝ) = -1 := Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hkn))
    rw [hsign, neg_one_mul]
    have hpow : m ^ a * (ω n / ω k) ^ a ≤ (μ n / μ k) ^ a := by
      rw [← Real.mul_rpow hm0.le (hω.div_pos n k).le]
      exact Real.rpow_le_rpow (mul_nonneg hm0.le (hω.div_pos n k).le) (hbd n k hkn.le) ha
    rw [div_rpow_eq_symm_neg_weak (hω.pos n) (hω.pos k),
      div_rpow_eq_symm_neg_weak (hμ.pos n) (hμ.pos k)] at hpow
    have hmul : (ω k / ω n) ^ (-a) ≤ M * (μ k / μ n) ^ (-a) := by
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm0.le (-a))
      rwa [← mul_assoc, hMma, one_mul] at h1
    calc ‖Φ k n‖ ≤ K * (ω k / ω n) ^ (-a) := hg.bound_of_ge hω hkn.le
      _ ≤ K * (M * (μ k / μ n) ^ (-a)) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = (M * K) * (μ k / μ n) ^ (-a) := by ring
  · have h0 := hg.2.2 k k
    simp only [sub_self, Real.sign_zero, zero_mul, Real.rpow_zero, mul_one] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_left (by linarith) hM)
  · have hsign : Real.sign (k - n : ℝ) = 1 := Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hnk))
    rw [hsign, one_mul]
    have hpow : m ^ a * (ω k / ω n) ^ a ≤ (μ k / μ n) ^ a := by
      rw [← Real.mul_rpow hm0.le (hω.div_pos k n).le]
      exact Real.rpow_le_rpow (mul_nonneg hm0.le (hω.div_pos k n).le) (hbd k n hnk.le) ha
    have hmul : (ω k / ω n) ^ a ≤ M * (μ k / μ n) ^ a := by
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm0.le (-a))
      rwa [← mul_assoc, hMma, one_mul] at h1
    calc ‖Φ k n‖ ≤ K * (ω k / ω n) ^ a := hg.bound_of_le hω hnk.le
      _ ≤ K * (M * (μ k / μ n) ^ a) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = (M * K) * (μ k / μ n) ^ a := by ring

/-- Upward transfer of discrete `ω`-bounded growth along `μ ≻ ω`. -/
theorem hasDiscreteZMuGrowth_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E} {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) (hg : HasDiscreteZMuGrowth Φ ω) :
    HasDiscreteZMuGrowth Φ μ :=
  let ⟨_, a, hg⟩ := hg
  let ⟨K', hg'⟩ := HasDiscreteZMuGrowthWith.of_weaklyFaster hg hμ hω hwf
  ⟨K', a, hg'⟩

/-- Downward transfer of continuous uniform `μ`-dichotomy: if `μ` is weakly faster than `ω`, a
`μ`-dichotomy yields an `ω`-dichotomy with the same projector and exponents. -/
theorem HasContUniformZMuDichotomyWith.of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ} {K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith Φ P μ K α β)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) :
    ∃ K' : ℝ, HasContUniformZMuDichotomyWith Φ P ω K' α β := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, hcomm, hfwd, hbwd⟩
  obtain ⟨M₁, hM₁, hbd₁⟩ := hwf α hα
  obtain ⟨M₂, hM₂, hbd₂⟩ := (isContWeaklyFaster_iff_pos hμ hω).mp hwf β hβ
  refine ⟨max M₁ M₂ * K, one_le_mul_of_one_le_of_one_le (hM₁.trans (le_max_left _ _)) hK,
    hα, hβ, hidem, hcomm, fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
  · calc ‖(Φ t s).comp (P s)‖
        ≤ K * (μ t / μ s) ^ α := hfwd t s hst
      _ ≤ K * (M₁ * (ω t / ω s) ^ α) := mul_le_mul_of_nonneg_left (hbd₁ t s hst) (by linarith)
      _ ≤ K * (max M₁ M₂ * (ω t / ω s) ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (hω.div_pos t s).le _)) (by linarith)
      _ = (max M₁ M₂ * K) * (ω t / ω s) ^ α := by ring
  · calc ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖
        ≤ K * (μ t / μ s) ^ β := hbwd t s hts
      _ ≤ K * (M₂ * (ω t / ω s) ^ β) := mul_le_mul_of_nonneg_left (hbd₂ t s hts) (by linarith)
      _ ≤ K * (max M₁ M₂ * (ω t / ω s) ^ β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (hω.div_pos t s).le _)) (by linarith)
      _ = (max M₁ M₂ * K) * (ω t / ω s) ^ β := by ring

/-- Downward transfer of continuous uniform `μ`-dichotomy along `μ ≻ ω`. -/
theorem hasContUniformZMuDichotomy_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) (hd : HasContUniformZMuDichotomy Φ μ) :
    HasContUniformZMuDichotomy Φ ω :=
  let ⟨P, _, α, β, hd⟩ := hd
  let ⟨K', hd'⟩ := hd.of_weaklyFaster hμ hω hwf
  ⟨P, K', α, β, hd'⟩

/-- Upward transfer of continuous uniform `ω`-bounded growth: if `μ` is weakly faster than `ω`,
`ω`-bounded growth yields `μ`-bounded growth with the same exponent `a`. -/
theorem HasContUniformMuGrowthWith.of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    {K a : ℝ} (hg : HasContUniformMuGrowthWith Φ ω K a)
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) :
    ∃ K' : ℝ, HasContUniformMuGrowthWith Φ μ K' a := by
  obtain ⟨m, ⟨hm0, hm1⟩, hbd⟩ := (isContWeaklyFaster_iff_exists_mul_div_le hμ hω).mp hwf
  have hK : 1 ≤ K := hg.1
  have ha : 0 ≤ a := hg.2.1
  set M : ℝ := m ^ (-a)
  have hM : 1 ≤ M := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hm0 hm1.le (neg_nonpos.mpr ha)
  refine ⟨M * K, one_le_mul_of_one_le_of_one_le hM hK, ha, fun t s ↦ ?_⟩
  have hMma : M * m ^ a = 1 := by
    rw [show M = m ^ (-a) from rfl, ← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
  rw [growthRatioPower_def]
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [Real.sign_of_neg (sub_neg.mpr hts), neg_one_mul]
    have hpow : m ^ a * (ω s / ω t) ^ a ≤ (μ s / μ t) ^ a := by
      rw [← Real.mul_rpow hm0.le (hω.div_pos s t).le]
      exact Real.rpow_le_rpow (mul_nonneg hm0.le (hω.div_pos s t).le) (hbd s t hts.le) ha
    rw [div_rpow_eq_symm_neg_weak (hω.pos s) (hω.pos t),
      div_rpow_eq_symm_neg_weak (hμ.pos s) (hμ.pos t)] at hpow
    have hmul : (ω t / ω s) ^ (-a) ≤ M * (μ t / μ s) ^ (-a) := by
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm0.le (-a))
      rwa [← mul_assoc, hMma, one_mul] at h1
    calc ‖Φ t s‖ ≤ K * (ω t / ω s) ^ (-a) := hg.bound_of_ge hω hts.le
      _ ≤ K * (M * (μ t / μ s) ^ (-a)) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = (M * K) * (μ t / μ s) ^ (-a) := by ring
  · have h0 := hg.2.2 t t
    simp only [growthRatioPower_self, mul_one, sub_self, Real.sign_zero, zero_mul,
      Real.rpow_zero] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_left (by linarith) hM)
  · rw [Real.sign_of_pos (sub_pos.mpr hst), one_mul]
    have hpow : m ^ a * (ω t / ω s) ^ a ≤ (μ t / μ s) ^ a := by
      rw [← Real.mul_rpow hm0.le (hω.div_pos t s).le]
      exact Real.rpow_le_rpow (mul_nonneg hm0.le (hω.div_pos t s).le) (hbd t s hst.le) ha
    have hmul : (ω t / ω s) ^ a ≤ M * (μ t / μ s) ^ a := by
      have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm0.le (-a))
      rwa [← mul_assoc, hMma, one_mul] at h1
    calc ‖Φ t s‖ ≤ K * (ω t / ω s) ^ a := hg.bound_of_le hω hst.le
      _ ≤ K * (M * (μ t / μ s) ^ a) := mul_le_mul_of_nonneg_left hmul (by linarith)
      _ = (M * K) * (μ t / μ s) ^ a := by ring

/-- Upward transfer of continuous uniform `ω`-bounded growth along `μ ≻ ω`. -/
theorem hasContUniformMuGrowth_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E} {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) (hg : HasContUniformMuGrowth Φ ω) :
    HasContUniformMuGrowth Φ μ :=
  let ⟨_, a, hg⟩ := hg
  let ⟨K', hg'⟩ := hg.of_weaklyFaster hμ hω hwf
  ⟨K', a, hg'⟩

end DichotomyAndGrowthTransfer

end RatioCharacterizations

/-! ### 4. Half-line and signed spectral inclusions under weak comparison -/

section SpectralInclusions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma rpow_neg_mul_le_of_le_of_le {rμ rω x K M₁ M₂ γ p : ℝ}
    (hrμ : 0 < rμ) (hrω : 0 < rω) (hK : 0 ≤ K) (hM₂ : 0 ≤ M₂)
    (h1 : rμ ^ (-γ) * x ≤ K * rμ ^ p)
    (h2 : rμ ^ p ≤ M₁ * rω ^ p)
    (h3 : rμ ^ γ ≤ M₂ * rω ^ γ) :
    rω ^ (-γ) * x ≤ (M₁ * M₂ * K) * rω ^ p := by
  have hrω_neg_nn : 0 ≤ rω ^ (-γ) := Real.rpow_nonneg hrω.le _
  have hmul : rμ ^ γ * (rμ ^ (-γ) * x) ≤ rμ ^ γ * (K * rμ ^ p) :=
    mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hrμ.le _)
  have hcancel1 : rμ ^ γ * (rμ ^ (-γ) * x) = x := by
    rw [← mul_assoc, ← Real.rpow_add hrμ, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hcancel1] at hmul
  have hx_bd : x ≤ (M₂ * rω ^ γ) * (K * (M₁ * rω ^ p)) := by
    calc x ≤ rμ ^ γ * (K * rμ ^ p) := hmul
      _ ≤ (M₂ * rω ^ γ) * (K * (M₁ * rω ^ p)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hK)
          (mul_nonneg hK (Real.rpow_nonneg hrμ.le _))
          (mul_nonneg hM₂ (Real.rpow_nonneg hrω.le _))
  have hmul2 : rω ^ (-γ) * x ≤ rω ^ (-γ) * ((M₂ * rω ^ γ) * (K * (M₁ * rω ^ p))) :=
    mul_le_mul_of_nonneg_left hx_bd hrω_neg_nn
  refine hmul2.trans_eq ?_
  have hcancel2 : rω ^ (-γ) * rω ^ γ = 1 := by
    rw [← Real.rpow_add hrω, neg_add_cancel, Real.rpow_zero]
  calc rω ^ (-γ) * ((M₂ * rω ^ γ) * (K * (M₁ * rω ^ p)))
      = (M₁ * M₂ * K) * ((rω ^ (-γ) * rω ^ γ) * rω ^ p) := by ring
    _ = (M₁ * M₂ * K) * rω ^ p := by rw [hcancel2, one_mul]

private lemma rpow_neg_shift_mul_le {rμ rω x K M ζ γ p : ℝ}
    (hrμ : 0 < rμ) (hx : 0 ≤ x) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h1 : rω ^ (-ζ) * x ≤ K * rω ^ p)
    (h2 : rμ ^ (-ζ) ≤ M * rω ^ (-ζ))
    (h3 : rω ^ p ≤ 1) :
    rμ ^ (-γ) * x ≤ (M * K) * rμ ^ (ζ - γ) := by
  have hζ_le : rμ ^ (-ζ) * x ≤ M * K := by
    calc rμ ^ (-ζ) * x ≤ (M * rω ^ (-ζ)) * x := mul_le_mul_of_nonneg_right h2 hx
      _ = M * (rω ^ (-ζ) * x) := by ring
      _ ≤ M * (K * rω ^ p) := mul_le_mul_of_nonneg_left h1 hM
      _ ≤ M * (K * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) hM
      _ = M * K := by ring
  have hpow : rμ ^ (-γ) = rμ ^ (ζ - γ) * rμ ^ (-ζ) := by
    rw [← Real.rpow_add hrμ]; congr 1; ring
  rw [hpow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hζ_le (Real.rpow_nonneg hrμ.le _)).trans_eq (by ring)

private lemma norm_discreteZWeightedEvol_eq {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (γ : ℝ) (k n : ℤ) :
    ‖discreteZWeightedEvol Φ μ γ k n‖ = (μ k / μ n) ^ (-γ) * ‖Φ k n‖ := by
  rw [discreteZWeightedEvol_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos k n).le _)]

private lemma norm_shiftedEvol_eq {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (γ t s : ℝ) :
    ‖shiftedEvol Φ μ γ t s‖ = (μ t / μ s) ^ (-γ) * ‖Φ t s‖ := by
  rw [shiftedEvol_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hμ.div_pos t s).le _)]

private lemma discrete_dichotomy_id_of_le {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {r b K α β : ℝ} (hrb : r ≤ b)
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ b)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (α + r - b) 1 := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
  refine hasDiscreteZMuDichotomyWith_id hμ hK (by linarith) fun k n hnk ↦ ?_
  have hdiv := hμ.div_pos k n
  have hf : ‖discreteZWeightedEvol Φ μ r k n‖ ≤ K * (μ k / μ n) ^ α := by
    simpa using hfwd k n hnk
  rw [discreteZWeightedEvol_eq_smul Φ hμ b r k n, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  calc (μ k / μ n) ^ (r - b) * ‖discreteZWeightedEvol Φ μ r k n‖
      ≤ (μ k / μ n) ^ (r - b) * (K * (μ k / μ n) ^ α) :=
        mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hdiv.le _)
    _ = K * ((μ k / μ n) ^ α * (μ k / μ n) ^ (r - b)) := by ring
    _ = K * (μ k / μ n) ^ (α + r - b) := by rw [← Real.rpow_add hdiv, add_sub_assoc]

private lemma discrete_dichotomy_zero_of_le {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) {r a K α β : ℝ} (har : a ≤ r)
    (hd : HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ r) 0 μ K α β) :
    HasDiscreteZMuDichotomyWith (discreteZWeightedEvol Φ μ a) 0 μ K (-1) (β + r - a) := by
  rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
  refine hasDiscreteZMuDichotomyWith_zero hμ hK (by linarith) fun k n hkn ↦ ?_
  have hdiv := hμ.div_pos k n
  have hb : ‖discreteZWeightedEvol Φ μ r k n‖ ≤ K * (μ k / μ n) ^ β := by
    simpa using hbwd k n hkn
  rw [discreteZWeightedEvol_eq_smul Φ hμ a r k n, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  calc (μ k / μ n) ^ (r - a) * ‖discreteZWeightedEvol Φ μ r k n‖
      ≤ (μ k / μ n) ^ (r - a) * (K * (μ k / μ n) ^ β) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hdiv.le _)
    _ = K * ((μ k / μ n) ^ β * (μ k / μ n) ^ (r - a)) := by ring
    _ = K * (μ k / μ n) ^ (β + r - a) := by rw [← Real.rpow_add hdiv, add_sub_assoc]

private lemma cont_dichotomy_id_of_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {r b K α β : ℝ} (hrb : r ≤ b)
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    HasContUniformZMuDichotomyWith (shiftedEvol Φ μ b)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (α + r - b) 1 := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
  refine hasContUniformZMuDichotomyWith_id hμ hK (by linarith) fun t s hst ↦ ?_
  have hdiv := hμ.div_pos t s
  have hf : ‖shiftedEvol Φ μ r t s‖ ≤ K * (μ t / μ s) ^ α := by
    simpa using hfwd t s hst
  rw [shiftedEvol_eq_smul_cont Φ hμ b r t s, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  calc (μ t / μ s) ^ (r - b) * ‖shiftedEvol Φ μ r t s‖
      ≤ (μ t / μ s) ^ (r - b) * (K * (μ t / μ s) ^ α) :=
        mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hdiv.le _)
    _ = K * ((μ t / μ s) ^ α * (μ t / μ s) ^ (r - b)) := by ring
    _ = K * (μ t / μ s) ^ (α + r - b) := by rw [← Real.rpow_add hdiv, add_sub_assoc]

private lemma cont_dichotomy_zero_of_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {r a K α β : ℝ} (har : a ≤ r)
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r) 0 μ K α β) :
    HasContUniformZMuDichotomyWith (shiftedEvol Φ μ a) 0 μ K (-1) (β + r - a) := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
  refine hasContUniformZMuDichotomyWith_zero hμ hK (by linarith) fun t s hts ↦ ?_
  have hdiv := hμ.div_pos t s
  have hb : ‖shiftedEvol Φ μ r t s‖ ≤ K * (μ t / μ s) ^ β := by
    simpa using hbwd t s hts
  rw [shiftedEvol_eq_smul_cont Φ hμ a r t s, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  calc (μ t / μ s) ^ (r - a) * ‖shiftedEvol Φ μ r t s‖
      ≤ (μ t / μ s) ^ (r - a) * (K * (μ t / μ s) ^ β) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hdiv.le _)
    _ = K * ((μ t / μ s) ^ β * (μ t / μ s) ^ (r - a)) := by ring
    _ = K * (μ t / μ s) ^ (β + r - a) := by rw [← Real.rpow_add hdiv, add_sub_assoc]

/-- Left half-line spectral inclusion for discrete systems under weak comparison: if `μ ≻ ω` and
`Σ_{μD}(Φ) ⊆ [-∞, -a]` with `a > 0`, then `Σ_{ωD}(Φ) ⊆ [-∞, -a]`. -/
theorem discreteZSpectrum_subset_Iic_neg_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) {a : ℝ} (ha : 0 < a)
    (hsub : discreteZSpectrum Φ μ ⊆ Iic ((-a : ℝ) : EReal)) :
    discreteZSpectrum Φ ω ⊆ Iic ((-a : ℝ) : EReal) := by
  have hres : Ioi ((-a : ℝ) : EReal) ⊆ discreteZResolvent Φ μ := fun x hx ↦ by
    by_contra hnot
    exact absurd (mem_Iic.mp (hsub hnot)) (not_le.mpr (mem_Ioi.mp hx))
  have htop : (⊤ : EReal) ∈ discreteZResolvent Φ μ := hres (mem_Ioi.mpr (EReal.coe_lt_top (-a)))
  obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasDiscreteZExtendedDichotomy_top_iff.mp
    (mem_discreteZResolvent_iff.mp htop)
  set b : ℝ := max 0 r₂
  have hfin_res : Ioi (-a) ⊆ discreteZFiniteResolvent Φ μ := fun x hx ↦
    hres (mem_Ioi.mpr (EReal.coe_lt_coe_iff.mpr hx))
  have hb_mem : b ∈ Ioi (-a) := lt_of_lt_of_le (neg_lt_zero.mpr ha) (le_max_left 0 r₂)
  have hPb : discreteZResolventProj Φ μ (b : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
      (discrete_dichotomy_id_of_le hμ (le_max_right 0 r₂) hd₂)
  have hid_Ioo : ∀ γ ∈ Ioo (-a) 0,
      Ici (γ : EReal) ⊆ discreteZResolvent Φ ω := fun γ ⟨hγ_gt, hγ_lt⟩ ↦ by
    have hγ_mem : γ ∈ Ioi (-a) := hγ_gt
    have hPγ : discreteZResolventProj Φ μ (γ : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      (discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Ioi hfin_res hγ_mem hb_mem).trans
        hPb
    obtain ⟨K, α, β, hdγ⟩ := discreteZResolventProj_coe_spec (hfin_res hγ_mem)
    rw [hPγ] at hdγ
    rcases hasDiscreteZMuDichotomyWith_iff.mp hdγ with ⟨hK, hα, -, _, _, hfwd, _⟩
    obtain ⟨M₁, hM₁, hbd₁⟩ := hwf α hα
    obtain ⟨M₂, hM₂, hbd₂⟩ := hwf γ hγ_lt
    refine Ici_subset_discreteZResolvent_of_id hω
      (hasDiscreteZMuDichotomyWith_id hω
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hK)
        hα fun k n hnk ↦ ?_)
    rw [norm_discreteZWeightedEvol_eq hω]
    have hfwd' : (μ k / μ n) ^ (-γ) * ‖Φ k n‖ ≤ K * (μ k / μ n) ^ α := by
      simpa [norm_discreteZWeightedEvol_eq hμ] using hfwd k n hnk
    exact rpow_neg_mul_le_of_le_of_le (hμ.div_pos k n) (hω.div_pos k n)
      (by linarith) (by linarith) hfwd' (hbd₁ k n hnk) (hbd₂ k n hnk)
  have hmid_mem : -a / 2 ∈ Ioo (-a) 0 := ⟨by linarith, by linarith⟩
  have hres_ω : Ioi ((-a : ℝ) : EReal) ⊆ discreteZResolvent Φ ω := fun x hx ↦ by
    cases x with
    | bot => exact absurd (mem_Ioi.mp hx) (not_lt.mpr bot_le)
    | top => exact hid_Ioo (-a / 2) hmid_mem (mem_Ici.mpr le_top)
    | coe r =>
      have har : -a < r := EReal.coe_lt_coe_iff.mp (mem_Ioi.mp hx)
      have hr₀ : min r (-a / 2) ∈ Ioo (-a) 0 :=
        ⟨lt_min har (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      exact hid_Ioo (min r (-a / 2)) hr₀
        (mem_Ici.mpr (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))
  intro x hx
  by_contra hnot
  rw [mem_Iic, not_le] at hnot
  exact hx (hres_ω (mem_Ioi.mpr hnot))

/-- Right half-line spectral inclusion for discrete systems under weak comparison: if `μ ≻ ω` and
`Σ_{μD}(Φ) ⊆ [a, +∞]` with `a > 0`, then `Σ_{ωD}(Φ) ⊆ [a, +∞]`. -/
theorem discreteZSpectrum_subset_Ici_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) {a : ℝ} (ha : 0 < a)
    (hsub : discreteZSpectrum Φ μ ⊆ Ici (a : EReal)) :
    discreteZSpectrum Φ ω ⊆ Ici (a : EReal) := by
  have hres : Iio (a : EReal) ⊆ discreteZResolvent Φ μ := fun x hx ↦ by
    by_contra hnot
    exact absurd (mem_Ici.mp (hsub hnot)) (not_le.mpr (mem_Iio.mp hx))
  have hbot : (⊥ : EReal) ∈ discreteZResolvent Φ μ := hres (mem_Iio.mpr (EReal.bot_lt_coe a))
  obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasDiscreteZExtendedDichotomy_bot_iff.mp
    (mem_discreteZResolvent_iff.mp hbot)
  set b : ℝ := min 0 r₁
  have hfin_res : Iio a ⊆ discreteZFiniteResolvent Φ μ := fun x hx ↦
    hres (mem_Iio.mpr (EReal.coe_lt_coe_iff.mpr hx))
  have hb_mem : b ∈ Iio a := (min_le_left 0 r₁).trans_lt ha
  have hPb : discreteZResolventProj Φ μ (b : EReal) = 0 :=
    discreteZResolventProj_coe_eq_of_dichotomy hΦ hμ
      (discrete_dichotomy_zero_of_le hμ (min_le_right 0 r₁) hd₁)
  have hzero_Ioo : ∀ γ ∈ Ioo 0 a,
      Iic (γ : EReal) ⊆ discreteZResolvent Φ ω := fun γ ⟨hγ_gt, hγ_lt⟩ ↦ by
    have hγ_mem : γ ∈ Iio a := hγ_lt
    have hPγ : discreteZResolventProj Φ μ (γ : EReal) = 0 :=
      (discreteZResolventProj_eq_on_connected hΦ hμ isPreconnected_Iio hfin_res hγ_mem hb_mem).trans
        hPb
    obtain ⟨K, α, β, hdγ⟩ := discreteZResolventProj_coe_spec (hfin_res hγ_mem)
    rw [hPγ] at hdγ
    rcases hasDiscreteZMuDichotomyWith_iff.mp hdγ with ⟨hK, -, hβ, _, _, _, hbwd⟩
    obtain ⟨M₁, hM₁, hbd₁⟩ := (isDiscreteWeaklyFaster_iff_pos hμ hω).mp hwf β hβ
    obtain ⟨M₂, hM₂, hbd₂⟩ := (isDiscreteWeaklyFaster_iff_pos hμ hω).mp hwf γ hγ_gt
    refine Iic_subset_discreteZResolvent_of_zero hω
      (hasDiscreteZMuDichotomyWith_zero hω
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hK)
        hβ fun k n hkn ↦ ?_)
    rw [norm_discreteZWeightedEvol_eq hω]
    have hbwd' : (μ k / μ n) ^ (-γ) * ‖Φ k n‖ ≤ K * (μ k / μ n) ^ β := by
      simpa [norm_discreteZWeightedEvol_eq hμ] using hbwd k n hkn
    exact rpow_neg_mul_le_of_le_of_le (hμ.div_pos k n) (hω.div_pos k n)
      (by linarith) (by linarith) hbwd' (hbd₁ k n hkn) (hbd₂ k n hkn)
  have hmid_mem : a / 2 ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
  have hres_ω : Iio (a : EReal) ⊆ discreteZResolvent Φ ω := fun x hx ↦ by
    cases x with
    | top => exact absurd (mem_Iio.mp hx) (not_lt.mpr le_top)
    | bot => exact hzero_Ioo (a / 2) hmid_mem (mem_Iic.mpr bot_le)
    | coe r =>
      have hra : r < a := EReal.coe_lt_coe_iff.mp (mem_Iio.mp hx)
      have hr₀ : max r (a / 2) ∈ Ioo 0 a :=
        ⟨(by linarith : 0 < a / 2).trans_le (le_max_right _ _), max_lt hra (by linarith)⟩
      exact hzero_Ioo (max r (a / 2)) hr₀
        (mem_Iic.mpr (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
  intro x hx
  by_contra hnot
  rw [mem_Ici, not_le] at hnot
  exact hx (hres_ω (mem_Iio.mpr hnot))

/-- Left half-line spectral inclusion for continuous systems under weak comparison: if `μ ≻ ω` and
`Σ_{μD}(Φ) ⊆ [-∞, -a]` with `a > 0`, then `Σ_{ωD}(Φ) ⊆ [-∞, -a]`. -/
theorem contExtendedSpectrum_subset_Iic_neg_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) {a : ℝ} (ha : 0 < a)
    (hsub : contExtendedSpectrum Φ μ ⊆ Iic ((-a : ℝ) : EReal)) :
    contExtendedSpectrum Φ ω ⊆ Iic ((-a : ℝ) : EReal) := by
  have hres : Ioi ((-a : ℝ) : EReal) ⊆ contExtendedResolvent Φ μ := fun x hx ↦ by
    by_contra hnot
    exact absurd (mem_Iic.mp (hsub hnot)) (not_le.mpr (mem_Ioi.mp hx))
  have htop : (⊤ : EReal) ∈ contExtendedResolvent Φ μ := hres (mem_Ioi.mpr (EReal.coe_lt_top (-a)))
  obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasContExtendedDichotomy_top_iff.mp
    (mem_contExtendedResolvent_iff.mp htop)
  set b : ℝ := max 0 r₂
  have hfin_res : Ioi (-a) ⊆ contFiniteResolvent Φ μ := fun x hx ↦
    hres (mem_Ioi.mpr (EReal.coe_lt_coe_iff.mpr hx))
  have hb_mem : b ∈ Ioi (-a) := lt_of_lt_of_le (neg_lt_zero.mpr ha) (le_max_left 0 r₂)
  have hPb : contResolventProj Φ μ (b : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    contResolventProj_coe_eq_of_dichotomy hΦ hμ
      (cont_dichotomy_id_of_le hμ (le_max_right 0 r₂) hd₂)
  have hid_Ioo : ∀ γ ∈ Ioo (-a) 0,
      Ici (γ : EReal) ⊆ contExtendedResolvent Φ ω := fun γ ⟨hγ_gt, hγ_lt⟩ ↦ by
    have hγ_mem : γ ∈ Ioi (-a) := hγ_gt
    have hPγ : contResolventProj Φ μ (γ : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      (contResolventProj_eq_on_connected hΦ hμ isPreconnected_Ioi hfin_res hγ_mem hb_mem).trans hPb
    obtain ⟨K, α, β, hdγ⟩ := contResolventProj_coe_spec (hfin_res hγ_mem)
    rw [hPγ] at hdγ
    rcases hasContUniformZMuDichotomyWith_iff.mp hdγ with ⟨hK, hα, -, _, _, hfwd, _⟩
    obtain ⟨M₁, hM₁, hbd₁⟩ := hwf α hα
    obtain ⟨M₂, hM₂, hbd₂⟩ := hwf γ hγ_lt
    refine Ici_subset_contExtendedResolvent_of_id hω
      (hasContUniformZMuDichotomyWith_id hω
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hK)
        hα fun t s hst ↦ ?_)
    rw [norm_shiftedEvol_eq hω]
    have hfwd' : (μ t / μ s) ^ (-γ) * ‖Φ t s‖ ≤ K * (μ t / μ s) ^ α := by
      simpa [norm_shiftedEvol_eq hμ] using hfwd t s hst
    exact rpow_neg_mul_le_of_le_of_le (hμ.div_pos t s) (hω.div_pos t s)
      (by linarith) (by linarith) hfwd' (hbd₁ t s hst) (hbd₂ t s hst)
  have hmid_mem : -a / 2 ∈ Ioo (-a) 0 := ⟨by linarith, by linarith⟩
  have hres_ω : Ioi ((-a : ℝ) : EReal) ⊆ contExtendedResolvent Φ ω := fun x hx ↦ by
    cases x with
    | bot => exact absurd (mem_Ioi.mp hx) (not_lt.mpr bot_le)
    | top => exact hid_Ioo (-a / 2) hmid_mem (mem_Ici.mpr le_top)
    | coe r =>
      have har : -a < r := EReal.coe_lt_coe_iff.mp (mem_Ioi.mp hx)
      have hr₀ : min r (-a / 2) ∈ Ioo (-a) 0 :=
        ⟨lt_min har (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
      exact hid_Ioo (min r (-a / 2)) hr₀
        (mem_Ici.mpr (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))
  intro x hx
  by_contra hnot
  rw [mem_Iic, not_le] at hnot
  exact hx (hres_ω (mem_Ioi.mpr hnot))

/-- Right half-line spectral inclusion for continuous systems under weak comparison: if `μ ≻ ω` and
`Σ_{μD}(Φ) ⊆ [a, +∞]` with `a > 0`, then `Σ_{ωD}(Φ) ⊆ [a, +∞]`. -/
theorem contExtendedSpectrum_subset_Ici_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) {a : ℝ} (ha : 0 < a)
    (hsub : contExtendedSpectrum Φ μ ⊆ Ici (a : EReal)) :
    contExtendedSpectrum Φ ω ⊆ Ici (a : EReal) := by
  have hres : Iio (a : EReal) ⊆ contExtendedResolvent Φ μ := fun x hx ↦ by
    by_contra hnot
    exact absurd (mem_Ici.mp (hsub hnot)) (not_le.mpr (mem_Iio.mp hx))
  have hbot : (⊥ : EReal) ∈ contExtendedResolvent Φ μ := hres (mem_Iio.mpr (EReal.bot_lt_coe a))
  obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasContExtendedDichotomy_bot_iff.mp
    (mem_contExtendedResolvent_iff.mp hbot)
  set b : ℝ := min 0 r₁
  have hfin_res : Iio a ⊆ contFiniteResolvent Φ μ := fun x hx ↦
    hres (mem_Iio.mpr (EReal.coe_lt_coe_iff.mpr hx))
  have hb_mem : b ∈ Iio a := (min_le_left 0 r₁).trans_lt ha
  have hPb : contResolventProj Φ μ (b : EReal) = 0 :=
    contResolventProj_coe_eq_of_dichotomy hΦ hμ
      (cont_dichotomy_zero_of_le hμ (min_le_right 0 r₁) hd₁)
  have hzero_Ioo : ∀ γ ∈ Ioo 0 a,
      Iic (γ : EReal) ⊆ contExtendedResolvent Φ ω := fun γ ⟨hγ_gt, hγ_lt⟩ ↦ by
    have hγ_mem : γ ∈ Iio a := hγ_lt
    have hPγ : contResolventProj Φ μ (γ : EReal) = 0 :=
      (contResolventProj_eq_on_connected hΦ hμ isPreconnected_Iio hfin_res hγ_mem hb_mem).trans hPb
    obtain ⟨K, α, β, hdγ⟩ := contResolventProj_coe_spec (hfin_res hγ_mem)
    rw [hPγ] at hdγ
    rcases hasContUniformZMuDichotomyWith_iff.mp hdγ with ⟨hK, -, hβ, _, _, _, hbwd⟩
    obtain ⟨M₁, hM₁, hbd₁⟩ := (isContWeaklyFaster_iff_pos hμ hω).mp hwf β hβ
    obtain ⟨M₂, hM₂, hbd₂⟩ := (isContWeaklyFaster_iff_pos hμ hω).mp hwf γ hγ_gt
    refine Iic_subset_contExtendedResolvent_of_zero hω
      (hasContUniformZMuDichotomyWith_zero hω
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM₁ hM₂) hK)
        hβ fun t s hts ↦ ?_)
    rw [norm_shiftedEvol_eq hω]
    have hbwd' : (μ t / μ s) ^ (-γ) * ‖Φ t s‖ ≤ K * (μ t / μ s) ^ β := by
      simpa [norm_shiftedEvol_eq hμ] using hbwd t s hts
    exact rpow_neg_mul_le_of_le_of_le (hμ.div_pos t s) (hω.div_pos t s)
      (by linarith) (by linarith) hbwd' (hbd₁ t s hts) (hbd₂ t s hts)
  have hmid_mem : a / 2 ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
  have hres_ω : Iio (a : EReal) ⊆ contExtendedResolvent Φ ω := fun x hx ↦ by
    cases x with
    | top => exact absurd (mem_Iio.mp hx) (not_lt.mpr le_top)
    | bot => exact hzero_Ioo (a / 2) hmid_mem (mem_Iic.mpr bot_le)
    | coe r =>
      have hra : r < a := EReal.coe_lt_coe_iff.mp (mem_Iio.mp hx)
      have hr₀ : max r (a / 2) ∈ Ioo 0 a :=
        ⟨(by linarith : 0 < a / 2).trans_le (le_max_right _ _), max_lt hra (by linarith)⟩
      exact hzero_Ioo (max r (a / 2)) hr₀
        (mem_Iic.mpr (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
  intro x hx
  by_contra hnot
  rw [mem_Ici, not_le] at hnot
  exact hx (hres_ω (mem_Iio.mpr hnot))

/-! ### 5. Signed spectra and shrinking toward zero -/

/-- Positive part `Σ_{μD}^+(Φ) = Σ_{μD}(Φ) ∩ [0, +∞]` of the discrete `μ`-dichotomy spectrum. -/
noncomputable def discreteZSpectrumPos (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set EReal :=
  discreteZSpectrum Φ μ ∩ Ici 0

lemma discreteZSpectrumPos_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZSpectrumPos Φ μ = discreteZSpectrum Φ μ ∩ Ici 0 := rfl

@[simp, grind =]
lemma mem_discreteZSpectrumPos_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {γ : EReal} :
    γ ∈ discreteZSpectrumPos Φ μ ↔ γ ∈ discreteZSpectrum Φ μ ∧ 0 ≤ γ := Iff.rfl

/-- Negative part `Σ_{μD}^-(Φ) = Σ_{μD}(Φ) ∩ [-∞, 0]` of the discrete `μ`-dichotomy spectrum. -/
noncomputable def discreteZSpectrumNeg (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) : Set EReal :=
  discreteZSpectrum Φ μ ∩ Iic 0

lemma discreteZSpectrumNeg_def (Φ : ℤ → ℤ → E →L[ℝ] E) (μ : ℤ → ℝ) :
    discreteZSpectrumNeg Φ μ = discreteZSpectrum Φ μ ∩ Iic 0 := rfl

@[simp, grind =]
lemma mem_discreteZSpectrumNeg_iff {Φ : ℤ → ℤ → E →L[ℝ] E} {μ : ℤ → ℝ} {γ : EReal} :
    γ ∈ discreteZSpectrumNeg Φ μ ↔ γ ∈ discreteZSpectrum Φ μ ∧ γ ≤ 0 := Iff.rfl

/-- Positive part `Σ_{μD}^+(Φ) = Σ_{μD}(Φ) ∩ [0, +∞]` of the continuous `μ`-dichotomy spectrum. -/
noncomputable def contExtendedSpectrumPos (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set EReal :=
  contExtendedSpectrum Φ μ ∩ Ici 0

lemma contExtendedSpectrumPos_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    contExtendedSpectrumPos Φ μ = contExtendedSpectrum Φ μ ∩ Ici 0 := rfl

@[simp, grind =]
lemma mem_contExtendedSpectrumPos_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : EReal} :
    γ ∈ contExtendedSpectrumPos Φ μ ↔ γ ∈ contExtendedSpectrum Φ μ ∧ 0 ≤ γ := Iff.rfl

/-- Negative part `Σ_{μD}^-(Φ) = Σ_{μD}(Φ) ∩ [-∞, 0]` of the continuous `μ`-dichotomy spectrum. -/
noncomputable def contExtendedSpectrumNeg (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set EReal :=
  contExtendedSpectrum Φ μ ∩ Iic 0

lemma contExtendedSpectrumNeg_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    contExtendedSpectrumNeg Φ μ = contExtendedSpectrum Φ μ ∩ Iic 0 := rfl

@[simp, grind =]
lemma mem_contExtendedSpectrumNeg_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : EReal} :
    γ ∈ contExtendedSpectrumNeg Φ μ ↔ γ ∈ contExtendedSpectrum Φ μ ∧ γ ≤ 0 := Iff.rfl

/-- Shrinking of the positive discrete spectrum toward `0`: if `μ ≻ ω` and
`Σ_{ωD}^+(Φ) ⊆ [0, b]` with `0 ≤ b`, then `Σ_{μD}^+(Φ) ⊆ [0, b]`. -/
theorem discreteZSpectrumPos_subset_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) :
    ∀ {b : EReal}, 0 ≤ b → discreteZSpectrumPos Φ ω ⊆ Icc 0 b →
      discreteZSpectrumPos Φ μ ⊆ Icc 0 b := by
  intro b hb hsub
  cases b with
  | bot => exact absurd hb (not_le.mpr (EReal.bot_lt_coe 0))
  | top => exact fun x hx ↦ ⟨hx.2, le_top⟩
  | coe b₀ =>
    have hb₀ : 0 ≤ b₀ := EReal.coe_nonneg.mp hb
    have hres_ω : Ioi (b₀ : EReal) ⊆ discreteZResolvent Φ ω := fun x hx ↦ by
      by_contra hnot
      have h0x : 0 ≤ x := hb.trans (mem_Ioi.mp hx).le
      exact absurd (mem_Icc.mp (hsub ⟨hnot, h0x⟩)).2 (not_le.mpr (mem_Ioi.mp hx))
    have htop : (⊤ : EReal) ∈ discreteZResolvent Φ ω := hres_ω (mem_Ioi.mpr (EReal.coe_lt_top b₀))
    obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasDiscreteZExtendedDichotomy_top_iff.mp
      (mem_discreteZResolvent_iff.mp htop)
    set c : ℝ := max (b₀ + 1) r₂
    have hfin_res : Ioi b₀ ⊆ discreteZFiniteResolvent Φ ω := fun x hx ↦
      hres_ω (mem_Ioi.mpr (EReal.coe_lt_coe_iff.mpr hx))
    have hc_mem : c ∈ Ioi b₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hPc : discreteZResolventProj Φ ω (c : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      discreteZResolventProj_coe_eq_of_dichotomy hΦ hω
        (discrete_dichotomy_id_of_le hω (le_max_right _ _) hd₂)
    have hIci_res : ∀ γ : ℝ, b₀ < γ → Ici (γ : EReal) ⊆ discreteZResolvent Φ μ := fun γ hγ ↦ by
      set ζ : ℝ := (b₀ + γ) / 2
      have hζ_gt : b₀ < ζ := by dsimp [ζ]; linarith
      have hζ_lt : ζ < γ := by dsimp [ζ]; linarith
      have hζ_pos : 0 < ζ := by linarith
      have hPζ : discreteZResolventProj Φ ω (ζ : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
        (discreteZResolventProj_eq_on_connected hΦ hω isPreconnected_Ioi hfin_res
          hζ_gt hc_mem).trans hPc
      obtain ⟨K, α, β, hdζ⟩ := discreteZResolventProj_coe_spec (hfin_res hζ_gt)
      rw [hPζ] at hdζ
      rcases hasDiscreteZMuDichotomyWith_iff.mp hdζ with ⟨hK, hα, -, _, _, hfwd, _⟩
      obtain ⟨M, hM, hbd⟩ := hwf (-ζ) (neg_lt_zero.mpr hζ_pos)
      refine Ici_subset_discreteZResolvent_of_id hμ
        (hasDiscreteZMuDichotomyWith_id hμ (one_le_mul_of_one_le_of_one_le hM hK)
          (sub_neg.mpr hζ_lt) fun k n hnk ↦ ?_)
      rw [norm_discreteZWeightedEvol_eq hμ]
      have hfwd' : (ω k / ω n) ^ (-ζ) * ‖Φ k n‖ ≤ K * (ω k / ω n) ^ α := by
        simpa [norm_discreteZWeightedEvol_eq hω] using hfwd k n hnk
      have hω_le : (ω k / ω n) ^ α ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hω.one_le_div hnk) hα.le
      exact rpow_neg_shift_mul_le (hμ.div_pos k n) (norm_nonneg _) (by linarith) (by linarith)
        hfwd' (hbd k n hnk) hω_le
    have hres_μ : Ioi (b₀ : EReal) ⊆ discreteZResolvent Φ μ := fun x hx ↦ by
      cases x with
      | bot => exact absurd (mem_Ioi.mp hx) (not_lt.mpr bot_le)
      | top => exact hIci_res (b₀ + 1) (by linarith) (mem_Ici.mpr le_top)
      | coe r => exact hIci_res r (EReal.coe_lt_coe_iff.mp (mem_Ioi.mp hx)) (mem_Ici.mpr le_rfl)
    intro x ⟨hx_spec, hx_nn⟩
    refine ⟨hx_nn, ?_⟩
    by_contra hnot
    exact hx_spec (hres_μ (mem_Ioi.mpr (not_le.mp hnot)))

/-- Shrinking of the negative discrete spectrum toward `0`: if `μ ≻ ω` and
`Σ_{ωD}^-(Φ) ⊆ [a, 0]` with `a ≤ 0`, then `Σ_{μD}^-(Φ) ⊆ [a, 0]`. -/
theorem discreteZSpectrumNeg_subset_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) :
    ∀ {a : EReal}, a ≤ 0 → discreteZSpectrumNeg Φ ω ⊆ Icc a 0 →
      discreteZSpectrumNeg Φ μ ⊆ Icc a 0 := by
  intro a ha hsub
  cases a with
  | top => exact absurd ha (not_le.mpr (EReal.coe_lt_top 0))
  | bot => exact fun x hx ↦ ⟨bot_le, hx.2⟩
  | coe a₀ =>
    have ha₀ : a₀ ≤ 0 := EReal.coe_nonpos.mp ha
    have hres_ω : Iio (a₀ : EReal) ⊆ discreteZResolvent Φ ω := fun x hx ↦ by
      by_contra hnot
      have hx0 : x ≤ 0 := (mem_Iio.mp hx).le.trans ha
      exact absurd (mem_Icc.mp (hsub ⟨hnot, hx0⟩)).1 (not_le.mpr (mem_Iio.mp hx))
    have hbot : (⊥ : EReal) ∈ discreteZResolvent Φ ω := hres_ω (mem_Iio.mpr (EReal.bot_lt_coe a₀))
    obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasDiscreteZExtendedDichotomy_bot_iff.mp
      (mem_discreteZResolvent_iff.mp hbot)
    set c : ℝ := min (a₀ - 1) r₁
    have hfin_res : Iio a₀ ⊆ discreteZFiniteResolvent Φ ω := fun x hx ↦
      hres_ω (mem_Iio.mpr (EReal.coe_lt_coe_iff.mpr hx))
    have hc_mem : c ∈ Iio a₀ := (min_le_left _ _).trans_lt (by linarith)
    have hPc : discreteZResolventProj Φ ω (c : EReal) = 0 :=
      discreteZResolventProj_coe_eq_of_dichotomy hΦ hω
        (discrete_dichotomy_zero_of_le hω (min_le_right _ _) hd₁)
    have hIic_res : ∀ γ : ℝ, γ < a₀ → Iic (γ : EReal) ⊆ discreteZResolvent Φ μ := fun γ hγ ↦ by
      set ζ : ℝ := (γ + a₀) / 2
      have hζ_lt : ζ < a₀ := by dsimp [ζ]; linarith
      have hζ_gt : γ < ζ := by dsimp [ζ]; linarith
      have hζ_neg : 0 < -ζ := by linarith
      have hPζ : discreteZResolventProj Φ ω (ζ : EReal) = 0 :=
        (discreteZResolventProj_eq_on_connected hΦ hω isPreconnected_Iio hfin_res
          hζ_lt hc_mem).trans hPc
      obtain ⟨K, α, β, hdζ⟩ := discreteZResolventProj_coe_spec (hfin_res hζ_lt)
      rw [hPζ] at hdζ
      rcases hasDiscreteZMuDichotomyWith_iff.mp hdζ with ⟨hK, -, hβ, _, _, _, hbwd⟩
      obtain ⟨M, hM, hbd⟩ := (isDiscreteWeaklyFaster_iff_pos hμ hω).mp hwf (-ζ) hζ_neg
      refine Iic_subset_discreteZResolvent_of_zero hμ
        (hasDiscreteZMuDichotomyWith_zero hμ (one_le_mul_of_one_le_of_one_le hM hK)
          (sub_pos.mpr hζ_gt) fun k n hkn ↦ ?_)
      rw [norm_discreteZWeightedEvol_eq hμ]
      have hbwd' : (ω k / ω n) ^ (-ζ) * ‖Φ k n‖ ≤ K * (ω k / ω n) ^ β := by
        simpa [norm_discreteZWeightedEvol_eq hω] using hbwd k n hkn
      have hω_le : (ω k / ω n) ^ β ≤ 1 :=
        Real.rpow_le_one (hω.div_pos k n).le (hω.div_le_one hkn) hβ.le
      exact rpow_neg_shift_mul_le (hμ.div_pos k n) (norm_nonneg _) (by linarith) (by linarith)
        hbwd' (hbd k n hkn) hω_le
    have hres_μ : Iio (a₀ : EReal) ⊆ discreteZResolvent Φ μ := fun x hx ↦ by
      cases x with
      | top => exact absurd (mem_Iio.mp hx) (not_lt.mpr le_top)
      | bot => exact hIic_res (a₀ - 1) (by linarith) (mem_Iic.mpr bot_le)
      | coe r => exact hIic_res r (EReal.coe_lt_coe_iff.mp (mem_Iio.mp hx)) (mem_Iic.mpr le_rfl)
    intro x ⟨hx_spec, hx_np⟩
    refine ⟨?_, hx_np⟩
    by_contra hnot
    exact hx_spec (hres_μ (mem_Iio.mpr (not_le.mp hnot)))

/-- Bilateral shrinking of the discrete spectrum toward `0`: if `μ ≻ ω` and `Σ_{ωD}(Φ) ⊆ [a, b]`
with `a ≤ 0 ≤ b`, then `Σ_{μD}(Φ) ⊆ [a, b]`. -/
theorem discreteZSpectrum_subset_Icc_of_weaklyFaster {Φ : ℤ → ℤ → E →L[ℝ] E}
    (hΦ : IsInvertibleDiscreteZEvol Φ) {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω)
    (hwf : IsDiscreteWeaklyFaster μ ω) {a b : EReal} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hsub : discreteZSpectrum Φ ω ⊆ Icc a b) :
    discreteZSpectrum Φ μ ⊆ Icc a b := by
  have hpos : discreteZSpectrumPos Φ μ ⊆ Icc 0 b :=
    discreteZSpectrumPos_subset_of_weaklyFaster hΦ hμ hω hwf hb fun x ⟨hx, h0x⟩ ↦
      ⟨h0x, (hsub hx).2⟩
  have hneg : discreteZSpectrumNeg Φ μ ⊆ Icc a 0 :=
    discreteZSpectrumNeg_subset_of_weaklyFaster hΦ hμ hω hwf ha fun x ⟨hx, hx0⟩ ↦
      ⟨(hsub hx).1, hx0⟩
  intro x hx
  rcases le_total 0 x with h0x | hx0
  · exact ⟨ha.trans (hpos ⟨hx, h0x⟩).1, (hpos ⟨hx, h0x⟩).2⟩
  · exact ⟨(hneg ⟨hx, hx0⟩).1, (hneg ⟨hx, hx0⟩).2.trans hb⟩

/-- Shrinking of the positive continuous spectrum toward `0`: if `μ ≻ ω` and
`Σ_{ωD}^+(Φ) ⊆ [0, b]` with `0 ≤ b`, then `Σ_{μD}^+(Φ) ⊆ [0, b]`. -/
theorem contExtendedSpectrumPos_subset_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) :
    ∀ {b : EReal}, 0 ≤ b → contExtendedSpectrumPos Φ ω ⊆ Icc 0 b →
      contExtendedSpectrumPos Φ μ ⊆ Icc 0 b := by
  intro b hb hsub
  cases b with
  | bot => exact absurd hb (not_le.mpr (EReal.bot_lt_coe 0))
  | top => exact fun x hx ↦ ⟨hx.2, le_top⟩
  | coe b₀ =>
    have hb₀ : 0 ≤ b₀ := EReal.coe_nonneg.mp hb
    have hres_ω : Ioi (b₀ : EReal) ⊆ contExtendedResolvent Φ ω := fun x hx ↦ by
      by_contra hnot
      have h0x : 0 ≤ x := hb.trans (mem_Ioi.mp hx).le
      exact absurd (mem_Icc.mp (hsub ⟨hnot, h0x⟩)).2 (not_le.mpr (mem_Ioi.mp hx))
    have htop : (⊤ : EReal) ∈ contExtendedResolvent Φ ω :=
      hres_ω (mem_Ioi.mpr (EReal.coe_lt_top b₀))
    obtain ⟨r₂, K₂, α₂, β₂, hd₂⟩ := hasContExtendedDichotomy_top_iff.mp
      (mem_contExtendedResolvent_iff.mp htop)
    set c : ℝ := max (b₀ + 1) r₂
    have hfin_res : Ioi b₀ ⊆ contFiniteResolvent Φ ω := fun x hx ↦
      hres_ω (mem_Ioi.mpr (EReal.coe_lt_coe_iff.mpr hx))
    have hc_mem : c ∈ Ioi b₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hPc : contResolventProj Φ ω (c : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      contResolventProj_coe_eq_of_dichotomy hΦ hω
        (cont_dichotomy_id_of_le hω (le_max_right _ _) hd₂)
    have hIci_res : ∀ γ : ℝ, b₀ < γ → Ici (γ : EReal) ⊆ contExtendedResolvent Φ μ := fun γ hγ ↦ by
      set ζ : ℝ := (b₀ + γ) / 2
      have hζ_gt : b₀ < ζ := by dsimp [ζ]; linarith
      have hζ_lt : ζ < γ := by dsimp [ζ]; linarith
      have hζ_pos : 0 < ζ := by linarith
      have hPζ : contResolventProj Φ ω (ζ : EReal) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
        (contResolventProj_eq_on_connected hΦ hω isPreconnected_Ioi hfin_res hζ_gt hc_mem).trans hPc
      obtain ⟨K, α, β, hdζ⟩ := contResolventProj_coe_spec (hfin_res hζ_gt)
      rw [hPζ] at hdζ
      rcases hasContUniformZMuDichotomyWith_iff.mp hdζ with ⟨hK, hα, -, _, _, hfwd, _⟩
      obtain ⟨M, hM, hbd⟩ := hwf (-ζ) (neg_lt_zero.mpr hζ_pos)
      refine Ici_subset_contExtendedResolvent_of_id hμ
        (hasContUniformZMuDichotomyWith_id hμ (one_le_mul_of_one_le_of_one_le hM hK)
          (sub_neg.mpr hζ_lt) fun t s hst ↦ ?_)
      rw [norm_shiftedEvol_eq hμ]
      have hfwd' : (ω t / ω s) ^ (-ζ) * ‖Φ t s‖ ≤ K * (ω t / ω s) ^ α := by
        simpa [norm_shiftedEvol_eq hω] using hfwd t s hst
      have hω_le : (ω t / ω s) ^ α ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hω.one_le_div hst) hα.le
      exact rpow_neg_shift_mul_le (hμ.div_pos t s) (norm_nonneg _) (by linarith) (by linarith)
        hfwd' (hbd t s hst) hω_le
    have hres_μ : Ioi (b₀ : EReal) ⊆ contExtendedResolvent Φ μ := fun x hx ↦ by
      cases x with
      | bot => exact absurd (mem_Ioi.mp hx) (not_lt.mpr bot_le)
      | top => exact hIci_res (b₀ + 1) (by linarith) (mem_Ici.mpr le_top)
      | coe r => exact hIci_res r (EReal.coe_lt_coe_iff.mp (mem_Ioi.mp hx)) (mem_Ici.mpr le_rfl)
    intro x ⟨hx_spec, hx_nn⟩
    refine ⟨hx_nn, ?_⟩
    by_contra hnot
    exact hx_spec (hres_μ (mem_Ioi.mpr (not_le.mp hnot)))

/-- Shrinking of the negative continuous spectrum toward `0`: if `μ ≻ ω` and
`Σ_{ωD}^-(Φ) ⊆ [a, 0]` with `a ≤ 0`, then `Σ_{μD}^-(Φ) ⊆ [a, 0]`. -/
theorem contExtendedSpectrumNeg_subset_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) :
    ∀ {a : EReal}, a ≤ 0 → contExtendedSpectrumNeg Φ ω ⊆ Icc a 0 →
      contExtendedSpectrumNeg Φ μ ⊆ Icc a 0 := by
  intro a ha hsub
  cases a with
  | top => exact absurd ha (not_le.mpr (EReal.coe_lt_top 0))
  | bot => exact fun x hx ↦ ⟨bot_le, hx.2⟩
  | coe a₀ =>
    have ha₀ : a₀ ≤ 0 := EReal.coe_nonpos.mp ha
    have hres_ω : Iio (a₀ : EReal) ⊆ contExtendedResolvent Φ ω := fun x hx ↦ by
      by_contra hnot
      have hx0 : x ≤ 0 := (mem_Iio.mp hx).le.trans ha
      exact absurd (mem_Icc.mp (hsub ⟨hnot, hx0⟩)).1 (not_le.mpr (mem_Iio.mp hx))
    have hbot : (⊥ : EReal) ∈ contExtendedResolvent Φ ω :=
      hres_ω (mem_Iio.mpr (EReal.bot_lt_coe a₀))
    obtain ⟨r₁, K₁, α₁, β₁, hd₁⟩ := hasContExtendedDichotomy_bot_iff.mp
      (mem_contExtendedResolvent_iff.mp hbot)
    set c : ℝ := min (a₀ - 1) r₁
    have hfin_res : Iio a₀ ⊆ contFiniteResolvent Φ ω := fun x hx ↦
      hres_ω (mem_Iio.mpr (EReal.coe_lt_coe_iff.mpr hx))
    have hc_mem : c ∈ Iio a₀ := (min_le_left _ _).trans_lt (by linarith)
    have hPc : contResolventProj Φ ω (c : EReal) = 0 :=
      contResolventProj_coe_eq_of_dichotomy hΦ hω
        (cont_dichotomy_zero_of_le hω (min_le_right _ _) hd₁)
    have hIic_res : ∀ γ : ℝ, γ < a₀ → Iic (γ : EReal) ⊆ contExtendedResolvent Φ μ := fun γ hγ ↦ by
      set ζ : ℝ := (γ + a₀) / 2
      have hζ_lt : ζ < a₀ := by dsimp [ζ]; linarith
      have hζ_gt : γ < ζ := by dsimp [ζ]; linarith
      have hζ_neg : 0 < -ζ := by linarith
      have hPζ : contResolventProj Φ ω (ζ : EReal) = 0 :=
        (contResolventProj_eq_on_connected hΦ hω isPreconnected_Iio hfin_res hζ_lt hc_mem).trans hPc
      obtain ⟨K, α, β, hdζ⟩ := contResolventProj_coe_spec (hfin_res hζ_lt)
      rw [hPζ] at hdζ
      rcases hasContUniformZMuDichotomyWith_iff.mp hdζ with ⟨hK, -, hβ, _, _, _, hbwd⟩
      obtain ⟨M, hM, hbd⟩ := (isContWeaklyFaster_iff_pos hμ hω).mp hwf (-ζ) hζ_neg
      refine Iic_subset_contExtendedResolvent_of_zero hμ
        (hasContUniformZMuDichotomyWith_zero hμ (one_le_mul_of_one_le_of_one_le hM hK)
          (sub_pos.mpr hζ_gt) fun t s hts ↦ ?_)
      rw [norm_shiftedEvol_eq hμ]
      have hbwd' : (ω t / ω s) ^ (-ζ) * ‖Φ t s‖ ≤ K * (ω t / ω s) ^ β := by
        simpa [norm_shiftedEvol_eq hω] using hbwd t s hts
      have hω_le : (ω t / ω s) ^ β ≤ 1 :=
        Real.rpow_le_one (hω.div_pos t s).le (hω.div_le_one hts) hβ.le
      exact rpow_neg_shift_mul_le (hμ.div_pos t s) (norm_nonneg _) (by linarith) (by linarith)
        hbwd' (hbd t s hts) hω_le
    have hres_μ : Iio (a₀ : EReal) ⊆ contExtendedResolvent Φ μ := fun x hx ↦ by
      cases x with
      | top => exact absurd (mem_Iio.mp hx) (not_lt.mpr le_top)
      | bot => exact hIic_res (a₀ - 1) (by linarith) (mem_Iic.mpr bot_le)
      | coe r => exact hIic_res r (EReal.coe_lt_coe_iff.mp (mem_Iio.mp hx)) (mem_Iic.mpr le_rfl)
    intro x ⟨hx_spec, hx_np⟩
    refine ⟨?_, hx_np⟩
    by_contra hnot
    exact hx_spec (hres_μ (mem_Iio.mpr (not_le.mp hnot)))

/-- Bilateral shrinking of the continuous spectrum toward `0`: if `μ ≻ ω` and `Σ_{ωD}(Φ) ⊆ [a, b]`
with `a ≤ 0 ≤ b`, then `Σ_{μD}(Φ) ⊆ [a, b]`. -/
theorem contExtendedSpectrum_subset_Icc_of_weaklyFaster {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω)
    (hwf : IsContWeaklyFaster μ ω) {a b : EReal} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hsub : contExtendedSpectrum Φ ω ⊆ Icc a b) :
    contExtendedSpectrum Φ μ ⊆ Icc a b := by
  have hpos : contExtendedSpectrumPos Φ μ ⊆ Icc 0 b :=
    contExtendedSpectrumPos_subset_of_weaklyFaster hΦ hμ hω hwf hb fun x ⟨hx, h0x⟩ ↦
      ⟨h0x, (hsub hx).2⟩
  have hneg : contExtendedSpectrumNeg Φ μ ⊆ Icc a 0 :=
    contExtendedSpectrumNeg_subset_of_weaklyFaster hΦ hμ hω hwf ha fun x ⟨hx, hx0⟩ ↦
      ⟨(hsub hx).1, hx0⟩
  intro x hx
  rcases le_total 0 x with h0x | hx0
  · exact ⟨ha.trans (hpos ⟨hx, h0x⟩).1, (hpos ⟨hx, h0x⟩).2⟩
  · exact ⟨(hneg ⟨hx, hx0⟩).1, (hneg ⟨hx, hx0⟩).2.trans hb⟩

end SpectralInclusions

end Papers.arxiv_2507_21940
