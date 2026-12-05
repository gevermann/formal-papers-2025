module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.StressStrength
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2504_12307.Estimation

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Single-Component and Multicomponent Stress--Strength Reliability and Estimation

Formalizes Section 5 of Gauthami and Chacko (`arXiv:2504.12307v1`, `main.tex:448–599`) for
`PGDUS-IW(λ, θ, γ)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
single-component `R = P(T₂ < T₁)` (`eq:5.1`), ML (`eq:5.2`–`eq:5.5`) and MPS (`eq:5.6`–`eq:5.8`),
multicomponent `R_{c,k}` (`eq:5.9`), ML (`eq:5.10`–`eq:5.13`), MPS (`eq:5.14`–`eq:5.15`), and a
concrete non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2504_12307

private alias instProb := isProbabilityMeasure_pgdusIWMeasure
private alias instNull := nullSingletonClass_pgdusIWMeasure

private lemma cdf_pgdusIWMeasure_eq_base_rpow {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) (t : ℝ) :
    cdf (pgdusIWMeasure lam θ γ) t = cdf (pgdusIWMeasure lam θ 1) t ^ γ := by
  rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t,
    cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ one_pos t]
  by_cases ht : 0 < t
  · rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht, hlam, hθ, hγ⟩ h),
      pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht, hlam, hθ, one_pos⟩ h), rpow_one]
  · rw [pgdusIWCDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ht),
      pgdusIWCDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ht), zero_rpow hγ.ne']
private lemma sum_fin_mul_eq_sum_sum {N k : ℕ} (f : Fin N → Fin k → ℝ) :
    ∑ idx : Fin (N * k), f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 =
      ∑ j, ∑ l, f j l :=
  (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin k ↦ f p.1 p.2).trans
    (Fintype.sum_prod_type _)
private lemma prod_fin_mul_eq_prod_prod {N k : ℕ} (f : Fin N → Fin k → ℝ) :
    ∏ idx : Fin (N * k), f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 =
      ∏ j, ∏ l, f j l :=
  (Equiv.prod_comp finProdFinEquiv.symm fun p : Fin N × Fin k ↦ f p.1 p.2).trans
    (Fintype.prod_prod_type _)
private lemma isMaxOn_prod_add {f g : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hf : IsMaxOn f (Ioi 0) x₀) (hg : IsMaxOn g (Ioi 0) y₀) :
    IsMaxOn (fun p : ℝ × ℝ ↦ f p.1 + g p.2) (Ioi 0 ×ˢ Ioi 0) (x₀, y₀) :=
  fun _ hp ↦ add_le_add (hf hp.1) (hg hp.2)
private lemma existsUnique_isMaxOn_prod_add {f g : ℝ → ℝ} {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioi 0)
    (hy₀ : y₀ ∈ Ioi 0) (hf : ∃! x ∈ Ioi 0, IsMaxOn f (Ioi 0) x)
    (hg : ∃! y ∈ Ioi 0, IsMaxOn g (Ioi 0) y)
    (hfx₀ : IsMaxOn f (Ioi 0) x₀) (hgy₀ : IsMaxOn g (Ioi 0) y₀) :
    ∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦ f p.1 + g p.2) (Ioi 0 ×ˢ Ioi 0) p := by
  refine ⟨(x₀, y₀), ⟨⟨hx₀, hy₀⟩, isMaxOn_prod_add hfx₀ hgy₀⟩, fun p ⟨hp, hmax⟩ ↦ ?_⟩
  have hmf : IsMaxOn f (Ioi 0) p.1 := fun x hx ↦ le_of_add_le_add_right (@hmax (x, p.2) ⟨hx, hp.2⟩)
  have hmg : IsMaxOn g (Ioi 0) p.2 := fun y hy ↦ le_of_add_le_add_left (@hmax (p.1, y) ⟨hp.1, hy⟩)
  rcases hf with ⟨_, _, hf_u⟩; rcases hg with ⟨_, _, hg_u⟩
  exact Prod.ext ((hf_u p.1 ⟨hp.1, hmf⟩).trans (hf_u x₀ ⟨hx₀, hfx₀⟩).symm)
    ((hg_u p.2 ⟨hp.2, hmg⟩).trans (hg_u y₀ ⟨hy₀, hgy₀⟩).symm)
private lemma isMaxOn_iff_of_log_eq {α : Type*} (S : Set α) {L logL : α → ℝ}
    (hpos : ∀ p ∈ S, 0 < L p) (hlog : ∀ p ∈ S, logL p = log (L p)) (p₀ : α) (hp₀ : p₀ ∈ S) :
    IsMaxOn L S p₀ ↔ IsMaxOn logL S p₀ := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · change logL p ≤ logL p₀; rw [hlog p hp, hlog p₀ hp₀]; exact log_le_log (hpos p hp) (h hp)
  · change L p ≤ L p₀
    rw [← log_le_log_iff (hpos p hp) (hpos p₀ hp₀), ← hlog p hp, ← hlog p₀ hp₀]; exact h hp
private lemma existsUnique_isMaxOn_of_log_eq {α : Type*} (S : Set α) {L logL : α → ℝ}
    (hpos : ∀ p ∈ S, 0 < L p) (hlog : ∀ p ∈ S, logL p = log (L p))
    (huniq : ∃! p ∈ S, IsMaxOn logL S p) : ∃! p ∈ S, IsMaxOn L S p := by
  obtain ⟨p₀, ⟨hp₀, hmax₀⟩, h⟩ := huniq
  exact ⟨p₀, ⟨hp₀, (isMaxOn_iff_of_log_eq S hpos hlog p₀ hp₀).mpr hmax₀⟩,
    fun p ⟨hp, hmax⟩ ↦ h p ⟨hp, (isMaxOn_iff_of_log_eq S hpos hlog p hp).mp hmax⟩⟩

/-! ### Section 5.1: Single-component stress--strength reliability `R = P(T₂ < T₁)` -/

/-- Single-component reliability `R = P(T₂ < T₁)` for `PGDUS-IW(λ, θ, γ₁)` and `(λ, θ, γ₂)`. -/
def pgdusIWStressStrength (lam θ γ₁ γ₂ : ℝ) : ℝ :=
  stressStrengthMeasure (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂)
/-- Function-level unfolding of `pgdusIWStressStrength`. -/
theorem pgdusIWStressStrength_def (lam θ γ₁ : ℝ) : pgdusIWStressStrength lam θ γ₁ =
    fun γ₂ ↦ stressStrengthMeasure (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂) := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrength`. -/
@[simp] theorem pgdusIWStressStrength_apply (lam θ γ₁ γ₂ : ℝ) : pgdusIWStressStrength lam θ γ₁ γ₂ =
    stressStrengthMeasure (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂) := by rfl

/-- Nonnegativity of `pgdusIWStressStrength`. -/
theorem pgdusIWStressStrength_nonneg (lam θ γ₁ γ₂ : ℝ) : 0 ≤ pgdusIWStressStrength lam θ γ₁ γ₂ :=
  stressStrengthMeasure_nonneg _ _
/-- Upper bound `pgdusIWStressStrength ≤ 1` for positive parameters. -/
theorem pgdusIWStressStrength_le_one {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : pgdusIWStressStrength lam θ γ₁ γ₂ ≤ 1 := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact stressStrengthMeasure_le_one _ _

/-- Integral representation `R = ∫ t, f_{T₁}(t) F_{T₂}(t) dt` over `ℝ`. -/
theorem pgdusIWStressStrength_eq_integral {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : pgdusIWStressStrength lam θ γ₁ γ₂ =
      ∫ t : ℝ, pgdusIWPDFReal lam θ γ₁ t * pgdusIWCDF lam θ γ₂ t := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂; let _ := instNull hlam hθ hγ₂
  rw [pgdusIWStressStrength_apply, stressStrengthMeasure_eq_integral_mul_cdf _ _
    (pgdusIWMeasure_eq_withDensity hlam hθ hγ₁) (measurable_pgdusIWPDFReal lam θ γ₁).aemeasurable
    (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ₁))]
  exact integral_congr_ae (ae_of_all _ fun t ↦
    by dsimp only; rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ₂ t])

/-- Closed-form single-component reliability `R = γ₁ / (γ₁ + γ₂)` (`eq:5.1`). -/
theorem pgdusIWStressStrength_eq {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : pgdusIWStressStrength lam θ γ₁ γ₂ = γ₁ / (γ₁ + γ₂) := by
  let _ := instProb hlam hθ one_pos; let _ := instNull hlam hθ one_pos
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact stressStrengthMeasure_lehmann_power (μ₀ := pgdusIWMeasure lam θ 1) hγ₁ hγ₂
    (cdf_pgdusIWMeasure_eq_base_rpow hlam hθ hγ₁) (cdf_pgdusIWMeasure_eq_base_rpow hlam hθ hγ₂)

/-! ### Section 5.1.1: Maximum likelihood estimation of `R` -/

/-- Joint two-sample likelihood `L(λ, θ, γ₁, γ₂ | t₁, t₂)` for `PGDUS-IW` strength and stress. -/
def pgdusIWStressStrengthLikelihood {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) :
    ℝ := pgdusIWLikelihood lam θ γ₁ t₁ * pgdusIWLikelihood lam θ γ₂ t₂
/-- Function-level unfolding of `pgdusIWStressStrengthLikelihood`. -/
theorem pgdusIWStressStrengthLikelihood_def {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWStressStrengthLikelihood (N := N) (M := M) lam θ γ₁ γ₂ = fun t₁ t₂ ↦
      pgdusIWLikelihood lam θ γ₁ t₁ * pgdusIWLikelihood lam θ γ₂ t₂ := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrengthLikelihood`. -/
@[simp] theorem pgdusIWStressStrengthLikelihood_apply {N M : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) : pgdusIWStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂ =
      pgdusIWLikelihood lam θ γ₁ t₁ * pgdusIWLikelihood lam θ γ₂ t₂ := by rfl

/-- Strict positivity of `pgdusIWStressStrengthLikelihood` on positive parameters and data. -/
theorem pgdusIWStressStrengthLikelihood_pos {N M : ℕ} {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁ : ∀ i, 0 < t₁ i) (ht₂ : ∀ j, 0 < t₂ j) :
    0 < pgdusIWStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂ :=
  mul_pos (pgdusIWLikelihood_pos hlam hθ hγ₁ ht₁) (pgdusIWLikelihood_pos hlam hθ hγ₂ ht₂)

/-- Joint two-sample log-likelihood `ln L(λ, θ, γ₁, γ₂ | t₁, t₂)` (`eq:5.2`). -/
def pgdusIWStressStrengthLogLikelihood {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → ℝ)
    (t₂ : Fin M → ℝ) : ℝ := ↑N * log γ₁ + ↑M * log γ₂ + (↑N + ↑M) * (log lam + lam * log θ) -
  (↑N * γ₁ + ↑M * γ₂) * log (exp 1 - 1) - (lam + 1) * (∑ i, log (t₁ i) + ∑ j, log (t₂ j)) -
  ∑ i, (t₁ i / θ) ^ (-lam) - ∑ j, (t₂ j / θ) ^ (-lam) + ∑ i, exp (-(t₁ i / θ) ^ (-lam)) +
  ∑ j, exp (-(t₂ j / θ) ^ (-lam)) + (γ₁ - 1) * ∑ i, log (exp (exp (-(t₁ i / θ) ^ (-lam))) - 1) +
  (γ₂ - 1) * ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1)
/-- Function-level unfolding of `pgdusIWStressStrengthLogLikelihood`. -/
theorem pgdusIWStressStrengthLogLikelihood_def {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWStressStrengthLogLikelihood (N := N) (M := M) lam θ γ₁ γ₂ = fun t₁ t₂ ↦
    ↑N * log γ₁ + ↑M * log γ₂ + (↑N + ↑M) * (log lam + lam * log θ) -
    (↑N * γ₁ + ↑M * γ₂) * log (exp 1 - 1) - (lam + 1) * (∑ i, log (t₁ i) + ∑ j, log (t₂ j)) -
    ∑ i, (t₁ i / θ) ^ (-lam) - ∑ j, (t₂ j / θ) ^ (-lam) + ∑ i, exp (-(t₁ i / θ) ^ (-lam)) +
    ∑ j, exp (-(t₂ j / θ) ^ (-lam)) + (γ₁ - 1) * ∑ i, log (exp (exp (-(t₁ i / θ) ^ (-lam))) - 1) +
    (γ₂ - 1) * ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1) := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrengthLogLikelihood`. -/
@[simp] theorem pgdusIWStressStrengthLogLikelihood_apply {N M : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) : pgdusIWStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ =
    ↑N * log γ₁ + ↑M * log γ₂ + (↑N + ↑M) * (log lam + lam * log θ) -
    (↑N * γ₁ + ↑M * γ₂) * log (exp 1 - 1) - (lam + 1) * (∑ i, log (t₁ i) + ∑ j, log (t₂ j)) -
    ∑ i, (t₁ i / θ) ^ (-lam) - ∑ j, (t₂ j / θ) ^ (-lam) + ∑ i, exp (-(t₁ i / θ) ^ (-lam)) +
    ∑ j, exp (-(t₂ j / θ) ^ (-lam)) + (γ₁ - 1) * ∑ i, log (exp (exp (-(t₁ i / θ) ^ (-lam))) - 1) +
    (γ₂ - 1) * ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1) := by rfl

/-- Separable decomposition of `pgdusIWStressStrengthLogLikelihood`. -/
theorem pgdusIWStressStrengthLogLikelihood_eq_add {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → ℝ)
    (t₂ : Fin M → ℝ) : pgdusIWStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ =
      pgdusIWLogLikelihood lam θ γ₁ t₁ + pgdusIWLogLikelihood lam θ γ₂ t₂ := by
  rw [pgdusIWStressStrengthLogLikelihood_apply, pgdusIWLogLikelihood_apply,
    pgdusIWLogLikelihood_apply]; ring
/-- Agreement between `pgdusIWStressStrengthLogLikelihood` and `log` of likelihood. -/
theorem pgdusIWStressStrengthLogLikelihood_eq_log_likelihood {N M : ℕ} {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → ℝ}
    {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i) (ht₂ : ∀ j, 0 < t₂ j) :
    pgdusIWStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ =
      log (pgdusIWStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂) := by
  rw [pgdusIWStressStrengthLogLikelihood_eq_add, pgdusIWStressStrengthLikelihood_apply,
    log_mul (pgdusIWLikelihood_pos hlam hθ hγ₁ ht₁).ne' (pgdusIWLikelihood_pos hlam hθ hγ₂ ht₂).ne',
    pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ₁ ht₁,
    pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ₂ ht₂]

/-- Two-sample MLE `R̂^{MLE}` of the single-component reliability `R` (`eq:5.5`). -/
def pgdusIWStressStrengthMLE {N M : ℕ} (lam θ : ℝ) (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) : ℝ :=
  pgdusIWGamMLE lam θ t₁ / (pgdusIWGamMLE lam θ t₁ + pgdusIWGamMLE lam θ t₂)
/-- Function-level unfolding of `pgdusIWStressStrengthMLE`. -/
theorem pgdusIWStressStrengthMLE_def {N M : ℕ} (lam θ : ℝ) :
    pgdusIWStressStrengthMLE (N := N) (M := M) lam θ = fun t₁ t₂ ↦
      pgdusIWGamMLE lam θ t₁ / (pgdusIWGamMLE lam θ t₁ + pgdusIWGamMLE lam θ t₂) := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrengthMLE`. -/
@[simp] theorem pgdusIWStressStrengthMLE_apply {N M : ℕ} (lam θ : ℝ) (t₁ : Fin N → ℝ)
    (t₂ : Fin M → ℝ) : pgdusIWStressStrengthMLE lam θ t₁ t₂ =
      pgdusIWGamMLE lam θ t₁ / (pgdusIWGamMLE lam θ t₁ + pgdusIWGamMLE lam θ t₂) := by rfl

/-- `pgdusIWStressStrengthMLE` lies strictly in `(0, 1)` for nonempty positive samples. -/
theorem pgdusIWStressStrengthMLE_mem_Ioo {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i) (ht₂ : ∀ j, 0 < t₂ j) :
    pgdusIWStressStrengthMLE lam θ t₁ t₂ ∈ Ioo (0 : ℝ) 1 := by
  have hg₁ := pgdusIWGamMLE_pos hN lam hθ ht₁; have hg₂ := pgdusIWGamMLE_pos hM lam hθ ht₂
  exact ⟨div_pos hg₁ (add_pos hg₁ hg₂),
    (div_lt_one (add_pos hg₁ hg₂)).mpr (lt_add_of_pos_right _ hg₂)⟩
/-- Plug-in representation `pgdusIWStressStrengthMLE = pgdusIWStressStrength` at the MLEs. -/
theorem pgdusIWStressStrengthMLE_eq_stressStrength {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) : pgdusIWStressStrengthMLE lam θ t₁ t₂ =
      pgdusIWStressStrength lam θ (pgdusIWGamMLE lam θ t₁) (pgdusIWGamMLE lam θ t₂) := by
  rw [pgdusIWStressStrengthMLE_apply, pgdusIWStressStrength_eq hlam hθ
    (pgdusIWGamMLE_pos hN lam hθ ht₁) (pgdusIWGamMLE_pos hM lam hθ ht₂)]

/-- `(pgdusIWGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂)` globally maximizes log-likelihood. -/
theorem isMaxOn_pgdusIWStressStrengthLogLikelihood {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (lam : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) : IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWStressStrengthLogLikelihood lam θ
      p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) (pgdusIWGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂) := by
  simpa only [pgdusIWStressStrengthLogLikelihood_eq_add] using
    isMaxOn_prod_add (isMaxOn_pgdusIWGamMLE hN lam hθ ht₁) (isMaxOn_pgdusIWGamMLE hM lam hθ ht₂)
/-- Unique joint global maximizer of `pgdusIWStressStrengthLogLikelihood` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_isMaxOn_pgdusIWStressStrengthLogLikelihood {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (lam : ℝ) {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) : ∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWStressStrengthLogLikelihood lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p := by
  simpa only [pgdusIWStressStrengthLogLikelihood_eq_add] using existsUnique_isMaxOn_prod_add
    (pgdusIWGamMLE_pos hN lam hθ ht₁) (pgdusIWGamMLE_pos hM lam hθ ht₂)
    (existsUnique_isMaxOn_pgdusIWLogLikelihood_gam hN lam hθ ht₁)
    (existsUnique_isMaxOn_pgdusIWLogLikelihood_gam hM lam hθ ht₂)
    (isMaxOn_pgdusIWGamMLE hN lam hθ ht₁) (isMaxOn_pgdusIWGamMLE hM lam hθ ht₂)

/-- `(pgdusIWGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂)` globally maximizes likelihood. -/
theorem isMaxOn_pgdusIWStressStrengthLikelihood {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) : IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWStressStrengthLikelihood lam θ
      p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) (pgdusIWGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂) :=
  (isMaxOn_iff_of_log_eq (Ioi 0 ×ˢ Ioi 0)
    (fun _ hp ↦ pgdusIWStressStrengthLikelihood_pos hlam hθ hp.1 hp.2 ht₁ ht₂)
    (fun _ hp ↦ pgdusIWStressStrengthLogLikelihood_eq_log_likelihood hlam hθ hp.1 hp.2 ht₁ ht₂)
    (pgdusIWGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂)
    ⟨pgdusIWGamMLE_pos hN lam hθ ht₁, pgdusIWGamMLE_pos hM lam hθ ht₂⟩).mpr
    (isMaxOn_pgdusIWStressStrengthLogLikelihood hN hM lam hθ ht₁ ht₂)
/-- Unique joint global maximizer of `pgdusIWStressStrengthLikelihood` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_isMaxOn_pgdusIWStressStrengthLikelihood {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁ : ∀ i, 0 < t₁ i) (ht₂ : ∀ j, 0 < t₂ j) : ∃! p ∈ Ioi 0 ×ˢ Ioi 0,
      IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWStressStrengthLikelihood lam θ p.1 p.2 t₁ t₂)
        (Ioi 0 ×ˢ Ioi 0) p :=
  existsUnique_isMaxOn_of_log_eq (Ioi 0 ×ˢ Ioi 0)
    (fun _ hq ↦ pgdusIWStressStrengthLikelihood_pos hlam hθ hq.1 hq.2 ht₁ ht₂)
    (fun _ hq ↦ pgdusIWStressStrengthLogLikelihood_eq_log_likelihood hlam hθ hq.1 hq.2 ht₁ ht₂)
    (existsUnique_isMaxOn_pgdusIWStressStrengthLogLikelihood hN hM lam hθ ht₁ ht₂)

/-- Vanishing score derivative of `pgdusIWStressStrengthLogLikelihood` wrt `γ₁` at `γ̂₁^{MLE}`. -/
theorem deriv_pgdusIWStressStrengthLogLikelihood_gam₁ {N M : ℕ} (hN : 0 < N) (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (γ₂ : ℝ) {t₁ : Fin N → ℝ} (ht₁ : ∀ i, 0 < t₁ i) (t₂ : Fin M → ℝ) : deriv (fun γ₁ ↦
      pgdusIWStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂) (pgdusIWGamMLE lam θ t₁) = 0 := by
  simp_rw [pgdusIWStressStrengthLogLikelihood_eq_add]; rw [deriv_add_const]
  exact deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero hN lam hθ ht₁
/-- Vanishing score derivative of `pgdusIWStressStrengthLogLikelihood` wrt `γ₂` at `γ̂₂^{MLE}`. -/
theorem deriv_pgdusIWStressStrengthLogLikelihood_gam₂ {N M : ℕ} (hM : 0 < M) (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (γ₁ : ℝ) (t₁ : Fin N → ℝ) {t₂ : Fin M → ℝ} (ht₂ : ∀ j, 0 < t₂ j) : deriv (fun γ₂ ↦
      pgdusIWStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂) (pgdusIWGamMLE lam θ t₂) = 0 := by
  simp_rw [pgdusIWStressStrengthLogLikelihood_eq_add]; rw [deriv_const_add]
  exact deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero hM lam hθ ht₂

/-- Partial derivative of `pgdusIWStressStrengthLogLikelihood` wrt `λ > 0`. -/
theorem hasDerivAt_pgdusIWStressStrengthLogLikelihood_lam {N M : ℕ} {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (γ₁ γ₂ : ℝ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) : HasDerivAt (fun x ↦ pgdusIWStressStrengthLogLikelihood x θ γ₁ γ₂ t₁ t₂)
      ((↑N + ↑M) / lam + (↑N + ↑M) * log θ - (∑ i, log (t₁ i) + ∑ j, log (t₂ j)) +
        ∑ i, (t₁ i / θ) ^ (-lam) * log (t₁ i / θ) + ∑ j, (t₂ j / θ) ^ (-lam) * log (t₂ j / θ) +
        ∑ i, exp (-(t₁ i / θ) ^ (-lam)) * (t₁ i / θ) ^ (-lam) * log (t₁ i / θ) +
        ∑ j, exp (-(t₂ j / θ) ^ (-lam)) * (t₂ j / θ) ^ (-lam) * log (t₂ j / θ) +
        (γ₁ - 1) * ∑ i, exp (exp (-(t₁ i / θ) ^ (-lam))) * exp (-(t₁ i / θ) ^ (-lam)) *
          (t₁ i / θ) ^ (-lam) * log (t₁ i / θ) / (exp (exp (-(t₁ i / θ) ^ (-lam))) - 1) +
        (γ₂ - 1) * ∑ j, exp (exp (-(t₂ j / θ) ^ (-lam))) * exp (-(t₂ j / θ) ^ (-lam)) *
          (t₂ j / θ) ^ (-lam) * log (t₂ j / θ) / (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1)) lam := by
  refine (((hasDerivAt_pgdusIWLogLikelihood_lam hlam hθ γ₁ ht₁).add
    (hasDerivAt_pgdusIWLogLikelihood_lam hlam hθ γ₂ ht₂)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [pgdusIWStressStrengthLogLikelihood_eq_add])
/-- Partial derivative of `pgdusIWStressStrengthLogLikelihood` wrt `θ > 0`. -/
theorem hasDerivAt_pgdusIWStressStrengthLogLikelihood_theta {N M : ℕ} (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (γ₁ γ₂ : ℝ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁ : ∀ i, 0 < t₁ i)
    (ht₂ : ∀ j, 0 < t₂ j) :
    HasDerivAt (fun x ↦ pgdusIWStressStrengthLogLikelihood lam x γ₁ γ₂ t₁ t₂)
      ((↑N + ↑M) * lam / θ - (lam / θ) * (∑ i, (t₁ i / θ) ^ (-lam) + ∑ j, (t₂ j / θ) ^ (-lam)) -
        (lam / θ) * (∑ i, exp (-(t₁ i / θ) ^ (-lam)) * (t₁ i / θ) ^ (-lam) +
          ∑ j, exp (-(t₂ j / θ) ^ (-lam)) * (t₂ j / θ) ^ (-lam)) -
        (γ₁ - 1) * (lam / θ) * ∑ i, exp (exp (-(t₁ i / θ) ^ (-lam))) * exp (-(t₁ i / θ) ^ (-lam)) *
          (t₁ i / θ) ^ (-lam) / (exp (exp (-(t₁ i / θ) ^ (-lam))) - 1) -
        (γ₂ - 1) * (lam / θ) * ∑ j, exp (exp (-(t₂ j / θ) ^ (-lam))) * exp (-(t₂ j / θ) ^ (-lam)) *
          (t₂ j / θ) ^ (-lam) / (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1)) θ := by
  refine (((hasDerivAt_pgdusIWLogLikelihood_theta lam hθ γ₁ ht₁).add
    (hasDerivAt_pgdusIWLogLikelihood_theta lam hθ γ₂ ht₂)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [pgdusIWStressStrengthLogLikelihood_eq_add])

/-! ### Section 5.1.2: Maximum product of spacings estimation of `R` -/

/-- Joint log-product-of-spacings objective `ln PS(λ, θ, γ₁, γ₂)` (`eq:5.6`–`eq:5.7`). -/
def pgdusIWStressStrengthLogPS {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) : ℝ :=
  pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂
/-- Function-level unfolding of `pgdusIWStressStrengthLogPS`. -/
theorem pgdusIWStressStrengthLogPS_def {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWStressStrengthLogPS (N := N) (M := M) lam θ γ₁ γ₂ = fun t₁ t₂ ↦
      pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂ := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrengthLogPS`. -/
@[simp] theorem pgdusIWStressStrengthLogPS_apply {N M : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → ℝ)
    (t₂ : Fin M → ℝ) : pgdusIWStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂ =
      pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂ := by rfl

/-- Expanded closed form of `pgdusIWStressStrengthLogPS` (`eq:5.7`) for ordered positive samples. -/
theorem pgdusIWStressStrengthLogPS_eq_expanded {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i)
    (ht₂_mono : StrictMono t₂) (ht₂_pos : ∀ j, 0 < t₂ j) :
    pgdusIWStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂ = (↑N + 1 : ℝ)⁻¹ *
      (γ₁ * log (exp (exp (-(t₁ ⟨0, hN⟩ / θ) ^ (-lam))) - 1) +
        log ((exp 1 - 1) ^ γ₁ - (exp (exp (-(t₁ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ /
          θ) ^ (-lam))) - 1) ^ γ₁) + ∑ i : Fin (N - 1), log ((exp (exp (-(t₁ ⟨(i : ℕ) + 1,
            Nat.add_lt_of_lt_sub i.isLt⟩ / θ) ^ (-lam))) - 1) ^ γ₁ - (exp (exp (-(t₁ ⟨(i : ℕ),
            i.isLt.trans (Nat.sub_lt hN zero_lt_one)⟩ / θ) ^ (-lam))) - 1) ^ γ₁) -
        (↑N + 1 : ℝ) * γ₁ * log (exp 1 - 1)) +
      (↑M + 1 : ℝ)⁻¹ * (γ₂ * log (exp (exp (-(t₂ ⟨0, hM⟩ / θ) ^ (-lam))) - 1) +
        log ((exp 1 - 1) ^ γ₂ - (exp (exp (-(t₂ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ /
          θ) ^ (-lam))) - 1) ^ γ₂) + ∑ j : Fin (M - 1), log ((exp (exp (-(t₂ ⟨(j : ℕ) + 1,
            Nat.add_lt_of_lt_sub j.isLt⟩ / θ) ^ (-lam))) - 1) ^ γ₂ - (exp (exp (-(t₂ ⟨(j : ℕ),
            j.isLt.trans (Nat.sub_lt hM zero_lt_one)⟩ / θ) ^ (-lam))) - 1) ^ γ₂) -
        (↑M + 1 : ℝ) * γ₂ * log (exp 1 - 1)) := by
  rw [pgdusIWStressStrengthLogPS_apply,
    pgdusIWLogProductOfSpacings_eq_expanded hlam hθ hγ₁ hN ht₁_mono ht₁_pos,
    pgdusIWLogProductOfSpacings_eq_expanded hlam hθ hγ₂ hM ht₂_mono ht₂_pos]

/-- Two-sample MPSE `R̂^{MPSE}` of the single-component reliability `R` (`eq:5.8`). -/
def pgdusIWStressStrengthMPSE {N M : ℕ} (lam θ : ℝ) (t₁ : Fin N → ℝ) (t₂ : Fin M → ℝ) : ℝ :=
  pgdusIWGamMPSE lam θ t₁ / (pgdusIWGamMPSE lam θ t₁ + pgdusIWGamMPSE lam θ t₂)
/-- Function-level unfolding of `pgdusIWStressStrengthMPSE`. -/
theorem pgdusIWStressStrengthMPSE_def {N M : ℕ} (lam θ : ℝ) :
    pgdusIWStressStrengthMPSE (N := N) (M := M) lam θ = fun t₁ t₂ ↦
      pgdusIWGamMPSE lam θ t₁ / (pgdusIWGamMPSE lam θ t₁ + pgdusIWGamMPSE lam θ t₂) := by rfl
/-- Pointwise evaluation of `pgdusIWStressStrengthMPSE`. -/
@[simp] theorem pgdusIWStressStrengthMPSE_apply {N M : ℕ} (lam θ : ℝ) (t₁ : Fin N → ℝ)
    (t₂ : Fin M → ℝ) : pgdusIWStressStrengthMPSE lam θ t₁ t₂ =
      pgdusIWGamMPSE lam θ t₁ / (pgdusIWGamMPSE lam θ t₁ + pgdusIWGamMPSE lam θ t₂) := by rfl

/-- `pgdusIWStressStrengthMPSE` lies strictly in `(0, 1)` for nonempty ordered positive samples. -/
theorem pgdusIWStressStrengthMPSE_mem_Ioo {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁_mono : StrictMono t₁)
    (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂) (ht₂_pos : ∀ j, 0 < t₂ j) :
    pgdusIWStressStrengthMPSE lam θ t₁ t₂ ∈ Ioo (0 : ℝ) 1 := by
  have hg₁ := pgdusIWGamMPSE_pos hN hlam hθ ht₁_mono ht₁_pos
  have hg₂ := pgdusIWGamMPSE_pos hM hlam hθ ht₂_mono ht₂_pos
  exact ⟨div_pos hg₁ (add_pos hg₁ hg₂),
    (div_lt_one (add_pos hg₁ hg₂)).mpr (lt_add_of_pos_right _ hg₂)⟩
/-- Plug-in representation `pgdusIWStressStrengthMPSE = pgdusIWStressStrength` at the MPSEs. -/
theorem pgdusIWStressStrengthMPSE_eq_stressStrength {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : pgdusIWStressStrengthMPSE lam θ t₁ t₂ =
      pgdusIWStressStrength lam θ (pgdusIWGamMPSE lam θ t₁) (pgdusIWGamMPSE lam θ t₂) := by
  rw [pgdusIWStressStrengthMPSE_apply, pgdusIWStressStrength_eq hlam hθ
    (pgdusIWGamMPSE_pos hN hlam hθ ht₁_mono ht₁_pos)
    (pgdusIWGamMPSE_pos hM hlam hθ ht₂_mono ht₂_pos)]

/-- `(pgdusIWGamMPSE lam θ t₁, pgdusIWGamMPSE lam θ t₂)` globally maximizes `LogPS`. -/
theorem isMaxOn_pgdusIWStressStrengthLogPS {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ} (ht₁_mono : StrictMono t₁)
    (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂) (ht₂_pos : ∀ j, 0 < t₂ j) :
    IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWStressStrengthLogPS lam θ p.1 p.2 t₁ t₂)
      (Ioi 0 ×ˢ Ioi 0) (pgdusIWGamMPSE lam θ t₁, pgdusIWGamMPSE lam θ t₂) := by
  simpa only [pgdusIWStressStrengthLogPS_apply] using isMaxOn_prod_add
    (isMaxOn_pgdusIWGamMPSE hN hlam hθ ht₁_mono ht₁_pos)
    (isMaxOn_pgdusIWGamMPSE hM hlam hθ ht₂_mono ht₂_pos)
/-- Unique joint global maximizer of `pgdusIWStressStrengthLogPS` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_isMaxOn_pgdusIWStressStrengthLogPS {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : ∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWStressStrengthLogPS lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p := by
  simpa only [pgdusIWStressStrengthLogPS_apply] using existsUnique_isMaxOn_prod_add
    (pgdusIWGamMPSE_pos hN hlam hθ ht₁_mono ht₁_pos)
    (pgdusIWGamMPSE_pos hM hlam hθ ht₂_mono ht₂_pos)
    (existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam hN hlam hθ ht₁_mono ht₁_pos)
    (existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam hM hlam hθ ht₂_mono ht₂_pos)
    (isMaxOn_pgdusIWGamMPSE hN hlam hθ ht₁_mono ht₁_pos)
    (isMaxOn_pgdusIWGamMPSE hM hlam hθ ht₂_mono ht₂_pos)

/-- Vanishing score derivative of `pgdusIWStressStrengthLogPS` wrt `γ₁` at `γ̂₁^{MPSE}`. -/
theorem deriv_pgdusIWStressStrengthLogPS_gam₁ {N M : ℕ} (hN : 0 < N) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (γ₂ : ℝ) {t₁ : Fin N → ℝ} (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i)
    (t₂ : Fin M → ℝ) : deriv (fun γ₁ ↦ pgdusIWStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWGamMPSE lam θ t₁) = 0 := by
  simp_rw [pgdusIWStressStrengthLogPS_apply]; rw [deriv_add_const]
  exact deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero hN hlam hθ ht₁_mono ht₁_pos
/-- Vanishing score derivative of `pgdusIWStressStrengthLogPS` wrt `γ₂` at `γ̂₂^{MPSE}`. -/
theorem deriv_pgdusIWStressStrengthLogPS_gam₂ {N M : ℕ} (hM : 0 < M) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (γ₁ : ℝ) (t₁ : Fin N → ℝ) {t₂ : Fin M → ℝ} (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : deriv (fun γ₂ ↦ pgdusIWStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWGamMPSE lam θ t₂) = 0 := by
  simp_rw [pgdusIWStressStrengthLogPS_apply]; rw [deriv_const_add]
  exact deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero hM hlam hθ ht₂_mono ht₂_pos

/-- Differentiability of `pgdusIWStressStrengthLogPS` wrt `λ > 0`. -/
theorem differentiableAt_pgdusIWStressStrengthLogPS_lam {N M : ℕ} {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWStressStrengthLogPS x θ γ₁ γ₂ t₁ t₂) lam :=
  (differentiableAt_pgdusIWLogProductOfSpacings_lam hlam hθ hγ₁ ht₁_mono ht₁_pos).add
    (differentiableAt_pgdusIWLogProductOfSpacings_lam hlam hθ hγ₂ ht₂_mono ht₂_pos)
/-- Differentiability of `pgdusIWStressStrengthLogPS` wrt `θ > 0`. -/
theorem differentiableAt_pgdusIWStressStrengthLogPS_theta {N M : ℕ} {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → ℝ} {t₂ : Fin M → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWStressStrengthLogPS lam x γ₁ γ₂ t₁ t₂) θ :=
  (differentiableAt_pgdusIWLogProductOfSpacings_theta hlam hθ hγ₁ ht₁_mono ht₁_pos).add
    (differentiableAt_pgdusIWLogProductOfSpacings_theta hlam hθ hγ₂ ht₂_mono ht₂_pos)

/-! ### Section 5.2: Multicomponent `c`-out-of-`k` reliability `R_{c,k}` -/

/-- Multicomponent `c`-out-of-`k` reliability `R_{c,k}` for `PGDUS-IW` strengths and stress. -/
def pgdusIWMulticomponentStressStrength (c k : ℕ) (lam θ γ₁ γ₂ : ℝ) : ℝ :=
  multicomponentStressStrength c k (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂)
/-- Function-level unfolding of `pgdusIWMulticomponentStressStrength`. -/
theorem pgdusIWMulticomponentStressStrength_def (c k : ℕ) (lam θ γ₁ : ℝ) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ = fun γ₂ ↦
      multicomponentStressStrength c k (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂) := by rfl
/-- Pointwise evaluation of `pgdusIWMulticomponentStressStrength`. -/
@[simp] theorem pgdusIWMulticomponentStressStrength_apply (c k : ℕ) (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ =
      multicomponentStressStrength c k (pgdusIWMeasure lam θ γ₁) (pgdusIWMeasure lam θ γ₂) := by rfl

/-- Nonnegativity of `pgdusIWMulticomponentStressStrength`. -/
theorem pgdusIWMulticomponentStressStrength_nonneg (c k : ℕ) (lam θ γ₁ γ₂ : ℝ) :
    0 ≤ pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ :=
  multicomponentStressStrength_nonneg c k _ _
/-- Upper bound `pgdusIWMulticomponentStressStrength ≤ 1` for positive parameters. -/
theorem pgdusIWMulticomponentStressStrength_le_one (c k : ℕ) {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ ≤ 1 := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact multicomponentStressStrength_le_one c k _ _

/-- Zero-threshold specialization `R_{0,k} = 1` for positive parameters. -/
theorem pgdusIWMulticomponentStressStrength_zero_left (k : ℕ) {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    pgdusIWMulticomponentStressStrength 0 k lam θ γ₁ γ₂ = 1 := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact multicomponentStressStrength_zero_left k _ _
/-- Degenerate threshold `R_{c,k} = 0` when `k < c`. -/
theorem pgdusIWMulticomponentStressStrength_of_lt {c k : ℕ} (hck : k < c) (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ = 0 :=
  multicomponentStressStrength_of_lt hck _ _
/-- Single-component reduction `R_{1,1} = R` for positive parameters. -/
theorem pgdusIWMulticomponentStressStrength_one_one {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) : pgdusIWMulticomponentStressStrength 1 1 lam θ
      γ₁ γ₂ = pgdusIWStressStrength lam θ γ₁ γ₂ := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact multicomponentStressStrength_one_one _ _

/-- Binomial tail integral expansion of `R_{c,k}` wrt `pgdusIWMeasure lam θ γ₂`. -/
theorem pgdusIWMulticomponentStressStrength_eq_sum_integral (c k : ℕ) {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ = ∑ l ∈ Finset.Icc c k, (k.choose l : ℝ) *
      ∫ t, (1 - pgdusIWCDF lam θ γ₁ t) ^ l * pgdusIWCDF lam θ γ₁ t ^ (k - l)
        ∂pgdusIWMeasure lam θ γ₂ := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  rw [pgdusIWMulticomponentStressStrength_apply, multicomponentStressStrength_eq_sum_integral]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  dsimp only; rw [survivalFun_def, cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ₁ t]
/-- Series-system simplification `R_{1,k} = 1 - ∫ t, F_{T₁}(t)^k dF_{T₂}(t)`. -/
theorem pgdusIWMulticomponentStressStrength_one_eq (k : ℕ) {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    pgdusIWMulticomponentStressStrength 1 k lam θ γ₁ γ₂ =
      1 - ∫ t, pgdusIWCDF lam θ γ₁ t ^ k ∂pgdusIWMeasure lam θ γ₂ := by
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  rw [pgdusIWMulticomponentStressStrength_apply, multicomponentStressStrength_one_eq]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun t ↦
    by dsimp only; rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ₁ t]))

/-- Closed-form multicomponent `c`-out-of-`k` reliability `R_{c,k}` (`eq:5.9`). -/
theorem pgdusIWMulticomponentStressStrength_eq (c k : ℕ) {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    pgdusIWMulticomponentStressStrength c k lam θ γ₁ γ₂ =
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) *
        ((-1) ^ p * γ₂ / (γ₁ * ↑(k + p - l) + γ₂)) := by
  let _ := instProb hlam hθ one_pos; let _ := instNull hlam hθ one_pos
  let _ := instProb hlam hθ hγ₁; let _ := instProb hlam hθ hγ₂
  exact multicomponentStressStrength_lehmann_power c k (μ₀ := pgdusIWMeasure lam θ 1) hγ₁ hγ₂
    (cdf_pgdusIWMeasure_eq_base_rpow hlam hθ hγ₁) (cdf_pgdusIWMeasure_eq_base_rpow hlam hθ hγ₂)

/-! ### Section 5.2.1: Maximum likelihood estimation of `R_{c,k}` -/

/-- Joint multicomponent likelihood `L(λ, θ, γ₁, γ₂ | t₁, t₂)`. -/
def pgdusIWMultiStressStrengthLikelihood {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → Fin k → ℝ)
    (t₂ : Fin N → ℝ) : ℝ :=
  ∏ j : Fin N, (∏ l : Fin k, pgdusIWPDFReal lam θ γ₁ (t₁ j l)) * pgdusIWPDFReal lam θ γ₂ (t₂ j)
/-- Function-level unfolding of `pgdusIWMultiStressStrengthLikelihood`. -/
theorem pgdusIWMultiStressStrengthLikelihood_def {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWMultiStressStrengthLikelihood (N := N) (k := k) lam θ γ₁ γ₂ = fun t₁ t₂ ↦
      ∏ j, (∏ l, pgdusIWPDFReal lam θ γ₁ (t₁ j l)) * pgdusIWPDFReal lam θ γ₂ (t₂ j) := by rfl
/-- Pointwise evaluation of `pgdusIWMultiStressStrengthLikelihood`. -/
@[simp] theorem pgdusIWMultiStressStrengthLikelihood_apply {N k : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → Fin k → ℝ) (t₂ : Fin N → ℝ) :
    pgdusIWMultiStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂ =
      ∏ j, (∏ l, pgdusIWPDFReal lam θ γ₁ (t₁ j l)) * pgdusIWPDFReal lam θ γ₂ (t₂ j) := by rfl

/-- Product factorization of `pgdusIWMultiStressStrengthLikelihood` via flattened `Fin (N * k)`. -/
theorem pgdusIWMultiStressStrengthLikelihood_eq_mul {N k : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → Fin k → ℝ) (t₂ : Fin N → ℝ) :
    pgdusIWMultiStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂ = pgdusIWLikelihood lam θ γ₁
      (fun idx : Fin (N * k) ↦ t₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) *
      pgdusIWLikelihood lam θ γ₂ t₂ := by
  rw [pgdusIWMultiStressStrengthLikelihood_apply, pgdusIWLikelihood_apply,
    pgdusIWLikelihood_apply, Finset.prod_mul_distrib,
    prod_fin_mul_eq_prod_prod (fun j l ↦ pgdusIWPDFReal lam θ γ₁ (t₁ j l))]
/-- Strict positivity of `pgdusIWMultiStressStrengthLikelihood` on positive parameters and data. -/
theorem pgdusIWMultiStressStrengthLikelihood_pos {N k : ℕ} {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ}
    (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) :
    0 < pgdusIWMultiStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂ := by
  rw [pgdusIWMultiStressStrengthLikelihood_eq_mul]
  exact mul_pos (pgdusIWLikelihood_pos hlam hθ hγ₁ fun idx ↦
    ht₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    (pgdusIWLikelihood_pos hlam hθ hγ₂ ht₂)

/-- Joint multicomponent log-likelihood `ln L(λ, θ, γ₁, γ₂ | t₁, t₂)` (`eq:5.10`). -/
def pgdusIWMultiStressStrengthLogLikelihood {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin N → Fin k → ℝ)
    (t₂ : Fin N → ℝ) : ℝ := ↑N * ↑k * log γ₁ + ↑N * log γ₂ + ↑N * (↑k + 1) * (log lam + lam *
  log θ) - ↑N * (↑k * γ₁ + γ₂) * log (exp 1 - 1) - (lam + 1) * (∑ j, ∑ l, log (t₁ j l) + ∑ j,
  log (t₂ j)) - ∑ j, ∑ l, (t₁ j l / θ) ^ (-lam) - ∑ j, (t₂ j / θ) ^ (-lam) + ∑ j, ∑ l, exp
  (-(t₁ j l / θ) ^ (-lam)) + ∑ j, exp (-(t₂ j / θ) ^ (-lam)) + (γ₁ - 1) * ∑ j, ∑ l, log (exp
  (exp (-(t₁ j l / θ) ^ (-lam))) - 1) + (γ₂ - 1) * ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1)
/-- Function-level unfolding of `pgdusIWMultiStressStrengthLogLikelihood`. -/
theorem pgdusIWMultiStressStrengthLogLikelihood_def {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWMultiStressStrengthLogLikelihood (N := N) (k := k) lam θ γ₁ γ₂ = fun t₁ t₂ ↦ ↑N * ↑k *
    log γ₁ + ↑N * log γ₂ + ↑N * (↑k + 1) * (log lam + lam * log θ) - ↑N * (↑k * γ₁ + γ₂) *
    log (exp 1 - 1) - (lam + 1) * (∑ j, ∑ l, log (t₁ j l) + ∑ j, log (t₂ j)) - ∑ j, ∑ l,
    (t₁ j l / θ) ^ (-lam) - ∑ j, (t₂ j / θ) ^ (-lam) + ∑ j, ∑ l, exp (-(t₁ j l / θ) ^ (-lam)) +
    ∑ j, exp (-(t₂ j / θ) ^ (-lam)) + (γ₁ - 1) * ∑ j, ∑ l, log (exp (exp (-(t₁ j l / θ) ^
    (-lam))) - 1) + (γ₂ - 1) * ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1) := by rfl
/-- Pointwise evaluation of `pgdusIWMultiStressStrengthLogLikelihood`. -/
@[simp] theorem pgdusIWMultiStressStrengthLogLikelihood_apply {N k : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → Fin k → ℝ) (t₂ : Fin N → ℝ) :
    pgdusIWMultiStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ = ↑N * ↑k * log γ₁ + ↑N * log γ₂ +
    ↑N * (↑k + 1) * (log lam + lam * log θ) - ↑N * (↑k * γ₁ + γ₂) * log (exp 1 - 1) - (lam + 1) *
    (∑ j, ∑ l, log (t₁ j l) + ∑ j, log (t₂ j)) - ∑ j, ∑ l, (t₁ j l / θ) ^ (-lam) - ∑ j,
    (t₂ j / θ) ^ (-lam) + ∑ j, ∑ l, exp (-(t₁ j l / θ) ^ (-lam)) + ∑ j, exp (-(t₂ j / θ) ^
    (-lam)) + (γ₁ - 1) * ∑ j, ∑ l, log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1) + (γ₂ - 1) *
    ∑ j, log (exp (exp (-(t₂ j / θ) ^ (-lam))) - 1) := by rfl

/-- Separable decomposition of `pgdusIWMultiStressStrengthLogLikelihood` via flattened `t₁`. -/
theorem pgdusIWMultiStressStrengthLogLikelihood_eq_add {N k : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin N → Fin k → ℝ) (t₂ : Fin N → ℝ) :
    pgdusIWMultiStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ = pgdusIWLogLikelihood lam θ γ₁
      (fun idx : Fin (N * k) ↦ t₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) +
      pgdusIWLogLikelihood lam θ γ₂ t₂ := by
  rw [pgdusIWMultiStressStrengthLogLikelihood_apply, pgdusIWLogLikelihood_apply,
    pgdusIWLogLikelihood_apply, Nat.cast_mul, sum_fin_mul_eq_sum_sum (fun j l ↦ log (t₁ j l)),
    sum_fin_mul_eq_sum_sum (fun j l ↦ (t₁ j l / θ) ^ (-lam)),
    sum_fin_mul_eq_sum_sum (fun j l ↦ exp (-(t₁ j l / θ) ^ (-lam))),
    sum_fin_mul_eq_sum_sum (fun j l ↦ log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1))]; ring
/-- Agreement between `pgdusIWMultiStressStrengthLogLikelihood` and `log` of likelihood. -/
theorem pgdusIWMultiStressStrengthLogLikelihood_eq_log_likelihood {N k : ℕ} {lam θ γ₁ γ₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) {t₁ : Fin N → Fin k → ℝ}
    {t₂ : Fin N → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) :
    pgdusIWMultiStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂ =
      log (pgdusIWMultiStressStrengthLikelihood lam θ γ₁ γ₂ t₁ t₂) := by
  have htF : ∀ idx : Fin (N * k),
      0 < t₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := fun _ ↦ ht₁ _ _
  rw [pgdusIWMultiStressStrengthLogLikelihood_eq_add, pgdusIWMultiStressStrengthLikelihood_eq_mul,
    log_mul (pgdusIWLikelihood_pos hlam hθ hγ₁ htF).ne' (pgdusIWLikelihood_pos hlam hθ hγ₂ ht₂).ne',
    pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ₁ htF,
    pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ₂ ht₂]

/-- Multicomponent MLE `γ̂₁^{MLE}` (`eq:5.11`) from `N × k` component observations `t₁`. -/
def pgdusIWMultiGamMLE {N k : ℕ} (lam θ : ℝ) (t₁ : Fin N → Fin k → ℝ) : ℝ :=
  (↑N * ↑k) / (↑N * ↑k * log (exp 1 - 1) -
    ∑ j, ∑ l, log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1))
/-- Function-level unfolding of `pgdusIWMultiGamMLE`. -/
theorem pgdusIWMultiGamMLE_def {N k : ℕ} (lam θ : ℝ) : pgdusIWMultiGamMLE (N := N) (k := k) lam θ =
    fun t₁ ↦ (↑N * ↑k) / (↑N * ↑k * log (exp 1 - 1) -
      ∑ j, ∑ l, log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1)) := by rfl
/-- Pointwise evaluation of `pgdusIWMultiGamMLE`. -/
@[simp] theorem pgdusIWMultiGamMLE_apply {N k : ℕ} (lam θ : ℝ) (t₁ : Fin N → Fin k → ℝ) :
    pgdusIWMultiGamMLE lam θ t₁ = (↑N * ↑k) / (↑N * ↑k * log (exp 1 - 1) -
      ∑ j, ∑ l, log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1)) := by rfl

/-- Bridge identifying `pgdusIWMultiGamMLE` with `pgdusIWGamMLE` on flattened `Fin (N * k)`. -/
theorem pgdusIWMultiGamMLE_eq_pgdusIWGamMLE {N k : ℕ} (lam θ : ℝ) (t₁ : Fin N → Fin k → ℝ) :
    pgdusIWMultiGamMLE lam θ t₁ = pgdusIWGamMLE lam θ (fun idx : Fin (N * k) ↦
      t₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
  rw [pgdusIWMultiGamMLE_apply, pgdusIWGamMLE_apply, Nat.cast_mul,
    sum_fin_mul_eq_sum_sum (fun j l ↦ log (exp (exp (-(t₁ j l / θ) ^ (-lam))) - 1))]
/-- Strict positivity of `pgdusIWMultiGamMLE` for nonempty positive samples when `θ > 0`. -/
theorem pgdusIWMultiGamMLE_pos {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {t₁ : Fin N → Fin k → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l) : 0 < pgdusIWMultiGamMLE lam θ t₁ := by
  rw [pgdusIWMultiGamMLE_eq_pgdusIWGamMLE]
  exact pgdusIWGamMLE_pos (Nat.mul_pos hN hk) lam hθ fun _ ↦ ht₁ _ _

/-- Multicomponent MLE `R̂_{c,k}^{MLE}` (`eq:5.13`) plugging `eq:5.11` and `eq:5.12` into
`eq:5.9`. -/
def pgdusIWMultiStressStrengthMLE (c k : ℕ) {N : ℕ} (lam θ : ℝ) (t₁ : Fin N → Fin k → ℝ)
    (t₂ : Fin N → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) * ((-1) ^ p *
    pgdusIWGamMLE lam θ t₂ / (pgdusIWMultiGamMLE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMLE lam θ t₂))
/-- Function-level unfolding of `pgdusIWMultiStressStrengthMLE`. -/
theorem pgdusIWMultiStressStrengthMLE_def (c k : ℕ) {N : ℕ} (lam θ : ℝ) :
    pgdusIWMultiStressStrengthMLE (N := N) c k lam θ = fun t₁ t₂ ↦
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) *
        ((-1) ^ p * pgdusIWGamMLE lam θ t₂ /
          (pgdusIWMultiGamMLE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMLE lam θ t₂)) := by rfl
/-- Pointwise evaluation of `pgdusIWMultiStressStrengthMLE`. -/
@[simp] theorem pgdusIWMultiStressStrengthMLE_apply (c k : ℕ) {N : ℕ} (lam θ : ℝ)
    (t₁ : Fin N → Fin k → ℝ) (t₂ : Fin N → ℝ) : pgdusIWMultiStressStrengthMLE c k lam θ t₁ t₂ =
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) *
        ((-1) ^ p * pgdusIWGamMLE lam θ t₂ /
          (pgdusIWMultiGamMLE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMLE lam θ t₂)) := by rfl

/-- Plug-in identity `pgdusIWMultiStressStrengthMLE = pgdusIWMulticomponentStressStrength`. -/
theorem pgdusIWMultiStressStrengthMLE_eq_stressStrength (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ}
    (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) :
    pgdusIWMultiStressStrengthMLE c k lam θ t₁ t₂ = pgdusIWMulticomponentStressStrength c k lam θ
      (pgdusIWMultiGamMLE lam θ t₁) (pgdusIWGamMLE lam θ t₂) := by
  rw [pgdusIWMultiStressStrengthMLE_apply, pgdusIWMulticomponentStressStrength_eq c k hlam hθ
    (pgdusIWMultiGamMLE_pos hN hk lam hθ ht₁) (pgdusIWGamMLE_pos hN lam hθ ht₂)]

/-- Nonnegativity of `pgdusIWMultiStressStrengthMLE` for nonempty positive samples. -/
theorem pgdusIWMultiStressStrengthMLE_nonneg (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k) (lam : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l)
    (ht₂ : ∀ j, 0 < t₂ j) : 0 ≤ pgdusIWMultiStressStrengthMLE c k lam θ t₁ t₂ := by
  rw [pgdusIWMultiStressStrengthMLE_apply, ← pgdusIWMulticomponentStressStrength_eq c k one_pos
    one_pos (pgdusIWMultiGamMLE_pos hN hk lam hθ ht₁) (pgdusIWGamMLE_pos hN lam hθ ht₂)]
  exact pgdusIWMulticomponentStressStrength_nonneg c k 1 1 _ _
/-- Upper bound `pgdusIWMultiStressStrengthMLE ≤ 1` for nonempty positive samples. -/
theorem pgdusIWMultiStressStrengthMLE_le_one (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k) (lam : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l)
    (ht₂ : ∀ j, 0 < t₂ j) : pgdusIWMultiStressStrengthMLE c k lam θ t₁ t₂ ≤ 1 := by
  have hg₁ := pgdusIWMultiGamMLE_pos hN hk lam hθ ht₁; have hg₂ := pgdusIWGamMLE_pos hN lam hθ ht₂
  rw [pgdusIWMultiStressStrengthMLE_apply,
    ← pgdusIWMulticomponentStressStrength_eq c k one_pos one_pos hg₁ hg₂]
  exact pgdusIWMulticomponentStressStrength_le_one c k one_pos one_pos hg₁ hg₂

/-- Global maximization of `pgdusIWMultiStressStrengthLogLikelihood` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_pgdusIWMultiStressStrengthLogLikelihood {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (lam : ℝ) {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ}
    (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) : IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWMultiStressStrengthLogLikelihood lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0)
      (pgdusIWMultiGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂) := by
  simp only [pgdusIWMultiStressStrengthLogLikelihood_eq_add, pgdusIWMultiGamMLE_eq_pgdusIWGamMLE]
  exact isMaxOn_prod_add (isMaxOn_pgdusIWGamMLE (Nat.mul_pos hN hk) lam hθ fun _ ↦ ht₁ _ _)
    (isMaxOn_pgdusIWGamMLE hN lam hθ ht₂)
/-- Unique joint global maximizer of `pgdusIWMultiStressStrengthLogLikelihood`. -/
theorem existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogLikelihood {N k : ℕ} (hN : 0 < N)
    (hk : 0 < k) (lam : ℝ) {θ : ℝ} (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ}
    (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) : ∃! p ∈ Ioi 0 ×ˢ Ioi 0,
      IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWMultiStressStrengthLogLikelihood lam θ p.1 p.2 t₁ t₂)
        (Ioi 0 ×ˢ Ioi 0) p := by
  have htF : ∀ idx : Fin (N * k),
      0 < t₁ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := fun _ ↦ ht₁ _ _
  simpa only [pgdusIWMultiStressStrengthLogLikelihood_eq_add] using existsUnique_isMaxOn_prod_add
    (pgdusIWGamMLE_pos (Nat.mul_pos hN hk) lam hθ htF) (pgdusIWGamMLE_pos hN lam hθ ht₂)
    (existsUnique_isMaxOn_pgdusIWLogLikelihood_gam (Nat.mul_pos hN hk) lam hθ htF)
    (existsUnique_isMaxOn_pgdusIWLogLikelihood_gam hN lam hθ ht₂)
    (isMaxOn_pgdusIWGamMLE (Nat.mul_pos hN hk) lam hθ htF) (isMaxOn_pgdusIWGamMLE hN lam hθ ht₂)

/-- Global maximization of `pgdusIWMultiStressStrengthLikelihood` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_pgdusIWMultiStressStrengthLikelihood {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ} {t₂ : Fin N → ℝ}
    (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) : IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWMultiStressStrengthLikelihood lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0)
      (pgdusIWMultiGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂) :=
  (isMaxOn_iff_of_log_eq (Ioi 0 ×ˢ Ioi 0)
    (fun _ hp ↦ pgdusIWMultiStressStrengthLikelihood_pos hlam hθ hp.1 hp.2 ht₁ ht₂)
    (fun _ hp ↦ pgdusIWMultiStressStrengthLogLikelihood_eq_log_likelihood hlam hθ hp.1 hp.2 ht₁ ht₂)
    (pgdusIWMultiGamMLE lam θ t₁, pgdusIWGamMLE lam θ t₂)
    ⟨pgdusIWMultiGamMLE_pos hN hk lam hθ ht₁, pgdusIWGamMLE_pos hN lam hθ ht₂⟩).mpr
    (isMaxOn_pgdusIWMultiStressStrengthLogLikelihood hN hk lam hθ ht₁ ht₂)
/-- Unique joint global maximizer of `pgdusIWMultiStressStrengthLikelihood`. -/
theorem existsUnique_isMaxOn_pgdusIWMultiStressStrengthLikelihood {N k : ℕ} (hN : 0 < N)
    (hk : 0 < k) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin N → Fin k → ℝ}
    {t₂ : Fin N → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l) (ht₂ : ∀ j, 0 < t₂ j) :
    ∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWMultiStressStrengthLikelihood lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p :=
  existsUnique_isMaxOn_of_log_eq (Ioi 0 ×ˢ Ioi 0)
    (fun _ hq ↦ pgdusIWMultiStressStrengthLikelihood_pos hlam hθ hq.1 hq.2 ht₁ ht₂)
    (fun _ hq ↦ pgdusIWMultiStressStrengthLogLikelihood_eq_log_likelihood hlam hθ hq.1 hq.2 ht₁ ht₂)
    (existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogLikelihood hN hk lam hθ ht₁ ht₂)

/-- Vanishing score derivative of `pgdusIWMultiStressStrengthLogLikelihood` wrt `γ₁`. -/
theorem deriv_pgdusIWMultiStressStrengthLogLikelihood_gam₁ {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (lam : ℝ) {θ : ℝ} (hθ : 0 < θ) (γ₂ : ℝ) {t₁ : Fin N → Fin k → ℝ} (ht₁ : ∀ j l, 0 < t₁ j l)
    (t₂ : Fin N → ℝ) : deriv (fun γ₁ ↦ pgdusIWMultiStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWMultiGamMLE lam θ t₁) = 0 := by
  simp_rw [pgdusIWMultiStressStrengthLogLikelihood_eq_add]
  rw [deriv_add_const, pgdusIWMultiGamMLE_eq_pgdusIWGamMLE]
  exact deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero (Nat.mul_pos hN hk) lam hθ fun _ ↦ ht₁ _ _
/-- Vanishing score derivative of `pgdusIWMultiStressStrengthLogLikelihood` wrt `γ₂`. -/
theorem deriv_pgdusIWMultiStressStrengthLogLikelihood_gam₂ {N k : ℕ} (hN : 0 < N) (lam : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (γ₁ : ℝ) (t₁ : Fin N → Fin k → ℝ) {t₂ : Fin N → ℝ} (ht₂ : ∀ j, 0 < t₂ j) :
    deriv (fun γ₂ ↦ pgdusIWMultiStressStrengthLogLikelihood lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWGamMLE lam θ t₂) = 0 := by
  simp_rw [pgdusIWMultiStressStrengthLogLikelihood_eq_add]; rw [deriv_const_add]
  exact deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero hN lam hθ ht₂

/-! ### Section 5.2.2: Maximum product of spacings estimation of `R_{c,k}` -/

/-- Joint multicomponent log-PS objective `ln PS(λ, θ, γ₁, γ₂)` (`eq:5.14`). -/
def pgdusIWMultiStressStrengthLogPS {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) (t₁ : Fin (N * k) → ℝ)
    (t₂ : Fin N → ℝ) : ℝ :=
  pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂
/-- Function-level unfolding of `pgdusIWMultiStressStrengthLogPS`. -/
theorem pgdusIWMultiStressStrengthLogPS_def {N k : ℕ} (lam θ γ₁ γ₂ : ℝ) :
    pgdusIWMultiStressStrengthLogPS (N := N) (k := k) lam θ γ₁ γ₂ = fun t₁ t₂ ↦
      pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂ := by rfl
/-- Pointwise evaluation of `pgdusIWMultiStressStrengthLogPS`. -/
@[simp] theorem pgdusIWMultiStressStrengthLogPS_apply {N k : ℕ} (lam θ γ₁ γ₂ : ℝ)
    (t₁ : Fin (N * k) → ℝ) (t₂ : Fin N → ℝ) : pgdusIWMultiStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂ =
      pgdusIWLogProductOfSpacings lam θ γ₁ t₁ + pgdusIWLogProductOfSpacings lam θ γ₂ t₂ := by rfl

/-- Expanded closed form of `pgdusIWMultiStressStrengthLogPS` (`eq:5.14`). -/
theorem pgdusIWMultiStressStrengthLogPS_eq_expanded {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ γ₁ γ₂ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ} (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i)
    (ht₂_mono : StrictMono t₂) (ht₂_pos : ∀ j, 0 < t₂ j) :
    pgdusIWMultiStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂ = (↑(N * k) + 1 : ℝ)⁻¹ *
      (γ₁ * log (exp (exp (-(t₁ ⟨0, Nat.mul_pos hN hk⟩ / θ) ^ (-lam))) - 1) +
        log ((exp 1 - 1) ^ γ₁ - (exp (exp (-(t₁ ⟨N * k - 1, Nat.sub_lt (Nat.mul_pos hN hk)
          zero_lt_one⟩ / θ) ^ (-lam))) - 1) ^ γ₁) + ∑ i : Fin (N * k - 1), log ((exp (exp
            (-(t₁ ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ / θ) ^ (-lam))) - 1) ^ γ₁ -
          (exp (exp (-(t₁ ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt (Nat.mul_pos hN hk) zero_lt_one)⟩ /
            θ) ^ (-lam))) - 1) ^ γ₁) - (↑(N * k) + 1 : ℝ) * γ₁ * log (exp 1 - 1)) +
      (↑N + 1 : ℝ)⁻¹ * (γ₂ * log (exp (exp (-(t₂ ⟨0, hN⟩ / θ) ^ (-lam))) - 1) +
        log ((exp 1 - 1) ^ γ₂ - (exp (exp (-(t₂ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ /
          θ) ^ (-lam))) - 1) ^ γ₂) + ∑ j : Fin (N - 1), log ((exp (exp (-(t₂ ⟨(j : ℕ) + 1,
            Nat.add_lt_of_lt_sub j.isLt⟩ / θ) ^ (-lam))) - 1) ^ γ₂ - (exp (exp (-(t₂ ⟨(j : ℕ),
            j.isLt.trans (Nat.sub_lt hN zero_lt_one)⟩ / θ) ^ (-lam))) - 1) ^ γ₂) -
        (↑N + 1 : ℝ) * γ₂ * log (exp 1 - 1)) := by
  rw [pgdusIWMultiStressStrengthLogPS_apply,
    pgdusIWLogProductOfSpacings_eq_expanded hlam hθ hγ₁ (Nat.mul_pos hN hk) ht₁_mono ht₁_pos,
    pgdusIWLogProductOfSpacings_eq_expanded hlam hθ hγ₂ hN ht₂_mono ht₂_pos]

/-- Multicomponent MPSE `R̂_{c,k}^{MPSE}` (`eq:5.15`). -/
def pgdusIWMultiStressStrengthMPSE (c k : ℕ) {N : ℕ} (lam θ : ℝ) (t₁ : Fin (N * k) → ℝ)
    (t₂ : Fin N → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) * ((-1) ^ p *
    pgdusIWGamMPSE lam θ t₂ / (pgdusIWGamMPSE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMPSE lam θ t₂))
/-- Function-level unfolding of `pgdusIWMultiStressStrengthMPSE`. -/
theorem pgdusIWMultiStressStrengthMPSE_def (c k : ℕ) {N : ℕ} (lam θ : ℝ) :
    pgdusIWMultiStressStrengthMPSE (N := N) c k lam θ = fun t₁ t₂ ↦
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) *
        ((-1) ^ p * pgdusIWGamMPSE lam θ t₂ /
          (pgdusIWGamMPSE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMPSE lam θ t₂)) := by rfl
/-- Pointwise evaluation of `pgdusIWMultiStressStrengthMPSE`. -/
@[simp] theorem pgdusIWMultiStressStrengthMPSE_apply (c k : ℕ) {N : ℕ} (lam θ : ℝ)
    (t₁ : Fin (N * k) → ℝ) (t₂ : Fin N → ℝ) : pgdusIWMultiStressStrengthMPSE c k lam θ t₁ t₂ =
      ∑ l ∈ Finset.Icc c k, ∑ p ∈ Finset.range (l + 1), ↑(k.choose l) * ↑(l.choose p) *
        ((-1) ^ p * pgdusIWGamMPSE lam θ t₂ /
          (pgdusIWGamMPSE lam θ t₁ * ↑(k + p - l) + pgdusIWGamMPSE lam θ t₂)) := by rfl

/-- Plug-in identity `pgdusIWMultiStressStrengthMPSE = pgdusIWMulticomponentStressStrength`. -/
theorem pgdusIWMultiStressStrengthMPSE_eq_stressStrength (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : pgdusIWMultiStressStrengthMPSE c k lam θ t₁ t₂ =
      pgdusIWMulticomponentStressStrength c k lam θ
        (pgdusIWGamMPSE lam θ t₁) (pgdusIWGamMPSE lam θ t₂) := by
  rw [pgdusIWMultiStressStrengthMPSE_apply, pgdusIWMulticomponentStressStrength_eq c k hlam hθ
    (pgdusIWGamMPSE_pos (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos)
    (pgdusIWGamMPSE_pos hN hlam hθ ht₂_mono ht₂_pos)]

/-- Nonnegativity of `pgdusIWMultiStressStrengthMPSE` for nonempty ordered positive samples. -/
theorem pgdusIWMultiStressStrengthMPSE_nonneg (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : 0 ≤ pgdusIWMultiStressStrengthMPSE c k lam θ t₁ t₂ := by
  rw [pgdusIWMultiStressStrengthMPSE_eq_stressStrength c k hN hk hlam hθ ht₁_mono ht₁_pos ht₂_mono
    ht₂_pos]
  exact pgdusIWMulticomponentStressStrength_nonneg c k lam θ _ _
/-- Upper bound `pgdusIWMultiStressStrengthMPSE ≤ 1` for nonempty ordered positive samples. -/
theorem pgdusIWMultiStressStrengthMPSE_le_one (c k : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : pgdusIWMultiStressStrengthMPSE c k lam θ t₁ t₂ ≤ 1 := by
  have hg₁ := pgdusIWGamMPSE_pos (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos
  have hg₂ := pgdusIWGamMPSE_pos hN hlam hθ ht₂_mono ht₂_pos
  rw [pgdusIWMultiStressStrengthMPSE_eq_stressStrength c k hN hk hlam hθ ht₁_mono ht₁_pos ht₂_mono
    ht₂_pos]
  exact pgdusIWMulticomponentStressStrength_le_one c k hlam hθ hg₁ hg₂

/-- Global maximization of `pgdusIWMultiStressStrengthLogPS` on `(0, ∞) × (0, ∞)`. -/
theorem isMaxOn_pgdusIWMultiStressStrengthLogPS {N k : ℕ} (hN : 0 < N) (hk : 0 < k) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : IsMaxOn (fun p : ℝ × ℝ ↦ pgdusIWMultiStressStrengthLogPS lam θ
      p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) (pgdusIWGamMPSE lam θ t₁, pgdusIWGamMPSE lam θ t₂) := by
  simpa only [pgdusIWMultiStressStrengthLogPS_apply] using isMaxOn_prod_add
    (isMaxOn_pgdusIWGamMPSE (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos)
    (isMaxOn_pgdusIWGamMPSE hN hlam hθ ht₂_mono ht₂_pos)
/-- Unique joint global maximizer of `pgdusIWMultiStressStrengthLogPS` on `(0, ∞) × (0, ∞)`. -/
theorem existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogPS {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t₁ : Fin (N * k) → ℝ} {t₂ : Fin N → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (ht₂_mono : StrictMono t₂)
    (ht₂_pos : ∀ j, 0 < t₂ j) : ∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
      pgdusIWMultiStressStrengthLogPS lam θ p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p := by
  simpa only [pgdusIWMultiStressStrengthLogPS_apply] using existsUnique_isMaxOn_prod_add
    (pgdusIWGamMPSE_pos (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos)
    (pgdusIWGamMPSE_pos hN hlam hθ ht₂_mono ht₂_pos)
    (existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam
      (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos)
    (existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam hN hlam hθ ht₂_mono ht₂_pos)
    (isMaxOn_pgdusIWGamMPSE (Nat.mul_pos hN hk) hlam hθ ht₁_mono ht₁_pos)
    (isMaxOn_pgdusIWGamMPSE hN hlam hθ ht₂_mono ht₂_pos)

/-- Vanishing score derivative of `pgdusIWMultiStressStrengthLogPS` wrt `γ₁` at `γ̂₁^{MPSE}`. -/
theorem deriv_pgdusIWMultiStressStrengthLogPS_gam₁ {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (γ₂ : ℝ) {t₁ : Fin (N * k) → ℝ}
    (ht₁_mono : StrictMono t₁) (ht₁_pos : ∀ i, 0 < t₁ i) (t₂ : Fin N → ℝ) :
    deriv (fun γ₁ ↦ pgdusIWMultiStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWGamMPSE lam θ t₁) = 0 := by
  simp_rw [pgdusIWMultiStressStrengthLogPS_apply]; rw [deriv_add_const]
  exact deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero (Nat.mul_pos hN hk) hlam hθ
    ht₁_mono ht₁_pos
/-- Vanishing score derivative of `pgdusIWMultiStressStrengthLogPS` wrt `γ₂` at `γ̂₂^{MPSE}`. -/
theorem deriv_pgdusIWMultiStressStrengthLogPS_gam₂ {N k : ℕ} (hN : 0 < N) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (γ₁ : ℝ) (t₁ : Fin (N * k) → ℝ) {t₂ : Fin N → ℝ}
    (ht₂_mono : StrictMono t₂) (ht₂_pos : ∀ j, 0 < t₂ j) :
    deriv (fun γ₂ ↦ pgdusIWMultiStressStrengthLogPS lam θ γ₁ γ₂ t₁ t₂)
      (pgdusIWGamMPSE lam θ t₂) = 0 := by
  simp_rw [pgdusIWMultiStressStrengthLogPS_apply]; rw [deriv_const_add]
  exact deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero hN hlam hθ ht₂_mono ht₂_pos

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness at `N = 1`, `M = 1`, `c = 1`, `k = 2`, `λ = 1`, `θ = 1`. -/
theorem pgdusIWStressStrength_nonvacuity_witness :
    let t₁ : Fin 1 → ℝ := fun _ ↦ 1; let t₂ : Fin 1 → ℝ := fun _ ↦ 2
    let t₁Mat : Fin 1 → Fin 2 → ℝ := fun _ l ↦ (l : ℝ) + 1
    let t₁Pool : Fin (1 * 2) → ℝ := fun i ↦ (i : ℝ) + 1
    pgdusIWStressStrength 1 1 1 2 = 1 / 3 ∧
      pgdusIWMulticomponentStressStrength 1 2 1 1 1 2 = 1 / 2 ∧
      pgdusIWStressStrengthMLE 1 1 t₁ t₂ ∈ Ioo (0 : ℝ) 1 ∧
      pgdusIWStressStrengthMPSE 1 1 t₁ t₂ ∈ Ioo (0 : ℝ) 1 ∧
      (∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
        pgdusIWStressStrengthLikelihood 1 1 p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p) ∧
      (∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
        pgdusIWStressStrengthLogPS 1 1 p.1 p.2 t₁ t₂) (Ioi 0 ×ˢ Ioi 0) p) ∧
      0 ≤ pgdusIWMultiStressStrengthMLE 1 2 1 1 t₁Mat t₂ ∧
      pgdusIWMultiStressStrengthMLE 1 2 1 1 t₁Mat t₂ ≤ 1 ∧
      0 ≤ pgdusIWMultiStressStrengthMPSE 1 2 1 1 t₁Pool t₂ ∧
      pgdusIWMultiStressStrengthMPSE 1 2 1 1 t₁Pool t₂ ≤ 1 ∧
      (∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
        pgdusIWMultiStressStrengthLikelihood 1 1 p.1 p.2 t₁Mat t₂) (Ioi 0 ×ˢ Ioi 0) p) ∧
      (∃! p ∈ Ioi 0 ×ˢ Ioi 0, IsMaxOn (fun p : ℝ × ℝ ↦
        pgdusIWMultiStressStrengthLogPS 1 1 p.1 p.2 t₁Pool t₂) (Ioi 0 ×ˢ Ioi 0) p) := by
  let t₁ : Fin 1 → ℝ := fun _ ↦ 1; let t₂ : Fin 1 → ℝ := fun _ ↦ 2
  let t₁Mat : Fin 1 → Fin 2 → ℝ := fun _ l ↦ (l : ℝ) + 1
  let t₁Pool : Fin (1 * 2) → ℝ := fun i ↦ (i : ℝ) + 1
  have n1 : 0 < 1 := Nat.one_pos; have n2 : 0 < 2 := Nat.zero_lt_two
  have r1 : (0 : ℝ) < 1 := one_pos
  have hm : ∀ {a : Fin 1 → ℝ}, StrictMono a := fun {_} _ _ h ↦ absurd (Subsingleton.elim _ _) h.ne
  have hp₁ : ∀ i : Fin 1, 0 < t₁ i := fun _ ↦ r1
  have hp₂ : ∀ j : Fin 1, 0 < t₂ j := fun _ ↦ zero_lt_two
  have hpM : ∀ j l, 0 < t₁Mat j l := fun _ _ ↦ by positivity
  have hmP : StrictMono t₁Pool := fun i j hij ↦ by
    dsimp [t₁Pool]; linarith [show ((i : ℕ) : ℝ) < (j : ℕ) from Nat.cast_lt.mpr hij]
  have hpP : ∀ i, 0 < t₁Pool i := fun _ ↦ by dsimp [t₁Pool]; positivity
  refine ⟨by rw [pgdusIWStressStrength_eq r1 r1 r1 zero_lt_two]; norm_num,
    by rw [pgdusIWMulticomponentStressStrength_eq 1 2 r1 r1 r1 zero_lt_two]
       simp [Finset.sum_Icc_succ_top, Finset.sum_range_succ]; norm_num,
    pgdusIWStressStrengthMLE_mem_Ioo n1 n1 1 r1 hp₁ hp₂,
    pgdusIWStressStrengthMPSE_mem_Ioo n1 n1 r1 r1 hm hp₁ hm hp₂,
    existsUnique_isMaxOn_pgdusIWStressStrengthLikelihood n1 n1 r1 r1 hp₁ hp₂,
    existsUnique_isMaxOn_pgdusIWStressStrengthLogPS n1 n1 r1 r1 hm hp₁ hm hp₂,
    pgdusIWMultiStressStrengthMLE_nonneg 1 2 n1 n2 1 r1 hpM hp₂,
    pgdusIWMultiStressStrengthMLE_le_one 1 2 n1 n2 1 r1 hpM hp₂,
    pgdusIWMultiStressStrengthMPSE_nonneg 1 2 n1 n2 r1 r1 hmP hpP hm hp₂,
    pgdusIWMultiStressStrengthMPSE_le_one 1 2 n1 n2 r1 r1 hmP hpP hm hp₂,
    existsUnique_isMaxOn_pgdusIWMultiStressStrengthLikelihood n1 n2 r1 r1 hpM hp₂,
    existsUnique_isMaxOn_pgdusIWMultiStressStrengthLogPS n1 n2 r1 r1 hmP hpP hm hp₂⟩

end Papers.arxiv_2504_12307
