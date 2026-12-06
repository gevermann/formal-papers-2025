module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_13533.Generator
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Spectral gap, energy scaling, two-particle gap, and Eq. (1.2) / Lemma 1.1 notes

This module defines the spectral gap `Δ_{γ,N,E}` of the stochastic exchange model under standard
Lean axioms, establishes its variational bounds and exact energy-scaling identity, proves the
`N = 1` degeneracy witness for Lemma 1.1 (`SESGv2.tex:281`), computes the two-particle generator
`L_{γ,2}` and spectral gap `Δ_{γ,2} = 2 ^ (γ + 1)`, and formalizes the counterexample showing that
the literal Eq. (1.2) convex-mixing formula fails the Dirichlet form identity and `Δ_{0,2} = 2`.

## Main declarations

* `Papers.arxiv_2504_13533.spectralGap`: the spectral gap `Δ_{γ,N,E}` (Eq. (1.8)).
* `Papers.arxiv_2504_13533.le_spectralGap_of_forall`: variational lower-bound principle for
  `spectralGap`.
* `Papers.arxiv_2504_13533.spectralGap_scaling`: energy-scaling identity
  `Δ_{γ,N,E} = (E / E') ^ γ * Δ_{γ,N,E'}` (Lemma 1.1, Eq. (1.9)).
* `Papers.arxiv_2504_13533.spectralGap_one_degenerate`: `N = 1` degeneracy witness showing why
  `N ≥ 2` is required in `spectralGap_scaling` and `spectralGap`.
* `Papers.arxiv_2504_13533.kacGenerator_two`: explicit formula for the two-particle generator
  `L_{γ,2}` (Eq. (1.11)).
* `Papers.arxiv_2504_13533.spectralGap_two`: exact two-particle spectral gap
  `Δ_{γ,2,1} = 2 ^ (γ + 1)` (Lemma 1.2).
* `Papers.arxiv_2504_13533.mixingCollision`: literal Eq. (1.2) convex-mixing collision map.
* `Papers.arxiv_2504_13533.mixingCollision_counterexample_Delta2`: counterexample showing that
  `mixingCollision` violates both the Dirichlet form identity and `Δ_{0,2} = 2`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 1):
* Spectral gap definition (Eq. (1.8), `SESGv2.tex:271–273`) -> `spectralGap`, `spectralGap_def`,
  `spectralGap_nonempty_set`, `spectralGap_nonneg`, `spectralGap_le_dirichletForm_of_norm_eq_one`,
  `spectralGap_le_dirichletForm`, `spectralGap_mul_norm_sq_le`, `le_spectralGap_of_forall`.
* Lemma 1.1 and Eq. (1.9) (`SESGv2.tex:281–285`) -> `spectralGap_scaling`,
  `spectralGap_one_degenerate`.
* Eq. (1.11) and Lemma 1.2 (`SESGv2.tex:310–320`) -> `kacGenerator_two`, `spectralGap_two`.
* Eq. (1.2) (`SESGv2.tex:180–182`) -> `mixingCollision`, `mixingCollision_counterexample_Delta2`.

## Formalization notes

* Note on Eq. (1.2) (`SESGv2.tex:180–182`): the literal convex-combination formula
  `((1 - α) η_i + α η_j, α η_i + (1 - α) η_j)` fails to produce conditional expectation given
  coordinates outside `{i, j}`, breaking both the Dirichlet form identity and Lemma 1.2 for `γ = 0`;
  proved via `mixingCollision_counterexample_Delta2`. The dynamics use the uniform repartition map
  `exchangeCollision` from `Generator.lean`.
* Note on Lemma 1.1 (`SESGv2.tex:281`): the source writes `N > 0`, whereas for `N = 1` the factor
  `binom(1, 2) = 0` makes Eq. (1.3)/(1.6) divide by zero, the pair sum is empty, and `S_{1,E}` is a
  singleton with no nonzero zero-mean `L²` functions (`spectralGap_one_degenerate`). Thus
  `kacGenerator`, `dirichletForm`, `spectralGap`, and `spectralGap_scaling` require `2 ≤ N`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Spectral gap, energy scaling, and two-particle gap -/

section SpectralGap

/-- The spectral gap `Δ_{γ,N,E}` of `L_{γ,N,E}` (Eq. (1.8)), defined as the
infimum of `E_{γ,N,E}(f, f)` over unit-norm `L²` functions orthogonal to constants. -/
def spectralGap (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) : ℝ :=
  sInf { dirichletForm γ N E hN hγ hE f f |
    (f : EnergySpace N E) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N E⟫_ℝ = 0) }

/-- Unfolding lemma for `spectralGap`. -/
theorem spectralGap_def (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) :
    spectralGap γ N E hN hγ hE =
      sInf { dirichletForm γ N E hN hγ hE f f |
        (f : EnergySpace N E) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N E⟫_ℝ = 0) } := by
  rw [spectralGap]

/-- The candidate set in the definition of `spectralGap` is nonempty, witnessed by the
normalized centered first coordinate `η ↦ η 0 - E`. -/
theorem spectralGap_nonempty_set (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) :
    { dirichletForm γ N E hN hγ hE f f |
      (f : EnergySpace N E) (_ : ‖f‖ = 1) (_ : ⟪f, constOne N E⟫_ℝ = 0) }.Nonempty := by
  let δ := dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))
  let i0 : Fin N := ⟨0, by omega⟩
  have _ : Nonempty (Fin N) := ⟨i0⟩
  have _ := isProbabilityMeasure_uniformSimplexMeasure (by omega : 1 ≤ N) E
  have _ := isProbabilityMeasure_dirichletMeasure (fun _ : Fin N ↦ one_pos)
  let g0 : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ η i0 - E
  have hg0_memLp : MemLp g0 2 (uniformSimplexMeasure N E) := by
    refine MemLp.of_bound (by fun_prop) ((N : ℝ) * E + E) ?_
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega) hE] with η hη
    have h0 := (mem_energySimplex_iff.mp hη).1 i0
    have hle := coord_le_of_mem_energySimplex hη i0
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  let gLp : EnergySpace N E := hg0_memLp.toLp g0
  have hmean : ∫ η, η i0 ∂uniformSimplexMeasure N E = E := by
    rw [uniformSimplexMeasure_def, integral_map (continuous_const_smul _).aemeasurable
      (PiLp.continuous_apply 2 _ i0).aestronglyMeasurable]
    simp only [PiLp.smul_apply, smul_eq_mul, integral_const_mul,
      integral_eval_dirichletMeasure (fun _ : Fin N ↦ one_pos) i0, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  have hperp_g : ⟪gLp, constOne N E⟫_ℝ = 0 := by
    rw [inner_constOne_eq_integral]
    have hint_i0 : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ η i0)
        (uniformSimplexMeasure N E) :=
      ((hg0_memLp.integrable one_le_two).add (integrable_const E)).congr
        (Filter.Eventually.of_forall fun η ↦ by simp [g0])
    rw [integral_congr_ae hg0_memLp.coeFn_toLp, integral_sub hint_i0 (integrable_const E),
      hmean, integral_const, probReal_univ, one_smul, sub_self]
  have hnorm_pos : 0 < ‖gLp‖ := by
    have hvar : Var[fun x : EuclideanSpace ℝ (Fin N) ↦ x i0; δ] =
        ((N : ℝ) - 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by
      rw [variance_eval_dirichletMeasure (fun _ : Fin N ↦ one_pos) i0]; simp
    have hsq : ‖gLp‖ ^ 2 = ((N : ℝ) * E) ^ 2 *
        Var[fun x : EuclideanSpace ℝ (Fin N) ↦ x i0; δ] := by
      rw [norm_sq_eq_integral_sq]
      have hcongr : (fun η ↦ gLp η ^ 2) =ᵐ[uniformSimplexMeasure N E]
          fun η ↦ (η i0 - E) ^ 2 := by
        filter_upwards [hg0_memLp.coeFn_toLp] with η hη
        rw [hη]
      rw [integral_congr_ae hcongr, uniformSimplexMeasure_def,
        integral_map (continuous_const_smul _).aemeasurable (by fun_prop)]
      have hcoord_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦
          ((((N : ℝ) * E) • x) i0 - E) ^ 2) =
          fun x ↦ ((N : ℝ) * E) ^ 2 * (x i0 - 1 / (N : ℝ)) ^ 2 := by
        funext x; simp only [PiLp.smul_apply, smul_eq_mul]
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
      rw [hcoord_eq, integral_const_mul]; congr 1
      have hm_d : ∫ x : EuclideanSpace ℝ (Fin N), x i0 ∂δ = 1 / (N : ℝ) := by
        rw [integral_eval_dirichletMeasure (fun _ : Fin N ↦ one_pos) i0]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [variance_eq_integral (by fun_prop), hm_d]
    have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hpos_sq : 0 < ‖gLp‖ ^ 2 := by rw [hsq, hvar]; positivity
    exact norm_pos_iff.mpr (fun h0 ↦ by rw [h0, norm_zero, sq, mul_zero] at hpos_sq; linarith)
  let f : EnergySpace N E := ‖gLp‖⁻¹ • gLp
  refine ⟨dirichletForm γ N E hN hγ hE f f, f, ?_, ?_, rfl⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_pos.ne']
  · rw [inner_smul_left, hperp_g, mul_zero]

/-- The spectral gap is nonnegative. -/
theorem spectralGap_nonneg (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E) :
    0 ≤ spectralGap γ N E hN hγ hE := by
  rw [spectralGap_def]
  exact Real.sInf_nonneg (by rintro _ ⟨f, -, -, rfl⟩; exact dirichletForm_nonneg γ N E hN hγ hE f)

/-- Spectral gap lower bound for unit-norm functions orthogonal to constants. -/
theorem spectralGap_le_dirichletForm_of_norm_eq_one (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N)
    (hγ : 0 ≤ γ) (hE : 0 < E) {f : EnergySpace N E} (hnorm : ‖f‖ = 1)
    (hperp : ⟪f, constOne N E⟫_ℝ = 0) :
    spectralGap γ N E hN hγ hE ≤ dirichletForm γ N E hN hγ hE f f := by
  rw [spectralGap_def]
  exact csInf_le ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact dirichletForm_nonneg γ N E hN hγ hE g⟩
    ⟨f, hnorm, hperp, rfl⟩

/-- Spectral gap inequality for nonzero functions orthogonal to constants:
`Δ_{γ,N,E} ≤ E_{γ,N,E}(f, f) / ‖f‖ ^ 2`. -/
theorem spectralGap_le_dirichletForm (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) {f : EnergySpace N E} (hf : f ≠ 0) (hperp : ⟪f, constOne N E⟫_ℝ = 0) :
    spectralGap γ N E hN hγ hE ≤ dirichletForm γ N E hN hγ hE f f / ‖f‖ ^ 2 := by
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let g : EnergySpace N E := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hg_perp : ⟪g, constOne N E⟫_ℝ = 0 := by rw [inner_smul_left, hperp, mul_zero]
  have hgap := spectralGap_le_dirichletForm_of_norm_eq_one γ N E hN hγ hE hg_norm hg_perp
  have hdir : dirichletForm γ N E hN hγ hE g g = dirichletForm γ N E hN hγ hE f f / ‖f‖ ^ 2 := by
    dsimp only [g]
    rw [dirichletForm_smul_left, dirichletForm_smul_right]
    ring
  rwa [hdir] at hgap

/-- Spectral gap inequality in quadratic-form form for all functions orthogonal to constants:
`Δ_{γ,N,E} * ‖f‖ ^ 2 ≤ E_{γ,N,E}(f, f)`. -/
theorem spectralGap_mul_norm_sq_le (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ)
    (hE : 0 < E) {f : EnergySpace N E} (hperp : ⟪f, constOne N E⟫_ℝ = 0) :
    spectralGap γ N E hN hγ hE * ‖f‖ ^ 2 ≤ dirichletForm γ N E hN hγ hE f f := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp
      (spectralGap_le_dirichletForm γ N E hN hγ hE hf hperp)

/-- Lower bound on `spectralGap` from a uniform lower bound on `dirichletForm` over unit-norm
functions orthogonal to constants. -/
theorem le_spectralGap_of_forall (γ : ℝ) (N : ℕ) (E : ℝ) (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    {c : ℝ}
    (hc : ∀ f : EnergySpace N E, ‖f‖ = 1 → ⟪f, constOne N E⟫_ℝ = 0 →
      c ≤ dirichletForm γ N E hN hγ hE f f) :
    c ≤ spectralGap γ N E hN hγ hE := by
  rw [spectralGap_def]
  refine le_csInf (spectralGap_nonempty_set γ N E hN hγ hE) ?_
  rintro _ ⟨f, hnorm, hperp, rfl⟩
  exact hc f hnorm hperp

/-- Energy-scaling law for the spectral gap (Lemma 1.1, Eq. (1.9)):
`Δ_{γ,N,E} = (E / E') ^ γ * Δ_{γ,N,E'}`. -/
theorem spectralGap_scaling (γ : ℝ) (N : ℕ) {E E' : ℝ} (hN : 2 ≤ N) (hγ : 0 ≤ γ) (hE : 0 < E)
    (hE' : 0 < E') :
    spectralGap γ N E hN hγ hE = (E / E') ^ γ * spectralGap γ N E' hN hγ hE' := by
  let S := { dirichletForm γ N E hN hγ hE g g |
    (g : EnergySpace N E) (_ : ‖g‖ = 1) (_ : ⟪g, constOne N E⟫_ℝ = 0) }
  let S' := { dirichletForm γ N E' hN hγ hE' f f |
    (f : EnergySpace N E') (_ : ‖f‖ = 1) (_ : ⟪f, constOne N E'⟫_ℝ = 0) }
  let c : ℝ := (E / E') ^ γ
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hE hE') γ
  let U := scaleOp N (E' := E') hE; let V := scaleOp N (E' := E) hE'
  have hS_eq : S = (c * ·) '' S' := by
    ext x; constructor
    · rintro ⟨g, hg1, hg2, rfl⟩
      refine ⟨dirichletForm γ N E' hN hγ hE' (V g) (V g), ⟨V g, ?_, ?_, rfl⟩, ?_⟩
      · rwa [V.norm_map]
      · rw [← scaleOp_constOne N hE', V.inner_map_map, hg2]
      · have hsc := dirichletForm_scale γ N hN hγ hE hE' (V g)
        rw [scaleOp_symm_apply] at hsc; exact hsc.symm
    · rintro ⟨y, ⟨f, hf1, hf2, rfl⟩, rfl⟩
      refine ⟨U f, ?_, ?_, dirichletForm_scale γ N hN hγ hE hE' f⟩
      · rwa [U.norm_map]
      · rw [← scaleOp_constOne N hE, U.inner_map_map, hf2]
  have hS'_ne : S'.Nonempty := spectralGap_nonempty_set γ N E' hN hγ hE'
  have hS'_bdd : BddBelow S' :=
    ⟨0, by rintro _ ⟨f, -, -, rfl⟩; exact dirichletForm_nonneg _ _ _ _ _ _ f⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact dirichletForm_nonneg _ _ _ _ _ _ g⟩
  rw [spectralGap_def, spectralGap_def]; change sInf S = c * sInf S'; refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc_pos]; refine le_csInf hS'_ne fun y hy ↦ ?_
    rw [div_le_iff₀' hc_pos]; exact csInf_le hS_bdd (hS_eq ▸ ⟨y, hy, rfl⟩)
  · refine le_csInf (hS_eq ▸ hS'_ne.image (c * ·)) ?_
    intro x hx; rw [hS_eq] at hx; rcases hx with ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hS'_bdd hy) hc_pos.le

/-- Non-degeneracy witness for `2 ≤ N` in Lemma 1.1 (`SESGv2.tex:281`): for `N = 1` and `0 < E`,
`Nat.choose 1 2 = 0`, the pair index set `{p : Fin 1 × Fin 1 | p.1 < p.2}` is empty,
`energySimplex 1 E` is a singleton, every `f ∈ EnergySpace 1 E` orthogonal to `1` vanishes, and
the spectral-gap candidate set `{f : EnergySpace 1 E | ‖f‖ = 1 ∧ ⟪f, 1⟫ = 0}` is empty. -/
theorem spectralGap_one_degenerate {E : ℝ} (hE : 0 < E) :
    (Nat.choose 1 2 : ℝ) = 0 ∧
    ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 < p.2) = ∅) ∧
    energySimplex 1 E = {WithLp.toLp 2 (fun _ : Fin 1 ↦ E)} ∧
    (∀ f : EnergySpace 1 E, ⟪f, constOne 1 E⟫_ℝ = 0 → f = 0) ∧
    { f : EnergySpace 1 E | ‖f‖ = 1 ∧ ⟪f, constOne 1 E⟫_ℝ = 0 } = ∅ := by
  let η₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ E)
  have hsimplex : energySimplex 1 E = {η₀} := by
    ext η
    simp only [mem_energySimplex_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hsum⟩
      ext i; fin_cases i
      simpa [η₀] using hsum
    · rintro rfl
      refine ⟨fun _ ↦ hE.le, by simp [η₀]⟩
  have hzero : ∀ f : EnergySpace 1 E, ⟪f, constOne 1 E⟫_ℝ = 0 → f = 0 := by
    intro f hperp
    have _ := isProbabilityMeasure_uniformSimplexMeasure (by omega : 1 ≤ 1) E
    have hae_eq : ∀ᵐ η ∂uniformSimplexMeasure 1 E, η = η₀ :=
      (ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ 1) hE).mono fun η hη ↦ by
        rwa [hsimplex, Set.mem_singleton_iff] at hη
    have hf_const : (f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[uniformSimplexMeasure 1 E]
        fun _ ↦ f η₀ :=
      hae_eq.mono fun η hη ↦ by rw [hη]
    have hval : f η₀ = 0 := by
      have hint : ∫ η, f η ∂uniformSimplexMeasure 1 E = f η₀ := by
        rw [integral_congr_ae hf_const, integral_const, probReal_univ, one_smul]
      rw [← inner_constOne_eq_integral, hperp] at hint
      exact hint.symm
    ext1
    exact hf_const.trans (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (uniformSimplexMeasure 1 E)] with η h0
      rw [h0, Pi.zero_apply, hval])
  refine ⟨by norm_num, by decide, hsimplex, hzero, ?_⟩
  exact Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hnorm, hperp⟩ ↦ by
    have hf0 := hzero f hperp
    rw [hf0, norm_zero] at hnorm
    norm_num at hnorm

/-- Explicit formula for the two-particle Kac walk generator (Eq. (1.11)):
`L_{γ,2} f = -2 ^ (γ + 1) • (f - ⟪f, 1⟫ • 1)`. -/
theorem kacGenerator_two (γ : ℝ) (hγ : 0 ≤ γ) (f : EnergySpace 2 1) :
    kacGenerator γ 2 1 (by omega) hγ one_pos f =
      -((2 : ℝ) ^ (γ + 1)) • (f - ⟪f, constOne 2 1⟫_ℝ • constOne 2 1) := by
  refine ext_inner_left ℝ fun g ↦ ?_
  have hdir_def := dirichletForm_def γ 2 1 (by omega) hγ one_pos g f
  have hpair_set : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) =
      {(0, 1)} := by decide
  have hsum2 : ∀ᵐ η ∂uniformSimplexMeasure 2 1, η 0 + η 1 = 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega) one_pos).mono fun η hη ↦ by
      simpa [Fin.sum_univ_two] using sum_of_mem_energySimplex (by omega : 1 ≤ 2) hη
  have hdir_val : dirichletForm γ 2 1 (by omega) hγ one_pos g f =
      (2 : ℝ) ^ (γ + 1) * ⟪g, f - ⟪f, constOne 2 1⟫_ℝ • constOne 2 1⟫_ℝ := by
    rw [dirichletForm_eq_sum_integral_bilin, hpair_set, Finset.sum_singleton]
    have hint_eq : (fun η : EuclideanSpace ℝ (Fin 2) ↦
        (η 0 + η 1) ^ γ *
          ((g - pairAvgOp 2 1 0 1 g) η * (f - pairAvgOp 2 1 0 1 f) η))
        =ᵐ[uniformSimplexMeasure 2 1]
        fun η ↦ (2 : ℝ) ^ γ *
          ⟪(g - pairAvgOp 2 1 0 1 g) η, (f - pairAvgOp 2 1 0 1 f) η⟫_ℝ := by
      filter_upwards [hsum2] with η hη
      rw [hη, Real.inner_apply]
    rw [integral_congr_ae hint_eq, integral_const_mul, ← L2.inner_def,
      ← inner_sub_pairAvgOp_eq, pairAvgOp_fin_two 1 (by decide) f]
    have hchoose : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    rw [hchoose, div_one, Real.rpow_add two_pos, Real.rpow_one]
    ring
  rw [inner_smul_right]
  linarith

/-- Exact two-particle spectral gap (Lemma 1.2): `Δ_{γ,2,1} = 2 ^ (γ + 1)`
for all `γ ≥ 0`. -/
theorem spectralGap_two (γ : ℝ) (hγ : 0 ≤ γ) :
    spectralGap γ 2 1 (by omega) hγ one_pos = (2 : ℝ) ^ (γ + 1) := by
  let S := { dirichletForm γ 2 1 (by omega) hγ one_pos f f |
    (f : EnergySpace 2 1) (_ : ‖f‖ = 1) (_ : ⟪f, constOne 2 1⟫_ℝ = 0) }
  have hval : ∀ f : EnergySpace 2 1, ‖f‖ = 1 → ⟪f, constOne 2 1⟫_ℝ = 0 →
      dirichletForm γ 2 1 (by omega) hγ one_pos f f = (2 : ℝ) ^ (γ + 1) := by
    intro f hnorm hperp
    rw [dirichletForm_def, kacGenerator_two γ hγ f, hperp, zero_smul, sub_zero,
      inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, neg_neg]
  have hS_singleton : S = {(2 : ℝ) ^ (γ + 1)} := by
    ext x; constructor
    · rintro ⟨f, hf1, hf2, rfl⟩; exact Set.mem_singleton_iff.mpr (hval f hf1 hf2)
    · rintro rfl
      obtain ⟨_, f, hf1, hf2, rfl⟩ := spectralGap_nonempty_set γ 2 1 (by omega) hγ one_pos
      exact ⟨f, hf1, hf2, hval f hf1 hf2⟩
  rw [spectralGap_def]; change sInf S = (2 : ℝ) ^ (γ + 1); rw [hS_singleton, csInf_singleton]

end SpectralGap

/-! ### Erratum #1: literal `POSTCOL` mixing formula and counterexample -/

section MixingCollisionErratum

/-- Literal Eq. (1.2) mixing map from the source text, assigning
`(1 - α) * η i + α * η j` to `i`, `α * η i + (1 - α) * η j` to `j`, and leaving other
coordinates unchanged. -/
def mixingCollision {N : ℕ} (i j : Fin N) (α : ℝ) (η : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    if k = i then (1 - α) * η i + α * η j else if k = j then α * η i + (1 - α) * η j else η k

/-- Coordinate `i` after `mixingCollision i j α` equals `(1 - α) * η i + α * η j`. -/
@[simp]
theorem mixingCollision_apply_self_left {N : ℕ} (i j : Fin N) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) :
    mixingCollision i j α η i = (1 - α) * η i + α * η j := by
  simp [mixingCollision]

/-- Coordinate `j` after `mixingCollision i j α` equals `α * η i + (1 - α) * η j` when
`i ≠ j`. -/
@[simp]
theorem mixingCollision_apply_self_right {N : ℕ} {i j : Fin N} (hij : i ≠ j) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin N)) :
    mixingCollision i j α η j = α * η i + (1 - α) * η j := by
  simp [mixingCollision, hij.symm]

/-- Any coordinate outside `{i, j}` is unchanged by `mixingCollision i j α`. -/
@[simp]
theorem mixingCollision_apply_of_ne {N : ℕ} {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (α : ℝ) (η : EuclideanSpace ℝ (Fin N)) : mixingCollision i j α η k = η k := by
  simp [mixingCollision, hki, hkj]

/-- Joint continuity of `mixingCollision i j` in `(α, η)`. -/
@[fun_prop]
theorem continuous_mixingCollision {N : ℕ} (i j : Fin N) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ mixingCollision i j p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  by_cases hki : k = i
  · simp only [hki, ↓reduceIte]
    exact ((continuous_const.sub continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_snd)).add
      (continuous_fst.mul ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp continuous_snd))
  · by_cases hkj : k = j
    · simp only [hki, ↓reduceIte]; simp only [hkj, ↓reduceIte]
      exact (continuous_fst.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp continuous_snd))
    · simp only [hki, hkj, ↓reduceIte]
      exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp continuous_snd

/-- Counterexample showing that the literal Eq. (1.2) mixing formula (`mixingCollision`)
fails both the Dirichlet form identity and the `N = 2`, `γ = 0` spectral gap bound
(`Δ_{0,2} = 2`). -/
theorem mixingCollision_counterexample_Delta2 :
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun η ↦ (η 0 - 1) ^ 2 - 1 / 3
    let mixingAvg : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun f η ↦ ∫ α in (0 : ℝ)..1, f (mixingCollision 0 1 α η)
    ∃ (hf₀ : MemLp f₀ 2 (uniformSimplexMeasure 2 1))
      (hmix : MemLp (mixingAvg f₀) 2 (uniformSimplexMeasure 2 1)),
      let f₀Lp : EnergySpace 2 1 := hf₀.toLp f₀
      let mixingAvgLp : EnergySpace 2 1 := hmix.toLp (mixingAvg f₀)
      ⟪f₀Lp, constOne 2 1⟫_ℝ = 0 ∧ ‖f₀Lp‖ ^ 2 = 4 / 45 ∧
      2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ = (4 / 3) * ‖f₀Lp‖ ^ 2 ∧
      2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ < (2 : ℝ) ^ ((0 : ℝ) + 1) * ‖f₀Lp‖ ^ 2 ∧
      2 * ∫ η, (f₀Lp η - mixingAvgLp η) ^ 2 ∂uniformSimplexMeasure 2 1 = 2 * ‖f₀Lp‖ ^ 2 ∧
      2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ ≠
        2 * ∫ η, (f₀Lp η - mixingAvgLp η) ^ 2 ∂uniformSimplexMeasure 2 1 := by
  intro f₀ mixingAvg
  have _ := isProbabilityMeasure_uniformSimplexMeasure (by omega : 1 ≤ 2) 1
  have hlaw0 : (uniformSimplexMeasure 2 1).map (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) =
      (uniformMeasure 0 1).map (2 * ·) := by
    have hdir : (dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = uniformMeasure 0 1 := by
      rw [map_eval_zero_dirichletMeasure_fin_two (fun _ ↦ one_pos), betaMeasure_one_one]
    have hcomp : (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) ∘
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (((2 : ℕ) : ℝ) * 1) • x) =
        (fun t : ℝ ↦ 2 * t) ∘ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by funext x; simp
    rw [uniformSimplexMeasure_def, Measure.map_map (PiLp.continuous_apply 2 _ 0).measurable
      (continuous_const_smul _).measurable, hcomp,
      ← Measure.map_map (by fun_prop) (PiLp.continuous_apply 2 _ 0).measurable, hdir]
  have hint_eval : ∀ (φ : ℝ → ℝ), Continuous φ →
      ∫ η, φ (η 0) ∂uniformSimplexMeasure 2 1 = ∫ t in (0 : ℝ)..1, φ (2 * t) := fun φ hφ ↦ by
    have h1 := (integral_map (PiLp.continuous_apply 2 _ 0).aemeasurable
      hφ.aestronglyMeasurable (μ := uniformSimplexMeasure 2 1)).symm
    rw [h1, hlaw0, integral_map (by fun_prop) hφ.aestronglyMeasurable]
    simpa [Function.comp_def] using
      integral_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_le_one (fun t ↦ φ (2 * t))
  have hae_sum : ∀ᵐ η ∂uniformSimplexMeasure 2 1, η 0 + η 1 = 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega) one_pos).mono fun η hη ↦ by
      simpa [Fin.sum_univ_two] using sum_of_mem_energySimplex (by omega : 1 ≤ 2) hη
  have hae_coord_le : ∀ᵐ η ∂uniformSimplexMeasure 2 1, 0 ≤ η 0 ∧ η 0 ≤ 2 :=
    (ae_mem_energySimplex_uniformSimplexMeasure (by omega) one_pos).mono fun η hη ↦
      ⟨(mem_energySimplex_iff.mp hη).1 0, by simpa using coord_le_of_mem_energySimplex hη 0⟩
  have hf₀_memLp : MemLp f₀ 2 (uniformSimplexMeasure 2 1) := by
    refine MemLp.of_bound (by fun_prop) 2 ?_
    filter_upwards [hae_coord_le] with η ⟨h0, h2⟩
    rw [Real.norm_eq_abs, abs_le]; dsimp only [f₀]; constructor <;> nlinarith
  have hmix_formula : ∀ᵐ η ∂uniformSimplexMeasure 2 1,
      mixingAvg f₀ η = (1 / 3) * (η 0 - 1) ^ 2 - 1 / 3 := by
    filter_upwards [hae_sum] with η hη
    have hη1 : η 1 = 2 - η 0 := by linarith
    have hintegrand : (fun α : ℝ ↦ f₀ (mixingCollision 0 1 α η)) =
        fun α ↦ ((η 0 - 1) ^ 2 - 1 / 3) - 4 * (η 0 - 1) ^ 2 * α +
          4 * (η 0 - 1) ^ 2 * α ^ 2 := by
      funext α; simp only [f₀, mixingCollision_apply_self_left, hη1]; ring
    rw [show mixingAvg f₀ η = ∫ α in (0 : ℝ)..1, f₀ (mixingCollision 0 1 α η) from rfl,
      hintegrand]
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (η 0 - 1) ^ 2 - 1 / 3) volume 0 1 :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun α : ℝ ↦ 4 * (η 0 - 1) ^ 2 * α) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun α : ℝ ↦ 4 * (η 0 - 1) ^ 2 * α ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]; norm_num; ring
  have hmix_memLp : MemLp (mixingAvg f₀) 2 (uniformSimplexMeasure 2 1) := by
    refine MemLp.of_bound
      (AEStronglyMeasurable.congr (by fun_prop) (hmix_formula.mono fun _ h ↦ h.symm)) 1 ?_
    filter_upwards [hae_coord_le, hmix_formula] with η ⟨h0, h2⟩ hm_eq
    rw [hm_eq, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  refine ⟨hf₀_memLp, hmix_memLp, ?_⟩
  let f₀Lp : EnergySpace 2 1 := hf₀_memLp.toLp f₀
  let mixingAvgLp : EnergySpace 2 1 := hmix_memLp.toLp (mixingAvg f₀)
  have hf₀_ae := hf₀_memLp.coeFn_toLp
  have hmix_ae := hmix_memLp.coeFn_toLp.trans hmix_formula
  have hint_t : ∀ (p : ℕ), ∫ t in (0 : ℝ)..1, (2 * t - 1) ^ p =
      (1 - (-1 : ℝ) ^ (p + 1)) / (2 * ((p : ℝ) + 1)) := fun p ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_sub (f := fun u : ℝ ↦ u ^ p)
      (a := (0 : ℝ)) (b := 1) (c := 2) (by norm_num : (2 : ℝ) ≠ 0) 1
    simp only [mul_zero, zero_sub, mul_one, integral_pow] at hcomp
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hcomp, smul_eq_mul, h21, one_pow]; field_simp
  have hint_poly : ∀ (a b c : ℝ),
      ∫ t in (0 : ℝ)..1, (a * (2 * t - 1) ^ 4 + b * (2 * t - 1) ^ 2 + c) =
        a / 5 + b / 3 + c := fun a b c ↦ by
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ a * (2 * t - 1) ^ 4) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ b * (2 * t - 1) ^ 2) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi4.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi4 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hint_t 4, hint_t 2]
    norm_num; ring
  have h_perp : ⟪f₀Lp, constOne 2 1⟫_ℝ = 0 := by
    rw [inner_constOne_eq_integral]
    have hcongr : (f₀Lp : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[uniformSimplexMeasure 2 1]
        fun η ↦ 0 * (η 0 - 1) ^ 4 + 1 * (η 0 - 1) ^ 2 + (-1 / 3) :=
      hf₀_ae.mono fun η hη ↦ by dsimp only [f₀] at hη; rw [hη]; ring
    rw [integral_congr_ae hcongr,
      hint_eval (fun y ↦ 0 * (y - 1) ^ 4 + 1 * (y - 1) ^ 2 + (-1 / 3)) (by fun_prop), hint_poly]
    norm_num
  have h_norm_sq : ‖f₀Lp‖ ^ 2 = 4 / 45 := by
    rw [norm_sq_eq_integral_sq]
    have hcongr : (fun η ↦ f₀Lp η ^ 2) =ᵐ[uniformSimplexMeasure 2 1]
        fun η ↦ 1 * (η 0 - 1) ^ 4 + (-2 / 3) * (η 0 - 1) ^ 2 + (1 / 9) :=
      hf₀_ae.mono fun η hη ↦ by dsimp only [f₀] at hη; dsimp only; rw [hη]; ring
    rw [integral_congr_ae hcongr,
      hint_eval (fun y ↦ 1 * (y - 1) ^ 4 + (-2 / 3) * (y - 1) ^ 2 + (1 / 9)) (by fun_prop),
      hint_poly]; norm_num
  have h_dir_val : 2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ = (4 / 3) * ‖f₀Lp‖ ^ 2 := by
    rw [L2.inner_def]
    have hcongr : (fun η ↦ ⟪f₀Lp η, (f₀Lp - mixingAvgLp) η⟫_ℝ) =ᵐ[uniformSimplexMeasure 2 1]
        fun η ↦ (2 / 3) * (η 0 - 1) ^ 4 + (-2 / 9) * (η 0 - 1) ^ 2 + 0 := by
      filter_upwards [hf₀_ae, hmix_ae, Lp.coeFn_sub f₀Lp mixingAvgLp] with η hf hm hsub
      dsimp only [f₀] at hf; rw [hsub, Pi.sub_apply, hf, hm, Real.inner_apply]; ring
    rw [integral_congr_ae hcongr,
      hint_eval (fun y ↦ (2 / 3) * (y - 1) ^ 4 + (-2 / 9) * (y - 1) ^ 2 + 0) (by fun_prop),
      hint_poly, h_norm_sq]; norm_num
  have h_sq_val : 2 * ∫ η, (f₀Lp η - mixingAvgLp η) ^ 2 ∂uniformSimplexMeasure 2 1 =
      2 * ‖f₀Lp‖ ^ 2 := by
    have hcongr : (fun η ↦ (f₀Lp η - mixingAvgLp η) ^ 2) =ᵐ[uniformSimplexMeasure 2 1]
        fun η ↦ (4 / 9) * (η 0 - 1) ^ 4 + 0 * (η 0 - 1) ^ 2 + 0 := by
      filter_upwards [hf₀_ae, hmix_ae] with η hf hm; dsimp only [f₀] at hf; rw [hf, hm]; ring
    rw [integral_congr_ae hcongr,
      hint_eval (fun y ↦ (4 / 9) * (y - 1) ^ 4 + 0 * (y - 1) ^ 2 + 0) (by fun_prop),
      hint_poly, h_norm_sq]; norm_num
  have h_lt : 2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ < (2 : ℝ) ^ ((0 : ℝ) + 1) * ‖f₀Lp‖ ^ 2 := by
    rw [h_dir_val, h_norm_sq]; norm_num
  have h_ne : 2 * ⟪f₀Lp, f₀Lp - mixingAvgLp⟫_ℝ ≠
      2 * ∫ η, (f₀Lp η - mixingAvgLp η) ^ 2 ∂uniformSimplexMeasure 2 1 := by
    rw [h_dir_val, h_sq_val, h_norm_sq]; norm_num
  exact ⟨h_perp, h_norm_sq, h_dir_val, h_lt, h_sq_val, h_ne⟩

end MixingCollisionErratum

end Papers.arxiv_2504_13533
