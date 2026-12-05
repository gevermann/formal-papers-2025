module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2512_08138.GamesAndEquilibria

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Point Stochastic Approximation (SPSA) Payoff-Gradient Estimator

Formalization under standard Lean axioms of the single-point stochastic approximation (SPSA)
payoff-gradient estimator on compact convex strategy sets, its feasibility preservation,
$O(1/\delta)$ norm bound, $O(\delta)$ conditional-expectation bias bound under Lipschitz payoff
gradients, direct `ContinuousGame` interfaces, and a $C^1$ counterexample with $\Theta(\sqrt\delta)$
bias without Lipschitz gradients, from Section 2.2 and Appendix A.2 of Kyriakos Lotidis, Panayotis
Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous games: From
strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **SPSA query & estimator**: `SpsaBasis`, `SpsaDir`, `spsaUnitVec`, `spsaPivotAction`,
  `spsaAction`, `spsaAction_mem`, `spsaSingleEstimate`, `spsaEstimate`.
- **Norm & bias bounds**: `norm_spsaSingleEstimate_le`, `norm_spsaEstimate_le`,
  `exists_norm_spsaEstimate_le`, `norm_expectation_spsaSingleEstimate_sub_le`,
  `norm_expectation_spsaEstimate_sub_le`, `exists_norm_expectation_spsaEstimate_sub_le`,
  `norm_condExp_spsaEstimate_sub_le`.
- **`ContinuousGame` bridges & $C^1$ counterexample**: `ContinuousGame.spsaAction_mem`,
  `ContinuousGame.exists_norm_spsaEstimate_le`,
  `ContinuousGame.norm_expectation_spsaEstimate_sub_le`,
  `ContinuousGame.norm_condExp_spsaEstimate_sub_le`, `exists_spsa_c1_bias_counterexample`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology InnerProductSpace

/-! ### Section 1: SPSA Perturbation Geometry and Pointwise Norm Bounds -/

section SpsaCore

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Family of orthonormal bases of the player tangent subspaces `vectorSpan ℝ (X i)`. -/
abbrev SpsaBasis (X : ∀ i, Set (E i)) : Type _ :=
  ∀ i, OrthonormalBasis (Fin (Module.finrank ℝ (vectorSpan ℝ (X i)))) ℝ (vectorSpan ℝ (X i))
/-- Single-player coordinate-and-sign pair for SPSA perturbations on `X i`. -/
abbrev SpsaCoord (X : ∀ i, Set (E i)) (i : ι) : Type :=
  Fin (max (Module.finrank ℝ (vectorSpan ℝ (X i))) 1) × Bool
/-- Finite sample space of SPSA coordinate-and-sign pairs across players. -/
abbrev SpsaDir (X : ∀ i, Set (E i)) : Type _ := ∀ i, SpsaCoord X i

/-- Unit tangent perturbation vector (or `0` when `vectorSpan ℝ (X i)` has rank `0`). -/
noncomputable def spsaUnitVec (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) (ks : SpsaCoord X i) :
    E i :=
  if h : 0 < Module.finrank ℝ (vectorSpan ℝ (X i)) then (if ks.2 then (1 : ℝ) else -1) •
      ((b i ⟨ks.1.1, lt_of_lt_of_eq ks.1.2 (max_eq_left h)⟩ : vectorSpan ℝ (X i)) : E i) else 0
/-- Definitional unfolding of `spsaUnitVec`. -/
theorem spsaUnitVec_def (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) (ks : SpsaCoord X i) :
    spsaUnitVec X b i ks = if h : 0 < Module.finrank ℝ (vectorSpan ℝ (X i)) then
        (if ks.2 then (1 : ℝ) else -1) •
          ((b i ⟨ks.1.1, lt_of_lt_of_eq ks.1.2 (max_eq_left h)⟩ : vectorSpan ℝ (X i)) : E i)
      else 0 := by rfl

private lemma spsaUnitVec_mem (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) (ks : SpsaCoord X i) :
    spsaUnitVec X b i ks ∈ vectorSpan ℝ (X i) := by
  rw [spsaUnitVec_def]; by_cases h : 0 < Module.finrank ℝ (vectorSpan ℝ (X i))
  · rw [dite_eq_left h]
    exact Submodule.smul_mem _ _ (b i ⟨ks.1.1, lt_of_lt_of_eq ks.1.2 (max_eq_left h)⟩).2
  · rw [dite_eq_right h]; exact (vectorSpan ℝ (X i)).zero_mem
private lemma norm_spsaUnitVec_le (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι)
    (ks : SpsaCoord X i) : ‖spsaUnitVec X b i ks‖ ≤ 1 := by
  rw [spsaUnitVec_def]; by_cases h : 0 < Module.finrank ℝ (vectorSpan ℝ (X i))
  · rw [dite_eq_left h, norm_smul, show ‖((b i ⟨ks.1.1, lt_of_lt_of_eq ks.1.2 (max_eq_left h)⟩ :
        vectorSpan ℝ (X i)) : E i)‖ = 1 from (b i).orthonormal.1 _]; cases ks.2 <;> norm_num
  · rw [dite_eq_right h]; simp
private lemma norm_spsaUnitVec_of_pos (X : ∀ i, Set (E i)) (b : SpsaBasis X) {i : ι}
    (hi : 0 < Module.finrank ℝ (vectorSpan ℝ (X i))) (ks : SpsaCoord X i) :
    ‖spsaUnitVec X b i ks‖ = 1 := by
  rw [spsaUnitVec_def, dite_eq_left hi, norm_smul, show ‖((b i ⟨ks.1.1,
    lt_of_lt_of_eq ks.1.2 (max_eq_left hi)⟩ : vectorSpan ℝ (X i)) : E i)‖ = 1 from
      (b i).orthonormal.1 _]; cases ks.2 <;> norm_num
private lemma spsaUnitVec_flip (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι)
    (k : Fin (max (Module.finrank ℝ (vectorSpan ℝ (X i))) 1)) (s : Bool) :
    spsaUnitVec X b i (k, !s) = -spsaUnitVec X b i (k, s) := by
  cases s <;> simp [spsaUnitVec_def] <;> split_ifs <;> simp
private lemma sum_spsaUnitVec_eq_zero (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) :
    ∑ ks : SpsaCoord X i, spsaUnitVec X b i ks = 0 := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Fintype.sum_bool, ← Bool.not_true, spsaUnitVec_flip X b i k true, add_neg_cancel]

/-- Feasibility-shrunk base profile `x_i + (δ / r_i) • (p_i - x_i)` for SPSA queries. -/
noncomputable def spsaPivotAction (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦ x i + (δ / r i) • (p i - x i)
/-- Definitional unfolding of `spsaPivotAction`. -/
theorem spsaPivotAction_def (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) :
    spsaPivotAction x p r δ = WithLp.toLp 2 fun i ↦ x i + (δ / r i) • (p i - x i) := by rfl
@[simp, grind =] theorem spsaPivotAction_apply (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (i : ι) :
    spsaPivotAction x p r δ i = x i + (δ / r i) • (p i - x i) := by rfl

/-- Perturbed SPSA query profile `x_i + (δ / r_i) • (p_i - x_i) + δ • spsaUnitVec X b i (σ i)`. -/
noncomputable def spsaAction (X : ∀ i, Set (E i)) (b : SpsaBasis X) (x p : PiLp 2 E) (r : ι → ℝ)
    (δ : ℝ) (σ : SpsaDir X) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦ x i + (δ / r i) • (p i - x i) + δ • spsaUnitVec X b i (σ i)
/-- Definitional unfolding of `spsaAction`. -/
theorem spsaAction_def (X : ∀ i, Set (E i)) (b : SpsaBasis X) (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ)
    (σ : SpsaDir X) : spsaAction X b x p r δ σ =
    WithLp.toLp 2 fun i ↦ x i + (δ / r i) • (p i - x i) + δ • spsaUnitVec X b i (σ i) := by rfl
@[simp, grind =] theorem spsaAction_apply (X : ∀ i, Set (E i)) (b : SpsaBasis X) (x p : PiLp 2 E)
    (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) (i : ι) :
    spsaAction X b x p r δ σ i = x i + (δ / r i) • (p i - x i) + δ • spsaUnitVec X b i (σ i) := by
  rfl

/-- Feasibility preservation of `spsaAction` whenever `0 ≤ δ ≤ r i`. -/
theorem spsaAction_mem {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i)) (b : SpsaBasis X)
    {x p : PiLp 2 E} (hx : x ∈ feasibleSet X) (hp : p ∈ feasibleSet X) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : ∀ i, δ ≤ r i) (σ : SpsaDir X) :
    spsaAction X b x p r δ σ ∈ feasibleSet X := by
  rw [mem_feasibleSet_iff] at hx hp ⊢
  intro i; rw [spsaAction_apply]; have hdiv : (δ / r i) * r i = δ := div_mul_cancel₀ δ (hr i).ne'
  have hcomb : (1 - δ / r i) • x i + (δ / r i) • (p i + r i • spsaUnitVec X b i (σ i)) =
      x i + (δ / r i) • (p i - x i) + δ • spsaUnitVec X b i (σ i) := by
    simp only [sub_smul, one_smul, smul_add, smul_sub, smul_smul, hdiv]; abel
  rw [← hcomb]; have hp_pert : p i + r i • spsaUnitVec X b i (σ i) ∈ X i := by
    by_cases hdim : 0 < Module.finrank ℝ (vectorSpan ℝ (X i))
    · exact hp_ball i _ (spsaUnitVec_mem X b i (σ i)) (norm_spsaUnitVec_of_pos X b hdim (σ i))
    · have hzero : spsaUnitVec X b i (σ i) = 0 := by rw [spsaUnitVec_def, dite_eq_right hdim]
      simpa [hzero] using hp i
  exact hX i (hx i) hp_pert (sub_nonneg.2 ((div_le_one (hr i)).2 (hδ_le i)))
    (div_nonneg hδ_nn (hr i).le) (sub_add_cancel 1 (δ / r i))

/-- Single-player SPSA gradient estimator `(d_i / δ) • (u (spsaAction ...) • spsaUnitVec ...)`. -/
noncomputable def spsaSingleEstimate (X : ∀ i, Set (E i)) (b : SpsaBasis X) (u : PiLp 2 E → ℝ)
    (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) (i : ι) : E i :=
  ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) / δ) •
    (u (spsaAction X b x p r δ σ) • spsaUnitVec X b i (σ i))
/-- Definitional unfolding of `spsaSingleEstimate`. -/
theorem spsaSingleEstimate_def (X : ∀ i, Set (E i)) (b : SpsaBasis X) (u : PiLp 2 E → ℝ)
    (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) (i : ι) :
    spsaSingleEstimate X b u x p r δ σ i = ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) / δ) •
      (u (spsaAction X b x p r δ σ) • spsaUnitVec X b i (σ i)) := by rfl

/-- Joint SPSA payoff-gradient estimator across all players `i : ι` in `PiLp 2 E`. -/
noncomputable def spsaEstimate (X : ∀ i, Set (E i)) (b : SpsaBasis X) (u : ι → PiLp 2 E → ℝ)
    (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦ spsaSingleEstimate X b (u i) x p r δ σ i
/-- Definitional unfolding of `spsaEstimate`. -/
theorem spsaEstimate_def (X : ∀ i, Set (E i)) (b : SpsaBasis X) (u : ι → PiLp 2 E → ℝ)
    (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) : spsaEstimate X b u x p r δ σ =
    WithLp.toLp 2 fun i ↦ spsaSingleEstimate X b (u i) x p r δ σ i := by rfl
@[simp, grind =] theorem spsaEstimate_apply (X : ∀ i, Set (E i)) (b : SpsaBasis X)
    (u : ι → PiLp 2 E → ℝ) (x p : PiLp 2 E) (r : ι → ℝ) (δ : ℝ) (σ : SpsaDir X) (i : ι) :
    spsaEstimate X b u x p r δ σ i = spsaSingleEstimate X b (u i) x p r δ σ i := by rfl

/-- Pointwise $O(1 / \delta)$ norm bound on `spsaSingleEstimate`. -/
theorem norm_spsaSingleEstimate_le (X : ∀ i, Set (E i)) (b : SpsaBasis X) {u : PiLp 2 E → ℝ}
    {x p : PiLp 2 E} {r : ι → ℝ} {δ M : ℝ} (hδ : 0 < δ) (σ : SpsaDir X) (i : ι)
    (hu : |u (spsaAction X b x p r δ σ)| ≤ M) :
    ‖spsaSingleEstimate X b u x p r δ σ i‖ ≤
      (Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M / δ := by
  rw [spsaSingleEstimate_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hδ.le)]
  have hM : 0 ≤ M := (abs_nonneg _).trans hu
  calc ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) / δ) *
        (|u (spsaAction X b x p r δ σ)| * ‖spsaUnitVec X b i (σ i)‖)
      ≤ ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) / δ) * (M * 1) := by
        gcongr; exact norm_spsaUnitVec_le X b i (σ i)
    _ = (Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M / δ := by ring

end SpsaCore

/-! ### Section 2: Joint $O(1/\delta)$ Norm and $O(\delta)$ Bias Bounds -/

section SpsaFintype

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Pointwise $O(1 / \delta)$ Euclidean norm bound on `spsaEstimate`. -/
theorem norm_spsaEstimate_le (X : ∀ i, Set (E i)) (b : SpsaBasis X) {u : ι → PiLp 2 E → ℝ}
    {x p : PiLp 2 E} {r : ι → ℝ} {δ : ℝ} {M : ι → ℝ} (hδ : 0 < δ) (σ : SpsaDir X)
    (hu : ∀ i, |u i (spsaAction X b x p r δ σ)| ≤ M i) :
    ‖spsaEstimate X b u x p r δ σ‖ ≤
      Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M i) ^ 2) / δ := by
  rw [PiLp.norm_eq_of_L2]; have hsum : ∑ i : ι, ‖spsaEstimate X b u x p r δ σ i‖ ^ 2 ≤
      (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M i) ^ 2) / δ ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [spsaEstimate_apply, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_spsaSingleEstimate_le X b hδ σ i (hu i)) 2
  calc Real.sqrt (∑ i : ι, ‖spsaEstimate X b u x p r δ σ i‖ ^ 2)
      ≤ Real.sqrt ((∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M i) ^ 2) / δ ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M i) ^ 2) / δ := by
        rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hδ.le]

/-- Uniform $O(1 / \delta)$ norm bound on `spsaEstimate` over compact convex strategy sets. -/
theorem exists_norm_spsaEstimate_le {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i))
    (hX_conv : ∀ i, Convex ℝ (X i)) (b : SpsaBasis X) {u : ι → PiLp 2 E → ℝ}
    (hu_cont : ∀ i, ContinuousOn (u i) (feasibleSet X)) {p : PiLp 2 E} (hp : p ∈ feasibleSet X)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ feasibleSet X, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ∀ σ : SpsaDir X, ‖spsaEstimate X b u x p r δ σ‖ ≤ C / δ := by
  have hcomp : IsCompact (feasibleSet X) := isCompact_feasibleSet hX_comp
  have hM : ∀ i, ∃ M ≥ (0 : ℝ), ∀ y ∈ feasibleSet X, |u i y| ≤ M := fun i ↦ by
    by_cases hne : (feasibleSet X).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn hne (hu_cont i).norm
      exact ⟨max 0 ‖u i y₀‖, le_max_left _ _, fun y hy ↦ (hy₀ hy).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun y hy ↦ by simp [hne] at hy⟩
  choose M _ hM_bd using hM
  refine ⟨Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * M i) ^ 2),
    Real.sqrt_nonneg _, fun x hx δ hδ hδ_le σ ↦ norm_spsaEstimate_le X b hδ σ fun i ↦
      hM_bd i _ (spsaAction_mem hX_conv b hx hp hr hp_ball hδ.le hδ_le σ)⟩

private lemma abs_sub_sub_inner_gradient_le_of_lipschitzOn [∀ i, FiniteDimensional ℝ (E i)]
    {S : Set (PiLp 2 E)} (hS : Convex ℝ S) {f : PiLp 2 E → ℝ} {L : ℝ≥0}
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z) (hf_lip : LipschitzOnWith L (gradient f) S)
    {x y : PiLp 2 E} (hx : x ∈ S) (hy : y ∈ S) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  let ζ : PiLp 2 E := y - x; let γ : ℝ → PiLp 2 E := fun t ↦ x + t • ζ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ⟨ht0, ht1⟩ ↦ by
    have hcomb : (1 - t) • x + t • y = γ t := by
      dsimp only [γ, ζ]; rw [sub_smul, one_smul, smul_sub]; abel
    exact hcomb ▸ hS hx hy (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  have hcont : ContinuousOn (fun t : ℝ ↦ ⟪gradient f (γ t), ζ⟫_ℝ) (Set.Icc 0 1) :=
    (hf_lip.continuousOn.comp (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn hγ_mem).inner continuousOn_const
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ⟪gradient f (γ t), ζ⟫_ℝ t := by
    intro t ht; have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using ht
    have hline : HasDerivAt γ ζ t :=
      (((hasDerivAt_id t).smul_const ζ).const_add x).congr_deriv (one_smul ℝ ζ)
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hf_diff (γ t) (hγ_mem t ht_icc)).hasFDerivAt.comp_hasDerivAt t hline
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (by norm_num))
  have hdiff_eq : f y - f x - ⟪gradient f x, ζ⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (⟪gradient f (γ t), ζ⟫_ℝ - ⟪gradient f x, ζ⟫_ℝ) := by
    change ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), ζ⟫_ℝ = f (γ 1) - f (γ 0) at hftc
    rw [show γ 1 = y by simp [γ, ζ], show γ 0 = x by simp [γ]] at hftc
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul, hftc]
  rw [hdiff_eq, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (L : ℝ) * ‖ζ‖ ^ 2)
    fun t ht ↦ ?_).trans_eq (by dsimp only [ζ]; norm_num)
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    (Set.uIoc_of_le (zero_le_one' ℝ) ▸ Set.Ioc_subset_Icc_self) ht
  rw [Real.norm_eq_abs, ← inner_sub_left]; have hlip_t := hf_lip.norm_sub_le (hγ_mem t ht_icc) hx
  rw [show γ t - x = t • ζ by simp [γ], norm_smul, Real.norm_of_nonneg ht_icc.1] at hlip_t
  calc |⟪gradient f (γ t) - gradient f x, ζ⟫_ℝ|
      ≤ ‖gradient f (γ t) - gradient f x‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
    _ ≤ ((L : ℝ) * (t * ‖ζ‖)) * ‖ζ‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg ζ)
    _ ≤ ((L : ℝ) * (1 * ‖ζ‖)) * ‖ζ‖ := by gcongr; exact ht_icc.2
    _ = (L : ℝ) * ‖ζ‖ ^ 2 := by ring

end SpsaFintype

section SpsaBiasBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private def spsaSplitEquiv (X : ∀ i, Set (E i)) (i : ι) :
    SpsaDir X ≃ SpsaCoord X i × (∀ j : {j // j ≠ i}, SpsaCoord X j.1) where
  toFun σ := (σ i, fun j ↦ σ j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv σ := by
    funext j; dsimp only; by_cases h : j = i
    · subst h; rw [dite_eq_left rfl]
    · rw [dite_eq_right h]
  right_inv p := by
    rcases p with ⟨⟨k, s⟩, p2⟩
    refine Prod.ext (dite_eq_left rfl) (funext fun j ↦ ?_); dsimp only; rw [dite_eq_right j.2]

private lemma sum_spsaDir_pi_eq_zero (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) {F : Type*}
    [AddCommGroup F] [Module ℝ F] (g : SpsaDir X → E i →ₗ[ℝ] F)
    (hg : ∀ σ σ' : SpsaDir X, (∀ j ≠ i, σ j = σ' j) → g σ = g σ') :
    ∑ σ : SpsaDir X, g σ (spsaUnitVec X b i (σ i)) = 0 := by
  let e := spsaSplitEquiv X i; have hsum_e : (∑ σ : SpsaDir X, g σ (spsaUnitVec X b i (σ i))) =
      ∑ p, g (e.symm p) (spsaUnitVec X b i p.1) :=
    Fintype.sum_equiv e _ _ fun σ ↦ by rw [e.symm_apply_apply σ]; rfl
  rw [hsum_e, Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_eq_zero fun rest _ ↦ ?_
  let σ₀ : SpsaDir X := e.symm ((⟨0, lt_max_of_lt_right Nat.one_pos⟩, true), rest)
  have hconst : ∀ a, g (e.symm (a, rest)) = g σ₀ := fun a ↦
    hg _ σ₀ fun j hj ↦ by simp [σ₀, e, spsaSplitEquiv, hj]
  simp_rw [hconst, ← map_sum, sum_spsaUnitVec_eq_zero, map_zero]

variable [∀ i, FiniteDimensional ℝ (E i)]

private lemma sum_spsaDir_inner_self_eq (X : ∀ i, Set (E i)) (b : SpsaBasis X) (i : ι) (v : E i) :
    (Fintype.card (SpsaDir X) : ℝ)⁻¹ • ∑ σ : SpsaDir X,
      ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * ⟪v, spsaUnitVec X b i (σ i)⟫_ℝ) •
        spsaUnitVec X b i (σ i) = (vectorSpan ℝ (X i)).starProjection v := by
  by_cases hi : 0 < Module.finrank ℝ (vectorSpan ℝ (X i))
  · let e := spsaSplitEquiv X i; let d := Module.finrank ℝ (vectorSpan ℝ (X i))
    have hmax : max d 1 = d := max_eq_left hi
    let RType := ∀ j : {j // j ≠ i}, SpsaCoord X j.1
    have hsum_e : (∑ σ : SpsaDir X, ((d : ℝ) * ⟪v, spsaUnitVec X b i (σ i)⟫_ℝ) •
          spsaUnitVec X b i (σ i)) = ∑ p : SpsaCoord X i × RType,
          ((d : ℝ) * ⟪v, spsaUnitVec X b i p.1⟫_ℝ) • spsaUnitVec X b i p.1 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hsum_split : ∑ σ : SpsaDir X, ((d : ℝ) * ⟪v, spsaUnitVec X b i (σ i)⟫_ℝ) •
          spsaUnitVec X b i (σ i) = (Fintype.card RType : ℝ) • ∑ a : SpsaCoord X i,
          ((d : ℝ) * ⟪v, spsaUnitVec X b i a⟫_ℝ) • spsaUnitVec X b i a := by
      rw [hsum_e, Fintype.sum_prod_type]; simp only [RType, Finset.sum_const, Finset.card_univ]
      rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum_a : ∑ a : SpsaCoord X i, ((d : ℝ) * ⟪v, spsaUnitVec X b i a⟫_ℝ) •
          spsaUnitVec X b i a = ((2 * d : ℕ) : ℝ) • ∑ k : Fin d, ⟪(b i k : E i), v⟫_ℝ •
            (b i k : E i) := by
      rw [Fintype.sum_prod_type]; have hbool : ∀ k : Fin (max d 1),
          ∑ s : Bool, ((d : ℝ) * ⟪v, spsaUnitVec X b i (k, s)⟫_ℝ) • spsaUnitVec X b i (k, s) =
            (2 * (d : ℝ)) • (⟪(b i ⟨k.1, lt_of_lt_of_eq k.2 hmax⟩ : E i), v⟫_ℝ •
              (b i ⟨k.1, lt_of_lt_of_eq k.2 hmax⟩ : E i)) := fun k ↦ by
        rw [Fintype.sum_bool, ← Bool.not_true, spsaUnitVec_flip X b i k true]
        set u : E i := (b i ⟨k.1, lt_of_lt_of_eq k.2 hmax⟩ : E i)
        have h1 : spsaUnitVec X b i (k, true) = u := by
          simp [u, spsaUnitVec_def, dite_eq_left hi, d]
        rw [h1, inner_neg_right, real_inner_comm v u]; module
      simp_rw [hbool, ← Finset.smul_sum]
      have hsum_fin : (∑ k : Fin (max d 1), ⟪(b i ⟨k.1, lt_of_lt_of_eq k.2 hmax⟩ : E i), v⟫_ℝ •
            (b i ⟨k.1, lt_of_lt_of_eq k.2 hmax⟩ : E i)) =
          ∑ k : Fin d, ⟪(b i k : E i), v⟫_ℝ • (b i k : E i) :=
        Fintype.sum_equiv (Fin.castOrderIso hmax).toEquiv _ _ fun _ ↦ rfl
      rw [hsum_fin]; push_cast; rfl
    have hcard_eq : (Fintype.card (SpsaDir X) : ℝ) =
        ((2 * d : ℕ) : ℝ) * (Fintype.card RType : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, hmax]; push_cast; ring
    have hproj : (vectorSpan ℝ (X i)).starProjection v =
        ∑ k : Fin d, ⟪(b i k : E i), v⟫_ℝ • (b i k : E i) := by
      simpa [sum_apply, InnerProductSpace.rankOne_apply] using
        DFunLike.congr_fun ((b i).starProjection_eq_sum_rankOne) v
    have : Nonempty RType := ⟨fun _ ↦ (⟨0, lt_max_of_lt_right Nat.one_pos⟩, true)⟩
    have h2d_ne : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrest_ne : (Fintype.card RType : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcancel : (((2 * d : ℕ) : ℝ) * (Fintype.card RType : ℝ))⁻¹ *
        (Fintype.card RType : ℝ) * ((2 * d : ℕ) : ℝ) = 1 := by field_simp
    rw [hsum_split, hsum_a, hcard_eq, hproj, smul_smul, smul_smul, hcancel, one_smul]
  · have hd0 : Module.finrank ℝ (vectorSpan ℝ (X i)) = 0 := Nat.eq_zero_of_not_pos hi
    simp [hd0, Submodule.finrank_eq_zero.mp hd0]

/-- Pointwise $O(\delta)$ uniform-expectation bias bound for `spsaSingleEstimate`. -/
theorem norm_expectation_spsaSingleEstimate_sub_le {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    (b : SpsaBasis X) {f : PiLp 2 E → ℝ} {L : ℝ≥0}
    (hf_diff : ∀ y ∈ feasibleSet X, DifferentiableAt ℝ f y)
    (hf_lip : LipschitzOnWith L (gradient f) (feasibleSet X)) {x p : PiLp 2 E}
    (hx : x ∈ feasibleSet X) (hp : p ∈ feasibleSet X) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ i, δ ≤ r i) (i : ι) :
    ‖((Fintype.card (SpsaDir X) : ℝ)⁻¹ • ∑ σ : SpsaDir X, spsaSingleEstimate X b f x p r δ σ i) -
      (vectorSpan ℝ (X i)).starProjection (gradient (fun z ↦ f (updateProfile x i z)) (x i))‖ ≤
      (Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L : ℝ) *
        (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
  let d := Module.finrank ℝ (vectorSpan ℝ (X i)); let N : ℝ := (Fintype.card (SpsaDir X) : ℝ)
  let ζ : SpsaDir X → PiLp 2 E := fun σ ↦ spsaAction X b x p r δ σ - x
  have hζ_apply : ∀ σ j, ζ σ j = (δ / r j) • (p j - x j) + δ • spsaUnitVec X b j (σ j) :=
    fun σ j ↦ by simp only [ζ, PiLp.sub_apply, spsaAction_apply]; abel
  let rem : SpsaDir X → ℝ := fun σ ↦ f (spsaAction X b x p r δ σ) - f x - ⟪gradient f x, ζ σ⟫_ℝ
  have hrem_bd : ∀ σ, |rem σ| ≤ (L : ℝ) * ‖ζ σ‖ ^ 2 := fun σ ↦
    abs_sub_sub_inner_gradient_le_of_lipschitzOn (convex_feasibleSet hX) hf_diff hf_lip hx
      (spsaAction_mem hX b hx hp hr hp_ball hδ_pos.le hδ_le σ)
  have hζ_norm_sq : ∀ σ, ‖ζ σ‖ ^ 2 ≤ δ ^ 2 * ∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2 := fun σ ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hζ_apply σ j, ← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖(δ / r j) • (p j - x j) + δ • spsaUnitVec X b j (σ j)‖
        ≤ ‖(δ / r j) • (p j - x j)‖ + ‖δ • spsaUnitVec X b j (σ j)‖ := norm_add_le _ _
      _ = (δ / r j) * ‖p j - x j‖ + δ * ‖spsaUnitVec X b j (σ j)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ_pos.le (hr j).le),
            Real.norm_of_nonneg hδ_pos.le]
      _ ≤ (δ / r j) * ‖p j - x j‖ + δ * 1 := by gcongr; exact norm_spsaUnitVec_le X b j (σ j)
      _ = δ * (‖p j - x j‖ / r j + 1) := by ring
  have hdecomp : ∀ σ, spsaSingleEstimate X b f x p r δ σ i =
        (((d : ℝ) / δ) * (f x + ∑ j ∈ Finset.univ.erase i,
          ⟪gradient f x j, ζ σ j⟫_ℝ + (δ / r i) * ⟪gradient f x i, p i - x i⟫_ℝ)) •
          spsaUnitVec X b i (σ i) +
        ((d : ℝ) * ⟪gradient f x i, spsaUnitVec X b i (σ i)⟫_ℝ) • spsaUnitVec X b i (σ i) +
        (((d : ℝ) / δ) * rem σ) • spsaUnitVec X b i (σ i) := fun σ ↦ by
    have hf_eq : f (spsaAction X b x p r δ σ) = f x + ⟪gradient f x, ζ σ⟫_ℝ + rem σ := by
      dsimp only [rem]; ring
    have hinner_eq : ⟪gradient f x, ζ σ⟫_ℝ =
        (∑ j ∈ Finset.univ.erase i, ⟪gradient f x j, ζ σ j⟫_ℝ +
          (δ / r i) * ⟪gradient f x i, p i - x i⟫_ℝ) +
        δ * ⟪gradient f x i, spsaUnitVec X b i (σ i)⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ ⟪gradient f x j, ζ σ j⟫_ℝ) (Finset.mem_univ i),
        hζ_apply σ i, inner_add_right, inner_smul_right, inner_smul_right]; ring
    rw [spsaSingleEstimate_def, hf_eq, hinner_eq]
    simp only [← add_smul, smul_smul]; congr 1; field_simp [hδ_pos.ne']; ring
  have hsum_zero : ∑ σ : SpsaDir X, (((d : ℝ) / δ) * (f x + ∑ j ∈ Finset.univ.erase i,
        ⟪gradient f x j, ζ σ j⟫_ℝ + (δ / r i) * ⟪gradient f x i, p i - x i⟫_ℝ)) •
        spsaUnitVec X b i (σ i) = 0 :=
    sum_spsaDir_pi_eq_zero X b i (fun σ ↦ (((d : ℝ) / δ) * (f x + ∑ j ∈ Finset.univ.erase i,
        ⟪gradient f x j, ζ σ j⟫_ℝ + (δ / r i) * ⟪gradient f x i, p i - x i⟫_ℝ)) • LinearMap.id)
      fun σ σ' hne ↦ by
        congr 2; exact congrArg (· + _) (congrArg (f x + ·) (Finset.sum_congr rfl fun j hj ↦ by
          rw [hζ_apply σ j, hζ_apply σ' j, hne j (Finset.mem_erase.mp hj).1]))
  have havg_eq : ((N⁻¹ • ∑ σ : SpsaDir X, spsaSingleEstimate X b f x p r δ σ i) -
        (vectorSpan ℝ (X i)).starProjection (gradient (fun z ↦ f (updateProfile x i z)) (x i))) =
      N⁻¹ • ∑ σ : SpsaDir X, (((d : ℝ) / δ) * rem σ) • spsaUnitVec X b i (σ i) := by
    have hsum_decomp : ∑ σ : SpsaDir X, spsaSingleEstimate X b f x p r δ σ i =
        (∑ σ : SpsaDir X, ((d : ℝ) * ⟪gradient f x i, spsaUnitVec X b i (σ i)⟫_ℝ) •
          spsaUnitVec X b i (σ i)) +
        ∑ σ : SpsaDir X, (((d : ℝ) / δ) * rem σ) • spsaUnitVec X b i (σ i) := by
      simp_rw [hdecomp, Finset.sum_add_distrib, hsum_zero, zero_add]
    rw [hsum_decomp, smul_add, gradient_updateProfile_eq (hf_diff x hx) i,
      sum_spsaDir_inner_self_eq X b i (gradient f x i), add_sub_cancel_left]
  rw [havg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hterm_bd : ∀ σ : SpsaDir X, ‖(((d : ℝ) / δ) * rem σ) • spsaUnitVec X b i (σ i)‖ ≤
        (d : ℝ) * (L : ℝ) * (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := fun σ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ_pos.le)]
    calc ((d : ℝ) / δ) * |rem σ| * ‖spsaUnitVec X b i (σ i)‖
        ≤ ((d : ℝ) / δ) * ((L : ℝ) * (δ ^ 2 * ∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2)) * 1 := by
          gcongr
          · exact (hrem_bd σ).trans (mul_le_mul_of_nonneg_left (hζ_norm_sq σ) (NNReal.coe_nonneg L))
          · exact norm_spsaUnitVec_le X b i (σ i)
      _ = (d : ℝ) * (L : ℝ) * (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
          field_simp [hδ_pos.ne']
  have hsum_bd := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun σ _ ↦ hterm_bd σ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_bd
  have : Nonempty (SpsaDir X) := ⟨fun _ ↦ (⟨0, lt_max_of_lt_right Nat.one_pos⟩, true)⟩
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  calc N⁻¹ * ‖∑ σ : SpsaDir X, (((d : ℝ) / δ) * rem σ) • spsaUnitVec X b i (σ i)‖
      ≤ N⁻¹ * (N * ((d : ℝ) * (L : ℝ) * (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ)) :=
          mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.2 hN_pos.le)
    _ = (d : ℝ) * (L : ℝ) * (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
        rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- Pointwise $O(\delta)$ uniform-expectation bias bound for joint `spsaEstimate`. -/
theorem norm_expectation_spsaEstimate_sub_le {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    (b : SpsaBasis X) {u : ι → PiLp 2 E → ℝ} {L : ι → ℝ≥0}
    (hu_diff : ∀ i, ∀ y ∈ feasibleSet X, DifferentiableAt ℝ (u i) y)
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (u i)) (feasibleSet X)) {x p : PiLp 2 E}
    (hx : x ∈ feasibleSet X) (hp : p ∈ feasibleSet X) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ i, δ ≤ r i) :
    ‖((Fintype.card (SpsaDir X) : ℝ)⁻¹ • ∑ σ : SpsaDir X, spsaEstimate X b u x p r δ σ) -
      payFieldTangent X u x‖ ≤
      Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L i : ℝ)) ^ 2) *
        (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
  have hcoord : ∀ i : ι, (((Fintype.card (SpsaDir X) : ℝ)⁻¹ •
        ∑ σ : SpsaDir X, spsaEstimate X b u x p r δ σ) - payFieldTangent X u x) i =
      ((Fintype.card (SpsaDir X) : ℝ)⁻¹ • ∑ σ : SpsaDir X, spsaSingleEstimate X b (u i) x p r δ σ i)
        - (vectorSpan ℝ (X i)).starProjection
            (gradient (fun z ↦ u i (updateProfile x i z)) (x i)) := fun i ↦ by
    rw [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, payFieldTangent_apply]
    simp only [spsaEstimate_apply]
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ i : ι, ‖(((Fintype.card (SpsaDir X) : ℝ)⁻¹ •
        ∑ σ : SpsaDir X, spsaEstimate X b u x p r δ σ) - payFieldTangent X u x) i‖ ^ 2 ≤
      (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L i : ℝ)) ^ 2) *
        ((∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ) ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hcoord i, ← mul_pow]
    have hsingle := norm_expectation_spsaSingleEstimate_sub_le hX b (hu_diff i) (hu_lip i) hx hp hr
      hp_ball hδ_pos hδ_le i
    rw [mul_assoc] at hsingle; exact pow_le_pow_left₀ (norm_nonneg _) hsingle 2
  have hnonneg : 0 ≤ (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ_pos.le
  calc Real.sqrt (∑ i : ι, _)
      ≤ Real.sqrt ((∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L i : ℝ)) ^ 2) *
          ((∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L i : ℝ)) ^ 2) *
          (∑ j : ι, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq hnonneg,
          mul_assoc]

/-- Uniform $O(\delta)$ bias bound for `spsaEstimate` across compact convex strategy sets. -/
theorem exists_norm_expectation_spsaEstimate_sub_le {X : ∀ i, Set (E i)}
    (hX_comp : ∀ i, IsCompact (X i)) (hX_conv : ∀ i, Convex ℝ (X i)) (b : SpsaBasis X)
    {u : ι → PiLp 2 E → ℝ} {L : ι → ℝ≥0}
    (hu_diff : ∀ i, ∀ y ∈ feasibleSet X, DifferentiableAt ℝ (u i) y)
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (u i)) (feasibleSet X)) {p : PiLp 2 E}
    (hp : p ∈ feasibleSet X) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ feasibleSet X, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ‖((Fintype.card (SpsaDir X) : ℝ)⁻¹ • ∑ σ : SpsaDir X, spsaEstimate X b u x p r δ σ) -
        payFieldTangent X u x‖ ≤ C * δ := by
  have hD : ∀ j, ∃ D ≥ (0 : ℝ), ∀ x ∈ feasibleSet X, ‖p j - x j‖ ≤ D := fun j ↦ by
    by_cases hne : (feasibleSet X).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := (isCompact_feasibleSet hX_comp).exists_isMaxOn hne
        (Continuous.norm (continuous_const.sub (PiLp.proj (𝕜 := ℝ) 2 E j).continuous)).continuousOn
      exact ⟨max 0 ‖p j - y₀ j‖, le_max_left _ _, fun x hx ↦ (hy₀ hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, le_rfl, fun x hx ↦ by simp [hne] at hx⟩
  choose D _ hD_bd using hD
  refine ⟨Real.sqrt (∑ i : ι, ((Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) * (L i : ℝ)) ^ 2) *
      (∑ j : ι, (D j / r j + 1) ^ 2),
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    fun x hx δ hδ_pos hδ_le ↦ ?_⟩
  refine (norm_expectation_spsaEstimate_sub_le hX_conv b hu_diff hu_lip hx hp hr hp_ball hδ_pos
    hδ_le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ ?_) (Real.sqrt_nonneg _)) hδ_pos.le)
  exact pow_le_pow_left₀ (add_nonneg (div_nonneg (norm_nonneg _) (hr j).le) zero_le_one)
    (add_le_add_left (div_le_div_of_nonneg_right (hD_bd j x hx) (hr j).le) 1) 2

private lemma condExp_finset_sum_ae {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {κ : Type*} (s : Finset κ)
    {f : κ → Ω → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := condExp_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); simp_rw [← Finset.sum_fn] at h1
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [Finset.sum_apply, Pi.add_apply] at h1ω h2ω ⊢; rw [h1ω, h2ω]

/-- Conditional-expectation $O(\delta)$ bias bound for `spsaEstimate`. -/
theorem norm_condExp_spsaEstimate_sub_le {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {X : ∀ i, Set (E i)} (hX_comp : ∀ i, IsCompact (X i)) (hX_conv : ∀ i, Convex ℝ (X i))
    (b : SpsaBasis X) {u : ι → PiLp 2 E → ℝ} {L : ι → ℝ≥0}
    (hu_diff : ∀ i, ∀ y ∈ feasibleSet X, DifferentiableAt ℝ (u i) y)
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (u i)) (feasibleSet X)) {p : PiLp 2 E}
    (hp : p ∈ feasibleSet X) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i)
    {x : Ω → PiLp 2 E} (hx_sm : StronglyMeasurable[m] x) (hx_mem : ∀ ω, x ω ∈ feasibleSet X)
    {δ : Ω → ℝ} (hδ_sm : StronglyMeasurable[m] δ) (hδ_pos : ∀ ω, 0 < δ ω)
    (hδ_le : ∀ ω i, δ ω ≤ r i) (hδ_inv_int : Integrable (fun ω ↦ (δ ω)⁻¹) μ)
    {σ : Ω → SpsaDir X} (hσ_meas : Measurable σ)
    (hσ_indep : Indep m (MeasurableSpace.comap σ MeasurableSpace.pi) μ)
    (hσ_unif : ∀ d : SpsaDir X, μ.real (σ ⁻¹' {d}) = (Fintype.card (SpsaDir X) : ℝ)⁻¹) :
    ∃ C ≥ (0 : ℝ), ∀ᵐ ω ∂μ, ‖μ[fun ω' ↦ spsaEstimate X b u (x ω') p r (δ ω') (σ ω') | m] ω -
        payFieldTangent X u (x ω)‖ ≤ C * δ ω := by
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  have hu_cont : ∀ i, ContinuousOn (u i) (feasibleSet X) :=
    fun i y hy ↦ (hu_diff i y hy).continuousAt.continuousWithinAt
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_norm_spsaEstimate_le hX_comp hX_conv b hu_cont hp hr hp_ball
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    exists_norm_expectation_spsaEstimate_sub_le hX_comp hX_conv b hu_diff hu_lip hp hr hp_ball
  let G : SpsaDir X → Ω → PiLp 2 E := fun d ω ↦ spsaEstimate X b u (x ω) p r (δ ω) d
  let ind : SpsaDir X → Ω → ℝ := fun d ↦ Set.indicator (σ ⁻¹' {d}) 1
  let Sdom : Set (PiLp 2 E × ℝ) := {z | z.1 ∈ feasibleSet X ∧ 0 < z.2 ∧ ∀ j, z.2 ≤ r j}
  have hG_sm : ∀ d, StronglyMeasurable[m] (G d) := fun d ↦ by
    have hact_cont : Continuous (fun z : PiLp 2 E × ℝ ↦ spsaAction X b z.1 p r z.2 d) := by
      refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ E).symm.continuous
        (continuous_pi fun i ↦ ?_)
      have hx_c : Continuous (fun z : PiLp 2 E × ℝ ↦ z.1 i) :=
        (PiLp.proj (𝕜 := ℝ) 2 E i).continuous.comp continuous_fst
      exact (hx_c.add ((continuous_snd.div_const (r i)).smul (continuous_const.sub hx_c))).add
        (continuous_snd.smul continuous_const)
    have hφ_cont :
        ContinuousOn (fun z : PiLp 2 E × ℝ ↦ spsaEstimate X b u z.1 p r z.2 d) Sdom := by
      refine ContinuousOn.comp (PiLp.continuousLinearEquiv 2 ℝ E).symm.continuous.continuousOn
        (continuousOn_pi.2 fun i ↦ ?_) (Set.mapsTo_univ _ _)
      have h1 : ContinuousOn (fun z : PiLp 2 E × ℝ ↦ (Module.finrank ℝ (vectorSpan ℝ (X i)) : ℝ) /
          z.2) Sdom := continuousOn_const.div continuousOn_snd fun _ hz ↦ ne_of_gt hz.2.1
      have h2 : ContinuousOn (fun z : PiLp 2 E × ℝ ↦ u i (spsaAction X b z.1 p r z.2 d)) Sdom :=
        (hu_cont i).comp hact_cont.continuousOn fun _ hz ↦
          spsaAction_mem hX_conv b hz.1 hp hr hp_ball hz.2.1.le hz.2.2 d
      exact h1.smul (h2.smul continuousOn_const)
    have hpair_sm : StronglyMeasurable[m]
        (fun ω ↦ (⟨(x ω, δ ω), ⟨hx_mem ω, hδ_pos ω, hδ_le ω⟩⟩ : Sdom)) :=
      (Embedding.comp_stronglyMeasurable_iff (m := m) (f := fun ω ↦ (⟨(x ω, δ ω), ⟨hx_mem ω,
          hδ_pos ω, hδ_le ω⟩⟩ : Sdom)) Topology.IsEmbedding.subtypeVal).mp (hx_sm.prodMk hδ_sm)
    exact (continuousOn_iff_continuous_domRestrict.1 hφ_cont).comp_stronglyMeasurable hpair_sm
  have hσ_le : MeasurableSpace.comap σ MeasurableSpace.pi ≤ mΩ := hσ_meas.comap_le
  have hind_sm : ∀ d, StronglyMeasurable[MeasurableSpace.comap σ MeasurableSpace.pi] (ind d) :=
    fun d ↦ stronglyMeasurable_const.indicator ⟨{d}, MeasurableSet.singleton d, rfl⟩
  have hind_int : ∀ d, Integrable (ind d) μ :=
    fun d ↦ (integrable_const (1 : ℝ)).indicator (hσ_meas (MeasurableSet.singleton d))
  have hind_G_int : ∀ d, Integrable (ind d • G d) μ := fun d ↦ by
    refine (hδ_inv_int.const_mul C₂).mono'
      (((hind_sm d).mono hσ_le).smul ((hG_sm d).mono hm)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Pi.smul_apply', norm_smul]; dsimp only [ind]; by_cases hω : ω ∈ σ ⁻¹' {d}
    · rw [Set.indicator_of_mem hω _, Pi.one_apply, norm_one, one_mul, ← div_eq_mul_inv]
      exact hC₂ (x ω) (hx_mem ω) (δ ω) (hδ_pos ω) (hδ_le ω) d
    · rw [Set.indicator_of_notMem hω _, norm_zero, zero_mul]
      exact mul_nonneg hC₂_nn (inv_nonneg.2 (hδ_pos ω).le)
  have hsum_eq : (fun ω' ↦ spsaEstimate X b u (x ω') p r (δ ω') (σ ω')) =
      ∑ d : SpsaDir X, ind d • G d := by
    funext ω'; rw [Finset.sum_apply, Finset.sum_eq_single (σ ω')]
    · simp [ind, G]
    · intro d _ hd; simp [ind, G, hd.symm]
    · simp
  have hce_term : ∀ d : SpsaDir X,
      μ[ind d • G d | m] =ᵐ[μ] fun ω ↦ (Fintype.card (SpsaDir X) : ℝ)⁻¹ • G d ω := fun d ↦ by
    have hpull := condExp_smul_of_aestronglyMeasurable_right (hind_int d) (hind_G_int d)
      (hG_sm d).aestronglyMeasurable
    have hindep := condExp_indep_eq hσ_le hm (hind_sm d) hσ_indep.symm
    have hint_val : μ[ind d] = (Fintype.card (SpsaDir X) : ℝ)⁻¹ := by
      dsimp only [ind]; rw [integral_indicator_one (hσ_meas (MeasurableSet.singleton d)),
        hσ_unif d]
    filter_upwards [hpull, hindep] with ω h1 h2; rw [h1, Pi.smul_apply', h2, hint_val]
  have hce_all : ∀ᵐ ω ∂μ, μ[fun ω' ↦ spsaEstimate X b u (x ω') p r (δ ω') (σ ω') | m] ω =
        (Fintype.card (SpsaDir X) : ℝ)⁻¹ •
          ∑ d : SpsaDir X, spsaEstimate X b u (x ω) p r (δ ω) d := by
    have hcsum := (condExp_congr_ae (.of_forall fun ω' ↦ congrFun hsum_eq ω')).trans
      (condExp_finset_sum_ae (m := m) Finset.univ (fun d _ ↦ hind_G_int d))
    filter_upwards [hcsum, ae_all_iff.mpr hce_term] with ω hsum hd
    simp only [Finset.sum_apply] at hsum; rw [hsum]; simp_rw [hd, ← Finset.smul_sum]; rfl
  refine ⟨C₁, hC₁_nn, ?_⟩; filter_upwards [hce_all] with ω hω
  rw [hω]; exact hC₁ (x ω) (hx_mem ω) (δ ω) (hδ_pos ω) (hδ_le ω)

end SpsaBiasBounds

/-! ### Section 3: Direct `ContinuousGame` SPSA Bridges and $C^1$ Counterexample -/

section ContinuousGameSpsaBridge

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Feasibility preservation of `spsaAction G.X` on `G.feasibleSet` for `G : ContinuousGame N E`. -/
theorem ContinuousGame.spsaAction_mem (G : ContinuousGame N E) (b : SpsaBasis G.X)
    {x p : PiLp 2 E} (hx : x ∈ G.feasibleSet) (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : ∀ i, δ ≤ r i) (σ : SpsaDir G.X) :
    spsaAction G.X b x p r δ σ ∈ G.feasibleSet := by
  rw [G.feasibleSet_eq] at hx hp ⊢
  exact Papers.arxiv_2512_08138.spsaAction_mem G.convex_X b hx hp hr hp_ball hδ_nn hδ_le σ

/-- Uniform $O(1 / \delta)$ norm bound on `spsaEstimate G.X b G.u` over `G.feasibleSet`. -/
theorem ContinuousGame.exists_norm_spsaEstimate_le (G : ContinuousGame N E) (b : SpsaBasis G.X)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ G.feasibleSet, ∀ δ : ℝ, 0 < δ → (∀ i, δ ≤ r i) →
      ∀ σ : SpsaDir G.X, ‖spsaEstimate G.X b G.u x p r δ σ‖ ≤ C / δ := by
  simp_rw [G.feasibleSet_eq] at hp ⊢
  exact Papers.arxiv_2512_08138.exists_norm_spsaEstimate_le G.isCompact_X G.convex_X b
    (fun i ↦ (G.contDiff_u i).continuous.continuousOn) hp hr hp_ball

/-- Pointwise $O(\delta)$ uniform-expectation bias bound against `G.payFieldTangent x`. -/
theorem ContinuousGame.norm_expectation_spsaEstimate_sub_le (G : ContinuousGame N E)
    (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {x p : PiLp 2 E} (hx : x ∈ G.feasibleSet) (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ}
    (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ i, δ ≤ r i) :
    ‖((Fintype.card (SpsaDir G.X) : ℝ)⁻¹ • ∑ σ : SpsaDir G.X, spsaEstimate G.X b G.u x p r δ σ) -
      G.payFieldTangent x‖ ≤
      Real.sqrt (∑ i : Fin N, ((Module.finrank ℝ (vectorSpan ℝ (G.X i)) : ℝ) * (L i : ℝ)) ^ 2) *
        (∑ j : Fin N, (‖p j - x j‖ / r j + 1) ^ 2) * δ := by
  rw [← G.payFieldTangent_eq]; rw [G.feasibleSet_eq] at hx hp hu_lip
  exact Papers.arxiv_2512_08138.norm_expectation_spsaEstimate_sub_le G.convex_X b
    (fun i y _ ↦ (G.contDiff_u i).differentiable one_ne_zero y) hu_lip hx hp hr hp_ball hδ_pos hδ_le

/-- Conditional-expectation $O(\delta)$ bias bound against `G.payFieldTangent (x ω)`. -/
theorem ContinuousGame.norm_condExp_spsaEstimate_sub_le (G : ContinuousGame N E)
    {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (b : SpsaBasis G.X) {L : Fin N → ℝ≥0}
    (hu_lip : ∀ i, LipschitzOnWith (L i) (gradient (G.u i)) G.feasibleSet)
    {p : PiLp 2 E} (hp : p ∈ G.feasibleSet) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (hp_ball : ∀ i (v : E i), v ∈ vectorSpan ℝ (G.X i) → ‖v‖ = 1 → p i + r i • v ∈ G.X i)
    {x : Ω → PiLp 2 E} (hx_sm : StronglyMeasurable[m] x) (hx_mem : ∀ ω, x ω ∈ G.feasibleSet)
    {δ : Ω → ℝ} (hδ_sm : StronglyMeasurable[m] δ) (hδ_pos : ∀ ω, 0 < δ ω)
    (hδ_le : ∀ ω i, δ ω ≤ r i) (hδ_inv_int : Integrable (fun ω ↦ (δ ω)⁻¹) μ)
    {σ : Ω → SpsaDir G.X} (hσ_meas : Measurable σ)
    (hσ_indep : Indep m (MeasurableSpace.comap σ MeasurableSpace.pi) μ)
    (hσ_unif : ∀ d : SpsaDir G.X, μ.real (σ ⁻¹' {d}) = (Fintype.card (SpsaDir G.X) : ℝ)⁻¹) :
    ∃ C ≥ (0 : ℝ), ∀ᵐ ω ∂μ,
      ‖μ[fun ω' ↦ spsaEstimate G.X b G.u (x ω') p r (δ ω') (σ ω') | m] ω -
        G.payFieldTangent (x ω)‖ ≤ C * δ ω := by
  simp_rw [← G.payFieldTangent_eq]; rw [G.feasibleSet_eq] at hp hu_lip
  have hx_mem' : ∀ ω, x ω ∈ Papers.arxiv_2512_08138.feasibleSet G.X := by
    simpa only [G.feasibleSet_eq] using hx_mem
  exact Papers.arxiv_2512_08138.norm_condExp_spsaEstimate_sub_le m hm G.isCompact_X G.convex_X b
    (fun i y _ ↦ (G.contDiff_u i).differentiable one_ne_zero y) hu_lip hp hr hp_ball hx_sm hx_mem'
    hδ_sm hδ_pos hδ_le hδ_inv_int hσ_meas hσ_indep hσ_unif

end ContinuousGameSpsaBridge

section SpsaCounterexample

private lemma hasDerivAt_three_halves_pos_part (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * (max y 0) ^ ((3 : ℝ) / 2)) (Real.sqrt (max t 0)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun y : ℝ ↦ (2 / 3 : ℝ) * (max y 0) ^ ((3 : ℝ) / 2)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with y hy
      rw [max_eq_right hy.le, Real.zero_rpow (by norm_num), mul_zero]
    rw [max_eq_right ht.le, Real.sqrt_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero,
      Real.sqrt_zero, sub_zero, zero_add, smul_eq_mul]
    have htend : Tendsto (fun h : ℝ ↦ (2 / 3 : ℝ) * |h| ^ ((1 : ℝ) / 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := ((continuous_abs.rpow_const (p := (1 : ℝ) / 2) fun _ ↦ Or.inr
          (by norm_num)).const_mul (2 / 3 : ℝ)).tendsto (0 : ℝ)
      simp only [abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend; filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_inv]; rcases le_total h 0 with hle | hge
    · rw [max_eq_right hle, Real.zero_rpow (by norm_num), mul_zero, abs_zero, mul_zero]; positivity
    · have hpos : 0 < h := lt_of_le_of_ne hge hh.symm
      rw [max_eq_left hpos.le,
        abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _)),
        abs_of_pos hpos, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
        Real.rpow_one, mul_left_comm (2 / 3 : ℝ) h, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · have hev : (fun y : ℝ ↦ (2 / 3 : ℝ) * (max y 0) ^ ((3 : ℝ) / 2)) =ᶠ[𝓝 t]
        fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ ((3 : ℝ) / 2) := by
      filter_upwards [eventually_gt_nhds ht] with y hy; rw [max_eq_left hy.le]
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul
      (2 / 3 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left ht.le, Real.sqrt_eq_rpow]; ring_nf

private def c1BiasX₀ : ∀ _ : Unit, Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
private noncomputable def c1BiasPhi : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * (max t 0) ^ ((3 : ℝ) / 2)
private noncomputable def c1BiasU₀ : PiLp 2 (fun _ : Unit ↦ ℝ) → ℝ :=
  c1BiasPhi ∘ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Unit ↦ ℝ) ()
private noncomputable def c1BiasP₀ : PiLp 2 (fun _ : Unit ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
private noncomputable def c1BiasR₀ : Unit → ℝ := fun _ ↦ (1 / 2 : ℝ)

private lemma c1Bias_finrank (i : Unit) : Module.finrank ℝ (vectorSpan ℝ (c1BiasX₀ i)) = 1 := by
  cases i; have hvspan : vectorSpan ℝ (c1BiasX₀ ()) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have h1 : (1 : ℝ) - 0 ∈ vectorSpan ℝ (c1BiasX₀ ()) :=
      vsub_mem_vectorSpan ℝ (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ c1BiasX₀ ())
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ c1BiasX₀ ())
    rw [sub_zero] at h1
    simpa only [smul_eq_mul, mul_one] using (vectorSpan ℝ (c1BiasX₀ ())).smul_mem v h1
  rw [hvspan, finrank_top, Module.finrank_self]

private lemma c1_bias_example_norm_eq (b₀ : SpsaBasis c1BiasX₀) {δ : ℝ} (hδ_pos : 0 < δ) :
    ‖((Fintype.card (SpsaDir c1BiasX₀) : ℝ)⁻¹ • ∑ σ : SpsaDir c1BiasX₀,
          spsaEstimate c1BiasX₀ b₀ (fun _ ↦ c1BiasU₀) 0 c1BiasP₀ c1BiasR₀ δ σ)‖ =
      (2 * Real.sqrt 2 / 3) * Real.sqrt δ := by
  have hdim := c1Bias_finrank ()
  have hdim_pos : 0 < Module.finrank ℝ (vectorSpan ℝ (c1BiasX₀ ())) := by
    rw [hdim]; exact Nat.one_pos
  let e₀ : ℝ := (b₀ () ⟨0, hdim_pos⟩ : ℝ); have he₀_cases : e₀ = 1 ∨ e₀ = -1 := by
    have hn1 : ‖e₀‖ = 1 := (b₀ ()).orthonormal.1 ⟨0, hdim_pos⟩
    rw [Real.norm_eq_abs] at hn1; exact (abs_eq (zero_le_one' ℝ)).mp hn1
  have hsum_val : ((Fintype.card (SpsaDir c1BiasX₀) : ℝ)⁻¹ • ∑ σ : SpsaDir c1BiasX₀,
          spsaEstimate c1BiasX₀ b₀ (fun _ ↦ c1BiasU₀) 0 c1BiasP₀ c1BiasR₀ δ σ) () =
      (2 * Real.sqrt 2 / 3) * Real.sqrt δ := by
    rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      show Fintype.card (SpsaDir c1BiasX₀) = 2 by simp [SpsaDir, SpsaCoord, c1Bias_finrank]]
    let eS : SpsaDir c1BiasX₀ ≃ Bool :=
      { toFun := fun σ ↦ (σ ()).2
        invFun := fun s i ↦ (⟨0, by rw [c1Bias_finrank i]; exact Nat.one_pos⟩, s)
        left_inv := fun σ ↦ by
          ext i
          · exact (Nat.lt_one_iff.mp (lt_of_lt_of_eq (σ i).1.isLt
              (by rw [c1Bias_finrank i]; norm_num))).symm
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv eS _
      (fun s ↦ spsaEstimate c1BiasX₀ b₀ (fun _ ↦ c1BiasU₀) 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s) ())
      (fun σ ↦ by rw [eS.symm_apply_apply]), Fintype.sum_bool]
    have hunit_eq : ∀ s : Bool, spsaUnitVec c1BiasX₀ b₀ () ((eS.symm s) ()) =
        (if s then (1 : ℝ) else -1) * e₀ := fun s ↦ by
      rw [spsaUnitVec_def, dite_eq_left hdim_pos, smul_eq_mul]; dsimp only [eS]; congr 2
    have hval_plus : ∀ s : Bool, (if s then (1 : ℝ) else -1) * e₀ = 1 →
        spsaEstimate c1BiasX₀ b₀ (fun _ ↦ c1BiasU₀) 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s) () =
          (4 * Real.sqrt 2 / 3) * Real.sqrt δ := fun s hs ↦ by
      have hunit : spsaUnitVec c1BiasX₀ b₀ () ((eS.symm s) ()) = 1 := (hunit_eq s).trans hs
      have hact : spsaAction c1BiasX₀ b₀ 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s) () = 2 * δ := by
        rw [spsaAction_apply, hunit]; dsimp only [c1BiasP₀, c1BiasR₀]; rw [PiLp.zero_apply]; ring
      rw [spsaEstimate_apply, spsaSingleEstimate_def, hdim, hunit]
      have hu_val : c1BiasU₀ (spsaAction c1BiasX₀ b₀ 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s)) =
          (2 / 3 : ℝ) * (2 * δ) ^ ((3 : ℝ) / 2) := by
        simp only [c1BiasU₀, c1BiasPhi, Function.comp_apply, PiLp.proj_apply, hact,
          max_eq_left (by linarith : 0 ≤ 2 * δ)]
      have hpow : (2 * δ) ^ ((3 : ℝ) / 2) = 2 * δ * (Real.sqrt 2 * Real.sqrt δ) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, Real.mul_rpow zero_le_two hδ_pos.le, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]
      rw [hu_val, hpow]; simp only [Nat.cast_one, smul_eq_mul, mul_one]
      have hδ_inv : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ_pos.ne'
      calc (1 / δ) * ((2 / 3 : ℝ) * (2 * δ * (Real.sqrt 2 * Real.sqrt δ)))
          = (4 * Real.sqrt 2 / 3) * (δ⁻¹ * δ) * Real.sqrt δ := by ring
        _ = (4 * Real.sqrt 2 / 3) * Real.sqrt δ := by rw [hδ_inv, mul_one]
    have hval_minus : ∀ s : Bool, (if s then (1 : ℝ) else -1) * e₀ = -1 →
        spsaEstimate c1BiasX₀ b₀ (fun _ ↦ c1BiasU₀) 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s) () = 0 :=
      fun s hs ↦ by
        have hunit : spsaUnitVec c1BiasX₀ b₀ () ((eS.symm s) ()) = -1 := (hunit_eq s).trans hs
        have hact : spsaAction c1BiasX₀ b₀ 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s) () = 0 := by
          rw [spsaAction_apply, hunit]; dsimp only [c1BiasP₀, c1BiasR₀]; rw [PiLp.zero_apply]; ring
        have hu0 : c1BiasU₀ (spsaAction c1BiasX₀ b₀ 0 c1BiasP₀ c1BiasR₀ δ (eS.symm s)) =
            c1BiasPhi 0 := by simp only [c1BiasU₀, Function.comp_apply, PiLp.proj_apply, hact]
        rw [spsaEstimate_apply, spsaSingleEstimate_def, hu0,
          show c1BiasPhi 0 = 0 by simp [c1BiasPhi], zero_smul, smul_zero]
    rcases he₀_cases with he1 | he1
    · rw [hval_plus true (by simp [he1]), hval_minus false (by simp [he1])]
      simp only [Nat.cast_ofNat, smul_eq_mul, add_zero]; ring
    · rw [hval_plus false (by simp [he1]), hval_minus true (by simp [he1])]
      simp only [Nat.cast_ofNat, smul_eq_mul, zero_add]; ring
  rw [PiLp.norm_eq_of_L2]; simp only [Fintype.sum_unique, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]; rw [hsum_val]; exact abs_of_nonneg (by positivity)

/-- Counterexample showing $C^1$ smoothness without Lipschitz gradients yields $\Theta(\sqrt\delta)$
rather than $O(\delta)$ SPSA bias. -/
theorem exists_spsa_c1_bias_counterexample : ∃ (X : ∀ _ : Unit, Set ℝ) (b : SpsaBasis X)
      (u : PiLp 2 (fun _ : Unit ↦ ℝ) → ℝ) (x p : PiLp 2 (fun _ : Unit ↦ ℝ)) (r : Unit → ℝ),
      (∀ i, IsCompact (X i) ∧ Convex ℝ (X i)) ∧ ContDiff ℝ 1 u ∧
      x ∈ feasibleSet X ∧ p ∈ feasibleSet X ∧ (∀ i, 0 < r i) ∧
      (∀ i (v : ℝ), v ∈ vectorSpan ℝ (X i) → ‖v‖ = 1 → p i + r i • v ∈ X i) ∧
      ∀ C : ℝ, 0 < C → ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        C * δ < ‖((Fintype.card (SpsaDir X) : ℝ)⁻¹ •
          ∑ σ : SpsaDir X, spsaEstimate X b (fun _ ↦ u) x p r δ σ) -
          payFieldTangent X (fun _ ↦ u) x‖ := by
  let b₀ : SpsaBasis c1BiasX₀ := fun i ↦ stdOrthonormalBasis ℝ (vectorSpan ℝ (c1BiasX₀ i))
  have hu_c1 : ContDiff ℝ 1 c1BiasU₀ := by
    have hφ_c1 : ContDiff ℝ 1 c1BiasPhi := by
      refine contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (hasDerivAt_three_halves_pos_part t).differentiableAt, ?_⟩
      rw [show deriv c1BiasPhi = fun t ↦ Real.sqrt (max t 0) from
        funext fun t ↦ (hasDerivAt_three_halves_pos_part t).deriv]
      exact Real.continuous_sqrt.comp (continuous_id.max continuous_const)
    exact hφ_c1.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Unit ↦ ℝ) ()).contDiff
  have hp₀_ball : ∀ i (v : ℝ), v ∈ vectorSpan ℝ (c1BiasX₀ i) →
      ‖v‖ = 1 → c1BiasP₀ i + c1BiasR₀ i • v ∈ c1BiasX₀ i := by
    intro _ v _ hv; rw [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hv
    rcases hv with rfl | rfl <;> dsimp only [c1BiasP₀, c1BiasR₀, c1BiasX₀] <;> norm_num
  have hgrad0 : gradient (fun z ↦ c1BiasU₀ (updateProfile 0 () z))
      ((0 : PiLp 2 (fun _ : Unit ↦ ℝ)) ()) = 0 := by
    rw [show (fun z ↦ c1BiasU₀ (updateProfile 0 () z)) = c1BiasPhi from
      funext fun z ↦ by simp [c1BiasU₀], show ((0 : PiLp 2 (fun _ : Unit ↦ ℝ)) ()) = 0 from rfl]
    have hd := hasDerivAt_three_halves_pos_part 0
    simp only [max_self, Real.sqrt_zero] at hd; exact hd.hasGradientAt.gradient
  refine ⟨c1BiasX₀, b₀, c1BiasU₀, 0, c1BiasP₀, c1BiasR₀,
    fun _ ↦ ⟨isCompact_Icc, convex_Icc 0 1⟩, hu_c1,
    mem_feasibleSet_iff.2 fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    mem_feasibleSet_iff.2 fun _ ↦ ⟨by dsimp [c1BiasP₀]; norm_num, by dsimp [c1BiasP₀]; norm_num⟩,
    fun _ ↦ by dsimp [c1BiasR₀]; norm_num, hp₀_ball, fun C hC ↦ ?_⟩
  let δ : ℝ := min (1 / 4 : ℝ) (1 / (9 * (C + 1) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  have hpay0 : payFieldTangent c1BiasX₀ (fun _ ↦ c1BiasU₀) 0 = 0 := by
    ext i; cases i; rw [PiLp.zero_apply, payFieldTangent_apply, hgrad0, map_zero]
  rw [hpay0, sub_zero, c1_bias_example_norm_eq b₀ hδ_pos]
  have hsqrt_le : Real.sqrt δ ≤ 1 / (3 * (C + 1)) := by
    have hsq : (1 / (3 * (C + 1))) ^ 2 = 1 / (9 * (C + 1) ^ 2) := by field_simp; ring
    have hsq' := Real.sqrt_le_sqrt (min_le_right (1 / 4 : ℝ) (1 / (9 * (C + 1) ^ 2)))
    exact hsq'.trans_eq (by rw [← hsq, Real.sqrt_sq (by positivity)])
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hC_lt : C * Real.sqrt δ < 2 * Real.sqrt 2 / 3 := by
    have h1 : C * (1 / (3 * (C + 1))) < 1 / 3 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    calc C * Real.sqrt δ ≤ C * (1 / (3 * (C + 1))) := mul_le_mul_of_nonneg_left hsqrt_le hC.le
      _ < 1 / 3 := h1
      _ < 2 * Real.sqrt 2 / 3 := by linarith
  calc C * δ = (C * Real.sqrt δ) * Real.sqrt δ := by rw [mul_assoc, Real.mul_self_sqrt hδ_pos.le]
    _ < (2 * Real.sqrt 2 / 3) * Real.sqrt δ :=
        mul_lt_mul_of_pos_right hC_lt (Real.sqrt_pos.mpr hδ_pos)

end SpsaCounterexample

end Papers.arxiv_2512_08138
