module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.MinimumWeightVariance
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Subadditive.PositiveFekete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Saturation Limit, Convexity, and `L²` / In-Probability Convergence (Theorem 3)

This module formalizes the subadditive saturation limit `θ(ρ)` of Theorem 3 in Ganesan
(`arXiv:2504.06999v1`): existence of `θ(ρ)` via Fekete's lemma (Eq. (3.25)), `θ(0) = 0`,
`0 ≤ θ(ρ) ≤ μ * ρ`, monotonicity and convexity on `[0, 1]`, linear variance bound
`Var[M_n(ρ n)] ≤ 2 * M₂ * n` (Eq. (3.24)), and `L²` / in-probability convergence
`M_n(ρ n) / n → θ(ρ)`.

## Main declarations

* `Papers.arxiv_2504_06999.expectedMinWeight`: expected minimum planar matching weight
  `E[M_n(τ)]` under the i.i.d. product law `Measure.pi (fun _ ↦ ν)`.
* `Papers.arxiv_2504_06999.weightSaturationLimit`: asymptotic limit `θ(ρ)` of `E[M_n(ρ n)] / n`.
* `Papers.arxiv_2504_06999.expectedMinWeight_add_le`: block subadditivity (Eq. (3.25)).
* `Papers.arxiv_2504_06999.tendsto_expectedMinWeight_div`,
  `Papers.arxiv_2504_06999.monotoneOn_weightSaturationLimit`,
  `Papers.arxiv_2504_06999.convexOn_weightSaturationLimit`: Fekete limit, monotonicity, and
  convexity of `θ` on `[0, 1]`.
* `Papers.arxiv_2504_06999.variance_minWeightPlanarMatching_linear_le`,
  `Papers.arxiv_2504_06999.tendsto_l2_minWeightPlanarMatching_saturation`,
  `Papers.arxiv_2504_06999.tendstoInMeasure_minWeightPlanarMatching_saturation`: `O(n)`
  variance bound and `L²` / in-probability convergence `M_n(ρ n) / n → θ(ρ)`.

## Source correspondence

* Section 3, Theorem 3, and Eqs. (3.24)–(3.25) in `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06999

/-! ### 1. Expected Minimum Weight and Measure-Preserving Transfers -/

section ExpectedWeight

/-- Expected minimum weight `E[M_n(τ)]` of a planar matching of `K_{n,n}` of size at least `τ`
under i.i.d. edge weights with common law `ν`. -/
noncomputable def expectedMinWeight (ν : Measure ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  ∫ x : Fin n × Fin n → ℝ, minWeightPlanarMatching n τ x ∂(Measure.pi (fun _ ↦ ν))

/-- Definitional expansion of `expectedMinWeight`. -/
theorem expectedMinWeight_def (ν : Measure ℝ) (n : ℕ) (τ : ℝ) :
    expectedMinWeight ν n τ =
      ∫ x : Fin n × Fin n → ℝ, minWeightPlanarMatching n τ x ∂(Measure.pi (fun _ ↦ ν)) := by
  rfl

private lemma memLp_pi_coord {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ)
    {p : ℝ≥0∞} (hν : MemLp (id : ℝ → ℝ) p ν) (e : Fin n × Fin n) :
    MemLp (fun x : Fin n × Fin n → ℝ ↦ x e) p (Measure.pi (fun _ : Fin n × Fin n ↦ ν)) :=
  hν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n × Fin n ↦ ν) e)

private lemma integrable_minWeight_pi {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) (τ : ℝ)
    (hν : Integrable (id : ℝ → ℝ) ν) :
    Integrable (fun x : Fin n × Fin n → ℝ ↦ minWeightPlanarMatching n τ x)
      (Measure.pi (fun _ : Fin n × Fin n ↦ ν)) := by
  have h1 : MemLp (id : ℝ → ℝ) 1 ν := memLp_one_iff_integrable.mpr hν
  have hm := memLp_minWeightPlanarMatching (P := Measure.pi (fun _ : Fin n × Fin n ↦ ν))
    (n := n) τ (fun e ↦ measurable_pi_apply e) (fun e ↦ memLp_pi_coord n h1 e)
  exact hm.integrable le_rfl

private lemma ae_nonneg_pi {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ)
    (hν : ∀ᵐ y ∂ν, 0 ≤ y) :
    ∀ᵐ x : Fin n × Fin n → ℝ ∂(Measure.pi (fun _ : Fin n × Fin n ↦ ν)), ∀ e, 0 ≤ x e := by
  rw [ae_all_iff]
  intro e
  exact (measurePreserving_eval (fun _ : Fin n × Fin n ↦ ν) e).quasiMeasurePreserving.ae hν

/-- Nonnegativity of `expectedMinWeight` when edge weights are nonnegative a.s. -/
theorem expectedMinWeight_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (n : ℕ) (τ : ℝ) :
    0 ≤ expectedMinWeight ν n τ := by
  rw [expectedMinWeight_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_pi n hν_nn] with x hx
  exact minWeightPlanarMatching_nonneg x hx

/-- At `τ = 0`, `expectedMinWeight ν n 0 = 0` whenever edge weights are nonnegative a.s. -/
theorem expectedMinWeight_zero_size {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (n : ℕ) :
    expectedMinWeight ν n 0 = 0 := by
  rw [expectedMinWeight_def]
  have hae : (fun x : Fin n × Fin n → ℝ ↦ minWeightPlanarMatching n 0 x) =ᵐ[
      Measure.pi (fun _ : Fin n × Fin n ↦ ν)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_nonneg_pi n hν_nn] with x hx
    refine le_antisymm ?_ (minWeightPlanarMatching_nonneg x hx)
    have hle := minWeightPlanarMatching_le (n := n) (τ := 0) x (isPlanarMatching_empty n)
      (by simp)
    simpa [matchingWeight_def] using hle
  rw [integral_congr_ae hae, integral_zero]

/-- Size monotonicity of `expectedMinWeight` for `τ₁ ≤ τ₂ ≤ n`. -/
theorem expectedMinWeight_mono_size {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable (id : ℝ → ℝ) ν) {n : ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hτ₂ : τ₂ ≤ (n : ℝ)) :
    expectedMinWeight ν n τ₁ ≤ expectedMinWeight ν n τ₂ := by
  rw [expectedMinWeight_def, expectedMinWeight_def]
  exact integral_mono (integrable_minWeight_pi n τ₁ hν_int)
    (integrable_minWeight_pi n τ₂ hν_int) (fun x ↦ minWeightPlanarMatching_mono_size hτ hτ₂ x)

/-- Upper bound `expectedMinWeight ν n (ρ * n) ≤ ⌈ρ * n⌉ * E[w]` for `ρ ≤ 1`. -/
theorem expectedMinWeight_le_ceil_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable (id : ℝ → ℝ) ν) (n : ℕ) {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    expectedMinWeight ν n (ρ * (n : ℝ)) ≤ (Nat.ceil (ρ * (n : ℝ)) : ℝ) * ∫ y, y ∂ν := by
  let k : ℕ := Nat.ceil (ρ * (n : ℝ))
  have hk_le : k ≤ n := Nat.ceil_le.mpr (by nlinarith)
  let M : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin k)).image (fun i ↦ (Fin.castLE hk_le i, Fin.castLE hk_le i))
  have hM_PM : IsPlanarMatching M := by
    rw [isPlanarMatching_iff]
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    rw [planarCompatible_iff]
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl ⟨Fin.lt_def.mpr h, Fin.lt_def.mpr h⟩
    · exact Or.inr ⟨Fin.lt_def.mpr h, Fin.lt_def.mpr h⟩
  have hinj : Function.Injective (fun i : Fin k ↦ (Fin.castLE hk_le i, Fin.castLE hk_le i)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.mp h).1)
  have hM_card : M.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hM_ge : ρ * (n : ℝ) ≤ (M.card : ℝ) := by
    rw [hM_card]; exact Nat.le_ceil _
  have hpt : ∀ x : Fin n × Fin n → ℝ,
      minWeightPlanarMatching n (ρ * (n : ℝ)) x ≤ ∑ e ∈ M, x e := fun x ↦ by
    simpa [matchingWeight_def] using minWeightPlanarMatching_le x hM_PM hM_ge
  let π : Measure (Fin n × Fin n → ℝ) := Measure.pi (fun _ : Fin n × Fin n ↦ ν)
  have hcoord_int : ∀ e : Fin n × Fin n, Integrable (fun x : Fin n × Fin n → ℝ ↦ x e) π :=
    fun e ↦ ((memLp_one_iff_integrable.mpr hν_int).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n × Fin n ↦ ν) e)).integrable le_rfl
  have hsum_int : Integrable (fun x : Fin n × Fin n → ℝ ↦ ∑ e ∈ M, x e) π :=
    integrable_finsetSum M fun e _ ↦ hcoord_int e
  have hmono := integral_mono (integrable_minWeight_pi n (ρ * (n : ℝ)) hν_int) hsum_int hpt
  have hsum_eval : ∫ x, (∑ e ∈ M, x e) ∂π = (k : ℝ) * ∫ y, y ∂ν := by
    rw [integral_finsetSum M fun e _ ↦ hcoord_int e]
    have heach : ∀ e ∈ M, ∫ x : Fin n × Fin n → ℝ, x e ∂π = ∫ y, y ∂ν := fun e _ ↦ by
      have hm : AEMeasurable (Function.eval e : (Fin n × Fin n → ℝ) → ℝ) π :=
        (measurable_pi_apply e).aemeasurable
      have hid : AEStronglyMeasurable (fun y : ℝ ↦ y) (π.map (Function.eval e)) :=
        measurable_id.aestronglyMeasurable
      have hmap : π.map (Function.eval e) = ν :=
        (measurePreserving_eval (fun _ : Fin n × Fin n ↦ ν) e).map_eq
      rw [← hmap, integral_map hm hid]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, hM_card]
  exact hmono.trans_eq hsum_eval

/-- Law equivalence on `(Fin n × Fin n → ℝ)` for mutually independent weights with law `ν`. -/
theorem map_eval_eq_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} {n : ℕ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_law : ∀ e, P.map (w e) = ν) :
    P.map (fun ω e ↦ w e ω) = Measure.pi (fun _ : Fin n × Fin n ↦ ν) := by
  rw [hw_indep.map_fun_eq_pi_map (fun e ↦ (hw_meas e).aemeasurable)]
  congr 1
  ext1 e
  exact hw_law e

/-- Expectation equality `E[M_n(τ)] = expectedMinWeight ν n τ` for any i.i.d. edge weights
with common law `ν`. -/
theorem integral_minWeightPlanarMatching_eq_expectedMinWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure ℝ} {n : ℕ} (τ : ℝ)
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_indep : iIndepFun w P) (hw_law : ∀ e, P.map (w e) = ν) :
    ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P = expectedMinWeight ν n τ := by
  have hmap := map_eval_eq_pi_of_iIndepFun hw_meas hw_indep hw_law
  rw [expectedMinWeight_def, ← hmap]
  exact (integral_map (Measurable.of_eval hw_meas).aemeasurable
    (measurable_minWeightPlanarMatching n τ).aestronglyMeasurable).symm

/-- Variance equality for `M_n(τ)` under any i.i.d. realization with common law `ν`. -/
theorem variance_minWeightPlanarMatching_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure ℝ} {n : ℕ} (τ : ℝ)
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_indep : iIndepFun w P) (hw_law : ∀ e, P.map (w e) = ν) :
    Var[fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω); P] =
      Var[minWeightPlanarMatching n τ; Measure.pi (fun _ : Fin n × Fin n ↦ ν)] := by
  have hmap := map_eval_eq_pi_of_iIndepFun hw_meas hw_indep hw_law
  rw [← hmap]
  exact (ProbabilityTheory.variance_map
    (measurable_minWeightPlanarMatching n τ).aemeasurable
    (Measurable.of_eval hw_meas).aemeasurable).symm

end ExpectedWeight

/-! ### 2. Block Subadditivity, Fekete Limit `θ(ρ)`, Monotonicity, and Convexity -/

section SubadditiveLimit

private def castAddEdgeEmb (n₁ n₂ : ℕ) : Fin n₁ × Fin n₁ ↪ Fin (n₁ + n₂) × Fin (n₁ + n₂) where
  toFun e := (Fin.castAdd n₂ e.1, Fin.castAdd n₂ e.2)
  inj' a b h := by
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castAdd] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private def natAddEdgeEmb (n₁ n₂ : ℕ) : Fin n₂ × Fin n₂ ↪ Fin (n₁ + n₂) × Fin (n₁ + n₂) where
  toFun e := (Fin.natAdd n₁ e.1, Fin.natAdd n₁ e.2)
  inj' a b h := by
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_natAdd] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Block-sum subadditivity for `expectedMinWeight`:
`E[M_{n₁+n₂}(τ₁ + τ₂)] ≤ E[M_{n₁}(τ₁)] + E[M_{n₂}(τ₂)]` whenever `τ₁ ≤ n₁` and `τ₂ ≤ n₂`. -/
theorem expectedMinWeight_add_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable (id : ℝ → ℝ) ν) {n₁ n₂ : ℕ} {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≤ (n₁ : ℝ)) (hτ₂ : τ₂ ≤ (n₂ : ℝ)) :
    expectedMinWeight ν (n₁ + n₂) (τ₁ + τ₂) ≤
      expectedMinWeight ν n₁ τ₁ + expectedMinWeight ν n₂ τ₂ := by
  let π : Measure (Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ) := Measure.pi (fun _ ↦ ν)
  let π₁ : Measure (Fin n₁ × Fin n₁ → ℝ) := Measure.pi (fun _ ↦ ν)
  let π₂ : Measure (Fin n₂ × Fin n₂ → ℝ) := Measure.pi (fun _ ↦ ν)
  let φ₁ : (Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ) → (Fin n₁ × Fin n₁ → ℝ) :=
    fun x e ↦ x (castAddEdgeEmb n₁ n₂ e)
  let φ₂ : (Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ) → (Fin n₂ × Fin n₂ → ℝ) :=
    fun x e ↦ x (natAddEdgeEmb n₁ n₂ e)
  have hmp₁ : MeasurePreserving φ₁ π π₁ :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ ν) (castAddEdgeEmb n₁ n₂)
  have hmp₂ : MeasurePreserving φ₂ π π₂ :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ ν) (natAddEdgeEmb n₁ n₂)
  have hφ₁_m : Measurable φ₁ :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (castAddEdgeEmb n₁ n₂ e)
  have hφ₂_m : Measurable φ₂ :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (natAddEdgeEmb n₁ n₂ e)
  have hi₀ : Integrable (fun x ↦ minWeightPlanarMatching (n₁ + n₂) (τ₁ + τ₂) x) π :=
    integrable_minWeight_pi (n₁ + n₂) (τ₁ + τ₂) hν_int
  have hi₁ : Integrable (fun x ↦ minWeightPlanarMatching n₁ τ₁ (φ₁ x)) π :=
    ((memLp_one_iff_integrable.mpr (integrable_minWeight_pi n₁ τ₁ hν_int)).comp_measurePreserving
      hmp₁).integrable le_rfl
  have hi₂ : Integrable (fun x ↦ minWeightPlanarMatching n₂ τ₂ (φ₂ x)) π :=
    ((memLp_one_iff_integrable.mpr (integrable_minWeight_pi n₂ τ₂ hν_int)).comp_measurePreserving
      hmp₂).integrable le_rfl
  have hpt : ∀ x : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ,
      minWeightPlanarMatching (n₁ + n₂) (τ₁ + τ₂) x ≤
        minWeightPlanarMatching n₁ τ₁ (φ₁ x) + minWeightPlanarMatching n₂ τ₂ (φ₂ x) := fun x ↦
    minWeightPlanarMatching_add_le hτ₁ hτ₂ x
  have hadd : ∫ x, (minWeightPlanarMatching n₁ τ₁ (φ₁ x) +
      minWeightPlanarMatching n₂ τ₂ (φ₂ x)) ∂π =
      ∫ x, minWeightPlanarMatching n₁ τ₁ (φ₁ x) ∂π +
        ∫ x, minWeightPlanarMatching n₂ τ₂ (φ₂ x) ∂π :=
    integral_add hi₁ hi₂
  have heq₁ : ∫ x, minWeightPlanarMatching n₁ τ₁ (φ₁ x) ∂π = expectedMinWeight ν n₁ τ₁ := by
    rw [expectedMinWeight_def, show Measure.pi (fun _ : Fin n₁ × Fin n₁ ↦ ν) = π₁ from rfl,
      ← hmp₁.map_eq]
    exact (integral_map hφ₁_m.aemeasurable
      (measurable_minWeightPlanarMatching n₁ τ₁).aestronglyMeasurable).symm
  have heq₂ : ∫ x, minWeightPlanarMatching n₂ τ₂ (φ₂ x) ∂π = expectedMinWeight ν n₂ τ₂ := by
    rw [expectedMinWeight_def, show Measure.pi (fun _ : Fin n₂ × Fin n₂ ↦ ν) = π₂ from rfl,
      ← hmp₂.map_eq]
    exact (integral_map hφ₂_m.aemeasurable
      (measurable_minWeightPlanarMatching n₂ τ₂).aestronglyMeasurable).symm
  calc expectedMinWeight ν (n₁ + n₂) (τ₁ + τ₂)
      = ∫ x, minWeightPlanarMatching (n₁ + n₂) (τ₁ + τ₂) x ∂π := rfl
    _ ≤ ∫ x, (minWeightPlanarMatching n₁ τ₁ (φ₁ x) +
          minWeightPlanarMatching n₂ τ₂ (φ₂ x)) ∂π := integral_mono hi₀ (hi₁.add hi₂) hpt
    _ = expectedMinWeight ν n₁ τ₁ + expectedMinWeight ν n₂ τ₂ := by rw [hadd, heq₁, heq₂]

/-- Asymptotic minimum-weight saturation limit `θ(ρ) = lim_{n → ∞} E[M_n(ρ n)] / n`. -/
noncomputable def weightSaturationLimit (ν : Measure ℝ) (ρ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ))

/-- Definitional expansion of `weightSaturationLimit`. -/
theorem weightSaturationLimit_def (ν : Measure ℝ) (ρ : ℝ) :
    weightSaturationLimit ν ρ =
      Filter.limUnder Filter.atTop (fun n : ℕ ↦ expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ)) := by
  rfl

/-- Convergence `E[M_n(ρ n)] / n → θ(ρ)` via Fekete's subadditive lemma, together with
`0 ≤ θ(ρ) ≤ (∫ y, y ∂ν) * ρ` for `0 ≤ ρ ≤ 1`. -/
theorem tendsto_expectedMinWeight_div {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_int : Integrable (id : ℝ → ℝ) ν)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Tendsto (fun n : ℕ ↦ expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ)) atTop
        (𝓝 (weightSaturationLimit ν ρ)) ∧
      0 ≤ weightSaturationLimit ν ρ ∧
      weightSaturationLimit ν ρ ≤ (∫ y, y ∂ν) * ρ := by
  let a : ℕ → ℝ := fun n ↦ expectedMinWeight ν n (ρ * (n : ℝ))
  let μ : ℝ := ∫ y, y ∂ν
  have hμ_nn : 0 ≤ μ := integral_nonneg_of_ae hν_nn
  have ha_sub : Subadditive.PosSubadditive a := by
    rw [Subadditive.posSubadditive_iff]
    intro m n hm hn
    dsimp only [a]
    have hmul : ρ * ((m + n : ℕ) : ℝ) = ρ * (m : ℝ) + ρ * (n : ℝ) := by
      rw [Nat.cast_add]; ring
    rw [hmul]
    exact expectedMinWeight_add_le hν_int (by nlinarith) (by nlinarith)
  have ha_bdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ (2 * μ) * (n : ℝ) := fun n hn1 ↦ by
    refine ⟨expectedMinWeight_nonneg hν_nn n _, ?_⟩
    have hceil := expectedMinWeight_le_ceil_mul hν_int n hρ1
    have hceil_lt : (Nat.ceil (ρ * (n : ℝ)) : ℝ) < ρ * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hk_le : (Nat.ceil (ρ * (n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : ρ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
      linarith
    calc a n ≤ (Nat.ceil (ρ * (n : ℝ)) : ℝ) * μ := hceil
      _ ≤ (2 * (n : ℝ)) * μ := mul_le_mul_of_nonneg_right hk_le hμ_nn
      _ = (2 * μ) * (n : ℝ) := by ring
  obtain ⟨L, hL_mem, hL_tend⟩ := Subadditive.tendsto_div_of_pos ha_sub ha_bdd
  have hL_eq : weightSaturationLimit ν ρ = L := by
    rw [weightSaturationLimit_def]
    exact hL_tend.limUnder_eq
  have hL_tend' : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 (weightSaturationLimit ν ρ)) :=
    hL_eq ▸ hL_tend
  have hL_le : weightSaturationLimit ν ρ ≤ μ * ρ := by
    have hupper : ∀ᶠ n : ℕ in atTop, a n / (n : ℝ) ≤ μ * ρ + μ / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hceil := expectedMinWeight_le_ceil_mul hν_int n hρ1
      have hceil_lt : (Nat.ceil (ρ * (n : ℝ)) : ℝ) < ρ * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      calc a n / (n : ℝ)
          ≤ ((Nat.ceil (ρ * (n : ℝ)) : ℝ) * μ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hceil hn_pos.le
        _ ≤ ((ρ * (n : ℝ) + 1) * μ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hceil_lt.le hμ_nn) hn_pos.le
        _ = μ * ρ + μ / (n : ℝ) := by field_simp [hn_pos.ne']
    have hrhs : Tendsto (fun n : ℕ ↦ μ * ρ + μ / (n : ℝ)) atTop (𝓝 (μ * ρ)) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ μ / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add hdiv0
    exact le_of_tendsto_of_tendsto hL_tend' hrhs hupper
  exact ⟨hL_tend', hL_eq ▸ hL_mem.1, hL_le⟩

/-- Boundary value `θ(0) = 0` when edge weights are nonnegative a.s. -/
theorem weightSaturationLimit_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) :
    weightSaturationLimit ν 0 = 0 := by
  have h0 : (fun n : ℕ ↦ expectedMinWeight ν n (0 * (n : ℝ)) / (n : ℝ)) = fun _ ↦ 0 := by
    ext n; simp [expectedMinWeight_zero_size hν_nn n]
  rw [weightSaturationLimit_def, h0]
  exact tendsto_const_nhds.limUnder_eq

/-- Monotonicity of `θ(ρ)` on `[0, 1]`. -/
theorem monotoneOn_weightSaturationLimit {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_int : Integrable (id : ℝ → ℝ) ν) :
    MonotoneOn (weightSaturationLimit ν) (Set.Icc (0 : ℝ) 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  have ht₁ := (tendsto_expectedMinWeight_div hν_nn hν_int hρ₁.1 hρ₁.2).1
  have ht₂ := (tendsto_expectedMinWeight_div hν_nn hν_int hρ₂.1 hρ₂.2).1
  refine le_of_tendsto_of_tendsto ht₁ ht₂ ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have h1 : expectedMinWeight ν n (ρ₁ * (n : ℝ)) ≤ expectedMinWeight ν n (ρ₂ * (n : ℝ)) :=
    expectedMinWeight_mono_size hν_int (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))
      (by nlinarith [hρ₂.2])
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)

private lemma weightSaturationLimit_rational_convex {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_int : Integrable (id : ℝ → ℝ) ν)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    let a : ℝ := (p : ℝ) / (q : ℝ)
    weightSaturationLimit ν (a * x + (1 - a) * y) ≤
      a * weightSaturationLimit ν x + (1 - a) * weightSaturationLimit ν y := by
  intro a
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp_pos
  · simp [a]
  · by_cases hp_eq : p = q
    · have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      simp [a, hp_eq, hq0]
    · have hp_lt : p < q := lt_of_le_of_ne hpq hp_eq
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := (div_le_one (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast hpq)
      have hb_eq : 1 - a = ((q - p : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hpq]; dsimp only [a]
        have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
        field_simp [hq0]
      have hcomb0 : 0 ≤ a * x + (1 - a) * y := by
        nlinarith [hx.1, hy.1]
      have hcomb1 : a * x + (1 - a) * y ≤ 1 := by
        nlinarith [hx.2, hy.2]
      have htx := (tendsto_expectedMinWeight_div hν_nn hν_int hx.1 hx.2).1
      have hty := (tendsto_expectedMinWeight_div hν_nn hν_int hy.1 hy.2).1
      have htc := (tendsto_expectedMinWeight_div hν_nn hν_int hcomb0 hcomb1).1
      have hm₁ : Tendsto (fun k : ℕ ↦ p * k) atTop atTop :=
        tendsto_id.const_mul_atTop' hp_pos
      have hm₂ : Tendsto (fun k : ℕ ↦ (q - p) * k) atTop atTop :=
        tendsto_id.const_mul_atTop' (Nat.sub_pos_of_lt hp_lt)
      have hm₀ : Tendsto (fun k : ℕ ↦ q * k) atTop atTop :=
        tendsto_id.const_mul_atTop' hq
      have hlhs : Tendsto (fun k : ℕ ↦
          expectedMinWeight ν (q * k) ((a * x + (1 - a) * y) * ((q * k : ℕ) : ℝ)) /
            ((q * k : ℕ) : ℝ)) atTop
          (𝓝 (weightSaturationLimit ν (a * x + (1 - a) * y))) :=
        htc.comp hm₀
      have hrhs : Tendsto (fun k : ℕ ↦
          a * (expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) / ((p * k : ℕ) : ℝ)) +
            (1 - a) * (expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ)) /
              (((q - p) * k : ℕ) : ℝ))) atTop
          (𝓝 (a * weightSaturationLimit ν x + (1 - a) * weightSaturationLimit ν y)) :=
        ((htx.comp hm₁).const_mul a).add ((hty.comp hm₂).const_mul (1 - a))
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hn_eq : q * k = p * k + (q - p) * k := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hpq]
      have hsub := expectedMinWeight_add_le hν_int (n₁ := p * k) (n₂ := (q - p) * k)
        (τ₁ := x * ((p * k : ℕ) : ℝ)) (τ₂ := y * (((q - p) * k : ℕ) : ℝ))
        (by nlinarith [hx.2]) (by nlinarith [hy.2])
      have hτ_eq : x * ((p * k : ℕ) : ℝ) + y * (((q - p) * k : ℕ) : ℝ) =
          (a * x + (1 - a) * y) * ((q * k : ℕ) : ℝ) := by
        rw [hb_eq]; dsimp only [a]
        push_cast [hpq]
        field_simp [hq_pos.ne']
      rw [← hn_eq, hτ_eq] at hsub
      have hden_pos : (0 : ℝ) < ((q * k : ℕ) : ℝ) := by
        push_cast; positivity
      have hdiv := div_le_div_of_nonneg_right hsub hden_pos.le
      have hpart1 : expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) / ((q * k : ℕ) : ℝ) =
          a * (expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) / ((p * k : ℕ) : ℝ)) := by
        have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
        dsimp only [a]; push_cast
        field_simp [hq_pos.ne', hk_pos.ne', hp_rpos.ne']
      have hpart2 : expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ)) /
            ((q * k : ℕ) : ℝ) =
          (1 - a) * (expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ)) /
            (((q - p) * k : ℕ) : ℝ)) := by
        have hqp_pos : (0 : ℝ) < ((q - p : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp_lt)
        rw [hb_eq]; push_cast
        field_simp [hq_pos.ne', hk_pos.ne', hqp_pos.ne']
      calc expectedMinWeight ν (q * k) ((a * x + (1 - a) * y) * ((q * k : ℕ) : ℝ)) /
              ((q * k : ℕ) : ℝ)
          ≤ (expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) +
              expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ))) /
                ((q * k : ℕ) : ℝ) := hdiv
        _ = expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) / ((q * k : ℕ) : ℝ) +
              expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ)) /
                ((q * k : ℕ) : ℝ) := add_div _ _ _
        _ = a * (expectedMinWeight ν (p * k) (x * ((p * k : ℕ) : ℝ)) / ((p * k : ℕ) : ℝ)) +
              (1 - a) * (expectedMinWeight ν ((q - p) * k) (y * (((q - p) * k : ℕ) : ℝ)) /
                (((q - p) * k : ℕ) : ℝ)) := by rw [hpart1, hpart2]

/-- Convexity of `θ(ρ)` on `[0, 1]`. -/
theorem convexOn_weightSaturationLimit {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_int : Integrable (id : ℝ → ℝ) ν) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (weightSaturationLimit ν) := by
  refine LinearOrder.convexOn_of_lt (convex_Icc (0 : ℝ) 1) fun x hx y hy hxy a b ha hb hab ↦ ?_
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  let r : ℕ → ℝ := fun k ↦ (Nat.floor (a * ((k + 1 : ℕ) : ℝ)) : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hr_le : ∀ k : ℕ, r k ≤ a := fun k ↦ by
    dsimp only [r]
    have hq_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_iff₀ hq_pos).mpr (Nat.floor_le (by positivity))
  have hr_ge : ∀ k : ℕ, a - 1 / ((k + 1 : ℕ) : ℝ) < r k := fun k ↦ by
    dsimp only [r]
    have hq_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlt := Nat.lt_floor_add_one (a * ((k + 1 : ℕ) : ℝ))
    have hdiv : a < ((Nat.floor (a * ((k + 1 : ℕ) : ℝ)) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) :=
      (lt_div_iff₀ hq_pos).mpr hlt
    rw [add_div] at hdiv
    linarith
  have hr_tend : Tendsto r atTop (𝓝 a) := by
    have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlo : Tendsto (fun k : ℕ ↦ a - 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub hinv0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun k ↦ (hr_ge k).le) hr_le
  have hmono_pt : ∀ k : ℕ,
      weightSaturationLimit ν (a • x + (1 - a) • y) ≤
        r k * weightSaturationLimit ν x + (1 - r k) * weightSaturationLimit ν y := fun k ↦ by
    have hq_pos : 0 < k + 1 := Nat.succ_pos k
    have hpq : Nat.floor (a * ((k + 1 : ℕ) : ℝ)) ≤ k + 1 := by
      have ha1 : a < 1 := by linarith
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : a * ((k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by nlinarith
      exact Nat.floor_le_of_le h1.le
    have hr0 : 0 ≤ r k := by dsimp only [r]; positivity
    have hr1 : r k ≤ 1 := (hr_le k).trans (by linarith)
    have hcomb_a : a • x + (1 - a) • y ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [smul_eq_mul, Set.mem_Icc]
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    have hcomb_r : r k * x + (1 - r k) * y ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc]
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    have hle_pt : a • x + (1 - a) • y ≤ r k * x + (1 - r k) * y := by
      simp only [smul_eq_mul]
      have : (r k * x + (1 - r k) * y) - (a * x + (1 - a) * y) = (a - r k) * (y - x) := by ring
      nlinarith [hr_le k]
    have hmono := monotoneOn_weightSaturationLimit hν_nn hν_int hcomb_a hcomb_r hle_pt
    have hrat := weightSaturationLimit_rational_convex hν_nn hν_int hx hy hq_pos hpq
    exact hmono.trans hrat
  have hrhs_tend : Tendsto
      (fun k : ℕ ↦ r k * weightSaturationLimit ν x + (1 - r k) * weightSaturationLimit ν y)
      atTop (𝓝 (a • weightSaturationLimit ν x + (1 - a) • weightSaturationLimit ν y)) := by
    simp only [smul_eq_mul]
    exact (hr_tend.mul_const _).add ((tendsto_const_nhds.sub hr_tend).mul_const _)
  exact ge_of_tendsto hrhs_tend (.of_forall hmono_pt)

end SubadditiveLimit

/-! ### 3. Linear Variance Bound, `L²` Convergence, and Convergence in Probability -/

section L2AndProbabilityConvergence

/-- Linear variance bound under i.i.d. nonnegative edge weights with finite second moment
`M₂ = ∫ y, y^2 ∂ν` and `ρ ≤ 1`: `Var[M_n(ρ n)] ≤ 2 * M₂ * n`. -/
theorem variance_minWeightPlanarMatching_linear_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν2 : MemLp (id : ℝ → ℝ) 2 ν)
    (n : ℕ) {ρ : ℝ} (hρ1 : ρ ≤ 1) {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_law : ∀ e, P.map (w e) = ν) :
    Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω); P] ≤
      2 * (∫ y, y ^ 2 ∂ν) * (n : ℝ) := by
  have hτn : ρ * (n : ℝ) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_mem2 : ∀ e, MemLp (w e) 2 P := fun e ↦
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hw_meas e).aemeasurable).mp
      (hw_law e ▸ hν2)
  have hw_nn : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦
    (ae_map_iff (hw_meas e).aemeasurable measurableSet_Ici).mp (hw_law e ▸ hν_nn)
  have hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ ∫ y, y ^ 2 ∂ν := fun e ↦ by
    have heq : ∫ ω, (w e ω) ^ 2 ∂P = ∫ y, y ^ 2 ∂(P.map (w e)) :=
      (integral_map (hw_meas e).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [heq, hw_law e]
  have hvar := variance_minWeightPlanarMatching_le hτn hw_meas hw_indep hw_mem2 hw_nn hM₂
  have hcard_le : ∫ ω, ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ) ∂P ≤
      (n : ℝ) := by
    have hpt : ∀ ω, ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ) ≤ (n : ℝ) :=
      fun ω ↦ by exact_mod_cast (optPlanarMatching_spec hτn (fun e ↦ w e ω)).1.card_le
    have hm : Measurable
        (fun ω ↦ ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ)) :=
      (measurable_card_optPlanarMatching n (ρ * (n : ℝ))).comp (Measurable.of_eval hw_meas)
    have hint : Integrable
        (fun ω ↦ ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ)) P :=
      (integrable_const (n : ℝ)).mono' hm.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hpt ω)
    calc ∫ ω, ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ) ∂P
        ≤ ∫ _ω, (n : ℝ) ∂P := integral_mono hint (integrable_const _) hpt
      _ = (n : ℝ) := by simp [Measure.real, measure_univ]
  have hM₂_nn : 0 ≤ ∫ y, y ^ 2 ∂ν := integral_nonneg fun (y : ℝ) ↦ sq_nonneg y
  calc Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω); P]
      ≤ 2 * (∫ y, y ^ 2 ∂ν) *
          ∫ ω, ((optPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)).card : ℝ) ∂P := hvar
    _ ≤ 2 * (∫ y, y ^ 2 ∂ν) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)

private lemma integral_sq_sub_const_eq_variance_add_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = Var[X; P] + (∫ ω, X ω ∂P - c) ^ 2 := by
  let m : ℝ := ∫ ω, X ω ∂P
  have hXm : MemLp (fun ω ↦ X ω - m) 2 P := hX.sub (memLp_const m)
  have hi1 : Integrable (fun ω ↦ (X ω - m) ^ 2) P := hXm.integrable_sq
  have hi2 : Integrable (fun ω ↦ 2 * (m - c) * (X ω - m)) P :=
    ((hX.integrable one_le_two).sub (integrable_const m)).const_mul _
  have h0 : ∫ ω, 2 * (m - c) * (X ω - m) ∂P = 0 := by
    rw [integral_const_mul, integral_sub (hX.integrable one_le_two) (integrable_const m)]
    simp [m, Measure.real, measure_univ]
  have hpt : (fun ω ↦ (X ω - c) ^ 2) =
      fun ω ↦ (X ω - m) ^ 2 + 2 * (m - c) * (X ω - m) + (m - c) ^ 2 := by
    ext ω; ring
  have hint12 : Integrable (fun ω ↦ (X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) P := hi1.add hi2
  have hadd1 : ∫ ω, ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m) + (m - c) ^ 2) ∂P =
      ∫ ω, ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) ∂P + ∫ _ω, (m - c) ^ 2 ∂P :=
    integral_add hint12 (integrable_const _)
  have hadd2 : ∫ ω, ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) ∂P =
      ∫ ω, (X ω - m) ^ 2 ∂P + ∫ ω, 2 * (m - c) * (X ω - m) ∂P :=
    integral_add hi1 hi2
  rw [hpt, hadd1, hadd2, h0,
    ← ProbabilityTheory.variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  simp [m, Measure.real, measure_univ]

/-- `L²` convergence of `M_n(ρ n) / n` to `θ(ρ)` for any sequence of i.i.d. realizations with
common nonnegative continuous-or-not law `ν` having finite second moment. -/
theorem tendsto_l2_minWeightPlanarMatching_saturation {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν2 : MemLp (id : ℝ → ℝ) 2 ν) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {w : ∀ n, Fin n × Fin n → Ω n → ℝ}
    (hw_meas : ∀ n e, Measurable (w n e)) (hw_indep : ∀ n, iIndepFun (w n) (P n))
    (hw_law : ∀ n e, (P n).map (w n e) = ν) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω) / (n : ℝ) -
          weightSaturationLimit ν ρ) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hν_int : Integrable (id : ℝ → ℝ) ν := hν2.integrable one_le_two
  have hθ_tend := (tendsto_expectedMinWeight_div hν_nn hν_int hρ0 hρ1).1
  let M₂ : ℝ := ∫ y, y ^ 2 ∂ν
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun (y : ℝ) ↦ sq_nonneg y
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      ∫ ω, (minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω) / (n : ℝ) -
        weightSaturationLimit ν ρ) ^ 2 ∂(P n) =
      Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] / (n : ℝ) ^ 2 +
        (expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    let X : Ω n → ℝ := fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω) / (n : ℝ)
    have hw_mem2 : ∀ e, MemLp (w n e) 2 (P n) := fun e ↦
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        (hw_meas n e).aemeasurable).mp (hw_law n e ▸ hν2)
    have hM_mem2 :
        MemLp (fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω)) 2 (P n) :=
      memLp_minWeightPlanarMatching (ρ * (n : ℝ)) (hw_meas n) hw_mem2
    have hX_mem2 : MemLp X 2 (P n) := by
      simpa [X, div_eq_inv_mul] using hM_mem2.const_mul ((n : ℝ)⁻¹)
    have hsplit := integral_sq_sub_const_eq_variance_add_sq hX_mem2 (weightSaturationLimit ν ρ)
    have hvar_eq : Var[X; P n] =
        Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] /
          (n : ℝ) ^ 2 := by
      have heqX : X = fun ω ↦ ((n : ℝ)⁻¹) *
          minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω) := by
        ext ω; simp [X, div_eq_inv_mul]
      rw [heqX, ProbabilityTheory.variance_const_mul]
      ring
    have hmean_eq : ∫ ω, X ω ∂(P n) = expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) := by
      simp only [X, integral_div]
      rw [integral_minWeightPlanarMatching_eq_expectedMinWeight (ρ * (n : ℝ))
        (hw_meas n) (hw_indep n) (hw_law n)]
    rw [hsplit, hvar_eq, hmean_eq]
  have hvar_tend : Tendsto
      (fun n : ℕ ↦
        Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hupper : ∀ᶠ n : ℕ in atTop,
        Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] /
            (n : ℝ) ^ 2 ≤
          (2 * M₂) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hvar := variance_minWeightPlanarMatching_linear_le hν_nn hν2 n hρ1
        (hw_meas n) (hw_indep n) (hw_law n)
      calc Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] /
              (n : ℝ) ^ 2
          ≤ (2 * M₂ * (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hvar (sq_nonneg _)
        _ = (2 * M₂) / (n : ℝ) := by field_simp [hn_pos.ne']
    have hzero : Tendsto (fun n : ℕ ↦ (2 * M₂) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hupper
  have hmean_tend : Tendsto
      (fun n : ℕ ↦
        (expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2)
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun n : ℕ ↦ expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) - weightSaturationLimit ν ρ)
        atTop (𝓝 0) := by
      simpa using hθ_tend.sub (tendsto_const_nhds (x := weightSaturationLimit ν ρ))
    simpa using hsub.pow 2
  have hsum : Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w n e ω); P n] / (n : ℝ) ^ 2 +
        (expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2)
      atTop (𝓝 0) := by
    simpa using hvar_tend.add hmean_tend
  exact hsum.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Fixed-space `L²` convergence and convergence in probability of `M_n(ρ n) / n` to `θ(ρ)` on
the infinite bipartite graph `K_{tot}`. -/
theorem tendstoInMeasure_minWeightPlanarMatching_saturation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν2 : MemLp (id : ℝ → ℝ) 2 ν) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {w : ℕ × ℕ → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_indep : iIndepFun w P) (hw_law : ∀ e, P.map (w e) = ν) :
    let M : ℕ → Ω → ℝ := fun n ω ↦
      minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w (e.1.1, e.2.1) ω)
    Tendsto (fun n : ℕ ↦ ∫ ω, (M n ω / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n ω ↦ M n ω / (n : ℝ)) atTop
        (fun _ ↦ weightSaturationLimit ν ρ) := by
  intro M
  let w_n : ∀ n, Fin n × Fin n → Ω → ℝ := fun n e ω ↦ w (e.1.1, e.2.1) ω
  have hinj : ∀ n : ℕ, Function.Injective (fun e : Fin n × Fin n ↦ (e.1.1, e.2.1)) :=
    fun n _ _ h ↦ Prod.ext (Fin.ext (Prod.ext_iff.mp h).1) (Fin.ext (Prod.ext_iff.mp h).2)
  have hw_n_meas : ∀ n e, Measurable (w_n n e) := fun n e ↦ hw_meas (e.1.1, e.2.1)
  have hw_n_indep : ∀ n, iIndepFun (w_n n) P := fun n ↦ hw_indep.precomp (hinj n)
  have hw_n_law : ∀ n e, P.map (w_n n e) = ν := fun n e ↦ hw_law (e.1.1, e.2.1)
  have hL2 := tendsto_l2_minWeightPlanarMatching_saturation (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    hν_nn hν2 hρ0 hρ1 hw_n_meas hw_n_indep hw_n_law
  refine ⟨hL2, ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hupper : ∀ n : ℕ,
      P.real {ω | ε ≤ ‖M n ω / (n : ℝ) - weightSaturationLimit ν ρ‖} ≤
        (∫ ω, (M n ω / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2 ∂P) / ε ^ 2 := fun n ↦ by
    let f : Ω → ℝ := fun ω ↦ (M n ω / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2
    have hw_mem2 : ∀ e, MemLp (w_n n e) 2 P := fun e ↦
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable
        (hw_n_meas n e).aemeasurable).mp (hw_n_law n e ▸ hν2)
    have hM_mem2 : MemLp (M n) 2 P :=
      memLp_minWeightPlanarMatching (ρ * (n : ℝ)) (hw_n_meas n) hw_mem2
    have hdiff_mem2 : MemLp (fun ω ↦ M n ω / (n : ℝ) - weightSaturationLimit ν ρ) 2 P := by
      have h1 : MemLp (fun ω ↦ ((n : ℝ)⁻¹) * M n ω) 2 P := hM_mem2.const_mul ((n : ℝ)⁻¹)
      have h2 : MemLp (fun ω ↦ M n ω / (n : ℝ)) 2 P := by
        simpa [div_eq_inv_mul] using h1
      exact h2.sub (memLp_const _)
    have hf_int : Integrable f P := hdiff_mem2.integrable_sq
    have hf_nn : 0 ≤ᵐ[P] f := .of_forall fun ω ↦ sq_nonneg _
    have hmark := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (ε ^ 2)
    have hsub : {ω | ε ≤ ‖M n ω / (n : ℝ) - weightSaturationLimit ν ρ‖} ⊆
        {ω | ε ^ 2 ≤ f ω} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
      simpa [f, sq_abs] using pow_le_pow_left₀ hε.le hω 2
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    calc P.real {ω | ε ≤ ‖M n ω / (n : ℝ) - weightSaturationLimit ν ρ‖}
        ≤ P.real {ω | ε ^ 2 ≤ f ω} := measureReal_mono hsub
      _ ≤ (∫ ω, f ω ∂P) / ε ^ 2 := (le_div_iff₀ hε2_pos).mpr (by simpa [mul_comm] using hmark)
  have hdiv_tend : Tendsto
      (fun n : ℕ ↦ (∫ ω, (M n ω / (n : ℝ) - weightSaturationLimit ν ρ) ^ 2 ∂P) / ε ^ 2)
      atTop (𝓝 0) := by
    simpa using hL2.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_tend
    (fun _ ↦ measureReal_nonneg) hupper

end L2AndProbabilityConvergence

end Papers.arxiv_2504_06999
