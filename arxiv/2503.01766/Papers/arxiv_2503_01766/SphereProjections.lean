module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Distributions.SymmetrizedDirichlet.Subvector
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unit-Sphere Projections and Beta Concentration

This module formalizes the unit-sphere coordinate-projection distributions and Beta sub-exponential
concentration bounds from Appendix B of *Optimal Differentially Private Sampling of Unbounded
Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms:
1. Projections of the uniform distribution on the unit sphere (`firstCoords`,
   `unitSphereProjPDFReal`, `map_norm_sq_firstCoords_uniformSphereMeasure`,
   `map_firstCoords_uniformSphereMeasure_eq_withDensity`).
2. Sub-exponential concentration of the Beta distribution (`c_beta`,
   `hasTwoSidedSubGammaMGF_sub_betaMeasure`, `beta_concentration_ge`, `beta_concentration_gt`).

## Main declarations

- `Papers.arxiv_2503_01766.firstCoords`, `Papers.arxiv_2503_01766.unitSphereProjPDFReal`,
  `Papers.arxiv_2503_01766.map_norm_sq_firstCoords_uniformSphereMeasure`,
  `Papers.arxiv_2503_01766.map_firstCoords_uniformSphereMeasure_eq_withDensity`.
- `Papers.arxiv_2503_01766.c_beta`, `Papers.arxiv_2503_01766.beta_concentration_ge`,
  `Papers.arxiv_2503_01766.beta_concentration_gt`.

## Source correspondence

`prob_facts.tex`: `\label{fact:unit_sphere_proj_dist}`,
`\label{fact:beta_concentration}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Matrix TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 5. Projections of the Uniform Distribution on the Unit Sphere -/
section UnitSphereProjections
/-- Coordinate projection $z_{\le k} \in \mathbb{R}^k$ keeping the first $k$ components (`k ≤ n`).
-/
def firstCoords {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ x (i.castLE hk)
/-- Unfolding identity for `firstCoords`. -/
theorem firstCoords_def {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    firstCoords hk x = WithLp.toLp 2 fun i : Fin k ↦ x (i.castLE hk) := rfl
/-- Component evaluation of `firstCoords`. -/
@[simp, grind =] theorem firstCoords_apply {n k : ℕ} (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) : firstCoords hk x i = x (i.castLE hk) := rfl
/-- `firstCoords hk` is continuous. -/
@[fun_prop] theorem continuous_firstCoords {n k : ℕ} (hk : k ≤ n) :
    Continuous (firstCoords hk) := by unfold firstCoords; fun_prop
/-- `firstCoords hk` is measurable. -/
@[fun_prop] theorem measurable_firstCoords {n k : ℕ} (hk : k ≤ n) :
    Measurable (firstCoords hk) := (continuous_firstCoords hk).measurable
/-- Squared Euclidean norm of `firstCoords hk x`. -/
theorem norm_sq_firstCoords {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖firstCoords hk x‖ ^ 2 = ∑ i : Fin k, (x (i.castLE hk)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl
/-- Real-valued probability density function of $z_{\le k}$ for
$z \sim \mathcal{U}(\mathbb{S}^{n-1})$ on `EuclideanSpace ℝ (Fin k)`. -/
def unitSphereProjPDFReal (n k : ℕ) (t : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if ‖t‖ ^ 2 < 1 then
    (Real.Gamma ((n : ℝ) / 2) /
        (Real.pi ^ ((k : ℝ) / 2) * Real.Gamma (((n : ℝ) - (k : ℝ)) / 2))) *
      (1 - ‖t‖ ^ 2) ^ (((n : ℝ) - (k : ℝ)) / 2 - 1)
  else 0
/-- Unfolding identity for `unitSphereProjPDFReal`. -/
theorem unitSphereProjPDFReal_def (n k : ℕ) (t : EuclideanSpace ℝ (Fin k)) :
    unitSphereProjPDFReal n k t = if ‖t‖ ^ 2 < 1 then (Real.Gamma ((n : ℝ) / 2) /
            (Real.pi ^ ((k : ℝ) / 2) * Real.Gamma (((n : ℝ) - (k : ℝ)) / 2))) *
          (1 - ‖t‖ ^ 2) ^ (((n : ℝ) - (k : ℝ)) / 2 - 1) else 0 := rfl
/-- Value of `unitSphereProjPDFReal` inside the open unit ball `‖t‖ ^ 2 < 1`. -/
@[simp] theorem unitSphereProjPDFReal_of_lt (n k : ℕ) {t : EuclideanSpace ℝ (Fin k)}
    (ht : ‖t‖ ^ 2 < 1) : unitSphereProjPDFReal n k t = (Real.Gamma ((n : ℝ) / 2) /
          (Real.pi ^ ((k : ℝ) / 2) * Real.Gamma (((n : ℝ) - (k : ℝ)) / 2))) *
        (1 - ‖t‖ ^ 2) ^ (((n : ℝ) - (k : ℝ)) / 2 - 1) := ite_eq_left ht
/-- Value of `unitSphereProjPDFReal` outside the open unit ball `1 ≤ ‖t‖ ^ 2`. -/
@[simp] theorem unitSphereProjPDFReal_of_le (n k : ℕ) {t : EuclideanSpace ℝ (Fin k)}
    (ht : 1 ≤ ‖t‖ ^ 2) : unitSphereProjPDFReal n k t = 0 := ite_eq_right (not_lt.mpr ht)
/-- `unitSphereProjPDFReal n k t` is strictly positive for `‖t‖ ^ 2 < 1` when `k < n`. -/
theorem unitSphereProjPDFReal_pos {n k : ℕ} (hkn : k < n) {t : EuclideanSpace ℝ (Fin k)}
    (ht : ‖t‖ ^ 2 < 1) : 0 < unitSphereProjPDFReal n k t := by
  rw [unitSphereProjPDFReal_of_lt n k ht]
  have hΓn := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n) two_pos)
  have hΓnk := Real.Gamma_pos_of_pos
    (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn) : (0 : ℝ) < (n : ℝ) - k) two_pos)
  have hπ := Real.rpow_pos_of_pos Real.pi_pos ((k : ℝ) / 2)
  have h1t := Real.rpow_pos_of_pos (sub_pos.mpr ht) (((n : ℝ) - (k : ℝ)) / 2 - 1)
  positivity
/-- `unitSphereProjPDFReal n k` is nonnegative when `k < n`. -/
theorem unitSphereProjPDFReal_nonneg {n k : ℕ} (hkn : k < n) (t : EuclideanSpace ℝ (Fin k)) :
    0 ≤ unitSphereProjPDFReal n k t := by
  by_cases ht : ‖t‖ ^ 2 < 1
  · exact (unitSphereProjPDFReal_pos hkn ht).le
  · rw [unitSphereProjPDFReal_of_le n k (not_lt.mp ht)]
/-- `unitSphereProjPDFReal n k` is measurable. -/
@[fun_prop] theorem measurable_unitSphereProjPDFReal (n k : ℕ) :
    Measurable (unitSphereProjPDFReal n k) := by
  unfold unitSphereProjPDFReal
  exact Measurable.ite (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const)
    (by fun_prop) measurable_const
/-- **Beta distribution of the squared norm of a uniform sphere projection**. -/
theorem map_norm_sq_firstCoords_uniformSphereMeasure {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ‖firstCoords hkn.le z.1‖ ^ 2) =
      betaMeasure ((k : ℝ) / 2) (((n : ℝ) - (k : ℝ)) / 2) := by
  let s : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn.le)
  have hs_card : s.card = k := by simp [s]
  have hsc_card : sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hs : s.Nonempty := by rw [← Finset.card_pos, hs_card]; exact hk0
  have hsc : sᶜ.Nonempty := by rw [← Finset.card_pos, hsc_card]; omega
  have hfun : (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ‖firstCoords hkn.le z.1‖ ^ 2) =
      fun z ↦ ∑ i ∈ s, (z.val i) ^ 2 := by funext z; rw [norm_sq_firstCoords]; simp [s]
  rw [hfun, map_sum_sq_uniformSphereMeasure hs hsc, hs_card, hsc_card, Nat.cast_sub hkn.le]
/-- **`HasLaw` wrapper for the squared norm of a uniform sphere projection**. -/
theorem HasLaw.norm_sq_firstCoords_uniformSphereMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {z : Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hz : HasLaw z (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ ‖firstCoords hkn.le (z ω : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      (betaMeasure ((k : ℝ) / 2) (((n : ℝ) - (k : ℝ)) / 2)) P :=
  (HasLaw.mk (by fun_prop) (map_norm_sq_firstCoords_uniformSphereMeasure hk0 hkn)).fun_comp hz
/-- **Explicit Lebesgue density of the first $k$ coordinates $z_{\le k}$ of
$z \sim \mathcal{U}(\mathbb{S}^{n-1})$** (`0 < k < n`). -/
theorem map_firstCoords_uniformSphereMeasure_eq_withDensity {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ firstCoords hkn.le z.1) =
      volume.withDensity fun t ↦ ENNReal.ofReal (unitSphereProjPDFReal n k t) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let I : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn.le)
  have hI_card : I.card = k := by simp [I]
  have hIc_card : Iᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have hI : I.Nonempty := by rw [← Finset.card_pos, hI_card]; exact hk0
  have hIc : Iᶜ.Nonempty := by rw [← Finset.card_pos, hIc_card]; omega
  let e : Fin k ≃ I :=
    { toFun := fun i ↦ ⟨i.castLE hkn.le, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun j ↦ (Finset.mem_map.mp j.2).choose
      left_inv := fun i ↦ (Fin.castLEEmb hkn.le).injective
        (Finset.mem_map.mp (Finset.mem_map_of_mem (Fin.castLEEmb hkn.le)
          (Finset.mem_univ i))).choose_spec.2
      right_inv := fun j ↦ Subtype.ext (Finset.mem_map.mp j.2).choose_spec.2 }
  have he_val : ∀ i : Fin k, (e i).1 = i.castLE hkn.le := fun _ ↦ rfl
  have hα : ∀ j : Fin n, (0 : ℝ) < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hR : ∀ᵐ r ∂(Measure.dirac (1 : ℝ)), 0 < r := (ae_dirac_iff measurableSet_Ioi).mpr one_pos
  have hsub := map_mulVec_transpose_subvector_eq_withDensity (α := fun _ : Fin n ↦ (1 / 2 : ℝ))
    hα (Measure.dirac (1 : ℝ)) hR hI hIc (by simp : IsUnit (1 : Matrix I I ℝ).det)
  rw [show (fun y : I → ℝ ↦ (1 : Matrix I I ℝ)ᵀ *ᵥ y) = id by funext y; simp,
    Measure.map_id, genSymmDirichletMeasure_dirac_one hα,
    symmDirichletMeasure_half_eq_map_uniformSphereMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)] at hsub
  let reidx : (I → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  let toE : (I → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) :=
    reidx.trans (MeasurableEquiv.toLp 2 (Fin k → ℝ))
  have hvol : (volume : Measure (I → ℝ)).map toE = volume :=
    ((PiLp.volume_preserving_toLp (Fin k)).comp
      (measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) e.symm)).map_eq
  have hcomp : (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ firstCoords hkn.le z.1) =
      toE ∘ ((fun x : Fin n → ℝ ↦ fun i : I ↦ x i.1) ∘
        fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          fun i : Fin n ↦ (u : EuclideanSpace ℝ (Fin n)) i) := by
    funext z; ext i
    simp [firstCoords_def, toE, reidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, he_val]
  rw [hcomp, ← Measure.map_map toE.measurable (by fun_prop), hsub,
    MeasurableEquiv.map_withDensity, hvol]
  refine withDensity_congr_ae (.of_forall fun t ↦ congrArg ENNReal.ofReal ?_)
  set y : I → ℝ := toE.symm t
  have hy_apply : ∀ i : Fin k, y (e i) = t i := fun i ↦ by
    change (reidx.symm (WithLp.ofLp t)) (e i) = t i
    simp [reidx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hq : y ⬝ᵥ (((1 : Matrix I I ℝ)ᵀ * 1)⁻¹ *ᵥ y) = ‖t‖ ^ 2 := by
    simp only [Matrix.transpose_one, Matrix.mul_one, inv_one, Matrix.one_mulVec, dotProduct]
    rw [← Equiv.sum_comp e, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy_apply i, sq]
  have hprod_Γ : (∏ _ : I, Real.Gamma (1 / 2 : ℝ)) = Real.pi ^ ((k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hI_card, Real.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have hsum_all : ∑ _ : Fin n, (1 / 2 : ℝ) = (n : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hsum_I : ∑ _ ∈ I, (1 / 2 : ℝ) = (k : ℝ) / 2 := by simp [hI_card, div_eq_mul_inv]
  have hdiff : (n : ℝ) / 2 - (k : ℝ) / 2 = ((n : ℝ) - (k : ℝ)) / 2 := by ring
  have hprod_one : (∏ i : I, |(((1 : Matrix I I ℝ)ᵀ)⁻¹ *ᵥ y) i| ^ (2 * (1 / 2 : ℝ) - 1)) = 1 := by
    simp
  have hdet_one : Real.sqrt ((1 : Matrix I I ℝ)ᵀ * 1).det = 1 := by simp
  rw [subvectorLinearPDFReal_def, hq, hsum_all, hsum_I, hdiff, hprod_Γ, hprod_one, hdet_one,
    mul_one, mul_one]
  by_cases hlt : ‖t‖ ^ 2 < 1
  · have hmem : (1 : ℝ) ∈ Ioi (Real.sqrt (‖t‖ ^ 2)) := by
      rw [mem_Ioi, Real.sqrt_lt' one_pos, one_pow]; exact hlt
    rw [setIntegral_dirac' (by fun_prop) _ measurableSet_Ioi, ite_eq_left hmem,
      unitSphereProjPDFReal_of_lt n k hlt]; simp
  · have hnotMem : (1 : ℝ) ∉ Ioi (Real.sqrt (‖t‖ ^ 2)) := by
      rw [mem_Ioi, not_lt]; exact Real.le_sqrt_of_sq_le (by linarith)
    rw [setIntegral_dirac' (by fun_prop) _ measurableSet_Ioi, ite_eq_right hnotMem, mul_zero,
      unitSphereProjPDFReal_of_le n k (not_lt.mp hlt)]
end UnitSphereProjections

/-! ### 6. Sub-Exponential Concentration of the Beta Distribution -/
section BetaConcentration
/-- Absolute constant $c_{\mathrm{beta}} = 1 / 4 > 0$ in the Beta concentration inequality. -/
def c_beta : ℝ := 1 / 4
/-- Unfolding identity for `c_beta`. -/
theorem c_beta_def : c_beta = 1 / 4 := rfl
/-- Positivity of `c_beta`. -/
theorem c_beta_pos : 0 < c_beta := by norm_num [c_beta]
private lemma beta_raw_moment_step {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    (α + β + (k : ℝ)) * ∫ x, x ^ (k + 1) ∂betaMeasure α β =
      (α + (k : ℝ)) * ∫ x, x ^ k ∂betaMeasure α β := by
  rw [integral_pow_betaMeasure hα hβ (k + 1), integral_pow_betaMeasure hα hβ k]; push_cast
  have hαk : 0 < α + (k : ℝ) := by positivity
  have hαβk : 0 < α + β + (k : ℝ) := by positivity
  rw [show α + ((k : ℝ) + 1) = (α + (k : ℝ)) + 1 by ring,
    show α + β + ((k : ℝ) + 1) = (α + β + (k : ℝ)) + 1 by ring,
    Real.Gamma_add_one hαk.ne', Real.Gamma_add_one hαβk.ne']
  have h1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have h2 : Real.Gamma (α + β + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hαβk).ne'
  field_simp [h1, h2, hαβk.ne']
private lemma integrable_poly_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (betaMeasure α β) := by
  have _ := isProbabilityMeasureBeta hα hβ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx using hC x hx
private lemma integral_stein_monomial_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, ((α * (1 - x) - β * x) * x ^ k + x * (1 - x) * ((k : ℝ) * x ^ (k - 1)))
        ∂betaMeasure α β = 0 := by
  have _ := isProbabilityMeasureBeta hα hβ
  rcases k with _ | k
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [show (fun x : ℝ ↦ α * (1 - x) - β * x) = fun x ↦ α - (α + β) * x by funext x; ring,
      integral_sub (integrable_const α) ((integrable_poly_betaMeasure hα hβ
        (by fun_prop : Continuous fun x : ℝ ↦ x)).const_mul (α + β)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_id_betaMeasure hα hβ,
      mul_div_cancel₀ _ (by positivity), sub_self]
  · have hrew : (fun x : ℝ ↦ (α * (1 - x) - β * x) * x ^ (k + 1) +
        x * (1 - x) * (((k + 1 : ℕ) : ℝ) * x ^ k)) =
        fun x ↦ (α + ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1) -
          (α + β + ((k + 1 : ℕ) : ℝ)) * x ^ (k + 2) := by funext x; push_cast; ring
    simp only [Nat.add_sub_cancel, hrew]
    rw [integral_sub ((integrable_poly_betaMeasure hα hβ (continuous_pow (k + 1))).const_mul _)
      ((integrable_poly_betaMeasure hα hβ (continuous_pow (k + 2))).const_mul _),
      integral_const_mul, integral_const_mul, beta_raw_moment_step hα hβ (k + 1), sub_self]
private lemma deriv_sub_pow_eq_sum (μ : ℝ) (n : ℕ) (x : ℝ) : (n : ℝ) * (x - μ) ^ (n - 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) * ((k : ℝ) * x ^ (k - 1)) := by
  have hfun : (fun y : ℝ ↦ (y - μ) ^ n) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) * y ^ k := by
    funext y; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ (y - μ) ^ n) ((n : ℝ) * (x - μ) ^ (n - 1)) x := by
    convert ((hasDerivAt_id x).sub_const μ).pow n using 1
    · rfl
    · simp
  have hd2 : HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) * y ^ k)
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-μ) ^ (n - k) * ((k : ℝ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k x).const_mul ((n.choose k : ℝ) * (-μ) ^ (n - k))
  rw [hfun] at hd1; exact hd1.unique hd2
private lemma beta_central_moment_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    let μ := α / (α + β)
    let m := fun k : ℕ ↦ ∫ x, (x - μ) ^ k ∂betaMeasure α β
    ((α + β) + (n : ℝ)) * m (n + 1) =
      (n : ℝ) * (μ * (1 - μ)) * m (n - 1) + (n : ℝ) * (1 - 2 * μ) * m n := by
  intro μ m
  have hsum0 : ∫ x, (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) *
      ((α * (1 - x) - β * x) * x ^ k + x * (1 - x) * ((k : ℝ) * x ^ (k - 1))))
        ∂betaMeasure α β = 0 := by
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_poly_betaMeasure hα hβ (by fun_prop)).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_stein_monomial_betaMeasure hα hβ k, mul_zero]
  have hpoint : ∀ x : ℝ,
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) *
        ((α * (1 - x) - β * x) * x ^ k + x * (1 - x) * ((k : ℝ) * x ^ (k - 1)))) =
      (n : ℝ) * (μ * (1 - μ)) * (x - μ) ^ (n - 1) +
        (n : ℝ) * (1 - 2 * μ) * (x - μ) ^ n - ((α + β) + (n : ℝ)) * (x - μ) ^ (n + 1) := by
    intro x
    have hpow : (x - μ) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) * x ^ k := by
      rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : (α * (1 - x) - β * x) * (x - μ) ^ n +
        x * (1 - x) * ((n : ℝ) * (x - μ) ^ (n - 1)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-μ) ^ (n - k) *
          ((α * (1 - x) - β * x) * x ^ k + x * (1 - x) * ((k : ℝ) * x ^ (k - 1))) := by
      rw [hpow, deriv_sub_pow_eq_sum μ n x, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← h1, show α * (1 - x) - β * x = -(α + β) * (x - μ) by
        dsimp [μ]; field_simp [(by positivity : α + β ≠ 0)]; ring,
      show x * (1 - x) = μ * (1 - μ) + (1 - 2 * μ) * (x - μ) - (x - μ) ^ 2 by ring]
    rcases n with _ | n
    · simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  simp_rw [hpoint] at hsum0
  have hint1 := (integrable_poly_betaMeasure hα hβ
    (by fun_prop : Continuous fun x : ℝ ↦ (x - μ) ^ (n - 1))).const_mul ((n : ℝ) * (μ * (1 - μ)))
  have hint2 := (integrable_poly_betaMeasure hα hβ
    (by fun_prop : Continuous fun x : ℝ ↦ (x - μ) ^ n)).const_mul ((n : ℝ) * (1 - 2 * μ))
  have hint3 := (integrable_poly_betaMeasure hα hβ
    (by fun_prop : Continuous fun x : ℝ ↦ (x - μ) ^ (n + 1))).const_mul ((α + β) + (n : ℝ))
  have hint12 : Integrable (fun x : ℝ ↦ (n : ℝ) * (μ * (1 - μ)) * (x - μ) ^ (n - 1) +
      (n : ℝ) * (1 - 2 * μ) * (x - μ) ^ n) (betaMeasure α β) := Integrable.add hint1 hint2
  rw [integral_sub hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hsum0
  dsimp [m]; linarith
private lemma beta_scaled_moment_nonneg_and_step {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let μ := α / (α + β)
    let v := α * β / ((α + β) ^ 2 * (α + β + 1))
    let c := 1 / (α + β)
    let a := fun k : ℕ ↦ (∫ x, (x - μ) ^ k ∂betaMeasure α β) / (k.factorial : ℝ)
    a 0 = 1 ∧ a 1 = 0 ∧ (∀ k : ℕ, 0 ≤ a k) ∧
      ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) * a (n + 1) ≤ v * a (n - 1) + (n : ℝ) * c * a n := by
  intro μ v c a
  have hβ : 0 < β := hα.trans_le hαβ
  have _ := isProbabilityMeasureBeta hα hβ
  let m := fun k : ℕ ↦ ∫ x, (x - μ) ^ k ∂betaMeasure α β
  have hm0 : m 0 = 1 := by simp [m]
  have hm1 : m 1 = 0 := by
    dsimp [m, μ]; simp_rw [pow_one]
    rw [integral_sub (integrable_poly_betaMeasure hα hβ (by fun_prop : Continuous fun x : ℝ ↦ x))
      (integrable_const _), integral_id_betaMeasure hα hβ, integral_const, probReal_univ,
      one_smul, sub_self]
  have hμ_prod : μ * (1 - μ) = α * β / (α + β) ^ 2 := by
    dsimp [μ]; field_simp [(by positivity : α + β ≠ 0)]; ring
  have hμ_sub : 1 - 2 * μ = (β - α) / (α + β) := by
    dsimp [μ]; field_simp [(by positivity : α + β ≠ 0)]; ring
  have hμ_prod_nn : 0 ≤ μ * (1 - μ) := by rw [hμ_prod]; positivity
  have hμ_sub_nn : 0 ≤ 1 - 2 * μ := by
    rw [hμ_sub]; exact div_nonneg (sub_nonneg.mpr hαβ) (by positivity)
  have hm_nn : ∀ k : ℕ, 0 ≤ m k := fun k ↦ by
    refine Nat.strong_induction_on k fun k ih ↦ ?_
    rcases k with _ | _ | n
    · rw [hm0]; exact zero_le_one
    · rw [hm1]
    · have hrec := beta_central_moment_recurrence hα hβ (n + 1)
      change ((α + β) + ((n + 1 : ℕ) : ℝ)) * m (n + 2) =
        ((n + 1 : ℕ) : ℝ) * (μ * (1 - μ)) * m n +
          ((n + 1 : ℕ) : ℝ) * (1 - 2 * μ) * m (n + 1) at hrec
      have hpos : 0 < (α + β) + ((n + 1 : ℕ) : ℝ) := by positivity
      have hrhs : 0 ≤ ((n + 1 : ℕ) : ℝ) * (μ * (1 - μ)) * m n +
          ((n + 1 : ℕ) : ℝ) * (1 - 2 * μ) * m (n + 1) := by
        have := ih n (by omega); have := ih (n + 1) (by omega); positivity
      nlinarith
  have ha0 : a 0 = 1 := by change m 0 / (Nat.factorial 0 : ℝ) = 1; rw [hm0]; simp
  have ha1 : a 1 = 0 := by change m 1 / (Nat.factorial 1 : ℝ) = 0; rw [hm1]; simp
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ div_nonneg (hm_nn k) (Nat.cast_nonneg _)
  refine ⟨ha0, ha1, ha_nn, fun n hn ↦ ?_⟩
  have hrec := beta_central_moment_recurrence hα hβ n
  change ((α + β) + (n : ℝ)) * m (n + 1) =
    (n : ℝ) * (μ * (1 - μ)) * m (n - 1) + (n : ℝ) * (1 - 2 * μ) * m n at hrec
  have hden_pos : 0 < (α + β) + (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hv_le : (μ * (1 - μ)) / ((α + β) + (n : ℝ)) ≤ v := by
    rw [hμ_prod]; dsimp [v]; rw [div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [sq_nonneg (α + β)]
  have hc_le : (1 - 2 * μ) / ((α + β) + (n : ℝ)) ≤ c := by
    dsimp [c]
    have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
    have h12 : 1 - 2 * μ ≤ 1 := by linarith
    exact (div_le_div_of_nonneg_right h12 hden_pos.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hm_step : m (n + 1) ≤ (n : ℝ) * v * m (n - 1) + (n : ℝ) * c * m n := by
    have hdiv : m (n + 1) =
        (n : ℝ) * ((μ * (1 - μ)) / ((α + β) + (n : ℝ))) * m (n - 1) +
          (n : ℝ) * ((1 - 2 * μ) / ((α + β) + (n : ℝ))) * m n := by
      apply mul_left_cancel₀ hden_pos.ne'
      calc
        ((α + β) + (n : ℝ)) * m (n + 1) =
            (n : ℝ) * (μ * (1 - μ)) * m (n - 1) + (n : ℝ) * (1 - 2 * μ) * m n := hrec
        _ = ((α + β) + (n : ℝ)) *
            ((n : ℝ) * ((μ * (1 - μ)) / ((α + β) + (n : ℝ))) * m (n - 1) +
              (n : ℝ) * ((1 - 2 * μ) / ((α + β) + (n : ℝ))) * m n) := by field_simp [hden_pos.ne']
    rw [hdiv]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg n))
        (hm_nn (n - 1)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg n))
        (hm_nn n))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_succ : ((n + 1 : ℕ) : ℝ) * a (n + 1) = m (n + 1) / (n.factorial : ℝ) := by
    change ((n + 1 : ℕ) : ℝ) * (m (n + 1) / ((n + 1).factorial : ℝ)) =
      m (n + 1) / (n.factorial : ℝ)
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  have hfac_pred : (n : ℝ) * m (n - 1) / (n.factorial : ℝ) = a (n - 1) := by
    rcases n with _ | k
    · omega
    · change ((k + 1 : ℕ) : ℝ) * m k / ((k + 1).factorial : ℝ) = m k / (k.factorial : ℝ)
      rw [Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
  rw [hfac_succ]
  calc
    m (n + 1) / (n.factorial : ℝ) ≤
        ((n : ℝ) * v * m (n - 1) + (n : ℝ) * c * m n) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hm_step hfac_pos.le
    _ = v * ((n : ℝ) * m (n - 1) / (n.factorial : ℝ)) +
          (n : ℝ) * c * (m n / (n.factorial : ℝ)) := by ring
    _ = v * a (n - 1) + (n : ℝ) * c * a n := by rw [hfac_pred]
private lemma partial_sum_le_exp_of_recurrence {a : ℕ → ℝ} {v c : ℝ}
    (ha0 : a 0 = 1) (ha1 : a 1 = 0) (ha_nn : ∀ k, 0 ≤ a k)
    (hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) * a (n + 1) ≤ v * a (n - 1) + (n : ℝ) * c * a n)
    (hv : 0 ≤ v) (hc : 0 ≤ c) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (hct : c * t < 1) :
    ∑ k ∈ Finset.range (N + 1), a k * t ^ k ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
  let S : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range (N + 1), a k * s ^ k
  let S' : ℝ → ℝ := fun s ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * a (n + 1) * s ^ n
  have hS_deriv : ∀ s : ℝ, HasDerivAt S (S' s) s := fun s ↦ by
    have hS_eq : S = fun u ↦ (∑ n ∈ Finset.range N, a (n + 1) * u ^ (n + 1)) + a 0 := by
      funext u; dsimp [S]; rw [Finset.sum_range_succ']; simp
    rw [hS_eq]
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ n ∈ Finset.range N, a (n + 1) * u ^ (n + 1))
        (S' s) s :=
      HasDerivAt.fun_sum fun n _ ↦ by
        convert (hasDerivAt_pow (n + 1) s).const_mul (a (n + 1)) using 1
        simp only [Nat.add_sub_cancel]; ring
    simpa only [add_zero] using hsum.add_const (a 0)
  have hS'_bound : ∀ s : ℝ, 0 ≤ s → S' s ≤ v * s * S s + c * s * S' s := fun s hs ↦ by
    rcases N with _ | M
    · dsimp [S', S]; simp only [Finset.sum_singleton, pow_zero, mul_one, ha0]; positivity
    · have hS'_split : S' s =
          ∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * a (m + 2) * s ^ (m + 1) := by
        dsimp [S']; rw [Finset.sum_range_succ']
        simp only [zero_add, Nat.cast_one, one_mul, ha1, zero_mul, add_zero]
      calc
        S' s = ∑ m ∈ Finset.range M, ((m + 2 : ℕ) : ℝ) * a (m + 2) * s ^ (m + 1) := hS'_split
        _ ≤ ∑ m ∈ Finset.range M,
              (v * a m + ((m + 1 : ℕ) : ℝ) * c * a (m + 1)) * s ^ (m + 1) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hm := hstep (m + 1) (by omega); simp only [Nat.add_sub_cancel] at hm
            exact mul_le_mul_of_nonneg_right hm (pow_nonneg hs _)
        _ = v * s * (∑ m ∈ Finset.range M, a m * s ^ m) +
              c * s * (∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℝ) * a (m + 1) * s ^ m) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_succ]; ring
        _ ≤ v * s * S s + c * s * S' s := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hv hs))
              (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc hs))
            · exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun k _ _ ↦ mul_nonneg (ha_nn k) (pow_nonneg hs k)
            · exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun k _ _ ↦ by have := ha_nn (k + 1); positivity
  set K : ℝ := v / (1 - c * t)
  have h1ct : 0 < 1 - c * t := sub_pos.mpr hct
  let F : ℝ → ℝ := fun s ↦ S s * Real.exp (-(K * s ^ 2 / 2))
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F ((S' s - K * s * S s) * Real.exp (-(K * s ^ 2 / 2))) s := fun s ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ -(K * u ^ 2 / 2)) (-(K * s)) s := by
      convert (((hasDerivAt_pow 2 s).const_mul K).div_const 2).neg using 1; ring
    convert (hS_deriv s).mul hq.exp using 1; ring
  have hanti : AntitoneOn F (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hF_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hF_deriv s).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hS'_nn : 0 ≤ S' s := Finset.sum_nonneg fun n _ ↦ by
      have := ha_nn (n + 1); have := hs.1.le; positivity
    have hcs : c * s * S' s ≤ c * t * S' s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le hc) hS'_nn
    have h1 : (1 - c * t) * S' s ≤ v * s * S s := by linarith [hS'_bound s hs.1.le]
    have h2 : S' s ≤ K * s * S s := by
      dsimp [K]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1ct]; linarith
    linarith
  have hFt : F t ≤ F 0 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hF0 : F 0 = 1 := by dsimp [F, S]; rw [Finset.sum_range_succ', ha0]; simp
  rw [hF0] at hFt; dsimp [F] at hFt
  have hmul := mul_le_mul_of_nonneg_right hFt (Real.exp_pos (K * t ^ 2 / 2)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  refine hmul.trans_eq ?_; dsimp [K]; congr 1; field_simp [h1ct.ne']
/-- **Two-sided sub-gamma MGF bound for the Beta distribution**. -/
theorem hasTwoSidedSubGammaMGF_sub_betaMeasure {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - α / (α + β))
      (Real.toNNReal (α * β / ((α + β) ^ 2 * (α + β + 1))))
      (Real.toNNReal (1 / (α + β))) (betaMeasure α β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have _ := isProbabilityMeasureBeta hα hβ
  set μ : ℝ := α / (α + β); set v : ℝ := α * β / ((α + β) ^ 2 * (α + β + 1))
  set c : ℝ := 1 / (α + β)
  have hv_nn : 0 ≤ v := by dsimp [v]; positivity
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  let a : ℕ → ℝ := fun k ↦ (∫ x, (x - μ) ^ k ∂betaMeasure α β) / (k.factorial : ℝ)
  obtain ⟨ha0, ha1, ha_nn, hstep⟩ := beta_scaled_moment_nonneg_and_step hα hαβ
  have hμ_mem : μ ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [μ]; positivity, by dsimp [μ]; rw [div_le_one (by positivity)]; linarith⟩
  have hmgf_bound : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ t : ℝ, 0 ≤ t → c * t < 1 →
      Integrable (fun x : ℝ ↦ Real.exp (t * (sgn * (x - μ)))) (betaMeasure α β) ∧
        mgf (fun x : ℝ ↦ sgn * (x - μ)) (betaMeasure α β) t ≤
          Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
    intro sgn hsgn t ht hct
    refine ⟨integrable_poly_betaMeasure hα hβ (by fun_prop), ?_⟩; rw [mgf]
    let FN : ℕ → ℝ → ℝ := fun N x ↦
      ∑ k ∈ Finset.range (N + 1), (t * (sgn * (x - μ))) ^ k / (k.factorial : ℝ)
    have hFN_int : ∀ N, Integrable (FN N) (betaMeasure α β) :=
      fun N ↦ integrable_poly_betaMeasure hα hβ (by dsimp [FN]; fun_prop)
    have hFN_le : ∀ N, ∫ x, FN N x ∂betaMeasure α β ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := by
      intro N; dsimp [FN]
      rw [integral_finsetSum _ fun k _ ↦ integrable_poly_betaMeasure hα hβ (by fun_prop)]
      have hterm : ∀ k ∈ Finset.range (N + 1),
          (∫ x, (t * (sgn * (x - μ))) ^ k / (k.factorial : ℝ) ∂betaMeasure α β) ≤
            a k * t ^ k := fun k _ ↦ by
        have hrew : (fun x : ℝ ↦ (t * (sgn * (x - μ))) ^ k / (k.factorial : ℝ)) =
            fun x ↦ ((t ^ k * sgn ^ k) / (k.factorial : ℝ)) * (x - μ) ^ k := by
          funext x; rw [mul_pow, mul_pow]; ring
        rw [hrew, integral_const_mul,
          show ((t ^ k * sgn ^ k) / (k.factorial : ℝ)) * (∫ x, (x - μ) ^ k ∂betaMeasure α β) =
            sgn ^ k * (a k * t ^ k) by dsimp [a]; ring]
        have hsgn_le : sgn ^ k ≤ 1 := by
          rcases hsgn with rfl | rfl
          · simp
          · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
            · rw [pow_mul, neg_one_sq, one_pow]
            · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; norm_num
        exact mul_le_of_le_one_left (mul_nonneg (ha_nn k) (pow_nonneg ht k)) hsgn_le
      exact (Finset.sum_le_sum hterm).trans
        (partial_sum_le_exp_of_recurrence ha0 ha1 ha_nn hstep hv_nn hc_nn N ht hct)
    have hFN_tendsto : Tendsto (fun N ↦ ∫ x, FN N x ∂betaMeasure α β) atTop
        (𝓝 (∫ x, Real.exp (t * (sgn * (x - μ))) ∂betaMeasure α β)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp t)
        (fun N ↦ (hFN_int N).aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro N
        filter_upwards [ae_mem_Icc_betaMeasure α β] with x hx
        have habs : |t * (sgn * (x - μ))| ≤ t := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht,
            show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul]
          exact mul_le_of_le_one_right ht (abs_sub_le_iff.mpr
            ⟨by linarith [hx.1, hx.2, hμ_mem.1, hμ_mem.2],
              by linarith [hx.1, hx.2, hμ_mem.1, hμ_mem.2]⟩)
        rw [Real.norm_eq_abs]
        calc
          |FN N x| ≤ ∑ k ∈ Finset.range (N + 1), |(t * (sgn * (x - μ))) ^ k / (k.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (N + 1), t ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_div, abs_pow, Nat.abs_cast]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs k)
              (Nat.cast_nonneg _)
          _ ≤ Real.exp t := Real.sum_le_exp_of_nonneg ht (N + 1)
      · filter_upwards with x
        have hhas : HasSum (fun k : ℕ ↦ (t * (sgn * (x - μ))) ^ k / (k.factorial : ℝ))
            (Real.exp (t * (sgn * (x - μ)))) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa [div_eq_inv_mul] using
            (NormedSpace.expSeries_div_hasSum_exp (t * (sgn * (x - μ))))
        exact hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto hFN_tendsto (Eventually.of_forall hFN_le)
  rw [hasTwoSidedSubGammaMGF_iff]
  have hv_coe : ((Real.toNNReal v : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv_nn
  have hc_coe : ((Real.toNNReal c : ℝ≥0) : ℝ) = c := Real.coe_toNNReal c hc_nn
  constructor
  · rw [hasSubGammaMGF_iff]
    refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · rw [hc_coe] at hct; simpa [one_mul] using (hmgf_bound 1 (Or.inl rfl) t ht hct).1
    · rw [hc_coe] at hct; rw [hv_coe, hc_coe]
      simpa [one_mul] using (hmgf_bound 1 (Or.inl rfl) t ht hct).2
  · rw [hasSubGammaMGF_iff]
    refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · rw [hc_coe] at hct; simpa [Pi.neg_apply] using (hmgf_bound (-1) (Or.inr rfl) t ht hct).1
    · rw [hc_coe] at hct; rw [hv_coe, hc_coe]
      have h := (hmgf_bound (-1) (Or.inr rfl) t ht hct).2
      rwa [show (fun x : ℝ ↦ (-1 : ℝ) * (x - μ)) = -(fun x : ℝ ↦ x - μ) by funext x; simp] at h
/-- Monotonicity of the two-regime Beta concentration exponent. -/
theorem beta_concentration_exp_le {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : 0 ≤ t) :
    2 * Real.exp (-c_beta * min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t)) ≤
      2 * Real.exp (-c_beta * min (β ^ 2 * t ^ 2 / α) (β * t)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hmin : min (β ^ 2 * t ^ 2 / α) (β * t) ≤
      min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t) := by
    refine min_le_min ?_ (mul_le_mul_of_nonneg_right (by linarith) ht)
    rw [variance_id_betaMeasure hα hβ, div_div_eq_mul_div]
    have h1 : β ^ 2 * β * t ^ 2 ≤ t ^ 2 * ((α + β) ^ 2 * (α + β + 1)) := by
      have hprod : β ^ 2 * β ≤ (α + β) ^ 2 * (α + β + 1) :=
        mul_le_mul (sq_le_sq' (by linarith) (by linarith)) (by linarith) hβ.le (by positivity)
      nlinarith [sq_nonneg t]
    calc
      β ^ 2 * t ^ 2 / α = (β ^ 2 * β * t ^ 2) / (α * β) := by field_simp [hα.ne', hβ.ne']
      _ ≤ (t ^ 2 * ((α + β) ^ 2 * (α + β + 1))) / (α * β) :=
        div_le_div_of_nonneg_right h1 (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  nlinarith [c_beta_pos, hmin]
/-- **Sub-exponential concentration of the Beta distribution** (`≥ t` threshold). -/
theorem beta_concentration_ge {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : 0 ≤ t) :
    (betaMeasure α β).real {x : ℝ | t ≤ |x - ∫ y, y ∂betaMeasure α β|} ≤ 2 * Real.exp (-c_beta *
        min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t)) ∧ 2 * Real.exp (-c_beta *
        min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t)) ≤
      2 * Real.exp (-c_beta * min (β ^ 2 * t ^ 2 / α) (β * t)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have _ := isProbabilityMeasureBeta hα hβ
  refine ⟨?_, beta_concentration_exp_le hα hαβ ht⟩
  rw [integral_id_betaMeasure hα hβ, variance_id_betaMeasure hα hβ]
  set v : ℝ := α * β / ((α + β) ^ 2 * (α + β + 1)); set c : ℝ := 1 / (α + β)
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hsg := (hasTwoSidedSubGammaMGF_sub_betaMeasure hα hαβ).measureReal_abs_ge_le ht
  rw [Real.coe_toNNReal v hv_pos.le, Real.coe_toNNReal c hc_pos.le] at hsg
  refine hsg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [c_beta_def, neg_div]
  by_cases ht0 : t = 0
  · simp [ht0]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rcases le_total v (c * t) with hvc | hcv
    · have hmin : min (t ^ 2 / v) ((α + β) * t) ≤ (α + β) * t := min_le_right _ _
      have hdiv : t ^ 2 / (4 * (c * t)) ≤ t ^ 2 / (2 * (v + c * t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      have heq : t ^ 2 / (4 * (c * t)) = (1 / 4 : ℝ) * ((α + β) * t) := by
        dsimp [c]; field_simp [ht_pos.ne', (by positivity : α + β ≠ 0)]
      linarith
    · have hmin : min (t ^ 2 / v) ((α + β) * t) ≤ t ^ 2 / v := min_le_left _ _
      have hdiv : t ^ 2 / (4 * v) ≤ t ^ 2 / (2 * (v + c * t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      have heq : t ^ 2 / (4 * v) = (1 / 4 : ℝ) * (t ^ 2 / v) := by ring
      linarith
/-- **Sub-exponential concentration of the Beta distribution** (`> t` threshold). -/
theorem beta_concentration_gt {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : 0 ≤ t) :
    (betaMeasure α β).real {x : ℝ | t < |x - ∫ y, y ∂betaMeasure α β|} ≤ 2 * Real.exp (-c_beta *
        min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t)) ∧ 2 * Real.exp (-c_beta *
        min (t ^ 2 / variance id (betaMeasure α β)) ((α + β) * t)) ≤
      2 * Real.exp (-c_beta * min (β ^ 2 * t ^ 2 / α) (β * t)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have _ := isProbabilityMeasureBeta hα hβ
  have hge := beta_concentration_ge hα hαβ ht
  exact ⟨(measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans hge.1, hge.2⟩
/-- **`HasLaw` wrapper for Beta concentration** (`> t` threshold). -/
theorem HasLaw.beta_concentration_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β t : ℝ} (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hαβ : α ≤ β) (ht : 0 ≤ t) : P.real {ω | t < |X ω - (α / (α + β))|} ≤
      2 * Real.exp (-c_beta * min (β ^ 2 * t ^ 2 / α) (β * t)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hmeas : MeasurableSet {x : ℝ | t < |x - (α / (α + β))|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_id.sub measurable_const))
  rw [show P.real {ω | t < |X ω - (α / (α + β))|} =
      (betaMeasure α β).real {x : ℝ | t < |x - ∫ y, y ∂betaMeasure α β|} by
    rw [integral_id_betaMeasure hα hβ, ← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]; rfl]
  exact (Papers.arxiv_2503_01766.beta_concentration_gt hα hαβ ht).1.trans
    (Papers.arxiv_2503_01766.beta_concentration_gt hα hαβ ht).2
/-- **`HasLaw` wrapper for Beta concentration** (`≥ t` threshold). -/
theorem HasLaw.beta_concentration_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β t : ℝ} (hX : HasLaw X (betaMeasure α β) P)
    (hα : 0 < α) (hαβ : α ≤ β) (ht : 0 ≤ t) : P.real {ω | t ≤ |X ω - (α / (α + β))|} ≤
      2 * Real.exp (-c_beta * min (β ^ 2 * t ^ 2 / α) (β * t)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hmeas : MeasurableSet {x : ℝ | t ≤ |x - (α / (α + β))|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (measurable_id.sub measurable_const))
  rw [show P.real {ω | t ≤ |X ω - (α / (α + β))|} =
      (betaMeasure α β).real {x : ℝ | t ≤ |x - ∫ y, y ∂betaMeasure α β|} by
    rw [integral_id_betaMeasure hα hβ, ← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas]; rfl]
  exact (Papers.arxiv_2503_01766.beta_concentration_ge hα hαβ ht).1.trans
    (Papers.arxiv_2503_01766.beta_concentration_ge hα hαβ ht).2
end BetaConcentration

end Papers.arxiv_2503_01766
end
