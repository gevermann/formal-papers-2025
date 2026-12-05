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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Energy simplex, uniform simplex measure, marginals, and coordinate projections

This module sets up the foundational carriers and Hilbert-space operators for the stochastic
exchange model on the `N`-particle energy simplex `S_{N,E}`: bounded multiplication operators on
`L²`, the energy simplex `S_{N,E}`, the uniform simplex measure `σ_{N,E}`, the Hilbert space
`H_{N,E} = L²(S_{N,E}, σ_{N,E})`, the unitary energy-scaling operator `U`, the single-coordinate
marginal measure `ν_N` and Hilbert space `K_N = L²([0, N], ν_N)` with exact moment bounds, the
isometric coordinate embeddings `ι_k : K_N →ₗᵢ[ℝ] H_N`, and the coordinate conditional expectation
projections `P_k`.

## Main declarations

* `Papers.«arxiv-2504.13533».mulBoundedOp`: bounded multiplication operator on `Lp ℝ 2 μ`.
* `Papers.«arxiv-2504.13533».energySimplex`: the energy simplex `S_{N,E}`.
* `Papers.«arxiv-2504.13533».uniformSimplexMeasure`: the uniform probability measure `σ_{N,E}`.
* `Papers.«arxiv-2504.13533».EnergySpace`: the Hilbert space `H_{N,E} = L²(σ_{N,E})`.
* `Papers.«arxiv-2504.13533».constOne`: the constant `1` element of `EnergySpace N E`.
* `Papers.«arxiv-2504.13533».scaleOp`: unitary energy-scaling operator between `EnergySpace`.
* `Papers.«arxiv-2504.13533».marginalMeasure`: the rescaled Beta marginal measure `ν_N`.
* `Papers.«arxiv-2504.13533».MarginalSpace`: the one-coordinate Hilbert space `K_N = L²(ν_N)`.
* `Papers.«arxiv-2504.13533».coordEmbed`: isometric embedding `K_N →ₗᵢ[ℝ] H_N` along coordinate `k`.
* `Papers.«arxiv-2504.13533».coordProjOp`: orthogonal projection `P_k` onto functions of `η_k`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Sections 1–3):
* State space `S_{N,E}`, uniform measure `σ_{N,E}`, Hilbert space `H_{N,E}` (Section 1) ->
  `energySimplex`, `uniformSimplexMeasure`, `EnergySpace`, `constOne`, `scaleOp`.
* Marginal distribution `\label{BETAMARG}` (Section 2) -> `marginalMeasure`,
  `measurePreserving_coordProj`, `integral_pow_marginalMeasure`.
* Definition `\label{PKOPDEF}` (Section 2) -> `coordSigma`, `coordProjOp`.
* Definition `\label{KNHSDEF}` (Section 3) -> `MarginalSpace`, `marginalConstOne`, `coordEmbed`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Bounded multiplication operators on `L²` -/

section MulBoundedOp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Membership in `L²(μ)` of `w * f` when `w` is measurable and a.e. bounded by `C`. -/
theorem memLp_mul_of_ae_abs_le (w : α → ℝ) (C : ℝ) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) (f : Lp ℝ 2 μ) :
    MemLp (fun x ↦ w x * f x) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C)
    (hwm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hwb] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Multiplication by an essentially bounded measurable real function as a continuous linear
operator on `Lp ℝ 2 μ`. -/
def mulBoundedOp (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_ae_abs_le μ w C hwm hwb f).toLp (fun x ↦ w x * f x)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [(memLp_mul_of_ae_abs_le μ w C hwm hwb f).coeFn_toLp,
          (memLp_mul_of_ae_abs_le μ w C hwm hwb g).coeFn_toLp,
          (memLp_mul_of_ae_abs_le μ w C hwm hwb (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add
            ((memLp_mul_of_ae_abs_le μ w C hwm hwb f).toLp (fun x ↦ w x * f x))
            ((memLp_mul_of_ae_abs_le μ w C hwm hwb g).toLp (fun x ↦ w x * g x))] with
          x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢; rw [h3, h5, h1, h2, h4, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(memLp_mul_of_ae_abs_le μ w C hwm hwb f).coeFn_toLp,
          (memLp_mul_of_ae_abs_le μ w C hwm hwb (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c
            ((memLp_mul_of_ae_abs_le μ w C hwm hwb f).toLp (fun x ↦ w x * f x))] with
          x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h2, h4, h1, h3]; ring }
    C
    (fun f ↦ by
      have hcoe := (memLp_mul_of_ae_abs_le μ w C hwm hwb f).coeFn_toLp
      have he : eLpNorm (fun x ↦ w x * f x) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hwm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_ 2
        filter_upwards [hwb] with x hx
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoe]
      calc (eLpNorm (fun x ↦ w x * f x) 2 μ).toReal
          ≤ (ENNReal.ofReal C * eLpNorm f 2 μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) he
        _ = C * (eLpNorm f 2 μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

/-- Pointwise a.e. action of `mulBoundedOp`. -/
theorem coeFn_mulBoundedOp (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) (f : Lp ℝ 2 μ) :
    (mulBoundedOp μ w C hC hwm hwb f : α → ℝ) =ᵐ[μ] fun x ↦ w x * f x :=
  (memLp_mul_of_ae_abs_le μ w C hwm hwb f).coeFn_toLp

/-- `mulBoundedOp` is symmetric on `Lp ℝ 2 μ`. -/
theorem mulBoundedOp_isSymmetric (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) :
    (mulBoundedOp μ w C hC hwm hwb).toLinearMap.IsSymmetric := by
  intro f g; simp only [ContinuousLinearMap.coe_coe, L2.inner_def, Real.inner_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedOp μ w C hC hwm hwb f,
    coeFn_mulBoundedOp μ w C hC hwm hwb g] with x hxf hxg
  rw [hxf, hxg]; ring

/-- Inner product of `f` with `mulBoundedOp ... g` as an integral. -/
theorem inner_mulBoundedOp_eq_integral (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) (f g : Lp ℝ 2 μ) :
    ⟪f, mulBoundedOp μ w C hC hwm hwb g⟫_ℝ = ∫ x, w x * f x * g x ∂μ := by
  simp only [L2.inner_def, Real.inner_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedOp μ w C hC hwm hwb g] with x hxg
  rw [hxg]; ring

/-- Diagonal quadratic form of `mulBoundedOp` as an integral. -/
theorem inner_mulBoundedOp_self_eq_integral (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) (f : Lp ℝ 2 μ) :
    ⟪f, mulBoundedOp μ w C hC hwm hwb f⟫_ℝ = ∫ x, w x * f x ^ 2 ∂μ := by
  rw [inner_mulBoundedOp_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- `mulBoundedOp` is positive semidefinite when the multiplier is a.e. nonnegative. -/
theorem inner_mulBoundedOp_self_nonneg (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) (hw0 : 0 ≤ᵐ[μ] w) (f : Lp ℝ 2 μ) :
    0 ≤ ⟪f, mulBoundedOp μ w C hC hwm hwb f⟫_ℝ := by
  rw [inner_mulBoundedOp_self_eq_integral]
  exact integral_nonneg_of_ae (hw0.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))

/-- Operator norm bound for `mulBoundedOp`. -/
theorem norm_mulBoundedOp_le (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hwm : Measurable w)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ C) : ‖mulBoundedOp μ w C hC hwm hwb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end MulBoundedOp

/-! ### State space and uniform simplex measure -/

section StateSpace

/-- The energy simplex `S_{N,E}` of `N`-particle energy configurations with mean energy `E`. -/
def energySimplex (N : ℕ) (E : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {η | (∀ i, 0 ≤ η i) ∧ (1 / (N : ℝ)) * ∑ i, η i = E}

@[simp]
theorem mem_energySimplex_iff {N : ℕ} {E : ℝ} {η : EuclideanSpace ℝ (Fin N)} :
    η ∈ energySimplex N E ↔ (∀ i, 0 ≤ η i) ∧ (1 / (N : ℝ)) * ∑ i, η i = E := Iff.rfl

/-- Total energy of a configuration in `energySimplex N E` when `1 ≤ N`. -/
theorem sum_of_mem_energySimplex {N : ℕ} (hN : 1 ≤ N) {E : ℝ} {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N E) : ∑ i, η i = (N : ℝ) * E := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := hη.2; rw [one_div, inv_mul_eq_iff_eq_mul₀ hN0] at h; exact h

/-- Each coordinate of a point in `energySimplex N E` is bounded above by `N * E`. -/
theorem coord_le_of_mem_energySimplex {N : ℕ} {E : ℝ} {η : EuclideanSpace ℝ (Fin N)}
    (hη : η ∈ energySimplex N E) (i : Fin N) : η i ≤ (N : ℝ) * E :=
  (Finset.single_le_sum (fun j _ ↦ hη.1 j) (Finset.mem_univ i)).trans_eq
    (sum_of_mem_energySimplex (Fin.pos i) hη)

/-- `energySimplex N E` is closed, hence measurable. -/
theorem measurableSet_energySimplex (N : ℕ) (E : ℝ) : MeasurableSet (energySimplex N E) := by
  have h1 : IsClosed {η : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ η i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have h2 : IsClosed {η : EuclideanSpace ℝ (Fin N) | (1 / (N : ℝ)) * ∑ i, η i = E} :=
    isClosed_eq (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ PiLp.continuous_apply 2 _ i)) continuous_const
  exact (h1.inter h2).measurableSet

/-- The uniform probability measure `σ_{N,E}` on `energySimplex N E`, defined as the
rescaled symmetric flat Dirichlet distribution. -/
def uniformSimplexMeasure (N : ℕ) (E : ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))).map (fun x ↦ ((N : ℝ) * E) • x)

/-- Definition unfolding lemma for `uniformSimplexMeasure`. -/
theorem uniformSimplexMeasure_def (N : ℕ) (E : ℝ) :
    uniformSimplexMeasure N E =
      (dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))).map (fun x ↦ ((N : ℝ) * E) • x) := by
  rw [uniformSimplexMeasure]

/-- `uniformSimplexMeasure N E` is always a finite measure. -/
instance isFiniteMeasure_uniformSimplexMeasure (N : ℕ) (E : ℝ) :
    IsFiniteMeasure (uniformSimplexMeasure N E) := by
  rw [uniformSimplexMeasure]
  by_cases hN : Nonempty (Fin N)
  · have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))) :=
      isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
    infer_instance
  · rw [dirichletMeasure_eq_zero_of_invalid (fun h ↦ hN h.1), Measure.map_zero]; infer_instance

/-- For `1 ≤ N`, `uniformSimplexMeasure N E` is a probability measure. -/
theorem isProbabilityMeasure_uniformSimplexMeasure {N : ℕ} (hN : 1 ≤ N) (E : ℝ) :
    IsProbabilityMeasure (uniformSimplexMeasure N E) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin N ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
  rw [uniformSimplexMeasure]; infer_instance

/-- Every coordinate is a.e. strictly positive under `uniformSimplexMeasure N E` for `1 ≤ N`
and `0 < E`. -/
theorem ae_pos_uniformSimplexMeasure {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    ∀ᵐ η ∂uniformSimplexMeasure N E, ∀ i, 0 < η i := by
  rw [uniformSimplexMeasure, ae_map_iff (continuous_const_smul ((N : ℝ) * E)).aemeasurable
      EuclideanSpace.measurableSet_setOf_forall_pos]
  filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin N ↦ (1 : ℝ))] with x hx i
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hN) hE) (hx i)

/-- `uniformSimplexMeasure N E` is concentrated on `energySimplex N E` for `1 ≤ N` and
`0 < E`. -/
theorem ae_mem_energySimplex_uniformSimplexMeasure {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    ∀ᵐ η ∂uniformSimplexMeasure N E, η ∈ energySimplex N E := by
  rw [uniformSimplexMeasure]
  refine (ae_map_iff (p := (· ∈ energySimplex N E))
    (continuous_const_smul ((N : ℝ) * E)).aemeasurable (measurableSet_energySimplex N E)).mpr ?_
  filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin N ↦ (1 : ℝ)),
    ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin N ↦ (1 : ℝ))] with x hx hsum
  have hNE : 0 < (N : ℝ) * E := mul_pos (Nat.cast_pos.mpr hN) hE
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun i ↦ mul_nonneg hNE.le (hx i).le, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]; field_simp

/-- Every coordinate is a.e. bounded by `N * E` under `uniformSimplexMeasure N E` for `1 ≤ N`
and `0 < E`. -/
theorem ae_coord_le_uniformSimplexMeasure {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    ∀ᵐ η ∂uniformSimplexMeasure N E, ∀ i, η i ≤ (N : ℝ) * E :=
  (ae_mem_energySimplex_uniformSimplexMeasure hN hE).mono fun _ hη i ↦
    coord_le_of_mem_energySimplex hη i

/-- Scaling a configuration by `E' / E` pushes `uniformSimplexMeasure N E` forward to
`uniformSimplexMeasure N E'`. -/
theorem uniformSimplexMeasure_scale {N : ℕ} {E E' : ℝ} (hE : 0 < E) :
    (uniformSimplexMeasure N E).map (fun η ↦ (E' / E) • η) = uniformSimplexMeasure N E' := by
  rw [uniformSimplexMeasure, uniformSimplexMeasure,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  congr 1; funext x; rw [Function.comp_apply, smul_smul]; congr 1; field_simp [hE.ne']

/-- Scaling by `E' / E` is measure preserving from `uniformSimplexMeasure N E` to
`uniformSimplexMeasure N E'`. -/
theorem measurePreserving_scale (N : ℕ) {E E' : ℝ} (hE : 0 < E) :
    MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ (E' / E) • η)
      (uniformSimplexMeasure N E) (uniformSimplexMeasure N E') :=
  ⟨(continuous_const_smul _).measurable, uniformSimplexMeasure_scale hE⟩

/-- `uniformSimplexMeasure N E` is invariant under coordinate permutations. -/
theorem uniformSimplexMeasure_perm {N : ℕ} (E : ℝ) (e : Equiv.Perm (Fin N)) :
    (uniformSimplexMeasure N E).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      uniformSimplexMeasure N E := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [uniformSimplexMeasure,
    Measure.map_map L.continuous.measurable (continuous_const_smul _).measurable]
  have hcomm : (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) ∘
      (fun x ↦ ((N : ℝ) * E) • x) = (fun x ↦ ((N : ℝ) * E) • x) ∘ L := by
    funext x; exact map_smul L ((N : ℝ) * E) x
  rw [hcomm, ← Measure.map_map (continuous_const_smul _).measurable L.continuous.measurable,
    map_reindex_dirichletMeasure (e := e)]; rfl

end StateSpace

/-! ### Hilbert space `L²(σ_{N,E})`, constant `1`, and energy scaling -/

section HilbertSpace

/-- The Hilbert space `H_{N,E} = L²(S_{N,E}, σ_{N,E})`. -/
abbrev EnergySpace (N : ℕ) (E : ℝ) := MeasureTheory.Lp ℝ 2 (uniformSimplexMeasure N E)

/-- The constant function `1` in `EnergySpace N E`. -/
def constOne (N : ℕ) (E : ℝ) : EnergySpace N E := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)

/-- Pointwise a.e. value of `constOne`. -/
theorem coeFn_constOne (N : ℕ) (E : ℝ) :
    (constOne N E : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N E] fun _ ↦ 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- `constOne` has unit norm when `1 ≤ N`. -/
theorem norm_constOne {N : ℕ} (hN : 1 ≤ N) (E : ℝ) : ‖constOne N E‖ = 1 := by
  have _ := isProbabilityMeasure_uniformSimplexMeasure hN E
  have hsq : ‖constOne N E‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ η, ⟪(constOne N E) η, (constOne N E) η⟫_ℝ ∂uniformSimplexMeasure N E
        = ∫ _η, (1 : ℝ) ∂uniformSimplexMeasure N E := by
          refine integral_congr_ae ((coeFn_constOne N E).mono fun _ hη ↦ ?_)
          dsimp only; rw [hη, real_inner_self_eq_norm_sq]; norm_num
      _ = 1 := by simp
  nlinarith [norm_nonneg (constOne N E)]

/-- Inner product with `constOne` is integration against `uniformSimplexMeasure N E`. -/
theorem inner_constOne_eq_integral {N : ℕ} (E : ℝ) (f : EnergySpace N E) :
    ⟪f, constOne N E⟫_ℝ = ∫ η, f η ∂uniformSimplexMeasure N E := by
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_constOne N E).mono fun _ hη ↦ by
    dsimp only; rw [hη, Real.inner_apply, mul_one])

/-- Squared `L²` norm as integral of pointwise square. -/
theorem norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- The unitary energy-scaling operator `U : EnergySpace N E' →ₗᵢ[ℝ] EnergySpace N E` defined by
`(U f)(η) = f((E' / E) • η)`. -/
def scaleOp (N : ℕ) {E E' : ℝ} (hE : 0 < E) :
    EnergySpace N E' →ₗᵢ[ℝ] EnergySpace N E :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun η ↦ (E' / E) • η) (measurePreserving_scale N hE)

/-- Pointwise a.e. action of `scaleOp`. -/
theorem coeFn_scaleOp (N : ℕ) {E E' : ℝ} (hE : 0 < E) (f : EnergySpace N E') :
    (scaleOp N hE f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N E]
      fun η ↦ f ((E' / E) • η) :=
  Lp.coeFn_compMeasurePreserving _ (measurePreserving_scale N hE)

/-- `scaleOp` maps `constOne N E'` to `constOne N E`. -/
@[simp]
theorem scaleOp_constOne (N : ℕ) {E E' : ℝ} (hE : 0 < E) :
    scaleOp N hE (constOne N E') = constOne N E := by
  ext1
  have h1 : (fun η ↦ (constOne N E') ((E' / E) • η)) =ᵐ[uniformSimplexMeasure N E] fun _ ↦ 1 :=
    (measurePreserving_scale N hE).quasiMeasurePreserving.ae (coeFn_constOne N E')
  exact (coeFn_scaleOp N hE (constOne N E')).trans (h1.trans (coeFn_constOne N E).symm)

/-- Composing `scaleOp` forward and backward recovers the identity. -/
theorem scaleOp_symm_apply (N : ℕ) {E E' : ℝ} (hE : 0 < E) (hE' : 0 < E')
    (f : EnergySpace N E) : scaleOp N hE (scaleOp N hE' f) = f := by
  ext1
  have h1 : (fun η ↦ (scaleOp N hE' f) ((E' / E) • η)) =ᵐ[uniformSimplexMeasure N E]
      fun η ↦ f ((E / E') • (E' / E) • η) :=
    (measurePreserving_scale N hE).quasiMeasurePreserving.ae (coeFn_scaleOp N hE' f)
  refine (coeFn_scaleOp N hE _).trans (h1.trans ?_)
  filter_upwards with η; rw [smul_smul, div_mul_div_cancel₀ hE'.ne', div_self hE.ne', one_smul]

end HilbertSpace

/-! ### Single-coordinate marginal measure `ν_N`, space `K_N`, and coordinate projections `P_k` -/

section Marginal

/-- The one-coordinate marginal distribution `ν_N` on `[0, N]`, defined for `2 ≤ N` as the
pushforward of `betaMeasure 1 (N - 1)` by scaling by `N` (and `0` for `N < 2`). -/
def marginalMeasure (N : ℕ) : Measure ℝ :=
  if 2 ≤ N then (betaMeasure 1 ((N : ℝ) - 1)).map (fun x ↦ (N : ℝ) * x) else 0

/-- Unfolding lemma for `marginalMeasure` when `2 ≤ N`. -/
theorem marginalMeasure_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    marginalMeasure N = (betaMeasure 1 ((N : ℝ) - 1)).map (fun x ↦ (N : ℝ) * x) := by
  simp [marginalMeasure, hN]

/-- `marginalMeasure N` is always a finite measure. -/
instance isFiniteMeasure_marginalMeasure (N : ℕ) : IsFiniteMeasure (marginalMeasure N) := by
  by_cases hN : 2 ≤ N
  · rw [marginalMeasure_of_two_le hN]
    have hβ : 0 < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
    have _ : IsProbabilityMeasure (betaMeasure 1 ((N : ℝ) - 1)) :=
      isProbabilityMeasureBeta one_pos hβ
    infer_instance
  · rw [marginalMeasure, ite_eq_right hN]; infer_instance

/-- For `2 ≤ N`, `marginalMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_marginalMeasure {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (marginalMeasure N) := by
  have hβ : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have _ : IsProbabilityMeasure (betaMeasure 1 ((N : ℝ) - 1)) :=
    isProbabilityMeasureBeta one_pos hβ
  rw [marginalMeasure_of_two_le hN]; infer_instance

/-- `marginalMeasure N` is concentrated on `(0, N)` for `2 ≤ N`. -/
theorem ae_mem_Ioo_marginalMeasure {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ η ∂marginalMeasure N, η ∈ Set.Ioo (0 : ℝ) N := by
  rw [marginalMeasure_of_two_le hN]
  refine (ae_map_iff (p := fun η ↦ η ∈ Set.Ioo (0 : ℝ) N)
    (continuous_const_mul (N : ℝ)).aemeasurable measurableSet_Ioo).mpr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure 1 ((N : ℝ) - 1)] with x hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact ⟨mul_pos hNpos hx.1, by nlinarith [hx.2]⟩

/-- `marginalMeasure N` is concentrated on `[0, N]` for `2 ≤ N`. -/
theorem ae_mem_Icc_marginalMeasure {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ η ∂marginalMeasure N, η ∈ Set.Icc (0 : ℝ) N :=
  (ae_mem_Ioo_marginalMeasure hN).mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- Exact `n`-th moment of `marginalMeasure N` as a finite product:
`∫ η, η ^ n ∂ν_N = N ^ n * ∏ i ∈ range n, (1 + i) / (N + i)`. -/
theorem integral_pow_marginalMeasure_eq_prod {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∫ η, η ^ n ∂marginalMeasure N =
      (N : ℝ) ^ n * ∏ i ∈ Finset.range n, (1 + (i : ℝ)) / ((N : ℝ) + (i : ℝ)) := by
  have hβ : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  rw [marginalMeasure_of_two_le hN,
    integral_map (continuous_const_mul (N : ℝ)).aemeasurable (by fun_prop)]
  have hpow : (fun x : ℝ ↦ ((N : ℝ) * x) ^ n) = fun x ↦ (N : ℝ) ^ n * x ^ n := by
    funext x; rw [mul_pow]
  rw [hpow, integral_const_mul, integral_pow_betaMeasure_eq_prod one_pos hβ n]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; ring

/-- Every raw moment of `marginalMeasure N` is bounded above by the corresponding exponential
moment `n!`. -/
theorem integral_pow_marginalMeasure_le_factorial {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∫ η, η ^ n ∂marginalMeasure N ≤ (n.factorial : ℝ) := by
  have hfac : ∀ m : ℕ, (m.factorial : ℝ) = ∏ i ∈ Finset.range m, (1 + (i : ℝ)) := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih, Nat.cast_add,
        Nat.cast_one, add_comm (k : ℝ) 1, mul_comm]
  rw [integral_pow_marginalMeasure_eq_prod hN n, hfac n]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hprod_eq : (N : ℝ) ^ n * ∏ i ∈ Finset.range n, (1 + (i : ℝ)) / ((N : ℝ) + (i : ℝ)) =
      ∏ i ∈ Finset.range n, ((1 + (i : ℝ)) * ((N : ℝ) / ((N : ℝ) + (i : ℝ)))) := by
    have hpow : (N : ℝ) ^ n = ∏ _i ∈ Finset.range n, (N : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
  rw [hprod_eq]
  refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
  have hle1 : (N : ℝ) / ((N : ℝ) + (i : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- Any power `η ↦ η ^ n` is in `Lp` for all `p` with respect to `marginalMeasure N`. -/
theorem memLp_pow_marginalMeasure {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (fun η : ℝ ↦ η ^ n) p (marginalMeasure N) := by
  refine MemLp.of_bound (by fun_prop) ((N : ℝ) ^ n) ?_
  filter_upwards [ae_mem_Icc_marginalMeasure hN] with η hη
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hη.1 n)]
  exact pow_le_pow_left₀ hη.1 hη.2 n

/-- The Hilbert space `K_N = L²([0, N], ν_N)` (Definition `\label{KNHSDEF}`). -/
abbrev MarginalSpace (N : ℕ) := MeasureTheory.Lp ℝ 2 (marginalMeasure N)

/-- The constant `1` function in `MarginalSpace N`. -/
def marginalConstOne (N : ℕ) : MarginalSpace N := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)

/-- Pointwise a.e. value of `marginalConstOne`. -/
theorem coeFn_marginalConstOne (N : ℕ) :
    (marginalConstOne N : ℝ → ℝ) =ᵐ[marginalMeasure N] fun _ ↦ 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- `marginalConstOne N` has unit norm for `2 ≤ N`. -/
theorem norm_marginalConstOne {N : ℕ} (hN : 2 ≤ N) : ‖marginalConstOne N‖ = 1 := by
  have _ := isProbabilityMeasure_marginalMeasure hN
  have hsq : ‖marginalConstOne N‖ ^ 2 = 1 := by
    rw [norm_sq_eq_integral_sq]
    calc ∫ η, (marginalConstOne N) η ^ 2 ∂marginalMeasure N
        = ∫ _η, (1 : ℝ) ∂marginalMeasure N :=
          integral_congr_ae ((coeFn_marginalConstOne N).mono fun _ h ↦ by simp [h])
      _ = 1 := by simp
  nlinarith [norm_nonneg (marginalConstOne N)]

/-- Inner product with `marginalConstOne N` is integration against `marginalMeasure N`. -/
theorem inner_marginalConstOne_eq_integral (N : ℕ) (φ : MarginalSpace N) :
    ⟪φ, marginalConstOne N⟫_ℝ = ∫ η, φ η ∂marginalMeasure N := by
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_marginalConstOne N).mono fun _ hη ↦ by
    dsimp only; rw [hη, Real.inner_apply, mul_one])

/-- Coordinate projection `η ↦ η k` pushes `uniformSimplexMeasure N 1` forward to
`marginalMeasure N` for `2 ≤ N`. -/
theorem map_coordProj_uniformSimplexMeasure {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (uniformSimplexMeasure N 1).map (fun η : EuclideanSpace ℝ (Fin N) ↦ η k) =
      marginalMeasure N := by
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hcomp : (fun η : EuclideanSpace ℝ (Fin N) ↦ η k) ∘
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ((N : ℝ) * 1) • x) =
      (fun t : ℝ ↦ (N : ℝ) * t) ∘ (fun x : EuclideanSpace ℝ (Fin N) ↦ x k) := by
    funext x; simp
  rw [uniformSimplexMeasure,
    Measure.map_map (PiLp.continuous_apply 2 _ k).measurable (continuous_const_smul _).measurable,
    hcomp, ← Measure.map_map (continuous_const_mul _).measurable
      (PiLp.continuous_apply 2 _ k).measurable,
    map_eval_dirichletMeasure (fun _ ↦ one_pos) k]
  have hsum : ∑ j : Fin N with j ≠ k, (1 : ℝ) = (N : ℝ) - 1 := by
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ j ≠ k) = Finset.univ.erase k := by
      ext j; simp [Finset.mem_erase]
    rw [Finset.sum_const, hfilt, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsum, marginalMeasure_of_two_le hN]

/-- Coordinate projection `η ↦ η k` is measure preserving from `uniformSimplexMeasure N 1`
to `marginalMeasure N`. -/
theorem measurePreserving_coordProj {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ η k)
      (uniformSimplexMeasure N 1) (marginalMeasure N) :=
  ⟨(PiLp.continuous_apply 2 _ k).measurable, map_coordProj_uniformSimplexMeasure hN k⟩

/-- Isometric embedding `ι_k : K_N →ₗᵢ[ℝ] H_N` sending `φ` to `η ↦ φ (η k)`. -/
def coordEmbed (N : ℕ) (hN : 2 ≤ N) (k : Fin N) :
    MarginalSpace N →ₗᵢ[ℝ] EnergySpace N 1 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun η : EuclideanSpace ℝ (Fin N) ↦ η k)
    (measurePreserving_coordProj hN k)

/-- Pointwise a.e. action of `coordEmbed`. -/
theorem coeFn_coordEmbed (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (φ : MarginalSpace N) :
    (coordEmbed N hN k φ : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N 1]
      fun η ↦ φ (η k) :=
  Lp.coeFn_compMeasurePreserving _ (measurePreserving_coordProj hN k)

/-- `coordEmbed` maps `marginalConstOne N` to `constOne N 1`. -/
@[simp]
theorem coordEmbed_constOne (N : ℕ) (hN : 2 ≤ N) (k : Fin N) :
    coordEmbed N hN k (marginalConstOne N) = constOne N 1 := by
  ext1
  have h1 : (fun η : EuclideanSpace ℝ (Fin N) ↦ (marginalConstOne N) (η k))
      =ᵐ[uniformSimplexMeasure N 1] fun _ ↦ 1 :=
    (measurePreserving_coordProj hN k).quasiMeasurePreserving.ae (coeFn_marginalConstOne N)
  exact (coeFn_coordEmbed N hN k (marginalConstOne N)).trans (h1.trans (coeFn_constOne N 1).symm)

/-- The σ-algebra generated by the single coordinate `η k`. -/
@[instance_reducible]
def coordSigma (N : ℕ) (k : Fin N) : MeasurableSpace (EuclideanSpace ℝ (Fin N)) :=
  MeasurableSpace.comap (fun η : EuclideanSpace ℝ (Fin N) ↦ η k) inferInstance

/-- Unfolding lemma for `coordSigma`. -/
theorem coordSigma_def (N : ℕ) (k : Fin N) :
    coordSigma N k =
      MeasurableSpace.comap (fun η : EuclideanSpace ℝ (Fin N) ↦ η k) inferInstance := by
  rw [coordSigma]

/-- `coordSigma N k` is a sub-σ-algebra of the Borel σ-algebra on `EuclideanSpace ℝ (Fin N)`. -/
theorem coordSigma_le (N : ℕ) (k : Fin N) :
    coordSigma N k ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin N))) :=
  Measurable.comap_le (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).measurable

/-- The orthogonal projection `P_k` onto the subspace of functions depending only on `η_k`
(Definition `\label{PKOPDEF}`). -/
def coordProjOp (N : ℕ) (k : Fin N) : EnergySpace N 1 →L[ℝ] EnergySpace N 1 :=
  (lpMeas ℝ ℝ (coordSigma N k) 2 (uniformSimplexMeasure N 1)).subtypeL.comp
    (condExpL2 ℝ ℝ (coordSigma_le N k))

/-- `coordProjOp N k f` agrees a.e. with conditional expectation given `coordSigma N k`. -/
theorem coeFn_coordProjOp_ae_eq_condExp (N : ℕ) (k : Fin N) (f : EnergySpace N 1) :
    (coordProjOp N k f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[uniformSimplexMeasure N 1]
      (uniformSimplexMeasure N 1)[(f : EuclideanSpace ℝ (Fin N) → ℝ) | coordSigma N k] := by
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (coordSigma_le N k)
  simpa [coordProjOp, Lp.toLp_coeFn] using h

/-- `coordProjOp N k` fixes any `coordSigma N k`-a.e.-strongly-measurable `L²` function. -/
theorem coordProjOp_eq_self_of_aestronglyMeasurable (N : ℕ) (k : Fin N) {f : EnergySpace N 1}
    (hf : AEStronglyMeasurable[coordSigma N k] (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (uniformSimplexMeasure N 1)) :
    coordProjOp N k f = f := by
  ext1
  exact (coeFn_coordProjOp_ae_eq_condExp N k f).trans
    (condExp_of_aestronglyMeasurable' (coordSigma_le N k) hf
      ((Lp.memLp f).integrable one_le_two))

/-- `coordProjOp N k` is symmetric. -/
theorem coordProjOp_symm (N : ℕ) (k : Fin N) (f g : EnergySpace N 1) :
    ⟪coordProjOp N k f, g⟫_ℝ = ⟪f, coordProjOp N k g⟫_ℝ := by
  simpa only [coordProjOp, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype] using
    (inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) (coordSigma_le N k) (f := f) (g := g))

/-- `coordProjOp N k` is symmetric as a linear map. -/
theorem coordProjOp_isSymmetric (N : ℕ) (k : Fin N) :
    (coordProjOp N k).toLinearMap.IsSymmetric :=
  coordProjOp_symm N k

/-- `coordProjOp N k` is idempotent. -/
theorem coordProjOp_idem (N : ℕ) (k : Fin N) (f : EnergySpace N 1) :
    coordProjOp N k (coordProjOp N k f) = coordProjOp N k f :=
  coordProjOp_eq_self_of_aestronglyMeasurable N k
    (aestronglyMeasurable_condExpL2 (coordSigma_le N k) f)

/-- `coordProjOp N k` fixes `constOne N 1`. -/
@[simp]
theorem coordProjOp_constOne (N : ℕ) (k : Fin N) :
    coordProjOp N k (constOne N 1) = constOne N 1 :=
  coordProjOp_eq_self_of_aestronglyMeasurable N k
    ⟨fun _ ↦ 1, @stronglyMeasurable_const _ _ (coordSigma N k) _ _, coeFn_constOne N 1⟩

/-- `coordProjOp N k` fixes every embedded one-coordinate function `coordEmbed N hN k φ`. -/
@[simp]
theorem coordProjOp_coordEmbed (N : ℕ) (hN : 2 ≤ N) (k : Fin N) (φ : MarginalSpace N) :
    coordProjOp N k (coordEmbed N hN k φ) = coordEmbed N hN k φ := by
  refine coordProjOp_eq_self_of_aestronglyMeasurable N k ?_
  exact ⟨fun η ↦ φ (η k),
    (Lp.stronglyMeasurable φ).comp_measurable (measurable_iff_comap_le.mpr le_rfl),
    coeFn_coordEmbed N hN k φ⟩

/-- `coordProjOp N k` commutes with bounded multiplication by any measurable function of `η k`. -/
theorem mulBoundedOp_coord_comm_coordProjOp (N : ℕ) (k : Fin N) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u) (hub : ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C) :
    (mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
        (hum.comp (PiLp.continuous_apply 2 _ k).measurable) hub).comp (coordProjOp N k) =
      (coordProjOp N k).comp
        (mulBoundedOp (uniformSimplexMeasure N 1) (fun η ↦ u (η k)) C hC
          (hum.comp (PiLp.continuous_apply 2 _ k).measurable) hub) := by
  let μ := uniformSimplexMeasure N 1
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ u (η k)
  have hwm : Measurable w := hum.comp (PiLp.continuous_apply 2 _ k).measurable
  have hw_aesm : AEStronglyMeasurable[coordSigma N k] w μ :=
    (hum.stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le (f := fun η : EuclideanSpace ℝ (Fin N) ↦ η k).mpr
        le_rfl)).aestronglyMeasurable
  ext1 f; ext1
  have h1 := coeFn_mulBoundedOp μ w C hC hwm hub (coordProjOp N k f)
  have h2 := coeFn_coordProjOp_ae_eq_condExp N k f
  have h3 := coeFn_coordProjOp_ae_eq_condExp N k (mulBoundedOp μ w C hC hwm hub f)
  have h4 : μ[(mulBoundedOp μ w C hC hwm hub f : _ → ℝ) | coordSigma N k] =ᵐ[μ]
      μ[fun η ↦ w η * f η | coordSigma N k] :=
    condExp_congr_ae (coeFn_mulBoundedOp μ w C hC hwm hub f)
  have h5 : μ[fun η ↦ w η * f η | coordSigma N k] =ᵐ[μ]
      fun η ↦ w η * μ[(f : _ → ℝ) | coordSigma N k] η :=
    condExp_mul_of_aestronglyMeasurable_left hw_aesm
      (((Lp.memLp (mulBoundedOp μ w C hC hwm hub f)).integrable one_le_two).congr
        (coeFn_mulBoundedOp μ w C hC hwm hub f))
      ((Lp.memLp f).integrable one_le_two)
  refine h1.trans ?_
  filter_upwards [h2, h3, h4, h5] with η hη2 hη3 hη4 hη5
  simp only [ContinuousLinearMap.comp_apply]; rw [hη2, ← hη5, ← hη4, ← hη3]

/-- Orthogonality of `f - P_k f` and `P_k g`. -/
theorem inner_sub_coordProjOp_eq (N : ℕ) (k : Fin N) (f g : EnergySpace N 1) :
    ⟪f, g - coordProjOp N k g⟫_ℝ = ⟪f - coordProjOp N k f, g - coordProjOp N k g⟫_ℝ := by
  have horth : ⟪coordProjOp N k f, g - coordProjOp N k g⟫_ℝ = 0 := by
    rw [inner_sub_right, coordProjOp_symm N k f (coordProjOp N k g), coordProjOp_idem,
      ← coordProjOp_symm, sub_self]
  calc ⟪f, g - coordProjOp N k g⟫_ℝ
      = ⟪(f - coordProjOp N k f) + coordProjOp N k f, g - coordProjOp N k g⟫_ℝ := by simp
    _ = ⟪f - coordProjOp N k f, g - coordProjOp N k g⟫_ℝ := by rw [inner_add_left, horth, add_zero]

/-- Weighted projection quadratic identity:
`∫ u(η_k) (f - P_k f)^2 = ∫ u(η_k) f^2 - ∫ u(η_k) (P_k f)^2`. -/
theorem integral_mul_sub_coordProjOp_sq (N : ℕ) (k : Fin N) (u : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hum : Measurable u) (hub : ∀ᵐ η ∂uniformSimplexMeasure N 1, |u (η k)| ≤ C)
    (f : EnergySpace N 1) :
    ∫ η, u (η k) * (f η - (coordProjOp N k f) η) ^ 2 ∂uniformSimplexMeasure N 1 =
      ∫ η, u (η k) * f η ^ 2 ∂uniformSimplexMeasure N 1 -
        ∫ η, u (η k) * (coordProjOp N k f) η ^ 2 ∂uniformSimplexMeasure N 1 := by
  let μ := uniformSimplexMeasure N 1
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ u (η k)
  have hwm : Measurable w := hum.comp (PiLp.continuous_apply 2 _ k).measurable
  let M := mulBoundedOp μ w C hC hwm hub
  let P := coordProjOp N k
  have hcomm : ∀ g : EnergySpace N 1, M (P g) = P (M g) := fun g ↦
    DFunLike.congr_fun (mulBoundedOp_coord_comm_coordProjOp N k u C hC hum hub) g
  have h1 : ⟪f - P f, M (f - P f)⟫_ℝ = ∫ η, w η * (f η - (P f) η) ^ 2 ∂μ := by
    rw [inner_mulBoundedOp_self_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (P f)] with η hη
    rw [hη, Pi.sub_apply]
  have h2 : ⟪f, M f⟫_ℝ = ∫ η, w η * f η ^ 2 ∂μ :=
    inner_mulBoundedOp_self_eq_integral μ w C hC hwm hub f
  have h3 : ⟪P f, M (P f)⟫_ℝ = ∫ η, w η * (P f) η ^ 2 ∂μ :=
    inner_mulBoundedOp_self_eq_integral μ w C hC hwm hub (P f)
  have h4 : ⟪P f, M (f - P f)⟫_ℝ = 0 := by
    have hPf : P (M (f - P f)) = 0 := by
      rw [← hcomm (f - P f), map_sub, coordProjOp_idem, sub_self, map_zero]
    rw [coordProjOp_symm, hPf, inner_zero_right]
  have h5 : ⟪f, M (P f)⟫_ℝ = ⟪P f, M (P f)⟫_ℝ := by
    have hMP : M (P f) = P (M (P f)) := by
      rw [← hcomm (P f), coordProjOp_idem]
    rw [hMP, ← coordProjOp_symm, ← hMP]
  have hsub : ⟪f - P f, M (f - P f)⟫_ℝ = ⟪f, M f⟫_ℝ - ⟪P f, M (P f)⟫_ℝ := by
    have hsplit : ⟪f - P f, M (f - P f)⟫_ℝ = ⟪f, M (f - P f)⟫_ℝ - ⟪P f, M (f - P f)⟫_ℝ :=
      inner_sub_left _ _ _
    rw [hsplit, h4, sub_zero, map_sub, inner_sub_right, h5]
  rw [← h1, ← h2, ← h3, hsub]

end Marginal

end Papers.arxiv_2504_13533
