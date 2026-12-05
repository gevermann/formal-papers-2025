module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2503_06811.SpatialSobolev

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parabolic Sobolev Space `W^{1,(4,2)}(ℝ × [0, T])`

This module formalizes the anisotropic parabolic Sobolev Banach space
`W^{1,(4,2)}(ℝ × [0, T])` used in Efendiev and Vougalter (`arXiv:2503.06811`, Section 1):

* `spaceTimeMeasure`: the space-time product measure `dx ⊗ dt` on `ℝ × (0, T]`.
* `ParabolicW142`: structure of `L²(ℝ × (0, T])` functions possessing fourth-order spatial weak
  derivative `∂_x^4 u ∈ L²` and first-order temporal weak derivative `∂_t u ∈ L²`.
* `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup` (with the exact norm
  `√(‖∂_t u‖_{L²}² + ‖∂_x^4 u‖_{L²}² + ‖u‖_{L²}²)`), `NormedSpace ℝ`, and `CompleteSpace`
  instances via isometric embedding as a closed subspace of `WithLp 2 (L² × WithLp 2 (L² × L²))`.
* `parabolicW142OfSlice` and space-time Fubini `L²` norm identities.

## Main declarations

* `Papers.«arxiv-2503.06811».spaceTimeMeasure`, `Papers.«arxiv-2503.06811».ParabolicW142`
* `Papers.«arxiv-2503.06811».ParabolicW142.norm_def`,
  `Papers.«arxiv-2503.06811».ParabolicW142.instCompleteSpace`
* `Papers.«arxiv-2503.06811».parabolicW142OfSlice`

## Source correspondence

* `main.tex` (Section 1, lines 263–294):
  * `\label{142}`: `spaceTimeMeasure`, `ParabolicW142`, `parabolicW142OfSlice`
  * `\label{142n}`: `ParabolicW142.norm_def`, `ParabolicW142.norm_sq_eq`,
    `ParabolicW142.instCompleteSpace`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_06811

/-! ### Parabolic Sobolev space `W^{1,(4,2)}(ℝ × [0, T])` -/

/-- The space-time product measure `dx ⊗ dt` on `ℝ × (0, T]`. -/
def spaceTimeMeasure (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T))

/-- Definitional unfolding of `spaceTimeMeasure T`. -/
theorem spaceTimeMeasure_def (T : ℝ) :
    spaceTimeMeasure T =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  unfold spaceTimeMeasure; rfl

private instance instSigmaFiniteRestrictIoc (T : ℝ) :
    SigmaFinite ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  infer_instance

private instance instSigmaFiniteSpaceTimeMeasure (T : ℝ) :
    SigmaFinite (spaceTimeMeasure T) := by
  unfold spaceTimeMeasure
  infer_instance

/-- The anisotropic parabolic Sobolev space `W^{1,(4,2)}(ℝ × [0, T])`, consisting of
real-valued functions `u ∈ L²(ℝ × (0, T])` possessing fourth-order spatial weak derivative
`∂_x^4 u ∈ L²(ℝ × (0, T])` and first-order temporal weak derivative
`∂_t u ∈ L²(ℝ × (0, T])`. -/
@[ext]
structure ParabolicW142 (T : ℝ) where
  /-- The `L²(ℝ × (0, T])` value component. -/
  val : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)
  /-- The fourth-order spatial weak derivative `∂_x^4 u ∈ L²(ℝ × (0, T])`. -/
  dx4 : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)
  /-- The first-order temporal weak derivative `∂_t u ∈ L²(ℝ × (0, T])`. -/
  dt : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)
  /-- Distributional fourth-order spatial weak derivative identity against smooth compactly
  supported test functions in `ℝ × (0, T)`. -/
  hasWeakDx4 : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
    ∫ z, val z * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 ∂spaceTimeMeasure T =
      ∫ z, dx4 z * φ z ∂spaceTimeMeasure T
  /-- Distributional first-order temporal weak derivative identity against smooth compactly
  supported test functions in `ℝ × (0, T)`. -/
  hasWeakDt : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
    ∫ z, val z * deriv (fun t ↦ φ (z.1, t)) z.2 ∂spaceTimeMeasure T =
      -∫ z, dt z * φ z ∂spaceTimeMeasure T

private lemma memLp_spaceTimeMeasure_of_continuous_hasCompactSupport (T : ℝ)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) :
    MemLp g 2 (spaceTimeMeasure T) := by
  let K : Set (ℝ × ℝ) := tsupport g
  have hK_comp : IsCompact K := hsupp.isCompact
  have hle : spaceTimeMeasure T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [spaceTimeMeasure, Measure.volume_eq_prod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hfin : Fact (spaceTimeMeasure T K < ⊤) :=
    ⟨lt_of_le_of_lt (hle K) hK_comp.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hg
  have hmemK : MemLp g 2 ((spaceTimeMeasure T).restrict K) :=
    MemLp.of_bound hg.aestronglyMeasurable.restrict C (.of_forall fun z ↦ hC z)
  have hind : K.indicator g = g := Set.indicator_eq_self.mpr fun z hz ↦ by
    by_contra hzK
    exact hz (image_eq_zero_of_notMem_tsupport hzK)
  rw [← hind]
  exact (memLp_indicator_iff_restrict hK_comp.isClosed.measurableSet.nullMeasurableSet).mpr hmemK

private lemma iteratedDeriv_x_eq_iteratedFDeriv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun s ↦ φ (s, t)) x =
      iteratedFDeriv ℝ n φ (x, t) (fun _ ↦ (1, 0)) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) =
          fun s ↦ iteratedFDeriv ℝ n φ (s, t) (fun _ ↦ (1, 0)) :=
        funext fun s ↦ ih s
      change deriv (fun s ↦ iteratedDeriv n (fun u ↦ φ (u, t)) s) x = _
      rw [hfun]
      let m : Fin n → ℝ × ℝ := fun _ ↦ (1, 0)
      have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n φ) (x, t) :=
        hφ.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n) (x, t)
      have hdiff2 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hdiff3 : HasFDerivAt
          (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ ↦ A m)
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ m)
          (iteratedFDeriv ℝ n φ (x, t)) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ m).hasFDerivAt
      have hcomp := (hdiff3.comp x (hdiff1.hasFDerivAt.comp x hdiff2)).hasDerivAt.deriv
      calc deriv (fun s ↦ iteratedFDeriv ℝ n φ (s, t) m) x
          = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ m
              ∘SL fderiv ℝ (iteratedFDeriv ℝ n φ) (x, t)
              ∘SL ContinuousLinearMap.inl ℝ ℝ ℝ) 1 := hcomp
        _ = iteratedFDeriv ℝ (n + 1) φ (x, t) (fun _ ↦ (1, 0)) := by
            simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
              ContinuousLinearMap.inl_apply, iteratedFDeriv_succ_apply_left]
            rfl

private lemma deriv_t_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x t : ℝ) :
    deriv (fun s ↦ φ (x, s)) t = fderiv ℝ φ (x, t) (0, 1) := by
  have hdiff1 : DifferentiableAt ℝ φ (x, t) :=
    (hφ.of_le (by exact_mod_cast le_top)).differentiable one_ne_zero (x, t)
  have hdiff2 : HasFDerivAt (fun s : ℝ ↦ (x, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have hcomp := (hdiff1.hasFDerivAt.comp t hdiff2).hasDerivAt.deriv
  simpa only [Function.comp_def, comp_apply, ContinuousLinearMap.inr_apply] using hcomp

private lemma memLp_testFun (T : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) : MemLp φ 2 (spaceTimeMeasure T) :=
  memLp_spaceTimeMeasure_of_continuous_hasCompactSupport T hφ.continuous hsupp

private lemma memLp_testFun_dx4 (T : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    MemLp (fun z : ℝ × ℝ ↦ iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) 2 (spaceTimeMeasure T) := by
  let m : Fin 4 → ℝ × ℝ := fun _ ↦ (1, 0)
  have heq : (fun z : ℝ × ℝ ↦ iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) =
      fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m :=
    funext fun z ↦ iteratedDeriv_x_eq_iteratedFDeriv hφ 4 z.1 z.2
  rw [heq]
  have hcont : Continuous (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ ℝ × ℝ) ℝ m).continuous.comp
      ((hφ.of_le (by decide) : ContDiff ℝ 4 φ).continuous_iteratedFDeriv le_rfl)
  have hsupp' : HasCompactSupport (fun z : ℝ × ℝ ↦ iteratedFDeriv ℝ 4 φ z m) :=
    (hsupp.iteratedFDeriv (𝕜 := ℝ) 4).comp_left
      (g := fun A : ContinuousMultilinearMap ℝ _ ℝ ↦ A m) rfl
  exact memLp_spaceTimeMeasure_of_continuous_hasCompactSupport T hcont hsupp'

private lemma memLp_testFun_dt (T : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    MemLp (fun z : ℝ × ℝ ↦ deriv (fun t ↦ φ (z.1, t)) z.2) 2 (spaceTimeMeasure T) := by
  have heq : (fun z : ℝ × ℝ ↦ deriv (fun t ↦ φ (z.1, t)) z.2) =
      fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1) :=
    funext fun z ↦ deriv_t_eq_fderiv hφ z.1 z.2
  rw [heq]
  have hcont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) :=
    ((hφ.of_le (by exact_mod_cast le_top)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hsupp' : HasCompactSupport (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (0, 1)) :=
    (hsupp.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) rfl
  exact memLp_spaceTimeMeasure_of_continuous_hasCompactSupport T hcont hsupp'

private lemma integral_zero_lp_mul {T : ℝ} (g : ℝ × ℝ → ℝ) :
    ∫ z, (0 : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) z * g z ∂spaceTimeMeasure T = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (spaceTimeMeasure T)] with z hz
  simp only [hz, Pi.zero_apply, zero_mul]

private lemma integral_add_lp_mul {T : ℝ}
    (u v : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T))
    {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (spaceTimeMeasure T)) :
    ∫ z, (u + v) z * g z ∂spaceTimeMeasure T =
      (∫ z, u z * g z ∂spaceTimeMeasure T) + ∫ z, v z * g z ∂spaceTimeMeasure T := by
  have hae : (fun z ↦ (u + v) z * g z) =ᵐ[spaceTimeMeasure T]
      fun z ↦ u z * g z + v z * g z := by
    filter_upwards [MeasureTheory.Lp.coeFn_add u v] with z hz
    rw [hz, Pi.add_apply, add_mul]
  rw [integral_congr_ae hae]
  exact integral_add ((MeasureTheory.Lp.memLp u).integrable_mul hg)
    ((MeasureTheory.Lp.memLp v).integrable_mul hg)

private lemma integral_neg_lp_mul {T : ℝ}
    (u : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) (g : ℝ × ℝ → ℝ) :
    ∫ z, (-u) z * g z ∂spaceTimeMeasure T = -∫ z, u z * g z ∂spaceTimeMeasure T := by
  have hae : (fun z ↦ (-u) z * g z) =ᵐ[spaceTimeMeasure T] fun z ↦ -(u z * g z) := by
    filter_upwards [MeasureTheory.Lp.coeFn_neg u] with z hz
    rw [hz, Pi.neg_apply, neg_mul]
  rw [integral_congr_ae hae, integral_neg]

private lemma integral_smul_lp_mul {T : ℝ} (c : ℝ)
    (u : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) (g : ℝ × ℝ → ℝ) :
    ∫ z, (c • u) z * g z ∂spaceTimeMeasure T = c * ∫ z, u z * g z ∂spaceTimeMeasure T := by
  have hae : (fun z ↦ (c • u) z * g z) =ᵐ[spaceTimeMeasure T] fun z ↦ c * (u z * g z) := by
    filter_upwards [MeasureTheory.Lp.coeFn_smul c u] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul]

namespace ParabolicW142

/-- Zero element of `ParabolicW142 T`. -/
instance instZero (T : ℝ) : Zero (ParabolicW142 T) where
  zero :=
    { val := 0, dx4 := 0, dt := 0
      hasWeakDx4 := fun _ _ _ _ ↦ by rw [integral_zero_lp_mul, integral_zero_lp_mul]
      hasWeakDt := fun _ _ _ _ ↦ by rw [integral_zero_lp_mul, integral_zero_lp_mul, neg_zero] }

/-- Pointwise addition on `ParabolicW142 T`. -/
instance instAdd (T : ℝ) : Add (ParabolicW142 T) where
  add u v :=
    { val := u.val + v.val, dx4 := u.dx4 + v.dx4, dt := u.dt + v.dt
      hasWeakDx4 := fun φ hφ hsupp hsub ↦ by
        rw [integral_add_lp_mul u.val v.val (memLp_testFun_dx4 T hφ hsupp),
          integral_add_lp_mul u.dx4 v.dx4 (memLp_testFun T hφ hsupp),
          u.hasWeakDx4 φ hφ hsupp hsub, v.hasWeakDx4 φ hφ hsupp hsub]
      hasWeakDt := fun φ hφ hsupp hsub ↦ by
        rw [integral_add_lp_mul u.val v.val (memLp_testFun_dt T hφ hsupp),
          integral_add_lp_mul u.dt v.dt (memLp_testFun T hφ hsupp),
          u.hasWeakDt φ hφ hsupp hsub, v.hasWeakDt φ hφ hsupp hsub]
        ring }

/-- Pointwise negation on `ParabolicW142 T`. -/
instance instNeg (T : ℝ) : Neg (ParabolicW142 T) where
  neg u :=
    { val := -u.val, dx4 := -u.dx4, dt := -u.dt
      hasWeakDx4 := fun φ hφ hsupp hsub ↦ by
        rw [integral_neg_lp_mul, integral_neg_lp_mul, u.hasWeakDx4 φ hφ hsupp hsub]
      hasWeakDt := fun φ hφ hsupp hsub ↦ by
        rw [integral_neg_lp_mul, integral_neg_lp_mul, u.hasWeakDt φ hφ hsupp hsub] }

/-- Pointwise subtraction on `ParabolicW142 T`. -/
instance instSub (T : ℝ) : Sub (ParabolicW142 T) where
  sub u v := u + -v

/-- Real scalar multiplication on `ParabolicW142 T`. -/
instance instSMul (T : ℝ) : SMul ℝ (ParabolicW142 T) where
  smul c u :=
    { val := c • u.val, dx4 := c • u.dx4, dt := c • u.dt
      hasWeakDx4 := fun φ hφ hsupp hsub ↦ by
        rw [integral_smul_lp_mul, integral_smul_lp_mul, u.hasWeakDx4 φ hφ hsupp hsub]
      hasWeakDt := fun φ hφ hsupp hsub ↦ by
        rw [integral_smul_lp_mul, integral_smul_lp_mul, u.hasWeakDt φ hφ hsupp hsub]
        ring }

@[simp] theorem val_zero (T : ℝ) : (0 : ParabolicW142 T).val = 0 := rfl
@[simp] theorem dx4_zero (T : ℝ) : (0 : ParabolicW142 T).dx4 = 0 := rfl
@[simp] theorem dt_zero (T : ℝ) : (0 : ParabolicW142 T).dt = 0 := rfl

@[simp] theorem val_add {T : ℝ} (u v : ParabolicW142 T) : (u + v).val = u.val + v.val := rfl
@[simp] theorem dx4_add {T : ℝ} (u v : ParabolicW142 T) : (u + v).dx4 = u.dx4 + v.dx4 := rfl
@[simp] theorem dt_add {T : ℝ} (u v : ParabolicW142 T) : (u + v).dt = u.dt + v.dt := rfl

@[simp] theorem val_neg {T : ℝ} (u : ParabolicW142 T) : (-u).val = -u.val := rfl
@[simp] theorem dx4_neg {T : ℝ} (u : ParabolicW142 T) : (-u).dx4 = -u.dx4 := rfl
@[simp] theorem dt_neg {T : ℝ} (u : ParabolicW142 T) : (-u).dt = -u.dt := rfl

@[simp] theorem val_smul {T : ℝ} (c : ℝ) (u : ParabolicW142 T) : (c • u).val = c • u.val := rfl
@[simp] theorem dx4_smul {T : ℝ} (c : ℝ) (u : ParabolicW142 T) : (c • u).dx4 = c • u.dx4 := rfl
@[simp] theorem dt_smul {T : ℝ} (c : ℝ) (u : ParabolicW142 T) : (c • u).dt = c • u.dt := rfl

/-- Additive commutative group structure on `ParabolicW142 T`. -/
instance instAddCommGroup (T : ℝ) : AddCommGroup (ParabolicW142 T) where
  add_assoc u v w := by ext : 1 <;> simp only [val_add, dx4_add, dt_add, add_assoc]
  zero_add u := by ext : 1 <;> simp only [val_add, dx4_add, dt_add, val_zero, dx4_zero, dt_zero,
    zero_add]
  add_zero u := by ext : 1 <;> simp only [val_add, dx4_add, dt_add, val_zero, dx4_zero, dt_zero,
    add_zero]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel u := by ext : 1 <;> simp only [val_add, dx4_add, dt_add, val_neg, dx4_neg, dt_neg,
    val_zero, dx4_zero, dt_zero, neg_add_cancel]
  add_comm u v := by ext : 1 <;> simp only [val_add, dx4_add, dt_add, add_comm]

/-- Real vector space structure on `ParabolicW142 T`. -/
instance instModule (T : ℝ) : Module ℝ (ParabolicW142 T) where
  one_smul u := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, one_smul]
  mul_smul c₁ c₂ u := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, mul_smul]
  smul_zero c := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, val_zero, dx4_zero, dt_zero,
    smul_zero]
  smul_add c u v := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, val_add, dx4_add, dt_add,
    smul_add]
  add_smul c₁ c₂ u := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, val_add, dx4_add,
    dt_add, add_smul]
  zero_smul u := by ext : 1 <;> simp only [val_smul, dx4_smul, dt_smul, val_zero, dx4_zero, dt_zero,
    zero_smul]

/-- Ambient `L²`-product Hilbert space into which `ParabolicW142 T` embeds isometrically. -/
abbrev AmbientLp (T : ℝ) : Type :=
  WithLp 2
    (MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) ×
      WithLp 2
        (MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) ×
          MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)))

/-- Canonical `ℝ`-linear embedding `ParabolicW142 T →ₗ[ℝ] AmbientLp T` mapping
`u ↦ (∂_t u, (∂_x^4 u, u))`. -/
def toAmbientLp (T : ℝ) : ParabolicW142 T →ₗ[ℝ] AmbientLp T where
  toFun u := WithLp.toLp 2 (u.dt, WithLp.toLp 2 (u.dx4, u.val))
  map_add' u v := by apply (WithLp.ofLp_injective 2); ext <;> rfl
  map_smul' c u := by apply (WithLp.ofLp_injective 2); ext <;> rfl

/-- Injectivity of the canonical embedding `toAmbientLp T : ParabolicW142 T →ₗ[ℝ] AmbientLp T`. -/
theorem toAmbientLp_injective (T : ℝ) : Function.Injective (toAmbientLp T) := by
  intro u v h
  have h1 := congrArg (fun w : AmbientLp T ↦ (WithLp.ofLp w).1) h
  have h2 := congrArg (fun w : AmbientLp T ↦ (WithLp.ofLp (WithLp.ofLp w).2).1) h
  have h3 := congrArg (fun w : AmbientLp T ↦ (WithLp.ofLp (WithLp.ofLp w).2).2) h
  exact ParabolicW142.ext h3 h2 h1

/-- Normed additive commutative group structure on `ParabolicW142 T` induced by `toAmbientLp T`. -/
instance instNormedAddCommGroup (T : ℝ) : NormedAddCommGroup (ParabolicW142 T) :=
  NormedAddCommGroup.induced (ParabolicW142 T) (AmbientLp T) (toAmbientLp T)
    (toAmbientLp_injective T)

/-- Real normed space structure on `ParabolicW142 T` induced by `toAmbientLp T`. -/
instance instNormedSpace (T : ℝ) : NormedSpace ℝ (ParabolicW142 T) :=
  NormedSpace.induced ℝ (ParabolicW142 T) (AmbientLp T) (toAmbientLp T)

/-- Squared parabolic Sobolev norm:
`‖u‖_{W^{1,(4,2)}}² = ‖∂_t u‖_{L²}² + ‖∂_x^4 u‖_{L²}² + ‖u‖_{L²}²`. -/
theorem norm_sq_eq {T : ℝ} (u : ParabolicW142 T) :
    ‖u‖ ^ 2 = ‖u.dt‖ ^ 2 + ‖u.dx4‖ ^ 2 + ‖u.val‖ ^ 2 := by
  change ‖toAmbientLp T u‖ ^ 2 = ‖u.dt‖ ^ 2 + ‖u.dx4‖ ^ 2 + ‖u.val‖ ^ 2
  dsimp only [toAmbientLp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, add_assoc]

/-- Exact parabolic Sobolev norm:
`‖u‖_{W^{1,(4,2)}} = √(‖∂_t u‖_{L²}² + ‖∂_x^4 u‖_{L²}² + ‖u‖_{L²}²)`. -/
theorem norm_def {T : ℝ} (u : ParabolicW142 T) :
    ‖u‖ = Real.sqrt (‖u.dt‖ ^ 2 + ‖u.dx4‖ ^ 2 + ‖u.val‖ ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]

/-- The space-time `L²` norm of `u.val` is bounded above by `‖u‖`. -/
theorem norm_val_le {T : ℝ} (u : ParabolicW142 T) : ‖u.val‖ ≤ ‖u‖ := by
  rw [norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.dt‖, sq_nonneg ‖u.dx4‖])

/-- The space-time `L²` norm of `u.dx4` is bounded above by `‖u‖`. -/
theorem norm_dx4_le {T : ℝ} (u : ParabolicW142 T) : ‖u.dx4‖ ≤ ‖u‖ := by
  rw [norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.dt‖, sq_nonneg ‖u.val‖])

/-- The space-time `L²` norm of `u.dt` is bounded above by `‖u‖`. -/
theorem norm_dt_le {T : ℝ} (u : ParabolicW142 T) : ‖u.dt‖ ≤ ‖u‖ := by
  rw [norm_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.dx4‖, sq_nonneg ‖u.val‖])

private lemma continuous_integral_mul_memLp {T : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 (spaceTimeMeasure T)) :
    Continuous (fun f : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) ↦
      ∫ z, f z * g z ∂spaceTimeMeasure T) := by
  let L : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ z, f z * g z ∂spaceTimeMeasure T
      map_add' := fun f₁ f₂ ↦ integral_add_lp_mul f₁ f₂ hg
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, integral_smul_lp_mul] }
  refine (L.mkContinuous ‖hg.toLp g‖ fun f ↦ ?_).continuous
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : ⟪f, hg.toLp g⟫_ℝ = ∫ z, f z * g z ∂spaceTimeMeasure T := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hinner, Real.norm_eq_abs, mul_comm]
  exact abs_real_inner_le_norm f (hg.toLp g)

/-- **Completeness of `W^{1,(4,2)}(ℝ × [0, T])`**: `ParabolicW142 T` is a Banach space for every
`T : ℝ`. -/
instance instCompleteSpace (T : ℝ) : CompleteSpace (ParabolicW142 T) := by
  let li : ParabolicW142 T →ₗᵢ[ℝ] AmbientLp T :=
    { toLinearMap := toAmbientLp T
      norm_map' := fun _ ↦ rfl }
  rw [completeSpace_iff_isComplete_range li.isometry.isUniformInducing]
  refine IsClosed.isComplete ?_
  have hrange : Set.range li =
      (⋂ (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
        (_ : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T),
        { w : AmbientLp T |
          ∫ z, (WithLp.ofLp (WithLp.ofLp w).2).2 z *
              iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 ∂spaceTimeMeasure T =
            ∫ z, (WithLp.ofLp (WithLp.ofLp w).2).1 z * φ z ∂spaceTimeMeasure T }) ∩
      (⋂ (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
        (_ : tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T),
        { w : AmbientLp T |
          ∫ z, (WithLp.ofLp (WithLp.ofLp w).2).2 z *
              deriv (fun t ↦ φ (z.1, t)) z.2 ∂spaceTimeMeasure T =
            -∫ z, (WithLp.ofLp w).1 z * φ z ∂spaceTimeMeasure T }) := by
    ext w
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fun φ hφ hsupp hsub ↦ u.hasWeakDx4 φ hφ hsupp hsub,
        fun φ hφ hsupp hsub ↦ u.hasWeakDt φ hφ hsupp hsub⟩
    · rintro ⟨h1, h2⟩
      refine ⟨{ val := (WithLp.ofLp (WithLp.ofLp w).2).2
                dx4 := (WithLp.ofLp (WithLp.ofLp w).2).1
                dt := (WithLp.ofLp w).1
                hasWeakDx4 := h1
                hasWeakDt := h2 }, ?_⟩
      apply (WithLp.ofLp_injective 2)
      ext <;> rfl
  rw [hrange]
  let L₁ := MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)
  have hof1 : Continuous (fun w : AmbientLp T ↦ WithLp.ofLp w) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L₁ (WithLp 2 (L₁ × L₁))).continuous
  have hof2 : Continuous (fun w : AmbientLp T ↦ WithLp.ofLp (WithLp.ofLp w).2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L₁ L₁).continuous.comp (continuous_snd.comp hof1)
  have hval_cont : Continuous (fun w : AmbientLp T ↦ (WithLp.ofLp (WithLp.ofLp w).2).2) :=
    continuous_snd.comp hof2
  have hdx4_cont : Continuous (fun w : AmbientLp T ↦ (WithLp.ofLp (WithLp.ofLp w).2).1) :=
    continuous_fst.comp hof2
  have hdt_cont : Continuous (fun w : AmbientLp T ↦ (WithLp.ofLp w).1) :=
    continuous_fst.comp hof1
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ isClosed_iInter fun hsupp ↦
      isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq
      ((continuous_integral_mul_memLp (memLp_testFun_dx4 T hφ hsupp)).comp hval_cont)
      ((continuous_integral_mul_memLp (memLp_testFun T hφ hsupp)).comp hdx4_cont)
  · refine isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ isClosed_iInter fun hsupp ↦
      isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq
      ((continuous_integral_mul_memLp (memLp_testFun_dt T hφ hsupp)).comp hval_cont)
      ((continuous_integral_mul_memLp (memLp_testFun T hφ hsupp)).comp hdt_cont).neg

end ParabolicW142

/-- Assemble an element of `ParabolicW142 T` from time-indexed functions
`u_rep dx4_rep dt_rep : ℝ → ℝ → ℝ` (`(t, x) ↦ ...`) satisfying `MemLp` on `spaceTimeMeasure T`
and the distributional weak derivative identities. -/
def parabolicW142OfSlice (T : ℝ)
    (u_rep dx4_rep dt_rep : ℝ → ℝ → ℝ)
    (hu_mem : MemLp (fun z : ℝ × ℝ ↦ u_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdx4_mem : MemLp (fun z : ℝ × ℝ ↦ dx4_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdt_mem : MemLp (fun z : ℝ × ℝ ↦ dt_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdx4 : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∫ z, u_rep z.2 z.1 * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 ∂spaceTimeMeasure T =
        ∫ z, dx4_rep z.2 z.1 * φ z ∂spaceTimeMeasure T)
    (hdt : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∫ z, u_rep z.2 z.1 * deriv (fun t ↦ φ (z.1, t)) z.2 ∂spaceTimeMeasure T =
        -∫ z, dt_rep z.2 z.1 * φ z ∂spaceTimeMeasure T) :
    ParabolicW142 T where
  val := hu_mem.toLp (fun z : ℝ × ℝ ↦ u_rep z.2 z.1)
  dx4 := hdx4_mem.toLp (fun z : ℝ × ℝ ↦ dx4_rep z.2 z.1)
  dt := hdt_mem.toLp (fun z : ℝ × ℝ ↦ dt_rep z.2 z.1)
  hasWeakDx4 := fun φ hφ hsupp hsub ↦ by
    have hL : (fun z ↦ (hu_mem.toLp _) z * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1) =ᵐ[
        spaceTimeMeasure T]
        fun z ↦ u_rep z.2 z.1 * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 := by
      filter_upwards [hu_mem.coeFn_toLp] with z hz; rw [hz]
    have hR : (fun z ↦ (hdx4_mem.toLp _) z * φ z) =ᵐ[spaceTimeMeasure T]
        fun z ↦ dx4_rep z.2 z.1 * φ z := by
      filter_upwards [hdx4_mem.coeFn_toLp] with z hz; rw [hz]
    rw [integral_congr_ae hL, integral_congr_ae hR, hdx4 φ hφ hsupp hsub]
  hasWeakDt := fun φ hφ hsupp hsub ↦ by
    have hL : (fun z ↦ (hu_mem.toLp _) z * deriv (fun t ↦ φ (z.1, t)) z.2) =ᵐ[
        spaceTimeMeasure T]
        fun z ↦ u_rep z.2 z.1 * deriv (fun t ↦ φ (z.1, t)) z.2 := by
      filter_upwards [hu_mem.coeFn_toLp] with z hz; rw [hz]
    have hR : (fun z ↦ (hdt_mem.toLp _) z * φ z) =ᵐ[spaceTimeMeasure T]
        fun z ↦ dt_rep z.2 z.1 * φ z := by
      filter_upwards [hdt_mem.coeFn_toLp] with z hz; rw [hz]
    rw [integral_congr_ae hL, integral_congr_ae hR, hdt φ hφ hsupp hsub]

/-- Almost everywhere with respect to `spaceTimeMeasure T`, `(parabolicW142OfSlice ...).val`
agrees with `fun z ↦ u_rep z.2 z.1`. -/
theorem coeFn_val_parabolicW142OfSlice_ae (T : ℝ)
    (u_rep dx4_rep dt_rep : ℝ → ℝ → ℝ)
    (hu_mem : MemLp (fun z : ℝ × ℝ ↦ u_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdx4_mem : MemLp (fun z : ℝ × ℝ ↦ dx4_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdt_mem : MemLp (fun z : ℝ × ℝ ↦ dt_rep z.2 z.1) 2 (spaceTimeMeasure T))
    (hdx4 : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∫ z, u_rep z.2 z.1 * iteratedDeriv 4 (fun x ↦ φ (x, z.2)) z.1 ∂spaceTimeMeasure T =
        ∫ z, dx4_rep z.2 z.1 * φ z ∂spaceTimeMeasure T)
    (hdt : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      ∫ z, u_rep z.2 z.1 * deriv (fun t ↦ φ (z.1, t)) z.2 ∂spaceTimeMeasure T =
        -∫ z, dt_rep z.2 z.1 * φ z ∂spaceTimeMeasure T) :
    ((parabolicW142OfSlice T u_rep dx4_rep dt_rep hu_mem hdx4_mem hdt_mem hdx4 hdt).val :
      ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T] fun z ↦ u_rep z.2 z.1 :=
  hu_mem.coeFn_toLp

/-- Fubini theorem for `spaceTimeMeasure T`:
`∫ z, g z ∂spaceTimeMeasure T = ∫ t in Set.Ioc 0 T, ∫ x : ℝ, g (x, t)`. -/
theorem integral_spaceTimeMeasure_eq (T : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (spaceTimeMeasure T)) :
    ∫ z, g z ∂spaceTimeMeasure T = ∫ t in Set.Ioc 0 T, ∫ x : ℝ, g (x, t) := by
  rw [spaceTimeMeasure, integral_prod_symm g hg]

/-- Iterated integral formula for the squared `L²(ℝ × (0, T])` norm:
`‖f‖² = ∫ t in Set.Ioc 0 T, ∫ x : ℝ, (f (x, t))²`. -/
theorem norm_sq_Lp_spaceTimeMeasure_eq (T : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) :
    ‖f‖ ^ 2 = ∫ t in Set.Ioc 0 T, ∫ x : ℝ, (f (x, t)) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f,
    integral_spaceTimeMeasure_eq T (MeasureTheory.Lp.memLp f).norm.integrable_sq]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2503_06811
