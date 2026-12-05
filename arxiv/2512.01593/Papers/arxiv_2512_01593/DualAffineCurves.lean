module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.EquiaffineFrenet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_01593.DualPlaneCalculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Affine Plane Curves, Equiaffine Arc-Length, and Curvature Coincidence

Formalization of Section 3 up to Theorem `\label{eqk=k}` of Aydın, Çavdar, and
Ergüt (`arXiv:2512.01593`), studying curves $\gamma(t) = \alpha(t) + \varepsilon\beta(t)$ in the
dual affine plane $\mathbb{D}^2$ (`Fin 2 → DualNumber ℝ`).

## Main declarations

* `IsEquiaffineMap`, `affineEquivOfMatrix`, `affineEquivOfVectors`, `euclidAffineEquivOfFinTwo`:
  real equiaffine transformations on `Fin 2 → ℝ` and bridge to `EuclideanSpace ℝ (Fin 2)`.
* `dualEquiaffineAction`, `dualEquiaffineOfReal`: action of $SL(2, \mathbb{D}) \ltimes
  \mathbb{D}^2$ and its real equiaffine subgroup on $\mathbb{D}^2$.
* `IsDualEquiaffineNondegenerate`, `IsDualEquiaffineArcLengthOn`, `dualDet_deriv_comp`,
  `dualEquiaffineCurvature`, `dualEquiaffineCurvature_eq`,
  `deriv3_eq_neg_dualEquiaffineCurvature_smul_deriv`: dual non-degeneracy, equiaffine arc-length
  bridged to `Affine.IsNonInflectionalAt` and `Affine.IsEquiaffineArcLengthOn`, reparametrization
  cube law, $SL(2, \mathbb{D})$ invariance, Frenet relation, and curvature decomposition.
* `dualEquiaffineArcParam`, `prop_eqarc`: dual arc-length integral criterion and existence of
  equiaffine arc-length reparametrizations for $C^3$ non-degenerate curves.
* `exampleCurvePre`, `exampleCurve`: the explicit example (`\eqref{exeq}`) with $\kappa_\gamma = 1$.
* `isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff`,
  `dualEquiaffineCurvature_eq_inl_real_iff`: full ODE characterization for
  $C^4$ curves satisfying $\kappa_\gamma = \kappa_\alpha$.

## Source correspondence

* `dualcurves.tex`: Section 2 (`F(x, y)` equiaffine maps),
  Section 3: `SL(2, \mathbb{D})`, non-degeneracy and equiaffine arc-length
  definitions, dual arc-length integral, Proposition `\label{eqarc}`, Example `\eqref{exeq}`,
  `dualEquiaffineCurvature` (`\eqref{eqrel}`), and Theorem `\label{eqk=k}`.

## Formalization Notes

None in this module; Section 3 constant-curvature discrepancies are documented in
`Papers/arxiv_2512_01593/DualAffineConstantCurvature.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open Set DualNumber TrivSqZeroExt MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Real and Dual Equiaffine Transformations -/

section EquiaffineMaps

/-- A real affine equivalence on `Fin 2 → ℝ` is equiaffine if its linear part has determinant
`1`. -/
def IsEquiaffineMap (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) : Prop :=
  LinearMap.det (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1

@[simp] theorem isEquiaffineMap_iff (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
    IsEquiaffineMap T ↔ LinearMap.det (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 :=
  Iff.rfl

/-- The inverse of an equiaffine map is equiaffine. -/
theorem isEquiaffineMap_symm {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T) :
    IsEquiaffineMap T.symm := by
  rw [isEquiaffineMap_iff] at hT ⊢
  have hcomp : (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp
      (T.symm.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = LinearMap.id := by ext x i; simp
  have hdet := congrArg LinearMap.det hcomp
  rwa [LinearMap.det_comp, LinearMap.det_id, hT, one_mul] at hdet

/-- Bridge an affine equivalence on `Fin 2 → ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidAffineEquivOfFinTwo (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (finTwoToEuclid.symm.toAffineEquiv.trans T).trans finTwoToEuclid.toAffineEquiv

@[simp] theorem euclidAffineEquivOfFinTwo_apply (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    euclidAffineEquivOfFinTwo T x = finTwoToEuclid (T (finTwoToEuclid.symm x)) := rfl

@[simp] theorem det_euclidAffineEquivOfFinTwo (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
    LinearMap.det ((euclidAffineEquivOfFinTwo T).linear :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.det (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoToEuclid.toLinearEquiv
  have hlin : ((euclidAffineEquivOfFinTwo T).linear :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      e.conj (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by ext x i; rfl
  rw [hlin, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- Pullback of `det2` under a linear endomorphism `L` scales by `LinearMap.det L`. -/
theorem det2_linearMap_comp (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (u v : Fin 2 → ℝ) :
    det2 (L u) (L v) = LinearMap.det L * det2 u v := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoToEuclid.toLinearEquiv
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [det2_eq_planarDetForm, det2_eq_planarDetForm]
  have hcomp := Affine.alternatingTwoForm_comp_linearMap hV Affine.planarDetForm (e.conj L)
    (finTwoToEuclid u) (finTwoToEuclid v)
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at hcomp
  simpa [e] using hcomp

/-- Construct an affine equivalence `v ↦ M *ᵥ v + b` on `Fin 2 → ℝ` from `M` with `M.det ≠ 0`. -/
noncomputable def affineEquivOfMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (b : Fin 2 → ℝ) : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
  AffineEquiv.ofLinearEquiv
    { toFun := fun v ↦ M *ᵥ v, invFun := fun v ↦ M⁻¹ *ᵥ v,
      left_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.isUnit, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M } 0 b

@[simp] theorem affineEquivOfMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (b v : Fin 2 → ℝ) : affineEquivOfMatrix M hM b v = M *ᵥ v + b := by
  simp [affineEquivOfMatrix]

@[simp] theorem affineEquivOfMatrix_linear_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (b v : Fin 2 → ℝ) : (affineEquivOfMatrix M hM b).linear v = M *ᵥ v := rfl

@[simp] theorem det_affineEquivOfMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (b : Fin 2 → ℝ) :
    LinearMap.det ((affineEquivOfMatrix M hM b).linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      M.det := by
  have hlin : ((affineEquivOfMatrix M hM b).linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.toLin' M := by ext v i; simp
  rw [hlin, LinearMap.det_toLin']

/-- Construct an equiaffine equivalence sending the basis vectors to `w₁, w₂` with
`det2 w₁ w₂ = 1` and origin to `q₀`. -/
noncomputable def affineEquivOfVectors (w₁ w₂ : Fin 2 → ℝ) (hdet : det2 w₁ w₂ = 1)
    (q₀ : Fin 2 → ℝ) : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
  affineEquivOfMatrix (Matrix.of ![![w₁ 0, w₂ 0], ![w₁ 1, w₂ 1]])
    (by rw [Matrix.det_fin_two_of]; rw [det2_apply] at hdet; linarith [hdet]) q₀

@[simp] theorem affineEquivOfVectors_apply (w₁ w₂ : Fin 2 → ℝ) (hdet : det2 w₁ w₂ = 1)
    (q₀ v : Fin 2 → ℝ) :
    affineEquivOfVectors w₁ w₂ hdet q₀ v = q₀ + v 0 • w₁ + v 1 • w₂ := by
  ext i; fin_cases i <;> simp [affineEquivOfVectors, dotProduct, Fin.sum_univ_two] <;> ring

@[simp] theorem affineEquivOfVectors_linear_apply (w₁ w₂ : Fin 2 → ℝ) (hdet : det2 w₁ w₂ = 1)
    (q₀ v : Fin 2 → ℝ) :
    (affineEquivOfVectors w₁ w₂ hdet q₀).linear v = v 0 • w₁ + v 1 • w₂ := by
  ext i; fin_cases i <;> simp [affineEquivOfVectors, dotProduct, Fin.sum_univ_two] <;> ring

theorem isEquiaffineMap_affineEquivOfVectors (w₁ w₂ : Fin 2 → ℝ) (hdet : det2 w₁ w₂ = 1)
    (q₀ : Fin 2 → ℝ) : IsEquiaffineMap (affineEquivOfVectors w₁ w₂ hdet q₀) := by
  rw [isEquiaffineMap_iff, affineEquivOfVectors, det_affineEquivOfMatrix, Matrix.det_fin_two_of]
  rw [det2_apply] at hdet; linarith [hdet]

/-- Action of `A : SL(2, 𝔻)` and dual translation `b` on `𝔻²`. -/
def dualEquiaffineAction (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ))
    (b v : Fin 2 → DualNumber ℝ) : Fin 2 → DualNumber ℝ :=
  (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ v + b

@[simp] theorem dualEquiaffineAction_apply (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ))
    (b v : Fin 2 → DualNumber ℝ) :
    dualEquiaffineAction A b v = (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ v + b := rfl

/-- Action of a real affine equivalence `T` on dual vectors `α + ε β ↦ T α + ε T_lin β`. -/
def dualEquiaffineOfReal (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → DualNumber ℝ) :
    Fin 2 → DualNumber ℝ :=
  dualVecMk (T (dualVecReal v)) (T.linear (dualVecDual v))

@[simp] theorem dualEquiaffineOfReal_dualVecMk (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (u v : Fin 2 → ℝ) :
    dualEquiaffineOfReal T (dualVecMk u v) = dualVecMk (T u) (T.linear v) := rfl

@[simp] theorem dualVecReal_dualEquiaffineOfReal (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (v : Fin 2 → DualNumber ℝ) :
    dualVecReal (dualEquiaffineOfReal T v) = T (dualVecReal v) := rfl

@[simp] theorem dualVecDual_dualEquiaffineOfReal (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (v : Fin 2 → DualNumber ℝ) :
    dualVecDual (dualEquiaffineOfReal T v) = T.linear (dualVecDual v) := rfl

/-- `dualEquiaffineOfReal T` agrees with `dualEquiaffineAction` when `T` is equiaffine. -/
theorem dualEquiaffineOfReal_eq_dualEquiaffineAction {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hT : IsEquiaffineMap T) (v : Fin 2 → DualNumber ℝ) :
    dualEquiaffineOfReal T v =
      dualEquiaffineAction
        ⟨(LinearMap.toMatrix' (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).map inl, by
          rw [Matrix.det_fin_two]
          simp only [Matrix.map_apply, ← inl_mul, ← inl_sub, ← Matrix.det_fin_two,
            LinearMap.det_toMatrix', (isEquiaffineMap_iff T).mp hT, inl_one]⟩
        (dualVecMk (T 0) 0) v := by
  have hT0 : T (dualVecReal v) = T.linear (dualVecReal v) + T 0 := by
    simpa only [vadd_eq_add, add_zero] using T.map_vadd (0 : Fin 2 → ℝ) (dualVecReal v)
  have hmul : ∀ u i,
      LinearMap.toMatrix' (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) i 0 * u 0 +
      LinearMap.toMatrix' (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) i 1 * u 1 = T.linear u i :=
    fun u i ↦ by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (LinearMap.toMatrix'_mulVec (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) u) i
  ext i
  · change T (dualVecReal v) i =
      (((LinearMap.toMatrix' (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).map inl *ᵥ v) i +
        dualVecMk (T 0) 0 i).fst
    rw [fst_add, dualVecMk_apply, fst_mk, hT0, Pi.add_apply, ← hmul (dualVecReal v) i]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change T.linear (dualVecDual v) i =
      (((LinearMap.toMatrix' (T.linear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).map inl *ᵥ v) i +
        dualVecMk (T 0) 0 i).snd
    rw [snd_add, dualVecMk_apply, snd_mk, Pi.zero_apply, add_zero, ← hmul (dualVecDual v) i]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end EquiaffineMaps

/-! ### 2. Non-degeneracy, Equiaffine Arc-Length, Cube Law, Curvature, and Invariance -/

section DualInvariants

private lemma deriv_finTwoToEuclid {α : ℝ → Fin 2 → ℝ} {t : ℝ} (hα : DifferentiableAt ℝ α t) :
    deriv (finTwoToEuclid ∘ α) t = finTwoToEuclid (deriv α t) :=
  (finTwoToEuclid.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hα.hasDerivAt).deriv

private lemma deriv2_finTwoToEuclid {α : ℝ → Fin 2 → ℝ} {t : ℝ} (hα : ContDiffAt ℝ 2 α t) :
    deriv (deriv (finTwoToEuclid ∘ α)) t = finTwoToEuclid (deriv (deriv α) t) := by
  have hev : deriv (finTwoToEuclid ∘ α) =ᶠ[𝓝 t] fun s ↦ finTwoToEuclid (deriv α s) := by
    filter_upwards [hα.eventually (by simp)] with s hs
    exact deriv_finTwoToEuclid ((hs.of_le (by norm_num)).differentiableAt one_ne_zero)
  exact hev.deriv_eq.trans (finTwoToEuclid.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hα.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma deriv3_finTwoToEuclid {α : ℝ → Fin 2 → ℝ} {t : ℝ} (hα : ContDiffAt ℝ 3 α t) :
    deriv (deriv (deriv (finTwoToEuclid ∘ α))) t =
      finTwoToEuclid (deriv (deriv (deriv α)) t) := by
  have hev : deriv (deriv (finTwoToEuclid ∘ α)) =ᶠ[𝓝 t]
      fun s ↦ finTwoToEuclid (deriv (deriv α) s) := by
    filter_upwards [hα.eventually (by simp)] with s hs
    exact deriv2_finTwoToEuclid (hs.of_le (by norm_num))
  exact hev.deriv_eq.trans (finTwoToEuclid.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (((hα.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma planar_affineWronskian_eq {α : ℝ → Fin 2 → ℝ} {t : ℝ} (hα : ContDiffAt ℝ 2 α t) :
    Affine.affineWronskian Affine.planarDetForm (finTwoToEuclid ∘ α) t =
      det2 (deriv α t) (deriv (deriv α) t) := by
  rw [Affine.affineWronskian_apply,
    deriv_finTwoToEuclid ((hα.of_le (by norm_num)).differentiableAt one_ne_zero),
    deriv2_finTwoToEuclid hα, ← det2_eq_planarDetForm]

/-- A curve `γ : ℝ → Fin 2 → DualNumber ℝ` is non-degenerate in `𝔻²` on `I` if `γ` is `C^2` on
`I` and `det2 (α' t) (α'' t) ≠ 0` on `I`. -/
def IsDualEquiaffineNondegenerate (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 2 γ t ∧
    det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) ≠ 0

@[simp] theorem isDualEquiaffineNondegenerate_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualEquiaffineNondegenerate γ I ↔
      ∀ t ∈ I, ContDiffAt ℝ 2 γ t ∧
        det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) ≠ 0 :=
  Iff.rfl

/-- Bridge between dual non-degeneracy and `Affine.IsNonInflectionalAt Affine.planarDetForm`. -/
theorem isDualEquiaffineNondegenerate_iff_planarDetForm {γ : ℝ → Fin 2 → DualNumber ℝ}
    {I : Set ℝ} :
    IsDualEquiaffineNondegenerate γ I ↔
      (∀ t ∈ I, ContDiffAt ℝ 2 (dualVecDual ∘ γ) t) ∧
        (∀ t ∈ I, Affine.IsNonInflectionalAt Affine.planarDetForm
          (finTwoToEuclid ∘ (dualVecReal ∘ γ)) t) := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ (contDiffAt_dualVec_iff.mp (h t ht).1).2, fun t ht ↦ ?_⟩
    have hα := (contDiffAt_dualVec_iff.mp (h t ht).1).1
    exact Affine.isNonInflectionalAt_iff.mpr ⟨finTwoToEuclid.contDiff.contDiffAt.comp t hα, by
      rw [planar_affineWronskian_eq hα]; exact (h t ht).2⟩
  · rintro ⟨hβ, hα⟩ t ht
    obtain ⟨hcd, hne⟩ := Affine.isNonInflectionalAt_iff.mp (hα t ht)
    have hα_cd : ContDiffAt ℝ 2 (dualVecReal ∘ γ) t := by
      simpa [Function.comp_def] using finTwoToEuclid.symm.contDiff.contDiffAt.comp t hcd
    exact ⟨contDiffAt_dualVec_iff.mpr ⟨hα_cd, hβ t ht⟩, by
      rwa [planar_affineWronskian_eq hα_cd] at hne⟩

/-- A curve `γ` is parametrized by equiaffine arc-length on `I` if `γ` is `C^2` and
`dualDet (γ' t) (γ'' t) = 1` for all `t ∈ I`. -/
def IsDualEquiaffineArcLengthOn (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 2 γ t ∧ dualDet (deriv γ t) (deriv (deriv γ) t) = 1

@[simp] theorem isDualEquiaffineArcLengthOn_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualEquiaffineArcLengthOn γ I ↔
      ∀ t ∈ I, ContDiffAt ℝ 2 γ t ∧ dualDet (deriv γ t) (deriv (deriv γ) t) = 1 :=
  Iff.rfl

/-- Real and infinitesimal expansion of `(γ', γ'')` for a `C^2` dual curve (`line 170`). -/
theorem dualDet_deriv_eq {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    dualDet (deriv γ t) (deriv (deriv γ) t) =
      inl (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)) +
        inr (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
          det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)) := by
  have hd1 := (hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hd2 := deriv_dualVec_comp_eq hγ
  ext
  · simp [hd1, hd2.1]
  · simp [det2_apply, deriv_dualVecReal hd1, deriv_dualVecDual hd1, hd2.1, hd2.2]; ring

/-- Cube-root expansion `(γ', γ'')^{1/3}` for a `C^2` dual curve (`line 174`). -/
theorem dualCbrt_dualDet_deriv {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    dualCbrt (dualDet (deriv γ t) (deriv (deriv γ) t)) =
      (Real.signedCbrt (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)),
        (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
          det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)) /
          (3 * Real.signedCbrt
            (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)) ^ 2)) := by
  rw [dualDet_deriv_eq hγ]; ext <;> simp

theorem dualCbrt_dualDet_deriv_pow_three {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hγ : IsDualEquiaffineNondegenerate γ I) {t : ℝ} (ht : t ∈ I) :
    dualCbrt (dualDet (deriv γ t) (deriv (deriv γ) t)) ^ 3 =
      dualDet (deriv γ t) (deriv (deriv γ) t) := by
  refine dualCbrt_pow_three ?_
  rw [dualDet_deriv_eq (hγ t ht).1, fst_add, fst_inl, fst_inr, add_zero]
  exact (hγ t ht).2

/-- Every curve parametrized by dual equiaffine arc-length is non-degenerate. -/
theorem IsDualEquiaffineArcLengthOn.isDualEquiaffineNondegenerate
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} (hγ : IsDualEquiaffineArcLengthOn γ I) :
    IsDualEquiaffineNondegenerate γ I := fun t ht ↦ by
  refine ⟨(hγ t ht).1, ?_⟩
  have hfst := congrArg TrivSqZeroExt.fst (dualDet_deriv_eq (hγ t ht).1 ▸ (hγ t ht).2)
  simp only [fst_add, fst_inl, fst_inr, add_zero, fst_one] at hfst
  exact hfst ▸ one_ne_zero

/-- Bridge between dual equiaffine arc-length and `Affine.IsEquiaffineArcLengthOn`. -/
theorem isDualEquiaffineArcLengthOn_iff_planarDetForm {γ : ℝ → Fin 2 → DualNumber ℝ}
    {I : Set ℝ} :
    IsDualEquiaffineArcLengthOn γ I ↔
      Affine.IsEquiaffineArcLengthOn Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ γ)) I ∧
      ∀ t ∈ I, ContDiffAt ℝ 2 (dualVecDual ∘ γ) t ∧
        det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
          det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) = 0 := by
  constructor
  · intro h
    refine ⟨Affine.isEquiaffineArcLengthOn_iff.mpr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hα := (contDiffAt_dualVec_iff.mp (h t ht).1).1
      have hfst := congrArg TrivSqZeroExt.fst (dualDet_deriv_eq (h t ht).1 ▸ (h t ht).2)
      exact ⟨finTwoToEuclid.contDiff.contDiffAt.comp t hα, by
        rw [planar_affineWronskian_eq hα]; simpa using hfst⟩
    · have hsnd := congrArg TrivSqZeroExt.snd (dualDet_deriv_eq (h t ht).1 ▸ (h t ht).2)
      exact ⟨(contDiffAt_dualVec_iff.mp (h t ht).1).2, by simpa using hsnd⟩
  · rintro ⟨hα, hβ⟩ t ht
    obtain ⟨hcd, hw⟩ := Affine.isEquiaffineArcLengthOn_iff.mp hα t ht
    have hα_cd : ContDiffAt ℝ 2 (dualVecReal ∘ γ) t := by
      simpa [Function.comp_def] using finTwoToEuclid.symm.contDiff.contDiffAt.comp t hcd
    have hγ_cd : ContDiffAt ℝ 2 γ t := contDiffAt_dualVec_iff.mpr ⟨hα_cd, (hβ t ht).1⟩
    refine ⟨hγ_cd, ?_⟩
    rw [dualDet_deriv_eq hγ_cd, (hβ t ht).2, inr_zero, add_zero]
    rw [planar_affineWronskian_eq hα_cd] at hw; rw [hw, inl_one]

private lemma inl_smul_eq (r : ℝ) (v : Fin 2 → DualNumber ℝ) :
    (inl r : DualNumber ℝ) • v = r • v := by ext i <;> simp

/-- **Dual reparametrization cube law**:
`dualDet ((γ ∘ φ)' u) ((γ ∘ φ)'' u) = inl ((φ' u)^3) * dualDet (γ' (φ u)) (γ'' (φ u))`. -/
theorem dualDet_deriv_comp {γ : ℝ → Fin 2 → DualNumber ℝ} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hγ : ContDiffAt ℝ 2 γ (φ u)) :
    dualDet (deriv (γ ∘ φ) u) (deriv (deriv (γ ∘ φ)) u) =
      inl (deriv φ u ^ 3) * dualDet (deriv γ (φ u)) (deriv (deriv γ) (φ u)) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hdφ0 := ((hφ.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt
  have hdγ0 := ((hγ.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt
  have hd1_at : deriv (γ ∘ φ) u = deriv φ u • deriv γ (φ u) := (hdγ0.scomp u hdφ0).deriv
  have hd1_ev : deriv (γ ∘ φ) =ᶠ[𝓝 u] fun s ↦ deriv φ s • deriv γ (φ s) := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually (hγ.eventually (by simp))] with s hφs hγs
    exact ((((hγs.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt).scomp s
      (((hφs.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt)).deriv
  have hdφ1 := ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdγ1 := ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2_at : deriv (deriv (γ ∘ φ)) u =
      deriv (deriv φ) u • deriv γ (φ u) + (deriv φ u) ^ 2 • deriv (deriv γ) (φ u) := by
    rw [((hdφ1.smul (hdγ1.scomp u hdφ0)).congr_of_eventuallyEq hd1_ev).deriv, Function.comp_apply,
      smul_smul, ← sq, add_comm]
  rw [hd1_at, hd2_at, dualDet_add_right, ← inl_smul_eq, ← inl_smul_eq, ← inl_smul_eq]
  simp only [dualDet_smul_left, dualDet_smul_right, dualDet_self, mul_zero, zero_add, ← mul_assoc,
    ← inl_mul]
  ring_nf

/-- Dual equiaffine curvature `κ_γ(s) := dualDet (γ''(s), γ'''(s))` (`lines 219-225`). -/
noncomputable def dualEquiaffineCurvature (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    DualNumber ℝ :=
  dualDet (deriv (deriv γ) s) (deriv (deriv (deriv γ)) s)

@[simp] theorem dualEquiaffineCurvature_apply (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    dualEquiaffineCurvature γ s = dualDet (deriv (deriv γ) s) (deriv (deriv (deriv γ)) s) := rfl

/-- Expansion of `dualEquiaffineCurvature` into real and infinitesimal parts (`\eqref{eqrel}`). -/
theorem dualEquiaffineCurvature_eq {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s) :
    dualEquiaffineCurvature γ s =
      inl (Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s) +
      inr (det2 (deriv (deriv (dualVecReal ∘ γ)) s)
          (deriv (deriv (deriv (dualVecDual ∘ γ))) s) +
        det2 (deriv (deriv (dualVecDual ∘ γ)) s)
          (deriv (deriv (deriv (dualVecReal ∘ γ))) s)) := by
  have hα := (contDiffAt_dualVec_iff.mp hγ).1
  have h2 := deriv_dualVec_comp_eq (hγ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have h3 := deriv3_dualVec_comp_eq hγ
  rw [dualEquiaffineCurvature_apply, Affine.equiaffineCurvature_apply,
    deriv2_finTwoToEuclid (hα.of_le (by norm_num)), deriv3_finTwoToEuclid hα,
    ← det2_eq_planarDetForm]
  ext
  · simp [h2.1, h3.1]
  · simp [det2_apply, h2.1, h2.2, h3.1, h3.2]; ring

/-- Along a `C^3` curve with `dualDet (γ', γ'') = 1` near `s`, `dualDet (γ', γ''') = 0`. -/
theorem dualDet_deriv_deriv3_eq_zero {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s) (hW : ∀ᶠ u in 𝓝 s, dualDet (deriv γ u) (deriv (deriv γ) u) = 1) :
    dualDet (deriv γ s) (deriv (deriv (deriv γ)) s) = 0 := by
  have hd1 := ((hγ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have h0 : HasDerivAt (fun u ↦ dualDet (deriv γ u) (deriv (deriv γ) u)) 0 s :=
    (hasDerivAt_const s (1 : DualNumber ℝ)).congr_of_eventuallyEq hW
  have heq := (hasDerivAt_dualDet hd1 hd2).unique h0
  rwa [dualDet_self, zero_add] at heq

/-- **Dual Frenet third-order equation** (`line 216`): `γ'''(s) = -κ_γ(s) • γ'(s)`. -/
theorem deriv3_eq_neg_dualEquiaffineCurvature_smul_deriv {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 3 γ s) (hW : ∀ᶠ u in 𝓝 s, dualDet (deriv γ u) (deriv (deriv γ) u) = 1) :
    deriv (deriv (deriv γ)) s = -(dualEquiaffineCurvature γ s) • deriv γ s := by
  have hexp := cramer_dual_expansion hW.self_of_nhds (deriv (deriv (deriv γ)) s)
  rwa [dualDet_deriv_deriv3_eq_zero hγ hW, zero_smul, add_zero, dualDet_swap,
    ← dualEquiaffineCurvature_apply] at hexp

private lemma hasDerivAt_dualMatrix_mulVec (M : Matrix (Fin 2) (Fin 2) (DualNumber ℝ))
    (b : Fin 2 → DualNumber ℝ) {γ : ℝ → Fin 2 → DualNumber ℝ} {v : Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s ↦ M *ᵥ γ s + b) (M *ᵥ v) t := by
  rw [hasDerivAt_pi]; intro i
  have hj : ∀ j : Fin 2, HasDerivAt (fun s ↦ γ s j) (v j) t := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      j).hasFDerivAt.comp_hasDerivAt t hγ
  have hsum := hasDerivAt_dualNumber_add (hasDerivAt_dualNumber_add
    (hasDerivAt_dualNumber_mul (hasDerivAt_const t (M i 0)) (hj 0))
    (hasDerivAt_dualNumber_mul (hasDerivAt_const t (M i 1)) (hj 1))) (hasDerivAt_const t (b i))
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])).congr_deriv (by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

private lemma contDiffAt_dualMatrix_mulVec {n : WithTop ℕ∞}
    {M : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)} {b : Fin 2 → DualNumber ℝ}
    {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : ContDiffAt ℝ n γ t) :
    ContDiffAt ℝ n (fun s ↦ M *ᵥ γ s + b) t := by
  rw [contDiffAt_dualVec_iff] at hγ ⊢
  have p1 := contDiffAt_pi.mp hγ.1; have p2 := contDiffAt_pi.mp hγ.2
  refine ⟨contDiffAt_pi.mpr fun k ↦ ?_, contDiffAt_pi.mpr fun k ↦ ?_⟩
  · have heq : (fun s ↦ (dualVecReal (M *ᵥ γ s + b)) k) = fun s ↦
        (M k 0).fst * (dualVecReal ∘ γ) s 0 + (M k 1).fst * (dualVecReal ∘ γ) s 1 +
          (b k).fst := by ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact heq ▸ ((contDiffAt_const.mul (p1 0)).add (contDiffAt_const.mul (p1 1))).add
      contDiffAt_const
  · have heq : (fun s ↦ (dualVecDual (M *ᵥ γ s + b)) k) = fun s ↦
        (M k 0).fst * (dualVecDual ∘ γ) s 0 + (M k 0).snd * (dualVecReal ∘ γ) s 0 +
          ((M k 1).fst * (dualVecDual ∘ γ) s 1 + (M k 1).snd * (dualVecReal ∘ γ) s 1) +
          (b k).snd := by ext s; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact heq ▸ (((contDiffAt_const.mul (p2 0)).add (contDiffAt_const.mul (p1 0))).add
      ((contDiffAt_const.mul (p2 1)).add (contDiffAt_const.mul (p1 1)))).add contDiffAt_const

private lemma deriv2_dualEquiaffineAction_comp
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b : Fin 2 → DualNumber ℝ)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (fun s ↦ dualEquiaffineAction A b (γ s)) t =
      (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ deriv γ t ∧
    deriv (deriv (fun s ↦ dualEquiaffineAction A b (γ s))) t =
      (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ deriv (deriv γ) t := by
  let M := (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ))
  have hd1 : ∀ {u}, ContDiffAt ℝ 1 γ u →
      deriv (fun s ↦ dualEquiaffineAction A b (γ s)) u = M *ᵥ deriv γ u := fun h ↦ by
    simpa only [dualEquiaffineAction_apply] using
      (hasDerivAt_dualMatrix_mulVec M b (h.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hev : deriv (fun s ↦ dualEquiaffineAction A b (γ s)) =ᶠ[𝓝 t] fun s ↦ M *ᵥ deriv γ s := by
    filter_upwards [hγ.eventually (by simp)] with s hs; exact hd1 (hs.of_le (by norm_num))
  exact ⟨hd1 (hγ.of_le (by norm_num)), hev.deriv_eq.trans <| by
    simpa only [add_zero] using (hasDerivAt_dualMatrix_mulVec M 0
      ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv⟩

private lemma dualEquiaffineAction_inv_comp
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b v : Fin 2 → DualNumber ℝ) :
    dualEquiaffineAction A⁻¹
        (-(((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) :
          Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ b))
        (dualEquiaffineAction A b v) = v := by
  simp only [dualEquiaffineAction_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mulVec, add_assoc, add_neg_cancel, add_zero]

/-- Invariance of dual non-degeneracy under `SL(2, 𝔻) ⋉ 𝔻²`. -/
theorem isDualEquiaffineNondegenerate_dualEquiaffineAction_iff
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b : Fin 2 → DualNumber ℝ)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualEquiaffineNondegenerate (fun t ↦ dualEquiaffineAction A b (γ t)) I ↔
      IsDualEquiaffineNondegenerate γ I := by
  have hf : ∀ (B : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (c : Fin 2 → DualNumber ℝ)
      {δ : ℝ → Fin 2 → DualNumber ℝ}, IsDualEquiaffineNondegenerate δ I →
        IsDualEquiaffineNondegenerate (fun t ↦ dualEquiaffineAction B c (δ t)) I := by
    intro B c δ hδ t ht
    have hcd := (hδ t ht).1
    have hcdB : ContDiffAt ℝ 2 (fun s ↦ dualEquiaffineAction B c (δ s)) t :=
      contDiffAt_dualMatrix_mulVec hcd
    obtain ⟨hd1, hd2⟩ := deriv2_dualEquiaffineAction_comp B c hcd
    have hfst := congrArg TrivSqZeroExt.fst
      (dualDet_specialLinearGroup_mulVec B (deriv δ t) (deriv (deriv δ) t))
    rw [← hd1, ← hd2] at hfst
    have h1 := congrArg TrivSqZeroExt.fst (dualDet_deriv_eq hcd)
    have h2 := congrArg TrivSqZeroExt.fst (dualDet_deriv_eq hcdB)
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1 h2
    exact ⟨hcdB, by rw [← h2, hfst, h1]; exact (hδ t ht).2⟩
  refine ⟨fun h ↦ ?_, hf A b⟩
  simpa only [dualEquiaffineAction_inv_comp] using
    hf A⁻¹ (-(((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) :
      Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ b)) h

/-- Invariance of dual equiaffine arc-length under `SL(2, 𝔻) ⋉ 𝔻²`. -/
theorem isDualEquiaffineArcLengthOn_dualEquiaffineAction_iff
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b : Fin 2 → DualNumber ℝ)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualEquiaffineArcLengthOn (fun t ↦ dualEquiaffineAction A b (γ t)) I ↔
      IsDualEquiaffineArcLengthOn γ I := by
  have hf : ∀ (B : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (c : Fin 2 → DualNumber ℝ)
      {δ : ℝ → Fin 2 → DualNumber ℝ}, IsDualEquiaffineArcLengthOn δ I →
        IsDualEquiaffineArcLengthOn (fun t ↦ dualEquiaffineAction B c (δ t)) I := by
    intro B c δ hδ t ht
    obtain ⟨hd1, hd2⟩ := deriv2_dualEquiaffineAction_comp B c (hδ t ht).1
    exact ⟨contDiffAt_dualMatrix_mulVec (hδ t ht).1, by
      rw [hd1, hd2, dualDet_specialLinearGroup_mulVec, (hδ t ht).2]⟩
  refine ⟨fun h ↦ ?_, hf A b⟩
  simpa only [dualEquiaffineAction_inv_comp] using
    hf A⁻¹ (-(((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) :
      Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ b)) h

/-- Invariance of `dualEquiaffineCurvature` under `SL(2, 𝔻) ⋉ 𝔻²`. -/
theorem dualEquiaffineCurvature_dualEquiaffineAction
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b : Fin 2 → DualNumber ℝ)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 3 γ s) :
    dualEquiaffineCurvature (fun t ↦ dualEquiaffineAction A b (γ t)) s =
      dualEquiaffineCurvature γ s := by
  have h2 := (deriv2_dualEquiaffineAction_comp A b (hγ.of_le (by norm_num))).2
  have hev : deriv (deriv (fun r ↦ dualEquiaffineAction A b (γ r))) =ᶠ[𝓝 s]
      fun r ↦ (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ deriv (deriv γ) r := by
    filter_upwards [hγ.eventually (by simp)] with r hr
    exact (deriv2_dualEquiaffineAction_comp A b (hr.of_le (by norm_num))).2
  have h3 := hev.deriv_eq.trans <| by
    simpa only [add_zero] using (hasDerivAt_dualMatrix_mulVec
      (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) 0
      (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv
  rw [dualEquiaffineCurvature_apply, dualEquiaffineCurvature_apply, h2, h3,
    dualDet_specialLinearGroup_mulVec]

private lemma dualEquiaffineOfReal_eq_action {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hT : IsEquiaffineMap T) :
    ∃ (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (b : Fin 2 → DualNumber ℝ),
      ∀ v, dualEquiaffineOfReal T v = dualEquiaffineAction A b v :=
  ⟨_, _, dualEquiaffineOfReal_eq_dualEquiaffineAction hT⟩

/-- Invariance of dual equiaffine arc-length under real equiaffine transformations. -/
theorem isDualEquiaffineArcLengthOn_dualEquiaffineOfReal_iff
    {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualEquiaffineArcLengthOn (fun t ↦ dualEquiaffineOfReal T (γ t)) I ↔
      IsDualEquiaffineArcLengthOn γ I := by
  obtain ⟨A, b, hAb⟩ := dualEquiaffineOfReal_eq_action hT
  have heq : (fun t ↦ dualEquiaffineOfReal T (γ t)) = fun t ↦ dualEquiaffineAction A b (γ t) :=
    funext fun t ↦ hAb (γ t)
  rw [heq]
  exact isDualEquiaffineArcLengthOn_dualEquiaffineAction_iff A b

/-- Invariance of `dualEquiaffineCurvature` under real equiaffine transformations. -/
theorem dualEquiaffineCurvature_dualEquiaffineOfReal
    {T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hT : IsEquiaffineMap T)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 3 γ s) :
    dualEquiaffineCurvature (fun t ↦ dualEquiaffineOfReal T (γ t)) s =
      dualEquiaffineCurvature γ s := by
  obtain ⟨A, b, hAb⟩ := dualEquiaffineOfReal_eq_action hT
  have heq : (fun t ↦ dualEquiaffineOfReal T (γ t)) = fun t ↦ dualEquiaffineAction A b (γ t) :=
    funext fun t ↦ hAb (γ t)
  rw [heq]
  exact dualEquiaffineCurvature_dualEquiaffineAction A b hγ

end DualInvariants

/-! ### 3. Proposition `eqarc`, Dual Arc-Length Integral, and Example `\eqref{exeq}` -/

section PropositionEqarc

/-- Dual equiaffine arc-length parameter `\int_{s₀}^s (\gamma', \gamma'')^{1/3} du`
(`lines 183-185`). -/
noncomputable def dualEquiaffineArcParam (γ : ℝ → Fin 2 → DualNumber ℝ) (s₀ s : ℝ) :
    DualNumber ℝ :=
  ∫ u in s₀..s, dualCbrt (dualDet (deriv γ u) (deriv (deriv γ) u))

private lemma continuousOn_deriv_finTwo {f : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hf : ∀ u ∈ I, ContDiffAt ℝ 2 f u) :
    ContinuousOn (deriv f) I ∧ ContinuousOn (deriv (deriv f)) I :=
  ⟨fun u hu ↦ ((hf u hu).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt,
   fun u hu ↦ (((hf u hu).derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
     (by norm_num)).continuousAt.continuousWithinAt⟩

private lemma continuousOn_det2_fun {u v : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t ↦ det2 (u t) (v t)) I := by
  have h : (fun t ↦ det2 (u t) (v t)) = fun t ↦ u t 0 * v t 1 - u t 1 * v t 0 :=
    funext fun t ↦ det2_apply (u t) (v t)
  exact h ▸ ((continuous_apply 0).comp_continuousOn hu |>.mul
    ((continuous_apply 1).comp_continuousOn hv)).sub
    (((continuous_apply 1).comp_continuousOn hu).mul ((continuous_apply 0).comp_continuousOn hv))

private lemma continuousOn_dualCbrt_dualDet {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hnd : IsDualEquiaffineNondegenerate γ I) :
    ContinuousOn (fun u ↦ dualCbrt (dualDet (deriv γ u) (deriv (deriv γ) u))) I := by
  obtain ⟨hα1, hα2⟩ := continuousOn_deriv_finTwo fun u hu ↦
    (contDiffAt_dualVec_iff.mp (hnd u hu).1).1
  obtain ⟨hβ1, hβ2⟩ := continuousOn_deriv_finTwo fun u hu ↦
    (contDiffAt_dualVec_iff.mp (hnd u hu).1).2
  have hw := continuousOn_det2_fun hα1 hα2
  have hd := (continuousOn_det2_fun hα1 hβ2).add (continuousOn_det2_fun hβ1 hα2)
  intro u hu
  have hfst : ContinuousAt (fun t ↦ Real.signedCbrt
      (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t))) u :=
    Real.continuous_signedCbrt.continuousAt.comp ((hw u hu).continuousAt (hI_open.mem_nhds hu))
  have hsnd : ContinuousAt (fun t ↦
      (det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
        det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t)) /
        (3 * Real.signedCbrt (det2 (deriv (dualVecReal ∘ γ) t)
          (deriv (deriv (dualVecReal ∘ γ)) t)) ^ 2)) u :=
    ((hd u hu).continuousAt (hI_open.mem_nhds hu)).div (continuousAt_const.mul (hfst.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mt Real.signedCbrt_eq_zero_iff.mp (hnd u hu).2)))
  have hadd := ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.continuousAt.comp hfst).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).continuous.continuousAt.comp hsnd)
  refine (hadd.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hI_open.mem_nhds hu] with t ht
  rw [dualCbrt_dualDet_deriv (hnd t ht).1]; ext <;> simp

/-- Formula for `dualEquiaffineArcParam` when `α` is parametrized by equiaffine arc-length
(`line 185`). -/
theorem dualEquiaffineArcParam_eq_of_realArcLength {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hα : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ)) I)
    (hβ : ∀ t ∈ I, ContDiffAt ℝ 2 (dualVecDual ∘ γ) t) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    dualEquiaffineArcParam γ s₀ s =
      (s - s₀, (1 / 3 : ℝ) * ∫ u in s₀..s,
        (det2 (deriv (dualVecReal ∘ γ) u) (deriv (deriv (dualVecDual ∘ γ)) u) +
          det2 (deriv (dualVecDual ∘ γ) u) (deriv (deriv (dualVecReal ∘ γ)) u))) := by
  have hnd : IsDualEquiaffineNondegenerate γ I :=
    isDualEquiaffineNondegenerate_iff_planarDetForm.mpr ⟨hβ, fun t ht ↦ hα.isNonInflectionalAt ht⟩
  have hint : IntervalIntegrable
      (fun u ↦ dualCbrt (dualDet (deriv γ u) (deriv (deriv γ) u))) volume s₀ s :=
    ((continuousOn_dualCbrt_dualDet hI_open hnd).mono
      (hI_conv.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable
  have h1 : ∀ u ∈ I, det2 (deriv (dualVecReal ∘ γ) u) (deriv (deriv (dualVecReal ∘ γ)) u) = 1 :=
    fun u hu ↦ (planar_affineWronskian_eq (contDiffAt_dualVec_iff.mp (hnd u hu).1).1).symm.trans
      (hα.affineWronskian_eq_one hu)
  have hc1 : EqOn (fun u ↦ (dualCbrt (dualDet (deriv γ u) (deriv (deriv γ) u))).fst)
      (fun _ ↦ (1 : ℝ)) (uIcc s₀ s) := fun u hu ↦ by
    have huI := hI_conv.ordConnected.uIcc_subset hs₀ hs hu
    dsimp only; rw [dualCbrt_dualDet_deriv (hnd u huI).1, h1 u huI, Real.signedCbrt_one]; rfl
  have hc2 : EqOn (fun u ↦ (dualCbrt (dualDet (deriv γ u) (deriv (deriv γ) u))).snd)
      (fun u ↦ (det2 (deriv (dualVecReal ∘ γ) u) (deriv (deriv (dualVecDual ∘ γ)) u) +
        det2 (deriv (dualVecDual ∘ γ) u) (deriv (deriv (dualVecReal ∘ γ)) u)) / 3)
      (uIcc s₀ s) := fun u hu ↦ by
    have huI := hI_conv.ordConnected.uIcc_subset hs₀ hs hu
    dsimp only
    rw [dualCbrt_dualDet_deriv (hnd u huI).1, h1 u huI, Real.signedCbrt_one, one_pow, mul_one]; rfl
  ext
  · rw [dualEquiaffineArcParam, ← dualFstCLM_apply, ← dualFstCLM.intervalIntegral_comp_comm hint]
    simp only [dualFstCLM_apply, intervalIntegral.integral_congr hc1,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; rfl
  · rw [dualEquiaffineArcParam, ← dualSndCLM_apply, ← dualSndCLM.intervalIntegral_comp_comm hint]
    simp only [dualSndCLM_apply, intervalIntegral.integral_congr hc2]
    rw [intervalIntegral.integral_div]; change (∫ u in s₀..s, _) / 3 = (1 / 3 : ℝ) * ∫ u in s₀..s, _
    ring

/-- Vanishing of the dual part of `dualEquiaffineArcParam` is equivalent to the `eqarc`
condition (`lines 187-190`). -/
theorem dualEquiaffineArcParam_snd_eq_zero_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hα : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ)) I)
    (hβ : ∀ t ∈ I, ContDiffAt ℝ 2 (dualVecDual ∘ γ) t) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    (∀ s ∈ I, (dualEquiaffineArcParam γ s₀ s).snd = 0) ↔
      ∀ s ∈ I, det2 (deriv (dualVecReal ∘ γ) s) (deriv (deriv (dualVecDual ∘ γ)) s) +
        det2 (deriv (dualVecDual ∘ γ) s) (deriv (deriv (dualVecReal ∘ γ)) s) = 0 := by
  let g : ℝ → ℝ := fun u ↦
    det2 (deriv (dualVecReal ∘ γ) u) (deriv (deriv (dualVecDual ∘ γ)) u) +
      det2 (deriv (dualVecDual ∘ γ) u) (deriv (deriv (dualVecReal ∘ γ)) u)
  obtain ⟨hα1, hα2⟩ := continuousOn_deriv_finTwo fun u hu ↦ by
    have hcd := hα.contDiffAt hu
    simpa [Function.comp_def] using finTwoToEuclid.symm.contDiff.contDiffAt.comp u hcd
  obtain ⟨hβ1, hβ2⟩ := continuousOn_deriv_finTwo hβ
  have hg_cont : ContinuousOn g I :=
    (continuousOn_det2_fun hα1 hβ2).add (continuousOn_det2_fun hβ1 hα2)
  constructor
  · intro h s hs
    have hG : ∀ r ∈ I, (∫ u in s₀..r, g u) = 0 := fun r hr ↦ by
      have hr0 := h r hr
      rw [dualEquiaffineArcParam_eq_of_realArcLength hI_open hI_conv hα hβ hs₀ hr] at hr0
      simpa [g] using hr0
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (hI_conv.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter hI_open s hs)
      ((hg_cont s hs).continuousAt (hI_open.mem_nhds hs))).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds hs) hG))
  · intro h s hs
    rw [dualEquiaffineArcParam_eq_of_realArcLength hI_open hI_conv hα hβ hs₀ hs]
    have h0 : EqOn g (fun _ ↦ (0 : ℝ)) (uIcc s₀ s) := fun u hu ↦
      h u (hI_conv.ordConnected.uIcc_subset hs₀ hs hu)
    change (1 / 3 : ℝ) * ∫ u in s₀..s, g u = 0
    rw [intervalIntegral.integral_congr h0]; simp

/-- Forward direction of Proposition `eqarc`. -/
theorem dualArcLength_reparam_condition_of_reparam {γ : ℝ → Fin 2 → DualNumber ℝ} {I J : Set ℝ}
    {ψ : ℝ → ℝ} (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 γ t) (hsurj : Set.SurjOn ψ J I)
    (hψ : ∀ s ∈ J, ContDiffAt ℝ 2 ψ s) (harc : IsDualEquiaffineArcLengthOn (γ ∘ ψ) J) :
    ∀ t ∈ I, det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
      det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) = 0 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hsurj ht
  have hcube := dualDet_deriv_comp (hψ s hs) (hγ (ψ s) ht)
  rw [(harc s hs).2] at hcube
  have hfst := congrArg TrivSqZeroExt.fst hcube
  have hne : deriv ψ s ^ 3 ≠ 0 := fun hz ↦ by
    rw [fst_one, fst_mul, fst_inl, hz, zero_mul] at hfst; exact one_ne_zero hfst
  have hsnd := congrArg TrivSqZeroExt.snd hcube
  rw [snd_one, DualNumber.snd_mul, fst_inl, snd_inl, zero_mul, add_zero] at hsnd
  have hsnd0 : (dualDet (deriv γ (ψ s)) (deriv (deriv γ) (ψ s))).snd = 0 :=
    mul_left_cancel₀ hne (by simpa [mul_zero] using hsnd.symm)
  have hsnd_eq := congrArg TrivSqZeroExt.snd (dualDet_deriv_eq (hγ (ψ s) ht))
  rw [hsnd0] at hsnd_eq; simp only [snd_add, snd_inl, snd_inr, zero_add] at hsnd_eq
  exact hsnd_eq.symm

private lemma contDiffAt_signedCbrt {x : ℝ} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n Real.signedCbrt x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact ((Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr hx)).comp x
      contDiffAt_id.neg).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ ht ↦ Real.signedCbrt_of_neg ht)
  · exact (Real.contDiffAt_rpow_const_of_ne hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ ht ↦ Real.signedCbrt_of_nonneg ht.le)

/-- Backward direction of Proposition `eqarc` for `C^3` non-degenerate curves. -/
theorem exists_dualArcLength_reparametrization {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ3 : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) (hnd : IsDualEquiaffineNondegenerate γ I)
    (hcond : ∀ t ∈ I, det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
      det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) = 0) :
    ∃ (J : Set ℝ) (ψ : ℝ → ℝ),
      J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s ∧ deriv ψ s ≠ 0) ∧
        IsDualEquiaffineArcLengthOn (γ ∘ ψ) J := by
  let α := dualVecReal ∘ γ; let w : ℝ → ℝ := fun t ↦ det2 (deriv α t) (deriv (deriv α) t)
  let f : ℝ → ℝ := fun t ↦ Real.signedCbrt (w t)
  have hw_ne : ∀ t ∈ I, w t ≠ 0 := fun t ht ↦ (hnd t ht).2
  have hf_ne : ∀ t ∈ I, f t ≠ 0 := fun t ht ↦ mt Real.signedCbrt_eq_zero_iff.mp (hw_ne t ht)
  have hf_cd : ∀ t ∈ I, ContDiffAt ℝ 1 f t := fun t ht ↦ by
    have hα3 := (contDiffAt_dualVec_iff.mp (hγ3 t ht)).1
    have h1 := (hα3.derivWithin (m := 2) (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have h2 := (hα3.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hw_cd : ContDiffAt ℝ 1 w t := by
      simpa only [w, det2_apply] using (((contDiffAt_pi.mp h1) 0).mul ((contDiffAt_pi.mp h2) 1)).sub
        (((contDiffAt_pi.mp h1) 1).mul ((contDiffAt_pi.mp h2) 0))
    exact (contDiffAt_signedCbrt (hw_ne t ht)).comp t hw_cd
  have hf_cont : ContinuousOn f I := fun t ht ↦ (hf_cd t ht).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨φ, -, hφ_der⟩ := exists_antideriv_on_open_convex hI_open hI_conv ht₀ hf_cont
  have hφ_cd : ∀ t ∈ I, ContDiffAt ℝ 2 φ t := fun t ht ↦ by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun u ↦ f u • (1 : ℝ →L[ℝ] ℝ), ⟨I, hI_open.mem_nhds ht, fun u hu ↦
      (hφ_der u hu).hasFDerivAt.congr_fderiv (by ext; simp)⟩, (hf_cd t ht).smul contDiffAt_const⟩
  have hφ_cont : ContinuousOn φ I := fun t ht ↦ (hφ_cd t ht).continuousAt.continuousWithinAt
  have hφ_sign : (∀ t ∈ I, 0 < f t) ∨ (∀ t ∈ I, f t < 0) := by
    have hconn := (hI_conv.isPreconnected.image f hf_cont).convex.ordConnected
    rcases lt_or_gt_of_ne (hf_ne t₀ ht₀) with hneg | hpos
    · exact Or.inr fun t ht ↦ by_contra fun hge ↦
        (let ⟨c, hc, hfc⟩ := hconn.out ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩ ⟨hneg.le, not_lt.mp hge⟩
        hf_ne c hc hfc)
    · exact Or.inl fun t ht ↦ by_contra fun hle ↦
        (let ⟨c, hc, hfc⟩ := hconn.out ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ ⟨not_lt.mp hle, hpos.le⟩
        hf_ne c hc hfc)
  have hφ_mono : StrictMonoOn φ I ∨ StrictAntiOn φ I := hφ_sign.elim
    (fun h ↦ Or.inl (strictMonoOn_of_deriv_pos hI_conv hφ_cont fun t ht ↦
      (hφ_der t (interior_subset ht)).deriv ▸ h t (interior_subset ht)))
    (fun h ↦ Or.inr (strictAntiOn_of_deriv_neg hI_conv hφ_cont fun t ht ↦
      (hφ_der t (interior_subset ht)).deriv ▸ h t (interior_subset ht)))
  have hφ_inj : Set.InjOn φ I := hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  let J : Set ℝ := φ '' I; let ψ : ℝ → ℝ := Function.invFunOn φ I
  have hψ_bij : Set.BijOn ψ J I :=
    ⟨(surjOn_image φ I).mapsTo_invFunOn, Function.invFunOn_injOn_image φ I,
      fun x hx ↦ ⟨φ x, mem_image_of_mem φ hx, hφ_inj.leftInvOn_invFunOn hx⟩⟩
  have hlocal : ∀ s ∈ J, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ⊆ J ∧
      ∃ P : OpenPartialHomeomorph ℝ ℝ, (∀ y ∈ U, ψ y = P.symm y) ∧
        ContDiffAt ℝ 2 P.symm s ∧ HasDerivAt P.symm (f (ψ s))⁻¹ s := fun s hs ↦ by
    have ht := hψ_bij.mapsTo hs; have hst : φ (ψ s) = s := Function.invFunOn_eq hs
    let hf' := (hφ_der (ψ s) ht).hasFDerivAt_equiv (hf_ne (ψ s) ht)
    let P := (hφ_cd (ψ s) ht).toOpenPartialHomeomorph φ hf' (by norm_num)
    have hPt : s ∈ P.target :=
      hst ▸ (hφ_cd (ψ s) ht).image_mem_toOpenPartialHomeomorph_target hf' (by norm_num)
    have hPs : P.symm s = ψ s := by
      have hPval : P (ψ s) = s := hst
      simpa only [hPval] using P.left_inv
        ((hφ_cd (ψ s) ht).mem_toOpenPartialHomeomorph_source hf' (by norm_num))
    refine ⟨P.target ∩ P.symm ⁻¹' I,
      P.continuousOn_symm.isOpen_inter_preimage P.open_target hI_open,
      ⟨hPt, by rw [mem_preimage, hPs]; exact ht⟩, fun y hy ↦ ⟨P.symm y, hy.2, P.right_inv hy.1⟩,
      P, fun y hy ↦ ?_, ?_, ?_⟩
    · have hyJ : y ∈ J := ⟨P.symm y, hy.2, P.right_inv hy.1⟩
      exact hφ_inj (hψ_bij.mapsTo hyJ) hy.2
        ((Function.invFunOn_eq hyJ).trans (P.right_inv hy.1).symm)
    · refine P.contDiffAt_symm_deriv (hf_ne (ψ s) ht) hPt ?_ ?_ <;>
        rw [hPs] <;> [exact hφ_der (ψ s) ht; exact hφ_cd (ψ s) ht]
    · refine P.hasDerivAt_symm hPt (hf_ne (ψ s) ht) ?_; rw [hPs]; exact hφ_der (ψ s) ht
  have hJ_open : IsOpen J := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    obtain ⟨U, hUo, hsU, hUJ, -⟩ := hlocal s hs
    exact mem_nhds_iff.mpr ⟨U, hUJ, hUo, hsU⟩
  have hψ_mono : StrictMonoOn ψ J ∨ StrictAntiOn ψ J := hφ_mono.elim
    (fun hm ↦ Or.inl fun s₁ hs₁ s₂ hs₂ hlt ↦ by_contra fun hle ↦ by
      have h' := hm.monotoneOn (hψ_bij.mapsTo hs₂) (hψ_bij.mapsTo hs₁) (not_lt.mp hle)
      rw [Function.invFunOn_eq hs₁, Function.invFunOn_eq hs₂] at h'; linarith)
    (fun ha ↦ Or.inr fun s₁ hs₁ s₂ hs₂ hlt ↦ by_contra fun hle ↦ by
      have h' := ha.antitoneOn (hψ_bij.mapsTo hs₁) (hψ_bij.mapsTo hs₂) (le_of_not_gt hle)
      rw [Function.invFunOn_eq hs₁, Function.invFunOn_eq hs₂] at h'; linarith)
  refine ⟨J, ψ, ⟨φ t₀, mem_image_of_mem φ ht₀⟩, hJ_open,
    (hI_conv.isPreconnected.image φ hφ_cont).convex, hψ_bij, hψ_mono, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨U, hUo, hsU, -, P, heq, hcdP, hdP⟩ := hlocal s hs
    have hev : ψ =ᶠ[𝓝 s] P.symm := Filter.eventually_of_mem (hUo.mem_nhds hsU) heq
    exact ⟨hcdP.congr_of_eventuallyEq hev, by
      rw [(hdP.congr_of_eventuallyEq hev).deriv]
      exact inv_ne_zero (hf_ne (ψ s) (hψ_bij.mapsTo hs))⟩
  · obtain ⟨U, hUo, hsU, -, P, heq, hcdP, hdP⟩ := hlocal s hs
    have hev : ψ =ᶠ[𝓝 s] P.symm := Filter.eventually_of_mem (hUo.mem_nhds hsU) heq
    have hψ_cd := hcdP.congr_of_eventuallyEq hev
    have hψ_d := (hdP.congr_of_eventuallyEq hev).deriv
    have ht := hψ_bij.mapsTo hs
    have hγ2 := (hγ3 (ψ s) ht).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact ⟨hγ2.comp s hψ_cd, by
      rw [dualDet_deriv_comp hψ_cd hγ2, hψ_d, dualDet_deriv_eq hγ2, hcond (ψ s) ht, inr_zero,
        add_zero, ← inl_mul, inv_pow, Real.signedCbrt_pow_three, inv_mul_cancel₀ (hw_ne (ψ s) ht),
        inl_one]⟩

/-- **Proposition `eqarc`** (`lines 192-197`): a `C^3` non-degenerate curve `γ` on a nonempty open
convex interval `I` admits a monotone `C^2` equiaffine arc-length reparametrization if and only if
`(α', β'') + (β', α'') = 0` on `I`. -/
theorem prop_eqarc {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hγ3 : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) (hnd : IsDualEquiaffineNondegenerate γ I) :
    (∃ (J : Set ℝ) (ψ : ℝ → ℝ),
      J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s ∧ deriv ψ s ≠ 0) ∧
        IsDualEquiaffineArcLengthOn (γ ∘ ψ) J) ↔
      ∀ t ∈ I, det2 (deriv (dualVecReal ∘ γ) t) (deriv (deriv (dualVecDual ∘ γ)) t) +
        det2 (deriv (dualVecDual ∘ γ) t) (deriv (deriv (dualVecReal ∘ γ)) t) = 0 :=
  ⟨fun ⟨_, _, _, _, _, hbij, _, hψ, harc⟩ ↦ dualArcLength_reparam_condition_of_reparam
    (fun t ht ↦ (hγ3 t ht).of_le (by norm_num)) hbij.surjOn (fun s hs ↦ (hψ s hs).1) harc,
   exists_dualArcLength_reparametrization hI_ne hI_open hI_conv hγ3 hnd⟩

/-- Example curve before equiaffine arc-length reparametrization (`line 204`). -/
noncomputable def exampleCurvePre (t : ℝ) : Fin 2 → DualNumber ℝ :=
  dualVecMk ![Real.sin (t / 2), -Real.cos (t / 2)] ![Real.cos (t / 2), Real.sin (t / 2)]

/-- Equiaffine arc-length reparametrization `γ(s) = (sin s, -cos s) + ε(cos s, sin s)`
(`\\eqref{exeq}`, `line 210`). -/
noncomputable def exampleCurve (s : ℝ) : Fin 2 → DualNumber ℝ :=
  dualVecMk ![Real.sin s, -Real.cos s] ![Real.cos s, Real.sin s]

/-- `exampleCurve` is obtained from `exampleCurvePre` by the reparametrization `t = 2 s`. -/
lemma exampleCurve_eq_comp (s : ℝ) : exampleCurve s = exampleCurvePre (2 * s) := by
  ext i <;> fin_cases i <;> simp [exampleCurve, exampleCurvePre, mul_div_cancel_left₀]

private lemma deriv_fin2 {f g f' g' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ u, HasDerivAt g (g' u) u) :
    deriv (fun u ↦ ![f u, g u]) = fun u ↦ ![f' u, g' u] :=
  funext fun u ↦ (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hf u; exact hg u]).deriv

private lemma contDiff_exampleCurvePre : ContDiff ℝ ⊤ exampleCurvePre := by
  have heq : exampleCurvePre = fun t ↦
      dualVecInlCLM ![Real.sin (t / 2), -Real.cos (t / 2)] +
      dualVecInrCLM ![Real.cos (t / 2), Real.sin (t / 2)] := funext fun t ↦
    dualVecMk_eq_inl_add_inr _ _
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ ![Real.sin (t / 2), -Real.cos (t / 2)]) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact Real.contDiff_sin.comp (contDiff_id.div_const 2);
        exact (Real.contDiff_cos.comp (contDiff_id.div_const 2)).neg]
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ ![Real.cos (t / 2), Real.sin (t / 2)]) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> [exact Real.contDiff_cos.comp (contDiff_id.div_const 2);
        exact Real.contDiff_sin.comp (contDiff_id.div_const 2)]
  exact heq ▸ (dualVecInlCLM.contDiff.comp h1).add (dualVecInrCLM.contDiff.comp h2)

private lemma deriv2_exampleCurvePre (t : ℝ) :
    deriv (dualVecReal ∘ exampleCurvePre) t =
      ![(1 / 2 : ℝ) * Real.cos (t / 2), (1 / 2 : ℝ) * Real.sin (t / 2)] ∧
    deriv (dualVecDual ∘ exampleCurvePre) t =
      ![-(1 / 2 : ℝ) * Real.sin (t / 2), (1 / 2 : ℝ) * Real.cos (t / 2)] ∧
    deriv (deriv (dualVecReal ∘ exampleCurvePre)) t =
      ![-(1 / 4 : ℝ) * Real.sin (t / 2), (1 / 4 : ℝ) * Real.cos (t / 2)] ∧
    deriv (deriv (dualVecDual ∘ exampleCurvePre)) t =
      ![-(1 / 4 : ℝ) * Real.cos (t / 2), -(1 / 4 : ℝ) * Real.sin (t / 2)] := by
  have ht : ∀ u, HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) u := fun u ↦ by
    simpa [one_div] using (hasDerivAt_id' u).div_const 2
  have hα_pre : dualVecReal ∘ exampleCurvePre =
      fun u ↦ ![Real.sin (u / 2), -Real.cos (u / 2)] := rfl
  have hβ_pre : dualVecDual ∘ exampleCurvePre =
      fun u ↦ ![Real.cos (u / 2), Real.sin (u / 2)] := rfl
  have hd1α : deriv (fun u ↦ ![Real.sin (u / 2), -Real.cos (u / 2)]) =
      fun u ↦ ![(1 / 2 : ℝ) * Real.cos (u / 2), (1 / 2 : ℝ) * Real.sin (u / 2)] := deriv_fin2
    (fun u ↦ (ht u).sin.congr_deriv (by ring))
    (fun u ↦ (ht u).cos.neg.congr_deriv (by ring))
  have hd1β : deriv (fun u ↦ ![Real.cos (u / 2), Real.sin (u / 2)]) =
      fun u ↦ ![-(1 / 2 : ℝ) * Real.sin (u / 2), (1 / 2 : ℝ) * Real.cos (u / 2)] := deriv_fin2
    (fun u ↦ (ht u).cos.congr_deriv (by ring))
    (fun u ↦ (ht u).sin.congr_deriv (by ring))
  have hd2α : deriv (deriv (fun u ↦ ![Real.sin (u / 2), -Real.cos (u / 2)])) =
      fun u ↦ ![-(1 / 4 : ℝ) * Real.sin (u / 2), (1 / 4 : ℝ) * Real.cos (u / 2)] := by
    rw [hd1α]; exact deriv_fin2
      (fun u ↦ ((ht u).cos.const_mul (1 / 2)).congr_deriv (by ring))
      (fun u ↦ ((ht u).sin.const_mul (1 / 2)).congr_deriv (by ring))
  have hd2β : deriv (deriv (fun u ↦ ![Real.cos (u / 2), Real.sin (u / 2)])) =
      fun u ↦ ![-(1 / 4 : ℝ) * Real.cos (u / 2), -(1 / 4 : ℝ) * Real.sin (u / 2)] := by
    rw [hd1β]; exact deriv_fin2
      (fun u ↦ ((ht u).sin.const_mul (-(1 / 2))).congr_deriv (by ring))
      (fun u ↦ ((ht u).cos.const_mul (1 / 2)).congr_deriv (by ring))
  rw [hα_pre, hβ_pre]
  exact ⟨congrFun hd1α t, congrFun hd1β t, congrFun hd2α t, congrFun hd2β t⟩

/-- Identities for `exampleCurvePre` (`lines 206-208`). -/
theorem exampleCurvePre_spec (t : ℝ) :
    det2 (deriv (dualVecReal ∘ exampleCurvePre) t)
      (deriv (deriv (dualVecReal ∘ exampleCurvePre)) t) = 1 / 8 ∧
    deriv (dualVecReal ∘ exampleCurvePre) t =
      (-2 : ℝ) • deriv (deriv (dualVecDual ∘ exampleCurvePre)) t ∧
    deriv (deriv (dualVecReal ∘ exampleCurvePre)) t =
      (1 / 2 : ℝ) • deriv (dualVecDual ∘ exampleCurvePre) t ∧
    det2 (deriv (dualVecReal ∘ exampleCurvePre) t)
      (deriv (deriv (dualVecDual ∘ exampleCurvePre)) t) +
      det2 (deriv (dualVecDual ∘ exampleCurvePre) t)
        (deriv (deriv (dualVecReal ∘ exampleCurvePre)) t) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv2_exampleCurvePre t
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 8 : ℝ) * Real.cos_sq_add_sin_sq (t / 2)
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `exampleCurvePre` is non-degenerate everywhere on `ℝ`. -/
theorem exampleCurvePre_isDualEquiaffineNondegenerate :
    IsDualEquiaffineNondegenerate exampleCurvePre univ := fun t _ ↦
  ⟨contDiff_exampleCurvePre.contDiffAt.of_le (by norm_num), by
    rw [(exampleCurvePre_spec t).1]; norm_num⟩

private lemma deriv3_exampleCurve (s : ℝ) :
    deriv (dualVecReal ∘ exampleCurve) s = ![Real.cos s, Real.sin s] ∧
    deriv (dualVecDual ∘ exampleCurve) s = ![-Real.sin s, Real.cos s] ∧
    deriv (deriv (dualVecReal ∘ exampleCurve)) s = ![-Real.sin s, Real.cos s] ∧
    deriv (deriv (dualVecDual ∘ exampleCurve)) s = ![-Real.cos s, -Real.sin s] ∧
    deriv (deriv (deriv (dualVecReal ∘ exampleCurve))) s = ![-Real.cos s, -Real.sin s] ∧
    deriv (deriv (deriv (dualVecDual ∘ exampleCurve))) s = ![Real.sin s, -Real.cos s] := by
  have hα_ex : dualVecReal ∘ exampleCurve = fun u ↦ ![Real.sin u, -Real.cos u] := rfl
  have hβ_ex : dualVecDual ∘ exampleCurve = fun u ↦ ![Real.cos u, Real.sin u] := rfl
  have hd1α : deriv (fun u ↦ ![Real.sin u, -Real.cos u]) = fun u ↦ ![Real.cos u, Real.sin u] :=
    deriv_fin2 Real.hasDerivAt_sin (fun u ↦ (Real.hasDerivAt_cos u).neg.congr_deriv (by ring))
  have hd1β : deriv (fun u ↦ ![Real.cos u, Real.sin u]) = fun u ↦ ![-Real.sin u, Real.cos u] :=
    deriv_fin2 Real.hasDerivAt_cos Real.hasDerivAt_sin
  have hd2α : deriv (deriv (fun u ↦ ![Real.sin u, -Real.cos u])) =
      fun u ↦ ![-Real.sin u, Real.cos u] := by
    rw [hd1α]; exact deriv_fin2 Real.hasDerivAt_cos Real.hasDerivAt_sin
  have hd2β : deriv (deriv (fun u ↦ ![Real.cos u, Real.sin u])) =
      fun u ↦ ![-Real.cos u, -Real.sin u] := by
    rw [hd1β]; exact deriv_fin2 (fun u ↦ (Real.hasDerivAt_sin u).neg)
      (fun u ↦ (Real.hasDerivAt_cos u).congr_deriv (by ring))
  have hd3α : deriv (deriv (deriv (fun u ↦ ![Real.sin u, -Real.cos u]))) =
      fun u ↦ ![-Real.cos u, -Real.sin u] := by
    rw [hd2α]; exact deriv_fin2 (fun u ↦ (Real.hasDerivAt_sin u).neg)
      (fun u ↦ (Real.hasDerivAt_cos u).congr_deriv (by ring))
  have hd3β : deriv (deriv (deriv (fun u ↦ ![Real.cos u, Real.sin u]))) =
      fun u ↦ ![Real.sin u, -Real.cos u] := by
    rw [hd2β]; exact deriv_fin2 (fun u ↦ (Real.hasDerivAt_cos u).neg.congr_deriv (by ring))
      (fun u ↦ (Real.hasDerivAt_sin u).neg)
  rw [hα_ex, hβ_ex]
  exact ⟨congrFun hd1α s, congrFun hd1β s, congrFun hd2α s, congrFun hd2β s,
    congrFun hd3α s, congrFun hd3β s⟩

/-- `\eqref{exeq}` (`lines 210-213, 233-236`): `exampleCurve` is parametrized by dual equiaffine
arc-length on `ℝ`, satisfies `κ_α = 1`, `α'' = -β'''`, `α''' = β''`, and `κ_γ = 1`. -/
theorem exampleCurve_isDualEquiaffineArcLengthOn :
    IsDualEquiaffineArcLengthOn exampleCurve univ := fun s _ ↦ by
  have hcd : ContDiffAt ℝ 2 exampleCurve s := by
    rw [show exampleCurve = fun u ↦ exampleCurvePre (2 * u) from funext exampleCurve_eq_comp]
    exact (contDiff_exampleCurvePre.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
      (by norm_num)
  obtain ⟨h1, h2, h3, h4, -, -⟩ := deriv3_exampleCurve s
  refine ⟨hcd, ?_⟩
  rw [dualDet_deriv_eq hcd, h1, h2, h3, h4]
  ext
  · simp only [fst_add, fst_inl, fst_inr, add_zero, fst_one, det2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq s
  · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one, det2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Curvature identities for `exampleCurve` (`lines 233-236`): `κ_γ = 1`, `κ_α = 1`,
`α'' = -β'''`, and `α''' = β''`. -/
theorem exampleCurve_dualEquiaffineCurvature (s : ℝ) :
    dualEquiaffineCurvature exampleCurve s = 1 ∧
      Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ exampleCurve)) s = 1 ∧
      deriv (deriv (dualVecReal ∘ exampleCurve)) s =
        -deriv (deriv (deriv (dualVecDual ∘ exampleCurve))) s ∧
      deriv (deriv (deriv (dualVecReal ∘ exampleCurve))) s =
        deriv (deriv (dualVecDual ∘ exampleCurve)) s := by
  have hcd : ContDiffAt ℝ 3 exampleCurve s := by
    rw [show exampleCurve = fun u ↦ exampleCurvePre (2 * u) from funext exampleCurve_eq_comp]
    exact (contDiff_exampleCurvePre.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
      (by norm_num)
  have hα := (contDiffAt_dualVec_iff.mp hcd).1
  obtain ⟨-, -, h3, h4, h5, h6⟩ := deriv3_exampleCurve s
  have hκα : Affine.equiaffineCurvature Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ exampleCurve)) s = 1 := by
    rw [Affine.equiaffineCurvature_apply, deriv2_finTwoToEuclid (hα.of_le (by norm_num)),
      deriv3_finTwoToEuclid hα, ← det2_eq_planarDetForm, h3, h5]
    simp only [det2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.sin_sq_add_cos_sq s
  refine ⟨?_, hκα, ?_, h5.trans h4.symm⟩
  · rw [dualEquiaffineCurvature_eq hcd, hκα, h3, h4, h5, h6]; ext <;> simp [det2_apply]
  · rw [h3, h6]; ext i; fin_cases i <;> simp

end PropositionEqarc

/-! ### 4. Theorem `eqk=k`: Curvature Coincidence Characterization -/

section TheoremEqkEqK

private lemma real_det2_eq_one_of_arcLength {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hα : ∀ s ∈ I, ContDiffAt ℝ 2 α s)
    (harc : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α) I)
    {s : ℝ} (hs : s ∈ I) : det2 (deriv α s) (deriv (deriv α) s) = 1 :=
  (planar_affineWronskian_eq (hα s hs)).symm.trans (harc.affineWronskian_eq_one hs)

private lemma real_deriv3_eq_neg_curvature_smul {α : ℝ → Fin 2 → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hα : ∀ s ∈ I, ContDiffAt ℝ 3 α s)
    (harc : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm (finTwoToEuclid ∘ α) I)
    {s : ℝ} (hs : s ∈ I) :
    deriv (deriv (deriv α)) s =
      -Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) s • deriv α s := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hW : ∀ᶠ u in 𝓝 s, Affine.affineWronskian Affine.planarDetForm (finTwoToEuclid ∘ α) u = 1 :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) fun u hu ↦ harc.affineWronskian_eq_one hu
  have hf := Affine.iteratedDeriv_three_add_equiaffineCurvature_smul_deriv hV
    (finTwoToEuclid.contDiff.contDiffAt.comp s (hα s hs)) hW
  rw [deriv_finTwoToEuclid (((hα s hs).of_le (by norm_num)).differentiableAt one_ne_zero),
    deriv3_finTwoToEuclid (hα s hs), ← map_smul, ← map_add] at hf
  have h0 : deriv (deriv (deriv α)) s +
      Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) s • deriv α s = 0 :=
    finTwoToEuclid.injective (hf.trans (map_zero finTwoToEuclid).symm)
  rw [eq_neg_of_add_eq_zero_left h0, neg_smul]

private lemma contDiffAt_realCurvature {α : ℝ → Fin 2 → ℝ} {s : ℝ} (hα : ContDiffAt ℝ 4 α s) :
    ContDiffAt ℝ 1 (fun u ↦ Affine.equiaffineCurvature Affine.planarDetForm
      (finTwoToEuclid ∘ α) u) s := by
  have h1 := ((finTwoToEuclid.contDiff.contDiffAt.comp s hα).derivWithin (m := 3) (by norm_num))
  have h2 := (h1.derivWithin (m := 2) (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h3 := (h1.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
  have hev : (fun u ↦ Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α) u) =
      fun u ↦ (finTwoToEuclid.symm (deriv (deriv (finTwoToEuclid ∘ α)) u) 0) *
        (finTwoToEuclid.symm (deriv (deriv (deriv (finTwoToEuclid ∘ α))) u) 1) -
        (finTwoToEuclid.symm (deriv (deriv (finTwoToEuclid ∘ α)) u) 1) *
        (finTwoToEuclid.symm (deriv (deriv (deriv (finTwoToEuclid ∘ α))) u) 0) :=
    funext fun u ↦ by rw [Affine.equiaffineCurvature_apply, Affine.planarDetForm_apply]; rfl
  have hf : ∀ i : Fin 2, ContDiffAt ℝ 1
      (fun u ↦ finTwoToEuclid.symm (deriv (deriv (finTwoToEuclid ∘ α)) u) i) s := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp s
      (finTwoToEuclid.symm.contDiff.contDiffAt.comp s h2)
  have hg : ∀ i : Fin 2, ContDiffAt ℝ 1
      (fun u ↦ finTwoToEuclid.symm (deriv (deriv (deriv (finTwoToEuclid ∘ α))) u) i) s := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffAt.comp s
      (finTwoToEuclid.symm.contDiff.contDiffAt.comp s h3)
  exact hev ▸ ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

/-- Master ODE reduction for `C^4` dual curves whose real part is parametrized by equiaffine
arc-length on open `I`: dual arc-length plus `dualEquiaffineCurvature γ s = (κ_α s, m s)` is
equivalent to `β' = x α' + y α''` solving `x = -(1/2) y'` and
`y''' + 4 κ_α y' + 2 κ_α' y = 2 m`. -/
theorem isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s)
    (hα_arc : Affine.IsEquiaffineArcLengthOn Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ)) I)
    (m : ℝ → ℝ) :
    (IsDualEquiaffineArcLengthOn γ I ∧
      ∀ s ∈ I, dualEquiaffineCurvature γ s =
        (Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s,
          m s)) ↔
      ∃ x y : ℝ → ℝ,
        (∀ s ∈ I, ContDiffAt ℝ 2 x s ∧ ContDiffAt ℝ 3 y s) ∧
        (∀ s ∈ I, deriv (dualVecDual ∘ γ) s =
          x s • deriv (dualVecReal ∘ γ) s + y s • deriv (deriv (dualVecReal ∘ γ)) s) ∧
        (∀ s ∈ I, x s = -(1 / 2 : ℝ) * deriv y s ∧
          deriv (deriv (deriv y)) s +
            4 * Affine.equiaffineCurvature Affine.planarDetForm
              (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s * deriv y s +
            2 * deriv (Affine.equiaffineCurvature Affine.planarDetForm
              (finTwoToEuclid ∘ (dualVecReal ∘ γ))) s * y s = 2 * m s) := by
  let α := dualVecReal ∘ γ; let β := dualVecDual ∘ γ
  let κ := Affine.equiaffineCurvature Affine.planarDetForm (finTwoToEuclid ∘ α)
  have hα4 : ∀ s ∈ I, ContDiffAt ℝ 4 α s := fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ4 s hs)).1
  have hβ4 : ∀ s ∈ I, ContDiffAt ℝ 4 β s := fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ4 s hs)).2
  have hdet1 : ∀ s ∈ I, det2 (deriv α s) (deriv (deriv α) s) = 1 := fun s hs ↦
    real_det2_eq_one_of_arcLength (fun r hr ↦ (hα4 r hr).of_le (by norm_num)) hα_arc hs
  have hα3_eq : ∀ s ∈ I, deriv (deriv (deriv α)) s = -(κ s) • deriv α s := fun s hs ↦
    real_deriv3_eq_neg_curvature_smul hI_open (fun r hr ↦ (hα4 r hr).of_le (by norm_num)) hα_arc hs
  have hderiv_sys : ∀ (x y : ℝ → ℝ),
      (∀ s ∈ I, ContDiffAt ℝ 2 x s ∧ ContDiffAt ℝ 3 y s) →
      (∀ s ∈ I, deriv β s = x s • deriv α s + y s • deriv (deriv α) s) →
      ∀ s ∈ I,
        det2 (deriv α s) (deriv (deriv β) s) + det2 (deriv β s) (deriv (deriv α) s) =
          2 * x s + deriv y s ∧
        det2 (deriv (deriv α) s) (deriv (deriv (deriv β)) s) +
          det2 (deriv (deriv β) s) (deriv (deriv (deriv α)) s) =
          -(deriv (fun u ↦ deriv x u - κ u * y u) s - 2 * κ s * (x s + deriv y s)) := by
    intro x y hxy hβ_eq s hs
    let X : ℝ → ℝ := fun u ↦ deriv x u - κ u * y u; let Y : ℝ → ℝ := fun u ↦ x u + deriv y u
    have hα1d : ∀ u ∈ I, HasDerivAt (deriv α) (deriv (deriv α) u) u := fun u hu ↦
      (((hα4 u hu).derivWithin (m := 3) (by norm_num)).of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero |>.hasDerivAt
    have hα2d : ∀ u ∈ I, HasDerivAt (deriv (deriv α)) (deriv (deriv (deriv α)) u) u := fun u hu ↦
      ((((hα4 u hu).derivWithin (m := 3) (by norm_num)).derivWithin (m := 2)
        (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero |>.hasDerivAt
    have hβ2_eq : ∀ u ∈ I, deriv (deriv β) u = X u • deriv α u + Y u • deriv (deriv α) u := by
      intro u hu
      have hdx := ((hxy u hu).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero |>.hasDerivAt
      have hdy := ((hxy u hu).2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
        one_ne_zero |>.hasDerivAt
      have heq_f : deriv β =ᶠ[𝓝 u] (x • deriv α + y • deriv (deriv α)) :=
        Filter.eventuallyEq_of_mem (hI_open.mem_nhds hu) fun r hr ↦ by
          simpa [Pi.add_apply, Pi.smul_apply] using hβ_eq r hr
      have heq := (((hdx.smul (hα1d u hu)).add (hdy.smul (hα2d u hu))).congr_of_eventuallyEq
        heq_f).deriv
      rw [hα3_eq u hu, smul_smul] at heq
      rw [heq]; dsimp only [X, Y]; rw [sub_smul, add_smul]; ext i; simp; ring
    have hX_cd : ContDiffAt ℝ 1 X s := ((hxy s hs).1.derivWithin (m := 1) (by norm_num)).sub
      ((contDiffAt_realCurvature (hα4 s hs)).mul ((hxy s hs).2.of_le (by norm_num)))
    have hY_cd : ContDiffAt ℝ 1 Y s := ((hxy s hs).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).add
      (((hxy s hs).2.derivWithin (m := 2) (by norm_num)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    have heq_f2 : deriv (deriv β) =ᶠ[𝓝 s] (X • deriv α + Y • deriv (deriv α)) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun r hr ↦ by
        simpa [Pi.add_apply, Pi.smul_apply] using hβ2_eq r hr
    have hβ3_eq := ((((hX_cd.differentiableAt one_ne_zero).hasDerivAt.smul (hα1d s hs)).add
      ((hY_cd.differentiableAt one_ne_zero).hasDerivAt.smul (hα2d s hs))).congr_of_eventuallyEq
      heq_f2).deriv
    rw [hα3_eq s hs, smul_smul] at hβ3_eq
    refine ⟨?_, ?_⟩
    · rw [hβ2_eq s hs, hβ_eq s hs, det2_add_right, det2_add_left, det2_smul_right, det2_smul_right,
        det2_smul_left, det2_smul_left, det2_self, det2_self, hdet1 s hs]
      dsimp only [Y]; ring
    · have hβ3_c : deriv (deriv (deriv β)) s =
          (deriv X s - κ s * Y s) • deriv α s + (X s + deriv Y s) • deriv (deriv α) s := by
        rw [hβ3_eq, sub_smul, add_smul]; ext i; simp; ring
      rw [hβ3_c, hβ2_eq s hs, hα3_eq s hs, det2_add_right, det2_add_left,
        det2_smul_right, det2_smul_right, det2_smul_right, det2_smul_right, det2_smul_left,
        det2_smul_left, det2_self, det2_self,
        det2_swap (deriv α s) (deriv (deriv α) s), hdet1 s hs]
      dsimp only [X, Y]; ring
  have hxy_simp : ∀ (x y : ℝ → ℝ), (∀ s ∈ I, ContDiffAt ℝ 3 y s) →
      (∀ s ∈ I, x s = -(1 / 2 : ℝ) * deriv y s) →
      ∀ s ∈ I, -(deriv (fun u ↦ deriv x u - κ u * y u) s - 2 * κ s * (x s + deriv y s)) =
        (1 / 2 : ℝ) * (deriv (deriv (deriv y)) s + 4 * κ s * deriv y s + 2 * deriv κ s * y s) := by
    intro x y hy3 hx_eq s hs
    have hy' : ContDiffAt ℝ 2 (deriv y) s := (hy3 s hs).derivWithin (m := 2) (by norm_num)
    have hdx_ev : deriv x =ᶠ[𝓝 s] fun u ↦ -(1 / 2 : ℝ) * deriv (deriv y) u := by
      filter_upwards [hI_open.mem_nhds hs, hy'.eventually (by norm_num)] with u huI hy'u
      have hdu := ((hy'u.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero).hasDerivAt.const_mul (-(1 / 2 : ℝ))
      exact (Filter.eventuallyEq_of_mem (hI_open.mem_nhds huI) hx_eq).deriv_eq.trans hdu.deriv
    have hd_y2 := ((hy'.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt.const_mul (-(1 / 2 : ℝ))
    have hd_κ := ((contDiffAt_realCurvature (hα4 s hs)).differentiableAt one_ne_zero).hasDerivAt
    have hd_y := (((hy3 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
      one_ne_zero).hasDerivAt
    have hd_sub := hd_y2.sub (hd_κ.mul hd_y)
    have hev : (fun u ↦ deriv x u - κ u * y u) =ᶠ[𝓝 s]
        ((fun u ↦ -(1 / 2 : ℝ) * deriv (deriv y) u) - κ * y) :=
      hdx_ev.fun_sub (Filter.EventuallyEq.refl _ _)
    rw [hev.deriv_eq, hd_sub.deriv, hx_eq s hs]; ring
  constructor
  · rintro ⟨hγ_arc, hκ_eq⟩
    let x : ℝ → ℝ := fun s ↦ det2 (deriv β s) (deriv (deriv α) s)
    let y : ℝ → ℝ := fun s ↦ det2 (deriv α s) (deriv β s)
    have hβ_eq : ∀ s ∈ I, deriv β s = x s • deriv α s + y s • deriv (deriv α) s := fun s hs ↦
      cramer_real_expansion (hdet1 s hs) (deriv β s)
    have hxy : ∀ s ∈ I, ContDiffAt ℝ 2 x s ∧ ContDiffAt ℝ 3 y s := fun s hs ↦ by
      have hα' := (hα4 s hs).derivWithin (m := 3) (by norm_num)
      have hα'' := hα'.derivWithin (m := 2) (by norm_num)
      have hβ' := (hβ4 s hs).derivWithin (m := 3) (by norm_num)
      have p1 := contDiffAt_pi.mp (hβ'.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      have p2 := contDiffAt_pi.mp hα''
      have q1 := contDiffAt_pi.mp hα'
      have q2 := contDiffAt_pi.mp hβ'
      exact ⟨by simpa only [x, det2_apply] using ((p1 0).mul (p2 1)).sub ((p1 1).mul (p2 0)),
        by simpa only [y, det2_apply] using ((q1 0).mul (q2 1)).sub ((q1 1).mul (q2 0))⟩
    refine ⟨x, y, hxy, hβ_eq, fun s hs ↦ ?_⟩
    have hx_all : ∀ u ∈ I, x u = -(1 / 2 : ℝ) * deriv y u := fun u hu ↦ by
      linarith [(hderiv_sys x y hxy hβ_eq u hu).1,
        ((isDualEquiaffineArcLengthOn_iff_planarDetForm.mp hγ_arc).2 u hu).2]
    have hκ_s := congrArg TrivSqZeroExt.snd (dualEquiaffineCurvature_eq
      ((hγ4 s hs).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) |>.symm.trans (hκ_eq s hs))
    simp only [snd_add, snd_inl, snd_inr, zero_add] at hκ_s
    have hκ_cond := (hderiv_sys x y hxy hβ_eq s hs).2
    have hsimp := hxy_simp x y (fun u hu ↦ (hxy u hu).2) hx_all s hs
    change _ = m s at hκ_s
    exact ⟨hx_all s hs, by linarith⟩
  · rintro ⟨x, y, hxy, hβ_eq, hode⟩
    refine ⟨isDualEquiaffineArcLengthOn_iff_planarDetForm.mpr ⟨hα_arc, fun s hs ↦ ?_⟩,
      fun s hs ↦ ?_⟩
    · refine ⟨(hβ4 s hs).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4), ?_⟩
      rw [(hderiv_sys x y hxy hβ_eq s hs).1, (hode s hs).1]; ring
    · rw [dualEquiaffineCurvature_eq ((hγ4 s hs).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)),
        (hderiv_sys x y hxy hβ_eq s hs).2,
        hxy_simp x y (fun u hu ↦ (hxy u hu).2) (fun u hu ↦ (hode u hu).1) s hs, (hode s hs).2]
      ext <;> simp

/-- **Theorem `eqk=k`** (`lines 240-250`): a `C^4` curve `γ` parametrized by equiaffine arc-length
on open `I` satisfies `κ_γ = inl ∘ κ_α` if and only if `β' = x α' + y α''` solves
`x = -(1/2) y'` and `y''' + 4 κ_α y' + 2 κ_α' y = 0`. -/
theorem dualEquiaffineCurvature_eq_inl_real_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hγ4 : ∀ s ∈ I, ContDiffAt ℝ 4 γ s)
    (hγ_arc : IsDualEquiaffineArcLengthOn γ I) :
    (∀ s ∈ I, dualEquiaffineCurvature γ s =
      inl (Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s)) ↔
      ∃ x y : ℝ → ℝ,
        (∀ s ∈ I, ContDiffAt ℝ 2 x s ∧ ContDiffAt ℝ 3 y s) ∧
        (∀ s ∈ I, deriv (dualVecDual ∘ γ) s =
          x s • deriv (dualVecReal ∘ γ) s + y s • deriv (deriv (dualVecReal ∘ γ)) s) ∧
        (∀ s ∈ I, x s = -(1 / 2 : ℝ) * deriv y s ∧
          deriv (deriv (deriv y)) s +
            4 * Affine.equiaffineCurvature Affine.planarDetForm
              (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s * deriv y s +
            2 * deriv (Affine.equiaffineCurvature Affine.planarDetForm
              (finTwoToEuclid ∘ (dualVecReal ∘ γ))) s * y s = 0) := by
  have hα_arc := (isDualEquiaffineArcLengthOn_iff_planarDetForm.mp hγ_arc).1
  have hmain := isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff hI_open hγ4 hα_arc
    (fun _ ↦ 0)
  have heq : ∀ s, (Affine.equiaffineCurvature Affine.planarDetForm
      (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s, (0 : ℝ)) =
      inl (Affine.equiaffineCurvature Affine.planarDetForm
        (finTwoToEuclid ∘ (dualVecReal ∘ γ)) s) := fun _ ↦ rfl
  simp_rw [heq, mul_zero] at hmain
  rwa [and_iff_right hγ_arc] at hmain

end TheoremEqkEqK

end Papers.arxiv_2512_01593
