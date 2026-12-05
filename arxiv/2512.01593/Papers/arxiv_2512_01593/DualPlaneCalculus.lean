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

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Geometry.AffineDifferentialGeometry.PlaneCurve
public import PaperLib.LinearAlgebra.BilinearForm.HyperbolicSignature
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.Algebra.DualNumber.Basic
import PaperLib.Algebra.DualNumber.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Plane Calculus, Projections, Determinants, and ODE Helpers

Bridge infrastructure for curves in the dual plane $\mathbb{D}^2$ (`Fin 2 → DualNumber ℝ`)
and dual Lorentz-Minkowski plane $\mathbb{D}_1^2$, connecting `DualNumber ℝ` and
`Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)` to `EuclideanSpace ℝ (Fin 2)`,
`Affine.planarDetForm`, and `LinearMap.BilinForm.minkowskiFinTwoBilin`.

## Main declarations

* `dualVecReal`, `dualVecDual`, `dualVecMk`, `finTwoToEuclid`: coordinate projections and the
  continuous linear equivalence between `Fin 2 → ℝ` and `EuclideanSpace ℝ (Fin 2)`.
* `det2`, `dualDet`, `dualDet_specialLinearGroup_mulVec`, `cramer_dual_expansion`,
  `cramer_real_expansion`: planar and dual determinants, $SL(2, \mathbb{D})$ invariance, and
  Cramer basis expansions.
* `dualCbrt`, `dualSqrt`, `dualInv`: algebraic cube root, square root, and inverse on
  `DualNumber ℝ`.
* `dualMinkowski`: dual extension of `LinearMap.BilinForm.minkowskiFinTwoBilin`.
* Calculus and ODE integration bridges on open convex sets `I : Set ℝ`.

## Source correspondence

* `dualcurves.tex`: Section 1 (dual numbers and $\mathbb{D}^n$),
  Section 2 (planar determinant), Section 3 (equations for $M_2(\mathbb{D})$, $SL(2, \mathbb{D})$,
  $(\gamma', \gamma'')$, and $(\gamma', \gamma'')^{1/3}$), and Section 4 (dual square root and
  division rule in `lcurv` and `ltnk`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

open Set DualNumber TrivSqZeroExt MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Coordinate Projections and Continuous Linear Equivalences -/

/-- Real part projection `Fin 2 → DualNumber ℝ → Fin 2 → ℝ`. -/
def dualVecReal (v : Fin 2 → DualNumber ℝ) : Fin 2 → ℝ := fun i ↦ (v i).fst

/-- Dual (infinitesimal) part projection `Fin 2 → DualNumber ℝ → Fin 2 → ℝ`. -/
def dualVecDual (v : Fin 2 → DualNumber ℝ) : Fin 2 → ℝ := fun i ↦ (v i).snd

/-- Construct a dual vector `α + ε β` in `Fin 2 → DualNumber ℝ` from its real and dual parts. -/
def dualVecMk (u v : Fin 2 → ℝ) : Fin 2 → DualNumber ℝ := fun i ↦ (u i, v i)

@[simp] theorem dualVecReal_apply (v : Fin 2 → DualNumber ℝ) (i : Fin 2) :
    dualVecReal v i = (v i).fst := rfl

@[simp] theorem dualVecDual_apply (v : Fin 2 → DualNumber ℝ) (i : Fin 2) :
    dualVecDual v i = (v i).snd := rfl

@[simp] theorem dualVecMk_apply (u v : Fin 2 → ℝ) (i : Fin 2) :
    dualVecMk u v i = (u i, v i) := rfl

@[simp] theorem dualVecReal_dualVecMk (u v : Fin 2 → ℝ) :
    dualVecReal (dualVecMk u v) = u := rfl

@[simp] theorem dualVecDual_dualVecMk (u v : Fin 2 → ℝ) :
    dualVecDual (dualVecMk u v) = v := rfl

@[simp] theorem dualVecMk_real_dual (v : Fin 2 → DualNumber ℝ) :
    dualVecMk (dualVecReal v) (dualVecDual v) = v := by
  ext i <;> rfl

/-- Real projection on `DualNumber ℝ` as a continuous `ℝ`-linear map. -/
noncomputable def dualFstCLM : DualNumber ℝ →L[ℝ] ℝ :=
  TrivSqZeroExt.fstCLM ℝ ℝ

/-- Dual projection on `DualNumber ℝ` as a continuous `ℝ`-linear map. -/
noncomputable def dualSndCLM : DualNumber ℝ →L[ℝ] ℝ :=
  TrivSqZeroExt.sndCLM ℝ ℝ

@[simp] theorem dualFstCLM_apply (z : DualNumber ℝ) : dualFstCLM z = z.fst := rfl
@[simp] theorem dualSndCLM_apply (z : DualNumber ℝ) : dualSndCLM z = z.snd := rfl

/-- Real projection `dualVecReal` as a continuous `ℝ`-linear map. -/
noncomputable def dualVecRealCLM : (Fin 2 → DualNumber ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dualFstCLM.comp (ContinuousLinearMap.proj i)

/-- Dual projection `dualVecDual` as a continuous `ℝ`-linear map. -/
noncomputable def dualVecDualCLM : (Fin 2 → DualNumber ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dualSndCLM.comp (ContinuousLinearMap.proj i)

@[simp] theorem dualVecRealCLM_apply (v : Fin 2 → DualNumber ℝ) :
    dualVecRealCLM v = dualVecReal v := rfl

@[simp] theorem dualVecDualCLM_apply (v : Fin 2 → DualNumber ℝ) :
    dualVecDualCLM v = dualVecDual v := rfl

/-- Continuous `ℝ`-linear embedding of real part `Fin 2 → ℝ` into `Fin 2 → DualNumber ℝ`. -/
noncomputable def dualVecInlCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → DualNumber ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (TrivSqZeroExt.inlCLM ℝ ℝ).comp (ContinuousLinearMap.proj i)

/-- Continuous `ℝ`-linear embedding of dual part `Fin 2 → ℝ` into `Fin 2 → DualNumber ℝ`. -/
noncomputable def dualVecInrCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → DualNumber ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (TrivSqZeroExt.inrCLM ℝ ℝ).comp (ContinuousLinearMap.proj i)

@[simp] theorem dualVecInlCLM_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    dualVecInlCLM u i = inl (u i) := rfl

@[simp] theorem dualVecInrCLM_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    dualVecInrCLM v i = inr (v i) := rfl

theorem dualVecMk_eq_inl_add_inr (u v : Fin 2 → ℝ) :
    dualVecMk u v = dualVecInlCLM u + dualVecInrCLM v := by
  ext i <;> simp

/-- Continuous `ℝ`-linear equivalence `Fin 2 → ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def finTwoToEuclid : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp] theorem finTwoToEuclid_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    finTwoToEuclid u i = u i := rfl

@[simp] theorem finTwoToEuclid_symm_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    finTwoToEuclid.symm u i = u i := rfl

/-! ### 2. Calculus Bridges on `DualNumber ℝ` and `Fin 2 → DualNumber ℝ` -/

theorem contDiffAt_dualNumber_iff {n : WithTop ℕ∞} {f : ℝ → DualNumber ℝ} {t : ℝ} :
    ContDiffAt ℝ n f t ↔
      ContDiffAt ℝ n (fun s ↦ (f s).fst) t ∧ ContDiffAt ℝ n (fun s ↦ (f s).snd) t := by
  refine ⟨fun hf ↦ ⟨dualFstCLM.contDiff.contDiffAt.comp t hf,
      dualSndCLM.contDiff.contDiffAt.comp t hf⟩, fun ⟨hf1, hf2⟩ ↦ ?_⟩
  have h : f = fun s ↦ (TrivSqZeroExt.inlCLM ℝ ℝ) (f s).fst +
      (TrivSqZeroExt.inrCLM ℝ ℝ) (f s).snd := by
    funext s; ext <;> simp
  rw [h]
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.contDiffAt.comp t hf1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.contDiffAt.comp t hf2)

theorem hasDerivAt_dualNumber_iff {f : ℝ → DualNumber ℝ} {z : DualNumber ℝ} {t : ℝ} :
    HasDerivAt f z t ↔
      HasDerivAt (fun s ↦ (f s).fst) z.fst t ∧ HasDerivAt (fun s ↦ (f s).snd) z.snd t := by
  refine ⟨fun h ↦ ⟨dualFstCLM.hasFDerivAt.comp_hasDerivAt t h,
      dualSndCLM.hasFDerivAt.comp_hasDerivAt t h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hf : f = fun s ↦ (TrivSqZeroExt.inlCLM ℝ ℝ) (f s).fst +
      (TrivSqZeroExt.inrCLM ℝ ℝ) (f s).snd := by
    funext s; ext <;> simp
  have hz : z = (TrivSqZeroExt.inlCLM ℝ ℝ) z.fst + (TrivSqZeroExt.inrCLM ℝ ℝ) z.snd := by
    ext <;> simp
  rw [hf, hz]
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2)

theorem hasDerivAt_dualNumber_add {a b : ℝ → DualNumber ℝ} {a' b' : DualNumber ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ a s + b s) (a' + b') t := by
  rw [hasDerivAt_dualNumber_iff] at ha hb ⊢
  exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem hasDerivAt_dualNumber_sub {a b : ℝ → DualNumber ℝ} {a' b' : DualNumber ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ a s - b s) (a' - b') t := by
  rw [hasDerivAt_dualNumber_iff] at ha hb ⊢
  exact ⟨ha.1.sub hb.1, ha.2.sub hb.2⟩

theorem hasDerivAt_dualNumber_mul {a b : ℝ → DualNumber ℝ} {a' b' : DualNumber ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ a s * b s) (a' * b t + a t * b') t := by
  rw [hasDerivAt_dualNumber_iff] at ha hb ⊢
  refine ⟨?_, ?_⟩
  · have hmul : HasDerivAt (fun s ↦ (a s).fst * (b s).fst)
        (a'.fst * (b t).fst + (a t).fst * b'.fst) t := ha.1.mul hb.1
    simpa only [fst_mul, fst_add] using hmul
  · have h1 := (ha.1.mul hb.2).add (ha.2.mul hb.1)
    have h1' : HasDerivAt (fun s ↦ (a s).fst * (b s).snd + (a s).snd * (b s).fst)
        (a'.fst * (b t).snd + (a t).fst * b'.snd +
          (a'.snd * (b t).fst + (a t).snd * b'.fst)) t := h1
    simpa only [DualNumber.snd_mul, snd_add] using h1'.congr_deriv (by ring)

theorem contDiffAt_dualVec_iff {n : WithTop ℕ∞} {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} :
    ContDiffAt ℝ n γ t ↔
      ContDiffAt ℝ n (dualVecReal ∘ γ) t ∧ ContDiffAt ℝ n (dualVecDual ∘ γ) t := by
  refine ⟨fun hγ ↦ ⟨dualVecRealCLM.contDiff.contDiffAt.comp t hγ,
      dualVecDualCLM.contDiff.contDiffAt.comp t hγ⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  have h : γ = fun s ↦ dualVecInlCLM (dualVecReal (γ s)) + dualVecInrCLM (dualVecDual (γ s)) := by
    funext s
    exact ((dualVecMk_eq_inl_add_inr (dualVecReal (γ s)) (dualVecDual (γ s))).symm.trans
      (dualVecMk_real_dual (γ s))).symm
  rw [h]
  exact (dualVecInlCLM.contDiff.contDiffAt.comp t hα).add
    (dualVecInrCLM.contDiff.contDiffAt.comp t hβ)

theorem hasDerivAt_dualVec_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {v : Fin 2 → DualNumber ℝ} {t : ℝ} :
    HasDerivAt γ v t ↔
      HasDerivAt (dualVecReal ∘ γ) (dualVecReal v) t ∧
        HasDerivAt (dualVecDual ∘ γ) (dualVecDual v) t := by
  refine ⟨fun h ↦ ⟨dualVecRealCLM.hasFDerivAt.comp_hasDerivAt t h,
      dualVecDualCLM.hasFDerivAt.comp_hasDerivAt t h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hγ : γ = fun s ↦ dualVecInlCLM (dualVecReal (γ s)) + dualVecInrCLM (dualVecDual (γ s)) := by
    funext s
    exact ((dualVecMk_eq_inl_add_inr (dualVecReal (γ s)) (dualVecDual (γ s))).symm.trans
      (dualVecMk_real_dual (γ s))).symm
  have hv : v = dualVecInlCLM (dualVecReal v) + dualVecInrCLM (dualVecDual v) :=
    ((dualVecMk_eq_inl_add_inr (dualVecReal v) (dualVecDual v)).symm.trans
      (dualVecMk_real_dual v)).symm
  rw [hγ, hv]
  exact (dualVecInlCLM.hasFDerivAt.comp_hasDerivAt t h1).add
    (dualVecInrCLM.hasFDerivAt.comp_hasDerivAt t h2)

theorem differentiableAt_dualVec_iff {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} :
    DifferentiableAt ℝ γ t ↔
      DifferentiableAt ℝ (dualVecReal ∘ γ) t ∧ DifferentiableAt ℝ (dualVecDual ∘ γ) t := by
  refine ⟨fun h ↦ ⟨(hasDerivAt_dualVec_iff.mp h.hasDerivAt).1.differentiableAt,
      (hasDerivAt_dualVec_iff.mp h.hasDerivAt).2.differentiableAt⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hhd : HasDerivAt γ (dualVecMk (deriv (dualVecReal ∘ γ) t) (deriv (dualVecDual ∘ γ) t)) t :=
    hasDerivAt_dualVec_iff.mpr ⟨h1.hasDerivAt, h2.hasDerivAt⟩
  exact hhd.differentiableAt

@[simp] theorem deriv_dualVecReal {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (dualVecReal ∘ γ) t = dualVecReal (deriv γ t) :=
  (hasDerivAt_dualVec_iff.mp hγ.hasDerivAt).1.deriv

@[simp] theorem deriv_dualVecDual {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (dualVecDual ∘ γ) t = dualVecDual (deriv γ t) :=
  (hasDerivAt_dualVec_iff.mp hγ.hasDerivAt).2.deriv

theorem deriv_dualVec_comp_eq {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (dualVecReal ∘ γ)) t = dualVecReal (deriv (deriv γ) t) ∧
      deriv (deriv (dualVecDual ∘ γ)) t = dualVecDual (deriv (deriv γ) t) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hd1 : deriv (dualVecReal ∘ γ) =ᶠ[𝓝 t] dualVecReal ∘ deriv γ := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_dualVecReal ((hs.of_le h1le2).differentiableAt one_ne_zero)
  have hd2 : deriv (dualVecDual ∘ γ) =ᶠ[𝓝 t] dualVecDual ∘ deriv γ := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_dualVecDual ((hs.of_le h1le2).differentiableAt one_ne_zero)
  have hdd := ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  exact ⟨hd1.deriv_eq.trans (deriv_dualVecReal hdd), hd2.deriv_eq.trans (deriv_dualVecDual hdd)⟩

theorem deriv3_dualVec_comp_eq {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (deriv (dualVecReal ∘ γ))) t = dualVecReal (deriv (deriv (deriv γ)) t) ∧
      deriv (deriv (deriv (dualVecDual ∘ γ))) t = dualVecDual (deriv (deriv (deriv γ)) t) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hd1 : deriv (deriv (dualVecReal ∘ γ)) =ᶠ[𝓝 t] dualVecReal ∘ deriv (deriv γ) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact (deriv_dualVec_comp_eq (hs.of_le h2le3)).1
  have hd2 : deriv (deriv (dualVecDual ∘ γ)) =ᶠ[𝓝 t] dualVecDual ∘ deriv (deriv γ) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact (deriv_dualVec_comp_eq (hs.of_le h2le3)).2
  have hddd := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero)
  exact ⟨hd1.deriv_eq.trans (deriv_dualVecReal hddd), hd2.deriv_eq.trans (deriv_dualVecDual hddd)⟩

@[simp] theorem fst_deriv_dualNumber {f : ℝ → DualNumber ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    (deriv f t).fst = deriv (fun s ↦ (f s).fst) t :=
  (dualFstCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm

@[simp] theorem snd_deriv_dualNumber {f : ℝ → DualNumber ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    (deriv f t).snd = deriv (fun s ↦ (f s).snd) t :=
  (dualSndCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv.symm

theorem hasDerivAt_dual_smul {a : ℝ → DualNumber ℝ} {v : ℝ → Fin 2 → DualNumber ℝ}
    {a' : DualNumber ℝ} {v' : Fin 2 → DualNumber ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ a s • v s) (a' • v t + a t • v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hvi : HasDerivAt (fun s ↦ v s i) (v' i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      i).hasFDerivAt.comp_hasDerivAt t hv
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] using hasDerivAt_dualNumber_mul ha hvi

/-! ### 3. Planar and Dual Determinants, $SL(2, \mathbb{D})$, and Cramer Expansion -/

/-- Planar determinant `u 0 * v 1 - u 1 * v 0` on `Fin 2 → ℝ`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

@[simp] theorem det2_apply (u v : Fin 2 → ℝ) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

theorem det2_eq_planarDetForm (u v : Fin 2 → ℝ) :
    det2 u v = Affine.planarDetForm ![finTwoToEuclid u, finTwoToEuclid v] := by
  rw [Affine.planarDetForm_apply, det2]
  rfl

theorem det2_self (u : Fin 2 → ℝ) : det2 u u = 0 := by simp [det2]; ring

theorem det2_swap (u v : Fin 2 → ℝ) : det2 v u = -det2 u v := by simp [det2]; ring

theorem det2_add_left (u₁ u₂ v : Fin 2 → ℝ) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

theorem det2_add_right (u v₁ v₂ : Fin 2 → ℝ) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

theorem det2_smul_left (c : ℝ) (u v : Fin 2 → ℝ) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

theorem det2_smul_right (c : ℝ) (u v : Fin 2 → ℝ) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

theorem hasDerivAt_det2 {u v : ℝ → Fin 2 → ℝ} {u' v' : Fin 2 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ det2 (u s) (v s)) (det2 u' (v t) + det2 (u t) v') t := by
  have hu0 : HasDerivAt (fun s ↦ u s 0) (u' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
      hu
  have hu1 : HasDerivAt (fun s ↦ u s 1) (u' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
      hu
  have hv0 : HasDerivAt (fun s ↦ v s 0) (v' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
      hv
  have hv1 : HasDerivAt (fun s ↦ v s 1) (v' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
      hv
  have h1 : HasDerivAt (fun s ↦ u s 0 * v s 1) (u' 0 * v t 1 + u t 0 * v' 1) t := hu0.mul hv1
  have h2 : HasDerivAt (fun s ↦ u s 1 * v s 0) (u' 1 * v t 0 + u t 1 * v' 0) t := hu1.mul hv0
  have hd := h1.sub h2
  exact hd.congr_deriv (by simp only [det2_apply]; ring)

/-- Dual determinant `u 0 * v 1 - u 1 * v 0` on `Fin 2 → DualNumber ℝ`. -/
def dualDet (u v : Fin 2 → DualNumber ℝ) : DualNumber ℝ := u 0 * v 1 - u 1 * v 0

@[simp] theorem dualDet_apply (u v : Fin 2 → DualNumber ℝ) :
    dualDet u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp] theorem fst_dualDet (u v : Fin 2 → DualNumber ℝ) :
    (dualDet u v).fst = det2 (dualVecReal u) (dualVecReal v) := by
  simp [dualDet, det2]

theorem snd_dualDet (u v : Fin 2 → DualNumber ℝ) :
    (dualDet u v).snd =
      det2 (dualVecReal u) (dualVecDual v) + det2 (dualVecDual u) (dualVecReal v) := by
  simp [dualDet, det2]; ring

theorem dualDet_self (u : Fin 2 → DualNumber ℝ) : dualDet u u = 0 := by
  simp [dualDet]; ring

theorem dualDet_swap (u v : Fin 2 → DualNumber ℝ) : dualDet v u = -dualDet u v := by
  simp [dualDet]; ring

theorem dualDet_add_left (u₁ u₂ v : Fin 2 → DualNumber ℝ) :
    dualDet (u₁ + u₂) v = dualDet u₁ v + dualDet u₂ v := by
  simp [dualDet]; ring

theorem dualDet_add_right (u v₁ v₂ : Fin 2 → DualNumber ℝ) :
    dualDet u (v₁ + v₂) = dualDet u v₁ + dualDet u v₂ := by
  simp [dualDet]; ring

theorem dualDet_smul_left (c : DualNumber ℝ) (u v : Fin 2 → DualNumber ℝ) :
    dualDet (c • u) v = c * dualDet u v := by
  simp [dualDet]; ring

theorem dualDet_smul_right (c : DualNumber ℝ) (u v : Fin 2 → DualNumber ℝ) :
    dualDet u (c • v) = c * dualDet u v := by
  simp [dualDet]; ring

theorem dualDet_matrix_mulVec (A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ))
    (u v : Fin 2 → DualNumber ℝ) :
    dualDet (A *ᵥ u) (A *ᵥ v) = A.det * dualDet u v := by
  simp only [dualDet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Invariance of `dualDet` under the special linear group `SL(2, 𝔻)`. -/
theorem dualDet_specialLinearGroup_mulVec
    (A : Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)) (u v : Fin 2 → DualNumber ℝ) :
    dualDet ((A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ u)
      ((A : Matrix (Fin 2) (Fin 2) (DualNumber ℝ)) *ᵥ v) = dualDet u v := by
  rw [dualDet_matrix_mulVec, A.prop, one_mul]

/-- Real Cramer expansion: if `det2 u v = 1`, then `w = det2 w v • u + det2 u w • v`. -/
theorem cramer_real_expansion {u v : Fin 2 → ℝ} (huv : det2 u v = 1) (w : Fin 2 → ℝ) :
    w = det2 w v • u + det2 u w • v := by
  have h0 : w 0 = (det2 w v • u + det2 u w • v) 0 := by
    have h := congrArg (· * w 0) huv
    simp only [det2_apply, one_mul] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, det2_apply]
    linarith
  have h1 : w 1 = (det2 w v • u + det2 u w • v) 1 := by
    have h := congrArg (· * w 1) huv
    simp only [det2_apply, one_mul] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, det2_apply]
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Dual Cramer expansion: if `dualDet u v = 1`, then `w = dualDet w v • u + dualDet u w • v`. -/
theorem cramer_dual_expansion {u v : Fin 2 → DualNumber ℝ} (huv : dualDet u v = 1)
    (w : Fin 2 → DualNumber ℝ) :
    w = dualDet w v • u + dualDet u w • v := by
  have h0 : dualDet w v * u 0 + dualDet u w * v 0 = (u 0 * v 1 - u 1 * v 0) * w 0 := by
    simp only [dualDet_apply]; ring
  have h1 : dualDet w v * u 1 + dualDet u w * v 1 = (u 0 * v 1 - u 1 * v 0) * w 1 := by
    simp only [dualDet_apply]; ring
  have huv' : u 0 * v 1 - u 1 * v 0 = 1 := huv
  ext i
  · fin_cases i
    · have := congrArg TrivSqZeroExt.fst (h0.trans (by rw [huv', one_mul]))
      simpa using this.symm
    · have := congrArg TrivSqZeroExt.fst (h1.trans (by rw [huv', one_mul]))
      simpa using this.symm
  · fin_cases i
    · have := congrArg TrivSqZeroExt.snd (h0.trans (by rw [huv', one_mul]))
      simpa using this.symm
    · have := congrArg TrivSqZeroExt.snd (h1.trans (by rw [huv', one_mul]))
      simpa using this.symm

theorem hasDerivAt_dualDet {u v : ℝ → Fin 2 → DualNumber ℝ} {u' v' : Fin 2 → DualNumber ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dualDet (u s) (v s)) (dualDet u' (v t) + dualDet (u t) v') t := by
  have hu0 : HasDerivAt (fun s ↦ u s 0) (u' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hu
  have hu1 : HasDerivAt (fun s ↦ u s 1) (u' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      1).hasFDerivAt.comp_hasDerivAt t hu
  have hv0 : HasDerivAt (fun s ↦ v s 0) (v' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hv
  have hv1 : HasDerivAt (fun s ↦ v s 1) (v' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      1).hasFDerivAt.comp_hasDerivAt t hv
  have hd := hasDerivAt_dualNumber_sub
    (hasDerivAt_dualNumber_mul hu0 hv1) (hasDerivAt_dualNumber_mul hu1 hv0)
  simpa only [dualDet_apply] using hd.congr_deriv (by ring)

/-! ### 4. Dual Cube Root, Square Root, Inverse, and Lorentz-Minkowski Bilinear Form -/

/-- Dual cube root `(x + ε y)^{1/3} = x^{1/3} + ε y / (3 x^{2/3})` for `x ≠ 0`. -/
noncomputable def dualCbrt (z : DualNumber ℝ) : DualNumber ℝ :=
  (Real.signedCbrt z.fst, z.snd / (3 * (Real.signedCbrt z.fst) ^ 2))

@[simp] theorem fst_dualCbrt (z : DualNumber ℝ) : (dualCbrt z).fst = Real.signedCbrt z.fst := rfl
@[simp] theorem snd_dualCbrt (z : DualNumber ℝ) :
    (dualCbrt z).snd = z.snd / (3 * (Real.signedCbrt z.fst) ^ 2) := rfl

theorem dualCbrt_pow_three {z : DualNumber ℝ} (hz : z.fst ≠ 0) :
    (dualCbrt z) ^ 3 = z := by
  have hc : Real.signedCbrt z.fst ≠ 0 := by rwa [ne_eq, Real.signedCbrt_eq_zero_iff]
  have h3 : 3 * Real.signedCbrt z.fst ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)
  ext
  · rw [pow_succ, pow_succ, pow_one, fst_mul, fst_mul, fst_dualCbrt, ← pow_two, ← pow_succ,
      Real.signedCbrt_pow_three]
  · rw [pow_succ, pow_succ, pow_one, DualNumber.snd_mul, DualNumber.snd_mul, fst_mul,
      fst_dualCbrt, snd_dualCbrt]
    field_simp
    ring

/-- Dual square root `√(x + ε y) = √x + ε y / (2 √x)` for `x > 0`. -/
noncomputable def dualSqrt (z : DualNumber ℝ) : DualNumber ℝ :=
  (Real.sqrt z.fst, z.snd / (2 * Real.sqrt z.fst))

@[simp] theorem fst_dualSqrt (z : DualNumber ℝ) : (dualSqrt z).fst = Real.sqrt z.fst := rfl
@[simp] theorem snd_dualSqrt (z : DualNumber ℝ) :
    (dualSqrt z).snd = z.snd / (2 * Real.sqrt z.fst) := rfl

theorem dualSqrt_sq {z : DualNumber ℝ} (hz : 0 < z.fst) :
    (dualSqrt z) ^ 2 = z := by
  have hs : Real.sqrt z.fst ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  ext
  · rw [sq, fst_mul, fst_dualSqrt, Real.mul_self_sqrt hz.le]
  · rw [sq, DualNumber.snd_mul, fst_dualSqrt, snd_dualSqrt]
    field_simp
    ring

/-- Algebraic inverse `(x + ε y)⁻¹ = x⁻¹ - ε y / x²` in `DualNumber ℝ` for `x ≠ 0`. -/
noncomputable def dualInv (z : DualNumber ℝ) : DualNumber ℝ :=
  (z.fst⁻¹, -z.snd / z.fst ^ 2)

@[simp] theorem fst_dualInv (z : DualNumber ℝ) : (dualInv z).fst = z.fst⁻¹ := rfl
@[simp] theorem snd_dualInv (z : DualNumber ℝ) : (dualInv z).snd = -z.snd / z.fst ^ 2 := rfl

theorem mul_dualInv {z : DualNumber ℝ} (hz : z.fst ≠ 0) : z * dualInv z = 1 := by
  ext
  · rw [fst_mul, fst_dualInv, fst_one, mul_inv_cancel₀ hz]
  · rw [DualNumber.snd_mul, fst_dualInv, snd_dualInv, snd_one]
    field_simp
    ring

theorem dualInv_mul {z : DualNumber ℝ} (hz : z.fst ≠ 0) : dualInv z * z = 1 := by
  rw [mul_comm, mul_dualInv hz]

/-- Dual Lorentz-Minkowski bilinear pairing `⟨u, v⟩ = u₀ v₀ - u₁ v₁` on `Fin 2 → DualNumber ℝ`. -/
def dualMinkowski (u v : Fin 2 → DualNumber ℝ) : DualNumber ℝ :=
  u 0 * v 0 - u 1 * v 1

@[simp] theorem dualMinkowski_apply (u v : Fin 2 → DualNumber ℝ) :
    dualMinkowski u v = u 0 * v 0 - u 1 * v 1 := rfl

@[simp] theorem fst_dualMinkowski (u v : Fin 2 → DualNumber ℝ) :
    (dualMinkowski u v).fst =
      LinearMap.BilinForm.minkowskiFinTwoBilin (dualVecReal u) (dualVecReal v) := by
  simp [dualMinkowski]

theorem snd_dualMinkowski (u v : Fin 2 → DualNumber ℝ) :
    (dualMinkowski u v).snd =
      LinearMap.BilinForm.minkowskiFinTwoBilin (dualVecReal u) (dualVecDual v) +
        LinearMap.BilinForm.minkowskiFinTwoBilin (dualVecDual u) (dualVecReal v) := by
  simp [dualMinkowski]
  ring

theorem dualMinkowski_comm (u v : Fin 2 → DualNumber ℝ) :
    dualMinkowski u v = dualMinkowski v u := by
  simp [dualMinkowski, mul_comm]

theorem dualMinkowski_smul_left (c : DualNumber ℝ) (u v : Fin 2 → DualNumber ℝ) :
    dualMinkowski (c • u) v = c * dualMinkowski u v := by
  simp [dualMinkowski]; ring

theorem dualMinkowski_smul_right (c : DualNumber ℝ) (u v : Fin 2 → DualNumber ℝ) :
    dualMinkowski u (c • v) = c * dualMinkowski u v := by
  simp [dualMinkowski]; ring

theorem dualMinkowski_add_left (u₁ u₂ v : Fin 2 → DualNumber ℝ) :
    dualMinkowski (u₁ + u₂) v = dualMinkowski u₁ v + dualMinkowski u₂ v := by
  simp [dualMinkowski]; ring

theorem hasDerivAt_dualMinkowski {u v : ℝ → Fin 2 → DualNumber ℝ}
    {u' v' : Fin 2 → DualNumber ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ dualMinkowski (u s) (v s))
      (dualMinkowski u' (v t) + dualMinkowski (u t) v') t := by
  have hu0 : HasDerivAt (fun s ↦ u s 0) (u' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hu
  have hu1 : HasDerivAt (fun s ↦ u s 1) (u' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      1).hasFDerivAt.comp_hasDerivAt t hu
  have hv0 : HasDerivAt (fun s ↦ v s 0) (v' 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hv
  have hv1 : HasDerivAt (fun s ↦ v s 1) (v' 1) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ DualNumber ℝ)
      1).hasFDerivAt.comp_hasDerivAt t hv
  have hd := hasDerivAt_dualNumber_sub
    (hasDerivAt_dualNumber_mul hu0 hv0) (hasDerivAt_dualNumber_mul hu1 hv1)
  simpa only [dualMinkowski_apply] using hd.congr_deriv (by ring)

/-! ### 5. Integration and Constancy Lemmas on Open Convex Subsets of `ℝ` -/

/-- A function with zero derivative everywhere on a nonempty open convex `I : Set ℝ` is constant
on `I`. -/
theorem eq_of_hasDerivAt_zero_on_open_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {f : ℝ → E}
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  refine hI_conv.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen hI_open hs]
  ext
  simp [(hf s hs).deriv]

/-- Continuous functions on an open convex set `I : Set ℝ` admit antiderivatives on `I`. -/
theorem exists_antideriv_on_open_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {f : ℝ → E} (hf : ContinuousOn f I) :
    ∃ F : ℝ → E, F t₀ = 0 ∧ ∀ s ∈ I, HasDerivAt F (f s) s := by
  refine ⟨fun s ↦ ∫ t in t₀..s, f t, intervalIntegral.integral_same, fun s hs ↦ ?_⟩
  have hcont : ContinuousAt f s := (hf s hs).continuousAt (hI_open.mem_nhds hs)
  have hint_t0 : IntervalIntegrable f volume t₀ s :=
    (hf.mono (hI_conv.ordConnected.uIcc_subset ht₀ hs)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint_t0
    (hf.stronglyMeasurableAtFilter hI_open s hs) hcont

end Papers.arxiv_2512_01593
