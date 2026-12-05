module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Papers.arxiv_2512_18486.PaperVectorHarmonics

import PaperLib.Analysis.Electromagnetism.RadialPushforward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multipole Curl and Double-Curl Helmholtz Calculus on $\mathbb{R}^3 \setminus \{0\}$

Formalizes the genuine 3D Cartesian Fréchet smoothness, curl, and double-curl Helmholtz identities
for outgoing spherical Hankel multipole modes $h_l^{(1)}(k \|x\|_2) \mathbf{X}_{lm}(\hat{x})$ on
$\mathbb{R}^3 \setminus \{0\}$.

## Main declarations

* `Papers.arxiv_2512_18486.curl3DC_cross_grad3DC_solidHarmonicEval`:
  $\nabla \times (x \times \nabla \Phi_l^m(x)) = -(l + 1) \nabla \Phi_l^m(x)$.
* `Papers.arxiv_2512_18486.contDiffAt_sphericalHankel1_norm`,
  `Papers.arxiv_2512_18486.contDiffAt_paperVectorHarmonicX`,
  `Papers.arxiv_2512_18486.contDiffAt_curl_sphericalHankel1_X`:
  $C^\infty$ smoothness away from $0$.
* `Papers.arxiv_2512_18486.curl3DC_radial_mul_paperVectorHarmonicX`:
  radial-factor curl formula $\nabla \times (f(r)\mathbf{X}_{lm})$.
* `Papers.arxiv_2512_18486.curl3DC_sphericalHankel1_paperVectorHarmonicX`:
  exact curl $\nabla \times (h_l^{(1)}(kr)\mathbf{X}_{lm})$ in $(\mathbf{Z}_{lm},
  \mathbf{Y}_{lm})$.
* `Papers.arxiv_2512_18486.curl3DC_curl3DC_sphericalHankel1_paperVectorHarmonicX`:
  double-curl Helmholtz identity $\nabla \times \nabla \times (h_l^{(1)}(kr)\mathbf{X}_{lm}) =
  k^2 h_l^{(1)}(kr)\mathbf{X}_{lm}$.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`),
`\label{sec:multipole}` (lines 145--190), supplying the 3D Fréchet calculus underlying Eqs.
`(eq:E-Jackson)`, `(eq:H-Jackson)`, `(eq:E-expanded)`, and `(eq:H-expanded)`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter Metric Set SphericalHarmonic
open scoped ContDiff Matrix Real Topology

private lemma partialDerivC_realToComplexVec (i j : Fin 3) (x : Vec3R) :
    partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if i = j then 1 else 0 := by
  let L : Vec3R →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
  change fderiv ℝ L x (stdBasisR i) = _
  rw [L.hasFDerivAt.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, stdBasisR_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma curl3DC_realToComplexVec (x : Vec3R) : curl3DC realToComplexVec x = 0 := by
  ext i; fin_cases i <;>
    simp [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two,
      partialDerivC_realToComplexVec]

private lemma differentiableAt_eval_mvPoly (p : MvPolynomial (Fin 3) ℂ) (y : Vec3R) :
    DifferentiableAt ℝ (fun z ↦ MvPolynomial.eval (realToComplexVec z) p) y := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ha hb => simpa [map_add] using ha.fun_add hb
  | mul_X _ k hk =>
    have hdk : DifferentiableAt ℝ (fun z : Vec3R ↦ (z k : ℂ)) y :=
      Complex.ofRealCLM.differentiableAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).differentiableAt
    simpa [map_mul, MvPolynomial.eval_X, realToComplexVec_apply] using hk.fun_mul hdk

private lemma solidHarmonicEval_pderiv_homog_euler (l : ℕ) (m : ℤ) (i : Fin 3) (x : Vec3R) :
    realToComplexVec x ⬝ᵥ grad3DC (partialDerivC i (solidHarmonicEval l m)) x =
      ((l - 1 : ℕ) : ℂ) * partialDerivC i (solidHarmonicEval l m) x := by
  have heuler := congrArg (MvPolynomial.eval (realToComplexVec x))
    (MvPolynomial.IsHomogeneous.pderiv (i := i)
      (mem_complexHarmonicHomog3D_iff.mp (solidHarmonicPoly3D_mem_complexHarmonicHomog3D l m)).1
      ).sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at heuler
  have hfun (j : Fin 3) : partialDerivC j (partialDerivC i (solidHarmonicEval l m)) x =
      MvPolynomial.eval (realToComplexVec x)
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (solidHarmonicPoly3D l m))) := by
    have hpi : partialDerivC i (solidHarmonicEval l m) = fun y ↦
        MvPolynomial.eval (realToComplexVec y) (MvPolynomial.pderiv i (solidHarmonicPoly3D l m)) :=
      funext (partialDerivC_solidHarmonicEval l m i)
    rw [hpi, partialDerivC_def]
    let p := MvPolynomial.pderiv i (solidHarmonicPoly3D l m)
    have hpd : ∀ (y : Vec3R), partialDerivC j (fun z ↦ MvPolynomial.eval (realToComplexVec z) p) y =
        MvPolynomial.eval (realToComplexVec y) (MvPolynomial.pderiv j p) := by
      intro y
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb =>
        simpa [map_add, partialDerivC_add (differentiableAt_eval_mvPoly a y)
          (differentiableAt_eval_mvPoly b y)] using congrArg₂ (· + ·) ha hb
      | mul_X a k ha =>
        have hdk : DifferentiableAt ℝ (fun z : Vec3R ↦ (z k : ℂ)) y :=
          Complex.ofRealCLM.differentiableAt.comp y
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).differentiableAt
        have hmul : (fun z ↦ MvPolynomial.eval (realToComplexVec z) (a * MvPolynomial.X k)) =
            fun z ↦ MvPolynomial.eval (realToComplexVec z) a * (z k : ℂ) := by
          ext z; simp
        rw [hmul, partialDerivC_smul_field (differentiableAt_eval_mvPoly a y) hdk j, ha,
          partialDerivC_realToComplexVec j k y, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases hjk : j = k
        · subst hjk; simp [mul_comm]
        · simp [hjk, Ne.symm hjk]
    exact hpd x
  simpa [dotProduct, grad3DC_apply, hfun, partialDerivC_solidHarmonicEval] using heuler

private lemma contDiff_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (grad3DC (solidHarmonicEval l m)) :=
  contDiff_pi.mpr fun j ↦ by
    have hfn : (fun y ↦ grad3DC (solidHarmonicEval l m) y j) =
        fun y ↦ fderiv ℝ (solidHarmonicEval l m) y (stdBasisR j) := by rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR j)).contDiff.comp
      ((contDiff_solidHarmonicEval l m).fderiv_right le_top)

private lemma contDiff_cross_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) :
    ContDiff ℝ ⊤ (fun y ↦ realToComplexVec y ⨯₃ grad3DC (solidHarmonicEval l m) y) := by
  have hy (j : Fin 3) : ContDiff ℝ ⊤ (fun y : Vec3R ↦ (y j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  have hf (j : Fin 3) : ContDiff ℝ ⊤ (fun y ↦ grad3DC (solidHarmonicEval l m) y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp
      (contDiff_grad3DC_solidHarmonicEval l m)
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only [cross_apply, realToComplexVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  · exact ((hy 1).mul (hf 2)).sub ((hy 2).mul (hf 1))
  · exact ((hy 2).mul (hf 0)).sub ((hy 0).mul (hf 2))
  · exact ((hy 0).mul (hf 1)).sub ((hy 1).mul (hf 0))

/-- Exact vector calculus identity on $\mathbb{R}^3$ for solid harmonics $\Phi_l^m$:
$\nabla \times (x \times \nabla \Phi_l^m(x)) = -(l + 1) \nabla \Phi_l^m(x)$. -/
theorem curl3DC_cross_grad3DC_solidHarmonicEval (l : ℕ) (m : ℤ) (x : Vec3R) :
    curl3DC (fun y ↦ realToComplexVec y ⨯₃ grad3DC (solidHarmonicEval l m) y) x =
      -((l : ℂ) + 1) • grad3DC (solidHarmonicEval l m) x := by
  let F : Vec3R → Vec3C := grad3DC (solidHarmonicEval l m)
  have hFd (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp
      (contDiff_grad3DC_solidHarmonicEval l m)).differentiable (by simp) x
  have hyd (j : Fin 3) : DifferentiableAt ℝ (fun y : Vec3R ↦ (y j : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  have hp_prod (i j k : Fin 3) :
      partialDerivC i (fun y ↦ (y j : ℂ) * F y k - (y k : ℂ) * F y j) x =
        (if i = j then 1 else 0) * F x k + (x j : ℂ) * partialDerivC i (fun y ↦ F y k) x -
          ((if i = k then 1 else 0) * F x j + (x k : ℂ) * partialDerivC i (fun y ↦ F y j) x) := by
    rw [partialDerivC_sub ((hyd j).fun_mul (hFd k)) ((hyd k).fun_mul (hFd j)),
      partialDerivC_smul_field (hyd j) (hFd k), partialDerivC_smul_field (hyd k) (hFd j),
      partialDerivC_realToComplexVec i j x, partialDerivC_realToComplexVec i k x]
  have hdiv : div3DC F x = 0 := div3DC_grad3DC_solidHarmonicEval l m x
  rw [div3DC_def, Fin.sum_univ_three] at hdiv
  have heul (i : Fin 3) := solidHarmonicEval_pderiv_homog_euler l m i x
  simp only [dotProduct, grad3DC_apply, realToComplexVec_apply, Fin.sum_univ_three] at heul
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hF0 : F = 0 := by
      have hconst : solidHarmonicEval 0 m = fun _ ↦ solidHarmonicEval 0 m 0 :=
        funext fun y ↦ by simpa using (solidHarmonicEval_smul 0 m 0 y).symm
      ext y j
      change partialDerivC j (solidHarmonicEval 0 m) y = 0
      rw [hconst, partialDerivC_def]; simp
    simp [F, hF0]
  · have hlcast : ((l - 1 : ℕ) : ℂ) + 2 = (l : ℂ) + 1 := by
      rw [Nat.cast_sub hl]; push_cast; ring
    change curl3DC (fun y ↦ realToComplexVec y ⨯₃ F y) x = -((l : ℂ) + 1) • F x
    have heulF (j : Fin 3) : (x 0 : ℂ) * partialDerivC 0 (fun y ↦ F y j) x +
        (x 1 : ℂ) * partialDerivC 1 (fun y ↦ F y j) x +
        (x 2 : ℂ) * partialDerivC 2 (fun y ↦ F y j) x = ((l - 1 : ℕ) : ℂ) * F x j := heul j
    ext i; fin_cases i <;> dsimp
    · rw [show (fun y ↦ (realToComplexVec y ⨯₃ F y) 2) = fun y ↦
          (y 0 : ℂ) * F y 1 - (y 1 : ℂ) * F y 0 from by ext y; rfl,
        show (fun y ↦ (realToComplexVec y ⨯₃ F y) 1) = fun y ↦
          (y 2 : ℂ) * F y 0 - (y 0 : ℂ) * F y 2 from by ext y; rfl,
        hp_prod, hp_prod]
      norm_num
      linear_combination (x 0 : ℂ) * hdiv - heulF 0 - F x 0 * hlcast
    · rw [show (fun y ↦ (realToComplexVec y ⨯₃ F y) 0) = fun y ↦
          (y 1 : ℂ) * F y 2 - (y 2 : ℂ) * F y 1 from by ext y; rfl,
        show (fun y ↦ (realToComplexVec y ⨯₃ F y) 2) = fun y ↦
          (y 0 : ℂ) * F y 1 - (y 1 : ℂ) * F y 0 from by ext y; rfl,
        hp_prod, hp_prod]
      norm_num
      linear_combination (x 1 : ℂ) * hdiv - heulF 1 - F x 1 * hlcast
    · rw [show (fun y ↦ (realToComplexVec y ⨯₃ F y) 1) = fun y ↦
          (y 2 : ℂ) * F y 0 - (y 0 : ℂ) * F y 2 from by ext y; rfl,
        show (fun y ↦ (realToComplexVec y ⨯₃ F y) 0) = fun y ↦
          (y 1 : ℂ) * F y 2 - (y 2 : ℂ) * F y 1 from by ext y; rfl,
        hp_prod, hp_prod]
      norm_num
      linear_combination (x 2 : ℂ) * hdiv - heulF 2 - F x 2 * hlcast

private lemma cross_grad3DC_solidHarmonicEval_eq (l : ℕ) (m : ℤ) {y : Vec3R} (hy : y ≠ 0)
    (hl : 1 ≤ l) :
    realToComplexVec y ⨯₃ grad3DC (solidHarmonicEval l m) y =
      ((euclidNormR y : ℂ) ^ l * (degreeFactor l : ℂ)) •
        vectorHarmonicV (sphericalAngularHarmonic l m) y := by
  have hy_eq : y = euclidNormR y • unitRadialNormal y := (euclidNormR_smul_unitRadialNormal y).symm
  have hgrad : grad3DC (solidHarmonicEval l m) y =
      (euclidNormR y : ℂ) ^ (l - 1) • grad3DC (solidHarmonicEval l m) (unitRadialNormal y) := by
    conv_lhs => rw [hy_eq, grad3DC_solidHarmonicEval_smul]
  have hgrad2 : grad3DC (solidHarmonicEval l m) (unitRadialNormal y) =
      (sphericalAngularHarmonic l m).surfGrad y +
        ((l : ℂ) * solidHarmonicEval l m (unitRadialNormal y)) •
          realToComplexVec (unitRadialNormal y) := by
    rw [sphericalAngularHarmonic_surfGrad_of_ne_zero l m hy, sub_add_cancel]
  have hdeg : (degreeFactor l : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hl
  rw [hgrad, hgrad2]
  conv_lhs => arg 1; rw [hy_eq, realToComplexVec_smul]
  have hpow : (euclidNormR y : ℂ) * (euclidNormR y : ℂ) ^ (l - 1) = (euclidNormR y : ℂ) ^ l := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  rw [LinearMap.map_smul₂, LinearMap.map_smul, LinearMap.map_add, LinearMap.map_smul,
    cross_self, smul_zero, add_zero, smul_smul, hpow, vectorHarmonicV_def, vectorHarmonicU_def,
    sphericalAngularHarmonic_degree, LinearMap.map_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hdeg, mul_one]

/-- Smoothness ($C^\infty$) of $y \mapsto h_l^{(1)}(k \|y\|_2)$ away from the origin. -/
theorem contDiffAt_sphericalHankel1_norm (l : ℕ) {k : ℂ} (hk : k ≠ 0) {x : Vec3R}
    (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y ↦ Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ))) x := by
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  have hpoly : ContDiff ℂ ⊤ (Complex.hankelPolyFactor l) := by
    have hexp : ContDiff ℂ ⊤ (fun z : ℂ ↦ (-Complex.I) ^ (l + 1) * Complex.exp (Complex.I * z)) :=
      contDiff_const.mul (contDiff_const.mul contDiff_id).cexp
    have hsum : ContDiff ℂ ⊤ (fun z : ℂ ↦ ∑ j ∈ Finset.range (l + 1),
        ((Complex.hankelCoeff l j : ℂ) / (2 : ℂ) ^ j) * Complex.I ^ j * z ^ (l - j)) :=
      ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (l - j))
    exact hexp.mul hsum
  have harg : ContDiffAt ℝ ⊤ (fun y : Vec3R ↦ k * (euclidNormR y : ℂ)) x :=
    (contDiffAt_const (c := k)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x (contDiffAt_euclidNormR hx))
  have hz : k * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hk (Complex.ofReal_ne_zero.mpr hr)
  have hdiv : ContDiffAt ℝ ⊤ (fun y : Vec3R ↦
      Complex.hankelPolyFactor l (k * (euclidNormR y : ℂ)) *
        ((k * (euclidNormR y : ℂ)) ^ (l + 1))⁻¹) x :=
    ((hpoly.restrict_scalars ℝ).comp_contDiffAt x harg).mul
      ((harg.pow (l + 1)).inv (pow_ne_zero (l + 1) hz))
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hyz : k * (euclidNormR y : ℂ) ≠ 0 :=
    mul_ne_zero hk (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne')
  rw [← div_eq_mul_inv, Complex.sphericalHankel1_eq_hankelPolyFactor_div l hyz]

/-- Smoothness ($C^\infty$) of `paperVectorHarmonicX l m` away from the origin. -/
theorem contDiffAt_paperVectorHarmonicX (l : ℕ) (m : ℤ) {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (paperVectorHarmonicX l m) x := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h0 : paperVectorHarmonicX 0 m = 0 := by
      ext y i; simp [vectorHarmonicV_def, vectorHarmonicU_def]
    rw [h0]; exact contDiffAt_const
  · let W : Vec3R → Vec3C := fun y ↦ realToComplexVec y ⨯₃ grad3DC (solidHarmonicEval l m) y
    have hnorm : ContDiffAt ℝ ⊤
        (fun y : Vec3R ↦ (euclidNormR y : ℂ) ^ l * (degreeFactor l : ℂ)) x :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffAt x (contDiffAt_euclidNormR hx)).pow l).mul
        contDiffAt_const
    have hne : (euclidNormR x : ℂ) ^ l * (degreeFactor l : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero l (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hx).ne'))
        (degreeFactor_cast_ne_zero hl)
    have hcd : ContDiffAt ℝ ⊤ (fun y ↦ Complex.I •
        (((euclidNormR y : ℂ) ^ l * (degreeFactor l : ℂ))⁻¹ • W y)) x :=
      (contDiffAt_const (c := Complex.I)).smul
        ((hnorm.inv hne).smul (contDiff_cross_grad3DC_solidHarmonicEval l m).contDiffAt)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hyne : (euclidNormR y : ℂ) ^ l * (degreeFactor l : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero l (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne'))
        (degreeFactor_cast_ne_zero hl)
    rw [paperVectorHarmonicX_def]
    dsimp only [W]
    rw [cross_grad3DC_solidHarmonicEval_eq l m hy hl, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hyne, mul_one]

/-- Smoothness ($C^\infty$) of $\nabla \times (h_l^{(1)}(k\|\cdot\|_2) \mathbf{X}_{lm})$ away from
the origin. -/
theorem contDiffAt_curl_sphericalHankel1_X (l : ℕ) (m : ℤ) {k : ℂ} (hk : k ≠ 0)
    {x : Vec3R} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (curl3DC (fun y ↦
      Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y)) x := by
  let U : Vec3R → Vec3C := fun y ↦
    Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y
  have hcd : ContDiffAt ℝ ⊤ U x :=
    (contDiffAt_sphericalHankel1_norm l hk hx).smul (contDiffAt_paperVectorHarmonicX l m hx)
  have hcomp (i j : Fin 3) : ContDiffAt ℝ ⊤ (fun y ↦ partialDerivC i (fun z ↦ U z j) y) x := by
    have hproj : ContDiffAt ℝ ⊤ (fun y ↦ U y j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp_contDiffAt x
        hcd
    have hfn : (fun y ↦ partialDerivC i (fun z ↦ U z j) y) =
        fun y ↦ fderiv ℝ (fun z ↦ U z j) y (stdBasisR i) := by rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).contDiff.comp_contDiffAt x
      (hproj.fderiv_right le_top)
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact ((hcomp 1 2).sub (hcomp 2 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (curl3DC_apply_zero U y).symm)
  · exact ((hcomp 2 0).sub (hcomp 0 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (curl3DC_apply_one U y).symm)
  · exact ((hcomp 0 1).sub (hcomp 1 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (curl3DC_apply_two U y).symm)

private lemma hasDerivAt_comp_scale {f : ℂ → ℂ} {f' k : ℂ} {r : ℝ}
    (hf : HasDerivAt f f' (k * (r : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ f (k * (t : ℂ))) (k * f') r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k r := by
    simpa [Complex.ofReal_one, mul_one] using (hasDerivAt_id' r).ofReal_comp.const_mul k
  exact ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hlin).congr_deriv (by
    simp [mul_comm])

/-- Genuine 3D Cartesian curl of a radial multiple of `paperVectorHarmonicX l m` at $x \ne 0$:
for $1 \le l$, $|m| \le l$, and `HasDerivAt f f' (euclidNormR x)`,
$\nabla \times (f(\|y\|_2) \mathbf{X}_{lm}(y))(x) =
\|x\|_2^{-1} (f(\|x\|_2) + \|x\|_2 f') \mathbf{Z}_{lm}(x) -
\frac{i \sqrt{l(l+1)} f(\|x\|_2)}{\|x\|_2} \mathbf{Y}_{lm}(x)$. -/
theorem curl3DC_radial_mul_paperVectorHarmonicX {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) {f : ℝ → ℂ} {f' : ℂ} {x : Vec3R} (hx : x ≠ 0)
    (hf : HasDerivAt f f' (euclidNormR x)) :
    curl3DC (fun y ↦ f (euclidNormR y) • paperVectorHarmonicX l m y) x =
      ((euclidNormR x : ℂ)⁻¹ * (f (euclidNormR x) + (euclidNormR x : ℂ) * f')) •
          paperVectorHarmonicZ l m x -
        (Complex.I * (degreeFactor l : ℂ) / (euclidNormR x : ℂ) * f (euclidNormR x)) •
          paperVectorHarmonicY l m x := by
  let r : ℝ := euclidNormR x
  have hr : r ≠ 0 := (euclidNormR_pos hx).ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hdeg : (degreeFactor l : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hl
  let W : Vec3R → Vec3C := fun y ↦ realToComplexVec y ⨯₃ grad3DC (solidHarmonicEval l m) y
  let g : ℝ → ℂ := fun t ↦ Complex.I * (degreeFactor l : ℂ)⁻¹ * (((t : ℂ) ^ l)⁻¹ * f t)
  let g' : ℂ := Complex.I * (degreeFactor l : ℂ)⁻¹ *
    ((-(l : ℂ) * (r : ℂ)⁻¹ * ((r : ℂ) ^ l)⁻¹) * f r + ((r : ℂ) ^ l)⁻¹ * f')
  have hg : HasDerivAt g g' r :=
    ((hasDerivAt_ofReal_inv_pow l hr).mul hf).const_mul _
  have hev : (fun y ↦ f (euclidNormR y) • paperVectorHarmonicX l m y) =ᶠ[𝓝 x]
      fun y ↦ g (euclidNormR y) • W y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hyn : (euclidNormR y : ℂ) ^ l ≠ 0 :=
      pow_ne_zero l (Complex.ofReal_ne_zero.mpr (euclidNormR_pos hy).ne')
    dsimp only [g, W]
    rw [paperVectorHarmonicX_def, cross_grad3DC_solidHarmonicEval_eq l m hy hl, smul_smul,
      smul_smul]
    congr 1
    field_simp [hdeg, hyn]
  have hWd : DifferentiableAt ℝ W x :=
    (contDiff_cross_grad3DC_solidHarmonicEval l m).differentiable (by simp) x
  rw [curl3DC_congr_nhds hev,
    curl3DC_smul_field (differentiableAt_radial_comp hx hg) hWd,
    grad3DC_radial_comp hx hg, curl3DC_cross_grad3DC_solidHarmonicEval l m x]
  dsimp only [W]
  rw [cross_grad3DC_solidHarmonicEval_eq l m hx hl]
  have hx_eq : x = r • unitRadialNormal x := (euclidNormR_smul_unitRadialNormal x).symm
  have hgrad_smul : grad3DC (solidHarmonicEval l m) x =
      (r : ℂ) ^ (l - 1) • grad3DC (solidHarmonicEval l m) (unitRadialNormal x) := by
    conv_lhs => rw [hx_eq, grad3DC_solidHarmonicEval_smul]
  have hgrad2 : grad3DC (solidHarmonicEval l m) (unitRadialNormal x) =
      (degreeFactor l : ℂ) • vectorHarmonicU (sphericalAngularHarmonic l m) x +
        ((l : ℂ) * paperHarmonicY l m x) • realToComplexVec (unitRadialNormal x) := by
    rw [vectorHarmonicU_def, sphericalAngularHarmonic_degree, smul_smul, mul_inv_cancel₀ hdeg,
      one_smul, sphericalAngularHarmonic_surfGrad_of_ne_zero l m hx, paperHarmonicY_apply,
      sub_add_cancel]
  rw [hgrad_smul, hgrad2, LinearMap.map_smul₂, LinearMap.map_smul,
    cross_unitRadialNormal_vectorHarmonicV (isAngularHarmonic_sphericalAngularHarmonic hl hm) hx,
    paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl hm hx,
    paperVectorHarmonicY_eq_smul_unitRadialNormal]
  have hrpow : (r : ℂ) ^ l = (r : ℂ) * (r : ℂ) ^ (l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hl]
  have hrpow_ne : (r : ℂ) ^ l ≠ 0 := pow_ne_zero l hrC
  have hsq : (degreeFactor l : ℂ) ^ 2 = (l : ℂ) * ((l : ℂ) + 1) := sq_degreeFactor_cast l
  dsimp only [g, g']
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have halg1 : -(Complex.I * (degreeFactor l : ℂ)⁻¹ *
        (-(l : ℂ) * (r : ℂ)⁻¹ * ((r : ℂ) ^ l)⁻¹ * f r + ((r : ℂ) ^ l)⁻¹ * f') *
        ((r : ℂ) ^ l * (degreeFactor l : ℂ))) +
      Complex.I * (degreeFactor l : ℂ)⁻¹ * (((r : ℂ) ^ l)⁻¹ * f r) *
        (-((l : ℂ) + 1) * ((r : ℂ) ^ (l - 1) * (degreeFactor l : ℂ))) =
      ((r : ℂ)⁻¹ * (f r + (r : ℂ) * f')) * (-Complex.I) := by
    rw [hrpow] at *
    field_simp [hdeg, hrC, hrpow_ne]
    ring
  have halg2 : Complex.I * (degreeFactor l : ℂ)⁻¹ * (((r : ℂ) ^ l)⁻¹ * f r) *
        (-((l : ℂ) + 1) * ((r : ℂ) ^ (l - 1) * ((l : ℂ) * paperHarmonicY l m x))) =
      -(Complex.I * (degreeFactor l : ℂ) / (r : ℂ) * f r * paperHarmonicY l m x) := by
    rw [hrpow] at *
    field_simp [hdeg, hrC, hrpow_ne]
    rw [hsq]
    ring
  linear_combination halg1 * vectorHarmonicU (sphericalAngularHarmonic l m) x i +
    halg2 * realToComplexVec (unitRadialNormal x) i

/-- Exact 3D Cartesian curl of an outgoing vector multipole mode $h_l^{(1)}(k r) \mathbf{X}_{lm}$
away from the origin ($1 \le l$, $|m| \le l$, $k \ne 0$, $x \ne 0$). -/
theorem curl3DC_sphericalHankel1_paperVectorHarmonicX {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) {k : ℂ} (hk : k ≠ 0) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (fun y ↦
        Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) x =
      ((euclidNormR x : ℂ)⁻¹ * Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicZ l m x -
        (Complex.I * (degreeFactor l : ℂ) / (euclidNormR x : ℂ) *
            Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ))) •
          paperVectorHarmonicY l m x := by
  have hr : euclidNormR x ≠ 0 := (euclidNormR_pos hx).ne'
  have hz : k * (euclidNormR x : ℂ) ≠ 0 := mul_ne_zero hk (Complex.ofReal_ne_zero.mpr hr)
  have hC : HasDerivAt (Complex.sphericalHankel1 l)
      (deriv (Complex.sphericalHankel1 l) (k * (euclidNormR x : ℂ))) (k * (euclidNormR x : ℂ)) :=
    (Complex.hasDerivAt_sphericalHankel1 l hz).deriv ▸ Complex.hasDerivAt_sphericalHankel1 l hz
  rw [curl3DC_radial_mul_paperVectorHarmonicX hl hm hx (hasDerivAt_comp_scale hC)]
  congr 2
  rw [Complex.riccatiHankel1_def]
  ring

/-- Genuine 3D Cartesian double-curl Helmholtz identity on $\mathbb{R}^3 \setminus \{0\}$:
$\nabla \times \nabla \times (h_l^{(1)}(k \|x\|_2) \mathbf{X}_{lm}(\hat{x})) =
k^2 h_l^{(1)}(k \|x\|_2) \mathbf{X}_{lm}(\hat{x})$. -/
theorem curl3DC_curl3DC_sphericalHankel1_paperVectorHarmonicX {l : ℕ} {m : ℤ} (hl : 1 ≤ l)
    (hm : m.natAbs ≤ l) {k : ℂ} (hk : k ≠ 0) {x : Vec3R} (hx : x ≠ 0) :
    curl3DC (curl3DC (fun y ↦
        Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y)) x =
      k ^ 2 • (Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) •
        paperVectorHarmonicX l m x) := by
  let r : ℝ := euclidNormR x
  have hr : r ≠ 0 := (euclidNormR_pos hx).ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hz : k * (r : ℂ) ≠ 0 := mul_ne_zero hk hrC
  have hdeg : (degreeFactor l : ℂ) ≠ 0 := degreeFactor_cast_ne_zero hl
  let Φ : Vec3R → ℂ := solidHarmonicEval l m
  let α : ℝ → ℂ := fun t ↦ -Complex.I * (degreeFactor l : ℂ)⁻¹ *
    (((t : ℂ) ^ l)⁻¹ * Complex.riccatiHankel1 l (k * (t : ℂ)))
  let β : ℝ → ℂ := fun t ↦ Complex.I * (degreeFactor l : ℂ)⁻¹ * (((t : ℂ) ^ (l + 2))⁻¹ *
    ((l : ℂ) * Complex.riccatiHankel1 l (k * (t : ℂ)) -
      (l : ℂ) * ((l : ℂ) + 1) * Complex.sphericalHankel1 l (k * (t : ℂ))))
  let G1 : Vec3R → Vec3C := fun y ↦ α (euclidNormR y) • grad3DC Φ y
  let G2 : Vec3R → Vec3C := fun y ↦ (β (euclidNormR y) * Φ y) • realToComplexVec y
  have hev : curl3DC (fun y ↦
        Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) • paperVectorHarmonicX l m y) =ᶠ[𝓝 x]
      fun y ↦ G1 y + G2 y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hyr : euclidNormR y ≠ 0 := (euclidNormR_pos hy).ne'
    have hyrC : (euclidNormR y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyr
    rw [curl3DC_sphericalHankel1_paperVectorHarmonicX hl hm hk hy,
      paperVectorHarmonicZ_eq_neg_I_smul_vectorHarmonicU hl hm hy,
      paperVectorHarmonicY_eq_smul_unitRadialNormal, paperHarmonicY_apply,
      vectorHarmonicU_def, sphericalAngularHarmonic_degree,
      sphericalAngularHarmonic_surfGrad_of_ne_zero l m hy]
    have hy_eq : y = euclidNormR y • unitRadialNormal y :=
      (euclidNormR_smul_unitRadialNormal y).symm
    have hphi : Φ y = (euclidNormR y : ℂ) ^ l * Φ (unitRadialNormal y) := by
      dsimp only [Φ]; conv_lhs => rw [hy_eq, solidHarmonicEval_smul]
    have hgrad : grad3DC Φ y = (euclidNormR y : ℂ) ^ (l - 1) • grad3DC Φ (unitRadialNormal y) := by
      conv_lhs => rw [hy_eq, grad3DC_solidHarmonicEval_smul]
    have hur : realToComplexVec (unitRadialNormal y) =
        (euclidNormR y : ℂ)⁻¹ • realToComplexVec y := by
      conv_rhs => arg 2; rw [hy_eq, realToComplexVec_smul]
      rw [smul_smul, inv_mul_cancel₀ hyrC, one_smul]
    have hpow1 : (euclidNormR y : ℂ) ^ l = (euclidNormR y : ℂ) * (euclidNormR y : ℂ) ^ (l - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hl]
    have hpow2 : (euclidNormR y : ℂ) ^ (l + 2) =
        (euclidNormR y : ℂ) ^ 2 * (euclidNormR y : ℂ) ^ l := by
      rw [← pow_add, add_comm 2 l]
    have hypow_ne : (euclidNormR y : ℂ) ^ l ≠ 0 := pow_ne_zero l hyrC
    have hsq : (degreeFactor l : ℂ) ^ 2 = (l : ℂ) * ((l : ℂ) + 1) := sq_degreeFactor_cast l
    dsimp only [G1, G2, α, β]
    ext i
    simp only [hgrad, hphi, hur, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hpow2, hpow1]
    generalize Complex.riccatiHankel1 l (k * (euclidNormR y : ℂ)) = Hval
    generalize Complex.sphericalHankel1 l (k * (euclidNormR y : ℂ)) = hval
    dsimp only [Φ]
    generalize grad3DC (solidHarmonicEval l m) (unitRadialNormal y) i = gi
    generalize solidHarmonicEval l m (unitRadialNormal y) = phi0
    generalize realToComplexVec y i = yi
    rw [← hsq]
    field_simp [hdeg, hyrC, hypow_ne]
    ring
  have hH_at : HasDerivAt (fun t : ℝ ↦ Complex.riccatiHankel1 l (k * (t : ℂ)))
      (k * (((l : ℂ) * ((l : ℂ) + 1) / (k * (r : ℂ)) - k * (r : ℂ)) *
        Complex.sphericalHankel1 l (k * (r : ℂ)))) r :=
    hasDerivAt_comp_scale (Complex.hasDerivAt_riccatiHankel1 l hz)
  let α' : ℂ := -Complex.I * (degreeFactor l : ℂ)⁻¹ *
    ((-(l : ℂ) * (r : ℂ)⁻¹ * ((r : ℂ) ^ l)⁻¹) * Complex.riccatiHankel1 l (k * (r : ℂ)) +
      ((r : ℂ) ^ l)⁻¹ * (k * (((l : ℂ) * ((l : ℂ) + 1) / (k * (r : ℂ)) - k * (r : ℂ)) *
        Complex.sphericalHankel1 l (k * (r : ℂ)))))
  have hα : HasDerivAt α α' r :=
    ((hasDerivAt_ofReal_inv_pow l hr).mul hH_at).const_mul _
  have hh_at : HasDerivAt (fun t : ℝ ↦ Complex.sphericalHankel1 l (k * (t : ℂ)))
      (k * deriv (Complex.sphericalHankel1 l) (k * (r : ℂ))) r :=
    hasDerivAt_comp_scale
      ((Complex.hasDerivAt_sphericalHankel1 l hz).deriv ▸ Complex.hasDerivAt_sphericalHankel1 l hz)
  have hβ_diff : DifferentiableAt ℝ β r :=
    ((((hasDerivAt_ofReal_inv_pow (l + 2) hr).mul
      ((hH_at.const_mul (l : ℂ)).sub (hh_at.const_mul _)))).const_mul _).differentiableAt
  have hgradPhi_d : DifferentiableAt ℝ (grad3DC Φ) x :=
    (contDiff_grad3DC_solidHarmonicEval l m).differentiable (by simp) x
  have hφ_d : DifferentiableAt ℝ Φ x :=
    (contDiff_solidHarmonicEval l m).differentiable (by simp) x
  have hy_d : DifferentiableAt ℝ realToComplexVec x :=
    (ContinuousLinearMap.pi fun j ↦ Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)).differentiableAt
  have hG1_curl : curl3DC G1 x =
      ((r : ℂ)⁻¹ * α') • (realToComplexVec x ⨯₃ grad3DC Φ x) := by
    dsimp only [G1]
    rw [curl3DC_smul_field (differentiableAt_radial_comp hx hα) hgradPhi_d,
      grad3DC_radial_comp hx hα,
      curl3DC_grad3DC ((contDiff_solidHarmonicEval l m).contDiffAt.of_le le_top),
      smul_zero, add_zero, LinearMap.map_smul₂]
    have hux : realToComplexVec (unitRadialNormal x) = (r : ℂ)⁻¹ • realToComplexVec x := by
      conv_rhs => arg 2; rw [← euclidNormR_smul_unitRadialNormal x, realToComplexVec_smul]
      rw [smul_smul, inv_mul_cancel₀ hrC, one_smul]
    rw [hux, LinearMap.map_smul₂, smul_smul, mul_comm α' (r : ℂ)⁻¹]
  have hG2_curl : curl3DC G2 x =
      (-β r) • (realToComplexVec x ⨯₃ grad3DC Φ x) := by
    have hβ_at := hβ_diff.hasDerivAt
    dsimp only [G2]
    rw [curl3DC_smul_field (φ := fun y ↦ β (euclidNormR y) * Φ y)
        ((differentiableAt_radial_comp hx hβ_at).mul hφ_d) hy_d,
      curl3DC_realToComplexVec, smul_zero, add_zero]
    have hgrad_mul : grad3DC (fun y ↦ β (euclidNormR y) * Φ y) x =
        Φ x • grad3DC (fun y ↦ β (euclidNormR y)) x + β r • grad3DC Φ x := by
      ext i
      rw [grad3DC_apply, partialDerivC_smul_field (differentiableAt_radial_comp hx hβ_at) hφ_d i]
      simp [grad3DC_apply]; ring
    rw [hgrad_mul, grad3DC_radial_comp hx hβ_at, LinearMap.map_add₂, LinearMap.map_smul₂,
      LinearMap.map_smul₂, LinearMap.map_smul₂]
    have hx_eq : realToComplexVec x = (r : ℂ) • realToComplexVec (unitRadialNormal x) := by
      conv_lhs => rw [← euclidNormR_smul_unitRadialNormal x, realToComplexVec_smul]
    have hself : realToComplexVec (unitRadialNormal x) ⨯₃ realToComplexVec x = 0 := by
      rw [hx_eq, LinearMap.map_smul, cross_self, smul_zero]
    rw [hself, smul_zero, smul_zero, zero_add, ← cross_anticomm, smul_neg, neg_smul]
  have hG1_d : DifferentiableAt ℝ G1 x := (differentiableAt_radial_comp hx hα).smul hgradPhi_d
  have hG2_d : DifferentiableAt ℝ G2 x :=
    ((differentiableAt_radial_comp hx hβ_diff.hasDerivAt).mul hφ_d).smul hy_d
  rw [curl3DC_congr_nhds hev, curl3DC_add hG1_d hG2_d, hG1_curl, hG2_curl, ← add_smul,
    cross_grad3DC_solidHarmonicEval_eq l m hx hl, paperVectorHarmonicX_def]
  simp only [smul_smul]
  congr 1
  have hrpow_ne : (r : ℂ) ^ l ≠ 0 := pow_ne_zero l hrC
  have hrpow2 : (r : ℂ) ^ (l + 2) = (r : ℂ) ^ 2 * (r : ℂ) ^ l := by
    rw [← pow_add, add_comm 2 l]
  dsimp only [α', β]
  rw [hrpow2]
  dsimp only [r] at hrC hrpow_ne ⊢
  generalize Complex.riccatiHankel1 l (k * (euclidNormR x : ℂ)) = Hval
  generalize Complex.sphericalHankel1 l (k * (euclidNormR x : ℂ)) = hval
  field_simp [hk, hrC, hdeg, hrpow_ne]
  ring

end Papers.arxiv_2512_18486

end
