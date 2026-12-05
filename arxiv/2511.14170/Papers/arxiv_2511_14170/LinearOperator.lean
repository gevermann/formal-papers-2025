module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manuel Sánchez-Cerritos,
   "Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem", arXiv:2511.14170,
   https://arxiv.org/abs/2511.14170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2511_14170.DihedralSpaces
public import TauCeti.Analysis.Fredholm.Basic

import PaperLib.Analysis.TorusSobolev.Operators
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spectral Diagonalization, Coercivity, and Fredholm Invertibility of the Linear Operator $L$

This module formalizes under standard Lean axioms the spectral analysis, Poincaré and Gårding
coercivity, nonresonant Fredholm index-zero isomorphism, compact inverse $K = L^{-1}$, and
$(W, n)$-dihedral symmetry invariance of $L u = -\ddot u - 2\Omega J \dot u + \Omega^2 u$.

## Main declarations

* `vecFourierCoeff`, `vecFourierCoeff_neg`, `vecFourierCoeff_apply_zero`,
  `vecFourierCoeff_apply_one`, `vecFourierCoeff_neg_of_revL2`,
  `vecFourierCoeff_eq_complexS_conj_of_revL2`: $\mathbb{C}^2$ Fourier coefficients, reality
  symmetry, complex-scalar bridge, and dihedral reflection identities.
* `complexJ`, `complexS`, `eigVecPlus`, `eigVecMinus`, `projPlus`, `projMinus`: complexified $J$
  and $S$ on $\mathbb{C}^2$, orthonormal $\pm i$-eigenvectors, and spectral projectors $P_\pm$.
* `symbolMatrixAk`, `symbolMatrixAk_eq_proj`, `vecFourierCoeff_linearOpL`, `symbolMatrixAkEquiv`,
  `norm_symbolMatrixAkInv`: Fourier symbol matrices $A_k$, diagonalization, modewise action of $L$,
  invertibility, and exact norm $\|A_k^{-1}\| = 1 / \min\{(\omega k + \Omega)^2,
  (\omega k - \Omega)^2\}$.
* `symbolMatrixAk_eigVecPlus_sign_disproof`, `covariant_energy_neg_sign_disproof`,
  `vecFourierCoeff_neg_complexS_conj_disproof`: concrete errata counterexamples.
* `periodic_poincare_piLp`, `periodic_poincare_planarH1`, `norm_sq_planarH1Per_eq`,
  `norm_sq_planarH1Per_le_deriv`, `coercivityConst`, `coercivity_linearOpL_deriv`,
  `coercivity_linearOpL`: $\mathbb{R}^m$ and planar Poincaré bounds and $H^1_{\mathrm{per}}$
  coercivity of $L$ under $|\Omega| < 2\pi / T$.
* `IsNonresonant`, `exists_pos_lower_bound_of_isNonresonant`, `linearOpLEquiv`, `invLinearOpK`,
  `isFredholm_linearOpL`, `ker_linearOpL_eq_bot`, `range_linearOpL_eq_top`,
  `mFourierCoeff_invLinearOpK`, `vecFourierCoeff_invLinearOpK`, `norm_toL2CLM_invLinearOpK_le`,
  `isCompactOperator_toL2CLM_comp_invLinearOpK`: Fredholm index-zero isomorphism $L$ and compact
  inverse $K = L^{-1}$.
* `revL2_linearOpL`, `linearOpL_mem_dihedralL2Subspace`, `invLinearOpK_mem_dihedralH2Subspace`,
  `linearOpLDihedralCLM`, `linearOpLDihedralEquiv`: dihedral equivariance and restricted
  isomorphism $X_{D_n} \xrightarrow{\sim} Z_{D_n}$.

## Source correspondence

* Section 5.1–5.3 (`eq:fourier-u`, `eq:Ak`, `eq:L-diagonal`, `eq:Ppm-def`, Remark 5.1,
  `eq:lambda-kpm`, `eq:Ak-diag`, `eq:nonres`, `eq:Ak-norm`, `FinalMawhin.tex`, lines 849–985):
  `vecFourierCoeff`, `complexJ`, `complexS`, `eigVecPlus`, `eigVecMinus`, `projPlus`, `projMinus`,
  `symbolMatrixAk`, `vecFourierCoeff_linearOpL`, `symbolMatrixAkEquiv`, `norm_symbolMatrixAkInv`.
* Section 5.4, Lemmas 5.2–5.3 (`lem:poincare-periodic`, `lem:coercivity-L`, lines 991–1088) and
  Section 6.3 (`eq:H1-vs-dot`, line 1252): `periodic_poincare_piLp`, `periodic_poincare_planarH1`,
  `norm_sq_planarH1Per_le_deriv`, `coercivityConst`, `coercivity_linearOpL`.
* Section 5.5, Proposition 5.4 & Corollary 5.5 (`prop:fredholm-L`, `cor:isomorphism-L`,
  lines 1095–1134): `IsNonresonant`, `linearOpLEquiv`, `invLinearOpK`, `isFredholm_linearOpL`,
  `norm_toL2CLM_invLinearOpK_le`, `linearOpLDihedralEquiv`.

## Formalization Notes

* **Covariant energy sign (`FinalMawhin.tex`, Section 3.4, line 604)**: In `arXiv:2511.14170v1`,
  $\langle L u, u \rangle_{L^2}$ is written as $-\|D_t u\|_{L^2}^2$; on
  $u = \mathrm{harmonicModeH2}(2\pi, 1, 1) \in X_{D_3}^{\mathrm{lit}}$ at $\Omega = 0$,
  $\langle L u, u \rangle_{L^2} = 2\pi \ne -\|D_t u\|_{L^2}^2 = -2\pi$
  (`covariant_energy_neg_sign_disproof`).
* **Reflection Fourier relation (`FinalMawhin.tex`, Section 5.1, line 892)**: In
  `arXiv:2511.14170v1`, $u(-t) = S u(t)$ is written as $\hat u_{-k} = S \overline{\hat u_k}$.
  Substituting $t \mapsto -t$ gives $\hat u_{-k} = S \hat u_k$ (`vecFourierCoeff_neg_of_revL2`) and
  $\hat u_k = S \overline{\hat u_k}$ (`vecFourierCoeff_eq_complexS_conj_of_revL2`), whereas
  $\hat u_{-k} = S \overline{\hat u_k}$ fails on $u(t) = (\cos t, \sin t)$ at $k = 1$
  (`vecFourierCoeff_neg_complexS_conj_disproof`).
* **Eigenvalue $\mp$ sign in $A_k$ (`FinalMawhin.tex`, Section 5.2–5.3, lines 908–912, 939–948)**:
  For $J(v_0, v_1) = (-v_1, v_0)$, the $\pm i$-eigenvectors spanning $\mathrm{im}\,P_\pm =
  \ker(J \mp i I)$ for $P_\pm = \frac{1}{2}(I \mp i J)$ are $\frac{1}{\sqrt{2}}(1, \mp i)$, and
  $-2 i (\pm i) = \pm 2$ gives $A_k v_\pm = (\omega k \pm \Omega)^2 v_\pm$ and
  $A_k = (\omega k + \Omega)^2 P_+ + (\omega k - \Omega)^2 P_-$ (`symbolMatrixAk_eigVecPlus`,
  `symbolMatrixAk_eigVecPlus_sign_disproof`). The unordered pair $\{(\omega k \pm \Omega)^2\}$,
  nonresonance condition, and $\|A_k^{-1}\|$ are unchanged.
-/

public section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2511_14170

/-- Module-local positivity witness `Fact (0 < 2 * Real.pi)` for period-$2\pi$ spaces. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Vector Fourier Coefficients, Complexified $J$ and $S$, and Spectral Projectors $P_\pm$ -/

/-- $\mathbb{C}^2$-valued $k$-th Fourier coefficient
$\hat f_k = \frac{1}{T}\int_0^T f(t)\,e^{-i\omega k t}\,dt$ of $f \in L^2_{\mathrm{per}}([0, T];
\mathbb{R}^2)$, defined coordinatewise on `UnitAddTorus (Fin 1)` at `![k]`. -/
noncomputable def vecFourierCoeff {T : ℝ} (f : PlanarL2Per T) (k : ℤ) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦ ((f x i : ℝ) : ℂ)) ![k]

theorem vecFourierCoeff_def {T : ℝ} (f : PlanarL2Per T) (k : ℤ) :
    vecFourierCoeff f k = WithLp.toLp 2 fun i : Fin 2 ↦
      mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦ ((f x i : ℝ) : ℂ)) ![k] := by rfl

@[simp, grind =]
theorem vecFourierCoeff_apply {T : ℝ} (f : PlanarL2Per T) (k : ℤ) (i : Fin 2) :
    vecFourierCoeff f k i =
      mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦ ((f x i : ℝ) : ℂ)) ![k] := by rfl

private theorem conj_mFourier_fin1 (m : Fin 1 → ℤ) (x : UnitAddTorus (Fin 1)) :
    starRingEnd ℂ (mFourier m x) = mFourier (-m) x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
  have hx : x = fun _ : Fin 1 ↦ (r : UnitAddCircle) := funext fun j ↦ by
    rw [Subsingleton.elim j 0, hr]
  rw [hx, TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, ← Complex.exp_conj]
  congr 1
  simp only [Pi.neg_apply, map_mul, map_ofNat, conj_ofReal, conj_I, map_intCast, Int.cast_neg]
  ring

/-- Reality symmetry $\hat f_{-k} = \overline{\hat f_k}$ for real-valued planar $L^2_{\mathrm{per}}$
trajectories. -/
theorem vecFourierCoeff_neg {T : ℝ} (f : PlanarL2Per T) (k : ℤ) (i : Fin 2) :
    vecFourierCoeff f (-k) i = starRingEnd ℂ (vecFourierCoeff f k i) := by
  rw [vecFourierCoeff_apply, vecFourierCoeff_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, map_mul, conj_ofReal]; congr 1
  rw [conj_mFourier_fin1, neg_neg, show (- ![-k] : Fin 1 → ℤ) = ![k] by
    ext j; rw [Subsingleton.elim j 0]; simp]

private theorem integrable_coord_complex {T : ℝ} (hT : 0 < T) (f : PlanarL2Per T) (i : Fin 2) :
    Integrable (fun x : UnitAddTorus (Fin 1) ↦ ((f x i : ℝ) : ℂ)) volume := by
  have hint_box : Integrable (f : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (UnitAddTorus.periodicBoxMeasure 1 T) := (Lp.memLp f).integrable one_le_two
  have hne : ENNReal.ofReal (T ^ 1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (pow_pos hT 1)
  have hint_vol : Integrable (f : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) volume :=
    (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp
      (by simpa only [UnitAddTorus.periodicBoxMeasure_def] using hint_box)
  exact (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)).integrable_comp
    hint_vol

/-- Decomposition of $c_k = \widehat{(f_0 + i f_1)}_k$ in terms of $\hat f_k$. -/
theorem mFourierCoeff_planarL2ToComplexL2LIE_eq_vecFourierCoeff {T : ℝ} [hT : Fact (0 < T)]
    (f : PlanarL2Per T) (k : ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) ![k] =
      vecFourierCoeff f k 0 + vecFourierCoeff f k 1 * Complex.I := by
  have hae : (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ ((f x 0 : ℝ) : ℂ) + ((f x 1 : ℝ) : ℂ) * Complex.I := by
    filter_upwards [(UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T f)] with x hx
    rw [hx, planeComplexLIE_apply]
  rw [UnitAddTorus.mFourierCoeff_congr_ae hae ![k], vecFourierCoeff_apply, vecFourierCoeff_apply]
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hi (i : Fin 2) : Integrable (fun x : UnitAddTorus (Fin 1) ↦
      mFourier (- ![k]) x • ((f x i : ℝ) : ℂ)) volume :=
    (integrable_coord_complex hT.out f i).bdd_smul 1
      (mFourier (- ![k])).continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦
        ((mFourier (- ![k])).norm_coe_le_norm x).trans_eq (mFourier_norm (n := - ![k])))
  have hfun : (fun x : UnitAddTorus (Fin 1) ↦
        mFourier (- ![k]) x • (((f x 0 : ℝ) : ℂ) + ((f x 1 : ℝ) : ℂ) * Complex.I)) =
      fun x ↦ mFourier (- ![k]) x • ((f x 0 : ℝ) : ℂ) +
        (mFourier (- ![k]) x • ((f x 1 : ℝ) : ℂ)) * Complex.I := by
    funext x; simp only [smul_eq_mul]; ring
  rw [hfun, integral_add (hi 0) ((hi 1).mul_const Complex.I), integral_mul_const]

/-- First coordinate of `vecFourierCoeff f k` in terms of $c_k$ and $c_{-k}$. -/
theorem vecFourierCoeff_apply_zero {T : ℝ} [Fact (0 < T)] (f : PlanarL2Per T) (k : ℤ) :
    vecFourierCoeff f k 0 =
      (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) ![k] +
        starRingEnd ℂ
          (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) ![-k])) / 2 := by
  rw [mFourierCoeff_planarL2ToComplexL2LIE_eq_vecFourierCoeff f k,
    mFourierCoeff_planarL2ToComplexL2LIE_eq_vecFourierCoeff f (-k),
    vecFourierCoeff_neg, vecFourierCoeff_neg]
  simp only [map_add, map_mul, starRingEnd_self_apply, conj_I]; ring

/-- Second coordinate of `vecFourierCoeff f k` in terms of $c_k$ and $c_{-k}$. -/
theorem vecFourierCoeff_apply_one {T : ℝ} [Fact (0 < T)] (f : PlanarL2Per T) (k : ℤ) :
    vecFourierCoeff f k 1 =
      (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) ![k] -
        starRingEnd ℂ
          (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) ![-k])) /
        (2 * Complex.I) := by
  rw [mFourierCoeff_planarL2ToComplexL2LIE_eq_vecFourierCoeff f k,
    mFourierCoeff_planarL2ToComplexL2LIE_eq_vecFourierCoeff f (-k),
    vecFourierCoeff_neg, vecFourierCoeff_neg]
  simp only [map_add, map_mul, starRingEnd_self_apply, conj_I]
  field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring

/-- Complexified symplectic operator $J(v_0, v_1) = (-v_1, v_0)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def complexJ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    1 fun v ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 ![-v 1, v 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

theorem complexJ_def (v : EuclideanSpace ℂ (Fin 2)) :
    complexJ v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

@[simp, grind =] theorem complexJ_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    complexJ v 0 = -v 1 := by rfl

@[simp, grind =] theorem complexJ_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    complexJ v 1 = v 0 := by rfl

@[simp] theorem norm_complexJ_apply (v : EuclideanSpace ℂ (Fin 2)) : ‖complexJ v‖ = ‖v‖ := by
  have hsq : ‖complexJ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem complexJ_apply_complexJ (v : EuclideanSpace ℂ (Fin 2)) :
    complexJ (complexJ v) = -v := by ext i; fin_cases i <;> simp

@[simp] theorem complexJ_comp_complexJ :
    complexJ.comp complexJ = -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

/-- Skew-adjointness $J^* = -J$ of `complexJ` on $\mathbb{C}^2$. -/
theorem adjoint_complexJ : ContinuousLinearMap.adjoint complexJ = -complexJ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [neg_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.neg_apply, complexJ_apply_zero, complexJ_apply_one, RCLike.inner_apply, map_neg]
  ring

/-- Complexified axial reflection $S(v_0, v_1) = (v_0, -v_1)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def complexS : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    1 fun v ↦ by
      rw [one_mul]
      have hsq : ‖(WithLp.toLp 2 ![v 0, -v 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]; simp
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

theorem complexS_def (v : EuclideanSpace ℂ (Fin 2)) :
    complexS v = WithLp.toLp 2 ![v 0, -v 1] := by rfl

@[simp, grind =] theorem complexS_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    complexS v 0 = v 0 := by rfl

@[simp, grind =] theorem complexS_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    complexS v 1 = -v 1 := by rfl

@[simp] theorem norm_complexS_apply (v : EuclideanSpace ℂ (Fin 2)) : ‖complexS v‖ = ‖v‖ := by
  have hsq : ‖complexS v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem complexS_apply_complexS (v : EuclideanSpace ℂ (Fin 2)) :
    complexS (complexS v) = v := by ext i; fin_cases i <;> simp

@[simp] theorem complexS_comp_complexS :
    complexS.comp complexS = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

/-- Anticommutation $S J S = -J$ on $\mathbb{C}^2$. -/
theorem complexS_comp_complexJ_comp_complexS :
    (complexS.comp complexJ).comp complexS = -complexJ := by ext v i; fin_cases i <;> simp

/-- Opposite-mode Fourier coupling $\hat f_{-k} = S \hat f_k$ under `revL2 T f = f`. -/
theorem vecFourierCoeff_neg_of_revL2 {T : ℝ} [Fact (0 < T)] {f : PlanarL2Per T}
    (hf : revL2 T f = f) (k : ℤ) :
    vecFourierCoeff f (-k) = complexS (vecFourierCoeff f k) := by
  have hreal (m : Fin 1 → ℤ) :
      starRingEnd ℂ (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) m) =
        mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) m := by
    have hm := congrArg (fun g : PlanarL2Per T ↦
      mFourierCoeff (planarL2ToComplexL2LIE T g : UnitAddTorus (Fin 1) → ℂ) m) hf
    rwa [mFourierCoeff_revL2] at hm
  ext i; fin_cases i
  · simp only [Fin.zero_eta, complexS_apply_zero, vecFourierCoeff_apply_zero, neg_neg, hreal]; ring
  · simp only [Fin.mk_one, complexS_apply_one, vecFourierCoeff_apply_one, neg_neg, hreal]; ring

/-- Same-mode conjugate reflection identity $\hat f_k = S \overline{\hat f_k}$ under
`revL2 T f = f`. -/
theorem vecFourierCoeff_eq_complexS_conj_of_revL2 {T : ℝ} [Fact (0 < T)] {f : PlanarL2Per T}
    (hf : revL2 T f = f) (k : ℤ) :
    vecFourierCoeff f k =
      complexS (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (vecFourierCoeff f k i)) := by
  have hneg := congrArg complexS (vecFourierCoeff_neg_of_revL2 hf k)
  rw [complexS_apply_complexS] at hneg
  conv_lhs => rw [← hneg]
  congr 1; ext i; exact vecFourierCoeff_neg f k i

/-- Unit $+i$-eigenvector $v_+ = \frac{1}{\sqrt{2}}(1, -i)$ of `complexJ`. -/
noncomputable def eigVecPlus : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 2 : ℂ)) • WithLp.toLp 2 ![1, -Complex.I]

/-- Unit $-i$-eigenvector $v_- = \frac{1}{\sqrt{2}}(1, i)$ of `complexJ`. -/
noncomputable def eigVecMinus : EuclideanSpace ℂ (Fin 2) :=
  (1 / (Real.sqrt 2 : ℂ)) • WithLp.toLp 2 ![1, Complex.I]

@[simp]
theorem norm_eigVecPlus : ‖eigVecPlus‖ = 1 := by
  have hsq : ‖eigVecPlus‖ ^ 2 = 1 ^ 2 := by
    rw [eigVecPlus, norm_smul, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_one, norm_neg, norm_I, one_pow]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

@[simp]
theorem norm_eigVecMinus : ‖eigVecMinus‖ = 1 := by
  have hsq : ‖eigVecMinus‖ ^ 2 = 1 ^ 2 := by
    rw [eigVecMinus, norm_smul, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_one, norm_I, one_pow]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem eigVecPlus_ne_zero : eigVecPlus ≠ 0 :=
  fun h ↦ zero_ne_one ((norm_zero (E := EuclideanSpace ℂ (Fin 2))).symm.trans (h ▸ norm_eigVecPlus))

theorem eigVecMinus_ne_zero : eigVecMinus ≠ 0 :=
  fun h ↦
    zero_ne_one ((norm_zero (E := EuclideanSpace ℂ (Fin 2))).symm.trans (h ▸ norm_eigVecMinus))

@[simp]
theorem inner_eigVecPlus_eigVecMinus : ⟪eigVecPlus, eigVecMinus⟫_ℂ = 0 := by
  rw [eigVecPlus, eigVecMinus, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    RCLike.inner_apply, map_mul, map_div₀, map_one, conj_ofReal, map_neg, conj_I]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * Complex.I_sq

@[simp]
theorem inner_eigVecMinus_eigVecPlus : ⟪eigVecMinus, eigVecPlus⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_eigVecPlus_eigVecMinus, map_zero]

/-- Eigenvalue equation $J v_+ = i v_+$. -/
theorem complexJ_eigVecPlus : complexJ eigVecPlus = Complex.I • eigVecPlus := by
  ext i; fin_cases i
  · simp [eigVecPlus, mul_comm Complex.I]
  · simp only [Fin.mk_one, complexJ_apply_one, eigVecPlus, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_div, mul_one]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I_sq

/-- Eigenvalue equation $J v_- = -i v_-$. -/
theorem complexJ_eigVecMinus : complexJ eigVecMinus = (-Complex.I) • eigVecMinus := by
  ext i; fin_cases i
  · simp [eigVecMinus, mul_comm Complex.I]
  · simp only [Fin.mk_one, complexJ_apply_one, eigVecMinus, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, one_div, mul_one]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I_sq

/-- Orthogonal spectral projector $P_+ = \frac{1}{2}(I - i J)$ onto $\ker(J - i I)$. -/
noncomputable def projPlus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) - Complex.I • complexJ)

/-- Orthogonal spectral projector $P_- = \frac{1}{2}(I + i J)$ onto $\ker(J + i I)$. -/
noncomputable def projMinus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) + Complex.I • complexJ)

theorem projPlus_def : projPlus =
    (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) - Complex.I • complexJ) :=
  by rfl

theorem projMinus_def : projMinus =
    (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) + Complex.I • complexJ) :=
  by rfl

theorem projPlus_eq_inner_eigVecPlus (v : EuclideanSpace ℂ (Fin 2)) :
    projPlus v = ⟪eigVecPlus, v⟫_ℂ • eigVecPlus := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [eigVecPlus, PiLp.inner_apply, Fin.sum_univ_two]; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, projPlus, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, complexJ_apply_zero, complexJ_apply_one, RCLike.inner_apply,
      smul_eq_mul, map_mul, map_div₀, map_one, conj_ofReal, map_neg, conj_I] <;>
    field_simp [hne2] <;> ring_nf <;> simp [hsq2, Complex.I_sq]

theorem projMinus_eq_inner_eigVecMinus (v : EuclideanSpace ℂ (Fin 2)) :
    projMinus v = ⟪eigVecMinus, v⟫_ℂ • eigVecMinus := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [eigVecMinus, PiLp.inner_apply, Fin.sum_univ_two]; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, projMinus, smul_apply, add_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, complexJ_apply_zero, complexJ_apply_one, RCLike.inner_apply,
      smul_eq_mul, map_mul, map_div₀, map_one, conj_ofReal, conj_I] <;>
    field_simp [hne2] <;> ring_nf <;> simp [hsq2, Complex.I_sq]

@[simp] theorem projPlus_eigVecPlus : projPlus eigVecPlus = eigVecPlus := by
  rw [projPlus_eq_inner_eigVecPlus, inner_self_eq_norm_sq_to_K, norm_eigVecPlus]; simp

@[simp] theorem projPlus_eigVecMinus : projPlus eigVecMinus = 0 := by
  rw [projPlus_eq_inner_eigVecPlus, inner_eigVecPlus_eigVecMinus, zero_smul]

@[simp] theorem projMinus_eigVecPlus : projMinus eigVecPlus = 0 := by
  rw [projMinus_eq_inner_eigVecMinus, inner_eigVecMinus_eigVecPlus, zero_smul]

@[simp] theorem projMinus_eigVecMinus : projMinus eigVecMinus = eigVecMinus := by
  rw [projMinus_eq_inner_eigVecMinus, inner_self_eq_norm_sq_to_K, norm_eigVecMinus]; simp

@[simp] theorem projPlus_comp_projPlus : projPlus.comp projPlus = projPlus := by
  ext v i; fin_cases i <;> simp [projPlus] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

@[simp] theorem projMinus_comp_projMinus : projMinus.comp projMinus = projMinus := by
  ext v i; fin_cases i <;> simp [projMinus] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

@[simp] theorem projPlus_comp_projMinus : projPlus.comp projMinus = 0 := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring_nf <;> simp [Complex.I_sq]

@[simp] theorem projMinus_comp_projPlus : projMinus.comp projPlus = 0 := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring_nf <;> simp [Complex.I_sq]

/-- Completeness $P_+ + P_- = I$ of the spectral projectors of `complexJ`. -/
theorem projPlus_add_projMinus :
    projPlus + projMinus = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring

theorem projPlus_sub_projMinus : projPlus - projMinus = (-Complex.I) • complexJ := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring

theorem adjoint_projPlus : ContinuousLinearMap.adjoint projPlus = projPlus := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [projPlus, RCLike.inner_apply, conj_ofNat]; ring

theorem adjoint_projMinus : ContinuousLinearMap.adjoint projMinus = projMinus := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [projMinus, RCLike.inner_apply, conj_ofNat]; ring

theorem inner_projPlus_projMinus (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪projPlus u, projMinus v⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_projPlus,
    ← ContinuousLinearMap.comp_apply, projPlus_comp_projMinus, zero_apply, inner_zero_right]

/-- Orthogonal norm decomposition $\|v\|^2 = \|P_+ v\|^2 + \|P_- v\|^2$ on $\mathbb{C}^2$. -/
theorem norm_sq_eq_projPlus_add_projMinus (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = ‖projPlus v‖ ^ 2 + ‖projMinus v‖ ^ 2 := by
  have hv : v = projPlus v + projMinus v := by
    simpa using (congrArg (fun T : _ →L[ℂ] _ ↦ T v) projPlus_add_projMinus).symm
  conv_lhs => rw [hv]
  rw [norm_add_sq (𝕜 := ℂ), inner_projPlus_projMinus, map_zero, mul_zero, add_zero]

/-- Range characterization $\mathrm{im}\,P_+ = \ker(J - i I)$. -/
theorem range_projPlus : LinearMap.range projPlus.toLinearMap =
    LinearMap.ker
      (complexJ - Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  refine ⟨?_, fun hw ↦ ⟨w, ?_⟩⟩
  · rintro ⟨u, rfl⟩; ext i; fin_cases i <;> simp [projPlus] <;> ring_nf <;> simp [Complex.I_sq] <;>
      ring
  · rw [projPlus_def, smul_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hw,
      smul_smul, Complex.I_mul_I]; ext i; simp; ring

/-- Range characterization $\mathrm{im}\,P_- = \ker(J + i I)$. -/
theorem range_projMinus : LinearMap.range projMinus.toLinearMap =
    LinearMap.ker
      (complexJ + Complex.I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).toLinearMap := by
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, add_eq_zero_iff_eq_neg]
  refine ⟨?_, fun hw ↦ ⟨w, ?_⟩⟩
  · rintro ⟨u, rfl⟩; ext i; fin_cases i <;> simp [projMinus] <;> ring_nf <;> simp [Complex.I_sq] <;>
      ring
  · rw [projMinus_def, smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply, hw,
      smul_neg, smul_smul, Complex.I_mul_I]; ext i; simp; ring

/-- Reflection conjugation $S P_+ S = P_-$ exchanging the $+i$ and $-i$ spectral subspaces. -/
theorem complexS_comp_projPlus_comp_complexS :
    complexS.comp (projPlus.comp complexS) = projMinus := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring

/-- Reflection conjugation $S P_- S = P_+$ exchanging the $-i$ and $+i$ spectral subspaces. -/
theorem complexS_comp_projMinus_comp_complexS :
    complexS.comp (projMinus.comp complexS) = projPlus := by
  ext v i; fin_cases i <;> simp [projPlus, projMinus] <;> ring

/-! ### 2. Fourier Symbol Matrices $A_k$, Diagonalization, Exact Norm, and Errata Disproofs -/

/-- Fourier symbol operator $A_k = ((\omega k)^2 + \Omega^2) I - 2 i \omega k \Omega J$ on
$\mathbb{C}^2$, where $\omega = 2\pi / T$. -/
noncomputable def symbolMatrixAk (T Ω : ℝ) (k : ℤ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (((2 * Real.pi * (k : ℝ) / T) ^ 2 + Ω ^ 2 : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) -
    (2 * Complex.I * ((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * (Ω : ℂ)) • complexJ

theorem symbolMatrixAk_def (T Ω : ℝ) (k : ℤ) : symbolMatrixAk T Ω k =
    (((2 * Real.pi * (k : ℝ) / T) ^ 2 + Ω ^ 2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) -
      (2 * Complex.I * ((2 * Real.pi * (k : ℝ) / T : ℝ) : ℂ) * (Ω : ℂ)) • complexJ := by rfl

/-- Exact eigenvalue $A_k v_+ = (\omega k + \Omega)^2 v_+$. -/
theorem symbolMatrixAk_eigVecPlus (T Ω : ℝ) (k : ℤ) :
    symbolMatrixAk T Ω k eigVecPlus =
      (((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 : ℝ) : ℂ) • eigVecPlus := by
  rw [symbolMatrixAk_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
    complexJ_eigVecPlus, smul_smul, ← sub_smul]; congr 1; push_cast
  linear_combination (-2 * (2 * ↑Real.pi * (k : ℂ) / ↑T) * ↑Ω) * Complex.I_sq

/-- Exact eigenvalue $A_k v_- = (\omega k - \Omega)^2 v_-$. -/
theorem symbolMatrixAk_eigVecMinus (T Ω : ℝ) (k : ℤ) :
    symbolMatrixAk T Ω k eigVecMinus =
      (((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2 : ℝ) : ℂ) • eigVecMinus := by
  rw [symbolMatrixAk_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_apply,
    complexJ_eigVecMinus, smul_smul, ← sub_smul]; congr 1; push_cast
  linear_combination (2 * (2 * ↑Real.pi * (k : ℂ) / ↑T) * ↑Ω) * Complex.I_sq

/-- Spectral projector decomposition $A_k = (\omega k + \Omega)^2 P_+ + (\omega k - \Omega)^2 P_-$.
-/
theorem symbolMatrixAk_eq_proj (T Ω : ℝ) (k : ℤ) :
    symbolMatrixAk T Ω k =
      (((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 : ℝ) : ℂ) • projPlus +
        (((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2 : ℝ) : ℂ) • projMinus := by
  ext v i; fin_cases i <;> simp [symbolMatrixAk, projPlus, projMinus] <;> ring

/-- Reflection conjugation $S A_k S = A_{-k}$ coupling opposite Fourier modes. -/
theorem complexS_comp_symbolMatrixAk_comp_complexS (T Ω : ℝ) (k : ℤ) :
    (complexS.comp (symbolMatrixAk T Ω k)).comp complexS = symbolMatrixAk T Ω (-k) := by
  ext v i; fin_cases i <;> simp [symbolMatrixAk] <;> ring

/-- Modewise Fourier diagonalization $\widehat{(L u)}_k = A_k \hat u_k$. -/
theorem vecFourierCoeff_linearOpL (T Ω : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) (k : ℤ) :
    vecFourierCoeff (linearOpL T Ω u) k =
      symbolMatrixAk T Ω k (vecFourierCoeff (toL2CLM T u) k) := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  set ck := mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) ![k]
  set cmk := mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) ![-k]
  have hu0 : vecFourierCoeff (toL2CLM T u) k 0 = (ck + starRingEnd ℂ cmk) / 2 := by
    rw [vecFourierCoeff_apply_zero, planarL2ToComplexL2LIE_toL2CLM,
      UnitAddTorus.TorusSobolev.toL2_apply]
  have hu1 : vecFourierCoeff (toL2CLM T u) k 1 = (ck - starRingEnd ℂ cmk) / (2 * Complex.I) := by
    rw [vecFourierCoeff_apply_one, planarL2ToComplexL2LIE_toL2CLM,
      UnitAddTorus.TorusSobolev.toL2_apply]
  have hL0 : vecFourierCoeff (linearOpL T Ω u) k 0 =
      ((((2 * Real.pi * (k : ℝ) / T + Ω : ℝ) : ℂ) ^ 2 * ck +
        starRingEnd ℂ (((2 * Real.pi * ((-k : ℤ) : ℝ) / T + Ω : ℝ) : ℂ) ^ 2 * cmk))) / 2 := by
    rw [vecFourierCoeff_apply_zero, mFourierCoeff_linearOpL, mFourierCoeff_linearOpL]; rfl
  have hL1 : vecFourierCoeff (linearOpL T Ω u) k 1 =
      ((((2 * Real.pi * (k : ℝ) / T + Ω : ℝ) : ℂ) ^ 2 * ck -
        starRingEnd ℂ (((2 * Real.pi * ((-k : ℤ) : ℝ) / T + Ω : ℝ) : ℂ) ^ 2 * cmk))) /
        (2 * Complex.I) := by
    rw [vecFourierCoeff_apply_one, mFourierCoeff_linearOpL, mFourierCoeff_linearOpL]; rfl
  ext i; fin_cases i
  · simp only [Fin.zero_eta, hL0, symbolMatrixAk, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, complexJ_apply_zero, hu0, hu1,
      smul_eq_mul, map_mul, map_pow, conj_ofReal, Int.cast_neg]
    field_simp [h2I]; push_cast; ring
  · simp only [Fin.mk_one, hL1, symbolMatrixAk, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, complexJ_apply_one, hu0, hu1,
      smul_eq_mul, map_mul, map_pow, conj_ofReal, Int.cast_neg]
    field_simp [h2I]; push_cast; ring_nf; simp [Complex.I_sq]

/-- Concrete disproof of $\langle L u, u \rangle_{L^2} = -\|D_t u\|_{L^2}^2$ on
$u = \mathrm{harmonicModeH2}(2\pi, 1, 1) \in X_{D_3}^{\mathrm{lit}}$ at $\Omega = 0$. -/
theorem covariant_energy_neg_sign_disproof :
    let u := harmonicModeH2 (2 * Real.pi) 1 1
    u ∈ literalDihedralH2Subspace (2 * Real.pi) 3 ∧
      IsZeroMeanH2 u ∧
      ⟪linearOpL (2 * Real.pi) 0 u, toL2CLM (2 * Real.pi) u⟫_ℝ = 2 * Real.pi ∧
      ⟪linearOpL (2 * Real.pi) 0 u, toL2CLM (2 * Real.pi) u⟫_ℝ ≠
        -‖covariantDerivH1 (2 * Real.pi) 0 (toH1CLM (2 * Real.pi) u)‖ ^ 2 := by
  intro u
  have hu_dih : u ∈ dihedralH2Subspace (2 * Real.pi) 1 3 := by
    simpa [u] using
      harmonicModeH2_mem_dihedralH2Subspace (2 * Real.pi) (W := 1) (n := 3) (by decide) 0 1
  have hu_mem : u ∈ literalDihedralH2Subspace (2 * Real.pi) 3 :=
    (mem_literalDihedralH2Subspace_fourier_modes (2 * Real.pi) (by decide) u).mpr
      ((mem_dihedralH2Subspace_iff_fourier (2 * Real.pi) (by decide) u).mp hu_dih)
  have hu_zm : IsZeroMeanH2 u :=
    isZeroMeanH2_of_mem_dihedralH2Subspace (by decide : 2 ≤ 3) (by decide : Nat.Coprime 1 3) hu_dih
  have hinner : ⟪linearOpL (2 * Real.pi) 0 u, toL2CLM (2 * Real.pi) u⟫_ℝ = 2 * Real.pi := by
    rw [inner_planarL2Per_eq_re_complex]
    have hsum := UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure Real.two_pi_pos
      (planarL2ToComplexL2LIE (2 * Real.pi) (linearOpL (2 * Real.pi) 0 u))
      (planarL2ToComplexL2LIE (2 * Real.pi) (toL2CLM (2 * Real.pi) u))
    rw [← hsum.tsum_eq, tsum_eq_single ![1]]
    · rw [mFourierCoeff_linearOpL, planarL2ToComplexL2LIE_toL2CLM,
        UnitAddTorus.TorusSobolev.toL2_apply]
      simp only [u, mFourierCoeff_harmonicModeH2, ↓reduceIte, Matrix.cons_val_zero, pow_one,
        RCLike.inner_apply]
      have hfreq : 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 * Real.pi) + 0 = 1 := by
        push_cast; field_simp [Real.pi_ne_zero]; norm_num
      rw [hfreq]; norm_num
    · intro k hk
      rw [planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]
      simp [u, mFourierCoeff_harmonicModeH2, hk]
  refine ⟨hu_mem, hu_zm, hinner, ?_⟩
  rw [← inner_linearOpL_self, hinner]; linarith [Real.pi_pos]

/-- Concrete disproof of $\hat f_{-k} = S \overline{\hat f_k}$ at $k = 1$ for
$f = \mathrm{toL2CLM}(2\pi)\,(\mathrm{harmonicModeH2}(2\pi, 1, 1))$ satisfying `revL2 (2π) f = f`.
-/
theorem vecFourierCoeff_neg_complexS_conj_disproof :
    let f := toL2CLM (2 * Real.pi) (harmonicModeH2 (2 * Real.pi) 1 1)
    f ∈ dihedralL2Subspace (2 * Real.pi) 1 3 ∧
      revL2 (2 * Real.pi) f = f ∧
      vecFourierCoeff f (-1) ≠
        complexS (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (vecFourierCoeff f 1 i)) := by
  intro f
  have hu : harmonicModeH2 (2 * Real.pi) 1 1 ∈ dihedralH2Subspace (2 * Real.pi) 1 3 := by
    simpa using harmonicModeH2_mem_dihedralH2Subspace (2 * Real.pi) (W := 1) (n := 3) (by decide)
      0 1
  have hf : f ∈ dihedralL2Subspace (2 * Real.pi) 1 3 := toL2CLM_mem_dihedralL2Subspace hu
  refine ⟨hf, (mem_dihedralL2Subspace_iff _ _ _ _).mp hf |>.2, fun heq ↦ ?_⟩
  have h1 : vecFourierCoeff f (-1) 1 =
      (complexS (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (vecFourierCoeff f 1 i))) 1 :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
  have hc1 : mFourierCoeff (planarL2ToComplexL2LIE (2 * Real.pi) f :
      UnitAddTorus (Fin 1) → ℂ) ![1] = 1 := by simp [f]
  have hcm1 : mFourierCoeff (planarL2ToComplexL2LIE (2 * Real.pi) f :
      UnitAddTorus (Fin 1) → ℂ) ![-1] = 0 := by
    have hne : (![-1] : Fin 1 → ℤ) ≠ ![1] := fun h ↦ by have := congrFun h 0; norm_num at this
    simp [f, hne]
  have hv1 : vecFourierCoeff f 1 1 = 1 / (2 * Complex.I) := by
    rw [vecFourierCoeff_apply_one, hc1, hcm1, map_zero, sub_zero]
  simp only [vecFourierCoeff_neg, complexS_apply_one, hv1] at h1
  exact (by simp [Complex.I_ne_zero] : starRingEnd ℂ (1 / (2 * Complex.I)) ≠ 0)
    (by linear_combination h1 / 2)

/-- Explicit inverse formula $(\omega k + \Omega)^{-2} P_+ + (\omega k - \Omega)^{-2} P_-$ for
$A_k$. -/
noncomputable def symbolMatrixAkInv (T Ω : ℝ) (k : ℤ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) • projPlus +
    ((((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2)⁻¹ : ℝ) : ℂ) • projMinus

/-- Modewise continuous linear isomorphism $A_k : \mathbb{C}^2 \xrightarrow{\sim} \mathbb{C}^2$
whenever $\omega k + \Omega \ne 0$ and $\omega k - \Omega \ne 0$. -/
noncomputable def symbolMatrixAkEquiv (T Ω : ℝ) (k : ℤ)
    (hplus : 2 * Real.pi * (k : ℝ) / T + Ω ≠ 0) (hminus : 2 * Real.pi * (k : ℝ) / T - Ω ≠ 0) :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse (symbolMatrixAk T Ω k) (symbolMatrixAkInv T Ω k)
    (fun v ↦ by
      have hp := pow_ne_zero 2 hplus; have hm := pow_ne_zero 2 hminus
      have hcomp : (symbolMatrixAkInv T Ω k).comp (symbolMatrixAk T Ω k) =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        rw [symbolMatrixAk_eq_proj, symbolMatrixAkInv]
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, projPlus_comp_projPlus,
          projPlus_comp_projMinus, projMinus_comp_projPlus, projMinus_comp_projMinus, smul_zero,
          add_zero, zero_add, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp,
          mul_inv_cancel₀ hm, Complex.ofReal_one, one_smul, projPlus_add_projMinus]
      exact congrArg (fun S : _ →L[ℂ] _ ↦ S v) hcomp)
    (fun v ↦ by
      have hp := pow_ne_zero 2 hplus; have hm := pow_ne_zero 2 hminus
      have hcomp : (symbolMatrixAk T Ω k).comp (symbolMatrixAkInv T Ω k) =
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        rw [symbolMatrixAk_eq_proj, symbolMatrixAkInv]
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, projPlus_comp_projPlus,
          projPlus_comp_projMinus, projMinus_comp_projPlus, projMinus_comp_projMinus, smul_zero,
          add_zero, zero_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp,
          inv_mul_cancel₀ hm, Complex.ofReal_one, one_smul, projPlus_add_projMinus]
      exact congrArg (fun S : _ →L[ℂ] _ ↦ S v) hcomp)

@[simp]
theorem coe_symbolMatrixAkEquiv (T Ω : ℝ) (k : ℤ)
    (hplus : 2 * Real.pi * (k : ℝ) / T + Ω ≠ 0) (hminus : 2 * Real.pi * (k : ℝ) / T - Ω ≠ 0) :
    (symbolMatrixAkEquiv T Ω k hplus hminus :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = symbolMatrixAk T Ω k := by rfl

theorem symm_symbolMatrixAkEquiv (T Ω : ℝ) (k : ℤ)
    (hplus : 2 * Real.pi * (k : ℝ) / T + Ω ≠ 0) (hminus : 2 * Real.pi * (k : ℝ) / T - Ω ≠ 0) :
    (symbolMatrixAkEquiv T Ω k hplus hminus).symm.toContinuousLinearMap =
      ((((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) • projPlus +
        ((((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2)⁻¹ : ℝ) : ℂ) • projMinus := by rfl

/-- Exact operator norm $\|A_k^{-1}\| = 1 / \min\{(\omega k + \Omega)^2, (\omega k - \Omega)^2\}$
on $\mathbb{C}^2$. -/
theorem norm_symbolMatrixAkInv (T Ω : ℝ) (k : ℤ)
    (hplus : 2 * Real.pi * (k : ℝ) / T + Ω ≠ 0) (hminus : 2 * Real.pi * (k : ℝ) / T - Ω ≠ 0) :
    ‖(symbolMatrixAkEquiv T Ω k hplus hminus).symm.toContinuousLinearMap‖ =
      1 / min ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) ((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2) := by
  set lp : ℝ := (2 * Real.pi * (k : ℝ) / T + Ω) ^ 2
  set lm : ℝ := (2 * Real.pi * (k : ℝ) / T - Ω) ^ 2
  have hlp : 0 < lp := sq_pos_of_ne_zero hplus
  have hlm : 0 < lm := sq_pos_of_ne_zero hminus
  have hmin_pos : 0 < min lp lm := lt_min hlp hlm
  set μ : ℝ := 1 / min lp lm
  have hμ_pos : 0 < μ := div_pos one_pos hmin_pos
  set B := (symbolMatrixAkEquiv T Ω k hplus hminus).symm.toContinuousLinearMap
  have hB : B = ((lp⁻¹ : ℝ) : ℂ) • projPlus + ((lm⁻¹ : ℝ) : ℂ) • projMinus := rfl
  apply le_antisymm
  · refine B.opNorm_le_bound hμ_pos.le fun v ↦ ?_
    have hlp_le : lp⁻¹ ≤ μ := by simpa [μ, one_div] using inv_anti₀ hmin_pos (min_le_left lp lm)
    have hlm_le : lm⁻¹ ≤ μ := by simpa [μ, one_div] using inv_anti₀ hmin_pos (min_le_right lp lm)
    have horth : ⟪((lp⁻¹ : ℝ) : ℂ) • projPlus v, ((lm⁻¹ : ℝ) : ℂ) • projMinus v⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_projPlus_projMinus, mul_zero, mul_zero]
    have hsq : ‖B v‖ ^ 2 ≤ (μ * ‖v‖) ^ 2 := by
      rw [hB, add_apply, smul_apply, smul_apply, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero,
        add_zero, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hlp.le), Real.norm_of_nonneg (inv_nonneg.mpr hlm.le),
        mul_pow, mul_pow, mul_pow, norm_sq_eq_projPlus_add_projMinus v]
      nlinarith [pow_le_pow_left₀ (inv_nonneg.mpr hlp.le) hlp_le 2,
        pow_le_pow_left₀ (inv_nonneg.mpr hlm.le) hlm_le 2,
        sq_nonneg ‖projPlus v‖, sq_nonneg ‖projMinus v‖]
    nlinarith [norm_nonneg (B v), mul_nonneg hμ_pos.le (norm_nonneg v)]
  · rcases le_total lp lm with hle | hle
    · have hBe : B eigVecPlus = ((lp⁻¹ : ℝ) : ℂ) • eigVecPlus := by
        rw [hB, add_apply, smul_apply, smul_apply, projPlus_eigVecPlus, projMinus_eigVecPlus,
          smul_zero, add_zero]
      have hop := B.le_opNorm eigVecPlus
      rw [hBe, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlp.le),
        norm_eigVecPlus, mul_one, mul_one] at hop
      simpa [μ, min_eq_left hle] using hop
    · have hBe : B eigVecMinus = ((lm⁻¹ : ℝ) : ℂ) • eigVecMinus := by
        rw [hB, add_apply, smul_apply, smul_apply, projPlus_eigVecMinus, projMinus_eigVecMinus,
          smul_zero, zero_add]
      have hop := B.le_opNorm eigVecMinus
      rw [hBe, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlm.le),
        norm_eigVecMinus, mul_one, mul_one] at hop
      simpa [μ, min_eq_right hle] using hop

/-! ### 3. Periodic Poincaré Inequality and Coercivity of $L$ -/

/-- General $\mathbb{R}^m$-valued periodic Poincaré inequality on
`PiLp 2 (fun _ : Fin m ↦ UnitAddTorus.PeriodicSobolev 1 T 1)`: for zero-mean components,
$\|u\|_{L^2} \le \frac{T}{2\pi} \|\dot u\|_{L^2}$. -/
theorem periodic_poincare_piLp {m : ℕ} {T : ℝ} [hT : Fact (0 < T)]
    (u : PiLp 2 (fun _ : Fin m ↦ UnitAddTorus.PeriodicSobolev 1 T 1))
    (hu : ∀ i : Fin m,
      UnitAddTorus.IsPeriodicZeroMean (UnitAddTorus.PeriodicSobolev.toL2 (u i))) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ UnitAddTorus.PeriodicSobolev.toL2 (u i))‖ ≤
      (T / (2 * Real.pi)) *
        Real.sqrt (∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i)) := by
  have hω_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
  have hsum_le : (2 * Real.pi / T) ^ 2 *
      (∑ i : Fin m, ‖UnitAddTorus.PeriodicSobolev.toL2 (u i)‖ ^ 2) ≤
      ∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ UnitAddTorus.periodicPoincare_le (hu i)
  have hgrad_nn : 0 ≤ ∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i) :=
    Finset.sum_nonneg fun i _ ↦ UnitAddTorus.periodicGradEnergy_nonneg (u i)
  set lhs := ‖WithLp.toLp 2 (fun i : Fin m ↦ UnitAddTorus.PeriodicSobolev.toL2 (u i))‖
  set rhs := (T / (2 * Real.pi)) *
    Real.sqrt (∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i))
  have hlhs_sq : lhs ^ 2 = ∑ i : Fin m, ‖UnitAddTorus.PeriodicSobolev.toL2 (u i)‖ ^ 2 := by
    dsimp [lhs]; rw [PiLp.norm_sq_eq_of_L2]
  have hrhs_sq : (2 * Real.pi / T) ^ 2 * rhs ^ 2 =
      ∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i) := by
    dsimp [rhs]; rw [mul_pow, Real.sq_sqrt hgrad_nn]; field_simp [hT.out.ne', Real.pi_ne_zero]
  have hsq : lhs ^ 2 ≤ rhs ^ 2 := by
    rw [← hlhs_sq, ← hrhs_sq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le (sq_pos_of_pos hω_pos)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ UnitAddTorus.PeriodicSobolev.toL2 (u i))),
    mul_nonneg (div_nonneg hT.out.le Real.two_pi_pos.le) (Real.sqrt_nonneg
      (∑ i : Fin m, UnitAddTorus.periodicGradEnergy 1 T (u i)))]

private theorem planarL2ToComplexL2LIE_derivH1 {T : ℝ} [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    planarL2ToComplexL2LIE T (derivH1 T u) =
      UnitAddTorus.TorusSobolev.toL2
        (UnitAddTorus.partialDerivL 1 T 0 0 (planarSobolevToTorusLIE T 1 u)) := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_derivH1, UnitAddTorus.TorusSobolev.toL2_apply,
    UnitAddTorus.mFourierCoeff_partialDerivL, UnitAddTorus.modeFreqL_def]

private theorem norm_planarJL2 {T : ℝ} [hT : Fact (0 < T)] (f : PlanarL2Per T) :
    ‖planarJL2 T f‖ = ‖f‖ := by
  rw [← (planarL2ToComplexL2LIE T).norm_map, ← (planarL2ToComplexL2LIE T).norm_map f]
  have hsq1 := (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
    (planarL2ToComplexL2LIE T (planarJL2 T f))).tsum_eq
  have hsq2 := (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
    (planarL2ToComplexL2LIE T f)).tsum_eq
  have hsq : ‖planarL2ToComplexL2LIE T (planarJL2 T f)‖ ^ 2 =
      ‖planarL2ToComplexL2LIE T f‖ ^ 2 := by
    rw [← hsq1, ← hsq2]; refine tsum_congr fun k ↦ ?_
    rw [mFourierCoeff_planarJL2, norm_mul, norm_I, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Exact $H^1_{\mathrm{per}}$ norm decomposition
$\|u\|_{H^1}^2 = \|u\|_{L^2}^2 + \|\dot u\|_{L^2}^2$ on `PlanarH1Per T`. -/
theorem norm_sq_planarH1Per_eq {T : ℝ} [Fact (0 < T)] (u : PlanarH1Per T) :
    ‖u‖ ^ 2 = ‖h1ToL2CLM T u‖ ^ 2 + ‖derivH1 T u‖ ^ 2 := by
  let z := planarSobolevToTorusLIE T 1 u
  have hsplit := UnitAddTorus.norm_sq_one_eq_L2_add_sum_partialDerivL z
  rw [Fin.sum_univ_one] at hsplit
  rw [← (planarSobolevToTorusLIE T 1).norm_map u,
    ← (planarL2ToComplexL2LIE T).norm_map (h1ToL2CLM T u),
    ← (planarL2ToComplexL2LIE T).norm_map (derivH1 T u),
    planarL2ToComplexL2LIE_h1ToL2CLM, planarL2ToComplexL2LIE_derivH1, hsplit]

/-- Planar periodic Poincaré inequality: for every zero-mean $u \in H^1_{\mathrm{per}}([0, T];
\mathbb{R}^2)$, $\|u\|_{L^2} \le \frac{T}{2\pi} \|\dot u\|_{L^2}$. -/
theorem periodic_poincare_planarH1 {T : ℝ} [hT : Fact (0 < T)] {u : PlanarH1Per T}
    (hu : IsZeroMeanH1 u) :
    ‖h1ToL2CLM T u‖ ≤ (T / (2 * Real.pi)) * ‖derivH1 T u‖ := by
  let z := planarSobolevToTorusLIE T 1 u
  have hz0 : mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) 0 = 0 := by
    have h0 := (isZeroMeanL2_iff_mFourierCoeff_zero (h1ToL2CLM T u)).mp (isZeroMeanH1_iff.mp hu)
    rwa [planarL2ToComplexL2LIE_h1ToL2CLM, UnitAddTorus.TorusSobolev.toL2_apply] at h0
  have hl2 : ‖h1ToL2CLM T u‖ = ‖z.val‖ := by
    rw [← (planarL2ToComplexL2LIE T).norm_map, planarL2ToComplexL2LIE_h1ToL2CLM,
      UnitAddTorus.TorusSobolev.toL2_apply]
  have hd : ‖derivH1 T u‖ = ‖(UnitAddTorus.partialDerivL 1 T 0 0 z).val‖ := by
    rw [← (planarL2ToComplexL2LIE T).norm_map, planarL2ToComplexL2LIE_derivH1,
      UnitAddTorus.TorusSobolev.toL2_apply]
  have hω_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
  have hfreq_le : (2 * Real.pi / T) ^ 2 * ‖z.val‖ ^ 2 ≤
      ‖(UnitAddTorus.partialDerivL 1 T 0 0 z).val‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_)
      ((UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out z.val).mul_left
        ((2 * Real.pi / T) ^ 2))
      (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
        (UnitAddTorus.partialDerivL 1 T 0 0 z).val)
    by_cases hk : k = 0
    · subst hk; simp [hz0]
    · rw [UnitAddTorus.mFourierCoeff_partialDerivL, norm_mul, mul_pow,
        UnitAddTorus.norm_sq_modeFreqL]
      have hsq1 : (2 * Real.pi / T) ^ 2 ≤ (2 * Real.pi * (k 0 : ℝ) / T) ^ 2 := by
        simpa [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one] using
          UnitAddTorus.two_pi_div_sq_le_periodicFreqSq T hk
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq1 (pow_nonneg hT.out.le 1))
        (sq_nonneg ‖mFourierCoeff z.val k‖)
      linarith
  rw [← hl2, ← hd] at hfreq_le
  have hrhs : (2 * Real.pi / T) ^ 2 * ((T / (2 * Real.pi)) * ‖derivH1 T u‖) ^ 2 =
      ‖derivH1 T u‖ ^ 2 := by rw [mul_pow]; field_simp [hT.out.ne', Real.pi_ne_zero]
  have hsq : ‖h1ToL2CLM T u‖ ^ 2 ≤ ((T / (2 * Real.pi)) * ‖derivH1 T u‖) ^ 2 :=
    le_of_mul_le_mul_left (hfreq_le.trans_eq hrhs.symm) (sq_pos_of_pos hω_pos)
  nlinarith [norm_nonneg (h1ToL2CLM T u),
    mul_nonneg (div_nonneg hT.out.le Real.two_pi_pos.le) (norm_nonneg (derivH1 T u))]

/-- Zero-mean $H^1_{\mathrm{per}}$ norm bound in terms of the derivative norm:
$\|u\|_{H^1}^2 \le (1 + \omega^{-2}) \|\dot u\|_{L^2}^2$ with $\omega = 2\pi / T$. -/
theorem norm_sq_planarH1Per_le_deriv {T : ℝ} [Fact (0 < T)] {u : PlanarH1Per T}
    (hu : IsZeroMeanH1 u) :
    ‖u‖ ^ 2 ≤ (1 + (2 * Real.pi / T)⁻¹ ^ 2) * ‖derivH1 T u‖ ^ 2 := by
  have hpsq : ‖h1ToL2CLM T u‖ ^ 2 ≤ ((T / (2 * Real.pi)) * ‖derivH1 T u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (periodic_poincare_planarH1 hu) 2
  rw [norm_sq_planarH1Per_eq, inv_div]; nlinarith

/-- Expanded integration-by-parts energy formula
$\langle L u, u \rangle_{L^2} = \|\dot u\|_{L^2}^2 - 2\Omega \langle J \dot u, u \rangle_{L^2} +
\Omega^2 \|u\|_{L^2}^2$. -/
theorem inner_linearOpL_self_eq_kinetic (T Ω : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ =
      ‖derivH1 T (toH1CLM T u)‖ ^ 2 -
        2 * Ω * ⟪planarJL2 T (derivH1 T (toH1CLM T u)), toL2CLM T u⟫_ℝ +
        Ω ^ 2 * ‖toL2CLM T u‖ ^ 2 := by
  have hskew : ⟪derivH1 T (toH1CLM T u), planarJL2 T (toL2CLM T u)⟫_ℝ =
      -⟪planarJL2 T (derivH1 T (toH1CLM T u)), toL2CLM T u⟫_ℝ := by
    rw [inner_planarL2Per_eq_re_complex, inner_planarL2Per_eq_re_complex, ← Complex.neg_re]
    congr 1
    refine ((UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure hT.out
      (planarL2ToComplexL2LIE T (derivH1 T (toH1CLM T u)))
      (planarL2ToComplexL2LIE T (planarJL2 T (toL2CLM T u)))).congr_fun fun k ↦ ?_).unique
      (UnitAddTorus.hasSum_inner_complex_periodicBoxMeasure hT.out
        (planarL2ToComplexL2LIE T (planarJL2 T (derivH1 T (toH1CLM T u))))
        (planarL2ToComplexL2LIE T (toL2CLM T u))).neg
    simp only [mFourierCoeff_planarJL2, RCLike.inner_apply, map_mul, conj_I]; ring
  rw [inner_linearOpL_self, covariantDerivH1_def, h1ToL2CLM_toH1CLM, norm_add_sq_real,
    inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_planarJL2, hskew]; ring

/-- Coercivity constant
$c(T, \Omega) = \frac{(1 - |\Omega| / \omega)^2}{1 + \omega^{-2}}$ with $\omega = 2\pi / T$. -/
noncomputable def coercivityConst (T Ω : ℝ) : ℝ :=
  (1 - |Ω| / (2 * Real.pi / T)) ^ 2 / (1 + (2 * Real.pi / T)⁻¹ ^ 2)

theorem coercivityConst_def (T Ω : ℝ) :
    coercivityConst T Ω =
      (1 - |Ω| / (2 * Real.pi / T)) ^ 2 / (1 + (2 * Real.pi / T)⁻¹ ^ 2) := by rfl

/-- Strict positivity $c(T, \Omega) > 0$ whenever $|\Omega| < 2\pi / T$. -/
theorem coercivityConst_pos {T Ω : ℝ} (hΩ : |Ω| < 2 * Real.pi / T) :
    0 < coercivityConst T Ω := by
  have hω : 0 < 2 * Real.pi / T := lt_of_le_of_lt (abs_nonneg Ω) hΩ
  have hsub : 0 < 1 - |Ω| / (2 * Real.pi / T) := sub_pos.mpr ((div_lt_one hω).mpr hΩ)
  rw [coercivityConst_def]; positivity

/-- Derivative coercivity estimate
$(1 - |\Omega| / \omega)^2 \|\dot u\|_{L^2}^2 \le \langle L u, u \rangle_{L^2}$ for zero-mean
$u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ under $|\Omega| < \omega = 2\pi / T$. -/
theorem coercivity_linearOpL_deriv {T Ω : ℝ} [hT : Fact (0 < T)] (hΩ : |Ω| < 2 * Real.pi / T)
    {u : PlanarH2Per T} (hu : IsZeroMeanH2 u) :
    (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 ≤
      ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := by
  let v := toH1CLM T u
  have hv_zm : IsZeroMeanH1 v := by
    rw [isZeroMeanH1_iff, h1ToL2CLM_toH1CLM]; exact isZeroMeanH2_iff.mp hu
  have hp := periodic_poincare_planarH1 hv_zm
  have htri : ‖derivH1 T v‖ ≤ ‖covariantDerivH1 T Ω v‖ + |Ω| * ‖h1ToL2CLM T v‖ := by
    have h := norm_sub_le (covariantDerivH1 T Ω v) (Ω • planarJL2 T (h1ToL2CLM T v))
    rw [covariantDerivH1_def, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      norm_planarJL2] at h
    rwa [← covariantDerivH1_def] at h
  have hmul : |Ω| * ‖h1ToL2CLM T v‖ ≤ (|Ω| / (2 * Real.pi / T)) * ‖derivH1 T v‖ := by
    calc
      |Ω| * ‖h1ToL2CLM T v‖ ≤ |Ω| * ((T / (2 * Real.pi)) * ‖derivH1 T v‖) :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg Ω)
      _ = (|Ω| / (2 * Real.pi / T)) * ‖derivH1 T v‖ := by field_simp [hT.out.ne', Real.pi_ne_zero]
  have hω : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
  have hsub_pos : 0 < 1 - |Ω| / (2 * Real.pi / T) := sub_pos.mpr ((div_lt_one hω).mpr hΩ)
  have hlow : (1 - |Ω| / (2 * Real.pi / T)) * ‖derivH1 T v‖ ≤ ‖covariantDerivH1 T Ω v‖ := by
    linarith
  rw [inner_linearOpL_self]
  simpa [v, mul_pow] using pow_le_pow_left₀ (mul_nonneg hsub_pos.le (norm_nonneg _)) hlow 2

/-- Full $H^1_{\mathrm{per}}$ coercivity of $L$:
$c(T, \Omega) \|u\|_{H^1}^2 \le \langle L u, u \rangle_{L^2}$ for all zero-mean
$u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ whenever $|\Omega| < 2\pi / T$. -/
theorem coercivity_linearOpL {T Ω : ℝ} [Fact (0 < T)] (hΩ : |Ω| < 2 * Real.pi / T)
    {u : PlanarH2Per T} (hu : IsZeroMeanH2 u) :
    coercivityConst T Ω * ‖toH1CLM T u‖ ^ 2 ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := by
  have hv_zm : IsZeroMeanH1 (toH1CLM T u) := by
    rw [isZeroMeanH1_iff, h1ToL2CLM_toH1CLM]; exact isZeroMeanH2_iff.mp hu
  have hden : (1 + (2 * Real.pi / T)⁻¹ ^ 2) ≠ 0 := by positivity
  calc
    coercivityConst T Ω * ‖toH1CLM T u‖ ^ 2
        ≤ coercivityConst T Ω * ((1 + (2 * Real.pi / T)⁻¹ ^ 2) *
            ‖derivH1 T (toH1CLM T u)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_planarH1Per_le_deriv hv_zm)
            (coercivityConst_pos hΩ).le
    _ = (1 - |Ω| / (2 * Real.pi / T)) ^ 2 * ‖derivH1 T (toH1CLM T u)‖ ^ 2 := by
        rw [coercivityConst_def]; field_simp [hden]
    _ ≤ ⟪linearOpL T Ω u, toL2CLM T u⟫_ℝ := coercivity_linearOpL_deriv hΩ hu

/-! ### 4. Nonresonance, Fredholm Index-Zero Isomorphism, and Compact Inverse $K = L^{-1}$ -/

/-- Nonresonance condition $\frac{2\pi k}{T} \ne \pm \Omega$ for all $k \in \mathbb{Z}$. -/
def IsNonresonant (T Ω : ℝ) : Prop :=
  ∀ k : ℤ, 2 * Real.pi * (k : ℝ) / T ≠ Ω ∧ 2 * Real.pi * (k : ℝ) / T ≠ -Ω

theorem isNonresonant_def (T Ω : ℝ) :
    IsNonresonant T Ω =
      (∀ k : ℤ, 2 * Real.pi * (k : ℝ) / T ≠ Ω ∧ 2 * Real.pi * (k : ℝ) / T ≠ -Ω) := by rfl

@[simp, grind =]
theorem isNonresonant_iff {T Ω : ℝ} :
    IsNonresonant T Ω ↔
      ∀ k : ℤ, 2 * Real.pi * (k : ℝ) / T ≠ Ω ∧ 2 * Real.pi * (k : ℝ) / T ≠ -Ω := by rfl

theorem isNonresonant_add_ne_zero {T Ω : ℝ} (hnr : IsNonresonant T Ω) (k : ℤ) :
    2 * Real.pi * (k : ℝ) / T + Ω ≠ 0 :=
  fun h ↦ (hnr k).2 (eq_neg_of_add_eq_zero_left h)

theorem isNonresonant_sub_ne_zero {T Ω : ℝ} (hnr : IsNonresonant T Ω) (k : ℤ) :
    2 * Real.pi * (k : ℝ) / T - Ω ≠ 0 := sub_ne_zero.mpr (hnr k).1

/-- Sub-fundamental nonzero frequencies $0 < |\Omega| < 2\pi / T$ automatically satisfy
`IsNonresonant T Ω`. -/
theorem isNonresonant_of_ne_zero_of_abs_lt {T Ω : ℝ} [hT : Fact (0 < T)] (hΩ0 : Ω ≠ 0)
    (hΩ : |Ω| < 2 * Real.pi / T) : IsNonresonant T Ω := by
  intro k
  by_cases hk : k = 0
  · subst hk; simp [hΩ0, hΩ0.symm]
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hω_pos : 0 < 2 * Real.pi / T := div_pos Real.two_pi_pos hT.out
    have hge : 2 * Real.pi / T ≤ |2 * Real.pi * (k : ℝ) / T| := by
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hT.out]
      calc
        2 * Real.pi / T = (2 * Real.pi / T) * 1 := (mul_one _).symm
        _ ≤ (2 * Real.pi / T) * |(k : ℝ)| := mul_le_mul_of_nonneg_left hk1 hω_pos.le
        _ = 2 * Real.pi * |(k : ℝ)| / T := by ring
    exact ⟨fun h ↦ by have := congrArg abs h; linarith,
      fun h ↦ by have := congrArg abs h; rw [abs_neg] at this; linarith⟩

/-- Concrete nonresonant disproof of the swapped $\mp$ sign in $A_k v_+ = (\omega k \mp \Omega)^2
v_+$ and $A_k = (\omega k - \Omega)^2 P_+ + (\omega k + \Omega)^2 P_-$ at $T = 2\pi$,
$\Omega = 1 / 2$, $k = 1$: `IsNonresonant (2 * Real.pi) (1 / 2)` holds, $A_1 v_+ = \frac{9}{4} v_+
\ne \frac{1}{4} v_+$, and $A_1 \ne \frac{1}{4} P_+ + \frac{9}{4} P_-$. -/
theorem symbolMatrixAk_eigVecPlus_sign_disproof :
    IsNonresonant (2 * Real.pi) (1 / 2) ∧
      symbolMatrixAk (2 * Real.pi) (1 / 2) 1 eigVecPlus = (9 / 4 : ℂ) • eigVecPlus ∧
      symbolMatrixAk (2 * Real.pi) (1 / 2) 1 eigVecPlus ≠
        (((2 * Real.pi * (1 : ℝ) / (2 * Real.pi) - 1 / 2) ^ 2 : ℝ) : ℂ) • eigVecPlus ∧
      symbolMatrixAk (2 * Real.pi) (1 / 2) 1 ≠
        (((2 * Real.pi * (1 : ℝ) / (2 * Real.pi) - 1 / 2) ^ 2 : ℝ) : ℂ) • projPlus +
          (((2 * Real.pi * (1 : ℝ) / (2 * Real.pi) + 1 / 2) ^ 2 : ℝ) : ℂ) • projMinus := by
  have hnr : IsNonresonant (2 * Real.pi) (1 / 2) :=
    isNonresonant_of_ne_zero_of_abs_lt (by norm_num)
      (by rw [div_self Real.two_pi_pos.ne']; norm_num)
  have hplus : (2 * Real.pi * ((1 : ℤ) : ℝ) / (2 * Real.pi) + 1 / 2) ^ 2 = (9 / 4 : ℝ) := by
    push_cast; field_simp [Real.pi_ne_zero]; norm_num
  have hminus : (2 * Real.pi * (1 : ℝ) / (2 * Real.pi) - 1 / 2) ^ 2 = (1 / 4 : ℝ) := by
    field_simp [Real.pi_ne_zero]; norm_num
  have heq : symbolMatrixAk (2 * Real.pi) (1 / 2) 1 eigVecPlus = (9 / 4 : ℂ) • eigVecPlus := by
    rw [symbolMatrixAk_eigVecPlus, hplus]; push_cast; rfl
  have hvec_ne : symbolMatrixAk (2 * Real.pi) (1 / 2) 1 eigVecPlus ≠
      (((2 * Real.pi * (1 : ℝ) / (2 * Real.pi) - 1 / 2) ^ 2 : ℝ) : ℂ) • eigVecPlus := by
    rw [heq, hminus]; push_cast
    intro h
    have hsub : ((9 / 4 : ℂ) - (1 / 4 : ℂ)) • eigVecPlus = 0 := by
      rw [sub_smul, h, sub_self]
    exact smul_ne_zero (by norm_num) eigVecPlus_ne_zero hsub
  refine ⟨hnr, heq, hvec_ne, fun hop ↦ hvec_ne ?_⟩
  have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T eigVecPlus) hop
  simpa [add_apply, smul_apply] using happ

/-- Uniform positive lower bound $\delta > 0$ on all Fourier eigenvalues
$(\omega k \pm \Omega)^2$ under `IsNonresonant T Ω` ($T > 0$). -/
theorem exists_pos_lower_bound_of_isNonresonant {T Ω : ℝ} [hT : Fact (0 < T)]
    (hnr : IsNonresonant T Ω) :
    ∃ δ > 0, ∀ k : ℤ,
      δ ≤ (2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 ∧ δ ≤ (2 * Real.pi * (k : ℝ) / T - Ω) ^ 2 := by
  let ω : ℝ := 2 * Real.pi / T
  have hω : 0 < ω := div_pos Real.two_pi_pos hT.out
  let k₀ : ℤ := ⌊-Ω / ω⌋
  let d₀ : ℝ := (2 * Real.pi * (k₀ : ℝ) / T + Ω) ^ 2
  let d₁ : ℝ := (2 * Real.pi * (((k₀ + 1 : ℤ) : ℝ)) / T + Ω) ^ 2
  let δ : ℝ := min (ω ^ 2) (min d₀ d₁)
  have hδ_pos : 0 < δ := lt_min (sq_pos_of_pos hω)
    (lt_min (sq_pos_of_ne_zero (isNonresonant_add_ne_zero hnr k₀))
      (sq_pos_of_ne_zero (isNonresonant_add_ne_zero hnr (k₀ + 1))))
  have hplus_all (k : ℤ) : δ ≤ (2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 := by
    have hrew : 2 * Real.pi * (k : ℝ) / T = ω * (k : ℝ) := by dsimp [ω]; ring
    by_cases hk0 : k = k₀
    · subst hk0; exact (min_le_right _ _).trans (min_le_left _ _)
    · by_cases hk1 : k = k₀ + 1
      · subst hk1; exact (min_le_right _ _).trans (min_le_right _ _)
      · have hle_ω : ω ^ 2 ≤ (ω * (k : ℝ) + Ω) ^ 2 := by
          rcases lt_or_gt_of_ne hk0 with hlt | hgt
          · have hkr : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast (show k ≤ k₀ - 1 by omega)
            have hmul : (k₀ : ℝ) * ω ≤ -Ω := (le_div_iff₀ hω).mp (Int.floor_le (-Ω / ω))
            have hneg : ω * (k : ℝ) + Ω ≤ -ω := by nlinarith
            nlinarith
          · have hkr : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show k₀ + 2 ≤ k by omega)
            have hmul : -Ω < ((k₀ : ℝ) + 1) * ω :=
              (div_lt_iff₀ hω).mp (Int.lt_floor_add_one (-Ω / ω))
            have hpos : ω ≤ ω * (k : ℝ) + Ω := by nlinarith
            nlinarith
        rw [hrew]; exact (min_le_left _ _).trans hle_ω
  refine ⟨δ, hδ_pos, fun k ↦ ⟨hplus_all k, ?_⟩⟩
  have hm := hplus_all (-k)
  rwa [show (2 * Real.pi * ((-k : ℤ) : ℝ) / T + Ω) ^ 2 = (2 * Real.pi * (k : ℝ) / T - Ω) ^ 2 by
    push_cast; ring] at hm

private theorem inv_symbol_sobolev_bound {T Ω δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : ∀ k : ℤ, δ ≤ (2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) (k : Fin 1 → ℤ) :
    (1 + UnitAddTorus.periodicFreqSq T k) ^ 2 *
        ((((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹) ^ 2) ≤
      ((1 + 2 * Ω ^ 2) / δ + 2) ^ 2 := by
  set a : ℝ := 2 * Real.pi * (k 0 : ℝ) / T + Ω
  have ha2 : δ ≤ a ^ 2 := hδ_le (k 0)
  have ha2_pos : 0 < a ^ 2 := lt_of_lt_of_le hδ_pos ha2
  have hfreq : UnitAddTorus.periodicFreqSq T k = (a - Ω) ^ 2 := by
    rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one]; dsimp [a]; ring
  have h1 : 1 + (a - Ω) ^ 2 ≤ (1 + 2 * Ω ^ 2) + 2 * a ^ 2 := by nlinarith [sq_nonneg (a + Ω)]
  have h2 : 1 + 2 * Ω ^ 2 ≤ ((1 + 2 * Ω ^ 2) / δ) * a ^ 2 := by
    rw [← div_le_iff₀ ha2_pos]
    exact div_le_div_of_nonneg_left (by positivity) hδ_pos ha2
  have hlin : (1 + UnitAddTorus.periodicFreqSq T k) * (a ^ 2)⁻¹ ≤ (1 + 2 * Ω ^ 2) / δ + 2 := by
    rw [hfreq, ← div_eq_mul_inv, div_le_iff₀ ha2_pos]; linarith
  have hnn : 0 ≤ (1 + UnitAddTorus.periodicFreqSq T k) * (a ^ 2)⁻¹ :=
    mul_nonneg (by simpa using (UnitAddTorus.one_add_periodicFreqSq_pow_pos T 1 k).le)
      (inv_nonneg.mpr ha2_pos.le)
  simpa [mul_pow] using pow_le_pow_left₀ hnn hlin 2

private noncomputable def torusInvLinearOpK (T Ω : ℝ) [hT : Fact (0 < T)]
    (hnr : IsNonresonant T Ω) :
    MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) →L[ℂ]
      UnitAddTorus.TorusSobolev 1 T 2 :=
  let hex := exists_pos_lower_bound_of_isNonresonant hnr
  let δ : ℝ := Classical.choose hex
  have hδ_pos : 0 < δ := (Classical.choose_spec hex).1
  have hδ_le : ∀ k : ℤ, δ ≤ (2 * Real.pi * (k : ℝ) / T + Ω) ^ 2 :=
    fun k ↦ ((Classical.choose_spec hex).2 k).1
  let C : ℝ := (1 + 2 * Ω ^ 2) / δ + 2
  have hsum_z (z : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) :
      Summable fun k : Fin 1 → ℤ ↦
        (1 + UnitAddTorus.periodicFreqSq T k) ^ 2 *
          ‖((((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) *
            mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos T 2 k).le (sq_nonneg _))
      (fun k ↦ ?_)
      ((UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out z).summable.mul_left
        (T⁻¹ * C ^ 2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (inv_symbol_sobolev_bound hδ_pos hδ_le k)
      (sq_nonneg ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖)).trans_eq ?_
    dsimp [C]; field_simp [hT.out.ne']
  let F : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) →
      UnitAddTorus.TorusSobolev 1 T 2 := fun z ↦
    UnitAddTorus.TorusSobolev.ofFourierCoeffs
      (fun k ↦ ((((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) *
        mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k)
      (hsum_z z)
  LinearMap.mkContinuous
    { toFun := F
      map_add' := fun z₁ z₂ ↦ UnitAddTorus.TorusSobolev.ext <|
        UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ by
          simp only [F, UnitAddTorus.TorusSobolev.val_add,
            UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs,
            UnitAddTorus.mFourierCoeff_add_periodic hT.out, mul_add]
      map_smul' := fun c z ↦ UnitAddTorus.TorusSobolev.ext <|
        UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ by
          simp only [F, RingHom.id_apply, UnitAddTorus.TorusSobolev.val_smul,
            UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs,
            UnitAddTorus.mFourierCoeff_smul_periodic hT.out]; ring }
    C fun z ↦ by
      change ‖F z‖ ≤ C * ‖z‖
      have hC_pos : 0 < C := by dsimp [C]; positivity
      have hsq : ‖F z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) (UnitAddTorus.TorusSobolev.hasSum_norm_sq (F z))
          ((UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out z).mul_left (C ^ 2))
        simp only [F, UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (inv_symbol_sobolev_bound hδ_pos hδ_le k)
            (sq_nonneg ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖))
          (pow_nonneg hT.out.le 1)
        dsimp [C]; linarith
      nlinarith [norm_nonneg (F z), mul_nonneg hC_pos.le (norm_nonneg z)]

private noncomputable def invLinearOpKAux (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    PlanarL2Per T →L[ℝ] PlanarH2Per T :=
  (planarSobolevToTorusLIE T 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((torusInvLinearOpK T Ω hnr).restrictScalars ℝ).comp
      (planarL2ToComplexL2LIE T).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem mFourierCoeff_invLinearOpKAux (T Ω : ℝ) [Fact (0 < T)]
    (hnr : IsNonresonant T Ω) (f : PlanarL2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 2 (invLinearOpKAux T Ω hnr f)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      ((((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) *
        mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff (((planarSobolevToTorusLIE T 2 ((planarSobolevToTorusLIE T 2).symm
      (torusInvLinearOpK T Ω hnr (planarL2ToComplexL2LIE T f)))).val :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarSobolevToTorusLIE T 2).apply_symm_apply]
  unfold torusInvLinearOpK
  exact UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs _ _ k

/-- Continuous linear isomorphism
$L : H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) \xrightarrow{\sim}
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ under `IsNonresonant T Ω`. -/
noncomputable def linearOpLEquiv (T Ω : ℝ) [hT : Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    PlanarH2Per T ≃L[ℝ] PlanarL2Per T :=
  ContinuousLinearEquiv.equivOfInverse (linearOpL T Ω) (invLinearOpKAux T Ω hnr)
    (fun u ↦ (planarSobolevToTorusLIE T 2).injective <| UnitAddTorus.TorusSobolev.ext <|
      UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ by
        have hne := pow_ne_zero 2 (isNonresonant_add_ne_zero hnr (k 0))
        rw [mFourierCoeff_invLinearOpKAux, mFourierCoeff_linearOpL, ← Complex.ofReal_pow,
          ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul])
    (fun f ↦ (planarL2ToComplexL2LIE T).injective <|
      UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ by
        have hne := pow_ne_zero 2 (isNonresonant_add_ne_zero hnr (k 0))
        rw [mFourierCoeff_linearOpL, mFourierCoeff_invLinearOpKAux, ← Complex.ofReal_pow,
          ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul])

@[simp] theorem coe_linearOpLEquiv (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    (linearOpLEquiv T Ω hnr : PlanarH2Per T →L[ℝ] PlanarL2Per T) = linearOpL T Ω := by rfl

/-- Bounded inverse operator $K = L^{-1} : L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) \to
H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ under `IsNonresonant T Ω`. -/
noncomputable def invLinearOpK (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    PlanarL2Per T →L[ℝ] PlanarH2Per T :=
  (linearOpLEquiv T Ω hnr).symm.toContinuousLinearMap

theorem invLinearOpK_def (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    invLinearOpK T Ω hnr = (linearOpLEquiv T Ω hnr).symm.toContinuousLinearMap := by rfl

@[simp] theorem linearOpL_invLinearOpK (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω)
    (f : PlanarL2Per T) : linearOpL T Ω (invLinearOpK T Ω hnr f) = f :=
  (linearOpLEquiv T Ω hnr).apply_symm_apply f

@[simp] theorem invLinearOpK_linearOpL (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω)
    (u : PlanarH2Per T) : invLinearOpK T Ω hnr (linearOpL T Ω u) = u :=
  (linearOpLEquiv T Ω hnr).symm_apply_apply u

/-- Under `IsNonresonant T Ω`, `linearOpL T Ω` is a Fredholm operator of index `0`. -/
theorem isFredholm_linearOpL (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    (linearOpL T Ω).IsFredholm ∧ (linearOpL T Ω).index = 0 := by
  rw [← coe_linearOpLEquiv T Ω hnr]
  exact ⟨(linearOpLEquiv T Ω hnr).isFredholm, (linearOpLEquiv T Ω hnr).index_eq_zero⟩

/-- Trivial kernel $\ker L = \{0\}$ under `IsNonresonant T Ω`. -/
theorem ker_linearOpL_eq_bot (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    LinearMap.ker (linearOpL T Ω).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (linearOpLEquiv T Ω hnr).injective

/-- Surjectivity $\mathrm{im}\,L = L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ under
`IsNonresonant T Ω`. -/
theorem range_linearOpL_eq_top (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    LinearMap.range (linearOpL T Ω).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (linearOpLEquiv T Ω hnr).surjective

/-- Complex scalar Fourier multiplier formula for $K = L^{-1}$. -/
@[simp] theorem mFourierCoeff_invLinearOpK (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω)
    (f : PlanarL2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 2 (invLinearOpK T Ω hnr f)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      ((((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹ : ℝ) : ℂ) *
        mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k :=
  mFourierCoeff_invLinearOpKAux T Ω hnr f k

/-- $\mathbb{C}^2$ Fourier series characterization $\widehat{(K f)}_k = A_k^{-1} \hat f_k$ of
$K = L^{-1}$. -/
theorem vecFourierCoeff_invLinearOpK (T Ω : ℝ) [Fact (0 < T)] (hnr : IsNonresonant T Ω)
    (f : PlanarL2Per T) (k : ℤ) :
    vecFourierCoeff (toL2CLM T (invLinearOpK T Ω hnr f)) k =
      (symbolMatrixAkEquiv T Ω k (isNonresonant_add_ne_zero hnr k)
        (isNonresonant_sub_ne_zero hnr k)).symm (vecFourierCoeff f k) := by
  apply (symbolMatrixAkEquiv T Ω k (isNonresonant_add_ne_zero hnr k)
    (isNonresonant_sub_ne_zero hnr k)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change symbolMatrixAk T Ω k (vecFourierCoeff (toL2CLM T (invLinearOpK T Ω hnr f)) k) = _
  rw [← vecFourierCoeff_linearOpL, linearOpL_invLinearOpK]

/-- Boundedness above of $k \mapsto 1 / \min\{(\omega k + \Omega)^2, (\omega k - \Omega)^2\}$ under
`IsNonresonant T Ω`. -/
theorem bddAbove_inv_min_eigenvalue {T Ω : ℝ} [Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    BddAbove (Set.range fun k : ℤ ↦
      1 / min ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) ((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lower_bound_of_isNonresonant hnr
  refine ⟨1 / δ, ?_⟩; rintro _ ⟨k, rfl⟩
  exact one_div_le_one_div_of_le hδ_pos (le_min (hδ k).1 (hδ k).2)

/-- $L^2_{\mathrm{per}} \to L^2_{\mathrm{per}}$ operator norm bound for $K = L^{-1}$:
$\|\iota_{L^2} \circ K\| \le \sup_{k \in \mathbb{Z}}
\frac{1}{\min\{(\omega k + \Omega)^2, (\omega k - \Omega)^2\}}$. -/
theorem norm_toL2CLM_invLinearOpK_le (T Ω : ℝ) [hT : Fact (0 < T)] (hnr : IsNonresonant T Ω) :
    ‖(toL2CLM T).comp (invLinearOpK T Ω hnr)‖ ≤
      ⨆ k : ℤ,
        1 / min ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) ((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2) := by
  let g : ℤ → ℝ := fun k ↦
    1 / min ((2 * Real.pi * (k : ℝ) / T + Ω) ^ 2) ((2 * Real.pi * (k : ℝ) / T - Ω) ^ 2)
  have hbdd : BddAbove (Set.range g) := bddAbove_inv_min_eigenvalue hnr
  set S : ℝ := ⨆ k : ℤ, g k
  have hS_nonneg : 0 ≤ S :=
    ((div_pos one_pos (lt_min (sq_pos_of_ne_zero (isNonresonant_add_ne_zero hnr 0))
      (sq_pos_of_ne_zero (isNonresonant_sub_ne_zero hnr 0)))).le).trans (le_ciSup hbdd 0)
  refine ((toL2CLM T).comp (invLinearOpK T Ω hnr)).opNorm_le_bound hS_nonneg fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  have hsq : ‖toL2CLM T (invLinearOpK T Ω hnr f)‖ ^ 2 ≤ (S * ‖f‖) ^ 2 := by
    rw [← (planarL2ToComplexL2LIE T).norm_map, ← (planarL2ToComplexL2LIE T).norm_map f,
      planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply, mul_pow]
    refine hasSum_le (fun k ↦ ?_)
      (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
        (planarSobolevToTorusLIE T 2 (invLinearOpK T Ω hnr f)).val)
      ((UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
        (planarL2ToComplexL2LIE T f)).mul_left (S ^ 2))
    rw [mFourierCoeff_invLinearOpK, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
    have hplus : 0 < (2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2 :=
      sq_pos_of_ne_zero (isNonresonant_add_ne_zero hnr (k 0))
    have hminus : 0 < (2 * Real.pi * (k 0 : ℝ) / T - Ω) ^ 2 :=
      sq_pos_of_ne_zero (isNonresonant_sub_ne_zero hnr (k 0))
    have h1 : ((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹ ≤ g (k 0) := by
      simpa [g, one_div] using inv_anti₀ (lt_min hplus hminus) (min_le_left _ _)
    have hle_S2 : (((2 * Real.pi * (k 0 : ℝ) / T + Ω) ^ 2)⁻¹) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hplus.le) (h1.trans (le_ciSup hbdd (k 0))) 2
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_S2 (pow_nonneg hT.out.le 1))
      (sq_nonneg ‖mFourierCoeff (planarL2ToComplexL2LIE T f) k‖)
    linarith
  nlinarith [norm_nonneg (toL2CLM T (invLinearOpK T Ω hnr f)), mul_nonneg hS_nonneg (norm_nonneg f)]

/-- Rellich compactness of $\iota_{L^2} \circ K : L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2) \to
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
theorem isCompactOperator_toL2CLM_comp_invLinearOpK (T Ω : ℝ) [Fact (0 < T)]
    (hnr : IsNonresonant T Ω) :
    IsCompactOperator ((toL2CLM T).comp (invLinearOpK T Ω hnr)) :=
  (isCompactOperator_toL2CLM T).comp_clm (invLinearOpK T Ω hnr)

/-! ### 5. Dihedral Equivariance of $L$ and Restricted Isomorphism $X_{D_n} \xrightarrow{\sim}
Z_{D_n}$ -/

/-- Time-shift equivariance of `linearOpL`. -/
theorem shiftL2_linearOpL (T Ω : ℝ) [hT : Fact (0 < T)] (s : ℝ) (u : PlanarH2Per T) :
    shiftL2 T s (linearOpL T Ω u) = linearOpL T Ω (shiftSobolev T 2 s u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_shiftL2, mFourierCoeff_linearOpL, mFourierCoeff_linearOpL,
    mFourierCoeff_shiftSobolev]; ring

/-- Planar rotation equivariance of `linearOpL`. -/
theorem rotL2_linearOpL (T Ω : ℝ) [hT : Fact (0 < T)] (θ : ℝ) (u : PlanarH2Per T) :
    rotL2 T θ (linearOpL T Ω u) = linearOpL T Ω (rotSobolev T 2 θ u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_rotL2, mFourierCoeff_linearOpL, mFourierCoeff_linearOpL,
    mFourierCoeff_rotSobolev]; ring

/-- Dihedral time-reversal reflection equivariance of `linearOpL`. -/
theorem revL2_linearOpL (T Ω : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    revL2 T (linearOpL T Ω u) = linearOpL T Ω (revSobolev T 2 u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [mFourierCoeff_revL2, mFourierCoeff_linearOpL, map_mul, map_pow, conj_ofReal,
    mFourierCoeff_linearOpL, mFourierCoeff_revSobolev]

/-- `linearOpL` maps the $(W, n)$-dihedral Sobolev subspace $X_{D_n}$ into $Z_{D_n}$. -/
theorem linearOpL_mem_dihedralL2Subspace {T Ω : ℝ} [Fact (0 < T)] {W n : ℕ} {u : PlanarH2Per T}
    (hu : u ∈ dihedralH2Subspace T W n) : linearOpL T Ω u ∈ dihedralL2Subspace T W n := by
  rw [mem_dihedralH2Subspace_iff] at hu
  rw [mem_dihedralL2Subspace_iff, shiftL2_linearOpL, rotL2_linearOpL, revL2_linearOpL, hu.1, hu.2]
  exact ⟨rfl, rfl⟩

/-- `invLinearOpK` maps the $(W, n)$-dihedral $L^2$ subspace $Z_{D_n}$ into $X_{D_n}$. -/
theorem invLinearOpK_mem_dihedralH2Subspace {T Ω : ℝ} [Fact (0 < T)] {W n : ℕ}
    (hnr : IsNonresonant T Ω) {f : PlanarL2Per T} (hf : f ∈ dihedralL2Subspace T W n) :
    invLinearOpK T Ω hnr f ∈ dihedralH2Subspace T W n := by
  rw [mem_dihedralL2Subspace_iff] at hf; rw [mem_dihedralH2Subspace_iff]
  refine ⟨(linearOpLEquiv T Ω hnr).injective ?_, (linearOpLEquiv T Ω hnr).injective ?_⟩
  · change linearOpL T Ω _ = linearOpL T Ω _
    rw [← shiftL2_linearOpL, ← rotL2_linearOpL, linearOpL_invLinearOpK, hf.1]
  · change linearOpL T Ω _ = linearOpL T Ω _
    rw [← revL2_linearOpL, linearOpL_invLinearOpK, hf.2]

/-- Restriction of `linearOpL T Ω` to the $(W, n)$-dihedral subspaces $X_{D_n} \to Z_{D_n}$. -/
noncomputable def linearOpLDihedralCLM (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ) :
    dihedralH2Subspace T W n →L[ℝ] dihedralL2Subspace T W n :=
  ((linearOpL T Ω).domRestrict (dihedralH2Subspace T W n)).codRestrict (dihedralL2Subspace T W n)
    fun u ↦ linearOpL_mem_dihedralL2Subspace u.2

@[simp] theorem coe_linearOpLDihedralCLM_apply (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (u : dihedralH2Subspace T W n) :
    (linearOpLDihedralCLM T Ω W n u : PlanarL2Per T) = linearOpL T Ω u := by rfl

/-- Restricted bounded linear isomorphism $L|_{X_{D_n}} : X_{D_n} \xrightarrow{\sim} Z_{D_n}$ on
$(W, n)$-dihedral subspaces under `IsNonresonant T Ω`. -/
noncomputable def linearOpLDihedralEquiv (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (hnr : IsNonresonant T Ω) :
    dihedralH2Subspace T W n ≃L[ℝ] dihedralL2Subspace T W n :=
  ContinuousLinearEquiv.equivOfInverse (linearOpLDihedralCLM T Ω W n)
    (((invLinearOpK T Ω hnr).domRestrict (dihedralL2Subspace T W n)).codRestrict
      (dihedralH2Subspace T W n) fun f ↦ invLinearOpK_mem_dihedralH2Subspace hnr f.2)
    (fun u ↦ Subtype.ext (invLinearOpK_linearOpL T Ω hnr u.1))
    (fun f ↦ Subtype.ext (linearOpL_invLinearOpK T Ω hnr f.1))

@[simp] theorem coe_linearOpLDihedralEquiv (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (hnr : IsNonresonant T Ω) :
    (linearOpLDihedralEquiv T Ω W n hnr :
      dihedralH2Subspace T W n →L[ℝ] dihedralL2Subspace T W n) =
      linearOpLDihedralCLM T Ω W n := by rfl

@[simp] theorem coe_linearOpLDihedralEquiv_apply (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (hnr : IsNonresonant T Ω) (u : dihedralH2Subspace T W n) :
    (linearOpLDihedralEquiv T Ω W n hnr u : PlanarL2Per T) = linearOpL T Ω u := by rfl

@[simp] theorem coe_linearOpLDihedralEquiv_symm_apply (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (hnr : IsNonresonant T Ω) (f : dihedralL2Subspace T W n) :
    ((linearOpLDihedralEquiv T Ω W n hnr).symm f : PlanarH2Per T) = invLinearOpK T Ω hnr f := by
  rfl

/-- Under `IsNonresonant T Ω`, `linearOpLDihedralCLM T Ω W n` is Fredholm of index `0`. -/
theorem isFredholm_linearOpLDihedralCLM (T Ω : ℝ) [Fact (0 < T)] (W n : ℕ)
    (hnr : IsNonresonant T Ω) :
    (linearOpLDihedralCLM T Ω W n).IsFredholm ∧ (linearOpLDihedralCLM T Ω W n).index = 0 := by
  rw [← coe_linearOpLDihedralEquiv T Ω W n hnr]
  exact ⟨(linearOpLDihedralEquiv T Ω W n hnr).isFredholm,
    (linearOpLDihedralEquiv T Ω W n hnr).index_eq_zero⟩

end Papers.arxiv_2511_14170
