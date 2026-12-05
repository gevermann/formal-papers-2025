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

public import Papers.arxiv_2511_14170.FunctionalSetting

import PaperLib.Analysis.TorusSobolev.Operators
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Dihedral Symmetry Subspaces, Fourier Spectral Characterization, and Nonlinear Operator $N$

This module formalizes under standard Lean axioms the $(W, n)$-dihedrally symmetric closed
subspaces $X_{D_n} \subset H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ and $Z_{D_n} \subset
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$, the literal ($W = 1$) subspace, the Fourier spectral
characterization $k \equiv W \pmod n$ with conjugate symmetry $\hat u_{-k} = \overline{\hat u_k}$
(and real-mode symmetry $\hat u_k \in \mathbb{R}$), circular harmonic modes
$r e^{i (W + \ell n) \omega t}$, and the singular $n$-body gravitational nonlinear operator $N$.

## Main declarations

* `shiftL2`, `shiftSobolev`, `rotL2`, `rotSobolev`, `revL2`, `revSobolev`: bounded time-shift,
  planar rotation, and time-reversal reflection operators on $L^2_{\mathrm{per}}$ and
  $H^m_{\mathrm{per}}$.
* `dihedralL2Subspace`, `dihedralH1Subspace`, `dihedralH2Subspace`,
  `literalDihedralH2Subspace`: $(W, n)$-dihedral closed subspaces and the $W = 1$ literal subspace.
* `mem_dihedralL2Subspace_iff_fourier`, `mem_dihedralH2Subspace_iff_fourier`,
  `mem_literalDihedralH2Subspace_fourier_modes`, `isZeroMeanL2_of_mem_dihedralL2Subspace`,
  `isZeroMeanH2_of_mem_dihedralH2Subspace`: Fourier spectral characterization and zero-mean property
  for $n \ge 2$, $\gcd(W, n) = 1$.
* `harmonicModeH2`, `harmonicModeH2_mem_dihedralH2Subspace`, `evalH2_harmonicModeH2`: circular
  harmonic modes $t \mapsto r (\cos((W + \ell n) \omega t), \sin((W + \ell n) \omega t))$ in
  $X_{D_n}$.
* `dihedralPointwiseForce`, `nonlinearOpN`, `nonlinearOpN_eq_toLp`, `coeFn_nonlinearOpN_ae`:
  pointwise gravitational interaction force and $L^2_{\mathrm{per}}$-valued nonlinear operator $N$
  on the collision-free domain.

## Source correspondence

* Remark 2.2 (`rem:spectral-XDn`, `FinalMawhin.tex`, lines 287–311):
  `mem_dihedralL2Subspace_iff_fourier`, `mem_dihedralH2Subspace_iff_fourier`,
  `mem_literalDihedralH2Subspace_fourier_modes`, `isZeroMeanH2_of_mem_dihedralH2Subspace`.
* Section 3.1 (`FinalMawhin.tex`, lines 496–515): `dihedralH2Subspace`,
  `literalDihedralH2Subspace`, `dihedralL2Subspace`, `harmonicModeH2`.
* Section 3.2 (`eq:N-def`, `FinalMawhin.tex`, lines 533–556): `dihedralPointwiseForce`,
  `nonlinearOpN`.
-/

public section

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2511_14170

/-! ### 1. Time-Shift, Planar Rotation, and Reflection Operators on $L^2$ and $H^m$ -/

private noncomputable def torusShiftSobolevCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) (s : ℝ) :
    UnitAddTorus.TorusSobolev 1 T m →L[ℂ] UnitAddTorus.TorusSobolev 1 T m :=
  UnitAddTorus.torusMultiplierCLM (d := 1) (L := T) (m := m) (s := 0)
    (fun k ↦ Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I))
    ⟨1, fun k ↦ by rw [pow_zero, mul_one, Complex.norm_exp_ofReal_mul_I]⟩

private noncomputable def torusShiftL2CLM (T : ℝ) [hT : Fact (0 < T)] (s : ℝ) :
    MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) :=
  (UnitAddTorus.torusComplexL2ToVolCLE 1 hT.out).symm.toContinuousLinearMap.comp
    ((UnitAddTorus.scalarMultiplierCLM (d := Fin 1)
        (fun k ↦ Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I))
        ⟨1, fun k ↦ by rw [Complex.norm_exp_ofReal_mul_I]⟩).comp
      (UnitAddTorus.torusComplexL2ToVolCLE 1 hT.out).toContinuousLinearMap)

/-- Time-shift operator $u \mapsto u(\cdot + s)$ on `PlanarL2Per T`. -/
noncomputable def shiftL2 (T : ℝ) [Fact (0 < T)] (s : ℝ) : PlanarL2Per T →L[ℝ] PlanarL2Per T :=
  (planarL2ToComplexL2LIE T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((torusShiftL2CLM T s).restrictScalars ℝ).comp
      (planarL2ToComplexL2LIE T).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Time-shift operator $u \mapsto u(\cdot + s)$ on `PlanarSobolev T m`. -/
noncomputable def shiftSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) (s : ℝ) :
    PlanarSobolev T m →L[ℝ] PlanarSobolev T m :=
  (planarSobolevToTorusLIE T m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((torusShiftSobolevCLM T m s).restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T m).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem mFourierCoeff_shiftL2 (T : ℝ) [hT : Fact (0 < T)] (s : ℝ) (f : PlanarL2Per T)
    (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (shiftL2 T s f) : UnitAddTorus (Fin 1) → ℂ) k =
      Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I) *
        mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff ((planarL2ToComplexL2LIE T ((planarL2ToComplexL2LIE T).symm
      (torusShiftL2CLM T s (planarL2ToComplexL2LIE T f))) :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarL2ToComplexL2LIE T).apply_symm_apply]
  change mFourierCoeff (((UnitAddTorus.torusComplexL2ToVolCLE 1 hT.out).symm
      (UnitAddTorus.scalarMultiplierCLM (d := Fin 1)
        (fun k ↦ Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I))
        ⟨1, fun k ↦ by rw [Complex.norm_exp_ofReal_mul_I]⟩
        (UnitAddTorus.torusComplexL2ToVolCLE 1 hT.out (planarL2ToComplexL2LIE T f)))) :
          UnitAddTorus (Fin 1) → ℂ) k = _
  rw [UnitAddTorus.mFourierCoeff_torusComplexL2ToVolCLE_symm,
    UnitAddTorus.mFourierCoeff_scalarMultiplierCLM,
    UnitAddTorus.mFourierCoeff_torusComplexL2ToVolCLE]

@[simp]
theorem mFourierCoeff_shiftSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) (s : ℝ) (u : PlanarSobolev T m)
    (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T m (shiftSobolev T m s u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I) *
        mFourierCoeff ((planarSobolevToTorusLIE T m u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff (((planarSobolevToTorusLIE T m ((planarSobolevToTorusLIE T m).symm
      (torusShiftSobolevCLM T m s (planarSobolevToTorusLIE T m u)))).val :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarSobolevToTorusLIE T m).apply_symm_apply]
  exact UnitAddTorus.mFourierCoeff_torusMultiplierCLM _ _ _ k

theorem h1ToL2CLM_shiftSobolev (T : ℝ) [hT : Fact (0 < T)] (s : ℝ) (u : PlanarH1Per T) :
    h1ToL2CLM T (shiftSobolev T 1 s u) = shiftL2 T s (h1ToL2CLM T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarL2ToComplexL2LIE_h1ToL2CLM, mFourierCoeff_shiftL2, planarL2ToComplexL2LIE_h1ToL2CLM,
    UnitAddTorus.TorusSobolev.toL2_apply, UnitAddTorus.TorusSobolev.toL2_apply,
    mFourierCoeff_shiftSobolev]

theorem toH1CLM_shiftSobolev (T : ℝ) [hT : Fact (0 < T)] (s : ℝ) (u : PlanarH2Per T) :
    toH1CLM T (shiftSobolev T 2 s u) = shiftSobolev T 1 s (toH1CLM T u) := by
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
    mFourierCoeff_shiftSobolev, mFourierCoeff_shiftSobolev, planarSobolevToTorusLIE_toH1CLM,
    UnitAddTorus.TorusSobolev.val_toLower]

theorem toL2CLM_shiftSobolev (T : ℝ) [Fact (0 < T)] (s : ℝ) (u : PlanarH2Per T) :
    toL2CLM T (shiftSobolev T 2 s u) = shiftL2 T s (toL2CLM T u) := by
  rw [toL2CLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    toH1CLM_shiftSobolev, h1ToL2CLM_shiftSobolev]

theorem evalH1_shiftSobolev (T : ℝ) [Fact (0 < T)] (s : ℝ) (u : PlanarH1Per T) (t : ℝ) :
    evalH1 (shiftSobolev T 1 s u) t = evalH1 u (t + s) := by
  apply planeComplexLIE.injective
  rw [evalH1_def, h1ToContCLM_apply_planeComplexLIE, evalH1_def, h1ToContCLM_apply_planeComplexLIE]
  refine tsum_congr fun k ↦ ?_
  rw [mFourierCoeff_shiftSobolev, mul_comm (Complex.exp _) _, mul_assoc]
  congr 1
  have hm : ∀ r : ℝ, mFourier k (fun _ : Fin 1 ↦ ((r / T : ℝ) : UnitAddCircle)) =
      Complex.exp ((2 * Real.pi * (k 0 : ℝ) * r / T : ℝ) * Complex.I) := fun r ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
    congr 1; push_cast; ring
  rw [hm t, hm (t + s), mul_comm (Complex.exp _), ← Complex.exp_add]
  congr 2; push_cast; ring

theorem evalH2_shiftSobolev (T : ℝ) [Fact (0 < T)] (s : ℝ) (u : PlanarH2Per T) (t : ℝ) :
    evalH2 (shiftSobolev T 2 s u) t = evalH2 u (t + s) := by
  rw [evalH2_eq_evalH1_toH1CLM, toH1CLM_shiftSobolev, evalH1_shiftSobolev,
    ← evalH2_eq_evalH1_toH1CLM]

/-- Rotation operator $u \mapsto R_\theta u$ on `PlanarL2Per T`. -/
noncomputable def rotL2 (T θ : ℝ) : PlanarL2Per T →L[ℝ] PlanarL2Per T :=
  (planarRot θ).compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T)

/-- Rotation operator $u \mapsto R_\theta u$ on `PlanarSobolev T m`. -/
noncomputable def rotSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) (θ : ℝ) :
    PlanarSobolev T m →L[ℝ] PlanarSobolev T m :=
  (planarSobolevToTorusLIE T m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((((Complex.exp ((θ : ℂ) * Complex.I) •
        ContinuousLinearMap.id ℂ (UnitAddTorus.TorusSobolev 1 T m))).restrictScalars ℝ).comp
      (planarSobolevToTorusLIE T m).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem mFourierCoeff_rotL2 (T : ℝ) [hT : Fact (0 < T)] (θ : ℝ) (f : PlanarL2Per T)
    (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (rotL2 T θ f) : UnitAddTorus (Fin 1) → ℂ) k =
      Complex.exp ((θ : ℂ) * Complex.I) *
        mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k := by
  have hae : (planarL2ToComplexL2LIE T (rotL2 T θ f) : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      (Complex.exp ((θ : ℂ) * Complex.I) • planarL2ToComplexL2LIE T f :
        Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) := by
    have h1 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T (rotL2 T θ f))
    have h2 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T f)
    have h3 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      ((planarRot θ).coeFn_compLpL (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T) f)
    have h4 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) (planarL2ToComplexL2LIE T f))
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1]
    change planeComplexLIE (((planarRot θ).compLpL 2 (UnitAddTorus.periodicBoxMeasure 1 T) f) x) =
      _
    rw [hx3, planeComplexLIE_planarRot, ← hx2, hx4, Pi.smul_apply, smul_eq_mul]
  rw [UnitAddTorus.mFourierCoeff_congr_ae hae k,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out]

@[simp]
theorem mFourierCoeff_rotSobolev (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (θ : ℝ)
    (u : PlanarSobolev T m) (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T m (rotSobolev T m θ u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      Complex.exp ((θ : ℂ) * Complex.I) *
        mFourierCoeff ((planarSobolevToTorusLIE T m u).val : UnitAddTorus (Fin 1) → ℂ) k := by
  change mFourierCoeff ((planarSobolevToTorusLIE T m ((planarSobolevToTorusLIE T m).symm
      (Complex.exp ((θ : ℂ) * Complex.I) • (planarSobolevToTorusLIE T m u)))).val :
        UnitAddTorus (Fin 1) → ℂ) k = _
  rw [(planarSobolevToTorusLIE T m).apply_symm_apply, UnitAddTorus.TorusSobolev.val_smul,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out]

theorem h1ToL2CLM_rotSobolev (T : ℝ) [hT : Fact (0 < T)] (θ : ℝ) (u : PlanarH1Per T) :
    h1ToL2CLM T (rotSobolev T 1 θ u) = rotL2 T θ (h1ToL2CLM T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarL2ToComplexL2LIE_h1ToL2CLM, mFourierCoeff_rotL2, planarL2ToComplexL2LIE_h1ToL2CLM,
    UnitAddTorus.TorusSobolev.toL2_apply, UnitAddTorus.TorusSobolev.toL2_apply,
    mFourierCoeff_rotSobolev]

theorem toH1CLM_rotSobolev (T : ℝ) [hT : Fact (0 < T)] (θ : ℝ) (u : PlanarH2Per T) :
    toH1CLM T (rotSobolev T 2 θ u) = rotSobolev T 1 θ (toH1CLM T u) := by
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
    mFourierCoeff_rotSobolev, mFourierCoeff_rotSobolev, planarSobolevToTorusLIE_toH1CLM,
    UnitAddTorus.TorusSobolev.val_toLower]

theorem toL2CLM_rotSobolev (T : ℝ) [Fact (0 < T)] (θ : ℝ) (u : PlanarH2Per T) :
    toL2CLM T (rotSobolev T 2 θ u) = rotL2 T θ (toL2CLM T u) := by
  rw [toL2CLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    toH1CLM_rotSobolev, h1ToL2CLM_rotSobolev]

theorem evalH1_rotSobolev (T : ℝ) [Fact (0 < T)] (θ : ℝ) (u : PlanarH1Per T) (t : ℝ) :
    evalH1 (rotSobolev T 1 θ u) t = planarRot θ (evalH1 u t) := by
  apply planeComplexLIE.injective
  rw [planeComplexLIE_planarRot, evalH1_def, h1ToContCLM_apply_planeComplexLIE, evalH1_def,
    h1ToContCLM_apply_planeComplexLIE, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mFourierCoeff_rotSobolev, mul_assoc]

theorem evalH2_rotSobolev (T : ℝ) [Fact (0 < T)] (θ : ℝ) (u : PlanarH2Per T) (t : ℝ) :
    evalH2 (rotSobolev T 2 θ u) t = planarRot θ (evalH2 u t) := by
  rw [evalH2_eq_evalH1_toH1CLM, toH1CLM_rotSobolev, evalH1_rotSobolev, ← evalH2_eq_evalH1_toH1CLM]

private noncomputable def torusConjL2Fun (T : ℝ) (hT : 0 < T)
    (z : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) :
    MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) :=
  UnitAddTorus.ofFourierCoeffsL2 hT
    (fun k ↦ starRingEnd ℂ (mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k))
    (by
      have hhas := (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT z).summable
      have hsum : Summable fun k : Fin 1 → ℤ ↦
          ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
        have hm := hhas.mul_left T⁻¹
        simpa [pow_one, mul_left_comm, hT.ne'] using hm
      exact hsum.congr fun k ↦ by rw [Complex.norm_conj])

private theorem mFourierCoeff_torusConjL2Fun (T : ℝ) (hT : 0 < T)
    (z : MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T)) (k : Fin 1 → ℤ) :
    mFourierCoeff (torusConjL2Fun T hT z : UnitAddTorus (Fin 1) → ℂ) k =
      starRingEnd ℂ (mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k) :=
  UnitAddTorus.mFourierCoeff_ofFourierCoeffsL2 hT _ _ k

private noncomputable def torusConjL2Map (T : ℝ) [hT : Fact (0 < T)] :
    MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) where
  toFun := torusConjL2Fun T hT.out
  map_add' z₁ z₂ := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    rw [UnitAddTorus.mFourierCoeff_add_periodic hT.out, mFourierCoeff_torusConjL2Fun,
      mFourierCoeff_torusConjL2Fun, mFourierCoeff_torusConjL2Fun,
      UnitAddTorus.mFourierCoeff_add_periodic hT.out, map_add]
  map_smul' c z := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    have hsmul : c • z = ((c : ℝ) : ℂ) • z := rfl
    have hsmul' : (RingHom.id ℝ c) • torusConjL2Fun T hT.out z =
        ((c : ℝ) : ℂ) • torusConjL2Fun T hT.out z := rfl
    rw [hsmul, hsmul', mFourierCoeff_torusConjL2Fun,
      UnitAddTorus.mFourierCoeff_smul_periodic hT.out]
    rw [UnitAddTorus.mFourierCoeff_smul_periodic hT.out, mFourierCoeff_torusConjL2Fun,
      map_mul, Complex.conj_ofReal]
  norm_map' z := by
    change ‖torusConjL2Fun T hT.out z‖ = ‖z‖
    have hsq1 := (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out z).tsum_eq
    have hsq2 := (UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure hT.out
      (torusConjL2Fun T hT.out z)).tsum_eq
    have hts : (∑' k : Fin 1 → ℤ,
          T ^ 1 * ‖mFourierCoeff (torusConjL2Fun T hT.out z : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2) =
        ∑' k : Fin 1 → ℤ, T ^ 1 * ‖mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
      refine tsum_congr fun k ↦ ?_
      rw [mFourierCoeff_torusConjL2Fun, Complex.norm_conj]
    have hsq : ‖torusConjL2Fun T hT.out z‖ ^ 2 = ‖z‖ ^ 2 := by rw [← hsq2, hts, hsq1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def torusConjSobolevFun (T : ℝ) [hT : Fact (0 < T)] (m : ℕ)
    (z : UnitAddTorus.TorusSobolev 1 T m) : UnitAddTorus.TorusSobolev 1 T m :=
  UnitAddTorus.TorusSobolev.ofFourierCoeffs
    (fun k ↦ starRingEnd ℂ (mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k))
    (by
      have hhas := (UnitAddTorus.TorusSobolev.hasSum_norm_sq z).summable
      have hsum : Summable fun k : Fin 1 → ℤ ↦
          (1 + UnitAddTorus.periodicFreqSq T k) ^ m *
            ‖mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k‖ ^ 2 := by
        have hm := hhas.mul_left T⁻¹
        simpa [pow_one, mul_assoc, hT.out.ne'] using hm
      exact hsum.congr fun k ↦ by rw [Complex.norm_conj])

private theorem mFourierCoeff_torusConjSobolevFun (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (z : UnitAddTorus.TorusSobolev 1 T m) (k : Fin 1 → ℤ) :
    mFourierCoeff ((torusConjSobolevFun T m z).val : UnitAddTorus (Fin 1) → ℂ) k =
      starRingEnd ℂ (mFourierCoeff (z.val : UnitAddTorus (Fin 1) → ℂ) k) :=
  UnitAddTorus.TorusSobolev.mFourierCoeff_ofFourierCoeffs _ _ k

private noncomputable def torusConjSobolevMap (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) :
    UnitAddTorus.TorusSobolev 1 T m →ₗᵢ[ℝ] UnitAddTorus.TorusSobolev 1 T m where
  toFun := torusConjSobolevFun T m
  map_add' z₁ z₂ := by
    apply UnitAddTorus.TorusSobolev.ext
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    rw [mFourierCoeff_torusConjSobolevFun, UnitAddTorus.TorusSobolev.val_add,
      UnitAddTorus.mFourierCoeff_add_periodic hT.out, map_add,
      UnitAddTorus.TorusSobolev.val_add, UnitAddTorus.mFourierCoeff_add_periodic hT.out,
      mFourierCoeff_torusConjSobolevFun, mFourierCoeff_torusConjSobolevFun]
  map_smul' c z := by
    apply UnitAddTorus.TorusSobolev.ext
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    have hsmul : c • z = (c : ℂ) • z := rfl
    have hsmul' : (RingHom.id ℝ c) • torusConjSobolevFun T m z =
        (c : ℂ) • torusConjSobolevFun T m z := rfl
    rw [hsmul, hsmul', mFourierCoeff_torusConjSobolevFun, UnitAddTorus.TorusSobolev.val_smul,
      UnitAddTorus.mFourierCoeff_smul_periodic hT.out, map_mul, Complex.conj_ofReal,
      UnitAddTorus.TorusSobolev.val_smul, UnitAddTorus.mFourierCoeff_smul_periodic hT.out,
      mFourierCoeff_torusConjSobolevFun]
  norm_map' z := by
    change ‖torusConjSobolevFun T m z‖ = ‖z‖
    have hsq1 := UnitAddTorus.TorusSobolev.norm_sq_eq_tsum z
    have hsq2 := UnitAddTorus.TorusSobolev.norm_sq_eq_tsum (torusConjSobolevFun T m z)
    have hsq : ‖torusConjSobolevFun T m z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hsq2, hsq1]
      congr 1
      refine tsum_congr fun k ↦ ?_
      rw [mFourierCoeff_torusConjSobolevFun, Complex.norm_conj]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Time-reversal reflection operator $u \mapsto S u(-\cdot)$ on `PlanarL2Per T`. -/
noncomputable def revL2 (T : ℝ) [Fact (0 < T)] : PlanarL2Per T →L[ℝ] PlanarL2Per T :=
  (planarL2ToComplexL2LIE T).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((torusConjL2Map T).toContinuousLinearMap.comp
      (planarL2ToComplexL2LIE T).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Time-reversal reflection operator $u \mapsto S u(-\cdot)$ on `PlanarSobolev T m`. -/
noncomputable def revSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    PlanarSobolev T m →L[ℝ] PlanarSobolev T m :=
  (planarSobolevToTorusLIE T m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((torusConjSobolevMap T m).toContinuousLinearMap.comp
      (planarSobolevToTorusLIE T m).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem mFourierCoeff_revL2 (T : ℝ) [hT : Fact (0 < T)] (f : PlanarL2Per T) (k : Fin 1 → ℤ) :
    mFourierCoeff (planarL2ToComplexL2LIE T (revL2 T f) : UnitAddTorus (Fin 1) → ℂ) k =
      starRingEnd ℂ (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k) := by
  change mFourierCoeff ((planarL2ToComplexL2LIE T ((planarL2ToComplexL2LIE T).symm
      (torusConjL2Map T (planarL2ToComplexL2LIE T f))) : UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarL2ToComplexL2LIE T).apply_symm_apply]
  exact mFourierCoeff_torusConjL2Fun T hT.out _ k

@[simp]
theorem mFourierCoeff_revSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : PlanarSobolev T m)
    (k : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T m (revSobolev T m u)).val :
        UnitAddTorus (Fin 1) → ℂ) k =
      starRingEnd ℂ
        (mFourierCoeff ((planarSobolevToTorusLIE T m u).val : UnitAddTorus (Fin 1) → ℂ) k) := by
  change mFourierCoeff (((planarSobolevToTorusLIE T m ((planarSobolevToTorusLIE T m).symm
      (torusConjSobolevMap T m (planarSobolevToTorusLIE T m u)))).val :
        UnitAddTorus (Fin 1) → ℂ)) k = _
  rw [(planarSobolevToTorusLIE T m).apply_symm_apply]
  exact mFourierCoeff_torusConjSobolevFun T m _ k

theorem h1ToL2CLM_revSobolev (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH1Per T) :
    h1ToL2CLM T (revSobolev T 1 u) = revL2 T (h1ToL2CLM T u) := by
  apply (planarL2ToComplexL2LIE T).injective
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarL2ToComplexL2LIE_h1ToL2CLM, mFourierCoeff_revL2, planarL2ToComplexL2LIE_h1ToL2CLM,
    UnitAddTorus.TorusSobolev.toL2_apply, UnitAddTorus.TorusSobolev.toL2_apply,
    mFourierCoeff_revSobolev]

theorem toH1CLM_revSobolev (T : ℝ) [hT : Fact (0 < T)] (u : PlanarH2Per T) :
    toH1CLM T (revSobolev T 2 u) = revSobolev T 1 (toH1CLM T u) := by
  apply (planarSobolevToTorusLIE T 1).injective
  apply UnitAddTorus.TorusSobolev.ext
  refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
  rw [planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
    mFourierCoeff_revSobolev, mFourierCoeff_revSobolev, planarSobolevToTorusLIE_toH1CLM,
    UnitAddTorus.TorusSobolev.val_toLower]

theorem toL2CLM_revSobolev (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    toL2CLM T (revSobolev T 2 u) = revL2 T (toL2CLM T u) := by
  rw [toL2CLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    toH1CLM_revSobolev, h1ToL2CLM_revSobolev]

theorem evalH1_revSobolev (T : ℝ) [Fact (0 < T)] (u : PlanarH1Per T) (t : ℝ) :
    evalH1 (revSobolev T 1 u) t = planarS (evalH1 u (-t)) := by
  apply planeComplexLIE.injective
  rw [planeComplexLIE_planarS, evalH1_def, h1ToContCLM_apply_planeComplexLIE, evalH1_def,
    h1ToContCLM_apply_planeComplexLIE, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  change _ = starRingEnd ℂ
      (mFourierCoeff ((planarSobolevToTorusLIE T 1 u).val : UnitAddTorus (Fin 1) → ℂ) k *
        mFourier k (fun _ : Fin 1 ↦ ((-t / T : ℝ) : UnitAddCircle)))
  rw [map_mul, mFourierCoeff_revSobolev]
  congr 1
  have hm : ∀ s : ℝ, mFourier k (fun _ : Fin 1 ↦ ((s / T : ℝ) : UnitAddCircle)) =
      Complex.exp ((2 * Real.pi * (k 0 : ℝ) * s / T : ℝ) * Complex.I) := fun s ↦ by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
    congr 1; push_cast; ring
  rw [hm t, hm (-t), ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

theorem evalH2_revSobolev (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) (t : ℝ) :
    evalH2 (revSobolev T 2 u) t = planarS (evalH2 u (-t)) := by
  rw [evalH2_eq_evalH1_toH1CLM, toH1CLM_revSobolev, evalH1_revSobolev, ← evalH2_eq_evalH1_toH1CLM]

theorem revL2_toL2CLM (T : ℝ) [Fact (0 < T)] (u : PlanarH2Per T) :
    revL2 T (toL2CLM T u) = toL2CLM T (revSobolev T 2 u) :=
  (toL2CLM_revSobolev T u).symm

theorem revL2_ae_eq_planarS_neg_of_continuous (T : ℝ) [hT : Fact (0 < T)]
    (f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))) :
    let fLp : PlanarL2Per T := ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f
    (revL2 T fLp : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      fun x ↦ planarS (f (-x)) := by
  intro fLp
  let g : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ planarS (f (-x)), planarS.continuous.comp (f.continuous.comp continuous_neg)⟩
  let gLp : PlanarL2Per T := ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
    (UnitAddTorus.periodicBoxMeasure 1 T) ℝ g
  have hf_ae : (fLp : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume] f :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (ContinuousMap.coeFn_toLp (UnitAddTorus.periodicBoxMeasure 1 T) f)
  have hg_ae : (gLp : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume] g :=
    (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (ContinuousMap.coeFn_toLp (UnitAddTorus.periodicBoxMeasure 1 T) g)
  have h2 : (planarL2ToComplexL2LIE T fLp : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ planeComplexLIE (f x) := by
    have h2' := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T fLp)
    filter_upwards [h2', hf_ae] with x hx1 hx2
    rw [hx1, hx2]
  have h3 : (planarL2ToComplexL2LIE T gLp : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
      fun x ↦ planeComplexLIE (planarS (f (-x))) := by
    have h3' := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
      (coeFn_planarL2ToComplexL2LIE T gLp)
    filter_upwards [h3', hg_ae] with x hx1 hx2
    rw [hx1, hx2]; rfl
  have heq : revL2 T fLp = gLp := by
    apply (planarL2ToComplexL2LIE T).injective
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    rw [mFourierCoeff_revL2, UnitAddTorus.mFourierCoeff_congr_ae h2 k,
      UnitAddTorus.mFourierCoeff_congr_ae h3 k,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
    have _ : Measure.IsNegInvariant (volume : Measure (UnitAddTorus (Fin 1))) :=
      Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume
    rw [← integral_neg_eq_self
      (fun x ↦ starRingEnd ℂ (mFourier (-k) x • planeComplexLIE (f x)))
      (volume : Measure (UnitAddTorus (Fin 1)))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, map_mul, planeComplexLIE_planarS]
    congr 1
    rw [mFourier_neg]
    change starRingEnd ℂ (starRingEnd ℂ (mFourier k (-x))) = mFourier (-k) x
    rw [starRingEnd_self_apply]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
    have hx : x = fun _ : Fin 1 ↦ (r : UnitAddCircle) := funext fun i ↦ by
      rw [Subsingleton.elim i 0, hr]
    rw [hx]
    have hxneg : -(fun _ : Fin 1 ↦ (r : UnitAddCircle)) =
        fun _ : Fin 1 ↦ ((-r : ℝ) : UnitAddCircle) :=
      funext fun _ ↦ by rw [Pi.neg_apply, AddCircle.coe_neg]
    rw [hxneg, TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1
    simp only [Fin.sum_univ_one, Pi.neg_apply]
    push_cast; ring
  rw [heq]
  exact ContinuousMap.coeFn_toLp (UnitAddTorus.periodicBoxMeasure 1 T) g

/-! ### 2. $(W, n)$-Dihedral Symmetry Subspaces $X_{D_n}$, $Y_{D_n}$, $Z_{D_n}$ -/

/-- Closed $(W, n)$-dihedral symmetry subspace $Z_{D_n} \subset
L^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$ of functions satisfying
$u(t + T/n) = R_{2\pi W/n} u(t)$ and $u(-t) = S u(t)$. -/
noncomputable def dihedralL2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    Submodule ℝ (PlanarL2Per T) :=
  LinearMap.eqLocus (shiftL2 T (T / (n : ℝ))).toLinearMap
      (rotL2 T (2 * Real.pi * (W : ℝ) / (n : ℝ))).toLinearMap ⊓
    LinearMap.eqLocus (revL2 T).toLinearMap LinearMap.id

/-- Closed $(W, n)$-dihedral symmetry subspace $Y_{D_n} \subset
H^1_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def dihedralH1Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    Submodule ℝ (PlanarH1Per T) :=
  LinearMap.eqLocus (shiftSobolev T 1 (T / (n : ℝ))).toLinearMap
      (rotSobolev T 1 (2 * Real.pi * (W : ℝ) / (n : ℝ))).toLinearMap ⊓
    LinearMap.eqLocus (revSobolev T 1).toLinearMap LinearMap.id

/-- Closed $(W, n)$-dihedral symmetry subspace $X_{D_n} \subset
H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def dihedralH2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    Submodule ℝ (PlanarH2Per T) :=
  LinearMap.eqLocus (shiftSobolev T 2 (T / (n : ℝ))).toLinearMap
      (rotSobolev T 2 (2 * Real.pi * (W : ℝ) / (n : ℝ))).toLinearMap ⊓
    LinearMap.eqLocus (revSobolev T 2).toLinearMap LinearMap.id

/-- Literal ($W = 1$) dihedral symmetry subspace $X_{D_n}^{\mathrm{lit}} \subset
H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$. -/
noncomputable def literalDihedralH2Subspace (T : ℝ) [Fact (0 < T)] (n : ℕ) :
    Submodule ℝ (PlanarH2Per T) :=
  dihedralH2Subspace T 1 n

theorem mem_dihedralL2Subspace_iff (T : ℝ) [Fact (0 < T)] (W n : ℕ) (f : PlanarL2Per T) :
    f ∈ dihedralL2Subspace T W n ↔
      shiftL2 T (T / (n : ℝ)) f = rotL2 T (2 * Real.pi * (W : ℝ) / (n : ℝ)) f ∧
        revL2 T f = f := by
  simp [dihedralL2Subspace, Submodule.mem_inf, LinearMap.mem_eqLocus]

theorem mem_dihedralH1Subspace_iff (T : ℝ) [Fact (0 < T)] (W n : ℕ) (u : PlanarH1Per T) :
    u ∈ dihedralH1Subspace T W n ↔
      shiftSobolev T 1 (T / (n : ℝ)) u =
          rotSobolev T 1 (2 * Real.pi * (W : ℝ) / (n : ℝ)) u ∧
        revSobolev T 1 u = u := by
  simp [dihedralH1Subspace, Submodule.mem_inf, LinearMap.mem_eqLocus]

theorem mem_dihedralH2Subspace_iff (T : ℝ) [Fact (0 < T)] (W n : ℕ) (u : PlanarH2Per T) :
    u ∈ dihedralH2Subspace T W n ↔
      shiftSobolev T 2 (T / (n : ℝ)) u =
          rotSobolev T 2 (2 * Real.pi * (W : ℝ) / (n : ℝ)) u ∧
        revSobolev T 2 u = u := by
  simp [dihedralH2Subspace, Submodule.mem_inf, LinearMap.mem_eqLocus]

/-- Closedness of the dihedral $L^2_{\mathrm{per}}$ subspace $Z_{D_n}$. -/
theorem isClosed_dihedralL2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    IsClosed (dihedralL2Subspace T W n : Set (PlanarL2Per T)) := by
  change IsClosed {f : PlanarL2Per T | f ∈ dihedralL2Subspace T W n}
  simp_rw [mem_dihedralL2Subspace_iff]
  exact (isClosed_eq (shiftL2 T (T / (n : ℝ))).continuous
      (rotL2 T (2 * Real.pi * (W : ℝ) / (n : ℝ))).continuous).inter
    (isClosed_eq (revL2 T).continuous continuous_id)

/-- Closedness of the dihedral $H^1_{\mathrm{per}}$ subspace $Y_{D_n}$. -/
theorem isClosed_dihedralH1Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    IsClosed (dihedralH1Subspace T W n : Set (PlanarH1Per T)) := by
  change IsClosed {u : PlanarH1Per T | u ∈ dihedralH1Subspace T W n}
  simp_rw [mem_dihedralH1Subspace_iff]
  exact (isClosed_eq (shiftSobolev T 1 (T / (n : ℝ))).continuous
      (rotSobolev T 1 (2 * Real.pi * (W : ℝ) / (n : ℝ))).continuous).inter
    (isClosed_eq (revSobolev T 1).continuous continuous_id)

/-- Closedness of the dihedral $H^2_{\mathrm{per}}$ subspace $X_{D_n}$. -/
theorem isClosed_dihedralH2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    IsClosed (dihedralH2Subspace T W n : Set (PlanarH2Per T)) := by
  change IsClosed {u : PlanarH2Per T | u ∈ dihedralH2Subspace T W n}
  simp_rw [mem_dihedralH2Subspace_iff]
  exact (isClosed_eq (shiftSobolev T 2 (T / (n : ℝ))).continuous
      (rotSobolev T 2 (2 * Real.pi * (W : ℝ) / (n : ℝ))).continuous).inter
    (isClosed_eq (revSobolev T 2).continuous continuous_id)

/-- Hilbert-space completeness of `dihedralL2Subspace T W n` as a closed subspace of $L^2$. -/
instance instCompleteSpaceDihedralL2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    CompleteSpace (dihedralL2Subspace T W n) :=
  (isClosed_dihedralL2Subspace T W n).completeSpace_coe

/-- Hilbert-space completeness of `dihedralH1Subspace T W n` as a closed subspace of $H^1$. -/
instance instCompleteSpaceDihedralH1Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    CompleteSpace (dihedralH1Subspace T W n) :=
  (isClosed_dihedralH1Subspace T W n).completeSpace_coe

/-- Hilbert-space completeness of `dihedralH2Subspace T W n` as a closed subspace of $H^2$. -/
instance instCompleteSpaceDihedralH2Subspace (T : ℝ) [Fact (0 < T)] (W n : ℕ) :
    CompleteSpace (dihedralH2Subspace T W n) :=
  (isClosed_dihedralH2Subspace T W n).completeSpace_coe

theorem mem_dihedralH2Subspace_iff_pointwise (T : ℝ) [hT : Fact (0 < T)] (W n : ℕ)
    (u : PlanarH2Per T) :
    u ∈ dihedralH2Subspace T W n ↔
      (∀ t : ℝ, evalH2 u (t + T / (n : ℝ)) =
          planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (evalH2 u t)) ∧
        (∀ t : ℝ, evalH2 u (-t) = planarS (evalH2 u t)) := by
  rw [mem_dihedralH2Subspace_iff]
  constructor
  · rintro ⟨hsh, hrv⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [← evalH2_shiftSobolev, hsh, evalH2_rotSobolev]
    · have ht := congrArg (fun v ↦ planarS (evalH2 v t)) hrv
      rw [evalH2_revSobolev, planarS_apply_planarS] at ht
      exact ht
  · rintro ⟨hsh, hrv⟩
    refine ⟨?_, ?_⟩
    · apply h2ToContCLM_injective T
      ext x i
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
      have hx : x = fun _ : Fin 1 ↦ (((r * T) / T : ℝ) : UnitAddCircle) := funext fun j ↦ by
        rw [Subsingleton.elim j 0, mul_div_cancel_right₀ r hT.out.ne']; exact hr.symm
      rw [hx, ← evalH2_def, ← evalH2_def]
      change (evalH2 (shiftSobolev T 2 (T / (n : ℝ)) u) (r * T)) i =
        (evalH2 (rotSobolev T 2 (2 * Real.pi * (W : ℝ) / (n : ℝ)) u) (r * T)) i
      rw [evalH2_shiftSobolev, evalH2_rotSobolev]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (hsh (r * T))
    · apply h2ToContCLM_injective T
      ext x i
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
      have hx : x = fun _ : Fin 1 ↦ (((r * T) / T : ℝ) : UnitAddCircle) := funext fun j ↦ by
        rw [Subsingleton.elim j 0, mul_div_cancel_right₀ r hT.out.ne']; exact hr.symm
      rw [hx, ← evalH2_def, ← evalH2_def]
      change (evalH2 (revSobolev T 2 u) (r * T)) i = (evalH2 u (r * T)) i
      rw [evalH2_revSobolev]
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ planarS v i) (hrv (r * T))
      rw [planarS_apply_planarS] at h
      exact h

/-- The embedding $H^2_{\mathrm{per}} \hookrightarrow H^1_{\mathrm{per}}$ maps $X_{D_n}$ into
$Y_{D_n}$. -/
theorem toH1CLM_mem_dihedralH1Subspace {T : ℝ} [Fact (0 < T)] {W n : ℕ} {u : PlanarH2Per T}
    (hu : u ∈ dihedralH2Subspace T W n) : toH1CLM T u ∈ dihedralH1Subspace T W n := by
  rw [mem_dihedralH2Subspace_iff] at hu
  rw [mem_dihedralH1Subspace_iff, ← toH1CLM_shiftSobolev, hu.1, toH1CLM_rotSobolev,
    ← toH1CLM_revSobolev, hu.2]
  exact ⟨rfl, rfl⟩

/-- The embedding $H^1_{\mathrm{per}} \hookrightarrow L^2_{\mathrm{per}}$ maps $Y_{D_n}$ into
$Z_{D_n}$. -/
theorem h1ToL2CLM_mem_dihedralL2Subspace {T : ℝ} [Fact (0 < T)] {W n : ℕ} {u : PlanarH1Per T}
    (hu : u ∈ dihedralH1Subspace T W n) : h1ToL2CLM T u ∈ dihedralL2Subspace T W n := by
  rw [mem_dihedralH1Subspace_iff] at hu
  rw [mem_dihedralL2Subspace_iff, ← h1ToL2CLM_shiftSobolev, hu.1, h1ToL2CLM_rotSobolev,
    ← h1ToL2CLM_revSobolev, hu.2]
  exact ⟨rfl, rfl⟩

/-- The embedding $H^2_{\mathrm{per}} \hookrightarrow L^2_{\mathrm{per}}$ maps $X_{D_n}$ into
$Z_{D_n}$. -/
theorem toL2CLM_mem_dihedralL2Subspace {T : ℝ} [Fact (0 < T)] {W n : ℕ} {u : PlanarH2Per T}
    (hu : u ∈ dihedralH2Subspace T W n) : toL2CLM T u ∈ dihedralL2Subspace T W n := by
  rw [toL2CLM_def, ContinuousLinearMap.comp_apply]
  exact h1ToL2CLM_mem_dihedralL2Subspace (toH1CLM_mem_dihedralH1Subspace hu)

/-! ### 3. Fourier Spectral Characterization of $X_{D_n}$ and $Z_{D_n}$ (Remark 2.2) -/

private theorem exp_two_pi_mul_div_eq_iff {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    Complex.exp ((2 * Real.pi * (a : ℝ) / (n : ℝ) : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * (b : ℝ) / (n : ℝ) : ℝ) * Complex.I) ↔
      a ≡ b [ZMOD (n : ℤ)] := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    have hmul : (2 * Real.pi * (a : ℝ) / (n : ℝ) : ℝ) =
        2 * Real.pi * (b : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
      have hmul' := congrArg Complex.im hm
      simpa using hmul'
    have hZ : (a : ℝ) - (b : ℝ) = (m : ℝ) * (n : ℝ) := by
      have hdiv : 2 * Real.pi * (((a : ℝ) - (b : ℝ)) / (n : ℝ) - (m : ℝ)) = 0 := by
        linear_combination hmul
      have hzero : ((a : ℝ) - (b : ℝ)) / (n : ℝ) - (m : ℝ) = 0 :=
        (mul_eq_zero.mp hdiv).resolve_left Real.two_pi_pos.ne'
      rw [sub_eq_zero, div_eq_iff hnne] at hzero
      exact hzero
    have hZint : a - b = m * (n : ℤ) := by exact_mod_cast hZ
    exact Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩
  · intro hmod
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨-m, ?_⟩
    have hreal : (a : ℝ) - (b : ℝ) = (-m : ℤ) * (n : ℝ) := by
      exact_mod_cast show (a : ℤ) - b = (-m) * (n : ℤ) by linarith
    have hdiv : 2 * Real.pi * (a : ℝ) / (n : ℝ) =
        2 * Real.pi * (b : ℝ) / (n : ℝ) + 2 * Real.pi * ((-m : ℤ) : ℝ) := by
      field_simp [hnne]; linarith
    calc
      ((2 * Real.pi * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (b : ℝ) / (n : ℝ) + 2 * Real.pi * ((-m : ℤ) : ℝ) : ℝ) : ℂ) *
            Complex.I := by rw [hdiv]
      _ = ((2 * Real.pi * (b : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring

/-- **Fourier spectral characterization of $Z_{D_n}$**: for $n \ge 1$, $f \in Z_{D_n}$ iff every
complex Fourier coefficient $c_k = \hat f(k)$ is real ($\overline{c_k} = c_k$) and vanishes
whenever $k \not\equiv W \pmod n$. -/
theorem mem_dihedralL2Subspace_iff_fourier (T : ℝ) [hT : Fact (0 < T)] {W n : ℕ} (hn : 1 ≤ n)
    (f : PlanarL2Per T) :
    f ∈ dihedralL2Subspace T W n ↔
      ∀ k : Fin 1 → ℤ,
        starRingEnd ℂ (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k) =
            mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k ∧
          (¬ k 0 ≡ (W : ℤ) [ZMOD (n : ℤ)] →
            mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k = 0) := by
  have hsh_iff : shiftL2 T (T / (n : ℝ)) f = rotL2 T (2 * Real.pi * (W : ℝ) / (n : ℝ)) f ↔
      ∀ k : Fin 1 → ℤ,
        ¬ k 0 ≡ (W : ℤ) [ZMOD (n : ℤ)] →
          mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k = 0 := by
    rw [← (planarL2ToComplexL2LIE T).injective.eq_iff]
    constructor
    · intro h k hmod
      have hk := congrArg (fun z : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) ↦
        mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k) h
      rw [mFourierCoeff_shiftL2, mFourierCoeff_rotL2] at hk
      have harg : 2 * Real.pi * (k 0 : ℝ) * (T / (n : ℝ)) / T =
          2 * Real.pi * (k 0 : ℝ) / (n : ℝ) := by field_simp [hT.out.ne']
      rw [harg] at hk
      have hmul : (Complex.exp ((2 * Real.pi * (k 0 : ℝ) / (n : ℝ) : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * (W : ℝ) / (n : ℝ) : ℝ) * Complex.I)) *
          mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k = 0 := by
        linear_combination hk
      have hne : Complex.exp ((2 * Real.pi * (k 0 : ℝ) / (n : ℝ) : ℝ) * Complex.I) -
          Complex.exp ((2 * Real.pi * (W : ℝ) / (n : ℝ) : ℝ) * Complex.I) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun heq ↦ hmod ((exp_two_pi_mul_div_eq_iff hn (k 0) W).mp heq)
      exact (mul_eq_zero.mp hmul).resolve_left hne
    · intro hk
      refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
      rw [mFourierCoeff_shiftL2, mFourierCoeff_rotL2]
      have harg : 2 * Real.pi * (k 0 : ℝ) * (T / (n : ℝ)) / T =
          2 * Real.pi * (k 0 : ℝ) / (n : ℝ) := by field_simp [hT.out.ne']
      rw [harg]
      by_cases hmod : k 0 ≡ (W : ℤ) [ZMOD (n : ℤ)]
      · rw [(exp_two_pi_mul_div_eq_iff hn (k 0) W).mpr hmod]; norm_cast
      · rw [hk k hmod, mul_zero, mul_zero]
  have hrv_iff : revL2 T f = f ↔
      ∀ k : Fin 1 → ℤ,
        starRingEnd ℂ (mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k) =
          mFourierCoeff (planarL2ToComplexL2LIE T f : UnitAddTorus (Fin 1) → ℂ) k := by
    rw [← (planarL2ToComplexL2LIE T).injective.eq_iff]
    constructor
    · intro h k
      have hk := congrArg (fun z : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure 1 T) ↦
        mFourierCoeff (z : UnitAddTorus (Fin 1) → ℂ) k) h
      rwa [mFourierCoeff_revL2] at hk
    · intro hk
      refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
      rw [mFourierCoeff_revL2, hk k]
  rw [mem_dihedralL2Subspace_iff, hsh_iff, hrv_iff]
  exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨h2 k, h1 k⟩, fun h ↦ ⟨fun k ↦ (h k).2, fun k ↦ (h k).1⟩⟩

/-- **Fourier spectral characterization of $X_{D_n}$**: for $n \ge 1$, $u \in X_{D_n}$ iff every
complex Fourier coefficient $c_k = \hat u(k)$ is real ($\overline{c_k} = c_k$) and vanishes
whenever $k \not\equiv W \pmod n$. -/
theorem mem_dihedralH2Subspace_iff_fourier (T : ℝ) [hT : Fact (0 < T)] {W n : ℕ} (hn : 1 ≤ n)
    (u : PlanarH2Per T) :
    u ∈ dihedralH2Subspace T W n ↔
      ∀ k : Fin 1 → ℤ,
        starRingEnd ℂ (mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val :
              UnitAddTorus (Fin 1) → ℂ) k) =
            mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k ∧
          (¬ k 0 ≡ (W : ℤ) [ZMOD (n : ℤ)] →
            mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val :
              UnitAddTorus (Fin 1) → ℂ) k = 0) := by
  have h_eq : u ∈ dihedralH2Subspace T W n ↔ toL2CLM T u ∈ dihedralL2Subspace T W n := by
    constructor
    · exact toL2CLM_mem_dihedralL2Subspace
    · intro hl2
      rw [mem_dihedralH2Subspace_iff]
      rw [mem_dihedralL2Subspace_iff] at hl2
      refine ⟨toL2CLM_injective T ?_, toL2CLM_injective T ?_⟩
      · rw [toL2CLM_shiftSobolev, toL2CLM_rotSobolev]; exact hl2.1
      · rw [toL2CLM_revSobolev]; exact hl2.2
  rw [h_eq, mem_dihedralL2Subspace_iff_fourier T hn (toL2CLM T u)]
  simp_rw [planarL2ToComplexL2LIE_toL2CLM, UnitAddTorus.TorusSobolev.toL2_apply]

/-- Fourier characterization of the literal ($W = 1$) dihedral subspace $X_{D_n}^{\mathrm{lit}}$. -/
theorem mem_literalDihedralH2Subspace_fourier_modes (T : ℝ) [Fact (0 < T)] {n : ℕ} (hn : 1 ≤ n)
    (u : PlanarH2Per T) :
    u ∈ literalDihedralH2Subspace T n ↔
      ∀ k : Fin 1 → ℤ,
        starRingEnd ℂ (mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val :
              UnitAddTorus (Fin 1) → ℂ) k) =
            mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val : UnitAddTorus (Fin 1) → ℂ) k ∧
          (¬ k 0 ≡ 1 [ZMOD (n : ℤ)] →
            mFourierCoeff ((planarSobolevToTorusLIE T 2 u).val :
              UnitAddTorus (Fin 1) → ℂ) k = 0) :=
  mem_dihedralH2Subspace_iff_fourier T hn u

/-- Zero-mean property on $Z_{D_n}$: whenever $n \ge 2$ and $\gcd(W, n) = 1$, mode $k = 0$
satisfies $0 \not\equiv W \pmod n$, hence every $f \in Z_{D_n}$ has zero mean. -/
theorem isZeroMeanL2_of_mem_dihedralL2Subspace {T : ℝ} [hT : Fact (0 < T)] {W n : ℕ}
    (hn : 2 ≤ n) (hcop : Nat.Coprime W n) {f : PlanarL2Per T}
    (hf : f ∈ dihedralL2Subspace T W n) : IsZeroMeanL2 f := by
  rw [isZeroMeanL2_iff_mFourierCoeff_zero]
  refine ((mem_dihedralL2Subspace_iff_fourier T (by omega) f).mp hf 0).2 ?_
  intro hmod
  have hdvd : (n : ℤ) ∣ (W : ℤ) := by
    have := Int.modEq_iff_dvd.mp hmod.symm
    simpa using this
  have hnat : n ∣ W := Int.natCast_dvd_natCast.mp hdvd
  have hgcd := Nat.dvd_gcd hnat dvd_rfl
  rw [hcop.gcd_eq_one] at hgcd
  have : n ≤ 1 := Nat.le_of_dvd zero_lt_one hgcd
  omega

/-- Zero-mean property on $X_{D_n}$: whenever $n \ge 2$ and $\gcd(W, n) = 1$, every
$u \in X_{D_n}$ has zero mean. -/
theorem isZeroMeanH2_of_mem_dihedralH2Subspace {T : ℝ} [Fact (0 < T)] {W n : ℕ}
    (hn : 2 ≤ n) (hcop : Nat.Coprime W n) {u : PlanarH2Per T}
    (hu : u ∈ dihedralH2Subspace T W n) : IsZeroMeanH2 u := by
  rw [isZeroMeanH2_iff]
  exact isZeroMeanL2_of_mem_dihedralL2Subspace hn hcop (toL2CLM_mem_dihedralL2Subspace hu)

/-! ### 4. Circular Harmonic Modes in $X_{D_n}$ -/

/-- Circular harmonic mode $u(t) = r (\cos((W + \ell n)\omega t), \sin((W + \ell n)\omega t))$
in `PlanarH2Per T`, where $\omega = 2\pi / T$. -/
noncomputable def harmonicModeH2 (T : ℝ) [Fact (0 < T)] (k : ℤ) (r : ℝ) : PlanarH2Per T :=
  (planarSobolevToTorusLIE T 2).symm
    ((r : ℂ) • UnitAddTorus.TorusSobolev.monomial 1 T 2 ![k])

@[simp]
theorem mFourierCoeff_harmonicModeH2 (T : ℝ) [hT : Fact (0 < T)] (k : ℤ) (r : ℝ)
    (m : Fin 1 → ℤ) :
    mFourierCoeff ((planarSobolevToTorusLIE T 2 (harmonicModeH2 T k r)).val :
        UnitAddTorus (Fin 1) → ℂ) m =
      if m = ![k] then (r : ℂ) else 0 := by
  change mFourierCoeff (((planarSobolevToTorusLIE T 2 ((planarSobolevToTorusLIE T 2).symm
      ((r : ℂ) • UnitAddTorus.TorusSobolev.monomial 1 T 2 ![k]))).val :
        UnitAddTorus (Fin 1) → ℂ)) m = _
  rw [(planarSobolevToTorusLIE T 2).apply_symm_apply, UnitAddTorus.TorusSobolev.val_smul,
    UnitAddTorus.mFourierCoeff_smul_periodic hT.out,
    UnitAddTorus.TorusSobolev.mFourierCoeff_monomial]
  by_cases hm : m = ![k]
  · subst hm; simp [Pi.single_eq_same]
  · simp [hm]

/-- Every circular mode $k = W + \ell n$ belongs to `dihedralH2Subspace T W n`. -/
theorem harmonicModeH2_mem_dihedralH2Subspace (T : ℝ) [Fact (0 < T)] {W n : ℕ} (hn : 1 ≤ n)
    (l : ℤ) (r : ℝ) :
    harmonicModeH2 T ((W : ℤ) + l * (n : ℤ)) r ∈ dihedralH2Subspace T W n := by
  rw [mem_dihedralH2Subspace_iff_fourier T hn]
  intro m
  rw [mFourierCoeff_harmonicModeH2]
  split_ifs with hm
  · refine ⟨Complex.conj_ofReal r, fun hmod ↦ absurd ?_ hmod⟩
    rw [hm, Matrix.cons_val_zero]
    exact Int.modEq_iff_dvd.mpr ⟨-l, by ring⟩
  · exact ⟨map_zero _, fun _ ↦ rfl⟩

/-- Pointwise evaluation formula for `harmonicModeH2` in polar coordinates. -/
theorem evalH2_harmonicModeH2 (T : ℝ) [Fact (0 < T)] (k : ℤ) (r t : ℝ) :
    evalH2 (harmonicModeH2 T k r) t =
      r • polarUnitVec (2 * Real.pi * (k : ℝ) / T * t) := by
  apply planeComplexLIE.injective
  rw [evalH2_eq_evalH1_toH1CLM, evalH1_def, h1ToContCLM_apply_planeComplexLIE, map_smul,
    planeComplexLIE_apply, polarUnitVec_apply_zero, polarUnitVec_apply_one]
  have hexp : ((Real.cos (2 * Real.pi * (k : ℝ) / T * t) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * (k : ℝ) / T * t) : ℝ) : ℂ) * Complex.I =
      Complex.exp ((2 * Real.pi * (k : ℝ) / T * t : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hrsmul : (r : ℝ) •
      (((Real.cos (2 * Real.pi * (k : ℝ) / T * t) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (k : ℝ) / T * t) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp ((2 * Real.pi * (k : ℝ) / T * t : ℝ) * Complex.I) := by
    rw [hexp, Complex.real_smul]
  rw [hrsmul]
  have hcoeff : ∀ m : Fin 1 → ℤ,
      mFourierCoeff ((planarSobolevToTorusLIE T 1 (toH1CLM T (harmonicModeH2 T k r))).val :
          UnitAddTorus (Fin 1) → ℂ) m =
        if m = ![k] then (r : ℂ) else 0 := fun m ↦ by
    rw [planarSobolevToTorusLIE_toH1CLM, UnitAddTorus.TorusSobolev.val_toLower,
      mFourierCoeff_harmonicModeH2]
  simp_rw [hcoeff]
  rw [tsum_eq_single ![k] (fun m hm ↦ by simp [hm])]
  simp only [↓reduceIte]
  congr 1
  change mFourier ![k] (fun _ : Fin 1 ↦ ((t / T : ℝ) : UnitAddCircle)) = _
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
  congr 1; push_cast; ring

/-- Exact squared $H^2_{\mathrm{per}}$ norm of `harmonicModeH2 T k r`. -/
theorem norm_sq_harmonicModeH2 (T : ℝ) [Fact (0 < T)] (k : ℤ) (r : ℝ) :
    ‖harmonicModeH2 T k r‖ ^ 2 =
      T * (1 + (2 * Real.pi * (k : ℝ) / T) ^ 2) ^ 2 * r ^ 2 := by
  rw [← (planarSobolevToTorusLIE T 2).norm_map]
  change ‖(planarSobolevToTorusLIE T 2 ((planarSobolevToTorusLIE T 2).symm
      ((r : ℂ) • UnitAddTorus.TorusSobolev.monomial 1 T 2 ![k])))‖ ^ 2 = _
  rw [(planarSobolevToTorusLIE T 2).apply_symm_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, UnitAddTorus.TorusSobolev.norm_sq_monomial, pow_one,
    UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_one]
  have hk0 : (![k] 0 : ℤ) = k := rfl
  rw [hk0]
  ring

/-! ### 5. Singular $n$-Body Gravitational Nonlinear Operator $N$ -/

/-- Pointwise homogeneous $n$-body operator in the co-rotating Fredholm formulation at a
trajectory value $u(t) \in \mathbb{R}^2 \setminus \{0\}$:
$f_N(u) = \sum_{j=1}^{n-1} m_{\mathrm{body}}
\frac{u - R_{2\pi j / n} u}{\|u - R_{2\pi j / n} u\|^{\alpha + 2}}$. -/
noncomputable def dihedralPointwiseForce (n : ℕ) (mBody α : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j ∈ Finset.Ico 1 n,
    (mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ (α + 2)) •
      (v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v)

theorem dihedralPointwiseForce_def (n : ℕ) (mBody α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwiseForce n mBody α v =
      ∑ j ∈ Finset.Ico 1 n,
        (mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ (α + 2)) •
          (v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v) := by
  rfl

/-- Exact radial form of `dihedralPointwiseForce`:
$f_N(v) = (m_{\mathrm{body}}\,\mathrm{polygonForceFactor}(n, \alpha)\,\|v\|^{-(\alpha + 2)}) v$. -/
theorem dihedralPointwiseForce_eq_radial (n : ℕ) (mBody α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwiseForce n mBody α v =
      (mBody * polygonForceFactor n α * ‖v‖ ^ (-(α + 2))) • v := by
  have hcongr : ∀ j ∈ Finset.Ico 1 n,
      (mBody / ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ (α + 2)) •
          (v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v) =
        mBody • ((‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ (-(α + 2))) •
          (v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v)) := by
    intro j _
    rw [Real.rpow_neg (norm_nonneg _), smul_smul, div_eq_mul_inv]
  rw [dihedralPointwiseForce_def, Finset.sum_congr rfl hcongr, ← Finset.smul_sum,
    sum_sub_planarRot_div_rpow, smul_smul, mul_assoc]

/-- Rotational equivariance of `dihedralPointwiseForce` under `planarRot θ`. -/
theorem dihedralPointwiseForce_planarRot (n : ℕ) (mBody α θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwiseForce n mBody α (planarRot θ v) =
      planarRot θ (dihedralPointwiseForce n mBody α v) := by
  simp only [dihedralPointwiseForce_def, map_sum, map_smul, map_sub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← planarRot_apply_add, add_comm (2 * Real.pi * (j : ℝ) / (n : ℝ)) θ, planarRot_apply_add,
    ← map_sub, norm_planarRot_apply]

/-- Reflection equivariance of `dihedralPointwiseForce` under `planarS`. -/
theorem dihedralPointwiseForce_planarS (n : ℕ) (mBody α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    dihedralPointwiseForce n mBody α (planarS v) =
      planarS (dihedralPointwiseForce n mBody α v) := by
  rw [dihedralPointwiseForce_eq_radial, dihedralPointwiseForce_eq_radial, norm_planarS_apply,
    map_smul]

private theorem continuousOn_finset_sum_plane {s : Finset ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {t : Set (EuclideanSpace ℝ (Fin 2))} (hf : ∀ j ∈ s, ContinuousOn (f j) t) :
    ContinuousOn (fun v ↦ ∑ j ∈ s, f j v) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hsum : (fun v ↦ ∑ j ∈ insert a s, f j v) = fun v ↦ f a v + ∑ j ∈ s, f j v := by
      ext v i; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `dihedralPointwiseForce n mBody α` away from the origin $0 \in \mathbb{R}^2$
for $n \ge 2$. -/
theorem continuous_dihedralPointwiseForce {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ) :
    ContinuousOn (dihedralPointwiseForce n mBody α) {v : EuclideanSpace ℝ (Fin 2) | v ≠ 0} := by
  refine continuousOn_finset_sum_plane fun j hj ↦ ?_
  have hj₁ : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj₂ : j < n := (Finset.mem_Ico.mp hj).2
  have hdiff : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v) {v | v ≠ 0} :=
    (continuous_id.sub (planarRot _).continuous).continuousOn
  have hpos_diff (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
      0 < ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hnorm := norm_sub_planarRot_apply (2 * Real.pi * (j : ℝ) / (n : ℝ)) v
    rw [← heq, sub_self, norm_zero] at hnorm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hn
    have harg_pos : 0 < Real.pi * (j : ℝ) / (n : ℝ) := by
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj₁
      positivity
    have harg_lt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj₂
      nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ) / 2) := by
      rw [show 2 * Real.pi * (j : ℝ) / (n : ℝ) / 2 = Real.pi * (j : ℝ) / (n : ℝ) by ring]
      exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hprod : 0 < 2 * ‖v‖ * |Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ) / 2)| := by positivity
    linarith
  have hden : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ‖v - planarRot (2 * Real.pi * (j : ℝ) / (n : ℝ)) v‖ ^ (α + 2)) {v | v ≠ 0} :=
    (continuous_norm.comp (continuous_id.sub (planarRot _).continuous)).continuousOn.rpow_const
      fun v hv ↦ Or.inl (hpos_diff v hv).ne'
  refine ContinuousOn.smul (continuousOn_const.div hden fun v hv ↦
    (Real.rpow_pos_of_pos (hpos_diff v hv) _).ne') hdiff

/-- Square-integrability of $t \mapsto f_N(u(t))$ whenever $u \in H^2_{\mathrm{per}}$ avoids $0$
everywhere. -/
theorem memLp_dihedralPointwiseForce_of_ne_zero {T : ℝ} [Fact (0 < T)] {n : ℕ}
    (hn : 2 ≤ n) (mBody α : ℝ) {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    MemLp (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) := by
  have hcont : Continuous fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x) :=
    (continuous_dihedralPointwiseForce hn mBody α).comp_continuous (h2ToContCLM T u).continuous hne
  exact ContinuousMap.memLp ℝ (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
    (ContinuousMap.mk _ hcont)

/-- Nonlinear $n$-body gravitational operator $N(u)(t) = \sum_{j=1}^{n-1} m_{\mathrm{body}}
\frac{u(t) - R_{2\pi j/n} u(t)}{\|u(t) - R_{2\pi j/n} u(t)\|^{\alpha + 2}}$, returning the
$L^2_{\mathrm{per}}$ class on its $L^2$-integrable / collision-free domain (and `0` outside). -/
noncomputable def nonlinearOpN (T : ℝ) [Fact (0 < T)] (n : ℕ) (mBody α : ℝ)
    (u : PlanarH2Per T) : PlanarL2Per T := by
  classical
  exact if h : MemLp (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) then
    h.toLp (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x))
  else 0

/-- Unfolds `nonlinearOpN` to its `MemLp.toLp` class on origin-avoiding trajectories. -/
theorem nonlinearOpN_eq_toLp {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ)
    {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    nonlinearOpN T n mBody α u =
      (memLp_dihedralPointwiseForce_of_ne_zero hn mBody α hne).toLp
        (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x)) := by
  classical
  change (if h : MemLp (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) then
    h.toLp (fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x))
  else 0) = _
  split_ifs with h
  · rfl
  · exact absurd (memLp_dihedralPointwiseForce_of_ne_zero hn mBody α hne) h

/-- Almost-everywhere pointwise representative of `nonlinearOpN` on origin-avoiding trajectories.
-/
theorem coeFn_nonlinearOpN_ae {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) (mBody α : ℝ)
    {u : PlanarH2Per T} (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    (nonlinearOpN T n mBody α u : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 1 T]
      fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x) := by
  rw [nonlinearOpN_eq_toLp hn mBody α hne]
  exact MemLp.coeFn_toLp _

/-- Dihedral invariance of $N$: if $u \in X_{D_n}$ avoids $0$ everywhere, then
$N(u) \in Z_{D_n}$. -/
theorem nonlinearOpN_mem_dihedralL2Subspace {T : ℝ} [hT : Fact (0 < T)] {W n : ℕ}
    (hn : 2 ≤ n) (mBody α : ℝ) {u : PlanarH2Per T}
    (hu : u ∈ dihedralH2Subspace T W n) (hne : ∀ x, h2ToContCLM T u x ≠ 0) :
    nonlinearOpN T n mBody α u ∈ dihedralL2Subspace T W n := by
  have hcont : Continuous fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x) :=
    (continuous_dihedralPointwiseForce hn mBody α).comp_continuous (h2ToContCLM T u).continuous hne
  let g : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) := ⟨_, hcont⟩
  let gLp : PlanarL2Per T := ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
    (UnitAddTorus.periodicBoxMeasure 1 T) ℝ g
  have hg_coe : (gLp : UnitAddTorus (Fin 1) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 1 T] g :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T) (𝕜 := ℝ) g
  have hg_eq : nonlinearOpN T n mBody α u = gLp := by
    apply Lp.ext
    filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hne, hg_coe] with x hx1 hx2
    exact hx1.trans hx2.symm
  rw [hg_eq, mem_dihedralL2Subspace_iff]
  have hpt := (mem_dihedralH2Subspace_iff_pointwise T W n u).mp hu
  let pt : ℝ → UnitAddTorus (Fin 1) := fun s _ ↦ ((s / T : ℝ) : UnitAddCircle)
  have hpt_add (s₁ s₂ : ℝ) : pt (s₁ + s₂) = pt s₁ + pt s₂ := by
    ext i; change (((s₁ + s₂) / T : ℝ) : UnitAddCircle) = _
    rw [add_div, AddCircle.coe_add]; rfl
  have hpt_neg (s : ℝ) : pt (-s) = -pt s := by
    ext i; change ((-s / T : ℝ) : UnitAddCircle) = _
    rw [neg_div, AddCircle.coe_neg]; rfl
  have hpt_surj (x : UnitAddTorus (Fin 1)) : ∃ t : ℝ, pt t = x := by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x 0)
    refine ⟨r * T, funext fun j ↦ ?_⟩
    change (((r * T) / T : ℝ) : UnitAddCircle) = x j
    rw [Subsingleton.elim j 0, mul_div_cancel_right₀ r hT.out.ne']; exact hr
  have hsh_pt (x : UnitAddTorus (Fin 1)) :
      g (x + pt (T / (n : ℝ))) = planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ)) (g x) := by
    obtain ⟨t, rfl⟩ := hpt_surj x
    rw [← hpt_add]
    change dihedralPointwiseForce n mBody α (h2ToContCLM T u (pt (t + T / (n : ℝ)))) =
      planarRot (2 * Real.pi * (W : ℝ) / (n : ℝ))
        (dihedralPointwiseForce n mBody α (h2ToContCLM T u (pt t)))
    rw [← evalH2_def, ← evalH2_def, hpt.1 t, dihedralPointwiseForce_planarRot]
  have hrv_pt (x : UnitAddTorus (Fin 1)) : planarS (g (-x)) = g x := by
    obtain ⟨t, rfl⟩ := hpt_surj x
    rw [← hpt_neg]
    change planarS (dihedralPointwiseForce n mBody α (h2ToContCLM T u (pt (-t)))) =
      dihedralPointwiseForce n mBody α (h2ToContCLM T u (pt t))
    rw [← evalH2_def, ← evalH2_def, hpt.2 t, dihedralPointwiseForce_planarS, planarS_apply_planarS]
  constructor
  · apply (planarL2ToComplexL2LIE T).injective
    refine UnitAddTorus.eq_of_mFourierCoeff_eq_periodic hT.out fun k ↦ ?_
    rw [mFourierCoeff_shiftL2, mFourierCoeff_rotL2]
    have hg_ae : (planarL2ToComplexL2LIE T gLp : UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume]
        fun x ↦ planeComplexLIE (g x) := by
      have hL2 := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp
        (coeFn_planarL2ToComplexL2LIE T gLp)
      have hC := (UnitAddTorus.ae_periodicBoxMeasure_iff hT.out).mp hg_coe
      filter_upwards [hL2, hC] with x hx1 hx2
      rw [hx1, hx2]
    rw [UnitAddTorus.mFourierCoeff_congr_ae hg_ae k]
    have htr := UnitAddTorus.mFourierCoeff_comp_add
      (fun x : UnitAddTorus (Fin 1) ↦ planeComplexLIE (g x)) (pt (T / (n : ℝ))) k
    have harg : mFourier k (pt (T / (n : ℝ))) =
        Complex.exp ((2 * Real.pi * (k 0 : ℝ) * (T / (n : ℝ)) / T : ℝ) * Complex.I) := by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one]
      congr 1; push_cast; ring
    rw [← harg, ← smul_eq_mul, ← htr]
    have heq_f : (fun x : UnitAddTorus (Fin 1) ↦
          planeComplexLIE (g (x + pt (T / (n : ℝ))))) =
        fun x ↦ Complex.exp ((2 * Real.pi * (W : ℝ) / (n : ℝ) : ℝ) * Complex.I) *
          planeComplexLIE (g x) := by
      ext x; rw [hsh_pt x, planeComplexLIE_planarRot]
    rw [heq_f]
    change mFourierCoeff (Complex.exp ((2 * Real.pi * (W : ℝ) / (n : ℝ) : ℝ) * Complex.I) •
        fun x ↦ planeComplexLIE (g x)) k = _
    rw [UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
  · apply Lp.ext
    filter_upwards [revL2_ae_eq_planarS_neg_of_continuous T g, hg_coe] with x hx1 hx2
    rw [hx1, hx2, hrv_pt]

private theorem exists_min_norm_on_torus
    (f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2))) (hf : ∀ x, f x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ ‖f x‖ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  exact ⟨‖f x₀‖, norm_pos_iff.mpr (hf x₀), fun x ↦ hx₀ (Set.mem_univ x)⟩

/-- Continuity of $N : H^2_{\mathrm{per}} \to L^2_{\mathrm{per}}$ on the open collision-free locus
$\{u \in H^2_{\mathrm{per}} \mid \forall x,\, u(x) \ne 0\}$ when $n \ge 2$. -/
theorem continuousOn_nonlinearOpN {T : ℝ} [hT : Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n)
    (mBody α : ℝ) :
    ContinuousOn (nonlinearOpN T n mBody α) {u : PlanarH2Per T | ∀ x, h2ToContCLM T u x ≠ 0} := by
  intro u₀ hu₀
  have hopen : IsOpen {f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) | ∀ x, f x ≠ 0} := by
    refine isOpen_iff_mem_nhds.mpr fun f hf ↦ ?_
    obtain ⟨δf, hδf_pos, hδf_le⟩ := exists_min_norm_on_torus f hf
    rw [Metric.mem_nhds_iff]
    refine ⟨δf / 2, half_pos hδf_pos, fun g hg x heq ↦ ?_⟩
    have hle := hδf_le x
    have hdist : ‖f x‖ < δf / 2 := by
      simpa [dist_eq_norm, heq] using (ContinuousMap.dist_apply_le_dist x).trans_lt hg
    linarith
  refine (continuousWithinAt_iff_continuousAt
    ((hopen.preimage (h2ToContCLM T).continuous).mem_nhds hu₀)).mpr ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hTpos : 0 < T := hT.out
  obtain ⟨δ0, hδ0_pos, hδ0_le⟩ := exists_min_norm_on_torus (h2ToContCLM T u₀) hu₀
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 (‖h2ToContCLM T u₀‖ + δ0 / 2) \ Metric.ball 0 (δ0 / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hK_sub : K ⊆ {v | v ≠ 0} := fun v hv heq ↦ by
    have hmem : v ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (δ0 / 2) := hv.2
    rw [heq, Metric.mem_ball, dist_self] at hmem
    exact hmem (half_pos hδ0_pos)
  have huc : UniformContinuousOn (dihedralPointwiseForce n mBody α) K :=
    hK_comp.uniformContinuousOn_of_continuous ((continuous_dihedralPointwiseForce hn mBody α).mono
      hK_sub)
  let ε' : ℝ := ε / Real.sqrt T
  have hε' : 0 < ε' := div_pos hε (Real.sqrt_pos.mpr hTpos)
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
  let δC : ℝ := min (δ0 / 2) η
  have hδC : 0 < δC := lt_min (half_pos hδ0_pos) hη
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuous_iff.mp (h2ToContCLM T).continuous u₀ δC hδC
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  have hdistC : dist (h2ToContCLM T u) (h2ToContCLM T u₀) < δC := hδ_map u hu
  have hdist_pt (x : UnitAddTorus (Fin 1)) :
      ‖h2ToContCLM T u x - h2ToContCLM T u₀ x‖ < δC := by
    simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist x).trans_lt hdistC
  have hu_ne : ∀ x, h2ToContCLM T u x ≠ 0 := fun x heq ↦ by
    have hle := hδ0_le x
    have hpt := hdist_pt x
    rw [heq, zero_sub, norm_neg] at hpt
    linarith [min_le_left (δ0 / 2) η]
  have hu_K (x : UnitAddTorus (Fin 1)) : h2ToContCLM T u x ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖h2ToContCLM T u x‖ ≤ ‖h2ToContCLM T u₀ x‖ +
          ‖h2ToContCLM T u x - h2ToContCLM T u₀ x‖ := by
        simpa [sub_add_cancel] using norm_add_le (h2ToContCLM T u₀ x)
          (h2ToContCLM T u x - h2ToContCLM T u₀ x)
      have h2 : ‖h2ToContCLM T u₀ x‖ ≤ ‖h2ToContCLM T u₀‖ :=
        ContinuousMap.norm_coe_le_norm (h2ToContCLM T u₀) x
      have h3 := (hdist_pt x).le.trans (min_le_left (δ0 / 2) η)
      linarith
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have h1 : ‖h2ToContCLM T u₀ x‖ ≤ ‖h2ToContCLM T u x‖ +
          ‖h2ToContCLM T u x - h2ToContCLM T u₀ x‖ := by
        simpa [add_sub_cancel] using norm_add_le (h2ToContCLM T u x)
          (h2ToContCLM T u₀ x - h2ToContCLM T u x) |>.trans_eq (by rw [norm_sub_rev])
      have hle := hδ0_le x
      have h3 := (hdist_pt x).le.trans (min_le_left (δ0 / 2) η)
      linarith
  have hu0_K (x : UnitAddTorus (Fin 1)) : h2ToContCLM T u₀ x ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (ContinuousMap.norm_coe_le_norm (h2ToContCLM T u₀) x).trans
        (le_add_of_nonneg_right (half_pos hδ0_pos).le)
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact (half_le_self hδ0_pos.le).trans (hδ0_le x)
  let f : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u x),
      (continuous_dihedralPointwiseForce hn mBody α).comp_continuous (h2ToContCLM T u).continuous
        hu_ne⟩
  let f₀ : C(UnitAddTorus (Fin 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun x ↦ dihedralPointwiseForce n mBody α (h2ToContCLM T u₀ x),
      (continuous_dihedralPointwiseForce hn mBody α).comp_continuous (h2ToContCLM T u₀).continuous
        hu₀⟩
  have hf_eq : nonlinearOpN T n mBody α u =
      ContinuousMap.toLp 2 (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f := by
    apply Lp.ext
    filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hu_ne,
      ContinuousMap.coeFn_toLp (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
        (𝕜 := ℝ) f] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hf0_eq : nonlinearOpN T n mBody α u₀ =
      ContinuousMap.toLp 2 (UnitAddTorus.periodicBoxMeasure 1 T) ℝ f₀ := by
    apply Lp.ext
    filter_upwards [coeFn_nonlinearOpN_ae hn mBody α hu₀,
      ContinuousMap.coeFn_toLp (p := 2) (μ := UnitAddTorus.periodicBoxMeasure 1 T)
        (𝕜 := ℝ) f₀] with x hx1 hx2
    exact hx1.trans hx2.symm
  rw [dist_eq_norm, hf_eq, hf0_eq, ← map_sub]
  have hnorm_C : ‖f - f₀‖ < ε' := by
    rw [ContinuousMap.norm_lt_iff _ hε']
    intro x
    exact hη_uc (h2ToContCLM T u x) (hu_K x) (h2ToContCLM T u₀ x) (hu0_K x)
      ((hdist_pt x).trans_le (min_le_right _ _))
  have hvol : (MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ) = T := by
    have h1 : (MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ≥0∞) =
        UnitAddTorus.periodicBoxMeasure 1 T Set.univ := MeasureTheory.coe_measureUnivNNReal _
    have h2 : UnitAddTorus.periodicBoxMeasure 1 T Set.univ = ENNReal.ofReal T := by
      rw [UnitAddTorus.periodicBoxMeasure_def, smul_apply, smul_eq_mul,
        MeasureTheory.measure_univ, mul_one, pow_one]
    have h3 : (MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ≥0∞) =
        ENNReal.ofReal T := h1.trans h2
    have h4 := congrArg ENNReal.toReal h3
    rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal hTpos.le] at h4
    exact h4
  have hle_L2 : ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ (f - f₀)‖ ≤
      ‖f - f₀‖ * Real.sqrt T := by
    have hnorm := (ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
      (UnitAddTorus.periodicBoxMeasure 1 T) ℝ).le_opNorm (f - f₀)
    have hop : ‖(ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ)‖ ≤ Real.sqrt T := by
      have h0 := ContinuousMap.toLp_norm_le (α := UnitAddTorus (Fin 1))
        (E := EuclideanSpace ℝ (Fin 2)) (𝕜 := ℝ) (p := 2)
        (μ := UnitAddTorus.periodicBoxMeasure 1 T)
      have hpow : ((MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) :
          ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) = Real.sqrt T := by
        rw [hvol, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
        norm_num
      have h0' : ‖(ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
            (UnitAddTorus.periodicBoxMeasure 1 T) ℝ)‖ ≤
          ((MeasureTheory.measureUnivNNReal (UnitAddTorus.periodicBoxMeasure 1 T) : ℝ) ^
            (2 : ℝ≥0∞).toReal⁻¹) := by
        simpa [NNReal.coe_rpow] using h0
      exact h0'.trans_eq hpow
    exact hnorm.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) |>.trans_eq (mul_comm _ _)
  calc
    ‖ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin 2)) 2
        (UnitAddTorus.periodicBoxMeasure 1 T) ℝ (f - f₀)‖ ≤ ‖f - f₀‖ * Real.sqrt T := hle_L2
    _ < ε' * Real.sqrt T := mul_lt_mul_of_pos_right hnorm_C (Real.sqrt_pos.mpr hTpos)
    _ = ε := by dsimp [ε']; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hTpos).ne']

end Papers.arxiv_2511_14170
