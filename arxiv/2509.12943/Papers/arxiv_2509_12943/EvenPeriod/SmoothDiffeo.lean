module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Global 3D Diffeomorphism Construction for Loop-Doubled Even-Period Cycles

Construction and global $C^\infty$-diffeomorphism proof for `loopDoubledEvenCycleMap` on
$\mathbb{R}^3$, factoring as the commuting product `rotPi4FlipZ ∘ radialTwistPhaseMap`. We prove
global smoothness (`contDiff_loopDoubledEvenCycleMap`), global bijectivity
(`bijective_loopDoubledEvenCycleMap`), everywhere-invertible Fréchet derivative, and existence of
a global $C^\infty$ inverse (`exists_smooth_inverse_loopDoubledEvenCycleMap`).

## Main declarations

* `twistBeta`, `twistBeta_def`, `twistAlpha`, `twistAlpha_def`.
* `rotPi4FlipZ`, `rotPi4FlipZ_def`, `radialTwistPhaseMap`, `radialTwistPhaseMap_def`,
  `loopDoubledEvenCycleMap`, `loopDoubledEvenCycleMap_def`.
* `zeta8`, `zeta8_def`, `zeta8_pow_four`, `zeta8_pow_eight`, `zeta8_normSq`, `zeta8_pow_ne_one`.
* `loopDoubledEvenCycleMap_eq_comp`, `commute_rotPi4FlipZ_radialTwistPhaseMap`.
* `contDiff_rotPi4FlipZ`, `contDiff_radialTwistPhaseMap`, `contDiff_loopDoubledEvenCycleMap`,
  `rotPi4FlipZ_bijective`, `radPolyMap`, `radPolyMap_def`, `radPolyMap_strictMono`,
  `radPolyMap_hasDerivAt`, `planarTwist`, `planarTwist_def`, `planarTwist_norm`,
  `bijective_loopDoubledEvenCycleMap`, `exists_smooth_inverse_loopDoubledEvenCycleMap`.

## Source correspondence

- Specification: `main.tex`, Section 3.3 (`lines 372–385`).
-/

public section

namespace Papers.arxiv_2509_12943

open Function Matrix Set Topology

/-- Smooth phase-locking twist angle perturbation
$\beta(x, y) = \frac{1}{64}\frac{\mathrm{Im}((x+iy)^8)}{1 + (x^2 + y^2)^4}$. -/
noncomputable def twistBeta (x y : ℝ) : ℝ :=
  (1 / 64 : ℝ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ 8).im / (1 + (x ^ 2 + y ^ 2) ^ 4)

/-- Definitional unfolding of `twistBeta`. -/
lemma twistBeta_def (x y : ℝ) : twistBeta x y =
    (1 / 64 : ℝ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ 8).im / (1 + (x ^ 2 + y ^ 2) ^ 4) := by
  rfl

/-- Total twist angle $\alpha(x, y) = \pi/4 - \beta(x, y)$ of `loopDoubledEvenCycleMap`. -/
noncomputable def twistAlpha (x y : ℝ) : ℝ := Real.pi / 4 - twistBeta x y

/-- Definitional unfolding of `twistAlpha`. -/
lemma twistAlpha_def (x y : ℝ) : twistAlpha x y = Real.pi / 4 - twistBeta x y := by rfl

/-- Global orthogonal symmetry $A(x, y, z) = (e^{i\pi/4}(x + iy), -z)$ on $\mathbb{R}^3$. -/
noncomputable def rotPi4FlipZ (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let xy' : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
  ![xy'.re, xy'.im, -p 2]

/-- Definitional unfolding of `rotPi4FlipZ`. -/
lemma rotPi4FlipZ_def (p : Fin 3 → ℝ) : rotPi4FlipZ p =
    (let xy' : ℂ :=
       Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
     ![xy'.re, xy'.im, -p 2]) := by rfl

/-- Smooth commuting radial-twist factor $h(x, y, z)$ of `loopDoubledEvenCycleMap`. -/
noncomputable def radialTwistPhaseMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1; let z := p 2
  let xy' : ℂ := ((1 / 2 + 1 / (1 + (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-((twistBeta x y : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)
  ![xy'.re, xy'.im, z / 2 + z / (1 + z ^ 2)]

/-- Definitional unfolding of `radialTwistPhaseMap`. -/
lemma radialTwistPhaseMap_def (p : Fin 3 → ℝ) : radialTwistPhaseMap p =
    (let x := p 0; let y := p 1; let z := p 2
     let xy' : ℂ := ((1 / 2 + 1 / (1 + (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
       Complex.exp (-((twistBeta x y : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)
     ![xy'.re, xy'.im, z / 2 + z / (1 + z ^ 2)]) := by rfl

/-- Explicit global $C^\infty$ 3D diffeomorphism counterexample (`p = 4`, `2 * p = 8`) to
`PrintedEvenPeriodClaim`. -/
noncomputable def loopDoubledEvenCycleMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1; let z := p 2
  let xy' : ℂ := ((1 / 2 + 1 / (1 + (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
    Complex.exp (((twistAlpha x y : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)
  ![xy'.re, xy'.im, -(z / 2 + z / (1 + z ^ 2))]

/-- Definitional unfolding of `loopDoubledEvenCycleMap`. -/
lemma loopDoubledEvenCycleMap_def (p : Fin 3 → ℝ) : loopDoubledEvenCycleMap p =
    (let x := p 0; let y := p 1; let z := p 2
     let xy' : ℂ := ((1 / 2 + 1 / (1 + (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
       Complex.exp (((twistAlpha x y : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I)
     ![xy'.re, xy'.im, -(z / 2 + z / (1 + z ^ 2))]) := by rfl

/-- Primitive eighth root of unity $\zeta_8 = e^{i\pi/4}$. -/
noncomputable def zeta8 : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

/-- Definitional unfolding of `zeta8`. -/
lemma zeta8_def : zeta8 = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by rfl

/-- Fourth power identity $\zeta_8^4 = -1$. -/
theorem zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_def, ← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Eighth power identity $\zeta_8^8 = 1$. -/
theorem zeta8_pow_eight : zeta8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, zeta8_pow_four]; norm_num

/-- Squared complex modulus $|\zeta_8|^2 = 1$. -/
theorem zeta8_normSq : Complex.normSq zeta8 = 1 := by
  rw [zeta8_def, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- No intermediate positive power $0 < k < 8$ of $\zeta_8$ equals $1$. -/
theorem zeta8_pow_ne_one {k : ℕ} (hk0 : 0 < k) (hk8 : k < 8) : zeta8 ^ k ≠ 1 := by
  intro h; rw [zeta8_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h; obtain ⟨m, hm⟩ := h
  have hm' : (k : ℂ) * (Real.pi / 4 : ℂ) = m * (2 * Real.pi : ℂ) := mul_right_cancel₀
    Complex.I_ne_zero (by rw [show (k : ℂ) * (Real.pi / 4 : ℂ) * Complex.I =
      (k : ℕ) * ((Real.pi / 4 : ℝ) * Complex.I) by push_cast; ring, hm]; ring)
  have hre := congrArg Complex.re hm'
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre
  have hkm : (k : ℝ) = 8 * (m : ℝ) := by
    linarith [mul_right_cancel₀ Real.pi_ne_zero
      (by linarith : (k : ℝ) / 4 * Real.pi = 2 * (m : ℝ) * Real.pi)]
  have hki : (k : ℤ) = 8 * m := by exact_mod_cast hkm
  omega

/-- Factorization `loopDoubledEvenCycleMap = rotPi4FlipZ ∘ radialTwistPhaseMap`. -/
theorem loopDoubledEvenCycleMap_eq_comp :
    loopDoubledEvenCycleMap = rotPi4FlipZ ∘ radialTwistPhaseMap := by
  ext p i; rw [Function.comp_apply, loopDoubledEvenCycleMap_def, rotPi4FlipZ_def,
    radialTwistPhaseMap_def]; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set xy : ℂ := ((1 / 2 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-((twistBeta (p 0) (p 1) : ℝ) : ℂ) * Complex.I) *
      ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
  have hmul : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp (-((twistBeta (p 0) (p 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((twistAlpha (p 0) (p 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, twistAlpha_def, Complex.ofReal_sub]; congr 1; push_cast; ring
  have hre_im : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * xy =
      ((1 / 2 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((twistAlpha (p 0) (p 1) : ℝ) : ℂ) * Complex.I) *
          ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by rw [← hmul]; dsimp only [xy]; ring
  rw [Complex.re_add_im xy]; fin_cases i
  · exact (congrArg Complex.re hre_im).symm
  · exact (congrArg Complex.im hre_im).symm
  · rfl

/-- `rotPi4FlipZ` and `radialTwistPhaseMap` commute globally on $\mathbb{R}^3$. -/
theorem commute_rotPi4FlipZ_radialTwistPhaseMap :
    Function.Commute rotPi4FlipZ radialTwistPhaseMap := by
  intro p; set w : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I; set w' : ℂ := zeta8 * w
  have hw' : ((rotPi4FlipZ p 0 : ℂ) + (rotPi4FlipZ p 1 : ℂ) * Complex.I) = w' := by
    rw [rotPi4FlipZ_def]; dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zeta8_def, w, w']
    exact Complex.re_add_im _
  have hsq' : rotPi4FlipZ p 0 ^ 2 + rotPi4FlipZ p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    have hns : Complex.normSq w' = Complex.normSq w := by
      rw [show w' = zeta8 * w from rfl, Complex.normSq_mul, zeta8_normSq, one_mul]
    rw [← hw', Complex.normSq_add_mul_I] at hns; linarith [Complex.normSq_add_mul_I (p 0) (p 1)]
  have hpow8 : w' ^ 8 = w ^ 8 := by
    rw [show w' = zeta8 * w from rfl, mul_pow, zeta8_pow_eight, one_mul]
  have hbeta : twistBeta (rotPi4FlipZ p 0) (rotPi4FlipZ p 1) = twistBeta (p 0) (p 1) := by
    rw [twistBeta_def, twistBeta_def, hsq', hw', hpow8]
  have hz' : rotPi4FlipZ p 2 = -p 2 := by rw [rotPi4FlipZ_def]; simp
  rw [rotPi4FlipZ_def, radialTwistPhaseMap_def, radialTwistPhaseMap_def]; dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsq', hw', hbeta, hz']
  set xy : ℂ := ((1 / 2 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-((twistBeta (p 0) (p 1) : ℝ) : ℂ) * Complex.I) * w
  have hre_im : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * xy =
      ((1 / 2 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-((twistBeta (p 0) (p 1) : ℝ) : ℂ) * Complex.I) * w' := by
    dsimp only [xy, w', zeta8]; ring
  rw [Complex.re_add_im xy]; ext i; fin_cases i
  · exact congrArg Complex.re hre_im
  · exact congrArg Complex.im hre_im
  · dsimp only
    rw [show -p 2 / 2 + -p 2 / (1 + (-p 2) ^ 2) = -(p 2 / 2 + p 2 / (1 + p 2 ^ 2)) by ring]; rfl

private noncomputable def rotAngleFlipZ (θ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let xy' : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
  ![xy'.re, xy'.im, -p 2]

private lemma contDiff_rotAngleFlipZ (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rotAngleFlipZ θ) := by
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦ p i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  have hxy := (contDiff_const (c := Complex.exp ((θ : ℂ) * Complex.I))).mul
    ((Complex.ofRealCLM.contDiff.comp (hc 0)).add
      ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul (contDiff_const (c := Complex.I))))
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
  · exact Complex.reCLM.contDiff.comp hxy
  · exact Complex.imCLM.contDiff.comp hxy
  · exact (hc 2).neg

private lemma rotAngleFlipZ_neg_left (θ : ℝ) :
    LeftInverse (rotAngleFlipZ (-θ)) (rotAngleFlipZ θ) := fun p ↦ by
  simp only [rotAngleFlipZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.re_add_im]
  have hmul : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp ((θ : ℂ) * Complex.I) * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) =
      (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    rw [← mul_assoc, ← Complex.exp_add, show (((-θ : ℝ) : ℂ) * Complex.I +
      (θ : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  rw [hmul]
  ext i; fin_cases i <;> simp

/-- `rotPi4FlipZ` is globally $C^\infty$. -/
theorem contDiff_rotPi4FlipZ : ContDiff ℝ (⊤ : ℕ∞) rotPi4FlipZ := by
  exact contDiff_rotAngleFlipZ (Real.pi / 4)

/-- `radialTwistPhaseMap` is globally $C^\infty$. -/
theorem contDiff_radialTwistPhaseMap : ContDiff ℝ (⊤ : ℕ∞) radialTwistPhaseMap := by
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦ p i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  have hw := (Complex.ofRealCLM.contDiff.comp (hc 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul (contDiff_const (c := Complex.I)))
  have hu := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hrad := (contDiff_const (c := (1 / 2 : ℝ))).add ((contDiff_const (c := (1 : ℝ))).div
    ((contDiff_const (c := (1 : ℝ))).add hu) fun p ↦
      (add_pos_of_pos_of_nonneg one_pos (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)))).ne')
  have hbeta : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦ twistBeta (p 0) (p 1)) := by
    simp only [twistBeta_def]
    exact ((contDiff_const (c := (1 / 64 : ℝ))).mul (Complex.imCLM.contDiff.comp (hw.pow 8))).div
      ((contDiff_const (c := (1 : ℝ))).add (hu.pow 4)) fun p ↦
        (add_pos_of_pos_of_nonneg one_pos
          (pow_nonneg (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))) 4)).ne'
  have hxy := ((Complex.ofRealCLM.contDiff.comp hrad).mul
    ((Complex.ofRealCLM.contDiff.comp hbeta).neg.mul
      (contDiff_const (c := Complex.I))).cexp).mul hw
  have hz := ((hc 2).div_const 2).add
    ((hc 2).div ((contDiff_const (c := (1 : ℝ))).add ((hc 2).pow 2)) fun p ↦
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (p 2))).ne')
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
  · exact Complex.reCLM.contDiff.comp hxy
  · exact Complex.imCLM.contDiff.comp hxy
  · exact hz

/-- `loopDoubledEvenCycleMap` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_loopDoubledEvenCycleMap : ContDiff ℝ (⊤ : ℕ∞) loopDoubledEvenCycleMap := by
  rw [loopDoubledEvenCycleMap_eq_comp]; exact contDiff_rotPi4FlipZ.comp contDiff_radialTwistPhaseMap

/-- `rotPi4FlipZ` is globally bijective on $\mathbb{R}^3$. -/
theorem rotPi4FlipZ_bijective : Bijective rotPi4FlipZ := by
  refine ⟨(rotAngleFlipZ_neg_left (Real.pi / 4)).injective, fun p ↦
    ⟨rotAngleFlipZ (-(Real.pi / 4)) p, ?_⟩⟩
  simpa [rotPi4FlipZ_def, rotAngleFlipZ, neg_neg] using
    rotAngleFlipZ_neg_left (-(Real.pi / 4)) p

/-- Smooth strictly increasing radial profile $r \mapsto r / 2 + r / (1 + r^2)$ fixing $0, \pm 1$.
-/
noncomputable def radPolyMap (r : ℝ) : ℝ := r / 2 + r / (1 + r ^ 2)

/-- Definitional unfolding of `radPolyMap`. -/
lemma radPolyMap_def (r : ℝ) : radPolyMap r = r / 2 + r / (1 + r ^ 2) := by rfl

/-- `radPolyMap` is strictly increasing on `ℝ`. -/
theorem radPolyMap_strictMono : StrictMono radPolyMap := fun r₁ r₂ hr ↦ by
  rw [← sub_pos, show radPolyMap r₂ - radPolyMap r₁ = (r₂ - r₁) *
    ((3 + (r₁ - r₂) ^ 2 + r₁ ^ 2 * r₂ ^ 2) / (2 * (1 + r₁ ^ 2) * (1 + r₂ ^ 2))) from by
      dsimp only [radPolyMap]; field_simp [(by positivity : 1 + r₁ ^ 2 ≠ 0),
        (by positivity : 1 + r₂ ^ 2 ≠ 0)]; ring]
  exact mul_pos (sub_pos.mpr hr) (div_pos (by positivity) (by positivity))

private lemma radPolyMap_surjective : Surjective radPolyMap := fun y ↦ by
  have hcont : Continuous radPolyMap := (continuous_id.div_const 2).add
    (continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun r ↦ by positivity)
  have h0 : radPolyMap 0 = 0 := by simp [radPolyMap]
  by_cases hy : 0 ≤ y
  · have hhi : y ≤ radPolyMap (2 * y) := by
      have hpos : 0 ≤ 2 * y / (1 + (2 * y) ^ 2) := by positivity
      dsimp only [radPolyMap]; linarith [show (2 * y) / 2 = y by ring]
    exact (intermediate_value_Icc (show (0 : ℝ) ≤ 2 * y by linarith) hcont.continuousOn
      ⟨by simpa [h0] using hy, hhi⟩).imp fun _ h ↦ h.2
  · have hle : y ≤ 0 := (not_le.mp hy).le
    have hlo : radPolyMap (2 * y) ≤ y := by
      have hneg : 2 * y / (1 + (2 * y) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      dsimp only [radPolyMap]; linarith [show (2 * y) / 2 = y by ring]
    exact (intermediate_value_Icc (show 2 * y ≤ (0 : ℝ) by linarith) hcont.continuousOn
      ⟨hlo, by simpa [h0] using hle⟩).imp fun _ h ↦ h.2

/-- Planar radial-phase twist component of `radialTwistPhaseMap` viewed on `ℂ`. -/
noncomputable def planarTwist (w : ℂ) : ℂ :=
  ((1 / 2 + 1 / (1 + Complex.normSq w) : ℝ) : ℂ) *
    Complex.exp (((-(1 / 64 : ℝ) * (w ^ 8).im / (1 + Complex.normSq w ^ 4) : ℝ) : ℂ) *
      Complex.I) * w

/-- Definitional unfolding of `planarTwist`. -/
lemma planarTwist_def (w : ℂ) : planarTwist w =
    ((1 / 2 + 1 / (1 + Complex.normSq w) : ℝ) : ℂ) *
      Complex.exp (((-(1 / 64 : ℝ) * (w ^ 8).im / (1 + Complex.normSq w ^ 4) : ℝ) : ℂ) *
        Complex.I) * w := by rfl

private lemma contDiff_normSq_complex : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ Complex.normSq w) := by
  rw [show (fun w : ℂ ↦ Complex.normSq w) =
    fun w : ℂ ↦ Complex.reCLM w ^ 2 + Complex.imCLM w ^ 2 from
      funext fun w ↦ by simp [Complex.normSq_apply, sq]]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private lemma contDiff_planarTwist : ContDiff ℝ (⊤ : ℕ∞) planarTwist := by
  have hns := contDiff_normSq_complex
  have hrad := (contDiff_const (c := (1 / 2 : ℝ))).add ((contDiff_const (c := (1 : ℝ))).div
    ((contDiff_const (c := (1 : ℝ))).add hns) fun w ↦
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)).ne')
  have harg := ((contDiff_const (c := -(1 / 64 : ℝ))).mul
    (Complex.imCLM.contDiff.comp (contDiff_id.pow 8))).div
    ((contDiff_const (c := (1 : ℝ))).add (hns.pow 4)) fun w ↦
      (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (Complex.normSq_nonneg w) 4)).ne'
  exact ((Complex.ofRealCLM.contDiff.comp hrad).mul
    ((Complex.ofRealCLM.contDiff.comp harg).mul (contDiff_const (c := Complex.I))).cexp).mul
      contDiff_id

/-- Radial norm identity `‖planarTwist w‖ = radPolyMap ‖w‖`. -/
theorem planarTwist_norm (w : ℂ) : ‖planarTwist w‖ = radPolyMap ‖w‖ := by
  dsimp only [planarTwist, radPolyMap]
  have hrad_nn : 0 ≤ 1 / 2 + 1 / (1 + Complex.normSq w) := by
    have := Complex.normSq_nonneg w; positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_nn,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.normSq_eq_norm_sq]; ring

private lemma twistCoeff_bound {u : ℝ} (hu : 0 ≤ u) :
    |(1 / 64 : ℝ) * u ^ 4 / (1 + u ^ 4)| ≤ 1 / 64 := by
  have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu 4; rw [abs_of_nonneg (by positivity)]
  calc (1 / 64 : ℝ) * u ^ 4 / (1 + u ^ 4) = (1 / 64 : ℝ) * (u ^ 4 / (1 + u ^ 4)) := by ring
    _ ≤ (1 / 64 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
    _ = 1 / 64 := mul_one _

private lemma planarTwist_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let c : ℝ := (1 / 64 : ℝ) * (r ^ 2) ^ 4 / (1 + (r ^ 2) ^ 4)
    planarTwist ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (radPolyMap r : ℂ) * Complex.exp (((θ - c * Real.sin (8 * θ) : ℝ) : ℂ) * Complex.I) := by
  intro c; set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hns : Complex.normSq w = r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpow8 : (w ^ 8).im = (r ^ 2) ^ 4 * Real.sin (8 * θ) := by
    rw [show w ^ 8 = ((r ^ 8 : ℝ) : ℂ) * Complex.exp (((8 * θ : ℝ) : ℂ) * Complex.I) by
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring
  dsimp only [planarTwist]; rw [hns, hpow8]
  rw [show ((1 / 2 + 1 / (1 + r ^ 2) : ℝ) : ℂ) * Complex.exp (((-(1 / 64 : ℝ) *
      ((r ^ 2) ^ 4 * Real.sin (8 * θ)) / (1 + (r ^ 2) ^ 4) : ℝ) : ℂ) * Complex.I) * w =
      (radPolyMap r : ℂ) * (Complex.exp (((-(c * Real.sin (8 * θ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I)) by dsimp only [w, c, radPolyMap]; push_cast; ring,
    ← Complex.exp_add]; congr 2; push_cast; ring

private lemma planarTwist_bijective : Bijective planarTwist := by
  constructor
  · intro w₁ w₂ heq
    have hreq : ‖w₁‖ = ‖w₂‖ := radPolyMap_strictMono.injective
      (by rw [← planarTwist_norm w₁, ← planarTwist_norm w₂, heq])
    by_cases hr0 : ‖w₁‖ = 0
    · exact (norm_eq_zero.mp hr0).trans (norm_eq_zero.mp (hreq.symm.trans hr0)).symm
    · have hr : 0 < ‖w₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      set θ₁ := Complex.arg w₁; set θ₂ := Complex.arg w₂
      have hw1 : w₁ = (‖w₁‖ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w₁).symm
      have hw2 : w₂ = (‖w₁‖ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        rw [hreq]; exact (Complex.norm_mul_exp_arg_mul_I w₂).symm
      rw [hw1, hw2, planarTwist_polar hr θ₁, planarTwist_polar hr θ₂] at heq
      have hrad_pos : 0 < radPolyMap ‖w₁‖ := by
        rw [show (0 : ℝ) = radPolyMap 0 by simp [radPolyMap]]; exact radPolyMap_strictMono hr
      set c : ℝ := (1 / 64 : ℝ) * (‖w₁‖ ^ 2) ^ 4 / (1 + (‖w₁‖ ^ 2) ^ 4)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrad_pos.ne') heq)
      have him := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by
        rw [hk, show (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          ← add_mul, ← Complex.ofReal_add] :
          ((θ₁ - c * Real.sin (8 * θ₁) : ℝ) : ℂ) * Complex.I =
            ((θ₂ - c * Real.sin (8 * θ₂) + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
      set t₂ : ℝ := θ₂ + (k : ℝ) * (2 * Real.pi)
      have hsin_eq : Real.sin (8 * t₂) = Real.sin (8 * θ₂) := by
        rw [show 8 * t₂ = 8 * θ₂ + ((8 * k : ℤ) : ℝ) * (2 * Real.pi) by
          dsimp only [t₂]; push_cast; ring]
        exact Real.sin_add_int_mul_two_pi (8 * θ₂) (8 * k)
      have hdiff : θ₁ - t₂ = c * (Real.sin (8 * θ₁) - Real.sin (8 * t₂)) := by
        rw [hsin_eq]; dsimp only [t₂]
        linarith [show c * (Real.sin (8 * θ₁) - Real.sin (8 * θ₂)) =
          c * Real.sin (8 * θ₁) - c * Real.sin (8 * θ₂) by ring]
      have hbound : |θ₁ - t₂| ≤ (1 / 8 : ℝ) * |θ₁ - t₂| := calc
        |θ₁ - t₂| = |c| * |Real.sin (8 * θ₁) - Real.sin (8 * t₂)| := by rw [hdiff, abs_mul]
        _ ≤ |c| * |8 * θ₁ - 8 * t₂| :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg c)
        _ = (8 * |c|) * |θ₁ - t₂| := by
            rw [show 8 * θ₁ - 8 * t₂ = 8 * (θ₁ - t₂) by ring, abs_mul (8 : ℝ),
              abs_of_pos (by norm_num : (0 : ℝ) < 8)]; ring
        _ ≤ (8 * (1 / 64 : ℝ)) * |θ₁ - t₂| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (twistCoeff_bound (sq_nonneg _)) (by norm_num))
            (abs_nonneg _)
        _ = (1 / 8 : ℝ) * |θ₁ - t₂| := by norm_num
      have ht_eq : θ₁ = t₂ :=
        sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
      rw [hw1, hw2, ht_eq]; congr 1
      rw [show (t₂ : ℂ) * Complex.I = (θ₂ : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) by
          dsimp only [t₂]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro w'; by_cases hw0 : w' = 0
    · exact ⟨0, by simp [hw0, planarTwist]⟩
    · obtain ⟨r, hr⟩ := radPolyMap_surjective ‖w'‖
      have hr_pos : 0 < r := by
        by_contra hle; have hle0 := radPolyMap_strictMono.monotone (not_lt.mp hle)
        have hR : 0 < ‖w'‖ := norm_pos_iff.mpr hw0; dsimp only [radPolyMap] at hr hle0; linarith
      set ψ := Complex.arg w'; set c := (1 / 64 : ℝ) * (r ^ 2) ^ 4 / (1 + (r ^ 2) ^ 4)
      let φ : ℝ → ℝ := fun θ ↦ θ - c * Real.sin (8 * θ)
      have hbnd (θ : ℝ) : |c * Real.sin (8 * θ)| ≤ 1 / 64 := by
        rw [abs_mul]
        nlinarith [abs_nonneg c, Real.abs_sin_le_one (8 * θ), twistCoeff_bound (sq_nonneg r)]
      have hmem : ψ ∈ Set.Icc (φ (ψ - 1)) (φ (ψ + 1)) :=
        ⟨by dsimp only [φ]; linarith [(abs_le.mp (hbnd (ψ - 1))).1],
         by dsimp only [φ]; linarith [(abs_le.mp (hbnd (ψ + 1))).2]⟩
      obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (show ψ - 1 ≤ ψ + 1 by linarith)
        (by dsimp only [φ]; fun_prop : Continuous φ).continuousOn hmem
      refine ⟨(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), ?_⟩
      rw [planarTwist_polar hr_pos θ, show θ - c * Real.sin (8 * θ) = ψ from hθ, hr]
      exact Complex.norm_mul_exp_arg_mul_I w'

private lemma radialTwistPhaseMap_bijective : Bijective radialTwistPhaseMap := by
  let e : (Fin 3 → ℝ) ≃ (ℂ × ℝ) :=
    { toFun := fun p ↦ ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I, p 2),
      invFun := fun q ↦ ![q.1.re, q.1.im, q.2],
      left_inv := fun p ↦ by ext i; fin_cases i <;> simp,
      right_inv := fun q ↦ by ext <;> simp }
  have hcomp : radialTwistPhaseMap = e.symm ∘ Prod.map planarTwist radPolyMap ∘ e := by
    ext p i; rw [Function.comp_apply, Function.comp_apply, radialTwistPhaseMap_def]
    fin_cases i <;>
      simp [e, planarTwist, radPolyMap, Complex.normSq_add_mul_I, twistBeta_def, neg_div]
  rw [hcomp]
  exact e.symm.bijective.comp ((planarTwist_bijective.prodMap
    ⟨radPolyMap_strictMono.injective, radPolyMap_surjective⟩).comp e.bijective)

/-- `loopDoubledEvenCycleMap` is globally bijective on $\mathbb{R}^3$. -/
theorem bijective_loopDoubledEvenCycleMap : Bijective loopDoubledEvenCycleMap := by
  rw [loopDoubledEvenCycleMap_eq_comp]
  exact rotPi4FlipZ_bijective.comp radialTwistPhaseMap_bijective

/-- Explicit positive derivative formula for `radPolyMap`. -/
theorem radPolyMap_hasDerivAt (r : ℝ) :
    HasDerivAt radPolyMap ((r ^ 4 + 3) / (2 * (1 + r ^ 2) ^ 2)) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * r ^ (2 - 1)) r :=
    (hasDerivAt_const r 1).add (hasDerivAt_pow 2 r)
  refine (((hasDerivAt_id r).div_const 2).add ((hasDerivAt_id r).div h2 hden)).congr_deriv ?_
  simp only [id_eq]; field_simp; ring

private lemma planarTwist_fderiv_injective (w : ℂ) : Injective (fderiv ℝ planarTwist w) := by
  rw [injective_iff_map_eq_zero]; intro dw hdw
  let rFun : ℂ → ℝ := fun z ↦ 1 / 2 + 1 / (1 + Complex.normSq z)
  let cFun : ℂ → ℝ := fun z ↦ -(1 / 64 : ℝ) * (1 + Complex.normSq z ^ 4)⁻¹
  let bFun : ℂ → ℝ := fun z ↦ cFun z * (z ^ 8).im
  have heq_P : ∀ z, planarTwist z =
      ((rFun z : ℝ) : ℂ) * Complex.exp (((bFun z : ℝ) : ℂ) * Complex.I) * z := fun z ↦ by
    dsimp only [planarTwist, rFun, bFun, cFun]; congr 4; ring
  have hns_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ Complex.normSq z) := contDiff_normSq_complex
  by_cases hw : w = 0
  · subst hw
    let f₁ : ℂ → ℂ := fun z ↦ ((rFun z : ℝ) : ℂ) * Complex.exp (((bFun z : ℝ) : ℂ) * Complex.I)
    have hf₁_diff : DifferentiableAt ℝ f₁ 0 := by
      have hr_c : ContDiff ℝ (⊤ : ℕ∞) rFun := (contDiff_const (c := (1 / 2 : ℝ))).add
        ((contDiff_const (c := (1 : ℝ))).div ((contDiff_const (c := (1 : ℝ))).add hns_cd)
          fun z ↦ (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne')
      have hb_c : ContDiff ℝ (⊤ : ℕ∞) bFun :=
        ((contDiff_const (c := -(1 / 64 : ℝ))).div
          ((contDiff_const (c := (1 : ℝ))).add (hns_cd.pow 4)) fun z ↦
            (add_pos_of_pos_of_nonneg one_pos (pow_nonneg (Complex.normSq_nonneg z) 4)).ne').mul
          (Complex.imCLM.contDiff.comp (contDiff_id.pow 8))
      have hexp_c := ((Complex.ofRealCLM.contDiff.comp hb_c).mul
        (contDiff_const (c := Complex.I))).cexp
      exact ((Complex.ofRealCLM.contDiff.comp hr_c).mul hexp_c).differentiable (by simp) 0
    have hmul : HasFDerivAt planarTwist (f₁ 0 • ContinuousLinearMap.id ℝ ℂ) 0 :=
      ((hf₁_diff.hasFDerivAt.mul (hasFDerivAt_id (0 : ℂ))).congr_fderiv
        (by ext v; simp [mul_comm])).congr_of_eventuallyEq (Filter.Eventually.of_forall heq_P)
    have hf₁0 : f₁ 0 = (3 / 2 : ℝ) := by norm_num [f₁, rFun, bFun, cFun]
    rw [hmul.fderiv, hf₁0] at hdw
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_eq_zero, Complex.ofReal_eq_zero] at hdw
    exact hdw.resolve_left (by norm_num)
  · set u : ℝ := Complex.normSq w; have hu_pos : 0 < u := Complex.normSq_pos.mpr hw
    set a : ℝ := (dw * w⁻¹).re; set b : ℝ := (dw * w⁻¹).im
    have hdw_eq : dw = a • w + b • (Complex.I * w) := by
      have h1 : dw = (dw * w⁻¹) * w := by rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
      have h2 : dw * w⁻¹ = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im _).symm
      rw [h1, h2, add_mul, mul_assoc]; simp [Complex.real_smul]
    let Lns : ℂ →L[ℝ] ℝ := (2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM
    have hns : HasFDerivAt (fun z : ℂ ↦ Complex.normSq z) Lns w := by
      rw [show (fun z : ℂ ↦ Complex.normSq z) = fun z : ℂ ↦ Complex.reCLM z ^ 2 +
        Complex.imCLM z ^ 2 from funext fun z ↦ by simp [Complex.normSq_apply, sq]]
      exact ((Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)).congr_fderiv
        (by ext v; simp [Lns])
    have hr_der : HasFDerivAt rFun ((-(1 + u) ^ 2)⁻¹ • Lns) w := by
      have hinv := (hasDerivAt_inv (by positivity : 1 + Complex.normSq w ≠ 0)).hasFDerivAt.comp w
        ((hasFDerivAt_const (1 : ℝ) w).add hns)
      have hinv' : HasFDerivAt (fun z : ℂ ↦ 1 / (1 + Complex.normSq z))
          ((-(1 + u) ^ 2)⁻¹ • Lns) w := by
        simp_rw [one_div]; exact hinv.congr_fderiv (by ext v; simp [u, Lns]; ring)
      exact ((hasFDerivAt_const (1 / 2 : ℝ) w).add hinv').congr_fderiv (by ext v; simp)
    have hc_der : HasFDerivAt cFun ((1 / 64 * 4 * u ^ 3 / (1 + u ^ 4) ^ 2) • Lns) w := by
      have h1u4 :=
        (hasFDerivAt_const (1 : ℝ) w).add (((hasDerivAt_pow 4 u).hasFDerivAt).comp w hns)
      have hinv := (hasDerivAt_inv (by positivity : 1 + u ^ 4 ≠ 0)).hasFDerivAt.comp w h1u4
      exact (hinv.const_mul (-(1 / 64 : ℝ))).congr_fderiv (by ext v; simp [u, Lns]; ring)
    have hw8 :=
      Complex.imCLM.hasFDerivAt.comp w ((hasDerivAt_pow 8 w).hasFDerivAt.restrictScalars ℝ)
    have hphi := ((Complex.ofRealCLM.hasFDerivAt.comp w (hc_der.mul hw8)).mul_const Complex.I).cexp
    have hP : HasFDerivAt planarTwist _ w :=
      (((Complex.ofRealCLM.hasFDerivAt.comp w hr_der).mul hphi).mul
        (hasFDerivAt_id w)).congr_of_eventuallyEq (Filter.Eventually.of_forall heq_P)
    have hval : (fderiv ℝ planarTwist w) dw = 0 := hdw
    rw [hP.fderiv] at hval
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, Complex.imCLM_apply, Function.comp_apply, Pi.mul_apply, id_eq,
      smul_eq_mul] at hval
    set φ := Complex.exp (((bFun w : ℝ) : ℂ) * Complex.I)
    set db : ℝ := 1 / 64 * 4 * u ^ 3 / (1 + u ^ 4) ^ 2 * Lns dw * (w ^ 8).im +
      cFun w * (8 * w ^ 7 * dw).im
    have hLns_dw : Lns dw = 2 * a * u := by
      rw [hdw_eq]; dsimp only [Lns, u]
      simp only [add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring
    have hcomb : ((((rFun w * a + (-(1 + u) ^ 2)⁻¹ * (2 * a * u) : ℝ) : ℂ) +
        ((rFun w * (b + db) : ℝ) : ℂ) * Complex.I) * (φ * w)) = 0 := calc
      _ = (((-(1 + u) ^ 2)⁻¹ * Lns dw : ℝ) : ℂ) * φ * w +
          (rFun w : ℂ) * (φ * ((db : ℂ) * Complex.I)) * w + (rFun w : ℂ) * φ * dw := by
            rw [hLns_dw, hdw_eq]; simp only [Complex.real_smul]; push_cast; ring
      _ = 0 := by
            convert hval using 1; dsimp only [φ, db, bFun, cFun, rFun]
            simp only [Nat.reduceSub, Nat.cast_ofNat]; push_cast; ring
    have hcoeff := (mul_eq_zero.mp hcomb).resolve_right (mul_ne_zero (Complex.exp_ne_zero _) hw)
    have ha0 := congrArg Complex.re hcoeff; have hb0 := congrArg Complex.im hcoeff
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.add_im, Complex.mul_im,
      mul_one, zero_add, Complex.zero_im] at ha0 hb0
    have hrad_factor : rFun w * a + (-(1 + u) ^ 2)⁻¹ * (2 * a * u) =
        a * ((u ^ 2 + 3) / (2 * (1 + u) ^ 2)) := by
      have h1 : 1 + Complex.normSq w ≠ 0 := by positivity
      dsimp only [rFun, u]; field_simp [h1]; ring
    rw [hrad_factor] at ha0
    have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right
      (div_pos (by positivity) (mul_pos two_pos (pow_pos (by linarith : 0 < 1 + u) 2))).ne'
    have hdw_b : dw = b • (Complex.I * w) := by rw [hdw_eq, ha, zero_smul, zero_add]
    have hdb_eq : db = -b * (8 * ((1 / 64 : ℝ) * (w ^ 8).re / (1 + u ^ 4))) := by
      have hL0 : Lns dw = 0 := by rw [hLns_dw, ha, mul_zero, zero_mul]
      have him8 : (8 * w ^ 7 * dw).im = 8 * b * (w ^ 8).re := by
        rw [hdw_b, Complex.real_smul, show 8 * w ^ 7 * ((b : ℂ) * (Complex.I * w)) =
          ((8 * b : ℝ) : ℂ) * (Complex.I * w ^ 8) by push_cast; ring, Complex.im_ofReal_mul,
          Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      dsimp only [db, cFun, u]; rw [hL0, him8]; ring
    have hre_le : |(w ^ 8).re| ≤ u ^ 4 := calc
      |(w ^ 8).re| ≤ ‖w ^ 8‖ := Complex.abs_re_le_norm _
      _ = (‖w‖ ^ 2) ^ 4 := by rw [norm_pow]; ring
      _ = u ^ 4 := by rw [← Complex.normSq_eq_norm_sq]
    have hc_bnd : |8 * ((1 / 64 : ℝ) * (w ^ 8).re / (1 + u ^ 4))| ≤ 1 / 8 := calc
      |8 * ((1 / 64 : ℝ) * (w ^ 8).re / (1 + u ^ 4))| =
          8 * (1 / 64 * |(w ^ 8).re| / (1 + u ^ 4)) := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64),
            abs_of_pos (by positivity : 0 < 1 + u ^ 4)]
      _ ≤ 8 * ((1 / 64 : ℝ) * u ^ 4 / (1 + u ^ 4)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hre_le (by norm_num)) (by positivity)) (by norm_num)
      _ ≤ 8 * (1 / 64) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (twistCoeff_bound hu_pos.le))
            (by norm_num)
      _ = 1 / 8 := by norm_num
    have h1_pos : 0 < 1 - 8 * ((1 / 64 : ℝ) * (w ^ 8).re / (1 + u ^ 4)) := by
      linarith [(abs_le.mp hc_bnd).2]
    rw [show rFun w * (b + db) = rFun w * b * (1 - 8 * ((1 / 64 : ℝ) * (w ^ 8).re / (1 + u ^ 4)))
      by rw [hdb_eq]; ring] at hb0
    have hb : b = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right h1_pos.ne')).resolve_left
      (by dsimp only [rFun]; positivity : 0 < rFun w).ne'
    rw [hdw_b, hb, zero_smul]

private lemma radialTwistPhaseMap_fderiv_injective (p : Fin 3 → ℝ) :
    Injective (fderiv ℝ radialTwistPhaseMap p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hrDiff : DifferentiableAt ℝ radialTwistPhaseMap p :=
    contDiff_radialTwistPhaseMap.differentiable (by simp) p
  let π₀₁ : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)
  have hcomp01 : π₀₁ ∘ radialTwistPhaseMap = planarTwist ∘ π₀₁ := by
    ext q; rw [Function.comp_apply, Function.comp_apply, radialTwistPhaseMap_def]
    dsimp only [π₀₁, planarTwist]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_add_mul_I]
    rw [Complex.re_add_im, twistBeta_def]
    congr 3; push_cast; ring
  have hfd01 :
      π₀₁ (fderiv ℝ radialTwistPhaseMap p v) = (fderiv ℝ planarTwist (π₀₁ p)) (π₀₁ v) := by
    have hL := π₀₁.hasFDerivAt.comp p hrDiff.hasFDerivAt
    have hR := (contDiff_planarTwist.differentiable (by simp) _).hasFDerivAt.comp p π₀₁.hasFDerivAt
    rw [hcomp01] at hL; simpa using congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ ↦ L v) (hL.unique hR)
  rw [hv, map_zero] at hfd01
  have hv01 : π₀₁ v = 0 := planarTwist_fderiv_injective (π₀₁ p) (by rw [← hfd01, map_zero])
  let π₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hcomp2 : π₂ ∘ radialTwistPhaseMap = radPolyMap ∘ π₂ := by
    ext q; simp [π₂, radialTwistPhaseMap_def, radPolyMap]
  have hfd2 : π₂ (fderiv ℝ radialTwistPhaseMap p v) =
      ((p 2 ^ 4 + 3) / (2 * (1 + p 2 ^ 2) ^ 2)) * π₂ v := by
    have hL := π₂.hasFDerivAt.comp p hrDiff.hasFDerivAt
    have hR : HasFDerivAt (radPolyMap ∘ π₂) (((p 2 ^ 4 + 3) / (2 * (1 + p 2 ^ 2) ^ 2)) • π₂) p :=
      ((radPolyMap_hasDerivAt (p 2)).hasFDerivAt.comp p π₂.hasFDerivAt).congr_fderiv
        (by ext q; simp [mul_comm])
    rw [hcomp2] at hL; simpa using congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L v) (hL.unique hR)
  rw [hv, map_zero] at hfd2
  have hv2 : v 2 = 0 := (mul_eq_zero.mp hfd2.symm).resolve_left (by positivity :
    0 < (p 2 ^ 4 + 3) / (2 * (1 + p 2 ^ 2) ^ 2)).ne'
  have hv0 : v 0 = 0 := by simpa [π₀₁] using congrArg Complex.re hv01
  have hv1 : v 1 = 0 := by simpa [π₀₁] using congrArg Complex.im hv01
  ext i; fin_cases i <;> assumption

private lemma loopDoubledEvenCycleMap_fderiv_injective (p : Fin 3 → ℝ) :
    Injective (fderiv ℝ loopDoubledEvenCycleMap p) := by
  have hcomp : fderiv ℝ loopDoubledEvenCycleMap p =
      (fderiv ℝ rotPi4FlipZ (radialTwistPhaseMap p)).comp (fderiv ℝ radialTwistPhaseMap p) := by
    rw [loopDoubledEvenCycleMap_eq_comp]
    exact fderiv_comp p (contDiff_rotPi4FlipZ.differentiable (by simp) _)
      (contDiff_radialTwistPhaseMap.differentiable (by simp) _)
  rw [hcomp]; set A := fderiv ℝ rotPi4FlipZ (radialTwistPhaseMap p)
  have hderiv_id : (fderiv ℝ (rotAngleFlipZ (-(Real.pi / 4)))
      (rotPi4FlipZ (radialTwistPhaseMap p))).comp A = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
    rw [← fderiv_comp (radialTwistPhaseMap p)
      ((contDiff_rotAngleFlipZ (-(Real.pi / 4))).differentiable (by simp) _)
      (contDiff_rotPi4FlipZ.differentiable (by simp) _),
      show rotAngleFlipZ (-(Real.pi / 4)) ∘ rotPi4FlipZ = id from
        funext (rotAngleFlipZ_neg_left (Real.pi / 4)), fderiv_id]
  have hA_inj : Injective A := fun v₁ v₂ h ↦ by
    have h1 := congrArg (fderiv ℝ (rotAngleFlipZ (-(Real.pi / 4)))
      (rotPi4FlipZ (radialTwistPhaseMap p))) h
    simpa [ContinuousLinearMap.comp_apply] using
      (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ ↦ L v₁) hderiv_id).symm.trans
        (h1.trans (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ ↦ L v₂) hderiv_id))
  exact hA_inj.comp (radialTwistPhaseMap_fderiv_injective p)

/-- `loopDoubledEvenCycleMap` is a global $C^\infty$ diffeomorphism of $\mathbb{R}^3$. -/
theorem exists_smooth_inverse_loopDoubledEvenCycleMap :
    ∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ,
      LeftInverse g loopDoubledEvenCycleMap ∧ RightInverse g loopDoubledEvenCycleMap ∧
        ContDiff ℝ (⊤ : ℕ∞) g := by
  let e := Equiv.ofBijective loopDoubledEvenCycleMap bijective_loopDoubledEvenCycleMap
  refine ⟨e.symm, e.left_inv, e.right_inv, contDiff_iff_contDiffAt.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := bijective_loopDoubledEvenCycleMap.2 y
  have hf := contDiff_loopDoubledEvenCycleMap.contDiffAt (x := x)
  have hinj := loopDoubledEvenCycleMap_fderiv_injective x
  let L := fderiv ℝ loopDoubledEvenCycleMap x
  let f' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, L.toLinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquivOfContinuous
    L.continuous
  have hf' : HasFDerivAt loopDoubledEvenCycleMap (f' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) x := by
    rw [show (f' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) = L from by ext v i; rfl]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  exact (hf.to_localInverse hf' (by simp)).congr_of_eventuallyEq
    ((hf.hasStrictFDerivAt hf' (by simp)).localInverse_unique
      (Filter.Eventually.of_forall e.left_inv))

end Papers.arxiv_2509_12943
