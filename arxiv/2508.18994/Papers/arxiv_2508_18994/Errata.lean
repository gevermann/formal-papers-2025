module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriya Chatterjee, Pranab Sarkar, Benoy
   Talukdar, "Travelling-wave solutions and solitons of KdV, mKdV and NLS equations",
   arXiv:2508.18994 (v1), https://arxiv.org/abs/2508.18994v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18994.BellSolitons
public import Papers.arxiv_2508_18994.EllipticAndKinkSolitons
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Source Discrepancy Counterexamples for `arXiv:2508.18994v1`

Formal counterexamples (proved strictly under standard Lean axioms) witnessing the repairable
sign, periodicity, exponent, brace-placement, and parameter discrepancies in
`integrable.tex` (`arXiv:2508.18994v1`), paired with the sharp
repairs established in `Equations.lean`, `ClassicalSolitons.lean`, `EllipticAndKinkSolitons.lean`,
and `BellSolitons.lean`.

## Main declarations

* `Papers.arxiv_2508_18994.erratum_miura_focusing_counterexample`: refutes Eq. (3) for `+6`
  focusing mKdV/KdV on `φ(x, t) = sech(x - t)`.
* `Papers.arxiv_2508_18994.erratum_kdv_first_integral_sign_counterexample`: refutes the `+ξ`
  branch in Eq. (12) on `ξ > 0` (`c = 1, ξ = 1`).
* `Papers.arxiv_2508_18994.erratum_sineGordon_mod_pi_counterexample`: refutes `mod π` gauge
  invariance of Eq. (8) on `4 arctan(exp x)`.
* `Papers.arxiv_2508_18994.erratum_genMkdv_eq24_missing_sqrt_counterexample`: refutes both the
  unrooted factor `(-b / δ_+) v` and Eq. (24)'s `legendreF (arcsin (-b / δ_+ * v), √m) = ξ`
  integral identity at `a = -1, b = -3/8, ξ = 1`.
* `Papers.arxiv_2508_18994.erratum_genMkdv_eq30_kink_counterexample`: refutes Eq. (30)'s
  unscaled `tanh(ξ / 6^(1/4))` (for all `c`) and `i tan(ξ / 6^(1/6))` at `c^2 = 8/3`.
* `Papers.arxiv_2508_18994.erratum_nls_eq33_and_eq36_counterexample`: refutes Eq. (36a)–(36b)
  for all `lam > 0, c, η`, literal Eq. (33) (`ξ` inside `√`) against both `|ν|^2 ν` and `ν^3`,
  and brace-repaired Eq. (33) (`ξ` outside `√`) against `IsNLSSolution`.
* `Papers.arxiv_2508_18994.erratum_duffing_eq38_sqrt_t_counterexample`: refutes Eq. (38)'s
  brace-misplaced `cn(√(κ₁ + κ₃ q₀^2 t), ...)` against `q(0) = q₀`, `q'(0) = 0`, and Eq. (37).
* `Papers.arxiv_2508_18994.erratum_genMkdv_eq39_deriv_zero`: refutes `f_g'(0) = 1` at `line 234`.
* `Papers.arxiv_2508_18994.erratum_nls_eq42_beta_counterexample`: refutes Eq. (42)'s
  `η = 2 λ - c^2` for all `λ > 0` and `c^2 ≠ 2 λ`.
-/

public section

namespace Papers.arxiv_2508_18994

open Filter Topology

/-- Erratum (Eq. 3, `line 39`): the `+6` mKdV soliton `φ(x, t) = sech(x - t)` solves Eq. (2),
but its Miura transform `V = φ^2 + φ_x` does NOT solve the `+6` KdV equation (Eq. 1) because
of the remainder `12 φ_x φ_{xx}` in `miura_kdv_identity`. -/
theorem erratum_miura_focusing_counterexample :
    IsMKdVSolution (travellingWave (mkdvTravellingProfile 1) 1) ∧
      ¬ IsKdVSolution (miuraTransform (travellingWave (mkdvTravellingProfile 1) 1)) := by
  refine ⟨mkdvTravellingSoliton_isMKdVSolution zero_lt_one, ?_⟩
  intro hkdv
  set φ := travellingWave (mkdvTravellingProfile 1) 1
  have hφ_fun : Function.uncurry φ = fun p : ℝ × ℝ ↦ mkdvTravellingProfile 1 (p.1 - 1 * p.2) :=
    funext fun ⟨y, s⟩ ↦ travellingWave_apply _ _ y s
  have hφ_cd : ContDiff ℝ 4 (Function.uncurry φ) := by
    rw [hφ_fun]
    exact (contDiff_mkdvTravellingProfile zero_lt_one).comp
      (contDiff_fst.sub (contDiff_const.mul contDiff_snd))
  have hid := miura_kdv_identity hφ_cd 2 0
  dsimp only at hid
  have hM_all := (isMKdVSolution_iff.mp (mkdvTravellingSoliton_isMKdVSolution zero_lt_one)).2.2
  have hM0 : ∀ y : ℝ,
      partialT φ y 0 + 6 * φ y 0 ^ 2 * partialX φ y 0 + partialX3 φ y 0 = 0 := fun y ↦
    hM_all y 0
  have hMx0 : partialX
      (fun y s ↦ partialT φ y s + 6 * φ y s ^ 2 * partialX φ y s + partialX3 φ y s) 2 0 = 0 := by
    rw [partialX_apply, show (fun y ↦ partialT φ y 0 + 6 * φ y 0 ^ 2 * partialX φ y 0 +
      partialX3 φ y 0) = fun _ ↦ 0 from funext hM0, deriv_const]
  have hV0 := (isKdVSolution_iff.mp hkdv).2.2 2 0
  have hrem : 12 * partialX φ 2 0 * partialX2 φ 2 0 = 0 := by
    rw [hM0 2, hMx0, hV0] at hid
    linarith [hid]
  have hφ_eq : (fun y : ℝ ↦ φ y 0) = fun y ↦ (Real.cosh y)⁻¹ := by
    ext y; dsimp [φ]; rw [travellingWave_apply]; simp [mkdvTravellingProfile_one]
  have hd1 : ∀ y : ℝ, partialX φ y 0 = -Real.sinh y * (Real.cosh y)⁻¹ ^ 2 := fun y ↦ by
    rw [partialX_apply, hφ_eq]
    have h : HasDerivAt (fun z : ℝ ↦ (Real.cosh z)⁻¹) (-Real.sinh y * (Real.cosh y)⁻¹ ^ 2) y :=
      (Real.hasDerivAt_inv_cosh y).congr_deriv (by
        rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]; ring)
    exact h.deriv
  have hd2 : partialX2 φ 2 0 = (Real.cosh 2)⁻¹ - 2 * (Real.cosh 2)⁻¹ ^ 3 := by
    rw [partialX2_apply, show (fun y ↦ partialX φ y 0) = _ from funext hd1]
    have hd := ((Real.hasDerivAt_sinh 2).neg.fun_mul ((Real.hasDerivAt_inv_cosh 2).fun_pow 2))
    change deriv (fun x ↦ (-Real.sinh) x * (Real.cosh x)⁻¹ ^ 2) 2 = _
    rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]
    simp only [Pi.neg_apply]
    have hch : Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 2
    have hne : Real.cosh 2 ≠ 0 := (Real.cosh_pos 2).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hne]
    rw [show Real.sinh 2 ^ 2 = Real.cosh 2 ^ 2 - 1 by linarith [hch]]
    ring
  have hcosh_gt : 2 < Real.cosh 2 := by
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : 4 < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-2)]
  have hcosh_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
  have hsinh_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hx1_ne : partialX φ 2 0 ≠ 0 := by
    rw [hd1]; exact mul_ne_zero (neg_ne_zero.mpr hsinh_pos.ne') (by positivity)
  have hx2_ne : partialX2 φ 2 0 ≠ 0 := by
    rw [hd2, show (Real.cosh 2)⁻¹ - 2 * (Real.cosh 2)⁻¹ ^ 3 =
      (Real.cosh 2 ^ 2 - 2) * (Real.cosh 2)⁻¹ ^ 3 by field_simp [hcosh_pos.ne']]
    exact mul_ne_zero (by nlinarith) (by positivity)
  exact absurd hrem (mul_ne_zero (mul_ne_zero (by norm_num) hx1_ne) hx2_ne)

/-- Erratum (Eq. 12, `line 82`): for `c = 1, ξ = 1`, the first-integral formula evaluates to `-1`,
not `+1`. -/
theorem erratum_kdv_first_integral_sign_counterexample :
    -(2 / Real.sqrt 1) *
        Real.artanh (Real.sqrt (1 - 2 * kdvBellProfile 1 1) / Real.sqrt 1) ≠ 1 := by
  rw [kdvBellProfile_first_integral_artanh zero_lt_one (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

/-- Erratum (`line 66`): `U` in the sine-Gordon equation `U_{xx} - U_{tt} = sin U` is defined
modulo `2 π`, NOT modulo `π`. -/
theorem erratum_sineGordon_mod_pi_counterexample :
    IsSineGordonSolution (travellingWave (sineGordonKinkProfile 1) 0) ∧
      ¬ IsSineGordonSolution (fun x t ↦
          travellingWave (sineGordonKinkProfile 1) 0 x t + Real.pi) := by
  have hkink : IsSineGordonSolution (travellingWave (sineGordonKinkProfile 1) 0) := by
    simpa using sineGordonKink_isSineGordonSolution (c := 0) (by norm_num)
  refine ⟨hkink, ?_⟩
  intro hshift
  set U := travellingWave (sineGordonKinkProfile 1) 0
  have h1 := (isSineGordonSolution_iff.mp hkink).2.2 1 0
  have h2 := (isSineGordonSolution_iff.mp hshift).2.2 1 0
  have hx2 : partialX2 (fun a b ↦ U a b + Real.pi) 1 0 = partialX2 U 1 0 := by
    rw [partialX2_apply, show (fun y ↦ partialX (fun a b ↦ U a b + Real.pi) y 0) =
      fun y ↦ partialX U y 0 from funext fun y ↦ by
        simp only [partialX_apply, deriv_add_const],
      ← partialX2_apply]
  have ht2 : partialT2 (fun a b ↦ U a b + Real.pi) 1 0 = partialT2 U 1 0 := by
    rw [partialT2_apply, show (fun s ↦ partialT (fun a b ↦ U a b + Real.pi) 1 s) =
      fun s ↦ partialT U 1 s from funext fun s ↦ by
        simp only [partialT_apply, deriv_add_const],
      ← partialT2_apply]
  rw [hx2, ht2, Real.sin_add_pi] at h2
  have hsin0 : Real.sin (U 1 0) = 0 := by linarith
  have hsin_val := (derivs_sineGordonKinkProfile 1 1).2.2
  rw [show U 1 0 = sineGordonKinkProfile 1 1 by
    dsimp [U]; rw [travellingWave_apply, mul_zero, sub_zero], hsin_val] at hsin0
  have hsinh : 0 < Real.sinh (1 * 1) := Real.sinh_pos_iff.mpr (by norm_num)
  have hcosh : 0 < Real.cosh (1 * 1) := Real.cosh_pos (1 * 1)
  have hneg : -2 * Real.sinh (1 * 1) * (Real.cosh (1 * 1))⁻¹ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hsinh)
      (sq_pos_of_pos (inv_pos.mpr hcosh))
  linarith [hneg]

/-- Erratum (Eq. 24, `line 152`): Eq. (24) omits the square root on `b / δ_+` in the elliptic
inversion argument; at `a = -1, b = -3/8`, `(-b / δ_+) v` disagrees with both signs of
`√(b / δ_+) v` for every `v ≠ 0`, and substituting `v = genMkdvSnProfile (-1) (-(3/8)) 1` into
Eq. (24)'s integral formula fails to recover `ξ = 1`. -/
theorem erratum_genMkdv_eq24_missing_sqrt_counterexample :
    let a : ℝ := -1
    let b : ℝ := -(3 / 8)
    let δPlus : ℝ := deltaPlus a b
    (∀ {v : ℝ}, v ≠ 0 →
      (-b / δPlus) * v ≠ Real.sqrt (b / δPlus) * v ∧
        (-b / δPlus) * v ≠ -(Real.sqrt (b / δPlus) * v)) ∧
      Real.sqrt (2 / (-deltaMinus a b)) *
        TauCeti.Real.legendreF
          (Real.arcsin ((-b / δPlus) * genMkdvSnProfile a b 1))
          (Real.sqrt (snModulusParam a b)) ≠ 1 := by
  intro a b δPlus
  have hdisc_val : a ^ 2 + 2 * b = (1 / 2 : ℝ) ^ 2 := by dsimp [a, b]; norm_num
  have hδ : δPlus = -(1 / 2) := by
    dsimp [δPlus]
    rw [deltaPlus_def, hdisc_val, Real.sqrt_sq (by norm_num)]
    dsimp [a]
    norm_num
  have hδm : deltaMinus a b = -(3 / 2) := by
    rw [deltaMinus_def, hdisc_val, Real.sqrt_sq (by norm_num)]
    dsimp [a]
    norm_num
  have hbdp : b / δPlus = 3 / 4 := by dsimp [b]; rw [hδ]; norm_num
  have hneg_bdp : -b / δPlus = -(3 / 4) := by dsimp [b]; rw [hδ]; norm_num
  constructor
  · intro v hv
    have hsq_ne : ((-b / δPlus) * v) ^ 2 ≠ (Real.sqrt (b / δPlus) * v) ^ 2 := by
      rw [hneg_bdp, hbdp, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith [sq_pos_iff.mpr hv]
    exact ⟨fun h ↦ hsq_ne (congrArg (· ^ 2) h),
      fun h ↦ hsq_ne (by rw [congrArg (· ^ 2) h, neg_sq])⟩
  · set k : ℝ := Real.sqrt (snModulusParam a b)
    set ω : ℝ := Real.sqrt (-deltaMinus a b / 2)
    have hm_val : snModulusParam a b = 1 / 3 := by
      rw [snModulusParam_def]
      change δPlus / deltaMinus a b = 1 / 3
      rw [hδ, hδm]
      norm_num
    have hk2 : k ^ 2 = 1 / 3 := by dsimp [k]; rw [hm_val, Real.sq_sqrt (by norm_num)]
    have hk_lt : k ^ 2 < 1 := by rw [hk2]; norm_num
    have hω_sq : ω ^ 2 = 3 / 4 := by
      dsimp [ω]
      rw [hδm, Real.sq_sqrt (by norm_num)]
      norm_num
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by rw [hδm]; norm_num)
    have hω_lt_one : ω < 1 := by nlinarith
    have hK_ge : Real.pi / 2 ≤ TauCeti.Real.legendreK k := by
      rw [TauCeti.Real.legendreK_def]
      exact TauCeti.Real.self_le_legendreF hk_lt (by positivity)
    have hξ_le : |ω * 1| ≤ TauCeti.Real.legendreK k := by
      rw [mul_one, abs_of_pos hω_pos]
      linarith [Real.pi_gt_three]
    have hfi := genMkdvSnProfile_first_integral_legendreF (a := a) (b := b) (ξ := 1)
      (by dsimp [a]; norm_num) (by dsimp [a, b]; norm_num) (by dsimp [b]; norm_num) hξ_le
    set v : ℝ := genMkdvSnProfile a b 1
    set uGood : ℝ := -Real.sqrt (b / δPlus) * v
    set uBad : ℝ := (-b / δPlus) * v
    have hv_eq : v = (2 / deltaMinus a b) * Real.sqrt (b / δPlus) *
        TauCeti.Real.jacobiSnExt k (ω * 1) :=
      genMkdvSnProfile_of_nonpos a (by dsimp [b]; norm_num) 1
    have hprod : -Real.sqrt (b / δPlus) * ((2 / deltaMinus a b) * Real.sqrt (b / δPlus)) = 1 := by
      rw [hbdp, hδm]
      have hsq34 : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = 3 / 4 := Real.mul_self_sqrt (by norm_num)
      calc
        -Real.sqrt (3 / 4) * (2 / -(3 / 2) * Real.sqrt (3 / 4)) =
            (4 / 3) * (Real.sqrt (3 / 4) * Real.sqrt (3 / 4)) := by ring
        _ = (4 / 3) * (3 / 4) := by rw [hsq34]
        _ = 1 := by norm_num
    have huGood_sn : uGood = Real.sin (TauCeti.Real.jacobiAm k ω) := by
      dsimp [uGood]
      rw [hv_eq, ← mul_assoc, hprod, one_mul, mul_one, TauCeti.Real.jacobiSnExt_of_sq_lt_one hk_lt,
        TauCeti.Real.jacobiSn_def]
    have ham_pos : 0 < TauCeti.Real.jacobiAm k ω := by
      simpa [TauCeti.Real.jacobiAm_zero] using TauCeti.Real.strictMono_jacobiAm k hω_pos
    have ham_le : TauCeti.Real.jacobiAm k ω ≤ 1 := by
      have h := (TauCeti.Real.lipschitzWith_jacobiAm k).dist_le_mul ω 0
      rw [TauCeti.Real.jacobiAm_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        NNReal.coe_one, one_mul, abs_of_pos hω_pos] at h
      exact (le_abs_self _).trans (h.trans hω_lt_one.le)
    have huGood_pos : 0 < uGood := by
      rw [huGood_sn]
      exact Real.sin_pos_of_pos_of_lt_pi ham_pos (by linarith [Real.pi_gt_three])
    have huGood_le : uGood ≤ 1 := by
      rw [huGood_sn]
      exact Real.sin_le_one _
    have hrel : uBad = Real.sqrt (3 / 4) * uGood := by
      dsimp [uBad, uGood]
      rw [hneg_bdp, hbdp]
      have hsq34 : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = 3 / 4 := Real.mul_self_sqrt (by norm_num)
      calc
        -(3 / 4) * v = -(Real.sqrt (3 / 4) * Real.sqrt (3 / 4)) * v := by rw [hsq34]
        _ = Real.sqrt (3 / 4) * (-Real.sqrt (3 / 4) * v) := by ring
    have hs34_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
    have hs34_lt : Real.sqrt (3 / 4) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have huBad_lt : uBad < uGood := by rw [hrel]; nlinarith
    have huBad_ge : -1 ≤ uBad := by rw [hrel]; nlinarith
    have harc_lt : Real.arcsin uBad < Real.arcsin uGood :=
      Real.arcsin_lt_arcsin huBad_ge huBad_lt huGood_le
    have hF_lt : TauCeti.Real.legendreF (Real.arcsin uBad) k <
        TauCeti.Real.legendreF (Real.arcsin uGood) k :=
      TauCeti.Real.strictMono_legendreF hk_lt harc_lt
    have hpre_pos : 0 < Real.sqrt (2 / (-deltaMinus a b)) := by rw [hδm]; positivity
    have hlt_one : Real.sqrt (2 / (-deltaMinus a b)) * TauCeti.Real.legendreF (Real.arcsin uBad) k <
        1 := by
      calc
        Real.sqrt (2 / (-deltaMinus a b)) * TauCeti.Real.legendreF (Real.arcsin uBad) k <
            Real.sqrt (2 / (-deltaMinus a b)) * TauCeti.Real.legendreF (Real.arcsin uGood) k :=
          mul_lt_mul_of_pos_left hF_lt hpre_pos
        _ = 1 := hfi
    exact hlt_one.ne

private lemma hasDerivAt_real_tanh_scaled (κ ξ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (κ * y)) (κ * (1 - Real.tanh (κ * ξ) ^ 2)) ξ := by
  have hlin : HasDerivAt (fun y : ℝ ↦ κ * y) κ ξ := by
    simpa using (hasDerivAt_id ξ).const_mul κ
  have ht := (Real.hasDerivAt_tanh (κ * ξ)).scomp ξ hlin
  rw [← Real.one_sub_tanh_sq (κ * ξ), smul_eq_mul] at ht
  exact ht.congr_deriv (by ring)

private lemma hasDerivAt_complex_tan_scaled {A κ ξ₀ : ℝ} (hcos : Real.cos (κ * ξ₀) ≠ 0) :
    let ν : ℝ → ℂ := fun ξ ↦ Complex.I * (A : ℂ) * Complex.tan ((κ : ℂ) * (ξ : ℂ))
    let ν₁ : ℝ → ℂ := fun ξ ↦
      Complex.I * (A : ℂ) * (κ : ℂ) * (1 + Complex.tan ((κ : ℂ) * (ξ : ℂ)) ^ 2)
    let ν₂ : ℂ := Complex.I * (A : ℂ) * (κ : ℂ) ^ 2 *
      (2 * Complex.tan ((κ : ℂ) * (ξ₀ : ℂ)) * (1 + Complex.tan ((κ : ℂ) * (ξ₀ : ℂ)) ^ 2))
    (∀ᶠ ξ in 𝓝 ξ₀, HasDerivAt ν (ν₁ ξ) ξ) ∧ HasDerivAt ν₁ ν₂ ξ₀ := by
  intro ν ν₁ ν₂
  have hcos_c : Complex.cos ((κ : ℂ) * (ξ₀ : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  have hnhd : ∀ᶠ (ξ : ℝ) in 𝓝 ξ₀, Complex.cos ((κ : ℂ) * (ξ : ℂ)) ≠ 0 := by
    have hc : Continuous fun ξ : ℝ ↦ Complex.cos ((κ : ℂ) * (ξ : ℂ)) :=
      Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (isOpen_ne.preimage hc).mem_nhds hcos_c
  have htan : ∀ᶠ (ξ : ℝ) in 𝓝 ξ₀,
      HasDerivAt (fun y : ℝ ↦ Complex.tan ((κ : ℂ) * (y : ℂ)))
        ((κ : ℂ) * (1 + Complex.tan ((κ : ℂ) * (ξ : ℂ)) ^ 2)) ξ := by
    filter_upwards [hnhd] with ξ hcξ
    have hlin : HasDerivAt (fun y : ℝ ↦ (κ : ℂ) * (y : ℂ)) (κ : ℂ) ξ := by
      have h := ((hasDerivAt_id ξ).const_mul κ).ofReal_comp
      simpa [Complex.ofReal_mul] using h
    refine ((Complex.hasDerivAt_tan hcξ).scomp ξ hlin).congr_deriv ?_
    rw [Complex.tan_eq_sin_div_cos, smul_eq_mul]
    have hsc := Complex.sin_sq_add_cos_sq ((κ : ℂ) * (ξ : ℂ))
    have h1 : Complex.sin ((κ : ℂ) * (ξ : ℂ)) ^ 2 =
        1 - Complex.cos ((κ : ℂ) * (ξ : ℂ)) ^ 2 := by linear_combination hsc
    field_simp [hcξ]; rw [h1]; ring
  refine ⟨htan.mono fun ξ ht ↦ (ht.const_mul (Complex.I * (A : ℂ))).congr_deriv
    (by dsimp [ν₁]; ring), ?_⟩
  exact (((htan.self_of_nhds.fun_pow 2).const_add 1).const_mul
    (Complex.I * (A : ℂ) * (κ : ℂ))).congr_deriv (by dsimp [ν₂]; ring)

/-- Erratum (Eq. 30, `line 176`): for `α = -2, β = 2`, neither `f(ξ) = tanh(ξ / 6^(1/4))`
yields a generalized mKdV travelling wave for any speed `c : ℝ`, nor does
`g(ξ) = i tan(ξ / 6^(1/6))` satisfy the reduced Duffing ODE `g'' - (c / 2) g - (1 / 3) g^3 = 0`
at `c = ±√(8 / 3)`. -/
theorem erratum_genMkdv_eq30_kink_counterexample :
    let f : ℝ → ℝ := fun ξ ↦ Real.tanh (ξ / (6 : ℝ) ^ (1 / 4 : ℝ))
    let g : ℝ → ℂ := fun ξ ↦
      Complex.I * Complex.tan ((ξ : ℂ) / (((6 : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ))
    (∀ c : ℝ, ¬ IsGenMKdVSolution (-2) 2 (travellingWave f c)) ∧
      (∀ c : ℝ, c ^ 2 = 8 / 3 →
        let ξ₀ : ℝ := (6 : ℝ) ^ (1 / 6 : ℝ) * (Real.pi / 4)
        deriv (deriv g) ξ₀ - ((c / 2 : ℝ) : ℂ) * g ξ₀ - ((1 / 3 : ℝ) : ℂ) * g ξ₀ ^ 3 ≠ 0) := by
  intro f g
  constructor
  · intro c hsol
    set r : ℝ := (6 : ℝ) ^ (1 / 4 : ℝ)
    set κ : ℝ := r⁻¹
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hf_eq : f = fun ξ ↦ Real.tanh (κ * ξ) := funext fun ξ ↦ by simp [f, κ, r, div_eq_inv_mul]
    have hf_cd : ContDiff ℝ 3 f := by
      rw [hf_eq]; exact Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)
    rw [travellingWave_isGenMKdVSolution_iff hf_cd (-2) 2 c] at hsol
    have hd1 : ∀ ξ, deriv f ξ = κ * (1 - f ξ ^ 2) := fun ξ ↦ by
      rw [hf_eq]; exact (hasDerivAt_real_tanh_scaled κ ξ).deriv
    have hd2 : ∀ ξ, deriv (deriv f) ξ = -2 * κ ^ 2 * f ξ * (1 - f ξ ^ 2) := fun ξ ↦ by
      rw [show deriv f = fun y ↦ κ * (1 - f y ^ 2) from funext hd1]
      have hfd := ((hf_cd.differentiable (by norm_num)).differentiableAt (x := ξ)).hasDerivAt
      rw [(((hasDerivAt_const ξ 1).fun_sub (hfd.fun_pow 2)).const_mul κ).deriv, hd1 ξ]; ring
    have hd3 : ∀ ξ, deriv (deriv (deriv f)) ξ =
        (-2 * κ ^ 2 + 6 * κ ^ 2 * f ξ ^ 2) * deriv f ξ := fun ξ ↦ by
      rw [show deriv (deriv f) = fun y ↦ -2 * κ ^ 2 * f y + 2 * κ ^ 2 * f y ^ 3 from
        funext fun y ↦ by rw [hd2 y]; ring]
      have hfd := ((hf_cd.differentiable (by norm_num)).differentiableAt (x := ξ)).hasDerivAt
      rw [((hfd.const_mul (-2 * κ ^ 2)).fun_add ((hfd.fun_pow 3).const_mul (2 * κ ^ 2))).deriv]
      ring
    have hcoeff : ∀ ξ, -c - 4 * κ ^ 2 + (12 * κ ^ 2 - 2) * f ξ ^ 2 = 0 := fun ξ ↦ by
      have hmul : (-c - 4 * κ ^ 2 + (12 * κ ^ 2 - 2) * f ξ ^ 2) * deriv f ξ = 0 := by
        linarith [hsol ξ, hd3 ξ]
      have hd_pos : 0 < deriv f ξ := by
        rw [hd1 ξ, hf_eq, Real.one_sub_tanh_sq]
        exact mul_pos (inv_pos.mpr hr_pos) (by positivity)
      exact (mul_eq_zero.mp hmul).resolve_right hd_pos.ne'
    have h0 := hcoeff 0
    have h1 := hcoeff (r * Real.artanh (1 / 2))
    rw [show f 0 = 0 by simp [f]] at h0
    rw [show f (r * Real.artanh (1 / 2)) = 1 / 2 by
      dsimp [f]; rw [mul_div_cancel_left₀ _ hr_pos.ne']
      exact Real.tanh_artanh (by constructor <;> norm_num)] at h1
    have hκ_sq : κ ^ 2 = 1 / 6 := by linarith
    have hpow4 : (κ ^ 2) ^ 2 = 1 / 6 := by
      dsimp [κ, r]
      rw [inv_pow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [hκ_sq] at hpow4; norm_num at hpow4
  · intro c hc2 ξ₀ hode
    set s : ℝ := (6 : ℝ) ^ (1 / 6 : ℝ)
    set μ : ℝ := s⁻¹
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
    have harg : μ * ξ₀ = Real.pi / 4 := by
      dsimp [ξ₀, μ, s]; field_simp [hs_pos.ne']
    have harg_c : (μ : ℂ) * (ξ₀ : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, harg]
    have hg_eq : g = fun ξ : ℝ ↦ Complex.I * (1 : ℝ) * Complex.tan ((μ : ℂ) * (ξ : ℂ)) :=
      funext fun ξ ↦ by
        dsimp [g, μ, s]
        rw [Complex.ofReal_inv, ← div_eq_inv_mul]
        simp
    obtain ⟨ht1, ht2⟩ := hasDerivAt_complex_tan_scaled (A := 1)
      (by rw [harg, Real.cos_pi_div_four]; positivity : Real.cos (μ * ξ₀) ≠ 0)
    have htan_pi4 : Complex.tan ((Real.pi / 4 : ℝ) : ℂ) = 1 :=
      Complex.ext (by rw [Complex.tan_ofReal_re, Real.tan_pi_div_four, Complex.one_re])
        (by rw [Complex.tan_ofReal_im, Complex.one_im])
    have hgd2 : deriv (deriv g) ξ₀ = Complex.I * ((4 * μ ^ 2 : ℝ) : ℂ) := by
      have hfn : deriv g =ᶠ[𝓝 ξ₀] _ := ht1.mono fun ξ h ↦ by rw [hg_eq, h.deriv]
      rw [(ht2.congr_of_eventuallyEq hfn).deriv, harg_c, htan_pi4]
      push_cast; ring
    have hg0 : g ξ₀ = Complex.I := by
      rw [hg_eq]
      dsimp only
      rw [harg_c, htan_pi4]
      simp
    rw [hgd2, hg0] at hode
    have hreal0 : 4 * μ ^ 2 - c / 2 + 1 / 3 = 0 := by
      have hi3 : Complex.I ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
      have hz : Complex.I * ((4 * μ ^ 2 - c / 2 + 1 / 3 : ℝ) : ℂ) = 0 := by
        convert hode using 1; push_cast; rw [hi3]; ring
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
    have hs2_lt : s ^ 2 < 2 := by
      have hr : (6 : ℝ) ^ (1 / 3 : ℝ) < ((2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
      have hs2_eq : s ^ 2 = (6 : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
      norm_num at hr; linarith
    have hμ2_gt : 1 / 2 < μ ^ 2 := by
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      dsimp [μ]; rw [inv_pow, ← one_div]
      exact (one_div_lt_one_div (by norm_num) hs2_pos).mpr hs2_lt
    have hc_lt : c / 2 < 1 := by nlinarith [show (c / 2) ^ 2 < 1 by linarith]
    linarith

private lemma nlsModulatedTravellingWaveC_not_isNLSSolution_at {ν : ℝ → ℂ}
    {lam c η ξ₀ : ℝ} {ν₁ : ℝ → ℂ} {ν₂ : ℂ}
    (hν₁ : ∀ᶠ ξ in 𝓝 ξ₀, HasDerivAt ν (ν₁ ξ) ξ) (hν₂ : HasDerivAt ν₁ ν₂ ξ₀)
    (hne : ν₂ - ((η + c ^ 2 / 4 : ℝ) : ℂ) * ν ξ₀ +
      (lam : ℂ) * ((‖ν ξ₀‖ ^ 2 : ℝ) : ℂ) * ν ξ₀ ≠ 0) :
    ¬ IsNLSSolution lam (nlsModulatedTravellingWaveC c η ν) := by
  intro hsol
  have hpde := (isNLSSolution_iff.mp hsol).2.2 ξ₀ 0
  set θ : ℝ → ℝ → ℝ := fun y s ↦ c * y / 2 + η * s
  set E : ℝ → ℝ → ℂ := fun y s ↦ Complex.exp (Complex.I * ((θ y s : ℝ) : ℂ))
  have hEt : HasDerivAt (fun s ↦ E ξ₀ s) (E ξ₀ 0 * (Complex.I * (η : ℂ))) 0 := by
    have hr : HasDerivAt (fun s : ℝ ↦ θ ξ₀ s) η 0 := by
      simpa [θ] using ((hasDerivAt_id (0 : ℝ)).const_mul η).const_add (c * ξ₀ / 2)
    simpa [E] using (hr.ofReal_comp.const_mul Complex.I).cexp
  have hνt : HasDerivAt (fun s ↦ ν (ξ₀ - c * s)) ((-c : ℂ) * ν₁ ξ₀) 0 := by
    have hlin : HasDerivAt (fun s ↦ ξ₀ - c * s) (-c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub ξ₀
    have h0 : HasDerivAt ν (ν₁ (ξ₀ - c * 0)) (ξ₀ - c * 0) := by
      simpa using hν₁.self_of_nhds
    exact (h0.scomp 0 hlin).congr_deriv (by simp [Complex.real_smul])
  have hut : cpartialT (nlsModulatedTravellingWaveC c η ν) ξ₀ 0 =
      E ξ₀ 0 * (Complex.I * (η : ℂ) * ν ξ₀ + (-c : ℂ) * ν₁ ξ₀) := by
    have hfun : (fun s ↦ nlsModulatedTravellingWaveC c η ν ξ₀ s) =
        fun s ↦ E ξ₀ s * ν (ξ₀ - c * s) :=
      funext fun s ↦ nlsModulatedTravellingWaveC_apply c η ν ξ₀ s
    rw [cpartialT_apply, hfun, (hEt.fun_mul hνt).deriv]; simp only [mul_zero, sub_zero]; ring
  have hEx : ∀ y, HasDerivAt (fun z ↦ E z 0) (E y 0 * (Complex.I * ((c / 2 : ℝ) : ℂ))) y :=
    fun y ↦ by
      have hr : HasDerivAt (fun z : ℝ ↦ θ z 0) (c / 2) y := by
        simpa [θ] using (((hasDerivAt_id y).const_mul c).div_const 2).add_const (η * 0)
      simpa [E] using (hr.ofReal_comp.const_mul Complex.I).cexp
  have hux_nhd : (fun y ↦ cpartialX (nlsModulatedTravellingWaveC c η ν) y 0) =ᶠ[𝓝 ξ₀]
      fun y ↦ E y 0 * (Complex.I * ((c / 2 : ℝ) : ℂ) * ν y + ν₁ y) := by
    filter_upwards [hν₁] with y hy
    have hfun : (fun z ↦ nlsModulatedTravellingWaveC c η ν z 0) = fun z ↦ E z 0 * ν z :=
      funext fun z ↦ by
        rw [nlsModulatedTravellingWaveC_apply]; simp only [E, θ, mul_zero, sub_zero]
    rw [cpartialX_apply, hfun, ((hEx y).fun_mul hy).deriv]; ring
  have huxx : cpartialX2 (nlsModulatedTravellingWaveC c η ν) ξ₀ 0 =
      E ξ₀ 0 * (Complex.I * ((c / 2 : ℝ) : ℂ)) *
        (Complex.I * ((c / 2 : ℝ) : ℂ) * ν ξ₀ + ν₁ ξ₀) +
      E ξ₀ 0 * (Complex.I * ((c / 2 : ℝ) : ℂ) * ν₁ ξ₀ + ν₂) := by
    rw [cpartialX2_apply]
    exact ((hEx ξ₀).fun_mul (((hν₁.self_of_nhds).const_mul _).fun_add hν₂)).congr_of_eventuallyEq
      hux_nhd |>.deriv
  have hnorm : (‖nlsModulatedTravellingWaveC c η ν ξ₀ 0‖ ^ 2 : ℝ) = ‖ν ξ₀‖ ^ 2 := by
    rw [nlsModulatedTravellingWaveC_apply]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_zero, sub_zero]
  rw [hut, huxx, hnorm] at hpde
  have hfac : E ξ₀ 0 * (ν₂ - ((η + c ^ 2 / 4 : ℝ) : ℂ) * ν ξ₀ +
      (lam : ℂ) * ((‖ν ξ₀‖ ^ 2 : ℝ) : ℂ) * ν ξ₀) = 0 := by
    have hE : nlsModulatedTravellingWaveC c η ν ξ₀ 0 = E ξ₀ 0 * ν ξ₀ := by
      rw [nlsModulatedTravellingWaveC_apply]; simp [E, θ]
    rw [← hpde, hE]; push_cast
    linear_combination -(E ξ₀ 0 * ((η : ℂ) + (c : ℂ) ^ 2 / 4) * ν ξ₀ * Complex.I_sq)
  exact hne ((mul_eq_zero.mp hfac).resolve_left (Complex.exp_ne_zero _))

private lemma cpow_ofReal_neg_half {r : ℝ} (hr : 0 < r) :
    ((-r : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Complex.I * (Real.sqrt r : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos (neg_nonpos.mpr hr.le), Complex.ofReal_neg, neg_neg]
  have h1 : (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le, Real.sqrt_eq_rpow]
  have h2 : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show Real.pi * Complex.I * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [h1, h2, mul_comm]

private lemma eq33_real_residual_neg {ω μMinus s₀ c₀ d₀ coeff : ℝ}
    (hω : ω < 3 / 2) (hs_pos : 0 < s₀) (hs_le : s₀ ≤ 1)
    (hc_nonneg : 0 ≤ c₀) (hd_nonneg : 0 ≤ d₀) (hd_le : d₀ ≤ 1) (hcs : c₀ < s₀)
    (hcoeff : coeff / μMinus < 3 / 10) :
    -(9 / 8) * s₀ + coeff / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) < 0 := by
  have hcd_le : c₀ * d₀ ≤ c₀ := mul_le_of_le_one_right hc_nonneg hd_le
  have h1 : ω / 4 * (c₀ * d₀) < 3 / 8 * s₀ := by
    have ha : ω / 4 * (c₀ * d₀) ≤ 3 / 8 * (c₀ * d₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc_nonneg hd_nonneg)
    have hb : 3 / 8 * (c₀ * d₀) < 3 / 8 * s₀ := by linarith
    linarith
  have hs3_le : s₀ ^ 3 ≤ s₀ := by
    have hs2 : s₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : coeff / μMinus * s₀ ^ 3 < 3 / 10 * s₀ := by
    rcases le_or_gt (coeff / μMinus) 0 with hc0 | hc0
    · have : coeff / μMinus * s₀ ^ 3 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc0 (pow_nonneg hs_pos.le 3)
      linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs3_le hc0.le)
        (mul_lt_mul_of_pos_right hcoeff hs_pos)
  linarith

/-- Errata (Eqs. 33, 36a, 36b, `lines 199, 212, 216`):
1. Eq. (36a) `ν₁(ξ) = i (2/λ)^(1/4) tanh((λ/2)^(1/4) ξ)` fails `IsNLSSolution lam` for all
   `lam > 0, c, η`.
2. Eq. (36b) `ν₂(ξ) = (2/λ)^(1/4) tanh(i (λ/2)^(1/4) ξ)` fails `IsNLSSolution lam` for all
   `lam > 0, c, η`.
3. At `c = 0, η = -3/2, lam = 1/2`, both literal Eq. (33) (`νLit`, with `ξ` inside `√`) against
   `|ν|^2 ν` and `ν^3` AND brace-corrected Eq. (33) (`νOut`, with `ξ` outside `√`) against
   `IsNLSSolution lam` fail at `ξ = 1`. -/
theorem erratum_nls_eq33_and_eq36_counterexample :
    (∀ {lam : ℝ}, 0 < lam → ∀ c η : ℝ,
      ¬ IsNLSSolution lam (nlsModulatedTravellingWaveC c η (fun ξ ↦
        Complex.I * ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
          Complex.tanh (((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))))) ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ c η : ℝ,
      ¬ IsNLSSolution lam (nlsModulatedTravellingWaveC c η (fun ξ ↦
        ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
          Complex.tanh (Complex.I * ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))))) ∧
    (let c : ℝ := 0
     let η : ℝ := -(3 / 2)
     let lam : ℝ := 1 / 2
     let μPlus : ℝ := c ^ 2 + 4 * η + Real.sqrt ((c ^ 2 + 4 * η) ^ 2 - 32 * lam)
     let μMinus : ℝ := c ^ 2 + 4 * η - Real.sqrt ((c ^ 2 + 4 * η) ^ 2 - 32 * lam)
     let νLit : ℝ → ℂ := fun ξ ↦
       2 * ((2 / μMinus : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
         ((TauCeti.Real.jacobiSnExt (Real.sqrt (μPlus / μMinus))
           (-2 * Real.sqrt (lam / (-μPlus) * ξ)) : ℝ) : ℂ)
     let νOut : ℝ → ℂ := fun ξ ↦
       2 * ((2 / μMinus : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
         ((TauCeti.Real.jacobiSnExt (Real.sqrt (μPlus / μMinus))
           (-2 * Real.sqrt (lam / (-μPlus)) * ξ) : ℝ) : ℂ)
     deriv (deriv νLit) 1 - ((η + c ^ 2 / 4 : ℝ) : ℂ) * νLit 1 +
         (lam : ℂ) * ((‖νLit 1‖ ^ 2 : ℝ) : ℂ) * νLit 1 ≠ 0 ∧
       deriv (deriv νLit) 1 - ((η + c ^ 2 / 4 : ℝ) : ℂ) * νLit 1 +
         (lam : ℂ) * νLit 1 ^ 3 ≠ 0 ∧
       deriv (deriv νOut) 1 - ((η + c ^ 2 / 4 : ℝ) : ℂ) * νOut 1 +
         (lam : ℂ) * ((‖νOut 1‖ ^ 2 : ℝ) : ℂ) * νOut 1 ≠ 0 ∧
       ¬ IsNLSSolution lam (nlsModulatedTravellingWaveC c η νOut)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam c η hsol
    set A : ℝ := (2 / lam) ^ (1 / 4 : ℝ)
    set κ : ℝ := (lam / 2) ^ (1 / 4 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos (by norm_num) hlam) _
    have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (div_pos hlam (by norm_num)) _
    have hA_c : ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) = (A : ℂ) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_pos (by norm_num) hlam).le]
    have hκ_c : ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) = (κ : ℂ) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_pos hlam (by norm_num)).le]
    set ν₁ : ℝ → ℂ := fun ξ ↦ Complex.I * (A : ℂ) * ((Real.tanh (κ * ξ) : ℝ) : ℂ)
    have hν₁_eq : (fun ξ : ℝ ↦
        Complex.I * ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
          Complex.tanh (((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))) = ν₁ := by
      funext ξ; rw [hA_c, hκ_c, ← Complex.ofReal_mul]
      dsimp [ν₁]
      congr 2
      exact Complex.ext (by rw [Complex.tanh_ofReal_re, Complex.ofReal_re])
        (by rw [Complex.tanh_ofReal_im, Complex.ofReal_im])
    have hr : ContDiff ℝ 2 (fun ξ : ℝ ↦ Real.tanh (κ * ξ)) :=
      Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)
    have hν₁_cd : ContDiff ℝ 2 ν₁ :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hr)
    rw [hν₁_eq, isNLSSolution_modulatedTravellingWaveC_iff hν₁_cd lam c η] at hsol
    have hd2 : ∀ ξ : ℝ, deriv (deriv ν₁) ξ = Complex.I * (A : ℂ) *
        ((κ ^ 2 * (-2 * Real.tanh (κ * ξ) + 2 * Real.tanh (κ * ξ) ^ 3) : ℝ) : ℂ) := fun ξ ↦ by
      have hd1 : deriv ν₁ = fun y ↦
          Complex.I * (A : ℂ) * ((κ * (1 - Real.tanh (κ * y) ^ 2) : ℝ) : ℂ) := funext fun y ↦ by
        have h := ((hasDerivAt_real_tanh_scaled κ y).ofReal_comp).const_mul (Complex.I * (A : ℂ))
        change deriv (fun z ↦ Complex.I * (A : ℂ) * ((Real.tanh (κ * z) : ℝ) : ℂ)) y = _
        exact h.deriv
      rw [hd1]
      have ht := hasDerivAt_real_tanh_scaled κ ξ
      have hsub := (((hasDerivAt_const ξ 1).fun_sub (ht.fun_pow 2)).const_mul κ).ofReal_comp
      rw [(hsub.const_mul (Complex.I * (A : ℂ))).deriv]; push_cast; ring
    have hcoeff : ∀ ξ : ℝ, (-2 * κ ^ 2 - (η + c ^ 2 / 4)) * Real.tanh (κ * ξ) +
        (2 * κ ^ 2 + lam * A ^ 2) * Real.tanh (κ * ξ) ^ 3 = 0 := fun ξ ↦ by
      have hξ := hsol ξ
      have hnorm : ‖ν₁ ξ‖ ^ 2 = A ^ 2 * Real.tanh (κ * ξ) ^ 2 := by
        dsimp [ν₁]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
      rw [hd2 ξ, hnorm] at hξ
      have hfac : Complex.I * (A : ℂ) * ((((-2 * κ ^ 2 - (η + c ^ 2 / 4)) * Real.tanh (κ * ξ) +
          (2 * κ ^ 2 + lam * A ^ 2) * Real.tanh (κ * ξ) ^ 3 : ℝ) : ℂ)) = 0 := by
        convert hξ using 1; dsimp [ν₁]; push_cast; ring
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne')))
    have h1 := hcoeff (Real.artanh (1 / 2) / κ)
    have h2 := hcoeff (Real.artanh (1 / 3) / κ)
    rw [mul_div_cancel₀ _ hκ_pos.ne', Real.tanh_artanh (by constructor <;> norm_num)] at h1
    rw [mul_div_cancel₀ _ hκ_pos.ne', Real.tanh_artanh (by constructor <;> norm_num)] at h2
    have hpos : 0 < 2 * κ ^ 2 + lam * A ^ 2 := by positivity
    linarith
  · intro lam hlam c η hsol
    set A : ℝ := (2 / lam) ^ (1 / 4 : ℝ)
    set κ : ℝ := (lam / 2) ^ (1 / 4 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos (by norm_num) hlam) _
    have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (div_pos hlam (by norm_num)) _
    have hA_c : ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) = (A : ℂ) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_pos (by norm_num) hlam).le]
    have hκ_c : ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) = (κ : ℂ) := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_pos hlam (by norm_num)).le]
    set ν₂ : ℝ → ℂ := fun ξ ↦
      ((2 / lam : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.tanh (Complex.I * ((lam / 2 : ℝ) : ℂ) ^ (1 / 4 : ℂ) * (ξ : ℂ))
    have hν₂_eq : ν₂ = fun ξ : ℝ ↦ Complex.I * (A : ℂ) * Complex.tan ((κ : ℂ) * (ξ : ℂ)) := by
      ext ξ; dsimp [ν₂]
      rw [hA_c, hκ_c, Complex.tanh_eq_sinh_div_cosh, Complex.tan_eq_sin_div_cos,
        show Complex.I * (κ : ℂ) * (ξ : ℂ) = ((κ : ℂ) * (ξ : ℂ)) * Complex.I by ring,
        Complex.sinh_mul_I, Complex.cosh_mul_I]; ring
    rw [hν₂_eq] at hsol
    have hpt : ∀ θ : ℝ, Real.cos θ ≠ 0 →
        (2 * κ ^ 2 - (η + c ^ 2 / 4)) * Real.tan θ +
          (2 * κ ^ 2 + lam * A ^ 2) * Real.tan θ ^ 3 = 0 := fun θ hcos ↦ by
      set ξ₀ := θ / κ
      have harg : (κ : ℂ) * (ξ₀ : ℂ) = (θ : ℂ) := by
        dsimp [ξ₀]; push_cast; field_simp [hκ_pos.ne']
      obtain ⟨hν_d, hν₁'_d⟩ := hasDerivAt_complex_tan_scaled (A := A) (κ := κ) (ξ₀ := ξ₀)
        (by rw [mul_div_cancel₀ _ hκ_pos.ne']; exact hcos)
      by_contra hne_r
      refine nlsModulatedTravellingWaveC_not_isNLSSolution_at hν_d hν₁'_d (fun hz ↦ ?_) hsol
      have htan_eq : Complex.tan ((κ : ℂ) * (ξ₀ : ℂ)) = ((Real.tan θ : ℝ) : ℂ) := by
        rw [harg]; exact Complex.ext (Complex.tan_ofReal_re θ) (Complex.tan_ofReal_im θ)
      have hnorm : ‖Complex.I * (A : ℂ) * Complex.tan ((κ : ℂ) * (ξ₀ : ℂ))‖ ^ 2 =
          A ^ 2 * Real.tan θ ^ 2 := by
        rw [htan_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
      rw [hnorm, htan_eq] at hz
      have hfac : Complex.I * (A : ℂ) * ((((2 * κ ^ 2 - (η + c ^ 2 / 4)) * Real.tan θ +
          (2 * κ ^ 2 + lam * A ^ 2) * Real.tan θ ^ 3 : ℝ) : ℂ)) = 0 := by
        convert hz using 1; push_cast; ring
      exact hne_r (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'))))
    have hp4 := hpt (Real.pi / 4) (by rw [Real.cos_pi_div_four]; positivity)
    have hp6 := hpt (Real.pi / 6) (by rw [Real.cos_pi_div_six]; positivity)
    rw [Real.tan_pi_div_four] at hp4; rw [Real.tan_pi_div_six] at hp6
    have hp6' : (2 * κ ^ 2 - (η + c ^ 2 / 4)) + (2 * κ ^ 2 + lam * A ^ 2) * (1 / 3) = 0 := by
      have hmul : (1 / Real.sqrt 3) *
          ((2 * κ ^ 2 - (η + c ^ 2 / 4)) + (2 * κ ^ 2 + lam * A ^ 2) * (1 / 3)) = 0 := by
        have h3 : (1 / Real.sqrt 3) ^ 3 = (1 / Real.sqrt 3) * (1 / 3) := by
          rw [show (1 / Real.sqrt 3) ^ 3 = (1 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ 2 by ring,
            div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [h3] at hp6
        linear_combination hp6
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    have hpos : 0 < 2 * κ ^ 2 + lam * A ^ 2 := by positivity
    linarith
  · intro c η lam μPlus μMinus νLit νOut
    have hrad : (c ^ 2 + 4 * η) ^ 2 - 32 * lam = 20 := by dsimp [c, η, lam]; norm_num
    have hμp : μPlus = -6 + Real.sqrt 20 := by dsimp [μPlus]; rw [hrad]; dsimp [c, η]; norm_num
    have hμm : μMinus = -6 - Real.sqrt 20 := by dsimp [μMinus]; rw [hrad]; dsimp [c, η]; norm_num
    have hs20_lt : Real.sqrt 20 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs20_gt : 4 < Real.sqrt 20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hμp_neg : μPlus < 0 := by linarith
    have hμm_neg : μMinus < 0 := by linarith
    have hμ_prod : μPlus * μMinus = 16 := by
      rw [hμp, hμm,
        show (-6 + Real.sqrt 20) * (-6 - Real.sqrt 20) = 36 - Real.sqrt 20 ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hμ_sum : μPlus + μMinus = -12 := by rw [hμp, hμm]; ring
    set k : ℝ := Real.sqrt (μPlus / μMinus)
    set ω : ℝ := 2 * Real.sqrt (lam / (-μPlus))
    set A : ℝ := 2 * Real.sqrt (2 / (-μMinus))
    have hk_sq : k ^ 2 = μPlus / μMinus :=
      Real.sq_sqrt (div_nonneg_of_nonpos hμp_neg.le hμm_neg.le)
    have hk_lt : k ^ 2 < 1 := by rw [hk_sq, div_lt_one_of_neg hμm_neg]; linarith
    have hω_sq : ω ^ 2 = -2 / μPlus := by
      dsimp [ω, lam]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (neg_nonneg.mpr hμp_neg.le)), div_neg]
      ring
    have hω_pos : 0 < ω :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by norm_num) (neg_pos.mpr hμp_neg)))
    have hω_lt : ω < 3 / 2 := by
      have hsq : ω ^ 2 < (3 / 2) ^ 2 := by
        rw [hω_sq, show -2 / μPlus = 2 / (-μPlus) by ring, div_lt_iff₀ (neg_pos.mpr hμp_neg)]
        linarith
      nlinarith
    have hA_pos : 0 < A :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by norm_num) (neg_pos.mpr hμm_neg)))
    have hA_sq : A ^ 2 = -8 / μMinus := by
      dsimp [A]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (neg_nonneg.mpr hμm_neg.le)), div_neg]
      ring
    have hcp : 2 * ((2 / μMinus : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Complex.I * (A : ℂ) := by
      rw [show (2 / μMinus : ℝ) = -(-(2 / μMinus)) by ring,
        cpow_ofReal_neg_half (neg_pos.mpr (div_neg_of_pos_of_neg (by norm_num) hμm_neg)),
        show -(2 / μMinus) = 2 / (-μMinus) by ring]
      dsimp [A]; push_cast; ring
    have hνLit_eq : ∀ ξ : ℝ, νLit ξ =
        Complex.I * (A : ℂ) * ((TauCeti.Real.jacobiSnExt k (-ω * Real.sqrt ξ) : ℝ) : ℂ) :=
      fun ξ ↦ by
        dsimp [νLit]
        have harg : -2 * Real.sqrt (lam / (-μPlus) * ξ) = -ω * Real.sqrt ξ := by
          dsimp [ω]
          rw [Real.sqrt_mul (div_nonneg (by norm_num) (neg_nonneg.mpr hμp_neg.le))]
          ring
        rw [hcp, harg]
    have hνOut_eq : ∀ ξ : ℝ, νOut ξ =
        Complex.I * (A : ℂ) * ((TauCeti.Real.jacobiSnExt k (-ω * ξ) : ℝ) : ℂ) :=
      fun ξ ↦ by
        dsimp [νOut]
        have harg : -2 * Real.sqrt (lam / (-μPlus)) * ξ = -ω * ξ := by
          dsimp [ω]; ring
        rw [hcp, harg]
    let sn : ℝ → ℝ := TauCeti.Real.jacobiSnExt k
    let cn : ℝ → ℝ := TauCeti.Real.jacobiCnExt k
    let dn : ℝ → ℝ := TauCeti.Real.jacobiDnExt k
    let sn' : ℝ → ℝ := fun u ↦ cn u * dn u
    let sn'' : ℝ → ℝ := fun u ↦ -(1 + k ^ 2) * sn u + 2 * k ^ 2 * sn u ^ 3
    have hsn'' : ∀ u : ℝ, HasDerivAt sn' (sn'' u) u := fun u ↦ by
      refine ((TauCeti.Real.hasDerivAt_jacobiCnExt k u).mul
        (TauCeti.Real.hasDerivAt_jacobiDnExt k u)).congr_deriv ?_
      have hs1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k u
      have hs2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u
      dsimp [sn'', sn, cn, dn]
      linear_combination
        -TauCeti.Real.jacobiSnExt k u * hs2 - k ^ 2 * TauCeti.Real.jacobiSnExt k u * hs1
    have hsqrt_d : ∀ᶠ ξ in 𝓝 (1 : ℝ),
        HasDerivAt (fun y : ℝ ↦ -ω * Real.sqrt y) (-ω / (2 * Real.sqrt ξ)) ξ := by
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with ξ hξ
      exact ((Real.hasDerivAt_sqrt hξ.ne').const_mul (-ω)).congr_deriv (by ring)
    let g₁ : ℝ → ℝ := fun ξ ↦ sn' (-ω * Real.sqrt ξ) * (-ω / (2 * Real.sqrt ξ))
    have hg_d : ∀ᶠ ξ in 𝓝 (1 : ℝ), HasDerivAt (fun y ↦ sn (-ω * Real.sqrt y)) (g₁ ξ) ξ :=
      hsqrt_d.mono fun ξ hs ↦ by
        refine ((TauCeti.Real.hasDerivAt_jacobiSnExt k (-ω * Real.sqrt ξ)).scomp ξ
          hs).congr_deriv ?_
        dsimp [g₁, sn', cn, dn]
        ring
    have hg₁_d : HasDerivAt g₁ (sn'' (-ω) * (ω ^ 2 / 4) + sn' (-ω) * (ω / 4)) 1 := by
      have hsn'_d : HasDerivAt (fun ξ : ℝ ↦ sn' (-ω * Real.sqrt ξ))
          (sn'' (-ω) * (-ω / 2)) 1 := by
        refine ((hsn'' (-ω * Real.sqrt 1)).scomp 1 hsqrt_d.self_of_nhds).congr_deriv ?_
        simp only [Real.sqrt_one, mul_one, smul_eq_mul]
        ring
      have hfac_d : HasDerivAt (fun ξ : ℝ ↦ -ω / (2 * Real.sqrt ξ)) (ω / 4) 1 := by
        have hr :=
          (((Real.hasDerivAt_sqrt one_ne_zero).const_mul 2).inv (by positivity)).const_mul (-ω)
        simpa [div_eq_mul_inv] using hr.congr_deriv (by rw [Real.sqrt_one]; ring)
      exact (hsn'_d.mul hfac_d).congr_deriv (by rw [Real.sqrt_one]; ring)
    have hν2 : deriv (deriv νLit) 1 =
        Complex.I * (A : ℂ) * (((sn'' (-ω) * (ω ^ 2 / 4) + sn' (-ω) * (ω / 4) : ℝ) : ℂ)) := by
      have hν1 : ∀ᶠ ξ in 𝓝 (1 : ℝ), deriv νLit ξ = Complex.I * (A : ℂ) * ((g₁ ξ : ℝ) : ℂ) :=
        hg_d.mono fun ξ hg ↦ by
          have hfn : νLit = fun y ↦ Complex.I * (A : ℂ) * ((sn (-ω * Real.sqrt y) : ℝ) : ℂ) :=
            funext hνLit_eq
          have hd : HasDerivAt νLit (Complex.I * (A : ℂ) * ((g₁ ξ : ℝ) : ℂ)) ξ := by
            rw [hfn]
            exact (hg.ofReal_comp.const_mul (Complex.I * (A : ℂ)))
          exact hd.deriv
      have hd2 :=
        ((hg₁_d.ofReal_comp).const_mul (Complex.I * (A : ℂ))).congr_of_eventuallyEq hν1
      exact hd2.deriv
    have hφ_bounds : Real.pi / 4 < TauCeti.Real.jacobiAm k ω ∧
        TauCeti.Real.jacobiAm k ω < Real.pi / 2 := by
      have hdiff : DifferentiableOn ℝ (TauCeti.Real.jacobiAm k) (Set.Icc 0 ω) := fun t _ ↦
        (TauCeti.Real.hasDerivAt_jacobiAm hk_lt t).differentiableAt.differentiableWithinAt
      obtain ⟨t₀, _, ht₀⟩ := exists_hasDerivAt_eq_slope (TauCeti.Real.jacobiAm k)
        (TauCeti.Real.jacobiDn k) hω_pos hdiff.continuousOn
        (fun t _ ↦ TauCeti.Real.hasDerivAt_jacobiAm hk_lt t)
      rw [TauCeti.Real.jacobiAm_zero, sub_zero, sub_zero, eq_div_iff hω_pos.ne'] at ht₀
      have hdn_sq : 1 - k ^ 2 ≤ TauCeti.Real.jacobiDn k t₀ ^ 2 := by
        rw [TauCeti.Real.jacobiDn_sq hk_lt.le t₀]
        have hsn2 : TauCeti.Real.jacobiSn k t₀ ^ 2 ≤ 1 := by
          rw [TauCeti.Real.jacobiSn_def]; exact Real.sin_sq_le_one _
        nlinarith [sq_nonneg k]
      have hprod_gt : 1 < (1 - k ^ 2) * ω ^ 2 := by
        have h1k : 1 - k ^ 2 = (-2 * Real.sqrt 20) / μMinus := by
          rw [hk_sq]; field_simp [hμm_neg.ne]; rw [hμm, hμp]; ring
        rw [h1k, hω_sq, show (-2 * Real.sqrt 20 / μMinus) * (-2 / μPlus) =
          4 * Real.sqrt 20 / (μPlus * μMinus) by ring, hμ_prod]
        linarith
      have hdnω_gt : 1 < TauCeti.Real.jacobiDn k t₀ * ω := by
        have hpos_dn : 0 ≤ TauCeti.Real.jacobiDn k t₀ := TauCeti.Real.jacobiDn_nonneg k t₀
        have hsq : 1 < (TauCeti.Real.jacobiDn k t₀ * ω) ^ 2 := by
          rw [mul_pow]
          exact lt_of_lt_of_le hprod_gt (mul_le_mul_of_nonneg_right hdn_sq (sq_nonneg ω))
        nlinarith [mul_nonneg hpos_dn hω_pos.le]
      have hdn_le : TauCeti.Real.jacobiDn k t₀ ≤ 1 := TauCeti.Real.jacobiDn_le_one k t₀
      have hdnω_le : TauCeti.Real.jacobiDn k t₀ * ω ≤ ω := by
        calc
          TauCeti.Real.jacobiDn k t₀ * ω ≤ 1 * ω := mul_le_mul_of_nonneg_right hdn_le hω_pos.le
          _ = ω := one_mul ω
      exact ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩
    set s₀ := TauCeti.Real.jacobiSn k ω
    set c₀ := TauCeti.Real.jacobiCn k ω
    set d₀ := TauCeti.Real.jacobiDn k ω
    have hsn_val : sn (-ω) = -s₀ := by
      dsimp [sn]; rw [TauCeti.Real.jacobiSnExt_neg, TauCeti.Real.jacobiSnExt_of_sq_lt_one hk_lt]
    have hcn_val : cn (-ω) = c₀ := by
      dsimp [cn]; rw [TauCeti.Real.jacobiCnExt_neg, TauCeti.Real.jacobiCnExt_of_sq_lt_one hk_lt]
    have hdn_val : dn (-ω) = d₀ := by
      dsimp [dn]; rw [TauCeti.Real.jacobiDnExt_neg, TauCeti.Real.jacobiDnExt_of_sq_lt_one hk_lt]
    have hs₀_pos : 0 < s₀ := by
      dsimp [s₀]; rw [TauCeti.Real.jacobiSn_def]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hs₀_le : s₀ ≤ 1 := by
      dsimp [s₀]; rw [TauCeti.Real.jacobiSn_def]; exact Real.sin_le_one _
    have hc₀_nonneg : 0 ≤ c₀ := by
      dsimp [c₀]; rw [TauCeti.Real.jacobiCn_def]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_bounds.2.le⟩
    have hc₀_lt_s₀ : c₀ < s₀ := by
      dsimp [s₀, c₀]; rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiCn_def]
      have h1 : Real.cos (TauCeti.Real.jacobiAm k ω) < Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ hφ_bounds.1
      have h2 : Real.sin (Real.pi / 4) < Real.sin (TauCeti.Real.jacobiAm k ω) :=
        Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hφ_bounds.1
      rw [Real.cos_pi_div_four] at h1; rw [Real.sin_pi_div_four] at h2; linarith
    have hcoeff_s : -(1 + k ^ 2) * (ω ^ 2 / 4) + 3 / 2 = 9 / 8 := by
      have h1k : 1 + k ^ 2 = -12 / μMinus := by
        rw [hk_sq]; field_simp [hμm_neg.ne]; linarith [hμ_sum]
      rw [h1k, hω_sq, show -(-12 / μMinus) * (-2 / μPlus / 4) + 3 / 2 = -6 / (μPlus * μMinus) +
        3 / 2 by ring, hμ_prod]; norm_num
    have hcs3 : 2 * k ^ 2 * (ω ^ 2 / 4) + lam * A ^ 2 = -5 / μMinus := by
      rw [hk_sq, hω_sq, hA_sq]; dsimp [lam]; field_simp [hμm_neg.ne, hμp_neg.ne]; ring
    have hcs3b : 2 * k ^ 2 * (ω ^ 2 / 4) - lam * A ^ 2 = 3 / μMinus := by
      rw [hk_sq, hω_sq, hA_sq]; dsimp [lam]; field_simp [hμm_neg.ne, hμp_neg.ne]; ring
    have hνLit_one : νLit 1 = Complex.I * (A : ℂ) * ((-s₀ : ℝ) : ℂ) := by
      rw [hνLit_eq, Real.sqrt_one, mul_one, ← hsn_val]
    have hnorm_one : ‖νLit 1‖ ^ 2 = A ^ 2 * s₀ ^ 2 := by
      rw [hνLit_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]; ring
    have hd₀_nonneg : 0 ≤ d₀ := TauCeti.Real.jacobiDn_nonneg k ω
    have hd₀_le : d₀ ≤ 1 := TauCeti.Real.jacobiDn_le_one k ω
    have hnz : Complex.I * (A : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne')
    have hsn_lin : ∀ coeff : ℝ, (-(1 + k ^ 2) * (-s₀) + 2 * k ^ 2 * (-s₀) ^ 3) * (ω ^ 2 / 4) +
        c₀ * d₀ * (ω / 4) - (η + c ^ 2 / 4) * (-s₀) - coeff * s₀ ^ 3 =
        -(9 / 8) * s₀ + (2 * k ^ 2 * (ω ^ 2 / 4) + coeff) * (-s₀ ^ 3) + ω / 4 * (c₀ * d₀) := by
      intro coeff
      have hc0 : η + c ^ 2 / 4 = -(3 / 2) := by dsimp [c, η]; norm_num
      rw [hc0]; linear_combination (-s₀) * hcoeff_s
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      rw [hν2, hnorm_one, hνLit_one] at hz
      have hfac : Complex.I * (A : ℂ) *
          (((-(9 / 8) * s₀ + 5 / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) : ℝ) : ℂ)) = 0 := by
        dsimp [sn'', sn'] at hz
        rw [hsn_val, hcn_val, hdn_val] at hz
        have hr : (-(1 + k ^ 2) * (-s₀) + 2 * k ^ 2 * (-s₀) ^ 3) * (ω ^ 2 / 4) +
            c₀ * d₀ * (ω / 4) - (η + c ^ 2 / 4) * (-s₀) + lam * (A ^ 2 * s₀ ^ 2) * (-s₀) =
            -(9 / 8) * s₀ + 5 / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) := by
          linear_combination hsn_lin (lam * A ^ 2) - s₀ ^ 3 * hcs3
        have h_c : ((-(1 + (k : ℂ) ^ 2) * -(s₀ : ℂ) + 2 * (k : ℂ) ^ 2 * (-(s₀ : ℂ)) ^ 3) *
              ((ω : ℂ) ^ 2 / 4) + (c₀ : ℂ) * (d₀ : ℂ) * ((ω : ℂ) / 4)) -
            (((η : ℂ) + (c : ℂ) ^ 2 / 4) * -(s₀ : ℂ)) +
            (lam : ℂ) * ((A : ℂ) ^ 2 * (s₀ : ℂ) ^ 2) * -(s₀ : ℂ) =
            (((-(9 / 8) * s₀ + 5 / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) : ℝ) : ℂ)) := by
          exact_mod_cast hr
        rw [← h_c]
        convert hz using 1
        push_cast
        ring
      have hr0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)
      have hcoeff5 : (5 : ℝ) / μMinus < 3 / 10 := by
        linarith [div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 5) hμm_neg]
      linarith [eq33_real_residual_neg hω_lt hs₀_pos hs₀_le hc₀_nonneg hd₀_nonneg hd₀_le
        hc₀_lt_s₀ hcoeff5]
    · intro hz
      rw [hν2, hνLit_one] at hz
      have hfac : Complex.I * (A : ℂ) *
          (((-(9 / 8) * s₀ + (-3) / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) : ℝ) : ℂ)) = 0 := by
        dsimp [sn'', sn'] at hz
        rw [hsn_val, hcn_val, hdn_val] at hz
        have hr : (-(1 + k ^ 2) * (-s₀) + 2 * k ^ 2 * (-s₀) ^ 3) * (ω ^ 2 / 4) +
            c₀ * d₀ * (ω / 4) - (η + c ^ 2 / 4) * (-s₀) - lam * (A ^ 2 * s₀ ^ 2) * (-s₀) =
            -(9 / 8) * s₀ + (-3) / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) := by
          linear_combination hsn_lin (-lam * A ^ 2) - s₀ ^ 3 * hcs3b
        have hi3 : Complex.I ^ 3 = -Complex.I := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
        have h_c : ((-(1 + (k : ℂ) ^ 2) * -(s₀ : ℂ) + 2 * (k : ℂ) ^ 2 * (-(s₀ : ℂ)) ^ 3) *
              ((ω : ℂ) ^ 2 / 4) + (c₀ : ℂ) * (d₀ : ℂ) * ((ω : ℂ) / 4)) -
            (((η : ℂ) + (c : ℂ) ^ 2 / 4) * -(s₀ : ℂ)) -
            (lam : ℂ) * ((A : ℂ) ^ 2 * (s₀ : ℂ) ^ 2) * -(s₀ : ℂ) =
            (((-(9 / 8) * s₀ + (-3) / μMinus * s₀ ^ 3 + ω / 4 * (c₀ * d₀) : ℝ) : ℂ)) := by
          exact_mod_cast hr
        rw [← h_c]
        convert hz using 1
        push_cast
        rw [mul_pow, mul_pow, hi3]
        ring
      have hr0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)
      have hneg10 : 10 < -μMinus := by rw [hμm]; linarith
      have hcoeff3 : (-3) / μMinus < 3 / 10 := by
        rw [show (-3) / μMinus = 3 / (-μMinus) by ring,
          div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith [eq33_real_residual_neg hω_lt hs₀_pos hs₀_le hc₀_nonneg hd₀_nonneg hd₀_le
        hc₀_lt_s₀ hcoeff3]
    · have hOut_ode :
          deriv (deriv νOut) 1 - ((η + c ^ 2 / 4 : ℝ) : ℂ) * νOut 1 +
            (lam : ℂ) * ((‖νOut 1‖ ^ 2 : ℝ) : ℂ) * νOut 1 ≠ 0 := by
        have hlin : ∀ ξ, HasDerivAt (fun y : ℝ ↦ -ω * y) (-ω) ξ := fun ξ ↦ by
          simpa using (hasDerivAt_id ξ).const_mul (-ω)
        have hνOut_fn : νOut = fun y ↦ Complex.I * (A : ℂ) * ((sn (-ω * y) : ℝ) : ℂ) :=
          funext hνOut_eq
        have hνOut_d2 : deriv (deriv νOut) 1 =
            Complex.I * (A : ℂ) * ((ω ^ 2 * sn'' (-ω) : ℝ) : ℂ) := by
          have h1 : deriv νOut = fun ξ ↦
              Complex.I * (A : ℂ) * (((-ω * sn' (-ω * ξ) : ℝ) : ℂ)) := funext fun ξ ↦ by
            have hd := (TauCeti.Real.hasDerivAt_jacobiSnExt k (-ω * ξ)).scomp ξ (hlin ξ)
            have hc : HasDerivAt (fun y ↦ Complex.I * (A : ℂ) * ((sn (-ω * y) : ℝ) : ℂ))
                (Complex.I * (A : ℂ) * (((-ω * sn' (-ω * ξ) : ℝ) : ℂ))) ξ := by
              refine (hd.ofReal_comp.const_mul (Complex.I * (A : ℂ))).congr_deriv ?_
              simp only [sn', cn, dn, smul_eq_mul]
            rw [hνOut_fn]
            exact hc.deriv
          rw [h1]
          have hd_sn' : HasDerivAt (fun ξ : ℝ ↦ -ω * sn' (-ω * ξ)) (ω ^ 2 * sn'' (-ω)) 1 := by
            have h0 := ((hsn'' (-ω * 1)).comp 1 (hlin 1)).const_mul (-ω)
            refine h0.congr_deriv ?_
            rw [mul_one]
            ring
          exact ((hd_sn'.ofReal_comp).const_mul (Complex.I * (A : ℂ))).deriv
        have hνOut_one : νOut 1 = Complex.I * (A : ℂ) * ((-s₀ : ℝ) : ℂ) := by
          rw [hνOut_eq, mul_one, ← hsn_val]
        have hnorm_out : ‖νOut 1‖ ^ 2 = A ^ 2 * s₀ ^ 2 := by
          rw [hνOut_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]; ring
        intro hz
        rw [hνOut_d2, hnorm_out, hνOut_one] at hz
        have hlin_id : (1 + k ^ 2) * ω ^ 2 = 3 / 2 := by
          have h1k : 1 + k ^ 2 = -12 / μMinus := by
            rw [hk_sq]; field_simp [hμm_neg.ne]; linarith [hμ_sum]
          rw [h1k, hω_sq, show (-12 / μMinus) * (-2 / μPlus) = 24 / (μPlus * μMinus) by ring,
            hμ_prod]
          norm_num
        have hnl_id : -2 * k ^ 2 * ω ^ 2 - lam * A ^ 2 = 8 / μMinus := by
          rw [hk_sq, hω_sq, hA_sq]; dsimp [lam]; field_simp [hμm_neg.ne, hμp_neg.ne]; ring
        have hsn_val_eq : sn'' (-ω) = -(1 + k ^ 2) * (-s₀) + 2 * k ^ 2 * (-s₀) ^ 3 := by
          dsimp [sn'']; rw [hsn_val]
        have hr : ω ^ 2 * sn'' (-ω) - (η + c ^ 2 / 4) * (-s₀) + lam * (A ^ 2 * s₀ ^ 2) * (-s₀) =
            8 / μMinus * s₀ ^ 3 := by
          rw [hsn_val_eq]
          have hc0 : η + c ^ 2 / 4 = -(3 / 2) := by dsimp [c, η]; norm_num
          rw [hc0]
          linear_combination s₀ * hlin_id + s₀ ^ 3 * hnl_id
        have h_c : Complex.I * (A : ℂ) * (((8 / μMinus * s₀ ^ 3 : ℝ) : ℂ)) = 0 := by
          have hrC : (((ω ^ 2 * sn'' (-ω) - (η + c ^ 2 / 4) * (-s₀) +
              lam * (A ^ 2 * s₀ ^ 2) * (-s₀) : ℝ) : ℂ)) =
              (((8 / μMinus * s₀ ^ 3 : ℝ) : ℂ)) := congrArg ((↑· : ℝ → ℂ)) hr
          rw [← hrC]
          push_cast
          calc
            Complex.I * (A : ℂ) * ((ω : ℂ) ^ 2 * (sn'' (-ω) : ℂ) -
                ((η : ℂ) + (c : ℂ) ^ 2 / 4) * -(s₀ : ℂ) +
                (lam : ℂ) * ((A : ℂ) ^ 2 * (s₀ : ℂ) ^ 2) * -(s₀ : ℂ)) =
              Complex.I * (A : ℂ) * ((ω ^ 2 * sn'' (-ω) : ℝ) : ℂ) -
                ((η + c ^ 2 / 4 : ℝ) : ℂ) * (Complex.I * (A : ℂ) * ((-s₀ : ℝ) : ℂ)) +
                (lam : ℂ) * ((A ^ 2 * s₀ ^ 2 : ℝ) : ℂ) *
                  (Complex.I * (A : ℂ) * ((-s₀ : ℝ) : ℂ)) := by
              push_cast; ring
            _ = 0 := hz
        have hr0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h_c).resolve_left hnz)
        have hs3_pos : 0 < s₀ ^ 3 := pow_pos hs₀_pos 3
        have hneg_val : 8 / μMinus * s₀ ^ 3 < 0 :=
          mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by norm_num) hμm_neg) hs3_pos
        linarith
      refine ⟨hOut_ode, ?_⟩
      have hνOut_cd : ContDiff ℝ 2 νOut := by
        have hfn : νOut = fun ξ ↦ Complex.I * (A : ℂ) *
            ((TauCeti.Real.jacobiSnExt k (-ω * ξ) : ℝ) : ℂ) := funext hνOut_eq
        rw [hfn]
        exact (contDiff_const (c := Complex.I * (A : ℂ))).mul (Complex.ofRealCLM.contDiff.comp
          ((contDiff_jacobiSnExt k).comp ((contDiff_const (c := -ω)).mul contDiff_id)))
      rw [isNLSSolution_modulatedTravellingWaveC_iff hνOut_cd lam c η]
      intro hforall
      exact hOut_ode (hforall 1)

/-- Erratum (Eq. 38, `line 228`): placing `t` inside the square root
`q(t) = q₀ cn(√(κ₁ + κ₃ q₀^2 t), κ₃ q₀^2 / (2 (κ₁ + κ₃ q₀^2)))` violates the initial
conditions `q(0) = q₀`, `q'(0) = 0`, and the Duffing ODE `q'' + κ₁ q + κ₃ q^3 = 0` at
`κ₁ = 1, κ₃ = 1, q₀ = 1, t = 0`. -/
theorem erratum_duffing_eq38_sqrt_t_counterexample :
    let κ₁ : ℝ := 1
    let κ₃ : ℝ := 1
    let q₀ : ℝ := 1
    let qLit : ℝ → ℝ := fun t ↦
      q₀ * TauCeti.Real.jacobiCnExt
        (Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2))))
        (Real.sqrt (κ₁ + κ₃ * q₀ ^ 2 * t))
    qLit 0 ≠ q₀ ∧ deriv qLit 0 ≠ 0 ∧
      deriv (deriv qLit) 0 + κ₁ * qLit 0 + κ₃ * qLit 0 ^ 3 ≠ 0 := by
  intro κ₁ κ₃ q₀ qLit
  set k : ℝ := Real.sqrt (κ₃ * q₀ ^ 2 / (2 * (κ₁ + κ₃ * q₀ ^ 2)))
  have hk_eq : k = 1 / 2 := by
    dsimp [k, κ₁, κ₃, q₀]
    rw [show (1 : ℝ) * 1 ^ 2 / (2 * (1 + 1 * 1 ^ 2)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hk_sq : k ^ 2 = 1 / 4 := by rw [hk_eq]; norm_num
  have hk_lt : k ^ 2 < 1 := by rw [hk_sq]; norm_num
  have hqLit_eq : ∀ t : ℝ, qLit t = TauCeti.Real.jacobiCnExt k (Real.sqrt (1 + t)) := fun t ↦ by
    dsimp [qLit, k, κ₁, κ₃, q₀]; simp
  set s := TauCeti.Real.jacobiSn k 1
  set c := TauCeti.Real.jacobiCn k 1
  set d := TauCeti.Real.jacobiDn k 1
  have hq0 : qLit 0 = c := by
    rw [hqLit_eq 0, add_zero, Real.sqrt_one, TauCeti.Real.jacobiCnExt_of_sq_lt_one hk_lt 1]
  have ham_pos : 0 < TauCeti.Real.jacobiAm k 1 := by
    simpa [TauCeti.Real.jacobiAm_zero] using
      TauCeti.Real.strictMono_jacobiAm k (zero_lt_one : (0 : ℝ) < 1)
  have ham_le : TauCeti.Real.jacobiAm k 1 ≤ 1 := by
    have h := (TauCeti.Real.lipschitzWith_jacobiAm k).dist_le_mul 1 0
    rw [TauCeti.Real.jacobiAm_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      NNReal.coe_one, one_mul, abs_one] at h
    exact (le_abs_self _).trans h
  have hc_lt_one : c < 1 := by
    calc
      c = Real.cos (TauCeti.Real.jacobiAm k 1) := by dsimp [c]; rw [TauCeti.Real.jacobiCn_def]
      _ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨ham_pos.le, by linarith [Real.pi_gt_three]⟩ ham_pos
      _ = 1 := Real.cos_zero
  have hc_pos : 0 < c := by
    dsimp [c]; rw [TauCeti.Real.jacobiCn_def]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hs_pos : 0 < s := by
    dsimp [s]; rw [TauCeti.Real.jacobiSn_def]
    exact Real.sin_pos_of_pos_of_lt_pi ham_pos (by linarith [Real.pi_gt_three])
  have hd_pos : 0 < d := by
    have hd_nn : 0 ≤ d := TauCeti.Real.jacobiDn_nonneg k 1
    have hd_sq : 3 / 4 ≤ d ^ 2 := by
      dsimp [d]
      rw [TauCeti.Real.jacobiDn_sq hk_lt.le 1, hk_sq]
      have hs1 : TauCeti.Real.jacobiSn k 1 ^ 2 ≤ 1 := by
        rw [TauCeti.Real.jacobiSn_def]; exact Real.sin_sq_le_one _
      linarith
    nlinarith
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t)
  let cn' : ℝ → ℝ := fun u ↦ -TauCeti.Real.jacobiSnExt k u * TauCeti.Real.jacobiDnExt k u
  have hr_d : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt r ((2 * r t)⁻¹) t := by
    filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    have h1t : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    exact ((Real.hasDerivAt_sqrt (by linarith)).comp t h1t).congr_deriv (by dsimp [r]; ring)
  have hq1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv qLit t = cn' (r t) * (2 * r t)⁻¹ :=
    hr_d.mono fun t ht ↦ by
      have hfn : qLit = fun y ↦ TauCeti.Real.jacobiCnExt k (r y) := funext hqLit_eq
      rw [hfn]
      exact ((TauCeti.Real.hasDerivAt_jacobiCnExt k (r t)).comp t ht).deriv
  have hqd0 : deriv qLit 0 = -(s * d) / 2 := by
    rw [hq1_ev.self_of_nhds]
    have hr0 : r 0 = 1 := by simp [r]
    have hsn1 : TauCeti.Real.jacobiSnExt k 1 = s := TauCeti.Real.jacobiSnExt_of_sq_lt_one hk_lt 1
    have hdn1 : TauCeti.Real.jacobiDnExt k 1 = d := TauCeti.Real.jacobiDnExt_of_sq_lt_one hk_lt 1
    dsimp [cn']
    rw [hr0, hsn1, hdn1]
    ring
  have hcn'_d : HasDerivAt cn' (-(1 - 2 * k ^ 2) * c - 2 * k ^ 2 * c ^ 3) 1 := by
    have hd := (TauCeti.Real.hasDerivAt_jacobiSnExt k 1).neg.fun_mul
      (TauCeti.Real.hasDerivAt_jacobiDnExt k 1)
    have h1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k 1
    have h2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k 1
    have hcn1 : TauCeti.Real.jacobiCnExt k 1 = c := TauCeti.Real.jacobiCnExt_of_sq_lt_one hk_lt 1
    refine hd.congr_deriv ?_
    rw [← hcn1]
    simp only [Pi.neg_apply]
    linear_combination
      2 * k ^ 2 * TauCeti.Real.jacobiCnExt k 1 * h1 - TauCeti.Real.jacobiCnExt k 1 * h2
  have hinv_d : HasDerivAt (fun t ↦ (2 * r t)⁻¹) (-(1 / 4 : ℝ)) 0 := by
    have hr0 := hr_d.self_of_nhds
    have hne : (2 * r 0 : ℝ) ≠ 0 := by simp [r]
    have h := (hr0.const_mul 2).inv hne
    refine h.congr_deriv ?_
    simp [r]; norm_num
  have hq2_d : HasDerivAt (fun t ↦ cn' (r t) * (2 * r t)⁻¹)
      ((-(1 - 2 * k ^ 2) * c - 2 * k ^ 2 * c ^ 3) * (1 / 4) + (1 / 4) * s * d) 0 := by
    have hr0 : r 0 = 1 := by simp [r]
    have hcn'_d0 : HasDerivAt cn' (-(1 - 2 * k ^ 2) * c - 2 * k ^ 2 * c ^ 3) (r 0) := by
      rwa [hr0]
    have hr_0 : HasDerivAt r (1 / 2) 0 := by
      have h0 := hr_d.self_of_nhds
      rwa [hr0, show (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num] at h0
    have hcomp : HasDerivAt (fun t ↦ cn' (r t))
        ((-(1 - 2 * k ^ 2) * c - 2 * k ^ 2 * c ^ 3) * (1 / 2)) 0 :=
      (hcn'_d0.comp 0 hr_0).congr_deriv (by ring)
    have hmul := hcomp.mul hinv_d
    refine hmul.congr_deriv ?_
    have hsn1 : TauCeti.Real.jacobiSnExt k 1 = s := TauCeti.Real.jacobiSnExt_of_sq_lt_one hk_lt 1
    have hdn1 : TauCeti.Real.jacobiDnExt k 1 = d := TauCeti.Real.jacobiDnExt_of_sq_lt_one hk_lt 1
    dsimp [cn']
    rw [hr0, hsn1, hdn1]
    ring
  have hqdd0 : deriv (deriv qLit) 0 =
      (-(1 - 2 * k ^ 2) * c - 2 * k ^ 2 * c ^ 3) * (1 / 4) + (1 / 4) * s * d :=
    (hq2_d.congr_of_eventuallyEq hq1_ev).deriv
  refine ⟨by rw [hq0]; dsimp [q₀]; exact hc_lt_one.ne,
    by rw [hqd0]; exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hs_pos hd_pos))
      two_pos).ne, ?_⟩
  rw [hqdd0, hq0, hk_sq]
  have hpos_res : 0 < (-(1 - 2 * (1 / 4 : ℝ)) * c - 2 * (1 / 4 : ℝ) * c ^ 3) * (1 / 4) +
      (1 / 4) * s * d + κ₁ * c + κ₃ * c ^ 3 := by
    dsimp [κ₁, κ₃]
    have hc3_pos : 0 < c ^ 3 := pow_pos hc_pos 3
    have hsd_pos : 0 < s * d := mul_pos hs_pos hd_pos
    linarith
  exact hpos_res.ne'

/-- Erratum (`line 234`): the generalized mKdV `cn` profile `genMkdvCnProfile a b` has initial
slope `0` (matching Eq. 38's `q'(0) = 0`), NOT `1` as stated at `line 234`. -/
theorem erratum_genMkdv_eq39_deriv_zero (a b : ℝ) :
    deriv (genMkdvCnProfile a b) 0 = 0 ∧ deriv (genMkdvCnProfile a b) 0 ≠ 1 :=
  ⟨deriv_genMkdvCnProfile_zero a b, by rw [deriv_genMkdvCnProfile_zero]; norm_num⟩

/-- Erratum (Eq. 42, `line 243`): choosing `η = 2 λ - c^2` (missing a factor of `1/4` from the
sharp value `η = λ / 2 - c^2 / 4`) does NOT produce an NLS solution whenever `λ > 0` and
`c^2 ≠ 2 λ`. -/
theorem erratum_nls_eq42_beta_counterexample {lam c : ℝ} (hlam : 0 < lam)
    (hc : c ^ 2 ≠ 2 * lam) :
    let η := 2 * lam - c ^ 2
    ¬ IsNLSSolution lam (nlsModulatedTravellingWave c η (nlsBellProfile lam)) := by
  intro η hsol
  let νC : ℝ → ℂ := fun ξ ↦ (nlsBellProfile lam ξ : ℂ)
  have hν : ContDiff ℝ 2 (nlsBellProfile lam) := contDiff_nlsBellProfile lam
  have hν0 : Differentiable ℝ (nlsBellProfile lam) := hν.differentiable (by norm_num)
  have hν1 : ContDiff ℝ 1 (deriv (nlsBellProfile lam)) :=
    ContDiff.deriv' (hν.of_le (by norm_num))
  have hν1d : Differentiable ℝ (deriv (nlsBellProfile lam)) :=
    hν1.differentiable (by norm_num)
  have hνC : ContDiff ℝ 2 νC := Complex.ofRealCLM.contDiff.comp hν
  have hd2 : ∀ ξ, deriv (deriv νC) ξ = ((deriv (deriv (nlsBellProfile lam)) ξ : ℝ) : ℂ) := by
    intro ξ
    rw [show deriv νC = fun y ↦ ((deriv (nlsBellProfile lam) y : ℝ) : ℂ) from funext fun y ↦
      ((hν0.differentiableAt (x := y)).hasDerivAt.ofReal_comp).deriv]
    exact ((hν1d.differentiableAt (x := ξ)).hasDerivAt.ofReal_comp).deriv
  have hwave : nlsModulatedTravellingWave c η (nlsBellProfile lam) =
      nlsModulatedTravellingWaveC c η νC := by
    ext x t
    rw [nlsModulatedTravellingWave_apply, nlsModulatedTravellingWaveC_apply]
  rw [hwave, isNLSSolution_modulatedTravellingWaveC_iff hνC lam c η] at hsol
  have h0 := hsol 0
  have hode := nlsCnProfile_satisfies_duffingODE (lam := lam) (c := c) (η := lam / 2 - c ^ 2 / 4)
    hlam.le (by linarith) 0
  rw [show nlsCnProfile lam c (lam / 2 - c ^ 2 / 4) = nlsBellProfile lam from
    funext (nlsCnProfile_eq_nlsBellProfile hlam c)] at hode
  have hnorm : ‖νC 0‖ ^ 2 = nlsBellProfile lam 0 ^ 2 := by simp [νC]
  rw [hd2 0, hnorm] at h0
  have h_real : deriv (deriv (nlsBellProfile lam)) 0 -
      (η + c ^ 2 / 4) * nlsBellProfile lam 0 + lam * nlsBellProfile lam 0 ^ 3 = 0 := by
    apply Complex.ofReal_eq_zero.mp; convert h0 using 1; dsimp [νC]; push_cast; ring
  have hdiff : (η + c ^ 2 / 4 - (lam / 2 - c ^ 2 / 4 + c ^ 2 / 4)) * nlsBellProfile lam 0 =
      0 := by linarith
  rw [nlsBellProfile_zero] at hdiff
  exact hc (by dsimp [η] at hdiff; linarith)

end Papers.arxiv_2508_18994
