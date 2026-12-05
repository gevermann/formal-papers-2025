module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10062.Basic
public import Papers.arxiv_2504_10062.BrasilNodes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module formalizes compiling counterexamples on the canonical carriers of `Basic.lean` and
`BrasilNodes.lean` demonstrating the two mathematical errata found in
`manuscript.tex` (`arXiv:2504.10062`), paired with the sharp
repaired statements already proved in the main development.

## Main declarations

* `Papers.arxiv_2504_10062.prop_aprxandphaseerr_localMax_counterexample`: non-degenerate
  witness `(n = 1, ω = 2, r = exp(I) * blaschkeFactor (1/2) 0, x₀ = -1/2)` satisfying all
  standing assumptions of Proposition `prop:aprxandphaseerr` (with `‖r - exp(2·)‖ < 2` and
  `x₀ ∈ (-1, 1)`), where `phaseFun r x - 2 * x` has a strict positive local minimum at `-1/2`
  (hence a local extremum), yet `‖r(ix) - exp(i * 2 * x)‖` attains a strict local minimum and
  **not** a local maximum at `-1/2` (refuting the literal statement on Line 250; cf. the sharp
  `|phaseFun r x - ω * x|` criterion in `prop_aprxandphaseerr_localMax`).
* `Papers.arxiv_2504_10062.brasilStepUnrescaled_mem_Ioo_zero_one` &
  `Papers.arxiv_2504_10062.brasilStepUnrescaled_not_mirrored`: for arbitrary degree `n`, the
  literal Line 6 formula `brasilStepUnrescaled` (`alg:BRASIL`, Line 734) maps every valid node
  profile into `(0, 1)`, failing mirror symmetry at the center node `x_n = 0`.
* `Papers.arxiv_2504_10062.alg_BRASIL_unrescaled_counterexample`: concrete `n = 1` mirrored
  witness showing `brasilStepUnrescaled` maps `![-1/2, 0, 1/2]` to `(0, 1)` with midpoint `1/2`,
  whereas `brasilStep` preserves `(-1, 1)`, strict monotonicity, and mirror symmetry.

## Source correspondence

`manuscript.tex`:
* Line 250 (`prop:aprxandphaseerr`):
  `Papers.arxiv_2504_10062.prop_aprxandphaseerr_localMax_counterexample`.
* Line 734 (`alg:BRASIL`, Line 6):
  `Papers.arxiv_2504_10062.brasilStepUnrescaled_mem_Ioo_zero_one`,
  `Papers.arxiv_2504_10062.brasilStepUnrescaled_not_mirrored`,
  `Papers.arxiv_2504_10062.alg_BRASIL_unrescaled_counterexample`.
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Polynomial Real

/-! ### Erratum 1: Proposition `prop:aprxandphaseerr` (Line 250) -/

/-- Counterexample refuting the literal claim on Line 250 of `manuscript.tex`
(`prop:aprxandphaseerr`): at `n = 1`, `ω = 2 ∈ (0, 2π)`,
`r(z) = exp(i) * (z + 1/2) / (1/2 - z) ∈ unitaryRatSet 1` (non-degenerate, `‖r - exp(2·)‖ < 2`),
and `x₀ = -1/2 ∈ (-1, 1)`, the signed phase error `phaseFun r x - 2 * x` attains a local minimum
(hence a local extremum), yet the approximation error `‖r(ix) - exp(i * 2 * x)‖` attains a local
minimum and **not** a local maximum at `x₀`. -/
theorem prop_aprxandphaseerr_localMax_counterexample :
    let ω : ℝ := 2
    let r : RatFunc ℂ := RatFunc.C (Complex.exp Complex.I) * RatFunc.blaschkeFactor (1 / 2) 0
    let x₀ : ℝ := -1 / 2
    ω ∈ Set.Ioo (0 : ℝ) ((1 + 1 : ℝ) * Real.pi) ∧
    r ∈ RatFunc.unitaryRatSet 1 ∧
    ¬ RatFunc.IsDegenerateOfDeg 1 r ∧
    RatFunc.imagUniformError ω r < 2 ∧
    x₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧
    IsLocalMin (fun x : ℝ ↦ RatFunc.phaseFun r x - ω * x) x₀ ∧
    IsLocalMin (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ ∧
    ¬ IsLocalMax (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ ∧
    ¬ IsLocalMax (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) x₀ := by
  intro ω r x₀
  have hω_mem : ω ∈ Set.Ioo (0 : ℝ) ((1 + 1 : ℝ) * Real.pi) :=
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
  have hC_mem : RatFunc.C (Complex.exp Complex.I) ∈ RatFunc.unitaryRatSet 0 := by
    refine RatFunc.C_mem_unitaryRatSet ?_ 0
    simpa using Complex.norm_exp_ofReal_mul_I 1
  have hB_mem : RatFunc.blaschkeFactor (1 / 2) 0 ∈ RatFunc.unitaryRatSet 1 :=
    RatFunc.blaschkeFactor_mem_unitaryRatSet (by norm_num) 0
  have hr_mem : r ∈ RatFunc.unitaryRatSet 1 := by
    simpa [r] using RatFunc.IsImagUnitary.mul_mem_unitaryRatSet hC_mem hB_mem
  have hC_u : (RatFunc.C (Complex.exp Complex.I)).IsImagUnitary :=
    (RatFunc.mem_unitaryRatSet_iff.mp hC_mem).2.2
  have hB_u : (RatFunc.blaschkeFactor (1 / 2) 0).IsImagUnitary :=
    (RatFunc.mem_unitaryRatSet_iff.mp hB_mem).2.2
  have hr_u : r.IsImagUnitary := (RatFunc.mem_unitaryRatSet_iff.mp hr_mem).2.2
  let g : ℝ → ℝ := fun x ↦ 1 + 2 * Real.arctan (2 * x)
  let e : ℝ → ℝ := fun x ↦ g x - 2 * x
  have hev_r : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g x) := by
    intro x
    change (RatFunc.C (Complex.exp Complex.I) * RatFunc.blaschkeFactor (1 / 2) 0).eval
        (RingHom.id ℂ) (Complex.I * x) = _
    rw [hC_u.eval_mul_imag hB_u x, RatFunc.eval_C, RingHom.id_apply,
      RatFunc.blaschkeFactor_eval_imag (by norm_num) 0 x]
    rw [← Complex.exp_add]
    congr 1
    simp only [g, sub_zero, div_div_eq_mul_div, div_one, mul_comm x 2]
    push_cast
    ring
  have hnondeg : ¬ RatFunc.IsDegenerateOfDeg 1 r := by
    intro hdeg
    obtain ⟨k, hk0, hk1, hnum_le, hden_le⟩ := RatFunc.isDegenerateOfDeg_iff.mp hdeg
    have hk_eq : k = 1 := by omega
    rw [hk_eq, Nat.sub_self] at hnum_le hden_le
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hnum_le)
    obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hden_le)
    have hconst : r.eval (RingHom.id ℂ) (Complex.I * (0 : ℝ)) =
        r.eval (RingHom.id ℂ) (Complex.I * ((1 / 2 : ℝ) : ℂ)) := by
      simp [RatFunc.eval, ← ha, ← hb]
    rw [hev_r 0, hev_r (1 / 2)] at hconst
    have hI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
      calc Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((1 + 2 * Real.arctan (2 * (1 / 2 : ℝ)) : ℝ) : ℂ)) /
              Complex.exp (Complex.I * ((1 + 2 * Real.arctan (2 * (0 : ℝ)) : ℝ) : ℂ)) := by
            rw [← Complex.exp_sub]
            congr 1
            rw [mul_zero, Real.arctan_zero, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.arctan_one]
            push_cast
            ring
        _ = 1 := by rw [← hconst, div_self (Complex.exp_ne_zero _)]
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hI
    norm_num [Complex.ext_iff] at hI
  have hg_cont : Continuous g := continuous_const.add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id)))
  have hderiv_e : ∀ x : ℝ, HasDerivAt e (2 * (1 - 4 * x ^ 2) / (1 + 4 * x ^ 2)) x := by
    intro x
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have harc := (Real.hasDerivAt_arctan (2 * x)).comp x h2x
    have hg' : HasDerivAt g (4 / (1 + (2 * x) ^ 2)) x := by
      have h1 := (harc.const_mul 2).const_add 1
      refine h1.congr_deriv ?_
      have hden : 1 + (2 * x) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have he' := hg'.sub ((hasDerivAt_id x).const_mul 2)
    refine he'.congr_deriv ?_
    have hden : 1 + 4 * x ^ 2 ≠ 0 := by positivity
    rw [show 1 + (2 * x) ^ 2 = 1 + 4 * x ^ 2 by ring]
    field_simp [hden]
    ring
  have he_anti_left : AntitoneOn e (Set.Icc (-1 : ℝ) (-1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-1) (-1 / 2))
      (fun x _ ↦ (hderiv_e x).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_e x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hnum : 1 - 4 * x ^ 2 ≤ 0 := by nlinarith [hx.1, hx.2]
    have hden : 0 < 1 + 4 * x ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnum) hden.le
  have he_mono_mid : StrictMonoOn e (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-1 / 2) (1 / 2))
      (fun x _ ↦ (hderiv_e x).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_e x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hnum : 0 < 1 - 4 * x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden : 0 < 1 + 4 * x ^ 2 := by positivity
    exact div_pos (mul_pos (by norm_num) hnum) hden
  have he_anti_right : AntitoneOn e (Set.Icc (1 / 2 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 2) 1)
      (fun x _ ↦ (hderiv_e x).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_e x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hnum : 1 - 4 * x ^ 2 ≤ 0 := by nlinarith [hx.1, hx.2]
    have hden : 0 < 1 + 4 * x ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnum) hden.le
  have he_neg_half : e (-1 / 2) = 2 - Real.pi / 2 := by
    simp only [e, g]
    rw [show 2 * (-1 / 2 : ℝ) = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
    ring
  have he_half : e (1 / 2) = Real.pi / 2 := by
    simp only [e, g]
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.arctan_one]
    ring
  have harc2_gt : Real.pi / 4 < Real.arctan 2 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  have he_neg_one : e (-1) < Real.pi / 2 := by
    have hval : e (-1) = 3 - 2 * Real.arctan 2 := by
      simp only [e, g]
      rw [show 2 * (-1 : ℝ) = -2 by norm_num, Real.arctan_neg]
      ring
    linarith [Real.pi_gt_three]
  have he_one_pos : 0 < e 1 := by
    have hval : e 1 = 2 * Real.arctan 2 - 1 := by
      simp only [e, g]
      rw [mul_one]
      ring
    linarith [Real.pi_gt_three]
  have he_neg_half_pos : 0 < e (-1 / 2) := by
    rw [he_neg_half]; linarith [Real.pi_lt_four]
  have he_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < e x ∧ e x ≤ Real.pi / 2 := by
    intro x hx
    rcases le_total x (-1 / 2) with h1 | h1
    · have hx_in : x ∈ Set.Icc (-1 : ℝ) (-1 / 2) := ⟨hx.1, h1⟩
      have hlo : e (-1 / 2) ≤ e x :=
        he_anti_left hx_in ⟨by norm_num, by norm_num⟩ h1
      have hhi : e x ≤ e (-1) :=
        he_anti_left ⟨by norm_num, by norm_num⟩ hx_in hx.1
      exact ⟨he_neg_half_pos.trans_le hlo, hhi.trans he_neg_one.le⟩
    · rcases le_total x (1 / 2) with h2 | h2
      · have hx_in : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨h1, h2⟩
        have hlo : e (-1 / 2) ≤ e x :=
          he_mono_mid.monotoneOn ⟨by norm_num, by norm_num⟩ hx_in h1
        have hhi : e x ≤ e (1 / 2) :=
          he_mono_mid.monotoneOn hx_in ⟨by norm_num, by norm_num⟩ h2
        exact ⟨he_neg_half_pos.trans_le hlo, hhi.trans_eq he_half⟩
      · have hx_in : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨h2, hx.2⟩
        have hlo : e 1 ≤ e x :=
          he_anti_right hx_in ⟨by norm_num, by norm_num⟩ hx.2
        have hhi : e x ≤ e (1 / 2) :=
          he_anti_right ⟨by norm_num, by norm_num⟩ hx_in h2
        exact ⟨he_one_pos.trans_le hlo, hhi.trans_eq he_half⟩
  have hlt : RatFunc.imagUniformError ω r < 2 := by
    obtain ⟨x_max, hx_max, hEq⟩ := hr_u.exists_norm_sub_exp_eq_imagUniformError ω
    rw [← hEq, hev_r x_max,
      show Complex.I * (ω : ℂ) * (x_max : ℂ) = Complex.I * ((ω * x_max : ℝ) : ℂ) by
        push_cast; ring,
      RatFunc.norm_exp_I_mul_sub_exp_I_mul]
    have hb := he_bounds x_max hx_max
    have he_eq : (g x_max - ω * x_max) / 2 = e x_max / 2 := by simp [e, ω]
    rw [he_eq]
    have hsin_nn : 0 ≤ Real.sin (e x_max / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (e x_max / 2) ≤ Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith)
    have hsin_lt_one : Real.sin (Real.pi / 4) < 1 := by
      have h := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩
        (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)
      simpa [Real.sin_pi_div_two] using h
    rw [abs_of_nonneg hsin_nn]
    linarith
  have hg_phase : RatFunc.phaseFun r = g := by
    obtain ⟨g', _, huniq⟩ := hr_u.existsUnique_phaseFun hlt
    have h1 : g = g' := huniq g ⟨hg_cont, hev_r, fun x hx ↦ by
      have hb := he_bounds x hx
      rw [show g x - ω * x = e x by simp [e, ω], abs_of_pos hb.1]
      linarith [Real.pi_pos]⟩
    have h2 : RatFunc.phaseFun r = g' := huniq (RatFunc.phaseFun r)
      ⟨hr_u.continuous_phaseFun, fun x ↦ (hr_u.exp_I_mul_phaseFun x).symm,
        fun x hx ↦ hr_u.abs_phaseFun_sub_lt_pi hlt hx⟩
    exact h2.trans h1.symm
  have hx₀_mem : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num [x₀], by norm_num [x₀]⟩
  have hphase_eq : (fun x : ℝ ↦ RatFunc.phaseFun r x - ω * x) = e := by
    ext x; simp [hg_phase, e, ω]
  have hphase_at : ∀ x : ℝ, RatFunc.phaseFun r x - ω * x = e x := congrFun hphase_eq
  have hmin_e : IsLocalMin e x₀ := by
    rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-1 : ℝ) (1 / 2), fun y hy ↦ ?_, isOpen_Ioo,
      ⟨by norm_num [x₀], by norm_num [x₀]⟩⟩
    rcases le_total y x₀ with hyx | hxy
    · exact he_anti_left ⟨hy.1.le, hyx⟩ ⟨by norm_num [x₀], by norm_num [x₀]⟩ hyx
    · exact he_mono_mid.monotoneOn ⟨by norm_num [x₀], by norm_num [x₀]⟩
        ⟨by dsimp [x₀] at hxy; linarith, hy.2.le⟩ hxy
  have hstrict_right : ∀ y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      e x₀ < e y ∧
      ‖r.eval (RingHom.id ℂ) (Complex.I * x₀) - Complex.exp (Complex.I * ω * x₀)‖ <
        ‖r.eval (RingHom.id ℂ) (Complex.I * y) - Complex.exp (Complex.I * ω * y)‖ := by
    intro y hy
    have hlt_e : e x₀ < e y :=
      he_mono_mid ⟨by norm_num [x₀], by norm_num [x₀]⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    refine ⟨hlt_e, ?_⟩
    rw [prop_aprxandphaseerr_lt hr_u hr_u hlt hlt ⟨by norm_num [x₀], by norm_num [x₀]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, hg_phase]
    change |e x₀| < |e y|
    rw [abs_of_pos he_neg_half_pos, abs_of_pos (he_neg_half_pos.trans hlt_e)]
    exact hlt_e
  have hmin_abs : IsLocalMin (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) x₀ := by
    rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-1 : ℝ) (1 / 2), fun y hy ↦ ?_, isOpen_Ioo,
      ⟨by norm_num [x₀], by norm_num [x₀]⟩⟩
    rw [hphase_at x₀, hphase_at y]
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2]⟩
    have hx_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num [x₀], by norm_num [x₀]⟩
    rw [abs_of_pos (he_bounds y hy_mem).1, abs_of_pos (he_bounds x₀ hx_mem).1]
    rcases le_total y x₀ with hyx | hxy
    · exact he_anti_left ⟨hy.1.le, hyx⟩ ⟨by norm_num [x₀], by norm_num [x₀]⟩ hyx
    · exact he_mono_mid.monotoneOn ⟨by norm_num [x₀], by norm_num [x₀]⟩
        ⟨by dsimp [x₀] at hxy; linarith, hy.2.le⟩ hxy
  have hmin_err : IsLocalMin (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ := by
    rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
    refine ⟨Set.Ioo (-1 : ℝ) (1 / 2), fun y hy ↦ ?_, isOpen_Ioo,
      ⟨by norm_num [x₀], by norm_num [x₀]⟩⟩
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, by linarith [hy.2]⟩
    have hx_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num [x₀], by norm_num [x₀]⟩
    by_contra! hlt_err
    have hlt_abs := (prop_aprxandphaseerr_lt hr_u hr_u hlt hlt hy_mem hx_mem).mp hlt_err
    rw [hphase_at y, hphase_at x₀] at hlt_abs
    rw [abs_of_pos (he_bounds y hy_mem).1, abs_of_pos (he_bounds x₀ hx_mem).1] at hlt_abs
    rcases le_total y x₀ with hyx | hxy
    · linarith [he_anti_left ⟨hy.1.le, hyx⟩ ⟨by norm_num [x₀], by norm_num [x₀]⟩ hyx]
    · linarith [he_mono_mid.monotoneOn ⟨by norm_num [x₀], by norm_num [x₀]⟩
        ⟨by dsimp [x₀] at hxy; linarith, hy.2.le⟩ hxy]
  have hnot_max_err : ¬ IsLocalMax (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ := by
    intro hmax
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
    obtain ⟨δ, hδ0, hball⟩ := hmax
    let y : ℝ := x₀ + min δ (1 / 2) / 2
    have hy_dist : dist y x₀ < δ := by
      rw [Real.dist_eq, show y - x₀ = min δ (1 / 2) / 2 by ring,
        abs_of_pos (by positivity)]
      linarith [min_le_left δ (1 / 2)]
    have hy_in : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      have hm1 : 0 < min δ (1 / 2) / 2 := by positivity
      have hm2 : min δ (1 / 2) / 2 ≤ 1 / 4 := by linarith [min_le_right δ (1 / 2)]
      constructor <;> dsimp [y, x₀] <;> linarith
    have h1 := hball hy_dist
    have h2 := (hstrict_right y hy_in).2
    linarith
  have hnot_max_abs : ¬ IsLocalMax (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) x₀ := by
    intro hmax
    exact hnot_max_err ((prop_aprxandphaseerr_localMax hr_u hlt hx₀_mem).mpr hmax)
  exact ⟨hω_mem, hr_mem, hnondeg, hlt, hx₀_mem, hphase_eq ▸ hmin_e, hmin_err, hnot_max_err,
    hnot_max_abs⟩

/-! ### Erratum 2: Algorithm 2 (`alg:BRASIL`, Line 734) Missing Affine Rescaling -/

/-- The literal Line 6 formula `brasilStepUnrescaled` maps every valid strictly increasing node
profile in `(-1, 1)` into the half-interval `(0, 1)` instead of `(-1, 1)`. -/
theorem brasilStepUnrescaled_mem_Ioo_zero_one {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hσ1 : σ_max < 1) (j : Fin (2 * n + 1)) :
    brasilStepUnrescaled n x ε σ_max κ j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hrep := brasilStep_mem_Ioo (ε := ε) (κ := κ) hx_mono hx_mem hσ1 j
  rw [brasilStep_def] at hrep
  have heq : brasilStep n x ε σ_max κ j = -1 + 2 * brasilStepUnrescaled n x ε σ_max κ j := by
    rw [brasilStep_def, brasilStepUnrescaled_def]
  rw [brasilStep_def] at heq
  rw [heq] at hrep
  exact ⟨by linarith [hrep.1], by linarith [hrep.2]⟩

/-- Because `brasilStepUnrescaled` lands strictly inside `(0, 1)`, it fails mirror symmetry around
zero for every `n : ℕ` (the center node `j = n` cannot satisfy `u (Fin.rev j) = -u j`). -/
theorem brasilStepUnrescaled_not_mirrored {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hσ1 : σ_max < 1) :
    ¬ (∀ j : Fin (2 * n + 1),
      brasilStepUnrescaled n x ε σ_max κ (Fin.rev j) =
        -brasilStepUnrescaled n x ε σ_max κ j) := by
  intro hsym
  have hmid : (Fin.rev (⟨n, by omega⟩ : Fin (2 * n + 1))) = ⟨n, by omega⟩ := by
    ext; simp; omega
  have h1 := hsym ⟨n, by omega⟩
  rw [hmid] at h1
  have h0 : brasilStepUnrescaled n x ε σ_max κ ⟨n, by omega⟩ = 0 := by linarith
  have hpos := (brasilStepUnrescaled_mem_Ioo_zero_one
    (ε := ε) (κ := κ) hx_mono hx_mem hσ1 ⟨n, by omega⟩).1
  linarith

/-- Concrete `n = 1` counterexample to the literal Line 6 formula in Algorithm 2 (`alg:BRASIL`,
L734): on mirrored ascending nodes `x = ![-1/2, 0, 1/2]` and mirrored positive errors
`ε = ![1, 1/2, 1/2, 1]` (so `ε̄ = 3/4 > 0` and `γ̄ = 1/4 > 0`, with no zero division),
`brasilStepUnrescaled` maps all three nodes into `(0, 1)` with center node `1/2 ≠ 0` (breaking
mirror symmetry and interval centering), whereas the repaired `brasilStep` preserves `(-1, 1)`,
strict monotonicity, and mirror symmetry. -/
theorem alg_BRASIL_unrescaled_counterexample :
    let x : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
    let ε : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 1]
    let u := brasilStepUnrescaled 1 x ε (1 / 2) (2.2 : ℝ)
    let v := brasilStep 1 x ε (1 / 2) (2.2 : ℝ)
    StrictMono x ∧
    (∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (∀ j, x (Fin.rev j) = -x j) ∧
    (∀ k, 0 < ε k ∧ ε (Fin.rev k) = ε k) ∧
    0 < brasilMeanEps 1 ε ∧
    0 < brasilMaxAbsDev 1 ε ∧
    (∀ j, u j ∈ Set.Ioo (0 : ℝ) 1) ∧
    u 1 = 1 / 2 ∧
    u (Fin.rev 1) ≠ -u 1 ∧
    (∀ j, v j ∈ Set.Ioo (-1 : ℝ) 1) ∧
    StrictMono v ∧
    (∀ j, v (Fin.rev j) = -v j) ∧
    v 1 = 0 := by
  intro x ε u v
  have hx_mono : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    fin_cases k <;> norm_num [x]
  have hx_mem : ∀ j : Fin 3, x j ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro j; fin_cases j <;> norm_num [x]
  have hx_sym : ∀ j : Fin 3, x (Fin.rev j) = -x j := by
    intro j; fin_cases j <;> norm_num [x, Fin.rev]
  have hε_prop : ∀ k : Fin 4, 0 < ε k ∧ ε (Fin.rev k) = ε k := by
    intro k; fin_cases k <;> norm_num [ε, Fin.rev]
  have hmean_pos : 0 < brasilMeanEps 1 ε := by
    rw [brasilMeanEps_def, Fin.sum_univ_four]
    norm_num [ε]
  have hmax_pos : 0 < brasilMaxAbsDev 1 ε := by
    have hmean_eq : brasilMeanEps 1 ε = 3 / 4 := by
      rw [brasilMeanEps_def, Fin.sum_univ_four]
      norm_num [ε]
    have hle : |ε 0 - brasilMeanEps 1 ε| ≤ brasilMaxAbsDev 1 ε := by
      rw [brasilMaxAbsDev_def]
      exact Finset.le_sup' (f := fun j ↦ |ε j - brasilMeanEps 1 ε|) (Finset.mem_univ (0 : Fin 4))
    have h0 : |ε 0 - brasilMeanEps 1 ε| = 1 / 4 := by
      rw [hmean_eq]; norm_num [ε]
    linarith
  have hσ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hu_mem : ∀ j : Fin 3, u j ∈ Set.Ioo (0 : ℝ) 1 :=
    fun j ↦ brasilStepUnrescaled_mem_Ioo_zero_one
      (n := 1) (x := x) (ε := ε) (σ_max := 1 / 2) (κ := 2.2) hx_mono hx_mem hσ1 j
  have hv_mem : ∀ j : Fin 3, v j ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun j ↦ brasilStep_mem_Ioo (n := 1) (x := x) (ε := ε) (σ_max := 1 / 2) (κ := 2.2)
      hx_mono hx_mem hσ1 j
  have hv_mono : StrictMono v :=
    brasilStep_strictMono (n := 1) (x := x) (ε := ε) (σ_max := 1 / 2) (κ := 2.2)
      hx_mono hx_mem hσ1
  have hv_sym : ∀ j : Fin 3, v (Fin.rev j) = -v j :=
    fun j ↦ brasilStep_sym (n := 1) (x := x) (σ_max := 1 / 2) (κ := 2.2)
      hx_mono hx_mem hσ1 hx_sym (fun k ↦ (hε_prop k).2) j
  have hv1 : v 1 = 0 := by
    have hrev1 : (Fin.rev (1 : Fin 3)) = 1 := by decide
    have h1 := hv_sym 1
    rw [hrev1] at h1
    linarith
  have hu1 : u 1 = 1 / 2 := by
    have hv_eq : v 1 = -1 + 2 * u 1 := by
      dsimp [u, v]
      rw [brasilStep_def, brasilStepUnrescaled_def]
    linarith
  refine ⟨hx_mono, hx_mem, hx_sym, hε_prop, hmean_pos, hmax_pos, hu_mem, hu1, ?_,
    hv_mem, hv_mono, hv_sym, hv1⟩
  have hrev1 : (Fin.rev (1 : Fin 3)) = 1 := by decide
  rw [hrev1, hu1]
  norm_num

end Papers.arxiv_2504_10062
