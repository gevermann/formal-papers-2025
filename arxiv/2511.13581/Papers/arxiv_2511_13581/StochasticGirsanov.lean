module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2511_13581.PfaffianQMC
public import Papers.arxiv_2511_13581.MatrixCalculus
public import Papers.arxiv_2511_13581.HalfFilling

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Stochastic Girsanov Transformation and Complex Holomorphic Gaussian Shift

Formalizes Section 5.3 (second-order $\log Z$ cancellation eq. 2457, trace and
square-completion identities eqs. 3.49, 3.53, 3.54, 3.62n, and 2636–2649, genuine multi-step
adapted Girsanov transformation on `hubbardQMCMeasure`, real-valuedness of the Girsanov drift in
the Section 3–4 regime, and exact complex holomorphic single-step Gaussian Girsanov shift for
exponential and polynomial functionals) of Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard
Model through Stochastic Calculus and Girsanov Transformation"*, `arXiv:2511.13581v1`. The discrete
untransformed-to-Boltzmann Proposition 5.1 bridge is proved in `GirsanovBridge`.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

/-! ### Section 1: Section 5.3 — Logarithmic Expansion, Trace & Square-Completion Algebra -/

section LogAndSquareCompletion

private lemma girsanovNewDrift_eq_raw {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (u : ℝ) (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    girsanovNewDrift u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G =
      ((u : ℂ) / 2) • ∑ j : Γ, (chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j +
          chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j + chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j) -
        ((u : ℂ) / 4) • ∑ j : Γ, ((G * chanD ν₁ ε₁ j).trace • chanD ν₁ ε₁ j +
          (G * chanE ν₂ ε₂ j).trace • chanE ν₂ ε₂ j +
          (G * chanF ν₃ ε₃ j).trace • chanF ν₃ ε₃ j) := rfl

/-- Relative single-step Pfaffian increment $\delta = dZ / Z$ up to quadratic order in $dh$. -/
noncomputable def itoZDelta {n : Type*} [Fintype n] (G dh : Matrix n n ℂ) : ℂ :=
  (1 / 4 : ℂ) * (G * dh).trace + (1 / 32 : ℂ) * (G * dh).trace ^ 2 -
    (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace
@[simp] theorem itoZDelta_apply {n : Type*} [Fintype n] (G dh : Matrix n n ℂ) :
    itoZDelta G dh = (1 / 4 : ℂ) * (G * dh).trace + (1 / 32 : ℂ) * (G * dh).trace ^ 2 -
      (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace := by
  unfold itoZDelta; rfl
theorem itoZDelta_def {n : Type*} [Fintype n] : itoZDelta (n := n) = fun G dh ↦
    (1 / 4 : ℂ) * (G * dh).trace + (1 / 32 : ℂ) * (G * dh).trace ^ 2 -
      (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace :=
  funext fun G ↦ funext (itoZDelta_apply G)

/-- Second-order logarithmic Pfaffian increment $d\log Z$ after $(\mathrm{Tr}[G\,dh])^2$
cancellation. -/
noncomputable def itoLogZLinearQuad {n : Type*} [Fintype n] (G dh : Matrix n n ℂ) : ℂ :=
  (1 / 4 : ℂ) * (G * dh).trace - (1 / 16 : ℂ) * (G * dh * G * dh).trace +
    (1 / 16 : ℂ) * (dh * dh).trace
@[simp] theorem itoLogZLinearQuad_apply {n : Type*} [Fintype n] (G dh : Matrix n n ℂ) :
    itoLogZLinearQuad G dh = (1 / 4 : ℂ) * (G * dh).trace -
      (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace := by
  unfold itoLogZLinearQuad; rfl
theorem itoLogZLinearQuad_def {n : Type*} [Fintype n] : itoLogZLinearQuad (n := n) = fun G dh ↦
    (1 / 4 : ℂ) * (G * dh).trace - (1 / 16 : ℂ) * (G * dh * G * dh).trace +
      (1 / 16 : ℂ) * (dh * dh).trace :=
  funext fun G ↦ funext (itoLogZLinearQuad_apply G)

/-- Exact algebraic cancellation of the $\frac{1}{32}(\mathrm{Tr}[G\,dh])^2$ term in
$\delta - \frac{1}{2}\delta^2$. -/
theorem itoZDelta_sub_half_sq {n : Type*} [Fintype n] (G dh : Matrix n n ℂ) :
    let a := (G * dh).trace
    let q := (1 / 32 : ℂ) * a ^ 2 - (1 / 16 : ℂ) * (G * dh * G * dh).trace +
      (1 / 16 : ℂ) * (dh * dh).trace
    itoZDelta G dh - (itoZDelta G dh) ^ 2 / 2 =
      itoLogZLinearQuad G dh - (1 / 4 : ℂ) * a * q - q ^ 2 / 2 := by
  intro a q; rw [itoZDelta_apply, itoLogZLinearQuad_apply]; dsimp only [a, q]; ring

private lemma complex_log_one_add_isBigO_cube :
    (fun z : ℂ ↦ Complex.log (1 + z) - (z - z ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 3) := by
  let g : ℂ → ℂ := fun z ↦ Complex.log (1 + z) - (z - z ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasDerivAt g (w ^ 2 / (1 + w)) w ∧ ‖w ^ 2 / (1 + w)‖ ≤ 2 * ‖w‖ ^ 2 := by
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    have hre : 0 < (1 + w).re := by
      rw [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
    have hne : 1 + w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hd1 : HasDerivAt (fun z : ℂ ↦ Complex.log (1 + z)) (1 + w)⁻¹ w := by
      simpa using ((hasDerivAt_id w).const_add (1 : ℂ)).clog (Or.inl hre)
    have hd2 : HasDerivAt (fun z : ℂ ↦ z - z ^ 2 / 2) (1 - w) w :=
      (((hasDerivAt_id w).sub ((hasDerivAt_pow 2 w).div_const (2 : ℂ)))).congr_deriv
        (by push_cast; ring)
    have hd : HasDerivAt g (w ^ 2 / (1 + w)) w :=
      (hd1.sub hd2).congr_deriv (by field_simp [hne]; ring)
    have hnorm1 : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have h' : 1 - ‖w‖ ≤ ‖1 + w‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-w)
      linarith
    refine ⟨hd, ?_⟩
    rw [norm_div, norm_pow, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hnorm1)]
    nlinarith [sq_nonneg ‖w‖]
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  have hseg : ∀ w ∈ segment ℝ (0 : ℂ) z, w ∈ Metric.ball (0 : ℂ) (1 / 2) ∧ ‖w‖ ≤ ‖z‖ := by
    intro w hw
    refine ⟨(convex_ball (0 : ℂ) (1 / 2)).segment_subset
      (Metric.mem_ball_self (by norm_num)) hz hw, ?_⟩
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    simpa [zero_smul, zero_add, norm_smul, Real.norm_of_nonneg hb] using
      mul_le_of_le_one_left (norm_nonneg z) (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun w ↦ w ^ 2 / (1 + w)) (C := 2 * ‖z‖ ^ 2) (s := segment ℝ (0 : ℂ) z)
    (fun w hw ↦ (hderiv w (hseg w hw).1).1.hasDerivWithinAt)
    (fun w hw ↦ ((hderiv w (hseg w hw).1).2).trans (by gcongr; exact (hseg w hw).2))
    (convex_segment 0 z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  have h3 : 2 * ‖z‖ ^ 2 * ‖z‖ = 2 * ‖z ^ 3‖ := by rw [norm_pow]; ring
  simpa [g, hg0, h3] using hmvt

section MatrixAsymptotics
open scoped Matrix.Norms.Operator

/-- Asymptotic second-order expansion of $\log(1 + \delta(s))$: for any increment family
$dh(s) = O(s)$ as $s \to 0$, both $\delta(s) - \delta(s)^2 / 2$ and $\log(1 + \delta(s))$ agree
with $\frac{1}{4}\mathrm{Tr}[G\,dh(s)] - \frac{1}{16}\mathrm{Tr}[G\,dh(s)\,G\,dh(s)] +
\frac{1}{16}\mathrm{Tr}[(dh(s))^2]$ up to $O(s^3)$. -/
theorem log_one_add_itoZDelta_isBigO_cube {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) {dh : ℂ → Matrix n n ℂ} (hdh : dh =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s)) :
    ((fun s ↦ itoZDelta G (dh s) - (itoZDelta G (dh s)) ^ 2 / 2 -
        itoLogZLinearQuad G (dh s)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3)) ∧
    ((fun s ↦ Complex.log (1 + itoZDelta G (dh s)) -
        itoLogZLinearQuad G (dh s)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3)) := by
  have hentry (M : Matrix n n ℂ) (i : n) : ‖M i i‖ ≤ ‖M‖ := by
    have hv := linfty_opNorm_mulVec M (Pi.single i (1 : ℂ))
    have h1 : ‖(Pi.single i (1 : ℂ) : n → ℂ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = i <;> simp [hj]
    simpa using (norm_le_pi_norm (M *ᵥ Pi.single i (1 : ℂ)) i).trans
      (hv.trans (mul_le_of_le_one_right (norm_nonneg M) h1))
  have htr_bound (M : Matrix n n ℂ) : ‖M.trace‖ ≤ (Fintype.card n : ℝ) * ‖M‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hentry M i).trans (by simp))
  have htr1 : (fun s ↦ (G * dh s).trace) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s) :=
    (Asymptotics.isBigO_iff.mpr ⟨Fintype.card n * ‖G‖, .of_forall fun s ↦
      (htr_bound _).trans (by
        calc (Fintype.card n : ℝ) * ‖G * dh s‖ ≤ Fintype.card n * (‖G‖ * ‖dh s‖) := by
              gcongr; exact norm_mul_le G (dh s)
          _ = (Fintype.card n * ‖G‖) * ‖dh s‖ := by ring)⟩).trans hdh
  have hdh_sq : (fun s ↦ ‖dh s‖ ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2) := by
    simpa [pow_two] using hdh.norm_left.mul hdh.norm_left
  have htr2 : (fun s ↦ (G * dh s * G * dh s).trace) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨Fintype.card n * ‖G‖ ^ 2, .of_forall fun s ↦ ?_⟩).trans
      hdh_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖(G * dh s * G * dh s).trace‖ ≤ Fintype.card n * ‖G * dh s * G * dh s‖ := htr_bound _
      _ ≤ Fintype.card n * (‖G‖ * ‖dh s‖ * ‖G‖ * ‖dh s‖) := by
          gcongr; grw [norm_mul_le, norm_mul_le, norm_mul_le]
      _ = (Fintype.card n * ‖G‖ ^ 2) * ‖dh s‖ ^ 2 := by ring
  have htr3 : (fun s ↦ (dh s * dh s).trace) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨Fintype.card n, .of_forall fun s ↦ ?_⟩).trans hdh_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖(dh s * dh s).trace‖ ≤ Fintype.card n * ‖dh s * dh s‖ := htr_bound _
      _ ≤ Fintype.card n * (‖dh s‖ * ‖dh s‖) := by gcongr; exact norm_mul_le _ _
      _ = Fintype.card n * ‖dh s‖ ^ 2 := by ring
  let q : ℂ → ℂ := fun s ↦ (1 / 32 : ℂ) * (G * dh s).trace ^ 2 -
    (1 / 16 : ℂ) * (G * dh s * G * dh s).trace + (1 / 16 : ℂ) * (dh s * dh s).trace
  have hq : q =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2) :=
    (((by simpa [pow_two] using htr1.mul htr1 :
      (fun s ↦ (G * dh s).trace ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2)).const_mul_left _).sub
      (htr2.const_mul_left _)).add (htr3.const_mul_left _)
  have hs_le1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs; exact hs.le
  have hs2_O_s : (fun s : ℂ ↦ s ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s) :=
    Asymptotics.isBigO_iff.mpr ⟨1, hs_le1.mono fun s hs ↦ by
      rw [one_mul, norm_pow, sq]; exact mul_le_of_le_one_left (norm_nonneg s) hs⟩
  have hdelta : (fun s ↦ itoZDelta G (dh s)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s) := by
    rw [show (fun s ↦ itoZDelta G (dh s)) = fun s ↦ (1 / 4 : ℂ) * (G * dh s).trace + q s by
      ext s; rw [itoZDelta_apply]; dsimp only [q]; ring]
    exact (htr1.const_mul_left _).add (hq.trans hs2_O_s)
  have hrem1 : (fun s ↦ itoZDelta G (dh s) - (itoZDelta G (dh s)) ^ 2 / 2 -
      itoLogZLinearQuad G (dh s)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3) := by
    rw [show (fun s ↦ itoZDelta G (dh s) - (itoZDelta G (dh s)) ^ 2 / 2 -
        itoLogZLinearQuad G (dh s)) =
        fun s ↦ -((1 / 4 : ℂ) * (G * dh s).trace * q s) - (2⁻¹ : ℂ) * q s ^ 2 by
      ext s; have h := itoZDelta_sub_half_sq G (dh s); dsimp only at h; linear_combination h]
    have hp1 : (fun s ↦ (1 / 4 : ℂ) * (G * dh s).trace * q s) =O[𝓝 (0 : ℂ)] (· ^ 3) := by
      convert (htr1.const_mul_left (1 / 4 : ℂ)).mul hq using 1; ext s; ring
    have hs4_O_s3 : (fun s : ℂ ↦ s ^ 2 * s ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3) :=
      Asymptotics.isBigO_iff.mpr ⟨1, hs_le1.mono fun s hs ↦ by
        rw [one_mul, norm_mul, norm_pow, norm_pow, show ‖s‖ ^ 2 * ‖s‖ ^ 2 = ‖s‖ * ‖s‖ ^ 3 by ring]
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) 3) hs⟩
    have hp2 : (fun s ↦ (2⁻¹ : ℂ) * q s ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3) :=
      (((by simpa [pow_two] using hq.mul hq :
        (fun s ↦ q s ^ 2) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 2 * s ^ 2))).const_mul_left _).trans
        hs4_O_s3
    exact hp1.neg_left.sub hp2
  have hlog_comp : (fun s ↦ Complex.log (1 + itoZDelta G (dh s)) -
      (itoZDelta G (dh s) - (itoZDelta G (dh s)) ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s ^ 3) :=
    (complex_log_one_add_isBigO_cube.comp_tendsto
      (hdelta.trans_tendsto (continuous_id.tendsto 0))).trans (hdelta.pow 3)
  refine ⟨hrem1, ?_⟩; convert hlog_comp.add hrem1 using 1; ext s; ring

end MatrixAsymptotics

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Sitewise trace expansion of $\mathrm{Tr}[G\,dB]$ in $dx_j, dy_j, dz_j$ with coefficients
$\mathrm{Tr}[G D_j]$, $\mathrm{Tr}[G E_j]$, and $\mathrm{Tr}[G F_j]$. -/
theorem trace_mul_dBMatrix (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    (G * dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz).trace =
      ∑ j : Γ, ((G * chanD ν₁ ε₁ j).trace * dx j + (G * chanE ν₂ ε₂ j).trace * dy j +
        (G * chanF ν₃ ε₃ j).trace * dz j) := by
  rw [dBMatrix_def, Matrix.mul_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Sitewise completing-the-square identity in $(\phi_j, \xi_j, \theta_j)$ with shifts
$\frac{i}{4}\sqrt{u\,dt}\,\mathrm{Tr}[G (D_j, E_j, F_j)]$. -/
theorem girsanov_complete_square_site {u dt sqrtU sqDt : ℂ} (hsu : sqrtU ^ 2 = u)
    (hsdt : sqDt ^ 2 = dt) (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ φ ξ θ : ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (j : Γ) :
    let φt := φ - (Complex.I / 4) * sqrtU * sqDt * (G * chanD ν₁ ε₁ j).trace
    let ξt := ξ - (Complex.I / 4) * sqrtU * sqDt * (G * chanE ν₂ ε₂ j).trace
    let θt := θ - (Complex.I / 4) * sqrtU * sqDt * (G * chanF ν₃ ε₃ j).trace;
    -(1 / 2 : ℂ) * (φ ^ 2 + ξ ^ 2 + θ ^ 2) + (Complex.I / 4) * sqrtU * sqDt *
          ((G * chanD ν₁ ε₁ j).trace * φ + (G * chanE ν₂ ε₂ j).trace * ξ +
            (G * chanF ν₃ ε₃ j).trace * θ) =
      -(1 / 2 : ℂ) * (φt ^ 2 + ξt ^ 2 + θt ^ 2) - (u * dt / 32) *
        ((G * chanD ν₁ ε₁ j).trace ^ 2 + (G * chanE ν₂ ε₂ j).trace ^ 2 +
          (G * chanF ν₃ ε₃ j).trace ^ 2) := by
  intro φt ξt θt; dsimp only [φt, ξt, θt]
  have hsq : ((Complex.I / 4) * sqrtU * sqDt) ^ 2 = -(u * dt / 16) := by
    calc ((Complex.I / 4) * sqrtU * sqDt) ^ 2 = Complex.I ^ 2 * sqrtU ^ 2 * sqDt ^ 2 / 16 := by
          ring
      _ = -(u * dt / 16) := by rw [Complex.I_sq, hsu, hsdt]; ring
  linear_combination (1 / 2 : ℂ) * ((G * chanD ν₁ ε₁ j).trace ^ 2 +
    (G * chanE ν₂ ε₂ j).trace ^ 2 + (G * chanF ν₃ ε₃ j).trace ^ 2) * hsq

/-- Substituting the Girsanov-shifted increments
$(dx_j, dy_j, dz_j) = (d\tilde{x}_j, d\tilde{y}_j, d\tilde{z}_j) +
\frac{i}{4}\sqrt{u}\,dt\,\mathrm{Tr}[G (D_j, E_j, F_j)]$
shifts $dB$ and turns the untransformed quadratic drift into `girsanovNewDrift`. -/
theorem dBMatrix_girsanov_shift (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) {sqrtU : ℂ}
    (hsu : sqrtU ^ 2 = (u : ℂ)) (dt ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dtx dty dtz : Γ → ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    let dx : Γ → ℂ := fun j ↦ dtx j + (Complex.I / 4) * sqrtU * dt * (G * chanD ν₁ ε₁ j).trace
    let dy : Γ → ℂ := fun j ↦ dty j + (Complex.I / 4) * sqrtU * dt * (G * chanE ν₂ ε₂ j).trace
    let dz : Γ → ℂ := fun j ↦ dtz j + (Complex.I / 4) * sqrtU * dt * (G * chanF ν₃ ε₃ j).trace
    let trSum := ∑ j : Γ, ((G * chanD ν₁ ε₁ j).trace • chanD ν₁ ε₁ j +
      (G * chanE ν₂ ε₂ j).trace • chanE ν₂ ε₂ j + (G * chanF ν₃ ε₃ j).trace • chanF ν₃ ε₃ j)
    dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz =
        dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz + (Complex.I * sqrtU * (dt / 4)) • trSum ∧
      Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz) =
        Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz) -
          (((u : ℂ) * dt / 4) • trSum) ∧
      Complex.I • (dt • h0Matrix ε μ r s) +
          Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz) +
          (((u : ℂ) * dt / 2) • ∑ j : Γ, (chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j +
            chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j + chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j)) =
        Complex.I • (dt • h0Matrix ε μ r s) +
          Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz) +
          dt • girsanovNewDrift u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G := by
  intro dx dy dz trSum
  have hdB : dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz =
      dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz + (Complex.I * sqrtU * (dt / 4)) • trSum := by
    rw [dBMatrix_def, dBMatrix_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc (z : ℂ) : (Complex.I / 4) * sqrtU * dt * z = Complex.I * sqrtU * (dt / 4) * z := by
      ring
    dsimp only [dx, dy, dz]; simp only [add_smul, smul_add, smul_smul, hc]; abel
  have hisu : Complex.I * sqrtU * (Complex.I * sqrtU * (dt / 4)) = -((u : ℂ) * dt / 4) := by
    calc Complex.I * sqrtU * (Complex.I * sqrtU * (dt / 4))
        = Complex.I ^ 2 * sqrtU ^ 2 * (dt / 4) := by ring
      _ = -((u : ℂ) * dt / 4) := by rw [Complex.I_sq, hsu]; ring
  have hidB : Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dx dy dz) =
      Complex.I • (sqrtU • dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dtx dty dtz) -
        (((u : ℂ) * dt / 4) • trSum) := by
    rw [hdB, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hisu, neg_smul, sub_eq_add_neg]
  refine ⟨hdB, hidB, ?_⟩; rw [hidB, girsanovNewDrift_eq_raw, smul_sub]
  simp only [smul_smul, show dt * ((u : ℂ) / 2) = (u : ℂ) * dt / 2 by ring,
    show dt * ((u : ℂ) / 4) = (u : ℂ) * dt / 4 by ring]; dsimp only [trSum]; abel

/-- Channel square sum $\sum_j (D_j^2 + E_j^2 + F_j^2) = -(w\varepsilon)\,I_{4|\Gamma|}$ and exact
cancellation of $\sum_{\ell=1}^k \frac{1}{16}\mathrm{Tr}[(dh_\ell)^2]$ against the partition
prefactor $e^{-\beta \frac{u}{4}(w\varepsilon)|\Gamma|}$ when $\beta = k\,dt$. -/
theorem partition_exp_factor_cancel {u dt β : ℝ} {k : ℕ} (hβ : β = (k : ℝ) * dt)
    {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ} (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃) :
    (∑ j : Γ, (chanD ν₁ ε₁ j * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * chanE ν₂ ε₂ j +
        chanF ν₃ ε₃ j * chanF ν₃ ε₃ j) =
      -(w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) • (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) ∧
    (∑ _ : Fin k, (1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
        (4 * Fintype.card Γ : ℂ)) =
      ((β * (u / 4) : ℝ) : ℂ) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * (Fintype.card Γ : ℂ)) ∧
    Complex.exp (∑ _ : Fin k, (1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) *
        (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * (4 * Fintype.card Γ : ℂ))) *
      Complex.exp (-(((β * (u / 4) : ℝ) : ℂ) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
        (Fintype.card Γ : ℂ))) = 1 := by
  have hch : ∑ j : Γ, (chanD ν₁ ε₁ j * chanD ν₁ ε₁ j + chanE ν₂ ε₂ j * chanE ν₂ ε₂ j +
      chanF ν₃ ε₃ j * chanF ν₃ ε₃ j) =
      -(w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) • (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, (sum_chan_mul_self (Γ := Γ) hε₁).1,
      (sum_chan_mul_self (Γ := Γ) hε₂).2.1, (sum_chan_mul_self (Γ := Γ) hε₃).2.2, hν₁, hν₂, hν₃]
    simp only [neg_smul, add_smul]; abel
  have hsum : ∑ _ : Fin k, (1 / 16 : ℂ) * (((u * dt : ℝ) : ℂ) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
        (4 * Fintype.card Γ : ℂ)) =
      ((β * (u / 4) : ℝ) : ℂ) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * (Fintype.card Γ : ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hβ]; push_cast; ring
  exact ⟨hch, hsum, by rw [hsum, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

end LogAndSquareCompletion

/-! ### Section 2: Measure-Theoretic Proposition 5.1 — Adapted & Complex Holomorphic Girsanov -/

section MeasureGirsanov

/-- Euclidean inner product on a single time-step noise tuple
$(\phi, \xi, \theta) \in \mathbb{R}^{3|\Gamma|}$. -/
def hubbardStepInner {Γ : Type*} [Fintype Γ] (a b : HubbardStepNoise Γ) : ℝ :=
  ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j)
@[simp] theorem hubbardStepInner_apply {Γ : Type*} [Fintype Γ] (a b : HubbardStepNoise Γ) :
    hubbardStepInner a b = ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j) := by
  unfold hubbardStepInner; rfl
theorem hubbardStepInner_def {Γ : Type*} [Fintype Γ] : hubbardStepInner (Γ := Γ) =
    fun a b ↦ ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j) := by
  ext a b; exact hubbardStepInner_apply a b

/-- Strict causal prefix $\omega|_{< m} \in (\mathbb{R}^{3|\Gamma|})^m$ of a $k$-step noise path
for $m \le k$. -/
def pathPrefix {Γ : Type*} {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ) (hm : m ≤ k) :
    HubbardPathNoise Γ m := fun i ↦ ω ⟨i.1, lt_of_lt_of_le i.2 hm⟩
@[simp] theorem pathPrefix_apply {Γ : Type*} {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ)
    (hm : m ≤ k) (i : Fin m) : pathPrefix ω m hm i = ω ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  unfold pathPrefix; rfl
theorem pathPrefix_def {Γ : Type*} {k : ℕ} (ω : HubbardPathNoise Γ k) (m : ℕ) (hm : m ≤ k) :
    pathPrefix ω m hm = fun i ↦ ω ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by ext i <;> simp

/-- Adapted discrete Girsanov forward map $\tilde{\omega}_\ell = \omega_\ell -
\sqrt{dt}\,b_\ell(\omega|_{<\ell})$ on `HubbardPathNoise Γ k`. -/
noncomputable def hubbardGirsanovMap {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ω : HubbardPathNoise Γ k) : HubbardPathNoise Γ k :=
  fun ℓ ↦ ω ℓ - Real.sqrt dt • b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)
@[simp] theorem hubbardGirsanovMap_apply {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ω : HubbardPathNoise Γ k) (ℓ : Fin k) :
    hubbardGirsanovMap b dt ω ℓ = ω ℓ - Real.sqrt dt • b ℓ (pathPrefix ω ℓ.1 ℓ.2.le) := by
  unfold hubbardGirsanovMap; rfl
theorem hubbardGirsanovMap_def {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ) :
    hubbardGirsanovMap b dt = fun ω ℓ ↦ ω ℓ - Real.sqrt dt • b ℓ (pathPrefix ω ℓ.1 ℓ.2.le) := by
  ext ω ℓ <;> simp

private noncomputable def hubbardGirsanovInvPrefix {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ωt : HubbardPathNoise Γ k) : (m : ℕ) → m ≤ k → HubbardPathNoise Γ m
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := hubbardGirsanovInvPrefix b dt ωt m (Nat.le_of_succ_le hm)
    Fin.snoc prev (ωt ⟨m, hm⟩ + Real.sqrt dt • b ⟨m, hm⟩ prev)

private lemma hubbardGirsanovInvPrefix_prefix {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ωt : HubbardPathNoise Γ k) :
    ∀ {n : ℕ} (hn : n ≤ k) {m : ℕ} (hmn : m ≤ n) (i : Fin m),
      hubbardGirsanovInvPrefix b dt ωt n hn ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ =
        hubbardGirsanovInvPrefix b dt ωt m (hmn.trans hn) i
  | 0, _, 0, _, i => i.elim0
  | n + 1, hn, m, hmn, i => by
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hi : (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hmn'⟩ := rfl
      rw [hubbardGirsanovInvPrefix, hi, Fin.snoc_castSucc]
      exact hubbardGirsanovInvPrefix_prefix b dt ωt (Nat.le_of_succ_le hn) hmn' i

/-- Recursive causal inverse $\omega_\ell = \tilde{\omega}_\ell +
\sqrt{dt}\,b_\ell(\omega|_{<\ell})$ of `hubbardGirsanovMap`. -/
noncomputable def hubbardGirsanovInv {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ωt : HubbardPathNoise Γ k) : HubbardPathNoise Γ k :=
  hubbardGirsanovInvPrefix b dt ωt k le_rfl
@[simp] theorem hubbardGirsanovInv_apply {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ωt : HubbardPathNoise Γ k) (ℓ : Fin k) :
    hubbardGirsanovInv b dt ωt ℓ =
      ωt ℓ + Real.sqrt dt • b ℓ (pathPrefix (hubbardGirsanovInv b dt ωt) ℓ.1 ℓ.2.le) := by
  unfold hubbardGirsanovInv; rcases ℓ with ⟨m, hm⟩
  have h1 := hubbardGirsanovInvPrefix_prefix b dt ωt le_rfl hm (Fin.last m)
  have hpath : pathPrefix (hubbardGirsanovInvPrefix b dt ωt k le_rfl) m hm.le =
      hubbardGirsanovInvPrefix b dt ωt m hm.le :=
    funext fun i ↦ (pathPrefix_apply _ _ _ i).trans
      (hubbardGirsanovInvPrefix_prefix b dt ωt le_rfl hm.le i)
  dsimp only [Fin.val_last] at h1 ⊢; rw [h1, hubbardGirsanovInvPrefix, Fin.snoc_last, hpath]
theorem hubbardGirsanovInv_def {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ) :
    hubbardGirsanovInv b dt =
      fun ωt ℓ ↦ ωt ℓ + Real.sqrt dt • b ℓ (pathPrefix (hubbardGirsanovInv b dt ωt) ℓ.1 ℓ.2.le) :=
  funext fun ωt ↦ funext fun ℓ ↦ hubbardGirsanovInv_apply b dt ωt ℓ

@[simp] theorem hubbardGirsanovMap_inv {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ωt : HubbardPathNoise Γ k) : hubbardGirsanovMap b dt (hubbardGirsanovInv b dt ωt) = ωt :=
  funext fun ℓ ↦ by rw [hubbardGirsanovMap_apply, hubbardGirsanovInv_apply, add_sub_cancel_right]

@[simp] theorem hubbardGirsanovInv_map {Γ : Type*} {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ω : HubbardPathNoise Γ k) : hubbardGirsanovInv b dt (hubbardGirsanovMap b dt ω) = ω := by
  suffices h : ∀ m (hm : m < k),
      hubbardGirsanovInv b dt (hubbardGirsanovMap b dt ω) ⟨m, hm⟩ = ω ⟨m, hm⟩ from
    funext fun ℓ ↦ h ℓ.1 ℓ.2
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm; rw [hubbardGirsanovInv_apply, hubbardGirsanovMap_apply]
    have hpref : pathPrefix (hubbardGirsanovInv b dt (hubbardGirsanovMap b dt ω)) m hm.le =
        pathPrefix ω m hm.le := funext fun i ↦ by
      rw [pathPrefix_apply, pathPrefix_apply]; exact ih i.1 i.2 (lt_of_lt_of_le i.2 hm.le)
    rw [hpref, sub_add_cancel]

/-- Discrete Doléans–Dade stochastic exponential weight on `HubbardPathNoise Γ k` for an adapted
real drift `b` and step `dt`. -/
noncomputable def hubbardStochasticExp {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ω : HubbardPathNoise Γ k) : ℝ :=
  Real.exp (∑ ℓ : Fin k, (Real.sqrt dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)) (ω ℓ) -
    (1 / 2 : ℝ) * dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le))
      (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le))))
@[simp] theorem hubbardStochasticExp_apply {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ)
    (ω : HubbardPathNoise Γ k) :
    hubbardStochasticExp b dt ω = Real.exp (∑ ℓ : Fin k,
      (Real.sqrt dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)) (ω ℓ) -
        (1 / 2 : ℝ) * dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le))
          (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)))) := by unfold hubbardStochasticExp; rfl
theorem hubbardStochasticExp_def {Γ : Type*} [Fintype Γ] {k : ℕ}
    (b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ) (dt : ℝ) :
    hubbardStochasticExp b dt = fun ω ↦ Real.exp (∑ ℓ : Fin k,
      (Real.sqrt dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)) (ω ℓ) -
        (1 / 2 : ℝ) * dt * hubbardStepInner (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le))
          (b ℓ (pathPrefix ω ℓ.1 ℓ.2.le)))) := funext (hubbardStochasticExp_apply b dt)

private lemma measurable_hubbardStepInner {Γ : Type*} [Fintype Γ] :
    Measurable fun p : HubbardStepNoise Γ × HubbardStepNoise Γ ↦ hubbardStepInner p.1 p.2 := by
  simp_rw [hubbardStepInner_apply]; fun_prop

private lemma measurable_step_sub {Γ : Type*} :
    Measurable fun p : HubbardStepNoise Γ × HubbardStepNoise Γ ↦ p.1 - p.2 :=
  (Measurable.of_eval fun _ ↦ by fun_prop).prodMk
    ((Measurable.of_eval fun _ ↦ by fun_prop).prodMk (Measurable.of_eval fun _ ↦ by fun_prop))

private lemma measurable_step_smul {Γ : Type*} (c : ℝ) :
    Measurable fun s : HubbardStepNoise Γ ↦ c • s :=
  (Measurable.of_eval fun _ ↦ by fun_prop).prodMk
    ((Measurable.of_eval fun _ ↦ by fun_prop).prodMk (Measurable.of_eval fun _ ↦ by fun_prop))

/-- Measurability of causal prefix projection `pathPrefix` on `HubbardPathNoise`. -/
theorem measurable_pathPrefix {Γ : Type*} {k : ℕ} (m : ℕ) (hm : m ≤ k) :
    Measurable (fun ω : HubbardPathNoise Γ k ↦ pathPrefix ω m hm) :=
  Measurable.of_eval fun i ↦ by
    simp_rw [pathPrefix_apply]; exact measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin k)

/-- Measurability of the adapted Girsanov forward map `hubbardGirsanovMap`. -/
theorem measurable_hubbardGirsanovMap {Γ : Type*} {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) (dt : ℝ) : Measurable (hubbardGirsanovMap b dt) :=
  Measurable.of_eval fun ℓ ↦ by
    simp_rw [hubbardGirsanovMap_apply]
    exact measurable_step_sub.comp ((measurable_pi_apply ℓ).prodMk
      ((measurable_step_smul (Real.sqrt dt)).comp
        ((hb ℓ).comp (measurable_pathPrefix ℓ.1 ℓ.2.le))))

/-- Measurability of the adapted causal Girsanov inverse map `hubbardGirsanovInv`. -/
theorem measurable_hubbardGirsanovInv {Γ : Type*} {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) (dt : ℝ) : Measurable (hubbardGirsanovInv b dt) := by
  unfold hubbardGirsanovInv
  suffices ∀ (m : ℕ) (hm : m ≤ k),
      Measurable (fun ωt : HubbardPathNoise Γ k ↦ hubbardGirsanovInvPrefix b dt ωt m hm) from
    this k le_rfl
  intro m hm; induction m with
  | zero => exact Measurable.of_eval fun i ↦ i.elim0
  | succ m ih =>
    have hm' := Nat.le_of_succ_le hm
    refine Measurable.of_eval (Fin.lastCases ?_ fun i ↦ ?_)
    · simp only [hubbardGirsanovInvPrefix, Fin.snoc_last]
      have hneg := (measurable_step_smul (-Real.sqrt dt)).comp ((hb ⟨m, hm⟩).comp (ih hm'))
      convert measurable_step_sub.comp ((measurable_pi_apply (⟨m, hm⟩ : Fin k)).prodMk hneg)
        using 1
      ext ωt <;> simp [sub_eq_add_neg]
    · simp only [hubbardGirsanovInvPrefix, Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp (ih hm')

/-- Measurability of the Doléans–Dade stochastic exponential `hubbardStochasticExp`. -/
theorem measurable_hubbardStochasticExp {Γ : Type*} [Fintype Γ] {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) (dt : ℝ) : Measurable (hubbardStochasticExp b dt) := by
  rw [hubbardStochasticExp_def]
  refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun ℓ _ ↦ ?_)
  have mb := (hb ℓ).comp (measurable_pathPrefix ℓ.1 ℓ.2.le)
  exact (measurable_const.mul
    (measurable_hubbardStepInner.comp (mb.prodMk (measurable_pi_apply ℓ)))).sub
    (measurable_const.mul (measurable_hubbardStepInner.comp (mb.prodMk mb)))

private lemma lintegral_gaussianReal_shift (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f (x - c) * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) ∂(gaussianReal 0 1) =
      ∫⁻ x : ℝ, f x ∂(gaussianReal 0 1) := by
  have hm1 : Measurable fun x : ℝ ↦ f (x - c) * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2)) :=
    (hf.comp (measurable_id.sub_const c)).mul (by fun_prop)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hm1,
    lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hf]
  have hident : ∀ x : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 x) *
      (f (x - c) * ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) =
      ENNReal.ofReal (gaussianPDFReal 0 1 (x - c)) * f (x - c) := fun x ↦ by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), mul_comm (f (x - c))]
    congr 1; congr 1; simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [Pi.mul_apply, hident]
  exact lintegral_sub_right_eq_self (fun y : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) * f y) c

private lemma lintegral_pi_fin_gaussianReal_shift :
    ∀ (n : ℕ) (v : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ≥0∞}, Measurable f →
      ∫⁻ x : Fin n → ℝ, f (x - v) *
          ENNReal.ofReal (Real.exp (∑ i : Fin n, (v i * x i - v i ^ 2 / 2)))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        ∫⁻ x : Fin n → ℝ, f x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  | 0, v, _, _ => by
    have hsub : ∀ x : Fin 0 → ℝ, x - v = x := fun _ ↦ funext fun i ↦ i.elim0
    simp [hsub]
  | n + 1, v, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) (Fin.last n)
    have hmsub : Measurable fun x : Fin (n + 1) → ℝ ↦ x - v :=
      Measurable.of_eval fun _ ↦ by fun_prop
    have hmexp : Measurable fun x : Fin (n + 1) → ℝ ↦
        ENNReal.ofReal (Real.exp (∑ i : Fin (n + 1), (v i * x i - v i ^ 2 / 2))) := by fun_prop
    let F1 : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p ↦
      f (e.symm p - v) * ENNReal.ofReal (Real.exp (∑ i, (v i * e.symm p i - v i ^ 2 / 2)))
    let F2 : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p ↦ f (e.symm p)
    have hF1 : Measurable F1 := ((hf.comp hmsub).mul hmexp).comp e.symm.measurable
    have hF2 : Measurable F2 := hf.comp e.symm.measurable
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
        (f := fun x ↦ f (x - v) * ENNReal.ofReal (Real.exp (∑ i, (v i * x i - v i ^ 2 / 2)))),
      ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding (f := f)]
    let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    change ∫⁻ p, F1 p ∂((gaussianReal 0 1).prod μn) = ∫⁻ p, F2 p ∂((gaussianReal 0 1).prod μn)
    rw [lintegral_prod_symm F1 hF1.aemeasurable, lintegral_prod_symm F2 hF2.aemeasurable]
    have hsub_e (z : ℝ) (y : Fin n → ℝ) :
        e.symm (z, y) - v = e.symm (z - v (Fin.last n), y - Fin.init v) := by
      ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [e, Fin.init]
    have hsum_e (z : ℝ) (y : Fin n → ℝ) :
        ENNReal.ofReal (Real.exp (∑ i : Fin (n + 1), (v i * e.symm (z, y) i - v i ^ 2 / 2))) =
          ENNReal.ofReal (Real.exp (v (Fin.last n) * z - v (Fin.last n) ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (∑ j : Fin n, (Fin.init v j * y j - Fin.init v j ^ 2 / 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
      rw [Fin.sum_univ_castSucc, add_comm]
      exact congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun _ _ ↦ by simp [e, Fin.init])
    have hinner (y : Fin n → ℝ) : ∫⁻ z : ℝ, F1 (z, y) ∂gaussianReal 0 1 =
        (∫⁻ z : ℝ, F2 (z, y - Fin.init v) ∂gaussianReal 0 1) *
          ENNReal.ofReal (Real.exp (∑ j : Fin n, (Fin.init v j * y j - Fin.init v j ^ 2 / 2))) := by
      dsimp only [F1, F2]; simp_rw [hsub_e, hsum_e, ← mul_assoc]
      have hg_y : Measurable fun z : ℝ ↦ f (e.symm (z - v (Fin.last n), y - Fin.init v)) *
          ENNReal.ofReal (Real.exp (v (Fin.last n) * z - v (Fin.last n) ^ 2 / 2)) :=
        ((hf.comp e.symm.measurable).comp
          ((measurable_id.sub_const _).prodMk measurable_const)).mul (by fun_prop)
      rw [lintegral_mul_const _ hg_y]; congr 1
      exact lintegral_gaussianReal_shift (v (Fin.last n))
        ((hf.comp e.symm.measurable).comp (measurable_id.prodMk measurable_const))
    simp_rw [hinner]
    exact lintegral_pi_fin_gaussianReal_shift n (Fin.init v)
      (Measurable.lintegral_prod_left (f := fun z y ↦ F2 (z, y)) hF2)

private lemma lintegral_siteGaussianMeasure_shift {Γ : Type*} [Fintype Γ] (v : Γ → ℝ)
    {f : (Γ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ : Γ → ℝ, f (φ - v) * ENNReal.ofReal (Real.exp (∑ j : Γ, (v j * φ j - v j ^ 2 / 2)))
        ∂(siteGaussianMeasure Γ) = ∫⁻ φ : Γ → ℝ, f φ ∂(siteGaussianMeasure Γ) := by
  let e : Fin (Fintype.card Γ) ≃ Γ := (Fintype.equivFin Γ).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : Γ ↦ ℝ) e
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (Fintype.card Γ) ↦ gaussianReal 0 1)
      (siteGaussianMeasure Γ) := measurePreserving_piCongrLeft (fun _ : Γ ↦ gaussianReal 0 1) e
  rw [← hmp.lintegral_comp_emb eqv.measurableEmbedding,
    ← hmp.lintegral_comp_emb eqv.measurableEmbedding]
  have heqv (x : Fin (Fintype.card Γ) → ℝ) (j : Γ) : eqv x j = x (e.symm j) := by
    simpa [eqv] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Γ ↦ ℝ) x (e.symm j)
  have hsub (x : Fin (Fintype.card Γ) → ℝ) : eqv x - v = eqv (x - v ∘ e) := by ext j; simp [heqv]
  have hsum (x : Fin (Fintype.card Γ) → ℝ) : ∑ j : Γ, (v j * eqv x j - v j ^ 2 / 2) =
      ∑ i : Fin (Fintype.card Γ), ((v ∘ e) i * x i - (v ∘ e) i ^ 2 / 2) := by
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [heqv]
  simp_rw [hsub, hsum]
  exact lintegral_pi_fin_gaussianReal_shift (Fintype.card Γ) (v ∘ e) (hf.comp eqv.measurable)

private lemma lintegral_prod_shift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {dx : X → X} {dy : Y → Y} {wx : X → ℝ≥0∞}
    {wy : Y → ℝ≥0∞} (hdx : Measurable dx) (hdy : Measurable dy) (hwx : Measurable wx)
    (hwy : Measurable wy)
    (hX : ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ x, g (dx x) * wx x ∂μ = ∫⁻ x, g x ∂μ)
    (hY : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ y, g (dy y) * wy y ∂ν = ∫⁻ y, g y ∂ν)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : X × Y, f (dx p.1, dy p.2) * (wx p.1 * wy p.2) ∂(μ.prod ν) =
      ∫⁻ p : X × Y, f p ∂(μ.prod ν) := by
  let H : X × Y → ℝ≥0∞ := fun p ↦ f (dx p.1, dy p.2) * (wx p.1 * wy p.2)
  have hH : Measurable H :=
    (hf.comp ((hdx.comp measurable_fst).prodMk (hdy.comp measurable_snd))).mul
      ((hwx.comp measurable_fst).mul (hwy.comp measurable_snd))
  rw [lintegral_prod H hH.aemeasurable, lintegral_prod f hf.aemeasurable]
  have hinner (x : X) : ∫⁻ y : Y, H (x, y) ∂ν = (∫⁻ y : Y, f (dx x, y) ∂ν) * wx x := by
    dsimp only [H]
    simp_rw [show ∀ y : Y, f (dx x, dy y) * (wx x * wy y) = (f (dx x, dy y) * wy y) * wx x from
      fun _ ↦ by ring]
    have hfx : Measurable fun y : Y ↦ f (dx x, y) := hf.comp (measurable_const.prodMk measurable_id)
    have hfy : Measurable fun y : Y ↦ f (dx x, dy y) * wy y := (hfx.comp hdy).mul hwy
    rw [lintegral_mul_const (wx x) hfy]; congr 1; exact hY _ hfx
  simp_rw [hinner]
  exact hX (fun x ↦ ∫⁻ y : Y, f (x, y) ∂ν) (Measurable.lintegral_prod_right' (f := f) hf)

private lemma lintegral_hubbardStepMeasure_shift {Γ : Type*} [Fintype Γ] (v : HubbardStepNoise Γ)
    {f : HubbardStepNoise Γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s : HubbardStepNoise Γ, f (s - v) *
        ENNReal.ofReal (Real.exp (hubbardStepInner v s - (1 / 2 : ℝ) * hubbardStepInner v v))
        ∂(hubbardStepMeasure Γ) = ∫⁻ s : HubbardStepNoise Γ, f s ∂(hubbardStepMeasure Γ) := by
  let w (u φ : Γ → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ j : Γ, (u j * φ j - u j ^ 2 / 2)))
  have hw (u : Γ → ℝ) : Measurable (w u) := by dsimp only [w]; fun_prop
  have hm_sub (u : Γ → ℝ) : Measurable fun φ : Γ → ℝ ↦ φ - u :=
    Measurable.of_eval fun _ ↦ by fun_prop
  have hexp (s : HubbardStepNoise Γ) :
      ENNReal.ofReal (Real.exp (hubbardStepInner v s - (1 / 2 : ℝ) * hubbardStepInner v v)) =
        w v.1 s.1 * (w v.2.1 s.2.1 * w v.2.2 s.2.2) := by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; simp only [hubbardStepInner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  have h23 : ∀ g : (Γ → ℝ) × (Γ → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, g (p.1 - v.2.1, p.2 - v.2.2) * (w v.2.1 p.1 * w v.2.2 p.2)
        ∂((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) =
      ∫⁻ p, g p ∂((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) :=
    fun _ hg ↦ lintegral_prod_shift (hm_sub v.2.1) (hm_sub v.2.2) (hw v.2.1) (hw v.2.2)
      (fun _ ↦ lintegral_siteGaussianMeasure_shift v.2.1)
      (fun _ ↦ lintegral_siteGaussianMeasure_shift v.2.2) hg
  exact lintegral_prod_shift (hm_sub v.1)
    (((hm_sub v.2.1).comp measurable_fst).prodMk ((hm_sub v.2.2).comp measurable_snd))
    (hw v.1) (((hw v.2.1).comp measurable_fst).mul ((hw v.2.2).comp measurable_snd))
    (fun _ ↦ lintegral_siteGaussianMeasure_shift v.1) h23 hf

private lemma hubbardQMCMeasure_eq_raw (Γ : Type*) [Fintype Γ] (n : ℕ) :
    hubbardQMCMeasure Γ n = Measure.pi (fun _ : Fin n ↦ hubbardStepMeasure Γ) := rfl

/-- Pushing forward the Doléans–Dade weighted Gaussian path measure along the adapted Girsanov
map `hubbardGirsanovMap b dt` recovers the standard product Gaussian path measure
`hubbardQMCMeasure Γ k`. -/
theorem hubbardGirsanov_map_withDensity {Γ : Type*} [Fintype Γ] {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ {k : ℕ} {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ},
      (∀ ℓ, Measurable (b ℓ)) →
      ((hubbardQMCMeasure Γ k).withDensity
        (fun ω ↦ ENNReal.ofReal (hubbardStochasticExp b dt ω))).map (hubbardGirsanovMap b dt) =
        hubbardQMCMeasure Γ k
  | 0, b, _ => by
    rw [show hubbardGirsanovMap b dt = id from funext fun _ ↦ funext fun i ↦ i.elim0,
      show (fun ω : HubbardPathNoise Γ 0 ↦ ENNReal.ofReal (hubbardStochasticExp b dt ω)) = 1 from
        funext fun _ ↦ by simp [hubbardStochasticExp_apply], withDensity_one, Measure.map_id]
  | k + 1, b, hb => by
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ HubbardStepNoise Γ) (Fin.last k)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ hubbardStepMeasure Γ) (Fin.last k)
    let b' : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ := fun ℓ ↦ b ℓ.castSucc
    have hb' : ∀ ℓ, Measurable (b' ℓ) := fun ℓ ↦ hb ℓ.castSucc
    have hm_map := measurable_hubbardGirsanovMap hb dt
    have hm_exp := ENNReal.measurable_ofReal.comp (measurable_hubbardStochasticExp hb dt)
    ext s hs
    rw [Measure.map_apply hm_map hs, withDensity_apply _ (hm_map hs),
      ← lintegral_indicator (hm_map hs), hubbardQMCMeasure_eq_raw,
      ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
      ← hmp.symm.measure_preimage_emb e.symm.measurableEmbedding s,
      ← lintegral_indicator_one (e.symm.measurable hs)]
    let F1 : HubbardStepNoise Γ × HubbardPathNoise Γ k → ℝ≥0∞ := fun p ↦
      (hubbardGirsanovMap b dt ⁻¹' s).indicator
        (fun ω ↦ ENNReal.ofReal (hubbardStochasticExp b dt ω)) (e.symm p)
    let F2 : HubbardStepNoise Γ × HubbardPathNoise Γ k → ℝ≥0∞ := (e.symm ⁻¹' s).indicator 1
    have hF1 : Measurable F1 := (hm_exp.indicator (hm_map hs)).comp e.symm.measurable
    have hF2 : Measurable F2 := measurable_const.indicator (e.symm.measurable hs)
    change ∫⁻ p, F1 p ∂((hubbardStepMeasure Γ).prod (hubbardQMCMeasure Γ k)) =
      ∫⁻ p, F2 p ∂((hubbardStepMeasure Γ).prod (hubbardQMCMeasure Γ k))
    rw [lintegral_prod_symm F1 hF1.aemeasurable, lintegral_prod_symm F2 hF2.aemeasurable]
    have hsnoc (z : HubbardStepNoise Γ) (w : HubbardPathNoise Γ k) :
        e.symm (z, w) = Fin.snoc (α := fun _ ↦ HubbardStepNoise Γ) w z := by simp [e]
    have hpref_last (x : HubbardStepNoise Γ) (y : HubbardPathNoise Γ k) :
        pathPrefix (e.symm (x, y)) (Fin.last k).1 (Fin.last k).2.le = y := funext fun i ↦ by
      rw [pathPrefix_apply, hsnoc]; exact Fin.snoc_castSucc (α := fun _ ↦ _) x y ⟨i.1, i.2⟩
    have hpref_cast (x : HubbardStepNoise Γ) (y : HubbardPathNoise Γ k) (j : Fin k) :
        pathPrefix (e.symm (x, y)) j.castSucc.1 j.castSucc.2.le = pathPrefix y j.1 j.2.le :=
      funext fun i ↦ by
        rw [pathPrefix_apply, pathPrefix_apply, hsnoc]
        exact Fin.snoc_castSucc (α := fun _ ↦ _) x y ⟨i.1, lt_of_lt_of_le i.2 j.2.le⟩
    have hmap_e (x : HubbardStepNoise Γ) (y : HubbardPathNoise Γ k) :
        hubbardGirsanovMap b dt (e.symm (x, y)) =
          e.symm (x - Real.sqrt dt • b (Fin.last k) y, hubbardGirsanovMap b' dt y) := by
      funext ℓ; refine Fin.lastCases ?_ (fun _ ↦ ?_) ℓ
      · rw [hubbardGirsanovMap_apply, hpref_last, hsnoc, hsnoc, Fin.snoc_last, Fin.snoc_last]
      · rw [hubbardGirsanovMap_apply, hpref_cast, hsnoc, hsnoc, Fin.snoc_castSucc,
          Fin.snoc_castSucc, hubbardGirsanovMap_apply]
    have hexp_e (x : HubbardStepNoise Γ) (y : HubbardPathNoise Γ k) :
        ENNReal.ofReal (hubbardStochasticExp b dt (e.symm (x, y))) =
          ENNReal.ofReal (Real.exp (hubbardStepInner (Real.sqrt dt • b (Fin.last k) y) x -
            (1 / 2 : ℝ) * hubbardStepInner (Real.sqrt dt • b (Fin.last k) y)
              (Real.sqrt dt • b (Fin.last k) y))) *
          ENNReal.ofReal (hubbardStochasticExp b' dt y) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hubbardStochasticExp_apply,
        hubbardStochasticExp_apply, ← Real.exp_add]
      congr 2; rw [Fin.sum_univ_castSucc, add_comm]; congr 1
      · rw [show e.symm (x, y) (Fin.last k) = x by rw [hsnoc, Fin.snoc_last], hpref_last]
        simp only [hubbardStepInner_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; nth_rw 2 [← Real.mul_self_sqrt hdt]; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show e.symm (x, y) j.castSucc = y j by rw [hsnoc, Fin.snoc_castSucc], hpref_cast]
    have hinner (y : HubbardPathNoise Γ k) :
        ∫⁻ x : HubbardStepNoise Γ, F1 (x, y) ∂(hubbardStepMeasure Γ) =
          (∫⁻ x : HubbardStepNoise Γ, F2 (x, hubbardGirsanovMap b' dt y)
              ∂(hubbardStepMeasure Γ)) * ENNReal.ofReal (hubbardStochasticExp b' dt y) := by
      have hrewrite (x : HubbardStepNoise Γ) :
          F1 (x, y) = (F2 (x - Real.sqrt dt • b (Fin.last k) y, hubbardGirsanovMap b' dt y) *
            ENNReal.ofReal (Real.exp (hubbardStepInner (Real.sqrt dt • b (Fin.last k) y) x -
              (1 / 2 : ℝ) * hubbardStepInner (Real.sqrt dt • b (Fin.last k) y)
                (Real.sqrt dt • b (Fin.last k) y)))) *
            ENNReal.ofReal (hubbardStochasticExp b' dt y) := by
        dsimp only [F1, F2]; by_cases hx : hubbardGirsanovMap b dt (e.symm (x, y)) ∈ s
        · have hx' : (x - Real.sqrt dt • b (Fin.last k) y, hubbardGirsanovMap b' dt y) ∈
              e.symm ⁻¹' s := by rwa [Set.mem_preimage, ← hmap_e]
          simp only [Set.mem_preimage, hx, Set.indicator_of_mem, hx', Pi.one_apply, one_mul,
            hexp_e]
        · have hx' : (x - Real.sqrt dt • b (Fin.last k) y, hubbardGirsanovMap b' dt y) ∉
              e.symm ⁻¹' s := by rwa [Set.mem_preimage, ← hmap_e]
          simp only [Set.mem_preimage, hx, not_false_eq_true, Set.indicator_of_notMem, hx',
            zero_mul]
      simp_rw [hrewrite]
      have hm_f : Measurable fun x : HubbardStepNoise Γ ↦ F2 (x, hubbardGirsanovMap b' dt y) :=
        hF2.comp (measurable_id.prodMk measurable_const)
      have hm_g : Measurable fun x : HubbardStepNoise Γ ↦
          F2 (x - Real.sqrt dt • b (Fin.last k) y, hubbardGirsanovMap b' dt y) *
            ENNReal.ofReal (Real.exp (hubbardStepInner (Real.sqrt dt • b (Fin.last k) y) x -
              (1 / 2 : ℝ) * hubbardStepInner (Real.sqrt dt • b (Fin.last k) y)
                (Real.sqrt dt • b (Fin.last k) y))) :=
        (hm_f.comp (measurable_step_sub.comp (measurable_id.prodMk measurable_const))).mul
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_hubbardStepInner.comp (measurable_const.prodMk measurable_id)).sub
              measurable_const)))
      rw [lintegral_mul_const _ hm_g]; congr 1
      exact lintegral_hubbardStepMeasure_shift (Real.sqrt dt • b (Fin.last k) y) hm_f
    simp_rw [hinner]
    let g : HubbardPathNoise Γ k → ℝ≥0∞ := fun y ↦
      ∫⁻ x : HubbardStepNoise Γ, F2 (x, y) ∂(hubbardStepMeasure Γ)
    have hg : Measurable g := Measurable.lintegral_prod_left (f := fun x y ↦ F2 (x, y)) hF2
    have hm_exp' : Measurable fun y ↦ ENNReal.ofReal (hubbardStochasticExp b' dt y) :=
      ENNReal.measurable_ofReal.comp (measurable_hubbardStochasticExp hb' dt)
    have hm_gmap : Measurable fun y ↦ g (hubbardGirsanovMap b' dt y) :=
      hg.comp (measurable_hubbardGirsanovMap hb' dt)
    calc ∫⁻ y, g (hubbardGirsanovMap b' dt y) *
            ENNReal.ofReal (hubbardStochasticExp b' dt y) ∂(hubbardQMCMeasure Γ k)
        = ∫⁻ y, g (hubbardGirsanovMap b' dt y) ∂((hubbardQMCMeasure Γ k).withDensity
            (fun y ↦ ENNReal.ofReal (hubbardStochasticExp b' dt y))) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hm_exp' hm_gmap]
          exact lintegral_congr fun _ ↦ mul_comm _ _
      _ = ∫⁻ y, g y ∂(((hubbardQMCMeasure Γ k).withDensity
            (fun y ↦ ENNReal.ofReal (hubbardStochasticExp b' dt y))).map
              (hubbardGirsanovMap b' dt)) :=
          (lintegral_map hg (measurable_hubbardGirsanovMap hb' dt)).symm
      _ = ∫⁻ y, g y ∂(hubbardQMCMeasure Γ k) := by rw [hubbardGirsanov_map_withDensity hdt hb']

/-- Multi-step adapted real Girsanov integral transformation on `hubbardQMCMeasure Γ k`:
for any measurable adapted real drift `b`, $dt \ge 0$, and complex observable $F$,
$\int F(\omega)\,Z_{\mathrm{DD}}(\omega)\,dP_k(\omega) =
\int F(\Phi^{-1}(\tilde{\omega}))\,dP_k(\tilde{\omega})$. -/
theorem integral_hubbardGirsanov {Γ : Type*} [Fintype Γ] {k : ℕ}
    {b : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → HubbardStepNoise Γ}
    (hb : ∀ ℓ, Measurable (b ℓ)) {dt : ℝ} (hdt : 0 ≤ dt) (F : HubbardPathNoise Γ k → ℂ) :
    ∫ ω, F ω * (hubbardStochasticExp b dt ω : ℂ) ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, F (hubbardGirsanovInv b dt ωt) ∂(hubbardQMCMeasure Γ k) := by
  let e : HubbardPathNoise Γ k ≃ᵐ HubbardPathNoise Γ k :=
    { toFun := hubbardGirsanovMap b dt, invFun := hubbardGirsanovInv b dt
      left_inv := hubbardGirsanovInv_map b dt, right_inv := hubbardGirsanovMap_inv b dt
      measurable_toFun := measurable_hubbardGirsanovMap hb dt
      measurable_invFun := measurable_hubbardGirsanovInv hb dt }
  let w : HubbardPathNoise Γ k → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (hubbardStochasticExp b dt ω)
  have hm_exp : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_hubbardStochasticExp hb dt)
  have h1 : ∫ ω, F ω * (hubbardStochasticExp b dt ω : ℂ) ∂(hubbardQMCMeasure Γ k) =
      ∫ ω, F ω ∂((hubbardQMCMeasure Γ k).withDensity w) := by
    rw [integral_withDensity_eq_integral_toReal_smul hm_exp
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [w]
      rw [ENNReal.toReal_ofReal (by rw [hubbardStochasticExp_apply]; positivity),
        Complex.real_smul, mul_comm])
  have h2 : ∫ ωt, F (e.symm ωt) ∂(((hubbardQMCMeasure Γ k).withDensity w).map e) =
      ∫ ω, F ω ∂((hubbardQMCMeasure Γ k).withDensity w) := by
    rw [e.measurableEmbedding.integral_map]; simp_rw [MeasurableEquiv.symm_apply_apply]
  rw [h1, ← h2, show (e : HubbardPathNoise Γ k → HubbardPathNoise Γ k) =
    hubbardGirsanovMap b dt from rfl, hubbardGirsanov_map_withDensity hdt hb]; rfl

private lemma hsNu_eq_raw (w εu : ℝ) :
    hsNu w εu = if εu = 1 then (Real.sqrt w : ℂ) else -Complex.I * (Real.sqrt w : ℂ) := rfl

private lemma hsNu_zero (εu : ℝ) : hsNu 0 εu = 0 := by rw [hsNu_eq_raw]; split_ifs <;> simp

/-- Real-valuedness of the three Girsanov channel shifts
$\frac{i}{4}\sqrt{u}\,\mathrm{Tr}[G (D_j, E_j, F_j)]$ on
$G = -i\,\mathrm{realPack}(\rho, F^a, F^b)$ when $w_3 = 0$ and $\varepsilon_1 = \varepsilon_2 =
\varepsilon_u$ under the canonical branch `(hsSqrtU, hsNu)`. -/
theorem girsanovShift_realPack_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (u w₁ w₂ εu : ℝ) (ρ Fa Fb : Matrix (SpinSite Γ) (SpinSite Γ) ℝ)
    (hFa : Faᵀ = -Fa) (hFb : Fbᵀ = -Fb) (ε₃ : ℂ) (j : Γ) :
    let G5 := -Complex.I • realPack ρ Fa Fb
    ((Complex.I / 4) * hsSqrtU u εu * (G5 * chanD (hsNu w₁ εu) (εu : ℂ) j).trace =
      (((1 / 2 : ℝ) * Real.sqrt (|u| * w₁) *
        (εu * ρ (.down, j) (.down, j) - ρ (.up, j) (.up, j)) : ℝ) : ℂ)) ∧
    ((Complex.I / 4) * hsSqrtU u εu * (G5 * chanE (hsNu w₂ εu) (εu : ℂ) j).trace =
      ((-(1 / 2 : ℝ) * Real.sqrt (|u| * w₂) *
        (ρ (.up, j) (.down, j) + εu * ρ (.down, j) (.up, j)) : ℝ) : ℂ)) ∧
    ((Complex.I / 4) * hsSqrtU u εu * (G5 * chanF (hsNu 0 εu) ε₃ j).trace = 0) := by
  intro G5
  have hG5 : G5ᵀ = -G5 := by
    simp only [G5, Matrix.transpose_smul, realPack_transpose hFa hFb, smul_neg]
  have hsub (σ τ : Spin) : subBlock G5 0 σ 1 τ j j = -Complex.I * (ρ (σ, j) (τ, j) : ℂ) := by
    simp [G5, subBlock_apply, realPack_def]
  have hprod (w : ℝ) : hsSqrtU u εu * hsNu w εu = (Real.sqrt (|u| * w) : ℂ) := by
    rw [hsSqrtU_mul_hsNu, Real.sqrt_mul (abs_nonneg u)]
  refine ⟨?_, ?_, ?_⟩
  · rw [(trace_mul_chan (hsNu w₁ εu) (εu : ℂ) j hG5).1, hsub .down .down, hsub .up .up]
    calc (Complex.I / 4) * hsSqrtU u εu * (2 * hsNu w₁ εu * ((εu : ℂ) *
            (-Complex.I * (ρ (.down, j) (.down, j) : ℂ)) -
            -Complex.I * (ρ (.up, j) (.up, j) : ℂ)))
        = -(Complex.I ^ 2) * (1 / 2 : ℂ) * (hsSqrtU u εu * hsNu w₁ εu) *
          ((εu : ℂ) * (ρ (.down, j) (.down, j) : ℂ) - (ρ (.up, j) (.up, j) : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq, hprod w₁]; push_cast; ring
  · rw [(trace_mul_chan (hsNu w₂ εu) (εu : ℂ) j hG5).2.1, hsub .up .down, hsub .down .up]
    calc (Complex.I / 4) * hsSqrtU u εu * (-2 * hsNu w₂ εu *
            (-Complex.I * (ρ (.up, j) (.down, j) : ℂ) +
              (εu : ℂ) * (-Complex.I * (ρ (.down, j) (.up, j) : ℂ))))
        = Complex.I ^ 2 * (1 / 2 : ℂ) * (hsSqrtU u εu * hsNu w₂ εu) *
          ((ρ (.up, j) (.down, j) : ℂ) + (εu : ℂ) * (ρ (.down, j) (.up, j) : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq, hprod w₂]; push_cast; ring
  · rw [(trace_mul_chan (hsNu 0 εu) ε₃ j hG5).2.2, hsNu_zero]; simp

/-- Adapted real Girsanov drift on `HubbardPathNoise Γ k` when $w_3 = 0$ and
$\varepsilon_1 = \varepsilon_2 = \varepsilon_u$, evaluated along an adapted trajectory `S` of real
block matrices. -/
noncomputable def prop51RealDrift {Γ : Type*} {k : ℕ} (u w₁ w₂ εu : ℝ)
    (S : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → RealBlocks Γ) (ℓ : Fin k)
    (pref : HubbardPathNoise Γ ℓ.1) : HubbardStepNoise Γ :=
  let ρ := (S ℓ pref).rho
  (fun j ↦ (1 / 2 : ℝ) * Real.sqrt (|u| * w₁) *
      (εu * ρ (.down, j) (.down, j) - ρ (.up, j) (.up, j)),
   fun j ↦ -(1 / 2 : ℝ) * Real.sqrt (|u| * w₂) *
      (ρ (.up, j) (.down, j) + εu * ρ (.down, j) (.up, j)), fun _ ↦ 0)
@[simp] theorem prop51RealDrift_apply {Γ : Type*} {k : ℕ} (u w₁ w₂ εu : ℝ)
    (S : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → RealBlocks Γ) (ℓ : Fin k)
    (pref : HubbardPathNoise Γ ℓ.1) :
    prop51RealDrift u w₁ w₂ εu S ℓ pref =
      (fun j ↦ (1 / 2 : ℝ) * Real.sqrt (|u| * w₁) *
          (εu * (S ℓ pref).rho (.down, j) (.down, j) - (S ℓ pref).rho (.up, j) (.up, j)),
       fun j ↦ -(1 / 2 : ℝ) * Real.sqrt (|u| * w₂) *
          ((S ℓ pref).rho (.up, j) (.down, j) + εu * (S ℓ pref).rho (.down, j) (.up, j)),
       fun _ ↦ 0) := by unfold prop51RealDrift; rfl
theorem prop51RealDrift_def {Γ : Type*} {k : ℕ} (u w₁ w₂ εu : ℝ)
    (S : (ℓ : Fin k) → HubbardPathNoise Γ ℓ.1 → RealBlocks Γ) :
    prop51RealDrift u w₁ w₂ εu S = fun ℓ pref ↦
      (fun j ↦ (1 / 2 : ℝ) * Real.sqrt (|u| * w₁) *
          (εu * (S ℓ pref).rho (.down, j) (.down, j) - (S ℓ pref).rho (.up, j) (.up, j)),
       fun j ↦ -(1 / 2 : ℝ) * Real.sqrt (|u| * w₂) *
          ((S ℓ pref).rho (.up, j) (.down, j) + εu * (S ℓ pref).rho (.down, j) (.up, j)),
       fun _ ↦ 0) := funext fun ℓ ↦ funext (prop51RealDrift_apply u w₁ w₂ εu S ℓ)

end MeasureGirsanov

/-! ### Section 3: Complex Holomorphic Gaussian Shift (Proposition 5.1 for Complex Channels) -/

section ComplexGaussianShift

private lemma siteGaussianMeasure_eq_raw (Γ : Type*) [Fintype Γ] :
    siteGaussianMeasure Γ = Measure.pi (fun _ : Γ ↦ gaussianReal 0 1) := rfl

private lemma hubbardStepMeasure_eq_raw (Γ : Type*) [Fintype Γ] :
    hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl

private lemma integrable_finset_sum_loc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_loc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s)) (integrable_finset_sum_loc s hs), ih hs]

private lemma mem_interior_integrableExpSet_gaussianReal (z : ℂ) :
    z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial

private lemma complexMGF_gaussianReal_std (z : ℂ) :
    ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂(gaussianReal 0 1) = Complex.exp (z ^ 2 / 2) := by
  simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z

private lemma integrable_cexp_shift_gaussianReal (a c : ℂ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (a * ((x : ℂ) - c)) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2))
      (gaussianReal 0 1) := by
  refine ((integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_gaussianReal (a + c)) 0).const_mul
    (Complex.exp (-a * c - c ^ 2 / 2))).congr (.of_forall fun _ ↦ ?_)
  dsimp only [id_eq]; rw [pow_zero, one_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

/-- Holomorphic single-variable Gaussian shift for exponential functionals on `gaussianReal 0 1`:
for arbitrary complex frequency $a \in \mathbb{C}$ and complex shift $c \in \mathbb{C}$,
$\int_{\mathbb{R}} e^{a(x - c)} e^{c x - c^2 / 2}\,dN(0,1)(x) =
\int_{\mathbb{R}} e^{a x}\,dN(0,1)(x)$. -/
theorem integral_cexp_gaussianReal_complex_shift (a c : ℂ) :
    ∫ x : ℝ, Complex.exp (a * ((x : ℂ) - c)) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)
        ∂(gaussianReal 0 1) = ∫ x : ℝ, Complex.exp (a * (x : ℂ)) ∂(gaussianReal 0 1) := by
  rw [show (fun x : ℝ ↦ Complex.exp (a * ((x : ℂ) - c)) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)) =
      fun x : ℝ ↦ Complex.exp (-a * c - c ^ 2 / 2) * Complex.exp ((a + c) * (x : ℂ)) from
    funext fun _ ↦ by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring,
    integral_const_mul, complexMGF_gaussianReal_std, complexMGF_gaussianReal_std,
    ← Complex.exp_add]; congr 1; ring

private noncomputable def gaussMomentExp (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ k * Complex.exp (z * (x : ℂ)) ∂(gaussianReal 0 1)
private lemma gaussMomentExp_zero (z : ℂ) : gaussMomentExp 0 z = Complex.exp (z ^ 2 / 2) := by
  simpa [gaussMomentExp] using complexMGF_gaussianReal_std z
private lemma hasDerivAt_gaussMomentExp (k : ℕ) (z : ℂ) :
    HasDerivAt (gaussMomentExp k) (gaussMomentExp (k + 1) z) z :=
  hasDerivAt_integral_pow_mul_exp (mem_interior_integrableExpSet_gaussianReal z) k

private lemma gaussMomentExp_one (z : ℂ) : gaussMomentExp 1 z = z * gaussMomentExp 0 z := by
  have hd0 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2)) (z * Complex.exp (z ^ 2 / 2)) z :=
    (((hasDerivAt_pow 2 z).div_const (2 : ℂ)).cexp).congr_deriv (by push_cast; ring)
  rw [(hasDerivAt_gaussMomentExp 0 z).unique
    (hd0.congr_of_eventuallyEq (.of_forall gaussMomentExp_zero)), gaussMomentExp_zero]

private lemma gaussMomentExp_succ_succ :
    ∀ (k : ℕ) (z : ℂ), gaussMomentExp (k + 2) z =
      z * gaussMomentExp (k + 1) z + ((k + 1 : ℕ) : ℂ) * gaussMomentExp k z
  | 0, z => by
    have hd := ((hasDerivAt_id z).mul (hasDerivAt_gaussMomentExp 0 z)).congr_of_eventuallyEq
      (.of_forall gaussMomentExp_one)
    dsimp only [id_eq] at hd; rw [(hasDerivAt_gaussMomentExp 1 z).unique hd]; push_cast; ring
  | k + 1, z => by
    have hd := (((hasDerivAt_id z).mul (hasDerivAt_gaussMomentExp (k + 1) z)).add
      ((hasDerivAt_gaussMomentExp k z).const_mul ((k + 1 : ℕ) : ℂ))).congr_of_eventuallyEq
      (.of_forall (gaussMomentExp_succ_succ k))
    dsimp only [id_eq] at hd; rw [(hasDerivAt_gaussMomentExp (k + 2) z).unique hd]; push_cast; ring

private lemma integrable_pow_cexp_shift (n : ℕ) (c : ℂ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * Complex.exp (c * (x : ℂ) - c ^ 2 / 2))
      (gaussianReal 0 1) := by
  refine ((integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_gaussianReal c) n).const_mul
    (Complex.exp (-c ^ 2 / 2))).congr (.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  rw [show c * (x : ℂ) - c ^ 2 / 2 = -c ^ 2 / 2 + c * (x : ℂ) by ring, Complex.exp_add]; ring

private lemma integrable_poly_cexp_shift (Q : Polynomial ℂ) (c : ℂ) :
    Integrable (fun x : ℝ ↦ Q.eval (x : ℂ) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2))
      (gaussianReal 0 1) := by
  refine (integrable_finset_sum_loc (Finset.range (Q.natDegree + 1)) fun i _ ↦
    (integrable_pow_cexp_shift i c).const_mul (Q.coeff i)).congr (.of_forall fun _ ↦ ?_)
  dsimp only; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

private lemma integral_pow_cexp_shift_eq (k : ℕ) (c : ℂ) :
    ∫ x : ℝ, (x : ℂ) ^ k * Complex.exp (c * (x : ℂ) - c ^ 2 / 2) ∂(gaussianReal 0 1) =
      Complex.exp (-c ^ 2 / 2) * gaussMomentExp k c := by
  rw [show (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)) =
      fun x : ℝ ↦ Complex.exp (-c ^ 2 / 2) * ((x : ℂ) ^ k * Complex.exp (c * (x : ℂ))) from
    funext fun x ↦ by
      rw [show c * (x : ℂ) - c ^ 2 / 2 = -c ^ 2 / 2 + c * (x : ℂ) by ring, Complex.exp_add]; ring,
    integral_const_mul]; rfl

private lemma stein_polynomial_cexp_shift (c : ℂ) (Q : Polynomial ℂ) :
    ∫ x : ℝ, ((x : ℂ) - c) * Q.eval (x : ℂ) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)
        ∂(gaussianReal 0 1) =
      ∫ x : ℝ, Q.derivative.eval (x : ℂ) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)
        ∂(gaussianReal 0 1) := by
  let w (x : ℝ) := Complex.exp (c * (x : ℂ) - c ^ 2 / 2)
  refine Polynomial.induction_on' Q (fun p q hp hq ↦ ?_) (fun k a ↦ ?_)
  · have hmul (r : Polynomial ℂ) : Integrable (fun x : ℝ ↦ ((x : ℂ) - c) * r.eval (x : ℂ) * w x)
        (gaussianReal 0 1) := (integrable_poly_cexp_shift ((Polynomial.X - Polynomial.C c) * r)
          c).congr (.of_forall fun _ ↦ by simp [w])
    rw [show (fun x : ℝ ↦ ((x : ℂ) - c) * (p + q).eval (x : ℂ) * w x) =
        fun x : ℝ ↦ ((x : ℂ) - c) * p.eval (x : ℂ) * w x + ((x : ℂ) - c) * q.eval (x : ℂ) * w x
        from funext fun _ ↦ by rw [Polynomial.eval_add]; ring,
      show (fun x : ℝ ↦ (p + q).derivative.eval (x : ℂ) * w x) =
        fun x : ℝ ↦ p.derivative.eval (x : ℂ) * w x + q.derivative.eval (x : ℂ) * w x from
        funext fun _ ↦ by rw [Polynomial.derivative_add, Polynomial.eval_add]; ring,
      integral_add (hmul p) (hmul q), integral_add (integrable_poly_cexp_shift p.derivative c)
        (integrable_poly_cexp_shift q.derivative c), hp, hq]
  · cases k with
    | zero =>
      rw [Polynomial.derivative_monomial, Nat.cast_zero, mul_zero, map_zero,
        show (fun x : ℝ ↦ ((x : ℂ) - c) * (Polynomial.monomial 0 a).eval (x : ℂ) * w x) =
          fun x : ℝ ↦ a * ((x : ℂ) ^ 1 * w x) - (a * c) * ((x : ℂ) ^ 0 * w x) from
          funext fun _ ↦ by simp; ring,
        integral_sub ((integrable_pow_cexp_shift 1 c).const_mul _)
          ((integrable_pow_cexp_shift 0 c).const_mul _),
        integral_const_mul, integral_const_mul, integral_pow_cexp_shift_eq 1 c,
        integral_pow_cexp_shift_eq 0 c, gaussMomentExp_one]; simp; ring
    | succ k =>
      rw [show (fun x : ℝ ↦ ((x : ℂ) - c) * (Polynomial.monomial (k + 1) a).eval (x : ℂ) * w x) =
          fun x : ℝ ↦ a * ((x : ℂ) ^ (k + 2) * w x) - (a * c) * ((x : ℂ) ^ (k + 1) * w x) from
          funext fun _ ↦ by simp [pow_succ]; ring,
        show (fun x : ℝ ↦ (Polynomial.monomial (k + 1) a).derivative.eval (x : ℂ) * w x) =
          fun x : ℝ ↦ (a * ((k + 1 : ℕ) : ℂ)) * ((x : ℂ) ^ k * w x) from
          funext fun _ ↦ by rw [Polynomial.derivative_monomial]; simp; ring,
        integral_sub ((integrable_pow_cexp_shift (k + 2) c).const_mul _)
          ((integrable_pow_cexp_shift (k + 1) c).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_pow_cexp_shift_eq (k + 2) c, integral_pow_cexp_shift_eq (k + 1) c,
        integral_pow_cexp_shift_eq k c, gaussMomentExp_succ_succ k c]; ring

private lemma integrable_pow_shift_cexp_gaussianReal (n : ℕ) (c : ℂ) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) - c) ^ n * Complex.exp (c * (x : ℂ) - c ^ 2 / 2))
      (gaussianReal 0 1) :=
  (integrable_poly_cexp_shift ((Polynomial.X - Polynomial.C c) ^ n) c).congr
    (.of_forall fun _ ↦ by simp)

/-- Holomorphic monomial Gaussian shift on `gaussianReal 0 1`: for any degree $n \in \mathbb{N}$
and arbitrary complex shift $c \in \mathbb{C}$,
$\int_{\mathbb{R}} (x - c)^n e^{c x - c^2 / 2}\,dN(0,1)(x) =
\int_{\mathbb{R}} x^n\,dN(0,1)(x)$. -/
theorem integral_pow_gaussianReal_complex_shift :
    ∀ (n : ℕ) (c : ℂ),
      ∫ x : ℝ, ((x : ℂ) - c) ^ n * Complex.exp (c * (x : ℂ) - c ^ 2 / 2) ∂(gaussianReal 0 1) =
        ∫ x : ℝ, (x : ℂ) ^ n ∂(gaussianReal 0 1)
  | 0, c => by
    have h0 := integral_pow_cexp_shift_eq 0 c; simp only [pow_zero] at h0 ⊢
    rw [h0, gaussMomentExp_zero, ← Complex.exp_add, show -c ^ 2 / 2 + c ^ 2 / 2 = 0 by ring,
      Complex.exp_zero]; simp [measureReal_def]
  | 1, c => by
    have h := stein_polynomial_cexp_shift c 1; have h0 := stein_polynomial_cexp_shift 0 1
    simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
      zero_mul, integral_zero] at h h0; simpa using h.trans h0.symm
  | n + 2, c => by
    have hrec (z : ℂ) : ∫ x : ℝ, ((x : ℂ) - z) ^ (n + 2) * Complex.exp (z * (x : ℂ) - z ^ 2 / 2)
          ∂(gaussianReal 0 1) = ((n + 1 : ℕ) : ℂ) * ∫ x : ℝ, ((x : ℂ) - z) ^ n *
          Complex.exp (z * (x : ℂ) - z ^ 2 / 2) ∂(gaussianReal 0 1) := by
      have hs := stein_polynomial_cexp_shift z ((Polynomial.X - Polynomial.C z) ^ (n + 1))
      rw [← integral_const_mul]
      refine (integral_congr_ae (.of_forall fun _ ↦ ?_)).trans
        (hs.trans (integral_congr_ae (.of_forall fun _ ↦ ?_)))
      · simp [pow_succ']
      · rw [Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C]; simp [mul_assoc]
    rw [hrec c, integral_pow_gaussianReal_complex_shift n c]; simpa using (hrec 0).symm

/-- Holomorphic univariate polynomial Gaussian shift on `gaussianReal 0 1`: for any
$P \in \mathbb{C}[X]$ and arbitrary complex shift $c \in \mathbb{C}$,
$\int_{\mathbb{R}} P(x - c)\,e^{c x - c^2 / 2}\,dN(0,1)(x) =
\int_{\mathbb{R}} P(x)\,dN(0,1)(x)$. -/
theorem integral_polynomial_gaussianReal_complex_shift (P : Polynomial ℂ) (c : ℂ) :
    ∫ x : ℝ, P.eval ((x : ℂ) - c) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, P.eval (x : ℂ) ∂(gaussianReal 0 1) := by
  have hint0 (i : ℕ) : Integrable (fun x : ℝ ↦ (x : ℂ) ^ i) (gaussianReal 0 1) := by
    simpa using integrable_pow_shift_cexp_gaussianReal i 0
  rw [show (fun x : ℝ ↦ P.eval ((x : ℂ) - c) * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * (((x : ℂ) - c) ^ i * Complex.exp (c * (x : ℂ) - c ^ 2 / 2)) from
      funext fun _ ↦ by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    show (fun x : ℝ ↦ P.eval (x : ℂ)) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (x : ℂ) ^ i from
      funext fun x ↦ Polynomial.eval_eq_sum_range (x : ℂ),
    integral_finset_sum_loc _ fun i _ ↦ (integrable_pow_shift_cexp_gaussianReal i c).const_mul _,
    integral_finset_sum_loc _ fun i _ ↦ (hint0 i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_pow_gaussianReal_complex_shift i c]

/-- Holomorphic multivariate polynomial Gaussian shift on a finite product of standard Gaussians
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`: for any $P \in \mathbb{C}[\iota]$ and arbitrary
complex shift vector $c : \iota \to \mathbb{C}$,
$\int P(x - c)\,\exp\bigl(\sum_i (c_i x_i - c_i^2 / 2)\bigr)\,dN(0, I)(x) =
\int P(x)\,dN(0, I)(x)$. -/
theorem integral_mvPolynomial_pi_gaussianReal_complex_shift {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℂ) (c : ι → ℂ) :
    ∫ x : ι → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ) - c i) P *
        Complex.exp (∑ i : ι, (c i * (x i : ℂ) - c i ^ 2 / 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x : ι → ℝ, MvPolynomial.eval (fun i ↦ (x i : ℂ)) P
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  have hsupp (Y : ι → ℂ) (d : ι →₀ ℕ) : ∏ i ∈ d.support, Y i ^ d i = ∏ i : ι, Y i ^ d i :=
    Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hint0 (n : ℕ) : Integrable (fun y : ℝ ↦ (y : ℂ) ^ n) (gaussianReal 0 1) := by
    simpa using integrable_pow_shift_cexp_gaussianReal n 0
  rw [show (fun x : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ) - c i) P *
          Complex.exp (∑ i : ι, (c i * (x i : ℂ) - c i ^ 2 / 2))) =
        fun x : ι → ℝ ↦ ∑ d ∈ P.support, P.coeff d *
          ∏ i : ι, (((x i : ℂ) - c i) ^ d i * Complex.exp (c i * (x i : ℂ) - c i ^ 2 / 2)) from
      funext fun _ ↦ by
        rw [MvPolynomial.eval_eq, Complex.exp_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsupp, mul_assoc, Finset.prod_mul_distrib],
    show (fun x : ι → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) P) =
        fun x : ι → ℝ ↦ ∑ d ∈ P.support, P.coeff d * ∏ i : ι, (x i : ℂ) ^ d i from
      funext fun _ ↦ by
        rw [MvPolynomial.eval_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsupp],
    integral_finset_sum_loc _ fun d _ ↦ (Integrable.fintype_prod fun i ↦
      integrable_pow_shift_cexp_gaussianReal (d i) (c i)).const_mul _,
    integral_finset_sum_loc _ fun d _ ↦
      (Integrable.fintype_prod fun i ↦ hint0 (d i)).const_mul _]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_fintype_prod_eq_prod
      (fun i (y : ℝ) ↦ ((y : ℂ) - c i) ^ d i * Complex.exp (c i * (y : ℂ) - c i ^ 2 / 2)),
    integral_fintype_prod_eq_prod (fun i (y : ℝ) ↦ (y : ℂ) ^ d i)]
  exact congrArg (P.coeff d * ·)
    (Finset.prod_congr rfl fun i _ ↦ integral_pow_gaussianReal_complex_shift (d i) (c i))

/-- Complexified embedding of a real single-step noise tuple
$(\phi, \xi, \theta) \in \mathbb{R}^{3|\Gamma|}$ into $\mathbb{C}^{3|\Gamma|}$. -/
def hubbardStepComplexCast {Γ : Type*} (ω : HubbardStepNoise Γ) :
    (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ) :=
  (fun j ↦ (ω.1 j : ℂ), fun j ↦ (ω.2.1 j : ℂ), fun j ↦ (ω.2.2 j : ℂ))
@[simp] theorem hubbardStepComplexCast_apply {Γ : Type*} (ω : HubbardStepNoise Γ) :
    hubbardStepComplexCast ω =
      (fun j ↦ (ω.1 j : ℂ), fun j ↦ (ω.2.1 j : ℂ), fun j ↦ (ω.2.2 j : ℂ)) := by
  unfold hubbardStepComplexCast; rfl
theorem hubbardStepComplexCast_def {Γ : Type*} : hubbardStepComplexCast (Γ := Γ) =
    fun ω ↦ (fun j ↦ (ω.1 j : ℂ), fun j ↦ (ω.2.1 j : ℂ), fun j ↦ (ω.2.2 j : ℂ)) :=
  funext hubbardStepComplexCast_apply

/-- Complex bilinear form on complexified single-step channel vectors
$(a, b) \in \mathbb{C}^{3|\Gamma|} \times \mathbb{C}^{3|\Gamma|}$. -/
def hubbardStepComplexInner {Γ : Type*} [Fintype Γ] (a b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) : ℂ :=
  ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j)
@[simp] theorem hubbardStepComplexInner_apply {Γ : Type*} [Fintype Γ]
    (a b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) :
    hubbardStepComplexInner a b =
      ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j) := by
  unfold hubbardStepComplexInner; rfl
theorem hubbardStepComplexInner_def {Γ : Type*} [Fintype Γ] :
    hubbardStepComplexInner (Γ := Γ) =
      fun a b ↦ ∑ j : Γ, (a.1 j * b.1 j + a.2.1 j * b.2.1 j + a.2.2 j * b.2.2 j) :=
  funext fun a ↦ funext (hubbardStepComplexInner_apply a)

private lemma integrable_cexp_siteGaussianMeasure_shift {Γ : Type*} [Fintype Γ] (a b : Γ → ℂ) :
    Integrable (fun φ : Γ → ℝ ↦
      Complex.exp (∑ j : Γ, a j * ((φ j : ℂ) - b j)) *
        Complex.exp (∑ j : Γ, (b j * (φ j : ℂ) - b j ^ 2 / 2))) (siteGaussianMeasure Γ) := by
  rw [siteGaussianMeasure_eq_raw]
  refine (Integrable.fintype_prod (μ := fun _ : Γ ↦ gaussianReal 0 1)
    (fun j ↦ integrable_cexp_shift_gaussianReal (a j) (b j))).congr (.of_forall fun _ ↦ ?_)
  dsimp only; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]

private lemma integral_cexp_siteGaussianMeasure_shift {Γ : Type*} [Fintype Γ] (a b : Γ → ℂ) :
    ∫ φ : Γ → ℝ, Complex.exp (∑ j : Γ, a j * ((φ j : ℂ) - b j)) *
        Complex.exp (∑ j : Γ, (b j * (φ j : ℂ) - b j ^ 2 / 2)) ∂(siteGaussianMeasure Γ) =
      ∫ φ : Γ → ℝ, Complex.exp (∑ j : Γ, a j * (φ j : ℂ)) ∂(siteGaussianMeasure Γ) := by
  rw [siteGaussianMeasure_eq_raw,
    show (fun φ : Γ → ℝ ↦ Complex.exp (∑ j : Γ, a j * ((φ j : ℂ) - b j)) *
          Complex.exp (∑ j : Γ, (b j * (φ j : ℂ) - b j ^ 2 / 2))) =
        fun φ : Γ → ℝ ↦ ∏ j : Γ,
          (Complex.exp (a j * ((φ j : ℂ) - b j)) * Complex.exp (b j * (φ j : ℂ) - b j ^ 2 / 2)) from
      funext fun _ ↦ by rw [Complex.exp_sum, Complex.exp_sum, Finset.prod_mul_distrib],
    show (fun φ : Γ → ℝ ↦ Complex.exp (∑ j : Γ, a j * (φ j : ℂ))) =
        fun φ : Γ → ℝ ↦ ∏ j : Γ, Complex.exp (a j * (φ j : ℂ)) from
      funext fun _ ↦ Complex.exp_sum _ _,
    integral_fintype_prod_eq_prod (fun j (x : ℝ) ↦
      Complex.exp (a j * ((x : ℂ) - b j)) * Complex.exp (b j * (x : ℂ) - b j ^ 2 / 2)),
    integral_fintype_prod_eq_prod (fun j (x : ℝ) ↦ Complex.exp (a j * (x : ℂ)))]
  exact Finset.prod_congr rfl fun j _ ↦ integral_cexp_gaussianReal_complex_shift (a j) (b j)

private noncomputable def siteShiftExp {Γ : Type*} [Fintype Γ] (u v : Γ → ℂ) (φ : Γ → ℝ) : ℂ :=
  Complex.exp (∑ j : Γ, u j * ((φ j : ℂ) - v j)) *
    Complex.exp (∑ j : Γ, (v j * (φ j : ℂ) - v j ^ 2 / 2))

private lemma cexp_hubbardStep_factor {Γ : Type*} [Fintype Γ]
    (a b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) (ω : HubbardStepNoise Γ) :
    Complex.exp (hubbardStepComplexInner a (hubbardStepComplexCast ω - b)) *
        Complex.exp (hubbardStepComplexInner b (hubbardStepComplexCast ω) -
          (1 / 2 : ℂ) * hubbardStepComplexInner b b) =
      siteShiftExp a.1 b.1 ω.1 *
        (siteShiftExp a.2.1 b.2.1 ω.2.1 * siteShiftExp a.2.2 b.2.2 ω.2.2) := by
  dsimp only [siteShiftExp]
  simp only [hubbardStepComplexInner_apply, hubbardStepComplexCast_apply, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_apply, Finset.mul_sum]
  repeat rw [← Complex.exp_add]
  congr 1; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_cexp_hubbardStepMeasure_shift {Γ : Type*} [Fintype Γ]
    (a b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) :
    Integrable (fun ω : HubbardStepNoise Γ ↦
      Complex.exp (hubbardStepComplexInner a (hubbardStepComplexCast ω - b)) *
        Complex.exp (hubbardStepComplexInner b (hubbardStepComplexCast ω) -
          (1 / 2 : ℂ) * hubbardStepComplexInner b b)) (hubbardStepMeasure Γ) := by
  rw [hubbardStepMeasure_eq_raw]
  exact ((integrable_cexp_siteGaussianMeasure_shift a.1 b.1).mul_prod
    ((integrable_cexp_siteGaussianMeasure_shift a.2.1 b.2.1).mul_prod
      (integrable_cexp_siteGaussianMeasure_shift a.2.2 b.2.2))).congr
    (.of_forall fun ω ↦ (cexp_hubbardStep_factor a b ω).symm)

/-- Holomorphic single-step Gaussian shift on `hubbardStepMeasure Γ` for complex exponential
functionals: for any complex frequency vector $a$ and complex channel shift $b$,
$\int e^{\langle a, \omega - b \rangle}
e^{\langle b, \omega \rangle - \frac{1}{2}\langle b, b \rangle}\,dP(\omega) =
\int e^{\langle a, \omega \rangle}\,dP(\omega)$. -/
theorem integral_cexp_hubbardStepMeasure_complex_shift {Γ : Type*} [Fintype Γ]
    (a b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) :
    ∫ ω : HubbardStepNoise Γ,
        Complex.exp (hubbardStepComplexInner a (hubbardStepComplexCast ω - b)) *
          Complex.exp (hubbardStepComplexInner b (hubbardStepComplexCast ω) -
            (1 / 2 : ℂ) * hubbardStepComplexInner b b) ∂(hubbardStepMeasure Γ) =
      ∫ ω : HubbardStepNoise Γ,
        Complex.exp (hubbardStepComplexInner a (hubbardStepComplexCast ω))
        ∂(hubbardStepMeasure Γ) := by
  let e0 (u : Γ → ℂ) (φ : Γ → ℝ) : ℂ := Complex.exp (∑ j : Γ, u j * (φ j : ℂ))
  have hR (ω : HubbardStepNoise Γ) :
      Complex.exp (hubbardStepComplexInner a (hubbardStepComplexCast ω)) =
        e0 a.1 ω.1 * (e0 a.2.1 ω.2.1 * e0 a.2.2 ω.2.2) := by
    dsimp only [e0]; simp only [hubbardStepComplexInner_apply, hubbardStepComplexCast_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [cexp_hubbardStep_factor a b, hR, hubbardStepMeasure_eq_raw]
  rw [integral_prod_mul (siteShiftExp a.1 b.1)
      (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ siteShiftExp a.2.1 b.2.1 p.1 * siteShiftExp a.2.2 b.2.2 p.2),
    integral_prod_mul (siteShiftExp a.2.1 b.2.1) (siteShiftExp a.2.2 b.2.2),
    integral_prod_mul (e0 a.1) (fun p : (Γ → ℝ) × (Γ → ℝ) ↦ e0 a.2.1 p.1 * e0 a.2.2 p.2),
    integral_prod_mul (e0 a.2.1) (e0 a.2.2)]
  dsimp only [siteShiftExp, e0]
  rw [integral_cexp_siteGaussianMeasure_shift, integral_cexp_siteGaussianMeasure_shift,
    integral_cexp_siteGaussianMeasure_shift]

/-- Single-step holomorphic Gaussian Girsanov transformation on `hubbardStepMeasure Γ` for
arbitrary complex Hubbard–Stratonovich parameters $(\nu_1, \nu_2, \nu_3, \varepsilon_1,
\varepsilon_2, \varepsilon_3)$ and any finite linear combination of exponential functionals
$F(z) = \sum_{r \in I} \alpha_r \exp(\langle \Lambda_r, z \rangle)$: completing the square in
$\frac{i}{4}\sqrt{u\,dt}\,\mathrm{Tr}[G\,dB(\omega)]$ extracts the quadratic trace factor
$\exp\bigl(-\frac{u\,dt}{32}\sum_j (\mathrm{Tr}[G D_j]^2 + \mathrm{Tr}[G E_j]^2 +
\mathrm{Tr}[G F_j]^2)\bigr)$ and shifts $\omega \mapsto \tilde{\omega} + b$. -/
theorem proposition_5_1_complex_step_shift {Γ ι : Type*} [Fintype Γ] [DecidableEq Γ]
    (I : Finset ι) (α : ι → ℂ) (Λ : ι → (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ))
    {u dt sqrtU sqDt : ℂ} (hsu : sqrtU ^ 2 = u) (hsdt : sqDt ^ 2 = dt)
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    let b : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ) :=
      (fun j ↦ (Complex.I / 4) * sqrtU * sqDt * (G * chanD ν₁ ε₁ j).trace,
       fun j ↦ (Complex.I / 4) * sqrtU * sqDt * (G * chanE ν₂ ε₂ j).trace,
       fun j ↦ (Complex.I / 4) * sqrtU * sqDt * (G * chanF ν₃ ε₃ j).trace)
    let F : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ) → ℂ := fun z ↦
      ∑ r ∈ I, α r * Complex.exp (hubbardStepComplexInner (Λ r) z)
    ∫ ω : HubbardStepNoise Γ, F (hubbardStepComplexCast ω) *
        Complex.exp ((Complex.I / 4) * sqrtU * sqDt *
          (G * dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
            (fun j ↦ (ω.1 j : ℂ)) (fun j ↦ (ω.2.1 j : ℂ)) (fun j ↦ (ω.2.2 j : ℂ))).trace)
        ∂(hubbardStepMeasure Γ) =
      Complex.exp (-(u * dt / 32) * ∑ j : Γ, ((G * chanD ν₁ ε₁ j).trace ^ 2 +
          (G * chanE ν₂ ε₂ j).trace ^ 2 + (G * chanF ν₃ ε₃ j).trace ^ 2)) *
        ∫ ωt : HubbardStepNoise Γ, F (hubbardStepComplexCast ωt + b) ∂(hubbardStepMeasure Γ) := by
  intro b F
  have hsq : ((Complex.I / 4) * sqrtU * sqDt) ^ 2 = -(u * dt / 16) := by
    calc ((Complex.I / 4) * sqrtU * sqDt) ^ 2 = Complex.I ^ 2 * sqrtU ^ 2 * sqDt ^ 2 / 16 := by
          ring
      _ = -(u * dt / 16) := by rw [Complex.I_sq, hsu, hsdt]; ring
  let q : ℂ := -(u * dt / 32) * ∑ j : Γ, ((G * chanD ν₁ ε₁ j).trace ^ 2 +
    (G * chanE ν₂ ε₂ j).trace ^ 2 + (G * chanF ν₃ ε₃ j).trace ^ 2)
  have hbb : (1 / 2 : ℂ) * hubbardStepComplexInner b b = q := by
    simp only [hubbardStepComplexInner_apply, b, q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (1 / 2 : ℂ) * ((G * chanD ν₁ ε₁ j).trace ^ 2 +
      (G * chanE ν₂ ε₂ j).trace ^ 2 + (G * chanF ν₃ ε₃ j).trace ^ 2) * hsq
  have hbw (ω : HubbardStepNoise Γ) : (Complex.I / 4) * sqrtU * sqDt *
        (G * dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
          (fun j ↦ (ω.1 j : ℂ)) (fun j ↦ (ω.2.1 j : ℂ)) (fun j ↦ (ω.2.2 j : ℂ))).trace =
      hubbardStepComplexInner b (hubbardStepComplexCast ω) := by
    rw [trace_mul_dBMatrix, Finset.mul_sum, hubbardStepComplexInner_apply,
      hubbardStepComplexCast_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [b]; ring
  have hlin (a z : (Γ → ℂ) × (Γ → ℂ) × (Γ → ℂ)) :
      hubbardStepComplexInner a (z + b) =
        hubbardStepComplexInner a z + hubbardStepComplexInner a b := by
    simp only [hubbardStepComplexInner_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL : (fun ω : HubbardStepNoise Γ ↦ F (hubbardStepComplexCast ω) *
        Complex.exp ((Complex.I / 4) * sqrtU * sqDt *
          (G * dBMatrix ν₁ ν₂ ν₃ ε₁ ε₂ ε₃
            (fun j ↦ (ω.1 j : ℂ)) (fun j ↦ (ω.2.1 j : ℂ)) (fun j ↦ (ω.2.2 j : ℂ))).trace)) =
      fun ω : HubbardStepNoise Γ ↦ Complex.exp q *
        ∑ r ∈ I, (α r * Complex.exp (hubbardStepComplexInner (Λ r) b)) *
          (Complex.exp (hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ω - b)) *
            Complex.exp (hubbardStepComplexInner b (hubbardStepComplexCast ω) -
              (1 / 2 : ℂ) * hubbardStepComplexInner b b)) :=
    funext fun ω ↦ by
      rw [hbw ω, Finset.mul_sum]; dsimp only [F]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ω) =
          hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ω - b) +
            hubbardStepComplexInner (Λ r) b := by
        simpa [sub_add_cancel] using hlin (Λ r) (hubbardStepComplexCast ω - b)
      rw [hr, hbb, mul_assoc (α r), ← Complex.exp_add]
      have hexp_eq : (hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ω - b) +
            hubbardStepComplexInner (Λ r) b) +
            hubbardStepComplexInner b (hubbardStepComplexCast ω) =
          q + (hubbardStepComplexInner (Λ r) b +
            (hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ω - b) +
              (hubbardStepComplexInner b (hubbardStepComplexCast ω) - q))) := by ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  have hR : (fun ωt : HubbardStepNoise Γ ↦ F (hubbardStepComplexCast ωt + b)) =
      fun ωt : HubbardStepNoise Γ ↦ ∑ r ∈ I,
        (α r * Complex.exp (hubbardStepComplexInner (Λ r) b)) *
          Complex.exp (hubbardStepComplexInner (Λ r) (hubbardStepComplexCast ωt)) :=
    funext fun ωt ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [hlin (Λ r) (hubbardStepComplexCast ωt), Complex.exp_add]; ring
  rw [hL, hR, integral_const_mul,
    integral_finset_sum_loc _ fun r _ ↦
      (integrable_cexp_hubbardStepMeasure_shift (Λ r) b).const_mul _,
    integral_finset_sum_loc _ fun r _ ↦ by
      simpa using (integrable_cexp_hubbardStepMeasure_shift (Λ r) 0).const_mul
        (α r * Complex.exp (hubbardStepComplexInner (Λ r) b))]
  dsimp only [q]
  refine congrArg (Complex.exp q * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [integral_const_mul, integral_const_mul,
    integral_cexp_hubbardStepMeasure_complex_shift (Λ r) b]

end ComplexGaussianShift

end Papers.arxiv_2511_13581
