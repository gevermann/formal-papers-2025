module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_17969.VonNeumannStability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis of Zigzag Schemes under RK2

Continuation of Section 5 (`\label{S4}`, Sections 5.2.4–5.2.6, and Section 5.3
`\label{Table}`) of Poggioni, Clamond, and D'Angelo (`arXiv:2505.17969v1`), establishing the exact
von Neumann stability intervals and unconditional instability results for forward-first zigzag
spatial discretizations of orders $N = 2, 3, 4$ coupled with second-order Runge–Kutta (RK2) time
integration on the linear advection equation $u_t + c u_x = 0$.

## Main declarations

* `Papers.arxiv_2505_17969.zigzag2RK2Poly`, `Papers.arxiv_2505_17969.zigzag2RK2PolyPaper`,
  `Papers.arxiv_2505_17969.zigzag2RK2AmpPaper`: corrected and verbatim printed polynomials in
  $\lambda$, together with the verbatim printed amplification expression containing
  $4 \mathrm{e}^{4\mathrm{i}\pi\kappa}$, governing the RK2 amplification factor of the second-order
  forward-first zigzag scheme (Section 5.2.4, Equations (57)–(58) `\eqref{condZZorder2}`).
* `Papers.arxiv_2505_17969.zigzag2RK2CriticalCFL`,
  `Papers.arxiv_2505_17969.zigzag2RK2CriticalCFL_cube`,
  `Papers.arxiv_2505_17969.zigzag2RK2CriticalCFL_lt_neg_half`: exact critical CFL number
  $\lambda_c = -\sqrt[3]{2}(\sqrt[3]{3})^2 / 3$ satisfying $\lambda_c^3 = -2/3$ and
  $\lambda_c < -1/2$ (Section 5.2.4 and Figure 7 `\label{RK2StabTab}`).
* `Papers.arxiv_2505_17969.normSq_zigzag2_rk2_sub_one`,
  `Papers.arxiv_2505_17969.zigzag2RK2AmpPaper_erratum`,
  `Papers.arxiv_2505_17969.zigzag2_rk2_paper_erratum`,
  `Papers.arxiv_2505_17969.zigzag2RK2Poly_zero_lt_one_at_neg_one`,
  `Papers.arxiv_2505_17969.zigzag2_rk2_stable_iff`,
  `Papers.arxiv_2505_17969.zigzag2_rk2_stable_iff_cfl`: exact squared-modulus factorization,
  counterexample evaluations at $(\lambda, \kappa) = (-1/2, 1/2)$, $\kappa = 0$, and
  $\lambda = -1$, and exact RK2 stability interval $[\lambda_c, 0]$ for $N = 2$.
* `Papers.arxiv_2505_17969.zigzag3_rk2_stable_iff`: proof of the exact RK2 stability interval
  $[-15/14, 0]$ for the third-order forward-first zigzag scheme (Section 5.2.5, Equation (59)).
* `Papers.arxiv_2505_17969.zigzag4_rk2_unstable`: proof that the fourth-order forward-first
  zigzag scheme is unconditionally unstable under RK2 ($\lambda = 0$; Section 5.2.6, Equation (60)).

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 5.2.4 (Equations (57)–(58) `\eqref{condZZorder2}`, polynomial $P(\lambda)$, and Figure 7
  `\label{RK2StabTab}`): `zigzag2RK2Poly`, `zigzag2RK2PolyPaper`, `zigzag2RK2AmpPaper`,
  `zigzag2RK2CriticalCFL`, `zigzag2RK2CriticalCFL_cube`, `normSq_zigzag2_rk2_sub_one`,
  `zigzag2RK2AmpPaper_erratum`, `zigzag2_rk2_paper_erratum`,
  `zigzag2RK2Poly_zero_lt_one_at_neg_one`, `zigzag2_rk2_stable_iff`,
  `zigzag2_rk2_stable_iff_cfl`, `zigzag2RK2CriticalCFL_lt_neg_half`.
* Section 5.2.5 (Equation (59) and Figure 7 `\label{RK2StabTab}`): `zigzag3_rk2_stable_iff`.
* Section 5.2.6 (Equation (60) and Figure 7 `\label{RK2StabTab}`): `zigzag4_rk2_unstable`.

## Formalization Notes

* In Section 5.2.4, Equation (58) (`\eqref{condZZorder2}`) prints
  $4 \mathrm{e}^{4\mathrm{i}\pi\kappa}$ instead of $4 \mathrm{e}^{\mathrm{i}\pi\kappa}$
  (`zigzag2RK2AmpPaper_erratum`), and the displayed polynomial $P(\lambda)$ omits the factor $72$ on
  $\cos(\kappa \pi)^2$ in its linear-in-$\lambda$ term (`zigzag2_rk2_paper_erratum`,
  `normSq_zigzag2_rk2_sub_one`).
* The prose in Section 5.2.4 states that $P$ has a global extremum at $\kappa = 0$ that is a
  maximum if and only if $\lambda \le \lambda_c$; for $\lambda < \lambda_c$, $\kappa = 0$ is a
  local rather than global maximum on $[-1, 1]$ (`zigzag2RK2Poly_zero_lt_one_at_neg_one`), while
  the stated stability interval $[\lambda_c, 0]$ holds without modification
  (`zigzag2_rk2_stable_iff_cfl`).
-/

@[expose] public section

namespace Papers.arxiv_2505_17969

/-! ### Local Norm-Squared and Zigzag Stability-Argument Helpers -/

private lemma norm_le_one_iff_normSq_le_one (z : ℂ) :
    ‖z‖ ≤ 1 ↔ Complex.normSq z ≤ 1 := by
  rw [← Complex.sq_norm]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

private lemma normSq_rk2_sub_one (w : ℂ) :
    Complex.normSq (1 + w + w ^ 2 / 2) - 1 =
      2 * w.re + 2 * w.re ^ 2 + w.re * Complex.normSq w +
        (1 / 4) * Complex.normSq w ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    zero_add, sq, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private lemma exists_cos_eq_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ kappa : ℝ, |kappa| ≤ 1 ∧ kappa ≠ 0 ∧ Real.cos (Real.pi * kappa) = 1 - u := by
  let θ := Real.arccos (1 - u)
  have hlo : -1 ≤ 1 - u := by linarith
  have hhi : 1 - u ≤ 1 := by linarith
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (by linarith)
  have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi _
  refine ⟨θ / Real.pi, ?_, ?_, ?_⟩
  · rw [abs_of_pos (div_pos hθ_pos Real.pi_pos), div_le_one Real.pi_pos]
    exact hθ_le
  · exact div_ne_zero hθ_pos.ne' Real.pi_ne_zero
  · rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    exact Real.cos_arccos hlo hhi

private lemma exp_I_pi_mul_eq (kappa : ℝ) :
    Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) =
      Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma exp_neg_two_I_pi_mul_eq (kappa : ℝ) :
    Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) =
      (Complex.exp (((-(Real.pi * kappa) : ℝ) : ℂ) * Complex.I)) ^ 2 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma zigzag2_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (zigzagSigma 1 kmax (kappa * kmax) 2) =
      ((lam : ℂ) / 6) *
        (Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
          4 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) + 3) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  rw [vonNeumannArg_def, zigzagSigma_two_eq hkmax hk]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  have harg2 : -2 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      -2 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg3 : Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  rw [harg2, harg3]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hpic, hkappac, hkmaxc]
  ring_nf
  rw [hI2]
  ring

private lemma zigzag3_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (zigzagSigma 1 kmax (kappa * kmax) 3) =
      ((lam : ℂ) / 30) *
        (2 * Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) +
          3 * Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
          30 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) + 25) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  rw [vonNeumannArg_def, zigzagSigma_three_eq hkmax hk]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  have harg2 : 3 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      3 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg3 : -2 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      -2 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg4 : Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  rw [harg2, harg3, harg4]
  field_simp [hpic, hkappac, hkmaxc]

private lemma zigzag4_vonNeumannArg (lam : ℝ) {kmax kappa : ℝ} (hkmax : kmax ≠ 0)
    (hkappa : kappa ≠ 0) :
    vonNeumannArg lam kappa (zigzagSigma 1 kmax (kappa * kmax) 4) =
      (-(lam : ℂ) / 420) *
        (336 * Complex.exp (Complex.I * Real.pi * (kappa : ℂ)) - 245 -
          84 * Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
          16 * Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) +
          9 * Complex.exp (-4 * Complex.I * Real.pi * (kappa : ℂ))) := by
  have hk : kappa * kmax ≠ 0 := mul_ne_zero hkappa hkmax
  rw [vonNeumannArg_def, zigzagSigma_four_eq hkmax hk]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkappac : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  have harg2 : Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg3 : -2 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      -2 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg4 : 3 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      3 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  have harg5 : -4 * Complex.I * (Real.pi : ℂ) * ((kappa : ℂ) * (kmax : ℂ)) / (kmax : ℂ) =
      -4 * Complex.I * (Real.pi : ℂ) * (kappa : ℂ) := by
    field_simp [hkmaxc]
  rw [harg2, harg3, harg4, harg5]
  field_simp [hpic, hkappac, hkmaxc]

/-! ### Zigzag Schemes of Orders 2, 3, and 4 under RK2 -/

/-- Corrected amplification polynomial `P_{\mathrm{corr}}(\kappa, \lambda)` for the second-order
forward-first zigzag scheme coupled with RK2, with coefficient `72` on `\cos(\pi \kappa)^2` in the
linear-in-`\lambda` term. -/
noncomputable def zigzag2RK2Poly (kappa lam : ℝ) : ℝ :=
  let c := Real.cos (Real.pi * kappa)
  lam ^ 3 * (64 * c ^ 4 + 80 * c ^ 3 + 105 * c ^ 2 + 50 * c + 25) +
    lam ^ 2 * (-96 * c ^ 3 + 36 * c ^ 2 + 60) +
    lam * (72 * c ^ 2 - 144 * c + 72) + 216

/-- Definitional unfolding of `zigzag2RK2Poly`. -/
lemma zigzag2RK2Poly_def (kappa lam : ℝ) :
    zigzag2RK2Poly kappa lam =
      let c := Real.cos (Real.pi * kappa)
      lam ^ 3 * (64 * c ^ 4 + 80 * c ^ 3 + 105 * c ^ 2 + 50 * c + 25) +
        lam ^ 2 * (-96 * c ^ 3 + 36 * c ^ 2 + 60) +
        lam * (72 * c ^ 2 - 144 * c + 72) + 216 := rfl

/-- Verbatim amplification polynomial `P_{\mathrm{paper}}(\kappa, \lambda)` with unit coefficient
on `\cos(\pi \kappa)^2` in the linear-in-`\lambda` term, omitting the factor `72`. -/
noncomputable def zigzag2RK2PolyPaper (kappa lam : ℝ) : ℝ :=
  let c := Real.cos (Real.pi * kappa)
  lam ^ 3 * (64 * c ^ 4 + 80 * c ^ 3 + 105 * c ^ 2 + 50 * c + 25) +
    lam ^ 2 * (-96 * c ^ 3 + 36 * c ^ 2 + 60) +
    lam * (c ^ 2 - 144 * c + 72) + 216

/-- Definitional unfolding of `zigzag2RK2PolyPaper`. -/
lemma zigzag2RK2PolyPaper_def (kappa lam : ℝ) :
    zigzag2RK2PolyPaper kappa lam =
      let c := Real.cos (Real.pi * kappa)
      lam ^ 3 * (64 * c ^ 4 + 80 * c ^ 3 + 105 * c ^ 2 + 50 * c + 25) +
        lam ^ 2 * (-96 * c ^ 3 + 36 * c ^ 2 + 60) +
        lam * (c ^ 2 - 144 * c + 72) + 216 := rfl

/-- Exact critical CFL number `\lambda_c = -2^{1/3} (3^{1/3})^2 / 3 = -(2/3)^{1/3}` for the
second-order forward-first zigzag scheme coupled with RK2. -/
noncomputable def zigzag2RK2CriticalCFL : ℝ :=
  -(2 : ℝ) ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / 3

/-- Definitional unfolding of `zigzag2RK2CriticalCFL`. -/
lemma zigzag2RK2CriticalCFL_def :
    zigzag2RK2CriticalCFL = -(2 : ℝ) ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / 3 := rfl

/-- Cube identity `\lambda_c^3 = -2 / 3` for `zigzag2RK2CriticalCFL`. -/
theorem zigzag2RK2CriticalCFL_cube : zigzag2RK2CriticalCFL ^ 3 = -2 / 3 := by
  have h2 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h3 : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  calc
    zigzag2RK2CriticalCFL ^ 3 =
        -(((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3) * ((((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3) ^ 2) / 27 := by
      rw [zigzag2RK2CriticalCFL_def]; ring
    _ = -2 / 3 := by rw [h2, h3]; norm_num

/-- Exact squared-modulus identity for the second-order forward-first zigzag scheme coupled with
RK2:
`|G(\lambda, \kappa)|^2 - 1 =`
`\frac{\lambda}{324}(1 - \cos(\pi \kappa))^2 P_{\mathrm{corr}}(\kappa, \lambda)`. -/
theorem normSq_zigzag2_rk2_sub_one {dx : ℝ} (hdx : dx ≠ 0) (lam kappa : ℝ) :
    Complex.normSq (rk2Amplification lam kappa
      (zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2)) - 1 =
      (lam / 324) * (1 - Real.cos (Real.pi * kappa)) ^ 2 * zigzag2RK2Poly kappa lam := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  by_cases hkappa : kappa = 0
  · subst hkappa
    simp [rk2Amplification_def, vonNeumannArg_def]
  · rw [rk2Amplification_def, heunTableau_stabilityFunction,
      zigzag2_vonNeumannArg lam hkmax hkappa, normSq_rk2_sub_one]
    rw [exp_neg_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [sq, Complex.normSq_apply, Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.div_ofNat_im, Complex.add_im, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, zigzag2RK2Poly]
    have hsc : Real.sin (Real.pi * kappa) ^ 2 + Real.cos (Real.pi * kappa) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    generalize Real.sin (Real.pi * kappa) = s at hsc ⊢
    generalize Real.cos (Real.pi * kappa) = c at hsc ⊢
    simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, zero_div,
      neg_mul_neg, neg_zero]
    have hs2 : s * s = 1 - c * c := by linear_combination hsc
    have hre_id :
        (lam / 6 * (c * c - s * s - 4 * c + 3)) = (lam / 3) * (1 - c) ^ 2 := by
      rw [hs2]; ring
    have hnsq_id :
        (lam / 6 * (c * c - s * s - 4 * c + 3)) * (lam / 6 * (c * c - s * s - 4 * c + 3)) +
          (lam / 6 * (c * -s + -s * c - 4 * s)) * (lam / 6 * (c * -s + -s * c - 4 * s)) =
        (lam ^ 2 / 9) * (1 - c) * (8 * c ^ 2 + 5 * c + 5) := by
      calc
        (lam / 6 * (c * c - s * s - 4 * c + 3)) * (lam / 6 * (c * c - s * s - 4 * c + 3)) +
            (lam / 6 * (c * -s + -s * c - 4 * s)) * (lam / 6 * (c * -s + -s * c - 4 * s)) =
          (lam ^ 2 / 36) * ((c * c - s * s - 4 * c + 3) ^ 2 + 4 * (c + 2) ^ 2 * (s * s)) := by
            ring
        _ = (lam ^ 2 / 9) * (1 - c) * (8 * c ^ 2 + 5 * c + 5) := by
          rw [hs2]; ring
    rw [hre_id] at hnsq_id ⊢
    rw [hnsq_id]
    ring

/-- At `\kappa = 0`, the corrected polynomial `zigzag2RK2Poly 0 \lambda` evaluates to
`324 \lambda^3 + 216`, whereas `zigzag2RK2PolyPaper 0 \lambda` evaluates to
`324 \lambda^3 - 71 \lambda + 216` and disagrees for every `\lambda ≠ 0`. -/
theorem zigzag2_rk2_paper_erratum (lam : ℝ) :
    zigzag2RK2Poly 0 lam = 324 * lam ^ 3 + 216 ∧
      zigzag2RK2PolyPaper 0 lam = 324 * lam ^ 3 - 71 * lam + 216 ∧
      (lam ≠ 0 → zigzag2RK2PolyPaper 0 lam ≠ zigzag2RK2Poly 0 lam) := by
  have h1 : zigzag2RK2Poly 0 lam = 324 * lam ^ 3 + 216 := by
    simp [zigzag2RK2Poly]; ring
  have h2 : zigzag2RK2PolyPaper 0 lam = 324 * lam ^ 3 - 71 * lam + 216 := by
    simp [zigzag2RK2PolyPaper]; ring
  refine ⟨h1, h2, fun hlam hEq ↦ ?_⟩
  rw [h1, h2] at hEq
  have hzero : 71 * lam = 0 := by linarith
  exact hlam (by linarith)

/-- At `\lambda = -1`, `zigzag2RK2Poly 0 (-1) = -108 < 56 = zigzag2RK2Poly 1 (-1)`, showing that
`\kappa = 0` is not a global maximum of `zigzag2RK2Poly \cdot \lambda` on `[-1, 1]` for
`\lambda < \lambda_c`. -/
theorem zigzag2RK2Poly_zero_lt_one_at_neg_one :
    zigzag2RK2Poly 0 (-1) < zigzag2RK2Poly 1 (-1) := by
  rw [zigzag2RK2Poly_def, zigzag2RK2Poly_def]
  simp [Real.cos_pi]
  norm_num

/-- Second-order forward-first zigzag scheme + RK2 is conditionally stable if and only if
`-2 / 3 \le \lambda^3 \le 0`, equivalently `\lambda \in [-(2/3)^{1/3}, 0]`. -/
theorem zigzag2_rk2_stable_iff {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2) ↔
      -2 / 3 ≤ lam ^ 3 ∧ lam ≤ 0 := by
  constructor
  · intro hstab
    by_cases hlam : lam = 0
    · subst hlam; norm_num
    · have hcont : Continuous (fun kappa ↦ zigzag2RK2Poly kappa lam) := by
        simp only [zigzag2RK2Poly]; fun_prop
      have h0 : zigzag2RK2Poly 0 lam = 324 * lam ^ 3 + 216 := (zigzag2_rk2_paper_erratum lam).1
      have hsign : lam * (324 * lam ^ 3 + 216) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hne0 : zigzag2RK2Poly 0 lam ≠ 0 := by
          rw [h0]
          intro hz
          rw [hz, mul_zero] at hgt
          exact lt_irrefl 0 hgt
        have hev : ∀ᶠ kappa in nhds (0 : ℝ), 0 < lam * zigzag2RK2Poly kappa lam := by
          have hc : Continuous (fun kappa ↦ lam * zigzag2RK2Poly kappa lam) :=
            continuous_const.mul hcont
          exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [h0] using hgt))
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        let kappa := min (1 / 2) (δ / 2)
        have hkappa_pos : 0 < kappa := lt_min (by norm_num) (by linarith)
        have hkappa_le1 : |kappa| ≤ 1 := by
          rw [abs_of_pos hkappa_pos]
          exact (min_le_left _ _).trans (by norm_num)
        have hkappa_dist : dist kappa 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hkappa_pos]
          exact (min_le_right _ _).trans_lt (by linarith)
        have hpos_prod : 0 < lam * zigzag2RK2Poly kappa lam := hδ hkappa_dist
        have hcos_lt1 : Real.cos (Real.pi * kappa) < 1 := by
          by_contra hge
          push Not at hge
          have heq : Real.cos (Real.pi * kappa) = 1 := le_antisymm (Real.cos_le_one _) hge
          rw [Real.cos_eq_one_iff] at heq
          obtain ⟨n, hn⟩ := heq
          have hκ_le : kappa ≤ 1 / 2 := min_le_left _ _
          have hn_pos : (0 : ℝ) < n := by
            have : (0 : ℝ) < (n : ℝ) * (2 * Real.pi) := by
              rw [hn]; exact mul_pos Real.pi_pos hkappa_pos
            exact pos_of_mul_pos_left this (by positivity)
          have hn_ge1 : (1 : ℤ) ≤ n := Int.cast_pos.mp hn_pos
          have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
          have : 2 * Real.pi ≤ Real.pi * kappa := by
            calc 2 * Real.pi = (1 : ℝ) * (2 * Real.pi) := by ring
              _ ≤ (n : ℝ) * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right hn_real (by positivity)
              _ = Real.pi * kappa := hn
          nlinarith [Real.pi_pos]
        have hu_pos : 0 < 1 - Real.cos (Real.pi * kappa) := by linarith
        have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le1)
        rw [← sub_nonpos, normSq_zigzag2_rk2_sub_one hdx] at h1
        have : 0 < (lam / 324) * (1 - Real.cos (Real.pi * kappa)) ^ 2 *
            zigzag2RK2Poly kappa lam := by
          have : (lam / 324) * (1 - Real.cos (Real.pi * kappa)) ^ 2 *
              zigzag2RK2Poly kappa lam =
              ((1 - Real.cos (Real.pi * kappa)) ^ 2 / 324) *
                (lam * zigzag2RK2Poly kappa lam) := by ring
          rw [this]
          exact mul_pos (div_pos (sq_pos_of_pos hu_pos) (by norm_num)) hpos_prod
        linarith
      rcases lt_trichotomy lam 0 with hneg | rfl | hpos
      · refine ⟨?_, hneg.le⟩
        have : 0 ≤ 324 * lam ^ 3 + 216 := by nlinarith
        linarith
      · exact False.elim (hlam rfl)
      · have hlam3_pos : 0 < lam ^ 3 := pow_pos hpos 3
        nlinarith
  · rintro ⟨hlo, hhi⟩ kappa _
    rw [norm_le_one_iff_normSq_le_one, ← sub_nonpos, normSq_zigzag2_rk2_sub_one hdx]
    let u := 1 - Real.cos (Real.pi * kappa)
    let t := -lam
    have ht0 : 0 ≤ t := by linarith
    have ht3 : t ^ 3 ≤ 2 / 3 := by
      have : t ^ 3 = -(lam ^ 3) := by dsimp [t]; ring
      linarith
    have ht_le : t ≤ 9 / 10 := by
      by_contra hgt
      push Not at hgt
      have : (9 / 10 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one (Real.pi * kappa)]
    have hu2 : u ≤ 2 := by dsimp [u]; linarith [Real.neg_one_le_cos (Real.pi * kappa)]
    have hpoly_eq :
        zigzag2RK2Poly kappa lam =
          216 - 72 * t * u ^ 2 + 12 * t ^ 2 * u * (18 - 21 * u + 8 * u ^ 2) -
            t ^ 3 * (18 - 21 * u + 8 * u ^ 2) ^ 2 := by
      have hc : Real.cos (Real.pi * kappa) = 1 - u := by dsimp [u]; ring
      have hlam_eq : lam = -t := by dsimp [t]; ring
      simp only [zigzag2RK2Poly, hc, hlam_eq]
      ring
    have hM_nonneg : 0 ≤ 18 - 21 * u + 8 * u ^ 2 := by
      nlinarith [sq_nonneg (4 * u - 21 / 4)]
    have hP_nonneg : 0 ≤ zigzag2RK2Poly kappa lam := by
      rw [hpoly_eq]
      have hstep :
          216 - (2 / 3) * (18 - 21 * u + 8 * u ^ 2) ^ 2 =
            u * (24 * (21 - 8 * u) - (2 / 3) * u * (21 - 8 * u) ^ 2) := by ring
      have hge :
          u * (24 * (21 - 8 * u) - (2 / 3) * u * (21 - 8 * u) ^ 2 - 72 * t * u +
              12 * t ^ 2 * (18 - 21 * u + 8 * u ^ 2)) ≤
            216 - 72 * t * u ^ 2 + 12 * t ^ 2 * u * (18 - 21 * u + 8 * u ^ 2) -
              t ^ 3 * (18 - 21 * u + 8 * u ^ 2) ^ 2 := by
        have hdiff_id :
            (216 - 72 * t * u ^ 2 + 12 * t ^ 2 * u * (18 - 21 * u + 8 * u ^ 2) -
                t ^ 3 * (18 - 21 * u + 8 * u ^ 2) ^ 2) -
              u * (24 * (21 - 8 * u) - (2 / 3) * u * (21 - 8 * u) ^ 2 - 72 * t * u +
                12 * t ^ 2 * (18 - 21 * u + 8 * u ^ 2)) =
            (2 / 3 - t ^ 3) * (18 - 21 * u + 8 * u ^ 2) ^ 2 := by ring
        have hdiff_nonneg : 0 ≤ (2 / 3 - t ^ 3) * (18 - 21 * u + 8 * u ^ 2) ^ 2 :=
          mul_nonneg (by linarith only [ht3]) (sq_nonneg _)
        linarith only [hdiff_id, hdiff_nonneg]
      refine le_trans ?_ hge
      refine mul_nonneg hu0 ?_
      by_cases hu_le1 : u ≤ 1
      · have h21 : 13 ≤ 21 - 8 * u := by linarith
        have h21_sq : (21 - 8 * u) ^ 2 ≤ 441 := by nlinarith
        nlinarith [mul_nonneg (sq_nonneg t) hM_nonneg]
      · push Not at hu_le1
        have h21 : 5 ≤ 21 - 8 * u := by linarith
        have h21_sq : (21 - 8 * u) ^ 2 ≤ 169 := by nlinarith
        by_cases ht_small : t ≤ 1 / 2
        · nlinarith [mul_nonneg (sq_nonneg t) hM_nonneg]
        · push Not at ht_small
          have hM_lo : 4 ≤ 18 - 21 * u + 8 * u ^ 2 := by nlinarith [sq_nonneg (4 * u - 21 / 4)]
          have ht2_lo : 1 / 4 ≤ t ^ 2 := by nlinarith
          nlinarith
    have hlam_eq : lam = -t := by dsimp [t]; ring
    rw [hlam_eq]
    have hsq_u : 0 ≤ (1 - Real.cos (Real.pi * kappa)) ^ 2 := sq_nonneg _
    have h1 : (-t / 324) * (1 - Real.cos (Real.pi * kappa)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht0]) hsq_u
    exact mul_nonpos_of_nonpos_of_nonneg h1 (hlam_eq ▸ hP_nonneg)

/-- Second-order forward-first zigzag scheme + RK2 is conditionally stable if and only if
`zigzag2RK2CriticalCFL \le \lambda \le 0`. -/
theorem zigzag2_rk2_stable_iff_cfl {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 2) ↔
      zigzag2RK2CriticalCFL ≤ lam ∧ lam ≤ 0 := by
  rw [zigzag2_rk2_stable_iff hdx lam, ← zigzag2RK2CriticalCFL_cube]
  have hc_ne : zigzag2RK2CriticalCFL ≠ 0 := by
    intro h0
    have hcube := zigzag2RK2CriticalCFL_cube
    rw [h0] at hcube
    norm_num at hcube
  have hc_sq : 0 < zigzag2RK2CriticalCFL ^ 2 := sq_pos_of_ne_zero hc_ne
  have hfac :
      lam ^ 3 - zigzag2RK2CriticalCFL ^ 3 =
        (lam - zigzag2RK2CriticalCFL) *
          ((lam + zigzag2RK2CriticalCFL / 2) ^ 2 + (3 / 4) * zigzag2RK2CriticalCFL ^ 2) := by
    ring
  have hquad_pos :
      0 < (lam + zigzag2RK2CriticalCFL / 2) ^ 2 + (3 / 4) * zigzag2RK2CriticalCFL ^ 2 := by
    linarith [sq_nonneg (lam + zigzag2RK2CriticalCFL / 2), hc_sq]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, hhi⟩
    by_contra hlt
    push Not at hlt
    have hneg :
        (lam - zigzag2RK2CriticalCFL) *
          ((lam + zigzag2RK2CriticalCFL / 2) ^ 2 + (3 / 4) * zigzag2RK2CriticalCFL ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hquad_pos
    linarith [hfac, hneg, hlo]
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, hhi⟩
    have hnonneg :
        0 ≤ (lam - zigzag2RK2CriticalCFL) *
          ((lam + zigzag2RK2CriticalCFL / 2) ^ 2 + (3 / 4) * zigzag2RK2CriticalCFL ^ 2) :=
      mul_nonneg (by linarith) hquad_pos.le
    linarith [hfac, hnonneg]

/-- Strict inclusion `[-1/2, 0] \subset [\lambda_c, 0]`: the critical CFL number of the
second-order forward-first zigzag RK2 scheme satisfies `zigzag2RK2CriticalCFL < -1 / 2`. -/
theorem zigzag2RK2CriticalCFL_lt_neg_half : zigzag2RK2CriticalCFL < -1 / 2 := by
  have hcube := zigzag2RK2CriticalCFL_cube
  by_contra hge
  push Not at hge
  have hdiff :
      zigzag2RK2CriticalCFL ^ 3 - (-1 / 2 : ℝ) ^ 3 =
        (zigzag2RK2CriticalCFL + 1 / 2) *
          ((zigzag2RK2CriticalCFL - 1 / 4) ^ 2 + 3 / 16) := by ring
  have hnonneg :
      0 ≤ (zigzag2RK2CriticalCFL + 1 / 2) *
        ((zigzag2RK2CriticalCFL - 1 / 4) ^ 2 + 3 / 16) :=
    mul_nonneg (by linarith) (by positivity)
  linarith [hcube, hdiff, hnonneg]

/-- Verbatim complex expression inside the second-order forward-first zigzag RK2 amplification
inequality, with `4 * exp (4 * I * \pi * \kappa)` in place of `4 * exp (I * \pi * \kappa)`. -/
noncomputable def zigzag2RK2AmpPaper (lam kappa : ℝ) : ℂ :=
  let w := Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
    4 * Complex.exp (4 * Complex.I * Real.pi * (kappa : ℂ)) + 3
  1 + ((lam : ℂ) / 6) * w + ((lam : ℂ) ^ 2 / 72) * w ^ 2

/-- Definitional unfolding of `zigzag2RK2AmpPaper`. -/
lemma zigzag2RK2AmpPaper_def (lam kappa : ℝ) :
    zigzag2RK2AmpPaper lam kappa =
      let w := Complex.exp (-2 * Complex.I * Real.pi * (kappa : ℂ)) -
        4 * Complex.exp (4 * Complex.I * Real.pi * (kappa : ℂ)) + 3
      1 + ((lam : ℂ) / 6) * w + ((lam : ℂ) ^ 2 / 72) * w ^ 2 := rfl

/-- At `\lambda = -1 / 2 \in [\lambda_c, 0]` and `\kappa = 1 / 2 \in [-1, 1]`,
`zigzag2RK2AmpPaper (-1 / 2) (1 / 2) = 85 / 72` has modulus strictly greater than `1`, whereas
the true RK2 amplification factor for any `dx ≠ 0` has modulus at most `1` and therefore differs
from `zigzag2RK2AmpPaper (-1 / 2) (1 / 2)`. -/
theorem zigzag2RK2AmpPaper_erratum {dx : ℝ} (hdx : dx ≠ 0) :
    zigzag2RK2AmpPaper (-1 / 2) (1 / 2) = (85 / 72 : ℂ) ∧
      1 < ‖zigzag2RK2AmpPaper (-1 / 2) (1 / 2)‖ ∧
      zigzag2RK2AmpPaper (-1 / 2) (1 / 2) ≠
        rk2Amplification (-1 / 2) (1 / 2)
          (zigzagSigma 1 (nyquistWavenumber dx) ((1 / 2 : ℝ) * nyquistWavenumber dx) 2) := by
  have hexp1 : Complex.exp (-2 * Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show -2 * Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) =
        ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]; simp
  have hexp2 : Complex.exp (4 * Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ)) = 1 := by
    rw [show 4 * Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_two_pi, Real.sin_two_pi]; simp
  have hval : zigzag2RK2AmpPaper (-1 / 2) (1 / 2) = (85 / 72 : ℂ) := by
    rw [zigzag2RK2AmpPaper_def]; dsimp only; rw [hexp1, hexp2]; push_cast; norm_num
  have hnorm : 1 < ‖zigzag2RK2AmpPaper (-1 / 2) (1 / 2)‖ := by rw [hval]; norm_num
  refine ⟨hval, hnorm, fun hEq ↦ ?_⟩
  have hstab := (zigzag2_rk2_stable_iff_cfl hdx (-1 / 2)).mpr
    ⟨zigzag2RK2CriticalCFL_lt_neg_half.le, by norm_num⟩
  have hle := (isRK2Stable_iff _ _).mp hstab (1 / 2) (by norm_num)
  rw [← hEq] at hle; linarith [hnorm, hle]

private abbrev zigzag3RK2Inner (t u : ℝ) : ℝ :=
  27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 +
    60 * t ^ 2 * u * (15 - 4 * u) *
      (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
    t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2

private lemma zigzag3_rk2_cubic_factor (t u : ℝ) :
    60 * t ^ 2 * u * (15 - 4 * u) *
        (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
      t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 =
    t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) *
      (60 * u * (15 - 4 * u) -
        t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450)) := by ring

private lemma zigzag3_rk2_inner_nonneg_le_one {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 15 / 14)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ zigzag3RK2Inner t u := by
  have hu2 : u ≤ 2 := by linarith only [hu1]
  have hQ_lo : 11 ≤ 15 - 4 * u := by linarith only [hu1]
  have hQ_hi : 15 - 4 * u ≤ 15 := by linarith only [hu0]
  have hQ0 : 0 ≤ 15 - 4 * u := by linarith only [hQ_lo]
  have ht2 : t ^ 2 ≤ (15 / 14) ^ 2 := by nlinarith only [ht0, ht1]
  have ht3 : t ^ 3 ≤ (15 / 14) ^ 3 := pow_le_pow_left₀ ht0 ht1 3
  have hP_id :
      -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
        -48 * (u * (2 - u)) ^ 2 + 3 * u * (4 * u - 5) ^ 2 - 28 * u ^ 2 + 450 := by ring
  have hw0 : 0 ≤ u * (2 - u) := mul_nonneg hu0 (by linarith only [hu2])
  have hw1 : u * (2 - u) ≤ 1 := by nlinarith only [sq_nonneg (u - 1)]
  have hw_sq : (u * (2 - u)) ^ 2 ≤ 1 := by nlinarith only [hw0, hw1]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
  have h4u_sq : (4 * u - 5) ^ 2 ≤ 25 := by nlinarith only [hu0, hu1]
  have hP_lo : 370 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    have hterm2 : 0 ≤ 3 * u * (4 * u - 5) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hu0) (sq_nonneg _)
    linarith only [hP_id, hw_sq, hterm2, hu_sq]
  have hP0 : 0 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    linarith only [hP_lo]
  by_cases hu_q : u ≤ 1 / 4
  · have hQ14 : 14 ≤ 15 - 4 * u := by linarith only [hu_q]
    have hu2_q : u ^ 2 ≤ 1 / 16 := by nlinarith only [hu0, hu_q]
    have hQ2 : (15 - 4 * u) ^ 2 ≤ 225 := by nlinarith only [hQ0, hQ_hi]
    have huQ2 : u ^ 2 * (15 - 4 * u) ^ 2 ≤ 225 / 16 := by
      linarith only [mul_le_mul hu2_q hQ2 (sq_nonneg _) (by norm_num)]
    have ht_uQ2 : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 ≤ 1800 * (15 / 14) * (225 / 16) := by
      have : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 = (1800 * t) * (u ^ 2 * (15 - 4 * u) ^ 2) := by
        ring
      rw [this]; exact mul_le_mul (by linarith only [ht1]) huQ2
        (mul_nonneg (sq_nonneg u) (sq_nonneg _)) (by norm_num)
    have hP_hi : -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤ 470 := by
      have hterm2 : 3 * u * (4 * u - 5) ^ 2 ≤ 3 * (1 / 4) * 25 :=
        mul_le_mul (by linarith only [hu_q]) h4u_sq (sq_nonneg _) (by norm_num)
      have hw_sq0 : 0 ≤ (u * (2 - u)) ^ 2 := sq_nonneg _
      have hu_sq0 : 0 ≤ u ^ 2 := sq_nonneg _
      linarith only [hP_id, hw_sq0, hterm2, hu_sq0]
    have hP2 : (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤ 470 ^ 2 := by
      nlinarith only [hP0, hP_hi]
    have ht3P2 : t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
        (15 / 14) ^ 3 * 470 ^ 2 :=
      mul_le_mul ht3 hP2 (sq_nonneg _) (by norm_num)
    have hpos_mid : 0 ≤ 60 * t ^ 2 * u * (15 - 4 * u) *
        (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) hu0) hQ0) hP0
    linarith only [hQ14, ht_uQ2, ht3P2, hpos_mid]
  · push Not at hu_q
    by_cases hu_half : u ≤ 1 / 2
    · have hQ13 : 13 ≤ 15 - 4 * u := by linarith only [hu_half]
      have hQ14 : 15 - 4 * u ≤ 14 := by linarith only [hu_q]
      have hu2_h : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_half]
      have hQ2 : (15 - 4 * u) ^ 2 ≤ 196 := by nlinarith only [hQ0, hQ14]
      have huQ2 : u ^ 2 * (15 - 4 * u) ^ 2 ≤ 49 := by
        linarith only [mul_le_mul hu2_h hQ2 (sq_nonneg _) (by norm_num)]
      have ht_uQ2 : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 ≤ 1800 * (15 / 14) * 49 := by
        have : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 = (1800 * t) * (u ^ 2 * (15 - 4 * u) ^ 2) := by
          ring
        rw [this]; exact mul_le_mul (by linarith only [ht1]) huQ2
          (mul_nonneg (sq_nonneg u) (sq_nonneg _)) (by norm_num)
      have h4u_h : (4 * u - 5) ^ 2 ≤ 16 := by nlinarith only [hu_q, hu_half]
      have hP_hi : -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤ 474 := by
        have hterm2 : 3 * u * (4 * u - 5) ^ 2 ≤ 3 * (1 / 2) * 16 :=
          mul_le_mul (by linarith only [hu_half]) h4u_h (sq_nonneg _) (by norm_num)
        have hw_sq0 : 0 ≤ (u * (2 - u)) ^ 2 := sq_nonneg _
        have hu_sq0 : 0 ≤ u ^ 2 := sq_nonneg _
        linarith only [hP_id, hw_sq0, hterm2, hu_sq0]
      have hP2 : (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤ 474 ^ 2 := by
        nlinarith only [hP0, hP_hi]
      by_cases ht_m : t ≤ 3 / 4
      · have ht3' : t ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ ht0 ht_m 3
        have ht3P2 : t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
            (3 / 4) ^ 3 * 474 ^ 2 :=
          mul_le_mul ht3' hP2 (sq_nonneg _) (by norm_num)
        have hpos_mid : 0 ≤ 60 * t ^ 2 * u * (15 - 4 * u) *
            (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) hu0) hQ0) hP0
        linarith only [hQ13, ht_uQ2, ht3P2, hpos_mid]
      · push Not at ht_m
        have ht2_lo : (3 / 4) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_m]
        have ht3P2 : t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
            (15 / 14) ^ 3 * 474 ^ 2 :=
          mul_le_mul ht3 hP2 (sq_nonneg _) (by norm_num)
        have hmid_lo : 60 * (3 / 4) ^ 2 * (1 / 4) * 13 * 370 ≤
            60 * t ^ 2 * u * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) := by
          have h1 : 60 * (3 / 4) ^ 2 * (1 / 4) ≤ 60 * t ^ 2 * u :=
            mul_le_mul (by linarith only [ht2_lo]) hu_q.le (by norm_num)
              (mul_nonneg (by norm_num) (sq_nonneg t))
          have h2 : 60 * (3 / 4) ^ 2 * (1 / 4) * 13 ≤ 60 * t ^ 2 * u * (15 - 4 * u) :=
            mul_le_mul h1 hQ13 (by norm_num)
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) hu0)
          exact mul_le_mul h2 hP_lo (by norm_num)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) hu0) hQ0)
        linarith only [hQ13, ht_uQ2, ht3P2, hmid_lo]
    · push Not at hu_half
      have huQ_hi : u * (15 - 4 * u) ≤ 11 := by
        have : u * (15 - 4 * u) = 11 - (1 - u) * (11 - 4 * u) := by ring
        have hnonneg : 0 ≤ (1 - u) * (11 - 4 * u) :=
          mul_nonneg (by linarith only [hu1]) (by linarith only [hu1])
        linarith only [this, hnonneg]
      have huQ_lo : 13 / 2 ≤ u * (15 - 4 * u) := by
        have : u * (15 - 4 * u) = 13 / 2 + (u - 1 / 2) * (13 - 4 * u) := by ring
        have hnonneg : 0 ≤ (u - 1 / 2) * (13 - 4 * u) :=
          mul_nonneg (by linarith only [hu_half]) (by linarith only [hu1])
        linarith only [this, hnonneg]
      have huQ2 : u ^ 2 * (15 - 4 * u) ^ 2 ≤ 121 := by
        have : u ^ 2 * (15 - 4 * u) ^ 2 = (u * (15 - 4 * u)) ^ 2 := by ring
        rw [this]; nlinarith only [huQ_lo, huQ_hi]
      have ht_uQ2 : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 ≤ 1800 * (15 / 14) * 121 := by
        have : 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 = (1800 * t) * (u ^ 2 * (15 - 4 * u) ^ 2) := by
          ring
        rw [this]; exact mul_le_mul (by linarith only [ht1]) huQ2
          (mul_nonneg (sq_nonneg u) (sq_nonneg _)) (by norm_num)
      have h4u_1 : (4 * u - 5) ^ 2 ≤ 9 := by nlinarith only [hu_half, hu1]
      have hP_hi : -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤ 443 := by
        have hterm2 : 3 * u * (4 * u - 5) ^ 2 ≤ 3 * 1 * 9 :=
          mul_le_mul (by linarith only [hu1]) h4u_1 (sq_nonneg _) (by norm_num)
        have hw_lo : 3 / 4 ≤ u * (2 - u) := by nlinarith only [hu_half, hu1]
        have hw_sq_lo : 9 / 16 ≤ (u * (2 - u)) ^ 2 := by nlinarith only [hw_lo]
        have hu_sq_lo : 1 / 4 ≤ u ^ 2 := by nlinarith only [hu_half]
        linarith only [hP_id, hw_sq_lo, hterm2, hu_sq_lo]
      have htP : t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ≤
          (15 / 14) * 443 :=
        mul_le_mul ht1 hP_hi hP0 (by norm_num)
      have hdiff_lo : -85 ≤
          60 * u * (15 - 4 * u) -
            t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) := by
        linarith only [huQ_lo, htP]
      have ht2P_hi : t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ≤
          (15 / 14) ^ 2 * 443 :=
        mul_le_mul ht2 hP_hi hP0 (by norm_num)
      have hcub_lo : -((15 / 14) ^ 2 * 443) * 85 ≤
          t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) *
            (60 * u * (15 - 4 * u) -
              t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450)) := by
        have ht2P0 : 0 ≤ t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) :=
          mul_nonneg (sq_nonneg t) hP0
        have hstep1 : t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) * (-85) ≤
            t ^ 2 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) *
              (60 * u * (15 - 4 * u) -
                t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450)) :=
          mul_le_mul_of_nonneg_left hdiff_lo ht2P0
        linarith only [hstep1, ht2P_hi]
      have hfac_cub := zigzag3_rk2_cubic_factor t u
      linarith only [hQ_lo, ht_uQ2, hcub_lo, hfac_cub]

private lemma zigzag3_rk2_inner_nonneg_mid {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 15 / 14)
    (hu_one : 1 < u) (hu_74 : u ≤ 7 / 4) :
    0 ≤ zigzag3RK2Inner t u := by
  have hu0 : 0 ≤ u := by linarith only [hu_one]
  have hu2 : u ≤ 2 := by linarith only [hu_74]
  have hQ8 : 8 ≤ 15 - 4 * u := by linarith only [hu_74]
  have hQ0 : 0 ≤ 15 - 4 * u := by linarith only [hQ8]
  have huQ_lo : 11 ≤ u * (15 - 4 * u) := by
    have : u * (15 - 4 * u) = 11 + (u - 1) * (11 - 4 * u) := by ring
    have hnonneg : 0 ≤ (u - 1) * (11 - 4 * u) :=
      mul_nonneg (by linarith only [hu_one]) (by linarith only [hu_74])
    linarith only [this, hnonneg]
  have huQ_14 : u * (15 - 4 * u) ≤ 14 := by
    have : u * (15 - 4 * u) = 14 + (7 / 4 - u) * (4 * u - 8) := by ring
    have hnonpos : (7 / 4 - u) * (4 * u - 8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu_74]) (by linarith only [hu_74])
    linarith only [this, hnonpos]
  have hu2Q_hi : u ^ 2 * (15 - 4 * u) ≤ 28 := by
    have : u ^ 2 * (15 - 4 * u) = 28 + (2 - u) * (4 * u ^ 2 - 7 * u - 14) := by ring
    have hneg_q : 4 * u ^ 2 - 7 * u - 14 ≤ 0 := by nlinarith only [hu_one, hu2]
    have hnonpos : (2 - u) * (4 * u ^ 2 - 7 * u - 14) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu2]) hneg_q
    linarith only [this, hnonpos]
  have hP_388 : -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤ 1553 / 4 := by
    have hid :
        -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
          392 - (2 - u) * ((u - 1) * (92 - 48 * (u - 1) ^ 2) + 15) := by ring
    have hu1_sq : (u - 1) ^ 2 ≤ 1 := by nlinarith only [hu_one, hu_74]
    have hsub_15 : 15 ≤ (u - 1) * (92 - 48 * (u - 1) ^ 2) + 15 := by
      have : 0 ≤ (u - 1) * (92 - 48 * (u - 1) ^ 2) :=
        mul_nonneg (by linarith only [hu_one]) (by linarith only [hu1_sq])
      linarith only [this]
    have h2u_lo : 1 / 4 ≤ 2 - u := by linarith only [hu_74]
    have hprod : 15 / 4 ≤ (2 - u) * ((u - 1) * (92 - 48 * (u - 1) ^ 2) + 15) := by
      linarith only [mul_le_mul h2u_lo hsub_15 (by norm_num) (by linarith only [hu2])]
    linarith only [hid, hprod]
  have hP_361 : 361 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    have hid :
        -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
          360 + 327 / 368 + 92 * ((u - 1) - 77 / 184) ^ 2 + 48 * (u - 1) ^ 3 * (2 - u) := by ring
    have hrem0 : 0 ≤ 48 * (u - 1) ^ 3 * (2 - u) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hu_one]) 3))
        (by linarith only [hu2])
    by_cases hu_118 : u ≤ 11 / 8
    · have hsq_lo : (8 / 184) ^ 2 ≤ ((u - 1) - 77 / 184) ^ 2 := by nlinarith only [hu_118]
      linarith only [hid, hsq_lo, hrem0]
    · push Not at hu_118
      have hsq0 : 0 ≤ ((u - 1) - 77 / 184) ^ 2 := sq_nonneg _
      have hcub_lo : (3 / 8) ^ 3 ≤ (u - 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hu_118]) 3
      have hrem_lo : 48 * (3 / 8) ^ 3 * (1 / 4) ≤ 48 * (u - 1) ^ 3 * (2 - u) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcub_lo (by norm_num))
          (by linarith only [hu_74]) (by norm_num) (by positivity)
      linarith only [hid, hsq0, hrem_lo]
  have hP0 : 0 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    linarith only [hP_361]
  have hP2_388 :
      (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤ (1553 / 4) ^ 2 :=
    pow_le_pow_left₀ hP0 hP_388 2
  by_cases ht_half : t ≤ 1 / 2
  · have ht_u2Q : t * (u ^ 2 * (15 - 4 * u)) ≤ 14 := by
      have hu2Q0 : 0 ≤ u ^ 2 * (15 - 4 * u) := mul_nonneg (sq_nonneg u) hQ0
      have := mul_le_mul ht_half hu2Q_hi hu2Q0 (by norm_num)
      linarith only [this]
    have hfirst : 0 ≤ 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 := by
      have : 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 =
          1800 * (15 - 4 * u) * (15 - t * (u ^ 2 * (15 - 4 * u))) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) hQ0) (by linarith only [ht_u2Q])
    have hsecond : 0 ≤ 60 * t ^ 2 * u * (15 - 4 * u) *
        (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
        t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 := by
      rw [zigzag3_rk2_cubic_factor]
      have htP : t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ≤
          (1 / 2) * (1553 / 4) :=
        mul_le_mul ht_half hP_388 hP0 (by norm_num)
      exact mul_nonneg (mul_nonneg (sq_nonneg t) hP0) (by linarith only [huQ_lo, htP])
    linarith only [hfirst, hsecond]
  · push Not at ht_half
    have hrearr :
        27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 +
            60 * t ^ 2 * u * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
            t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 =
          (27000 * (15 - 4 * u) -
              t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2) +
            60 * t * u * (15 - 4 * u) *
              (t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                30 * u * (15 - 4 * u)) := by ring
    have hbox2 :
        ∀ {a b : ℝ},
          0 ≤ a →
          a ≤ t →
          t ≤ b →
          a * 361 - 420 ≤ 0 →
          0 ≤ 27000 * 8 - b ^ 3 * (1553 / 4) ^ 2 + 60 * b * 14 * (a * 361 - 420) →
          0 ≤ 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 +
            60 * t ^ 2 * u * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
            t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 := by
      intro a b ha0 hat htb hbr_neg hnum
      have hb0 : 0 ≤ b := le_trans ha0 (le_trans hat htb)
      have ht3' : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht0 htb 3
      have ht3P2' :
          t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
            b ^ 3 * (1553 / 4) ^ 2 :=
        mul_le_mul ht3' hP2_388 (sq_nonneg _) (pow_nonneg hb0 3)
      have htP_lo : a * 361 ≤
          t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) :=
        mul_le_mul hat hP_361 (by norm_num) ht0
      have hbr_lo :
          a * 361 - 420 ≤
            t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
              30 * u * (15 - 4 * u) := by
        linarith only [htP_lo, huQ_14]
      have h60tuQ0 : 0 ≤ 60 * t * u * (15 - 4 * u) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) hu0) hQ0
      have htuQ_b : 60 * t * u * (15 - 4 * u) ≤ 60 * b * 14 := by
        have huQ0 : 0 ≤ u * (15 - 4 * u) := mul_nonneg hu0 hQ0
        have : 60 * t * u * (15 - 4 * u) = (60 * t) * (u * (15 - 4 * u)) := by ring
        rw [this]
        exact mul_le_mul (by linarith only [htb]) huQ_14 huQ0 (by linarith only [hb0])
      have h1 :
          60 * t * u * (15 - 4 * u) * (a * 361 - 420) ≤
            60 * t * u * (15 - 4 * u) *
              (t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                30 * u * (15 - 4 * u)) :=
        mul_le_mul_of_nonneg_left hbr_lo h60tuQ0
      have h2 :
          60 * b * 14 * (a * 361 - 420) ≤
            60 * t * u * (15 - 4 * u) * (a * 361 - 420) :=
        mul_le_mul_of_nonpos_right htuQ_b hbr_neg
      linarith only [hrearr, hQ8, ht3P2', h1, h2, hnum]
    rcases le_or_gt t (7 / 10) with ht_70 | ht_70
    · exact hbox2 (by norm_num) ht_half.le ht_70 (by norm_num) (by norm_num)
    rcases le_or_gt t (17 / 20) with ht_85 | ht_85
    · exact hbox2 (by norm_num) ht_70.le ht_85 (by norm_num) (by norm_num)
    rcases le_or_gt t (47 / 50) with ht_94 | ht_94
    · exact hbox2 (by norm_num) ht_85.le ht_94 (by norm_num) (by norm_num)
    rcases le_or_gt t (99 / 100) with ht_99 | ht_99
    · exact hbox2 (by norm_num) ht_94.le ht_99 (by norm_num) (by norm_num)
    rcases le_or_gt t (51 / 50) with ht_102 | ht_102
    · exact hbox2 (by norm_num) ht_99.le ht_102 (by norm_num) (by norm_num)
    rcases le_or_gt t (26 / 25) with ht_104 | ht_104
    · exact hbox2 (by norm_num) ht_102.le ht_104 (by norm_num) (by norm_num)
    rcases le_or_gt t (527 / 500) with ht_1054 | ht_1054
    · exact hbox2 (by norm_num) ht_104.le ht_1054 (by norm_num) (by norm_num)
    rcases le_or_gt t (531 / 500) with ht_1062 | ht_1062
    · exact hbox2 (by norm_num) ht_1054.le ht_1062 (by norm_num) (by norm_num)
    rcases le_or_gt t (1067 / 1000) with ht_1067 | ht_1067
    · exact hbox2 (by norm_num) ht_1062.le ht_1067 (by norm_num) (by norm_num)
    rcases le_or_gt t (107 / 100) with ht_107 | ht_107
    · exact hbox2 (by norm_num) ht_1067.le ht_107 (by norm_num) (by norm_num)
    exact hbox2 (by norm_num) ht_107.le ht1 (by norm_num) (by norm_num)

private lemma zigzag3_rk2_inner_nonneg_top {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 15 / 14)
    (hu_74 : 7 / 4 < u) (hu2 : u ≤ 2) :
    0 ≤ zigzag3RK2Inner t u := by
  have hu0 : 0 ≤ u := by linarith only [hu_74]
  have hQ_lo : 7 ≤ 15 - 4 * u := by linarith only [hu2]
  have hQ0 : 0 ≤ 15 - 4 * u := by linarith only [hQ_lo]
  have huQ_lo : 11 ≤ u * (15 - 4 * u) := by
    have : u * (15 - 4 * u) = 11 + (u - 1) * (11 - 4 * u) := by ring
    have hnonneg : 0 ≤ (u - 1) * (11 - 4 * u) :=
      mul_nonneg (by linarith only [hu_74]) (by linarith only [hu2])
    linarith only [this, hnonneg]
  have huQ_hi : u * (15 - 4 * u) ≤ 225 / 16 := by
    have : u * (15 - 4 * u) = 225 / 16 - 4 * (u - 15 / 8) ^ 2 := by ring
    linarith [this, sq_nonneg (u - 15 / 8)]
  have hu2Q_hi : u ^ 2 * (15 - 4 * u) ≤ 28 := by
    have : u ^ 2 * (15 - 4 * u) = 28 + (2 - u) * (4 * u ^ 2 - 7 * u - 14) := by ring
    have hneg_q : 4 * u ^ 2 - 7 * u - 14 ≤ 0 := by nlinarith only [hu_74, hu2]
    have hnonpos : (2 - u) * (4 * u ^ 2 - 7 * u - 14) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu2]) hneg_q
    linarith only [this, hnonpos]
  have hP_392 : -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤ 392 := by
    have hid :
        -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
          392 - (2 - u) * ((u - 1) * (92 - 48 * (u - 1) ^ 2) + 15) := by ring
    have hu1_sq : (u - 1) ^ 2 ≤ 1 := by nlinarith only [hu_74, hu2]
    have hsub_pos : 0 ≤ (u - 1) * (92 - 48 * (u - 1) ^ 2) + 15 := by
      have : 0 ≤ (u - 1) * (92 - 48 * (u - 1) ^ 2) :=
        mul_nonneg (by linarith only [hu_74]) (by linarith only [hu1_sq])
      linarith only [this]
    have hprod_nonneg : 0 ≤ (2 - u) * ((u - 1) * (92 - 48 * (u - 1) ^ 2) + 15) :=
      mul_nonneg (by linarith only [hu2]) hsub_pos
    linarith only [hid, hprod_nonneg]
  have hP_370 : 370 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    have hid :
        -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
          392 + (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) := by ring
    have hu1_lo : (3 / 4) ^ 3 ≤ (u - 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hu_74]) 3
    have hcub_lo : -87 ≤ 48 * (u - 1) ^ 3 - 92 * (u - 1) - 15 := by
      linarith only [hu1_lo, hu2]
    have h2u_le : 2 - u ≤ 1 / 4 := by linarith only [hu_74]
    have h2u0 : 0 ≤ 2 - u := by linarith only [hu2]
    have hprod : -22 ≤ (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) := by
      have h1 : (2 - u) * (-87) ≤ (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) :=
        mul_le_mul_of_nonneg_left hcub_lo h2u0
      linarith only [h1, h2u_le]
    linarith only [hid, hprod]
  have hP0 : 0 ≤ -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
    linarith only [hP_370]
  have hP2_392 : (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤ 392 ^ 2 := by
    nlinarith only [hP0, hP_392]
  by_cases ht_half : t ≤ 1 / 2
  · have ht_u2Q : t * (u ^ 2 * (15 - 4 * u)) ≤ 14 := by
      have hu2Q0 : 0 ≤ u ^ 2 * (15 - 4 * u) := mul_nonneg (sq_nonneg u) hQ0
      have := mul_le_mul ht_half hu2Q_hi hu2Q0 (by norm_num)
      linarith only [this]
    have hfirst : 0 ≤ 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 := by
      have : 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 =
          1800 * (15 - 4 * u) * (15 - t * (u ^ 2 * (15 - 4 * u))) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) hQ0) (by linarith only [ht_u2Q])
    have hsecond : 0 ≤ 60 * t ^ 2 * u * (15 - 4 * u) *
        (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
        t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 := by
      rw [zigzag3_rk2_cubic_factor]
      have htP : t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ≤
          (1 / 2) * 392 :=
        mul_le_mul ht_half hP_392 hP0 (by norm_num)
      exact mul_nonneg (mul_nonneg (sq_nonneg t) hP0) (by linarith only [huQ_lo, htP])
    linarith only [hfirst, hsecond]
  · push Not at ht_half
    have hrearr :
        27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 +
            60 * t ^ 2 * u * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
            t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 =
          (27000 * (15 - 4 * u) -
              t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2) +
            60 * t * u * (15 - 4 * u) *
              (t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                30 * u * (15 - 4 * u)) := by ring
    have hbox :
        ∀ {a b : ℝ},
          0 ≤ a →
          a ≤ t →
          t ≤ b →
          a * 370 - 30 * (225 / 16) ≤ 0 →
          0 ≤ 27000 * 7 - b ^ 3 * 392 ^ 2 +
            60 * b * (225 / 16) * (a * 370 - 30 * (225 / 16)) →
          0 ≤ 27000 * (15 - 4 * u) - 1800 * t * u ^ 2 * (15 - 4 * u) ^ 2 +
            60 * t ^ 2 * u * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
            t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 := by
      intro a b ha0 hat htb hbr_neg hnum
      have hb0 : 0 ≤ b := le_trans ha0 (le_trans hat htb)
      have ht3' : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht0 htb 3
      have ht3P2' :
          t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
            b ^ 3 * 392 ^ 2 :=
        mul_le_mul ht3' hP2_392 (sq_nonneg _) (pow_nonneg hb0 3)
      have htP_lo : a * 370 ≤
          t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) :=
        mul_le_mul hat hP_370 (by norm_num) ht0
      have hbr_lo :
          a * 370 - 30 * (225 / 16) ≤
            t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
              30 * u * (15 - 4 * u) := by
        linarith only [htP_lo, huQ_hi]
      have h60tuQ0 : 0 ≤ 60 * t * u * (15 - 4 * u) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) hu0) hQ0
      have htuQ_b : 60 * t * u * (15 - 4 * u) ≤ 60 * b * (225 / 16) := by
        have huQ0 : 0 ≤ u * (15 - 4 * u) := mul_nonneg hu0 hQ0
        have : 60 * t * u * (15 - 4 * u) = (60 * t) * (u * (15 - 4 * u)) := by ring
        rw [this]
        exact mul_le_mul (by linarith only [htb]) huQ_hi huQ0 (by linarith only [hb0])
      have h1 :
          60 * t * u * (15 - 4 * u) * (a * 370 - 30 * (225 / 16)) ≤
            60 * t * u * (15 - 4 * u) *
              (t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                30 * u * (15 - 4 * u)) :=
        mul_le_mul_of_nonneg_left hbr_lo h60tuQ0
      have h2 :
          60 * b * (225 / 16) * (a * 370 - 30 * (225 / 16)) ≤
            60 * t * u * (15 - 4 * u) * (a * 370 - 30 * (225 / 16)) :=
        mul_le_mul_of_nonpos_right htuQ_b hbr_neg
      linarith only [hrearr, hQ_lo, ht3P2', h1, h2, hnum]
    by_cases ht_65 : t ≤ 13 / 20
    · exact hbox (by norm_num) ht_half.le ht_65 (by norm_num) (by norm_num)
    · push Not at ht_65
      by_cases ht_76 : t ≤ 19 / 25
      · exact hbox (by norm_num) ht_65.le ht_76 (by norm_num) (by norm_num)
      · push Not at ht_76
        by_cases ht_83 : t ≤ 83 / 100
        · exact hbox (by norm_num) ht_76.le ht_83 (by norm_num) (by norm_num)
        · push Not at ht_83
          by_cases ht_87 : t ≤ 87 / 100
          · exact hbox (by norm_num) ht_83.le ht_87 (by norm_num) (by norm_num)
          · push Not at ht_87
            by_cases ht_90 : t ≤ 9 / 10
            · exact hbox (by norm_num) ht_87.le ht_90 (by norm_num) (by norm_num)
            · push Not at ht_90
              by_cases ht_915 : t ≤ 915 / 1000
              · exact hbox (by norm_num) ht_90.le ht_915 (by norm_num) (by norm_num)
              · push Not at ht_915
                have hr0 : 0 ≤ 2 - u := by linarith only [hu2]
                have hr_hi : 2 - u ≤ 1 / 4 := by linarith only [hu_74]
                have hs0 : 0 ≤ 15 / 14 - t := by linarith only [ht1]
                have hP_r_hi :
                    -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 ≤
                      392 - 36 * (2 - u) := by
                  have hid :
                      -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
                        392 + (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) := by ring
                  have hu1_cube : (u - 1) ^ 3 ≤ 1 := by
                    have hu1_0 : 0 ≤ u - 1 := by linarith only [hu_74]
                    have hu1_1 : u - 1 ≤ 1 := by linarith only [hu2]
                    have hu1_sq : (u - 1) ^ 2 ≤ 1 := by nlinarith only [hu1_0, hu1_1]
                    have : (u - 1) ^ 3 = (u - 1) * (u - 1) ^ 2 := by ring
                    rw [this]; nlinarith only [hu1_0, hu1_1, hu1_sq]
                  have hcub_hi : 48 * (u - 1) ^ 3 - 92 * (u - 1) - 15 ≤ -36 := by
                    linarith only [hu_74, hu1_cube]
                  have hprod : (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) ≤
                      (2 - u) * (-36) :=
                    mul_le_mul_of_nonneg_left hcub_hi hr0
                  linarith only [hid, hprod]
                have hP2_r :
                    (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
                      392 ^ 2 - 27900 * (2 - u) := by
                  have hsq1 :
                      (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
                        (392 - 36 * (2 - u)) ^ 2 :=
                    pow_le_pow_left₀ hP0 hP_r_hi 2
                  have hr_sq : (2 - u) ^ 2 ≤ (1 / 4) * (2 - u) := by nlinarith only [hr0, hr_hi]
                  have hsq2 : (392 - 36 * (2 - u)) ^ 2 ≤ 392 ^ 2 - 27900 * (2 - u) := by
                    have : (392 - 36 * (2 - u)) ^ 2 =
                        392 ^ 2 - 28224 * (2 - u) + 1296 * (2 - u) ^ 2 := by ring
                    linarith only [this, hr_sq]
                  linarith only [hsq1, hsq2]
                have ht3_s :
                    t ^ 3 ≤ (15 / 14) ^ 3 - (294 / 100) * (15 / 14 - t) := by
                  have hid :
                      (15 / 14) ^ 3 - t ^ 3 =
                        (15 / 14 - t) * ((15 / 14) ^ 2 + (15 / 14) * t + t ^ 2) := by ring
                  have ht2_lo : (915 / 1000) ^ 2 ≤ t ^ 2 := by nlinarith only [ht_915]
                  have hquad : 294 / 100 ≤ (15 / 14) ^ 2 + (15 / 14) * t + t ^ 2 := by
                    linarith only [ht_915, ht2_lo]
                  have hprod := mul_le_mul_of_nonneg_left hquad hs0
                  have hcomm :
                      (294 / 100) * (15 / 14 - t) = (15 / 14 - t) * (294 / 100) := by ring
                  linarith only [hid, hprod, hcomm]
                have hP2_r0 : 0 ≤ 392 ^ 2 - 27900 * (2 - u) := by linarith only [hr0, hr_hi]
                have ht3P2_rs :
                    t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 ≤
                      189000 - 34315 * (2 - u) - 402486 * (15 / 14 - t) := by
                  have hrhs0 : 0 ≤ (15 / 14) ^ 3 - (294 / 100) * (15 / 14 - t) := by
                    norm_num; linarith only [ht_915]
                  have h1 := mul_le_mul ht3_s hP2_r (sq_nonneg _) hrhs0
                  have hmul_id :
                      ((15 / 14) ^ 3 - (294 / 100) * (15 / 14 - t)) *
                          (392 ^ 2 - 27900 * (2 - u)) =
                        189000 - (15 / 14) ^ 3 * 27900 * (2 - u) -
                          (294 / 100) * 392 ^ 2 * (15 / 14 - t) +
                          (294 / 100) * 27900 * (15 / 14 - t) * (2 - u) := by ring
                  have hcross_rs :
                      (294 / 100) * 27900 * (15 / 14 - t) * (2 - u) ≤
                        (294 / 100) * 27900 * (15 / 14 - t) * (1 / 4) := by
                    have : 0 ≤ (294 / 100) * 27900 * (15 / 14 - t) := mul_nonneg (by norm_num) hs0
                    exact mul_le_mul_of_nonneg_left hr_hi this
                  have hcross_eq :
                      (294 / 100) * 27900 * (15 / 14 - t) * (1 / 4) =
                        (205065 / 10) * (15 / 14 - t) := by ring
                  linarith only [h1, hmul_id, hcross_rs, hcross_eq, hr0, hs0]
                have hQ_r : 27000 * (15 - 4 * u) = 189000 + 108000 * (2 - u) := by ring
                have hfirst_rs :
                    142315 * (2 - u) + 402486 * (15 / 14 - t) ≤
                      27000 * (15 - 4 * u) -
                        t ^ 3 * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2 := by
                  linarith only [hQ_r, ht3P2_rs]
                have hP_r_lo :
                    392 - 87 * (2 - u) ≤
                      -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 := by
                  have hid :
                      -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450 =
                        392 + (2 - u) * (48 * (u - 1) ^ 3 - 92 * (u - 1) - 15) := by ring
                  have hu1_lo : (3 / 4) ^ 3 ≤ (u - 1) ^ 3 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith only [hu_74]) 3
                  have hcub_lo : -87 ≤ 48 * (u - 1) ^ 3 - 92 * (u - 1) - 15 := by
                    linarith only [hu1_lo, hu2]
                  have hprod := mul_le_mul_of_nonneg_left hcub_lo hr0
                  linarith only [hid, hprod]
                have huQ_r : u * (15 - 4 * u) ≤ 14 + (2 - u) := by
                  have hid : u * (15 - 4 * u) = 14 + (2 - u) - 4 * (2 - u) ^ 2 := by ring
                  have hsq0 : 0 ≤ 4 * (2 - u) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
                  linarith only [hid, hsq0]
                have htP_rs :
                    420 - 94 * (2 - u) - 392 * (15 / 14 - t) ≤
                      t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) := by
                  have hP_r0 : 0 ≤ 392 - 87 * (2 - u) := by linarith only [hr_hi]
                  have h1 := mul_le_mul_of_nonneg_left hP_r_lo ht0
                  have h2 := mul_le_mul_of_nonneg_right
                    (show 15 / 14 - (15 / 14 - t) ≤ t by linarith) hP_r0
                  have hmul_id :
                      (15 / 14 - (15 / 14 - t)) * (392 - 87 * (2 - u)) =
                        420 - (1305 / 14) * (2 - u) - 392 * (15 / 14 - t) +
                          87 * (15 / 14 - t) * (2 - u) := by ring
                  have hcross_pos : 0 ≤ 87 * (15 / 14 - t) * (2 - u) :=
                    mul_nonneg (mul_nonneg (by norm_num) hs0) hr0
                  linarith only [h1, h2, hmul_id, hcross_pos, hr0]
                have hbr_rs :
                    -124 * (2 - u) - 392 * (15 / 14 - t) ≤
                      t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                        30 * u * (15 - 4 * u) := by
                  linarith only [htP_rs, huQ_r]
                have hcross_rs :
                    -113708 * (2 - u) - 359464 * (15 / 14 - t) ≤
                      60 * t * u * (15 - 4 * u) *
                        (t * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) -
                          30 * u * (15 - 4 * u)) := by
                  have h60tuQ0 : 0 ≤ 60 * t * u * (15 - 4 * u) :=
                    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0) hu0) hQ0
                  have htuQ_hi : 60 * t * u * (15 - 4 * u) ≤ 60 * (15 / 14) * (225 / 16) := by
                    have huQ0 : 0 ≤ u * (15 - 4 * u) := mul_nonneg hu0 hQ0
                    have : 60 * t * u * (15 - 4 * u) = (60 * t) * (u * (15 - 4 * u)) := by ring
                    rw [this]
                    exact mul_le_mul (by linarith only [ht1]) huQ_hi huQ0 (by norm_num)
                  have hbr_nonpos : -124 * (2 - u) - 392 * (15 / 14 - t) ≤ 0 := by
                    linarith only [hr0, hs0]
                  have h1 := mul_le_mul_of_nonneg_left hbr_rs h60tuQ0
                  have h2 := mul_le_mul_of_nonpos_right htuQ_hi hbr_nonpos
                  have hexp :
                      60 * (15 / 14) * (225 / 16) * (-124 * (2 - u) - 392 * (15 / 14 - t)) =
                        -(1569375 / 14) * (2 - u) - (4961250 / 14) * (15 / 14 - t) := by ring
                  linarith only [h1, h2, hexp, hr0, hs0]
                linarith only [hrearr, hfirst_rs, hcross_rs, hr0, hs0]

private lemma zigzag3_rk2_inner_nonneg {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 15 / 14)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    0 ≤ zigzag3RK2Inner t u := by
  by_cases hu1 : u ≤ 1
  · exact zigzag3_rk2_inner_nonneg_le_one ht0 ht1 hu0 hu1
  · push Not at hu1
    by_cases hu_74 : u ≤ 7 / 4
    · exact zigzag3_rk2_inner_nonneg_mid ht0 ht1 hu1 hu_74
    · push Not at hu_74
      exact zigzag3_rk2_inner_nonneg_top ht0 ht1 hu_74 hu2

/-- Third-order forward-first zigzag scheme + RK2 is conditionally stable if and only if
`-15 / 14 \le \lambda \le 0`. -/
theorem zigzag3_rk2_stable_iff {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3) ↔
      -15 / 14 ≤ lam ∧ lam ≤ 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hnormSq : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      let P3 := -48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450
      Complex.normSq (rk2Amplification lam kappa
        (zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 3)) - 1 =
        (lam * u / 202500) *
          (27000 * u * (15 - 4 * u) + 1800 * lam * u ^ 3 * (15 - 4 * u) ^ 2 +
            60 * lam ^ 2 * u ^ 2 * (15 - 4 * u) * P3 + lam ^ 3 * u * P3 ^ 2) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [rk2Amplification_def, vonNeumannArg_def]
    · rw [rk2Amplification_def, heunTableau_stabilityFunction,
        zigzag3_vonNeumannArg lam hkmax hkappa, normSq_rk2_sub_one]
      have hexp3 : Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) ^ 3 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp3, exp_neg_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [pow_three, sq, Complex.normSq_apply, Complex.mul_re, Complex.div_ofNat_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.mul_im, Complex.div_ofNat_im, Complex.sub_im, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      have hsc : Real.sin (Real.pi * kappa) ^ 2 + Real.cos (Real.pi * kappa) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      generalize Real.sin (Real.pi * kappa) = s at hsc ⊢
      generalize Real.cos (Real.pi * kappa) = c at hsc ⊢
      simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, zero_div]
      have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
      have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
      have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
      have hs10 : s ^ 10 = (1 - c ^ 2) ^ 5 := by rw [show s ^ 10 = (s ^ 2) ^ 5 by ring, hs2]
      have hs12 : s ^ 12 = (1 - c ^ 2) ^ 6 := by rw [show s ^ 12 = (s ^ 2) ^ 6 by ring, hs2]
      ring_nf; simp only [hs12, hs10, hs8, hs6, hs4, hs2]; ring
  constructor
  · intro hstab
    have hnyq := (norm_le_one_iff_normSq_le_one _).mp (hstab 1 (by simp))
    dsimp only at hnyq
    have h1 : Complex.normSq (rk2Amplification lam 1
        (zigzagSigma 1 (nyquistWavenumber dx) (1 * nyquistWavenumber dx) 3)) - 1 =
        (56 / 50625) * (lam * (14 * lam + 15)) * (196 * lam ^ 2 + 210 * lam + 225) := by
      rw [hnormSq 1, mul_one, Real.cos_pi]
      ring
    have hquad : 0 < 196 * lam ^ 2 + 210 * lam + 225 := by
      nlinarith [sq_nonneg (14 * lam + 15 / 2)]
    have hneg_prod :
        (56 / 50625) * (lam * (14 * lam + 15)) * (196 * lam ^ 2 + 210 * lam + 225) ≤ 0 := by
      linarith only [hnyq, h1]
    have h2 : lam * (14 * lam + 15) ≤ 0 := by
      by_contra hnot
      push Not at hnot
      have hpos_prod :
          0 < (56 / 50625) * (lam * (14 * lam + 15)) * (196 * lam ^ 2 + 210 * lam + 225) :=
        mul_pos (mul_pos (by norm_num) hnot) hquad
      linarith only [hneg_prod, hpos_prod]
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩ kappa _
    rw [norm_le_one_iff_normSq_le_one, ← sub_nonpos]
    have h1 := hnormSq kappa
    let u := 1 - Real.cos (Real.pi * kappa)
    change _ = (lam * u / 202500) *
      (27000 * u * (15 - 4 * u) + 1800 * lam * u ^ 3 * (15 - 4 * u) ^ 2 +
        60 * lam ^ 2 * u ^ 2 * (15 - 4 * u) *
          (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) +
        lam ^ 3 * u * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2) at h1
    have ht0 : 0 ≤ -lam := by linarith only [hhi]
    have ht1 : -lam ≤ 15 / 14 := by linarith only [hlo]
    have hu0 : 0 ≤ u := by dsimp [u]; linarith only [Real.cos_le_one (Real.pi * kappa)]
    have hu2 : u ≤ 2 := by dsimp [u]; linarith only [Real.neg_one_le_cos (Real.pi * kappa)]
    have hinner : 0 ≤ zigzag3RK2Inner (-lam) u := zigzag3_rk2_inner_nonneg ht0 ht1 hu0 hu2
    have hfac :
        (lam * u / 202500) *
          (27000 * u * (15 - 4 * u) + 1800 * lam * u ^ 3 * (15 - 4 * u) ^ 2 +
            60 * lam ^ 2 * u ^ 2 * (15 - 4 * u) *
              (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) +
            lam ^ 3 * u * (-48 * u ^ 4 + 240 * u ^ 3 - 340 * u ^ 2 + 75 * u + 450) ^ 2) =
          -((-lam * u ^ 2 / 202500) * zigzag3RK2Inner (-lam) u) := by
      dsimp only [zigzag3RK2Inner]; ring
    have hpref : 0 ≤ -lam * u ^ 2 / 202500 :=
      div_nonneg (mul_nonneg ht0 (sq_nonneg u)) (by norm_num)
    have hprod : 0 ≤ (-lam * u ^ 2 / 202500) * zigzag3RK2Inner (-lam) u :=
      mul_nonneg hpref hinner
    linarith only [h1, hfac, hprod]

private lemma zigzag4_rk2_contra {lam u re nsq : ℝ} (hlam : lam ≠ 0)
    (hu_pos : 0 < u) (hu_half : u ≤ 1 / 2)
    (hu_lt : u < (1 / 9) * lam ^ 4 / (2 * |lam| + 4 * |lam| ^ 3))
    (h1 : 2 * re + 2 * re ^ 2 + re * nsq + (1 / 4) * nsq ^ 2 ≤ 0)
    (hre : re = (2 * lam / 105) * u ^ 3 * (28 - 9 * u))
    (hnsq_lo : (lam / 105) ^ 2 * u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 ≤ nsq)
    (hnsq_hi : nsq ≤ (lam / 105) ^ 2 * (4 * u ^ 6 * (28 - 9 * u) ^ 2 +
      u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2)) : False := by
  have hu0 : 0 ≤ u := hu_pos.le
  have hu1 : u ≤ 1 := by linarith only [hu_half]
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  have hden_pos : 0 < 2 * |lam| + 4 * |lam| ^ 3 := by positivity
  have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_half]
  have hu2_le_u : u ^ 2 ≤ u := by nlinarith only [hu0, hu_half]
  have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
  have hu3_le_u : u ^ 3 ≤ u := by
    have : u ^ 3 = u * u ^ 2 := by ring
    rw [this]; nlinarith only [hu0, hu_half, hu2_le_u]
  have hu4_le_u3 : u ^ 4 ≤ u ^ 3 := by
    have : u ^ 4 = u ^ 3 * u := by ring
    rw [this]; nlinarith only [hu3_pos, hu_half]
  have hu6_le_u : u ^ 6 ≤ u := by
    have : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [this]; nlinarith only [hu3_pos, hu3_le_u, hu_half]
  have hpoly_lo : 70 ≤ 105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3 := by
    linarith only [hu0, hu2_le, hu3_pos]
  have hpoly_pos : 0 ≤ 105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3 := by linarith only [hpoly_lo]
  have hpoly_hi : 105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3 ≤ 132 := by
    have hu2_0 : 0 ≤ u ^ 2 := sq_nonneg u
    linarith only [hu_half, hu2_0, hu3_le_u]
  have hpoly_sq_lo : 4900 ≤ (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 := by
    nlinarith only [hpoly_lo]
  have hpoly_sq_hi : (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 ≤ 17424 := by
    nlinarith only [hpoly_pos, hpoly_hi]
  have hnsq_ge : (2 / 3) * lam ^ 2 * u ≤ nsq := by
    refine le_trans ?_ hnsq_lo
    have hstep1 : 7350 ≤ (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 := by
      have h := mul_le_mul (by linarith only [hu_half] : (3 / 2 : ℝ) ≤ 2 - u) hpoly_sq_lo
        (by norm_num) (by linarith only [hu_half])
      linarith only [h]
    have hstep2 : (lam / 105) ^ 2 * u * 7350 ≤
        (lam / 105) ^ 2 * u * ((2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2) :=
      mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (sq_nonneg _) hu0)
    have hid : (lam / 105) ^ 2 * u * 7350 = (2 / 3) * lam ^ 2 * u := by ring
    linarith only [hstep2, hid]
  have hnsq_le : nsq ≤ 4 * lam ^ 2 * u := by
    refine le_trans hnsq_hi ?_
    have h28_sq : (28 - 9 * u) ^ 2 ≤ 784 := by nlinarith only [hu0, hu_half]
    have ht1 : 4 * u ^ 6 * (28 - 9 * u) ^ 2 ≤ 4 * u * 784 := by
      have := mul_le_mul (by linarith only [hu6_le_u] : 4 * u ^ 6 ≤ 4 * u) h28_sq
        (sq_nonneg _) (by linarith only [hu0])
      linarith only [this]
    have ht2 : u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 ≤ 2 * u * 17424 := by
      have h2u : u * (2 - u) ≤ 2 * u := by nlinarith only [hu0]
      have := mul_le_mul h2u hpoly_sq_hi (sq_nonneg _) (by linarith only [hu0])
      linarith only [this]
    have hsum : 4 * u ^ 6 * (28 - 9 * u) ^ 2 +
        u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 ≤ 37984 * u := by
      linarith only [ht1, ht2]
    have hprod := mul_le_mul_of_nonneg_left hsum (sq_nonneg (lam / 105))
    have hid : (lam / 105) ^ 2 * (37984 * u) ≤ 4 * lam ^ 2 * u := by
      have : 4 * lam ^ 2 * u - (lam / 105) ^ 2 * (37984 * u) = (6116 / 11025) * lam ^ 2 * u := by
        ring
      have hnonneg : 0 ≤ (6116 / 11025) * lam ^ 2 * u :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg lam)) hu0
      linarith only [this, hnonneg]
    linarith only [hprod, hid]
  have hquart : (1 / 9) * lam ^ 4 * u ^ 2 ≤ (1 / 4) * nsq ^ 2 := by
    have h0 : 0 ≤ (2 / 3) * lam ^ 2 * u :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg lam)) hu0
    have hnsq_sq : ((2 / 3) * lam ^ 2 * u) ^ 2 ≤ nsq ^ 2 := by nlinarith only [h0, hnsq_ge]
    have hid : (1 / 4) * ((2 / 3) * lam ^ 2 * u) ^ 2 = (1 / 9) * lam ^ 4 * u ^ 2 := by ring
    linarith only [hnsq_sq, hid]
  have hre_abs : |re| ≤ |lam| * u ^ 3 := by
    rw [hre]
    have habs_eq : |(2 * lam / 105) * u ^ 3 * (28 - 9 * u)| =
        (2 * (28 - 9 * u) / 105) * (|lam| * u ^ 3) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 105),
        abs_of_pos hu3_pos,
        abs_of_pos (by linarith only [hu_half] : 0 < 28 - 9 * u)]
      ring
    rw [habs_eq]
    have hcoeff : 2 * (28 - 9 * u) / 105 ≤ 1 := by linarith only [hu0]
    have hprod := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hlam_pos.le hu3_pos.le)
    linarith only [hprod]
  have h2re_lo : -(2 * |lam| * u ^ 3) ≤ 2 * re := by
    have h := neg_abs_le re
    linarith only [h, hre_abs]
  have hrensq_abs : |re * nsq| ≤ 4 * |lam| ^ 3 * u ^ 3 := by
    rw [abs_mul]
    have hnsq0 : 0 ≤ nsq := by
      have : 0 ≤ (2 / 3) * lam ^ 2 * u :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg lam)) hu0
      linarith only [this, hnsq_ge]
    rw [abs_of_nonneg hnsq0]
    have hlam2 : lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    have hnsq_abs : nsq ≤ 4 * |lam| ^ 2 * u := by rw [← hlam2]; exact hnsq_le
    have hmul := mul_le_mul hre_abs hnsq_abs hnsq0 (mul_nonneg hlam_pos.le hu3_pos.le)
    have h4 : (|lam| * u ^ 3) * (4 * |lam| ^ 2 * u) = 4 * |lam| ^ 3 * u ^ 4 := by ring
    have h4_le : 4 * |lam| ^ 3 * u ^ 4 ≤ 4 * |lam| ^ 3 * u ^ 3 :=
      mul_le_mul_of_nonneg_left hu4_le_u3 (mul_nonneg (by norm_num) (pow_nonneg hlam_pos.le 3))
    linarith only [hmul, h4, h4_le]
  have hrensq_lo : -(4 * |lam| ^ 3 * u ^ 3) ≤ re * nsq := by
    have h := neg_abs_le (re * nsq)
    linarith only [h, hrensq_abs]
  have hlin_lo : -((2 * |lam| + 4 * |lam| ^ 3) * u ^ 3) ≤ 2 * re + re * nsq := by
    have hid : (2 * |lam| + 4 * |lam| ^ 3) * u ^ 3 = 2 * |lam| * u ^ 3 + 4 * |lam| ^ 3 * u ^ 3 := by
      ring
    linarith only [h2re_lo, hrensq_lo, hid]
  have hre2_0 : 0 ≤ 2 * re ^ 2 := mul_nonneg (by norm_num) (sq_nonneg re)
  have hsum_pos : (1 / 9) * lam ^ 4 * u ^ 2 - (2 * |lam| + 4 * |lam| ^ 3) * u ^ 3 ≤ 0 := by
    linarith only [h1, hquart, hlin_lo, hre2_0]
  rw [lt_div_iff₀ hden_pos] at hu_lt
  have hmul_u2 := mul_lt_mul_of_pos_left hu_lt (pow_pos hu_pos 2)
  have hid_u : u ^ 2 * (u * (2 * |lam| + 4 * |lam| ^ 3)) = (2 * |lam| + 4 * |lam| ^ 3) * u ^ 3 := by
    ring
  have hid_r : u ^ 2 * ((1 / 9) * lam ^ 4) = (1 / 9) * lam ^ 4 * u ^ 2 := by ring
  have hdiv_u : (2 * |lam| + 4 * |lam| ^ 3) * u ^ 3 < (1 / 9) * lam ^ 4 * u ^ 2 := by
    linarith only [hmul_u2, hid_u, hid_r]
  linarith only [hsum_pos, hdiv_u]

/-- Fourth-order forward-first zigzag scheme + RK2 is unconditionally unstable (`\lambda = 0`). -/
theorem zigzag4_rk2_unstable {dx : ℝ} (hdx : dx ≠ 0) (lam : ℝ) :
    IsRK2Stable lam
      (fun kappa ↦ zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 4) ↔
      lam = 0 := by
  have hkmax : nyquistWavenumber dx ≠ 0 := div_ne_zero Real.pi_ne_zero hdx
  have hdecomp : ∀ kappa : ℝ,
      let u := 1 - Real.cos (Real.pi * kappa)
      let w := vonNeumannArg lam kappa
        (zigzagSigma 1 (nyquistWavenumber dx) (kappa * nyquistWavenumber dx) 4)
      w.re = (2 * lam / 105) * u ^ 3 * (28 - 9 * u) ∧
        (lam / 105) ^ 2 * u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2 ≤
          Complex.normSq w ∧
        Complex.normSq w ≤
          (lam / 105) ^ 2 * (4 * u ^ 6 * (28 - 9 * u) ^ 2 +
            u * (2 - u) * (105 + 35 * u - 70 * u ^ 2 + 18 * u ^ 3) ^ 2) := by
    intro kappa
    dsimp only
    by_cases hkappa : kappa = 0
    · subst hkappa
      simp [vonNeumannArg_def]
    · rw [zigzag4_vonNeumannArg lam hkmax hkappa]
      have hexp3 : Complex.exp (3 * Complex.I * Real.pi * (kappa : ℂ)) =
          Complex.exp (((Real.pi * kappa : ℝ) : ℂ) * Complex.I) ^ 3 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hexp4 : Complex.exp (-4 * Complex.I * Real.pi * (kappa : ℂ)) =
          (Complex.exp (((-(Real.pi * kappa) : ℝ) : ℂ) * Complex.I)) ^ 4 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hpow4 : ∀ z : ℂ, z ^ 4 = z * z * z * z := fun z ↦ by ring
      rw [hexp4, hexp3, exp_neg_two_I_pi_mul_eq, exp_I_pi_mul_eq, Complex.exp_mul_I,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hpow4]
      simp only [pow_three, sq, Complex.normSq_apply, Complex.mul_re,
        Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.div_ofNat_im,
        Complex.sub_im, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat]
      have hsc : Real.sin (Real.pi * kappa) ^ 2 + Real.cos (Real.pi * kappa) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      generalize Real.sin (Real.pi * kappa) = s at hsc ⊢
      generalize Real.cos (Real.pi * kappa) = c at hsc ⊢
      simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
      have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hsc
      have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      have hs6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
      have hs8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [show s ^ 8 = (s ^ 2) ^ 4 by ring, hs2]
      refine ⟨?_, ?_, ?_⟩
      · ring_nf; simp only [hs4, hs2]; ring
      · rw [← sub_nonneg]
        have hsq : 0 ≤ (2 * lam / 105 * (1 - c) ^ 3 * (28 - 9 * (1 - c))) ^ 2 := sq_nonneg _
        ring_nf at hsq ⊢
        simp only [hs8, hs6, hs4, hs2] at hsq ⊢
        linarith only [hsq]
      · rw [← sub_nonneg]
        ring_nf; simp only [hs8, hs6, hs4, hs2]; ring_nf; norm_num
  constructor
  · intro hstab
    by_contra hlam
    have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
    let u := min (1 / 2) ((1 / 18) * lam ^ 4 / (2 * |lam| + 4 * |lam| ^ 3))
    have hden_pos : 0 < 2 * |lam| + 4 * |lam| ^ 3 := by positivity
    have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
    have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hu_le_half : u ≤ 1 / 2 := min_le_left _ _
    have hu_lt : u < (1 / 9) * lam ^ 4 / (2 * |lam| + 4 * |lam| ^ 3) := by
      have hle : u ≤ (1 / 18) * lam ^ 4 / (2 * |lam| + 4 * |lam| ^ 3) := min_le_right _ _
      have hpos4 : 0 < lam ^ 4 := by positivity
      rw [lt_div_iff₀ hden_pos]
      rw [le_div_iff₀ hden_pos] at hle
      linarith only [hle, hpos4]
    obtain ⟨kappa, hkappa_le, _, hcos⟩ := exists_cos_eq_one_sub hu_pos hu_le1
    have h1 := (norm_le_one_iff_normSq_le_one _).mp (hstab kappa hkappa_le)
    rw [← sub_nonpos, rk2Amplification_def, heunTableau_stabilityFunction,
      normSq_rk2_sub_one] at h1
    obtain ⟨hre, hnsq_lo, hnsq_hi⟩ := hdecomp kappa
    have hu_eq : 1 - Real.cos (Real.pi * kappa) = u := by linarith only [hcos]
    rw [hu_eq] at hre hnsq_lo hnsq_hi
    exact zigzag4_rk2_contra hlam hu_pos hu_le_half hu_lt h1 hre hnsq_lo hnsq_hi
  · rintro rfl kappa _
    rw [norm_le_one_iff_normSq_le_one, ← sub_nonpos, rk2Amplification_def,
      heunTableau_stabilityFunction, normSq_rk2_sub_one]
    simp [vonNeumannArg_def]

end Papers.arxiv_2505_17969
