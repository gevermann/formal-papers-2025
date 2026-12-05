module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02546.ThermodynamicGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# High-Temperature Asymptotic Expansion for $\alpha$-Statistics

Formalizes the second-order high-temperature ($y \to +\infty$, $z = e^{-\gamma} \to 0^+$)
expansions of $n(\alpha, y)$, $-\partial_y n(\alpha, y)$, $\partial_y^2 n(\alpha, y)$, the moment
integrals $M_p, J_p, K_p$, the thermodynamic scalar curvature limit
$R(\alpha, 1, e^{-\gamma}) \to \frac{(D/\sigma + 1)(1 - 2\alpha)}{2^{D/\sigma + 2}}$, and the
$\alpha = 1/2$ third-order $O(e^{-5\gamma})$ boundary scaling
$e^\gamma R(1/2, 1, e^{-\gamma}) \to -\frac{2(D/\sigma + 1)}{3^{D/\sigma + 1}} < 0$ in
Section 6 of M. H. Naghizadeh Ardabili, Omid Yahyayi Monem, M. Nattagh Najafi, and
H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics* (`arXiv:2511.02546v1`,
`BPT.tex:413-447`).

## Main declarations

* `exists_inPhiDomain_of_le_one`: nonemptiness of `inPhiDomain alpha` for all $\alpha \le 1$.
* `nOfPhi_large_y_expansion`, `neg_deriv_nOfPhi_large_y_expansion`,
  `iteratedDeriv_two_nOfPhi_large_y_expansion`: $O(e^{-3y})$ expansions of $n$, $-n'$, and $n''$.
* `momentIntegral_large_gamma_expansion`, `negDerivMomentIntegral_large_gamma_expansion`,
  `secondDerivMomentIntegral_large_gamma_expansion`: $O(e^{-3\gamma})$ expansions of
  $M_p$, $J_p$, and $K_p$.
* `wOfPhi_half`, `nOfPhi_half`, `nOfPhi_half_eq_exp_mul_rpow`: exact closed forms at
  $\alpha = 1/2$.
* `tendsto_curvature_large_gamma`, `tendsto_exp_mul_curvature_half_large_gamma`,
  `curvature_pos_large_gamma`, `curvature_neg_large_gamma`: exact small-fugacity curvature limits
  and high-temperature sign classification on $0 \le \alpha < 1/2$ and $1/2 \le \alpha \le 1$.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology

/-- Every statistical parameter `alpha ≤ 1` has a nonempty `inPhiDomain alpha`. -/
theorem exists_inPhiDomain_of_le_one {alpha : ℝ} (ha : alpha ≤ 1) :
    ∃ y₀ : ℝ, inPhiDomain alpha y₀ := by
  rcases lt_trichotomy alpha 0 with ha0 | rfl | ha0
  · refine ⟨-Real.log ((2 - 2 * alpha) ^ (alpha - 1) * (-2 * alpha) ^ (-alpha)) + 1,
      Or.inr (Or.inr ⟨ha0, by linarith⟩)⟩
  · exact ⟨1, Or.inr (Or.inl ⟨rfl, zero_lt_one⟩)⟩
  · exact ⟨0, Or.inl ⟨ha0, ha⟩⟩

private theorem log_one_add_sub_quadratic_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2)| ≤ 2 * |t| ^ 3 := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf_diff : ∀ x ∈ Icc (-|t|) |t|, DifferentiableAt ℝ f x := fun x hx ↦ by
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [(abs_le.mp ((abs_le.mpr hx).trans ht)).1]
    exact (((hasDerivAt_id x).const_add 1).log hx1).differentiableAt.sub
      (differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2))
  have hf_bd : ∀ x ∈ Icc (-|t|) |t|, ‖deriv f x‖ ≤ 2 * t ^ 2 := fun x hx ↦ by
    have hx12 : |x| ≤ 1 / 2 := (abs_le.mpr hx).trans ht
    have hx1 : (0 : ℝ) < 1 + x := by linarith [(abs_le.mp hx12).1]
    have hd : HasDerivAt f (x ^ 2 / (1 + x)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + x)⁻¹) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log hx1.ne'
      have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - x) x := by
        refine ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv ?_
        dsimp; ring
      refine (h1.sub h2).congr_deriv ?_; field_simp [hx1.ne']; ring
    rw [hd.deriv, Real.norm_eq_abs, abs_div, abs_of_pos hx1, abs_sq]
    have hxsq : x ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs x, sq_abs t, abs_nonneg x, abs_le.mpr hx]
    exact (div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num)
      (by linarith [(abs_le.mp hx12).1] : (1 / 2 : ℝ) ≤ 1 + x)).trans (by linarith)
  simpa [f, Real.norm_eq_abs, sq_abs, pow_succ, mul_assoc] using
    Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bd (convex_Icc (-|t|) |t|)
      (⟨by simp, abs_nonneg t⟩ : (0 : ℝ) ∈ Icc (-|t|) |t|) ⟨neg_abs_le t, le_abs_self t⟩

private theorem exp_sub_one_le {M y : ℝ} (hM : 0 ≤ M) (hy : |y| ≤ M) :
    |Real.exp y - 1| ≤ Real.exp M * |y| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun u : ℝ ↦ Real.exp u - 1) (C := Real.exp M)
    (fun u _ ↦ Real.differentiableAt_exp.sub (differentiableAt_const 1))
    (fun u hu ↦ by
      rw [deriv_sub_const, Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hu.2)
    (convex_Icc (-M) M) (⟨by linarith, hM⟩ : (0 : ℝ) ∈ Icc (-M) M) (abs_le.mp hy)

private theorem exp_sub_one_sub_self_le {M x : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    |Real.exp x - (1 + x)| ≤ Real.exp M * x ^ 2 := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u : ℝ ↦ Real.exp u - (1 + u))
    (C := Real.exp M * |x|)
    (fun u _ ↦ Real.differentiableAt_exp.sub ((differentiableAt_const 1).add differentiableAt_id))
    (fun u hu ↦ by
      have hd : HasDerivAt (fun v : ℝ ↦ Real.exp v - (1 + v)) (Real.exp u - 1) u :=
        (Real.hasDerivAt_exp u).sub
          (((hasDerivAt_const u 1).add (hasDerivAt_id u)).congr_deriv (by simp))
      rw [hd.deriv, Real.norm_eq_abs]
      exact (exp_sub_one_le hM (abs_le.mpr ⟨le_trans (neg_le_neg hx) hu.1,
        le_trans hu.2 hx⟩)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (Real.exp_pos M).le))
    (convex_Icc (-|x|) |x|) (⟨by simp, abs_nonneg x⟩ : (0 : ℝ) ∈ Icc (-|x|) |x|)
    ⟨neg_abs_le x, le_abs_self x⟩
  simp only [sub_zero, Real.exp_zero, add_zero, sub_self, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

private theorem log_one_add_sub_self_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  have hq := log_one_add_sub_quadratic_le ht
  have h1 : |Real.log (1 + t) - t| ≤ |Real.log (1 + t) - (t - t ^ 2 / 2)| + t ^ 2 / 2 := by
    rw [show Real.log (1 + t) - t = (Real.log (1 + t) - (t - t ^ 2 / 2)) - t ^ 2 / 2 by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (div_nonneg (sq_nonneg t) (by norm_num))])
  have hcube : |t| ^ 3 ≤ (1 / 2) * t ^ 2 :=
    ((by ring : |t| ^ 3 = |t| * |t| ^ 2).le.trans
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _))).trans_eq (by rw [sq_abs])
  linarith [hq, sq_nonneg t]

private theorem abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1 : |Real.log (1 + t)| ≤ |t| + |Real.log (1 + t) - t| := by
    calc |Real.log (1 + t)| = |t + (Real.log (1 + t) - t)| := by ring_nf
      _ ≤ |t| + |Real.log (1 + t) - t| := abs_add_le _ _
  have hsq : t ^ 2 ≤ (1 / 2) * |t| :=
    ((by rw [← sq, sq_abs] : t ^ 2 = |t| * |t|).le.trans
      (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))
  linarith [log_one_add_sub_self_le ht]

/-- Second-order high-temperature expansion of $n(\alpha, y)$ as $y \to +\infty$ for any
$\alpha \le 1$: $|n(\alpha, y) - (e^{-y} + (1 - 2\alpha) e^{-2y})| \le C_0 e^{-3y}$. -/
theorem nOfPhi_large_y_expansion {alpha : ℝ} (ha : alpha ≤ 1) :
    ∃ y₁ C₀ : ℝ, inPhiDomain alpha y₁ ∧ 0 < C₀ ∧ ∀ y : ℝ, y₁ ≤ y →
      |nOfPhi alpha y - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
        C₀ * Real.exp (-3 * y) := by
  obtain ⟨y₀, hy₀⟩ := exists_inPhiDomain_of_le_one ha
  obtain ⟨C, hC_pos, hC_bd⟩ := nOfPhi_le_exp_neg hy₀
  let B : ℝ := max (2 * C) 2
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let y₁ : ℝ := max y₀ (Real.log B)
  have hy₁ : inPhiDomain alpha y₁ := hy₀.mono (le_max_left _ _)
  let K : ℝ := 2 * (|1 - alpha| + |alpha|)
  have hK_nn : 0 ≤ K := by positivity
  let M : ℝ := K / 2
  have hM_nn : 0 ≤ M := by positivity
  let C₁ : ℝ := Real.exp M * K * C + 1
  let C₀ : ℝ := Real.exp M * (K * C) ^ 2 + K * C ^ 2 + |1 - 2 * alpha| * C₁ + 1
  refine ⟨y₁, C₀, hy₁, by positivity, fun y hy ↦ ?_⟩
  have hy_dom : inPhiDomain alpha y := hy₁.mono hy
  have hexp_B : Real.exp (-y) ≤ B⁻¹ := by
    rw [← Real.exp_log hB_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [le_trans (le_max_right y₀ (Real.log B)) hy])
  have hu_pos : 0 < nOfPhi alpha y := nOfPhi_pos hy_dom
  have hu_le : nOfPhi alpha y ≤ C * Real.exp (-y) := hC_bd y (le_trans (le_max_left _ _) hy)
  have hu_half : nOfPhi alpha y ≤ 1 / 2 :=
    ((hu_le.trans (mul_le_mul_of_nonneg_left hexp_B hC_pos.le)).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (le_max_left _ _)) hC_pos.le)).trans_eq
      (by field_simp [hC_pos.ne'])
  let u : ℝ := nOfPhi alpha y
  let w : ℝ := wOfPhi alpha y
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hw_eq : w = u⁻¹ := by dsimp [u, w]; rw [nOfPhi_def, inv_inv]
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hlog_p : Real.log (w + 1) = Real.log (1 + u) - Real.log u := by
    rw [hw_eq, show u⁻¹ + 1 = (1 + u) / u by rw [add_div, div_self hu_ne, one_div],
      Real.log_div h1pu.ne' hu_ne]
  have hlog_m : Real.log (w - 1) = Real.log (1 - u) - Real.log u := by
    rw [hw_eq, show u⁻¹ - 1 = (1 - u) / u by rw [sub_div, div_self hu_ne, one_div],
      Real.log_div h1mu.ne' hu_ne]
  let g : ℝ := (1 - alpha) * Real.log (1 + u) + alpha * Real.log (1 - u)
  have hphi := phiAlpha_wOfPhi hy_dom
  rw [phiAlpha_def] at hphi
  change (1 - alpha) * Real.log (w + 1) + alpha * Real.log (w - 1) = y at hphi
  rw [hlog_p, hlog_m] at hphi
  have hu_exp : u = Real.exp (-y) * Real.exp g := by
    rw [← Real.exp_add, show -y + g = g - y by ring,
      ← (show Real.log u = g - y by dsimp [g]; linarith), Real.exp_log hu_pos]
  have hu_abs : |u| ≤ 1 / 2 := by rwa [abs_of_pos hu_pos]
  have hnu_abs : |-u| ≤ 1 / 2 := by rwa [abs_neg]
  have hg_bd : |g| ≤ K * u := by
    have hp : |Real.log (1 + u)| ≤ 2 * u :=
      (abs_log_one_add_le hu_abs).trans_eq (by rw [abs_of_pos hu_pos])
    have hm : |Real.log (1 - u)| ≤ 2 * u := by
      rw [sub_eq_add_neg]
      exact (abs_log_one_add_le hnu_abs).trans_eq (by rw [abs_neg, abs_of_pos hu_pos])
    calc |g| ≤ |(1 - alpha) * Real.log (1 + u)| + |alpha * Real.log (1 - u)| := abs_add_le _ _
      _ = |1 - alpha| * |Real.log (1 + u)| + |alpha| * |Real.log (1 - u)| := by
        rw [abs_mul, abs_mul]
      _ ≤ |1 - alpha| * (2 * u) + |alpha| * (2 * u) := by gcongr
      _ = K * u := by dsimp [K]; ring
  have hg_M : |g| ≤ M := hg_bd.trans (by dsimp [M]; nlinarith [hu_half])
  have hg_exp : |g| ≤ K * C * Real.exp (-y) := by
    have := mul_le_mul_of_nonneg_left hu_le hK_nn; dsimp [u] at hg_bd ⊢; linarith
  have hg_lin : |g - (1 - 2 * alpha) * u| ≤ K * u ^ 2 := by
    have hp := log_one_add_sub_self_le hu_abs
    have hm : |Real.log (1 - u) - (-u)| ≤ 2 * u ^ 2 := by
      simpa [sub_eq_add_neg, neg_sq] using log_one_add_sub_self_le hnu_abs
    rw [show g - (1 - 2 * alpha) * u =
        (1 - alpha) * (Real.log (1 + u) - u) + alpha * (Real.log (1 - u) - (-u)) by
      dsimp [g]; ring]
    calc _ ≤ |(1 - alpha) * (Real.log (1 + u) - u)| + |alpha * (Real.log (1 - u) - (-u))| :=
          abs_add_le _ _
      _ = |1 - alpha| * |Real.log (1 + u) - u| + |alpha| * |Real.log (1 - u) - (-u)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |1 - alpha| * (2 * u ^ 2) + |alpha| * (2 * u ^ 2) := by gcongr
      _ = K * u ^ 2 := by dsimp [K]; ring
  have h2_exp : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
    rw [← Real.exp_add]; ring_nf
  have h3_exp : Real.exp (-y) * Real.exp (-2 * y) = Real.exp (-3 * y) := by
    rw [← Real.exp_add]; ring_nf
  have h1st : |u - Real.exp (-y)| ≤ C₁ * Real.exp (-2 * y) := by
    rw [hu_exp, show Real.exp (-y) * Real.exp g - Real.exp (-y) = Real.exp (-y) * (Real.exp g - 1)
        by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left ((exp_sub_one_le hM_nn hg_M).trans
      (mul_le_mul_of_nonneg_left hg_exp (Real.exp_pos _).le)) (Real.exp_pos _).le).trans
      (((by rw [← h2_exp]; ring :
          Real.exp (-y) * (Real.exp M * (K * C * Real.exp (-y))) =
            (Real.exp M * K * C) * Real.exp (-2 * y))).le.trans
        (mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Real.exp_pos _).le))
  have hu_sq : u ^ 2 ≤ C ^ 2 * Real.exp (-2 * y) :=
    (pow_le_pow_left₀ hu_pos.le hu_le 2).trans_eq (by rw [mul_pow, sq, ← h2_exp]; ring)
  have hg_sq : g ^ 2 ≤ (K * C) ^ 2 * Real.exp (-2 * y) := by
    rw [← sq_abs g]
    exact (pow_le_pow_left₀ (abs_nonneg _) hg_exp 2).trans_eq (by rw [mul_pow, sq, ← h2_exp]; ring)
  have hexp_g : |Real.exp g - (1 + g)| ≤ Real.exp M * (K * C) ^ 2 * Real.exp (-2 * y) :=
    (exp_sub_one_sub_self_le hM_nn hg_M).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg_sq (Real.exp_pos _).le)
  have hlin_bd : |g - (1 - 2 * alpha) * u| ≤ K * C ^ 2 * Real.exp (-2 * y) :=
    hg_lin.trans ((mul_le_mul_of_nonneg_left hu_sq hK_nn).trans_eq (by ring))
  have htri : |Real.exp g - (1 + (1 - 2 * alpha) * Real.exp (-y))| ≤ C₀ * Real.exp (-2 * y) := by
    rw [show Real.exp g - (1 + (1 - 2 * alpha) * Real.exp (-y)) =
        ((Real.exp g - (1 + g)) + (g - (1 - 2 * alpha) * u)) +
          (1 - 2 * alpha) * (u - Real.exp (-y)) by ring]
    have hle : Real.exp M * (K * C) ^ 2 + K * C ^ 2 + |1 - 2 * alpha| * C₁ ≤ C₀ := by
      dsimp [C₀]; linarith
    calc _ ≤ (|Real.exp g - (1 + g)| + |g - (1 - 2 * alpha) * u|) +
            |1 - 2 * alpha| * |u - Real.exp (-y)| :=
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq (by rw [abs_mul])
      _ ≤ (Real.exp M * (K * C) ^ 2 * Real.exp (-2 * y) + K * C ^ 2 * Real.exp (-2 * y)) +
            |1 - 2 * alpha| * (C₁ * Real.exp (-2 * y)) := by gcongr
      _ = (Real.exp M * (K * C) ^ 2 + K * C ^ 2 + |1 - 2 * alpha| * C₁) *
            Real.exp (-2 * y) := by ring
      _ ≤ C₀ * Real.exp (-2 * y) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  change |u - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))| ≤ C₀ * Real.exp (-3 * y)
  rw [hu_exp, show Real.exp (-y) * Real.exp g - (Real.exp (-y) + (1 - 2 * alpha) *
        Real.exp (-2 * y)) = Real.exp (-y) * (Real.exp g - (1 + (1 - 2 * alpha) *
        Real.exp (-y))) by rw [← h2_exp]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le).trans_eq (by rw [← h3_exp]; ring)

private theorem nOfPhi_linear_bound_of_expansion {alpha C₀ y : ℝ} (hy_nn : 0 ≤ y)
    (hbd : |nOfPhi alpha y - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
      C₀ * Real.exp (-3 * y)) :
    nOfPhi alpha y ≤ (C₀ + 1 + |1 - 2 * alpha|) * Real.exp (-y) ∧
      |nOfPhi alpha y - Real.exp (-y)| ≤ (C₀ + |1 - 2 * alpha|) * Real.exp (-2 * y) := by
  have hC0 : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hbd) (Real.exp_pos _)
  have hexp2 : Real.exp (-2 * y) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith [hy_nn])
  have hexp3 : Real.exp (-3 * y) ≤ Real.exp (-2 * y) := Real.exp_le_exp.mpr (by linarith [hy_nn])
  have h2 : |nOfPhi alpha y - Real.exp (-y)| ≤ (C₀ + |1 - 2 * alpha|) * Real.exp (-2 * y) := by
    rw [show nOfPhi alpha y - Real.exp (-y) =
        (nOfPhi alpha y - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))) +
          (1 - 2 * alpha) * Real.exp (-2 * y) by ring]
    exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (Real.exp_pos (-2 * y))])).trans
      ((add_le_add (hbd.trans (mul_le_mul_of_nonneg_left hexp3 hC0)) le_rfl).trans_eq (by ring))
  have htri := (abs_le.mp h2).2
  have hle : (C₀ + |1 - 2 * alpha|) * Real.exp (-2 * y) ≤ (C₀ + |1 - 2 * alpha|) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_left hexp2 (add_nonneg hC0 (abs_nonneg _))
  exact ⟨by linarith, h2⟩

private theorem abs_mul_nOfPhi_le_half {alpha C₀ y B : ℝ} (hB_pos : 0 < B)
    (hy_nn : 0 ≤ y) (hy_logB : Real.log B ≤ y)
    (hB1 : 2 * |2 * alpha - 1| * (C₀ + 1 + |1 - 2 * alpha|) ≤ B) (hu_pos : 0 < nOfPhi alpha y)
    (hbd : |nOfPhi alpha y - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
      C₀ * Real.exp (-3 * y)) :
    |(2 * alpha - 1) * nOfPhi alpha y| ≤ 1 / 2 := by
  let K : ℝ := C₀ + 1 + |1 - 2 * alpha|
  let c : ℝ := 2 * alpha - 1
  have hK_pos : 0 < K := by
    have hC0 : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hbd) (Real.exp_pos _)
    dsimp [K]; linarith [abs_nonneg (1 - 2 * alpha)]
  have hu_K : nOfPhi alpha y ≤ K * Real.exp (-y) :=
    (nOfPhi_linear_bound_of_expansion hy_nn hbd).1
  have hexp_B : Real.exp (-y) ≤ B⁻¹ := by
    rw [← Real.exp_log hB_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [hy_logB])
  by_cases hc0 : c = 0
  · simp [c] at hc0; simp [hc0]
  · have hck : |c| * K ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hc0) hK_pos.ne'
    calc |c * nOfPhi alpha y| = |c| * nOfPhi alpha y := by rw [abs_mul, abs_of_pos hu_pos]
      _ ≤ |c| * (K * Real.exp (-y)) := mul_le_mul_of_nonneg_left hu_K (abs_nonneg _)
      _ = (|c| * K) * Real.exp (-y) := by ring
      _ ≤ (|c| * K) * B⁻¹ := mul_le_mul_of_nonneg_left hexp_B (by positivity)
      _ ≤ (|c| * K) * (2 * |c| * K)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hc0)) hK_pos)
            (by simpa [c, K, mul_assoc] using hB1)) (by positivity)
      _ = 1 / 2 := by field_simp [hck]

/-- Second-order high-temperature expansion of $-\partial_y n(\alpha, y)$ as $y \to +\infty$
for any $\alpha \le 1$: $|-n'(\alpha, y) - (e^{-y} + 2(1 - 2\alpha) e^{-2y})| \le C_1 e^{-3y}$. -/
theorem neg_deriv_nOfPhi_large_y_expansion {alpha : ℝ} (ha : alpha ≤ 1) :
    ∃ y₁ C₁ : ℝ, inPhiDomain alpha y₁ ∧ 0 < C₁ ∧ ∀ y : ℝ, y₁ ≤ y →
      |-deriv (nOfPhi alpha) y - (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
        C₁ * Real.exp (-3 * y) := by
  obtain ⟨y₀, C₀, hy₀, _, hbd₀⟩ := nOfPhi_large_y_expansion ha
  let c : ℝ := 2 * alpha - 1
  let K : ℝ := C₀ + 1 + |1 - 2 * alpha|
  let B : ℝ := max (2 * K) (max (2 * |c| * K) 2)
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  let y₁ : ℝ := max y₀ (max 0 (Real.log B))
  have hy₁ : inPhiDomain alpha y₁ := hy₀.mono (le_max_left _ _)
  let C₁ : ℝ := 2 * |4 * alpha * (alpha - 1)| * K ^ 3 +
    (C₀ + |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1))) + 1
  refine ⟨y₁, C₁, hy₁, by positivity, fun y hy ↦ ?_⟩
  have hy_dom : inPhiDomain alpha y := hy₁.mono hy
  have hy_y₀ : y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hy_nn : 0 ≤ y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hy)
  have hy_logB : Real.log B ≤ y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy)
  have h2_exp : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
    rw [← Real.exp_add]; ring_nf
  have h3_exp : Real.exp (-y) * Real.exp (-2 * y) = Real.exp (-3 * y) := by
    rw [← Real.exp_add]; ring_nf
  let u : ℝ := nOfPhi alpha y
  have hu_pos : 0 < u := nOfPhi_pos hy_dom
  obtain ⟨hu_K, h1st_u⟩ := nOfPhi_linear_bound_of_expansion hy_nn (hbd₀ y hy_y₀)
  have hcu : |c * u| ≤ 1 / 2 := abs_mul_nOfPhi_le_half hB_pos hy_nn hy_logB
    (le_trans (le_max_left _ _) (le_max_right _ _)) hu_pos (hbd₀ y hy_y₀)
  have hden : 1 / 2 ≤ 1 + c * u := by linarith [(abs_le.mp hcu).1]
  have hd_eq : -deriv (nOfPhi alpha) y =
      if alpha = 0 then u * (1 + u) else u * (1 - u ^ 2) / (1 + c * u) := by
    rw [(hasDerivAt_nOfPhi hy_dom).deriv, nDerivRhs_def]
    by_cases ha0 : alpha = 0
    · simp [ha0, u]
    · simp [ha0, c, u]; ring
  have hrat : |-deriv (nOfPhi alpha) y - u * (1 + (1 - 2 * alpha) * u)| ≤
      2 * |4 * alpha * (alpha - 1)| * u ^ 3 := by
    by_cases ha0 : alpha = 0
    · rw [hd_eq]; simp [ha0]
    · rw [hd_eq]; simp only [ha0, ↓reduceIte]
      have hden_ne : 1 + c * u ≠ 0 := by linarith [hden]
      have hid : u * (1 - u ^ 2) / (1 + c * u) - u * (1 + (1 - 2 * alpha) * u) =
          (4 * alpha * (alpha - 1) * u ^ 3) / (1 + c * u) := by
        calc _ = u * (1 - u ^ 2) / (1 + c * u) -
              (u * (1 + (1 - 2 * alpha) * u) * (1 + c * u)) / (1 + c * u) := by
              rw [mul_div_cancel_right₀ _ hden_ne]
          _ = _ := by rw [← sub_div]; congr 1; dsimp [c]; ring
      rw [hid, abs_div, abs_of_pos (by linarith : 0 < 1 + c * u), abs_mul,
        abs_of_pos (pow_pos hu_pos 3)]
      calc |4 * alpha * (alpha - 1)| * u ^ 3 / (1 + c * u)
          ≤ |4 * alpha * (alpha - 1)| * u ^ 3 / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 2 * |4 * alpha * (alpha - 1)| * u ^ 3 := by ring
  have hsq_diff :
      |u ^ 2 - Real.exp (-2 * y)| ≤ (C₀ + |1 - 2 * alpha|) * (K + 1) * Real.exp (-3 * y) := by
    have hsum : u + Real.exp (-y) ≤ (K + 1) * Real.exp (-y) := by linarith [hu_K]
    rw [show u ^ 2 - Real.exp (-2 * y) = (u - Real.exp (-y)) * (u + Real.exp (-y)) by
        rw [← h2_exp]; ring, abs_mul, abs_of_pos (add_pos hu_pos (Real.exp_pos _))]
    exact (mul_le_mul h1st_u hsum (add_pos hu_pos (Real.exp_pos _)).le (by positivity)).trans_eq
      (by rw [← h3_exp]; ring)
  have hu3 : u ^ 3 ≤ K ^ 3 * Real.exp (-3 * y) :=
    (pow_le_pow_left₀ hu_pos.le hu_K 3).trans_eq (by
      rw [mul_pow, show (Real.exp (-y)) ^ 3 = Real.exp (-3 * y) by
        rw [← Real.exp_nat_mul]; congr 1; ring])
  have hpoly : |u * (1 + (1 - 2 * alpha) * u) -
      (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
      (C₀ + |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1))) * Real.exp (-3 * y) := by
    rw [show u * (1 + (1 - 2 * alpha) * u) -
        (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y)) =
        (u - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))) +
          (1 - 2 * alpha) * (u ^ 2 - Real.exp (-2 * y)) by ring]
    calc _ ≤ |u - (Real.exp (-y) + (1 - 2 * alpha) * Real.exp (-2 * y))| +
            |1 - 2 * alpha| * |u ^ 2 - Real.exp (-2 * y)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ C₀ * Real.exp (-3 * y) +
            |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1) * Real.exp (-3 * y)) :=
          add_le_add (hbd₀ y hy_y₀) (mul_le_mul_of_nonneg_left hsq_diff (abs_nonneg _))
      _ = _ := by ring
  rw [show -deriv (nOfPhi alpha) y -
      (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y)) =
      (-deriv (nOfPhi alpha) y - u * (1 + (1 - 2 * alpha) * u)) +
        (u * (1 + (1 - 2 * alpha) * u) -
          (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y))) by ring]
  have hle : 2 * |4 * alpha * (alpha - 1)| * K ^ 3 +
      (C₀ + |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1))) ≤ C₁ := by dsimp [C₁]; linarith
  exact (abs_add_le _ _).trans
    ((add_le_add (hrat.trans (mul_le_mul_of_nonneg_left hu3 (by positivity))) hpoly).trans
      ((by ring : 2 * |4 * alpha * (alpha - 1)| * (K ^ 3 * Real.exp (-3 * y)) +
          (C₀ + |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1))) * Real.exp (-3 * y) =
          (2 * |4 * alpha * (alpha - 1)| * K ^ 3 +
          (C₀ + |1 - 2 * alpha| * ((C₀ + |1 - 2 * alpha|) * (K + 1)))) * Real.exp (-3 * y)).le.trans
        (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)))

private noncomputable def nDeriv2Rhs (alpha x : ℝ) : ℝ :=
  if alpha = 0 then -(1 + 2 * x)
  else (-1 + 3 * x ^ 2 + 2 * (2 * alpha - 1) * x ^ 3) / (1 + (2 * alpha - 1) * x) ^ 2

private theorem hasDerivAt_nDerivRhs {alpha x : ℝ}
    (hx : alpha = 0 ∨ 1 + (2 * alpha - 1) * x ≠ 0) :
    HasDerivAt (nDerivRhs alpha) (nDeriv2Rhs alpha x) x := by
  by_cases ha : alpha = 0
  · subst ha
    have hfun : nDerivRhs 0 = fun t : ℝ ↦ -t * (1 + t) := by ext t; simp [nDerivRhs_zero]
    rw [hfun, nDeriv2Rhs, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    refine (((hasDerivAt_id x).neg).mul ((hasDerivAt_const x 1).add (hasDerivAt_id x))).congr_deriv
      ?_
    dsimp; ring
  · have hden : 1 + (2 * alpha - 1) * x ≠ 0 := hx.resolve_left ha
    have hfun : nDerivRhs alpha = fun t : ℝ ↦ -t * (1 - t ^ 2) / (1 + (2 * alpha - 1) * t) := by
      ext t; simp [nDerivRhs_def, ha]
    rw [hfun, nDeriv2Rhs, ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t * (1 - t ^ 2)) (-1 + 3 * x ^ 2) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
        (((hasDerivAt_id x).pow 2).const_sub 1).congr_deriv (by dsimp; ring)
      refine (((hasDerivAt_id x).neg).mul hsub).congr_deriv ?_; dsimp; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (2 * alpha - 1) * t) (2 * alpha - 1) x :=
      (((hasDerivAt_id x).const_mul (2 * alpha - 1)).const_add 1).congr_deriv (by ring)
    refine (hd1.div hd2 hden).congr_deriv ?_; field_simp [hden]; ring

/-- Second-order high-temperature expansion of $\partial_y^2 n(\alpha, y)$ as $y \to +\infty$
for any $\alpha \le 1$: $|\partial_y^2 n(\alpha, y) - (e^{-y} + 4(1 - 2\alpha) e^{-2y})| \le
C_2 e^{-3y}$. -/
theorem iteratedDeriv_two_nOfPhi_large_y_expansion {alpha : ℝ} (ha : alpha ≤ 1) :
    ∃ y₁ C₂ : ℝ, inPhiDomain alpha y₁ ∧ 0 < C₂ ∧ ∀ y : ℝ, y₁ ≤ y →
      |iteratedDeriv 2 (nOfPhi alpha) y - (Real.exp (-y) + 4 * (1 - 2 * alpha) * Real.exp (-2 * y))|
        ≤ C₂ * Real.exp (-3 * y) := by
  obtain ⟨y₀, C₀, hy₀, _, hbd₀⟩ := nOfPhi_large_y_expansion ha
  obtain ⟨y₁', C₁, _, hC₁_pos, hbd₁⟩ := neg_deriv_nOfPhi_large_y_expansion ha
  let c : ℝ := 2 * alpha - 1
  let K₀ : ℝ := C₀ + 1 + |1 - 2 * alpha|
  let K₁ : ℝ := C₁ + 1 + 2 * |1 - 2 * alpha|
  let B : ℝ := max (2 * K₀) (max (2 * |c| * K₀) 2)
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  let y₁ : ℝ := max (max y₀ y₁') (max 0 (Real.log B))
  have hy₁ : inPhiDomain alpha y₁ := hy₀.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hK₀_pos : 0 < K₀ := by positivity
  let R2 : ℝ := 4 * (|3 - 3 * c ^ 2| + |2 * c - 2 * c ^ 3|)
  let C₂ : ℝ := R2 * K₀ ^ 2 * K₁ + 2 * C₁ + 2 * |c| * (C₀ + |1 - 2 * alpha|) +
    4 * c ^ 2 * K₀ + 1
  refine ⟨y₁, C₂, hy₁, by positivity, fun y hy ↦ ?_⟩
  have hy_dom : inPhiDomain alpha y := hy₁.mono hy
  have hy_y₀ : y₀ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy_y₁' : y₁' ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_nn : 0 ≤ y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hy)
  have hy_logB : Real.log B ≤ y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy)
  have hexp2 : Real.exp (-2 * y) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith [hy_nn])
  have hexp3 : Real.exp (-3 * y) ≤ Real.exp (-2 * y) := Real.exp_le_exp.mpr (by linarith [hy_nn])
  have hexp_B : Real.exp (-y) ≤ B⁻¹ := by
    rw [← Real.exp_log hB_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [hy_logB])
  have h2_exp : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
    rw [← Real.exp_add]; ring_nf
  have h3_exp : Real.exp (-y) * Real.exp (-2 * y) = Real.exp (-3 * y) := by
    rw [← Real.exp_add]; ring_nf
  let u : ℝ := nOfPhi alpha y
  let nd : ℝ := -deriv (nOfPhi alpha) y
  have hu_pos : 0 < u := nOfPhi_pos hy_dom
  obtain ⟨hu_K₀, h1st_bd⟩ := nOfPhi_linear_bound_of_expansion hy_nn (hbd₀ y hy_y₀)
  have hnd_bd : |nd - (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y))| ≤
      C₁ * Real.exp (-3 * y) := hbd₁ y hy_y₁'
  have hnd_K₁ : |nd| ≤ K₁ * Real.exp (-y) := by
    have h1 := abs_sub_le nd (Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y)) 0
    rw [sub_zero, sub_zero] at h1
    have h2 : |Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y)| ≤
        Real.exp (-y) + 2 * |1 - 2 * alpha| * Real.exp (-2 * y) :=
      (abs_add_le _ _).trans_eq (by rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)])
    have hA : C₁ * Real.exp (-3 * y) ≤ C₁ * Real.exp (-y) :=
      mul_le_mul_of_nonneg_left (hexp3.trans hexp2) hC₁_pos.le
    have hB : 2 * |1 - 2 * alpha| * Real.exp (-2 * y) ≤
        2 * |1 - 2 * alpha| * Real.exp (-y) := mul_le_mul_of_nonneg_left hexp2 (by positivity)
    have hbd_nd : |nd| ≤ C₁ * Real.exp (-y) + 1 * Real.exp (-y) +
        2 * |1 - 2 * alpha| * Real.exp (-y) := by linarith [h1, h2, hnd_bd, hA, hB]
    exact hbd_nd.trans_eq (by dsimp [K₁]; ring)
  have hcu : |c * u| ≤ 1 / 2 := abs_mul_nOfPhi_le_half hB_pos hy_nn hy_logB
    (le_trans (le_max_left _ _) (le_max_right _ _)) hu_pos (hbd₀ y hy_y₀)
  have hu_half : u ≤ 1 := by
    calc u ≤ K₀ * Real.exp (-y) := hu_K₀
      _ ≤ K₀ * B⁻¹ := by gcongr
      _ ≤ K₀ * (2 * K₀)⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (le_max_left _ _)) hK₀_pos.le
      _ = 1 / 2 := by field_simp [hK₀_pos.ne']
      _ ≤ 1 := by norm_num
  have hchain : iteratedDeriv 2 (nOfPhi alpha) y = -nDeriv2Rhs alpha u * nd := by
    have hev : deriv (nOfPhi alpha) =ᶠ[𝓝 y] nDerivRhs alpha ∘ nOfPhi alpha :=
      Filter.eventuallyEq_of_mem ((isOpen_inPhiDomain alpha).mem_nhds hy_dom)
        fun _ ht ↦ (hasDerivAt_nOfPhi ht).deriv
    have hx_ok : alpha = 0 ∨ 1 + c * u ≠ 0 :=
      if ha0 : alpha = 0 then Or.inl ha0 else Or.inr (by linarith [(abs_le.mp hcu).1])
    have hcomp := (hasDerivAt_nDerivRhs hx_ok).comp y (hasDerivAt_nOfPhi hy_dom)
    have hnd_rhs : nDerivRhs alpha (nOfPhi alpha y) = -nd := by
      dsimp [nd]; rw [(hasDerivAt_nOfPhi hy_dom).deriv]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hcomp.deriv, hnd_rhs]; ring
  have hr2 : |-nDeriv2Rhs alpha u - (1 - 2 * c * u)| ≤ R2 * u ^ 2 := by
    by_cases ha0 : alpha = 0
    · rw [nDeriv2Rhs, ite_eq_left_iff.mpr fun h ↦ (h ha0).elim]
      rw [show -(-(1 + 2 * u)) - (1 - 2 * c * u) = 0 by dsimp [c]; simp [ha0], abs_zero]
      positivity
    · rw [nDeriv2Rhs, ite_eq_right_iff.mpr fun h ↦ (ha0 h).elim]
      have hden_ne : 1 + c * u ≠ 0 := by linarith [(abs_le.mp hcu).1]
      have hid : -((-1 + 3 * u ^ 2 + 2 * c * u ^ 3) / (1 + c * u) ^ 2) - (1 - 2 * c * u) =
          -((3 - 3 * c ^ 2) * u ^ 2 + (2 * c - 2 * c ^ 3) * u ^ 3) / (1 + c * u) ^ 2 := by
        calc _ = -(-1 + 3 * u ^ 2 + 2 * c * u ^ 3) / (1 + c * u) ^ 2 -
              ((1 - 2 * c * u) * (1 + c * u) ^ 2) / (1 + c * u) ^ 2 := by
              rw [← neg_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden_ne)]
          _ = _ := by rw [← sub_div]; congr 1; ring
      rw [hid, abs_div, abs_neg, abs_of_pos (sq_pos_of_ne_zero hden_ne)]
      have hnum : |(3 - 3 * c ^ 2) * u ^ 2 + (2 * c - 2 * c ^ 3) * u ^ 3| ≤
          (|3 - 3 * c ^ 2| + |2 * c - 2 * c ^ 3|) * u ^ 2 := by
        calc _ ≤ |(3 - 3 * c ^ 2) * u ^ 2| + |(2 * c - 2 * c ^ 3) * u ^ 3| := abs_add_le _ _
          _ = |3 - 3 * c ^ 2| * u ^ 2 + |2 * c - 2 * c ^ 3| * (u * u ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos),
                abs_of_pos (pow_pos hu_pos 3), pow_succ' u 2]
          _ ≤ |3 - 3 * c ^ 2| * u ^ 2 + |2 * c - 2 * c ^ 3| * (1 * u ^ 2) := by gcongr
          _ = (|3 - 3 * c ^ 2| + |2 * c - 2 * c ^ 3|) * u ^ 2 := by ring
      have hden_sq : (1 / 4 : ℝ) ≤ (1 + c * u) ^ 2 := by nlinarith [(abs_le.mp hcu).1]
      exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_sq)).trans_eq
        (by dsimp [R2]; ring)
  have h1_cu : |1 - 2 * c * u| ≤ 2 := by
    have h2cu : |2 * c * u| ≤ 1 := by
      rw [show 2 * c * u = 2 * (c * u) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hcu]
    have htri : |1 - 2 * c * u| ≤ |(1 : ℝ)| + |2 * c * u| := by
      rw [sub_eq_add_neg]; exact (abs_add_le (1 : ℝ) (-(2 * c * u))).trans_eq (by rw [abs_neg])
    rw [abs_one] at htri; linarith [h2cu, htri]
  have hsq_u : u ^ 2 ≤ K₀ ^ 2 * Real.exp (-2 * y) :=
    (pow_le_pow_left₀ hu_pos.le hu_K₀ 2).trans_eq (by rw [mul_pow, sq, ← h2_exp]; ring)
  rw [show iteratedDeriv 2 (nOfPhi alpha) y -
      (Real.exp (-y) + 4 * (1 - 2 * alpha) * Real.exp (-2 * y)) =
      ((-nDeriv2Rhs alpha u - (1 - 2 * c * u)) * nd +
        (1 - 2 * c * u) * (nd - (Real.exp (-y) - 2 * c * Real.exp (-2 * y)))) +
        (-2 * c * (u - Real.exp (-y)) * Real.exp (-y) + 4 * c ^ 2 * u * Real.exp (-2 * y)) by
      rw [hchain, ← h2_exp]; dsimp [c]; ring]
  have hnd_bd' : |nd - (Real.exp (-y) - 2 * c * Real.exp (-2 * y))| ≤ C₁ * Real.exp (-3 * y) := by
    rwa [show Real.exp (-y) - 2 * c * Real.exp (-2 * y) =
      Real.exp (-y) + 2 * (1 - 2 * alpha) * Real.exp (-2 * y) by dsimp [c]; ring]
  have t1 : |(-nDeriv2Rhs alpha u - (1 - 2 * c * u)) * nd| ≤
      R2 * K₀ ^ 2 * K₁ * Real.exp (-3 * y) := by
    rw [abs_mul]
    exact (mul_le_mul (hr2.trans (mul_le_mul_of_nonneg_left hsq_u (by positivity))) hnd_K₁
      (abs_nonneg _) (by positivity)).trans_eq (by rw [← h3_exp]; ring)
  have t2 : |(1 - 2 * c * u) * (nd - (Real.exp (-y) - 2 * c * Real.exp (-2 * y)))| ≤
      2 * C₁ * Real.exp (-3 * y) := by
    rw [abs_mul]; exact (mul_le_mul h1_cu hnd_bd' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have t3 : |-2 * c * (u - Real.exp (-y)) * Real.exp (-y)| ≤
      2 * |c| * (C₀ + |1 - 2 * alpha|) * Real.exp (-3 * y) := by
    rw [abs_mul, abs_mul,
      show |-2 * c| = 2 * |c| by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1st_bd (by positivity))
      (Real.exp_pos _).le).trans_eq (by rw [← h3_exp]; ring)
  have t4 : |4 * c ^ 2 * u * Real.exp (-2 * y)| ≤ 4 * c ^ 2 * K₀ * Real.exp (-3 * y) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * c ^ 2), abs_of_pos hu_pos,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_K₀ (by positivity))
      (Real.exp_pos _).le).trans_eq (by rw [← h3_exp]; ring)
  have hle : R2 * K₀ ^ 2 * K₁ + 2 * C₁ + 2 * |c| * (C₀ + |1 - 2 * alpha|) +
      4 * c ^ 2 * K₀ ≤ C₂ := by dsimp [C₂]; linarith
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans
    ((add_le_add (add_le_add t1 t2) (add_le_add t3 t4)).trans
      ((by ring : R2 * K₀ ^ 2 * K₁ * Real.exp (-3 * y) + 2 * C₁ * Real.exp (-3 * y) +
          (2 * |c| * (C₀ + |1 - 2 * alpha|) * Real.exp (-3 * y) +
            4 * c ^ 2 * K₀ * Real.exp (-3 * y)) =
          (R2 * K₀ ^ 2 * K₁ + 2 * C₁ + 2 * |c| * (C₀ + |1 - 2 * alpha|) +
            4 * c ^ 2 * K₀) * Real.exp (-3 * y)).le.trans
        (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)))

private theorem rpow_mul_exp_expansion_integral_of_rates {g : ℝ → ℝ}
    {y₁ C a₁ a₂ k₂ k₃ p γ : ℝ} (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hp : -1 < p)
    (hg_int : IntegrableOn (fun E : ℝ ↦ g (E + γ) * E ^ p) (Ioi 0))
    (hg_bd : ∀ y : ℝ, y₁ ≤ y →
      |g y - (a₁ * Real.exp (-y) + a₂ * Real.exp (-k₂ * y))| ≤ C * Real.exp (-k₃ * y))
    (hγ : y₁ ≤ γ) :
    |(∫ E in Ioi (0 : ℝ), g (E + γ) * E ^ p) -
        Real.Gamma (p + 1) * (a₁ * Real.exp (-γ) + a₂ / k₂ ^ (p + 1) * Real.exp (-k₂ * γ))| ≤
      (C * Real.Gamma (p + 1) / k₃ ^ (p + 1)) * Real.exp (-k₃ * γ) := by
  have hp1 : 0 < p + 1 := by linarith
  have hint_k : ∀ {k : ℝ}, 0 < k →
      IntegrableOn (fun E : ℝ ↦ Real.exp (-k * E) * E ^ p) (Ioi 0) ∧
        ∫ E in Ioi (0 : ℝ), Real.exp (-k * E) * E ^ p = Real.Gamma (p + 1) / k ^ (p + 1) := by
    intro k hk
    have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp1 hk
    have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi hp1 hk
    have hcongr : ∀ E : ℝ, E ^ ((p + 1) - 1) * Real.exp (-(k * E)) = Real.exp (-k * E) * E ^ p :=
      fun E ↦ by rw [add_sub_cancel_right, neg_mul, mul_comm]
    refine ⟨h1.congr_fun (fun E _ ↦ hcongr E) measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ hcongr E, h2, one_div,
      Real.inv_rpow hk.le, inv_mul_eq_div]
  obtain ⟨hi1, hv1⟩ := hint_k (k := 1) zero_lt_one
  obtain ⟨hi2, hv2⟩ := hint_k (k := k₂) hk₂
  obtain ⟨hi3, hv3⟩ := hint_k (k := k₃) hk₃
  let c1 : ℝ := a₁ * Real.exp (-γ)
  let c2 : ℝ := a₂ * Real.exp (-k₂ * γ)
  let F : ℝ → ℝ := fun E ↦ c1 * (Real.exp (-1 * E) * E ^ p) + c2 * (Real.exp (-k₂ * E) * E ^ p)
  have hF_int : IntegrableOn F (Ioi 0) := (hi1.const_mul c1).add (hi2.const_mul c2)
  have hF_val : ∫ E in Ioi (0 : ℝ), F E =
      Real.Gamma (p + 1) * (a₁ * Real.exp (-γ) + a₂ / k₂ ^ (p + 1) * Real.exp (-k₂ * γ)) := by
    have hadd := integral_add (hi1.const_mul c1) (hi2.const_mul c2)
    dsimp only [F]
    rw [hadd, integral_const_mul, integral_const_mul, hv1, hv2, Real.one_rpow, div_one]
    dsimp [c1, c2]; ring
  let G : ℝ → ℝ := fun E ↦ (C * Real.exp (-k₃ * γ)) * (Real.exp (-k₃ * E) * E ^ p)
  have hG_int : IntegrableOn G (Ioi 0) := hi3.const_mul _
  have hG_val : ∫ E in Ioi (0 : ℝ), G E =
      (C * Real.Gamma (p + 1) / k₃ ^ (p + 1)) * Real.exp (-k₃ * γ) := by
    dsimp [G]; rw [integral_const_mul, hv3]; ring
  have hdiff : ‖(∫ E in Ioi (0 : ℝ), g (E + γ) * E ^ p) - ∫ E in Ioi (0 : ℝ), F E‖ ≤
      ∫ E in Ioi (0 : ℝ), G E := by
    rw [← integral_sub hg_int hF_int]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hg_int.sub hF_int).norm hG_int (ae_restrict_of_forall_mem measurableSet_Ioi fun E hE ↦ ?_))
    dsimp only
    have hE_pos : 0 < E := mem_Ioi.mp hE
    have h1 : Real.exp (-(E + γ)) = Real.exp (-γ) * Real.exp (-1 * E) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-k₂ * (E + γ)) = Real.exp (-k₂ * γ) * Real.exp (-k₂ * E) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-k₃ * (E + γ)) = Real.exp (-k₃ * γ) * Real.exp (-k₃ * E) := by
      rw [← Real.exp_add]; ring_nf
    rw [show g (E + γ) * E ^ p - F E =
        (g (E + γ) - (a₁ * Real.exp (-(E + γ)) + a₂ * Real.exp (-k₂ * (E + γ)))) * E ^ p by
        dsimp [F, c1, c2]; rw [h1, h2]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hE_pos.le p)]
    exact (mul_le_mul_of_nonneg_right (hg_bd (E + γ) (by linarith))
      (Real.rpow_nonneg hE_pos.le p)).trans_eq (by dsimp [G]; rw [h3]; ring)
  rwa [Real.norm_eq_abs, hF_val, hG_val] at hdiff

private theorem rpow_mul_exp_expansion_integral {g : ℝ → ℝ} {y₁ C a₁ a₂ p γ : ℝ}
    (hp : -1 < p) (hg_int : IntegrableOn (fun E : ℝ ↦ g (E + γ) * E ^ p) (Ioi 0))
    (hg_bd : ∀ y : ℝ, y₁ ≤ y →
      |g y - (a₁ * Real.exp (-y) + a₂ * Real.exp (-2 * y))| ≤ C * Real.exp (-3 * y))
    (hγ : y₁ ≤ γ) :
    |(∫ E in Ioi (0 : ℝ), g (E + γ) * E ^ p) -
        Real.Gamma (p + 1) * (a₁ * Real.exp (-γ) + a₂ / 2 ^ (p + 1) * Real.exp (-2 * γ))| ≤
      (C * Real.Gamma (p + 1) / 3 ^ (p + 1)) * Real.exp (-3 * γ) :=
  rpow_mul_exp_expansion_integral_of_rates (by norm_num) (by norm_num) hp hg_int hg_bd hγ

/-- High-temperature second-order expansion of `momentIntegral alpha p gamma` (`BPT.tex:413`). -/
theorem momentIntegral_large_gamma_expansion {alpha p : ℝ} (ha : alpha ≤ 1) (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain alpha y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |momentIntegral alpha p γ - Real.Gamma (p + 1) *
        (Real.exp (-γ) + (1 - 2 * alpha) / 2 ^ (p + 1) * Real.exp (-2 * γ))| ≤
        C * Real.exp (-3 * γ) := by
  obtain ⟨y₁, C₀, hy₁, hC₀_pos, hbd⟩ := nOfPhi_large_y_expansion ha
  refine ⟨y₁, C₀ * Real.Gamma (p + 1) / 3 ^ (p + 1), hy₁,
    div_pos (mul_pos hC₀_pos (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  rw [momentIntegral_def]
  simpa only [one_mul] using rpow_mul_exp_expansion_integral (a₁ := 1) hp
    (integrableOn_momentIntegral hp (hy₁.mono hγ))
    (fun y hy ↦ by simpa only [one_mul] using hbd y hy) hγ

/-- High-temperature second-order expansion of `negDerivMomentIntegral alpha p gamma`
(`BPT.tex:413`). -/
theorem negDerivMomentIntegral_large_gamma_expansion {alpha p : ℝ} (ha : alpha ≤ 1) (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain alpha y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |negDerivMomentIntegral alpha p γ - Real.Gamma (p + 1) *
        (Real.exp (-γ) + (1 - 2 * alpha) / 2 ^ p * Real.exp (-2 * γ))| ≤
        C * Real.exp (-3 * γ) := by
  obtain ⟨y₁, C₁, hy₁, hC₁_pos, hbd⟩ := neg_deriv_nOfPhi_large_y_expansion ha
  refine ⟨y₁, C₁ * Real.Gamma (p + 1) / 3 ^ (p + 1), hy₁,
    div_pos (mul_pos hC₁_pos (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  have heq : Real.Gamma (p + 1) * (Real.exp (-γ) + (1 - 2 * alpha) / 2 ^ p * Real.exp (-2 * γ)) =
      Real.Gamma (p + 1) *
        (1 * Real.exp (-γ) + (2 * (1 - 2 * alpha)) / 2 ^ (p + 1) * Real.exp (-2 * γ)) := by
    have hp2 : (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [hp2, one_mul]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p).ne']
  rw [heq, negDerivMomentIntegral_def]
  exact rpow_mul_exp_expansion_integral (a₁ := 1) hp
    (integrableOn_negDerivMomentIntegral hp (hy₁.mono hγ))
    (fun y hy ↦ by simpa only [one_mul] using hbd y hy) hγ

/-- High-temperature second-order expansion of `secondDerivMomentIntegral alpha p gamma`
(`BPT.tex:413`). -/
theorem secondDerivMomentIntegral_large_gamma_expansion {alpha p : ℝ} (ha : alpha ≤ 1)
    (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain alpha y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |secondDerivMomentIntegral alpha p γ - Real.Gamma (p + 1) *
        (-Real.exp (-γ) - (1 - 2 * alpha) / 2 ^ (p - 1) * Real.exp (-2 * γ))| ≤
        C * Real.exp (-3 * γ) := by
  obtain ⟨y₁, C₂, hy₁, hC₂_pos, hbd⟩ := iteratedDeriv_two_nOfPhi_large_y_expansion ha
  refine ⟨y₁, C₂ * Real.Gamma (p + 1) / 3 ^ (p + 1), hy₁,
    div_pos (mul_pos hC₂_pos (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  have hbd_neg : ∀ y : ℝ, y₁ ≤ y →
      |-iteratedDeriv 2 (nOfPhi alpha) y -
        ((-1 : ℝ) * Real.exp (-y) + (-4 * (1 - 2 * alpha)) * Real.exp (-2 * y))| ≤
        C₂ * Real.exp (-3 * y) := fun y hy ↦ by
    rw [show -iteratedDeriv 2 (nOfPhi alpha) y -
        ((-1 : ℝ) * Real.exp (-y) + (-4 * (1 - 2 * alpha)) * Real.exp (-2 * y)) =
        -(iteratedDeriv 2 (nOfPhi alpha) y -
          (Real.exp (-y) + 4 * (1 - 2 * alpha) * Real.exp (-2 * y))) by ring, abs_neg]
    exact hbd y hy
  have heq : Real.Gamma (p + 1) *
      (-Real.exp (-γ) - (1 - 2 * alpha) / 2 ^ (p - 1) * Real.exp (-2 * γ)) =
      Real.Gamma (p + 1) *
        ((-1 : ℝ) * Real.exp (-γ) + (-4 * (1 - 2 * alpha)) / 2 ^ (p + 1) * Real.exp (-2 * γ)) := by
    have hp2 : (2 : ℝ) ^ (p + 1) = 4 * 2 ^ (p - 1) := by
      have h1 : p + 1 = (p - 1) + 2 := by ring
      rw [h1, Real.rpow_add (by norm_num), Real.rpow_two]; norm_num; ring
    rw [hp2]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p - 1)).ne']; ring
  rw [heq, secondDerivMomentIntegral_def]
  exact rpow_mul_exp_expansion_integral hp
    (integrableOn_secondDerivMomentIntegral hp (hy₁.mono hγ)) hbd_neg hγ

private theorem tendsto_exp_mul_sub_of_expansion_of_rates {f : ℝ → ℝ}
    {y₁ C L₁ L₂ k₂ k₃ : ℝ} (hk₂ : 1 < k₂) (hk₃ : k₂ < k₃)
    (hf : ∀ γ : ℝ, y₁ ≤ γ → |f γ - (L₁ * Real.exp (-γ) + L₂ * Real.exp (-k₂ * γ))| ≤
      C * Real.exp (-k₃ * γ)) :
    Tendsto (fun γ : ℝ ↦ Real.exp γ * f γ) atTop (𝓝 L₁) ∧
      Tendsto (fun γ : ℝ ↦ Real.exp (k₂ * γ) * (f γ - L₁ * Real.exp (-γ))) atTop (𝓝 L₂) := by
  have hexp_pos : ∀ {r : ℝ}, 0 < r → Tendsto (fun γ : ℝ ↦ Real.exp (-r * γ)) atTop (𝓝 0) := by
    intro r hr
    have hmul : Tendsto (fun γ : ℝ ↦ r * γ) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hr tendsto_id
    have hneg : Tendsto (fun γ : ℝ ↦ -(r * γ)) atTop atBot := tendsto_neg_atTop_atBot.comp hmul
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun γ ↦ by
      dsimp only [Function.comp_def]; rw [neg_mul]
  have h2 :
      Tendsto (fun γ : ℝ ↦ Real.exp (k₂ * γ) * (f γ - L₁ * Real.exp (-γ))) atTop (𝓝 L₂) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hexp_pos (sub_pos.mpr hk₃)).const_mul C)
    filter_upwards [eventually_ge_atTop y₁] with γ hγ
    have h2e : Real.exp (k₂ * γ) * Real.exp (-k₂ * γ) = 1 := by rw [← Real.exp_add]; simp
    have h3e : Real.exp (k₂ * γ) * Real.exp (-k₃ * γ) = Real.exp (-(k₃ - k₂) * γ) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (k₂ * γ) * (f γ - L₁ * Real.exp (-γ)) - L₂ =
        Real.exp (k₂ * γ) * (f γ - (L₁ * Real.exp (-γ) + L₂ * Real.exp (-k₂ * γ))) := by
      calc _ = Real.exp (k₂ * γ) * (f γ - L₁ * Real.exp (-γ)) -
              L₂ * (Real.exp (k₂ * γ) * Real.exp (-k₂ * γ)) := by rw [h2e, mul_one]
        _ = _ := by ring
    rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hf γ hγ) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, h3e]; congr 2; ring)
  have h1 : Tendsto (fun γ : ℝ ↦ Real.exp γ * f γ) atTop (𝓝 L₁) := by
    have heq : (fun γ : ℝ ↦ Real.exp γ * f γ) = fun γ : ℝ ↦ L₁ +
        Real.exp (-(k₂ - 1) * γ) * (Real.exp (k₂ * γ) * (f γ - L₁ * Real.exp (-γ))) := by
      ext γ
      have h1e : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
      have h2e : Real.exp (-(k₂ - 1) * γ) * Real.exp (k₂ * γ) = Real.exp γ := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp γ * f γ = L₁ + (Real.exp γ * f γ - Real.exp γ * (L₁ * Real.exp (-γ))) := by
            rw [mul_left_comm, h1e, mul_one]; ring
        _ = _ := by rw [← mul_assoc (Real.exp (-(k₂ - 1) * γ)), h2e]; ring
    rw [heq]; simpa using tendsto_const_nhds.add ((hexp_pos (sub_pos.mpr hk₂)).mul h2)
  exact ⟨h1, h2⟩

private theorem tendsto_exp_mul_sub_of_expansion {f : ℝ → ℝ} {y₁ C L₁ L₂ : ℝ}
    (hf : ∀ γ : ℝ, y₁ ≤ γ → |f γ - (L₁ * Real.exp (-γ) + L₂ * Real.exp (-2 * γ))| ≤
      C * Real.exp (-3 * γ)) :
    Tendsto (fun γ : ℝ ↦ Real.exp γ * f γ) atTop (𝓝 L₁) ∧
      Tendsto (fun γ : ℝ ↦ Real.exp (2 * γ) * (f γ - L₁ * Real.exp (-γ))) atTop (𝓝 L₂) :=
  tendsto_exp_mul_sub_of_expansion_of_rates (by norm_num) (by norm_num) hf

private theorem jm_exp_scale (g11 g12 g22 g11_1 g12_1 g22_1 g22_2 e1 e2 : ℝ) (he : e1 ^ 2 = e2)
    (h4 : e1 * e1 * e2 ≠ 0) :
    -((g11 * (g12_1 * g22_2 - g22_1 * g22_1) - g12 * (g11_1 * g22_2 - g22_1 * g12_1) +
        g22 * (g11_1 * g22_1 - g12_1 * g12_1))) / (2 * (g11 * g22 - g12 ^ 2) ^ 2) =
      -((e1 * g11 * (e1 * g12_1 * (e2 * (g22 + g22_2)) - e1 * g22_1 * (e2 * (g12 + g22_1))) -
        e1 * g12 * (e1 * g11_1 * (e2 * (g22 + g22_2)) - e1 * g22_1 * (e2 * (g11 + g12_1))) +
        e1 * g22 * (e1 * g11_1 * (e2 * (g12 + g22_1)) - e1 * g12_1 * (e2 * (g11 + g12_1))))) /
        (2 * (e1 * g11 * (e1 * g22) - (e1 * g12) ^ 2) ^ 2) := by
  have hnum : e1 * e1 * e2 * -((g11 * (g12_1 * g22_2 - g22_1 * g22_1) -
        g12 * (g11_1 * g22_2 - g22_1 * g12_1) + g22 * (g11_1 * g22_1 - g12_1 * g12_1))) =
      -((e1 * g11 * (e1 * g12_1 * (e2 * (g22 + g22_2)) - e1 * g22_1 * (e2 * (g12 + g22_1))) -
        e1 * g12 * (e1 * g11_1 * (e2 * (g22 + g22_2)) - e1 * g22_1 * (e2 * (g11 + g12_1))) +
        e1 * g22 * (e1 * g11_1 * (e2 * (g12 + g22_1)) - e1 * g12_1 * (e2 * (g11 + g12_1))))) := by
    ring
  have hden : e1 * e1 * e2 * (2 * (g11 * g22 - g12 ^ 2) ^ 2) =
      2 * (e1 * g11 * (e1 * g22) - (e1 * g12) ^ 2) ^ 2 := by
    rw [← he]; ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ h4]

/-- High-temperature ($z = e^{-\gamma} \to 0^+$, $\gamma \to +\infty$) thermodynamic curvature
limit for any $\alpha \le 1$ and $s = D/\sigma > 0$:
$$R(\alpha, 1, e^{-\gamma}) \longrightarrow \frac{(D/\sigma + 1)(1 - 2\alpha)}{2^{D/\sigma + 2}}$$
(`BPT.tex:413-447`). -/
theorem tendsto_curvature_large_gamma {D sigma alpha : ℝ} (ha : alpha ≤ 1)
    (hDs : 0 < D / sigma) :
    Tendsto (fun γ : ℝ ↦ alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ))
        (wOfPhi alpha γ)) atTop
      (𝓝 ((D / sigma + 1) * (1 - 2 * alpha) / 2 ^ (D / sigma + 2))) := by
  set s : ℝ := D / sigma
  have hs_pos : 0 < s := hDs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hGs1 : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs_pos.ne'
  obtain ⟨y₁, _, hy₁, _, hM1⟩ := momentIntegral_large_gamma_expansion (p := s) ha (by linarith)
  obtain ⟨y₂, _, _, _, hM0⟩ := momentIntegral_large_gamma_expansion (p := s - 1) ha (by linarith)
  obtain ⟨y₃, _, _, _, hJ0⟩ :=
    negDerivMomentIntegral_large_gamma_expansion (p := s - 1) ha (by linarith)
  obtain ⟨y₄, _, _, _, hK0⟩ :=
    secondDerivMomentIntegral_large_gamma_expansion (p := s - 1) ha (by linarith)
  have hM1_lim := tendsto_exp_mul_sub_of_expansion (L₁ := Real.Gamma (s + 1))
    (L₂ := Real.Gamma (s + 1) * ((1 - 2 * alpha) / 2 ^ (s + 1)))
    fun γ hγ ↦ by simpa [mul_add, mul_assoc] using hM1 γ hγ
  have hM0_lim := tendsto_exp_mul_sub_of_expansion (L₁ := Real.Gamma s)
    (L₂ := Real.Gamma s * ((1 - 2 * alpha) / 2 ^ s))
    fun γ hγ ↦ by simpa [mul_add, mul_assoc, sub_add_cancel] using hM0 γ hγ
  have hJ0_lim := tendsto_exp_mul_sub_of_expansion (L₁ := Real.Gamma s)
    (L₂ := Real.Gamma s * ((1 - 2 * alpha) / 2 ^ (s - 1)))
    fun γ hγ ↦ by simpa [mul_add, mul_assoc, sub_add_cancel] using hJ0 γ hγ
  have hK0_lim := tendsto_exp_mul_sub_of_expansion (L₁ := -Real.Gamma s)
    (L₂ := -(Real.Gamma s * ((1 - 2 * alpha) / 2 ^ (s - 2))))
    fun γ hγ ↦ by
      have h := hK0 γ hγ
      rw [sub_add_cancel, show s - 1 - 1 = s - 2 by ring] at h
      rwa [show -Real.Gamma s * Real.exp (-γ) +
          -(Real.Gamma s * ((1 - 2 * alpha) / 2 ^ (s - 2))) * Real.exp (-2 * γ) =
        Real.Gamma s * (-Real.exp (-γ) - (1 - 2 * alpha) / 2 ^ (s - 2) * Real.exp (-2 * γ)) by
        ring]
  let y_min : ℝ := max (max y₁ y₂) (max y₃ y₄)
  let Abb : ℝ → ℝ := fun γ ↦ Real.exp γ * ((s + 1) / Real.Gamma s * momentIntegral alpha s γ)
  let Abg : ℝ → ℝ := fun γ ↦ Real.exp γ * (s / Real.Gamma s * momentIntegral alpha (s - 1) γ)
  let Agg : ℝ → ℝ := fun γ ↦
    Real.exp γ * ((Real.Gamma s)⁻¹ * negDerivMomentIntegral alpha (s - 1) γ)
  let Abbb : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-(s + 1) * (s + 2) / Real.Gamma s * momentIntegral alpha s γ)
  let Abbg : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) γ)
  let Abgg : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-s / Real.Gamma s * negDerivMomentIntegral alpha (s - 1) γ)
  let Dbb : ℝ → ℝ := fun γ ↦ Real.exp (2 * γ) *
    ((s + 1) / Real.Gamma s * (momentIntegral alpha s γ - Real.Gamma (s + 1) * Real.exp (-γ)) -
      s * (s + 1) / Real.Gamma s *
        (momentIntegral alpha (s - 1) γ - Real.Gamma s * Real.exp (-γ)))
  let Dbg : ℝ → ℝ := fun γ ↦ Real.exp (2 * γ) *
    (s / Real.Gamma s * (momentIntegral alpha (s - 1) γ - Real.Gamma s * Real.exp (-γ)) -
      s / Real.Gamma s * (negDerivMomentIntegral alpha (s - 1) γ - Real.Gamma s * Real.exp (-γ)))
  let Dgg : ℝ → ℝ := fun γ ↦ Real.exp (2 * γ) *
    ((Real.Gamma s)⁻¹ * (negDerivMomentIntegral alpha (s - 1) γ - Real.Gamma s * Real.exp (-γ)) +
      (Real.Gamma s)⁻¹ *
        (secondDerivMomentIntegral alpha (s - 1) γ - (-Real.Gamma s) * Real.exp (-γ)))
  have hev : (fun γ : ℝ ↦ alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ))
        (wOfPhi alpha γ)) =ᶠ[atTop]
      fun γ : ℝ ↦ -((Abb γ * (Abbg γ * Dgg γ - Abgg γ * Dbg γ) -
        Abg γ * (Abbb γ * Dgg γ - Abgg γ * Dbb γ) +
        Agg γ * (Abbb γ * Dbg γ - Abbg γ * Dbb γ))) /
        (2 * (Abb γ * Agg γ - Abg γ ^ 2) ^ 2) := by
    filter_upwards [eventually_ge_atTop y_min] with γ hγ
    have hdom : inPhiDomain alpha γ :=
      hy₁.mono (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hγ)
    rw [alphaThermodynamicCurvature_def, RiemannianGeometry.janyszekMrugalaFormula_def,
      metricBB_eq_momentIntegral hdom, metricBG_eq_momentIntegral hdom,
      metricGG_eq_negDerivMomentIntegral hdom, metricBBB_eq_momentIntegral hdom,
      metricBBG_eq_momentIntegral hdom, metricBGG_eq_negDerivMomentIntegral hdom,
      metricGGG_eq_secondDerivMomentIntegral hdom]
    simp only [Real.one_rpow, mul_one]
    have hsq_e : (Real.exp γ) ^ 2 = Real.exp (2 * γ) := by rw [sq, ← Real.exp_add]; ring_nf
    have h12_eq : (s + 1) / Real.Gamma s * Real.Gamma (s + 1) -
        s * (s + 1) / Real.Gamma s * Real.Gamma s = 0 := by
      rw [hGs1]; field_simp [hG_pos.ne']; ring
    have hDbb : Dbb γ = Real.exp (2 * γ) *
        ((s + 1) / Real.Gamma s * momentIntegral alpha s γ +
          (-s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) γ)) := by
      dsimp [Dbb]
      rw [show (s + 1) / Real.Gamma s * (momentIntegral alpha s γ -
            Real.Gamma (s + 1) * Real.exp (-γ)) - s * (s + 1) / Real.Gamma s *
            (momentIntegral alpha (s - 1) γ - Real.Gamma s * Real.exp (-γ)) =
          (s + 1) / Real.Gamma s * momentIntegral alpha s γ +
            (-s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) γ) -
          ((s + 1) / Real.Gamma s * Real.Gamma (s + 1) -
            s * (s + 1) / Real.Gamma s * Real.Gamma s) * Real.exp (-γ) by ring,
        h12_eq, zero_mul, sub_zero]
    rw [hDbb, show Dbg γ = Real.exp (2 * γ) *
        (s / Real.Gamma s * momentIntegral alpha (s - 1) γ +
          (-s / Real.Gamma s * negDerivMomentIntegral alpha (s - 1) γ)) by dsimp [Dbg]; ring,
      show Dgg γ = Real.exp (2 * γ) *
        ((Real.Gamma s)⁻¹ * negDerivMomentIntegral alpha (s - 1) γ +
          (Real.Gamma s)⁻¹ * secondDerivMomentIntegral alpha (s - 1) γ) by dsimp [Dgg]; ring]
    dsimp [Abb, Abg, Agg, Abbb, Abbg, Abgg]
    exact jm_exp_scale _ _ _ _ _ _ _ (Real.exp γ) (Real.exp (2 * γ)) hsq_e
      (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne') (Real.exp_pos _).ne')
  refine Tendsto.congr' hev.symm ?_
  have t_Abb : Tendsto Abb atTop (𝓝 (s * (s + 1))) :=
    ((hM1_lim.1.const_mul ((s + 1) / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abb]; ring)).trans_eq
      (by rw [hGs1]; field_simp [hG_pos.ne'])
  have t_Abg : Tendsto Abg atTop (𝓝 s) :=
    ((hM0_lim.1.const_mul (s / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  have t_Agg : Tendsto Agg atTop (𝓝 1) :=
    ((hJ0_lim.1.const_mul (Real.Gamma s)⁻¹).congr (fun γ ↦ by dsimp [Agg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  have t_Abbb : Tendsto Abbb atTop (𝓝 (-s * (s + 1) * (s + 2))) :=
    ((hM1_lim.1.const_mul (-(s + 1) * (s + 2) / Real.Gamma s)).congr
      (fun γ ↦ by dsimp [Abbb]; ring)).trans_eq (by rw [hGs1]; field_simp [hG_pos.ne'])
  have t_Abbg : Tendsto Abbg atTop (𝓝 (-s * (s + 1))) :=
    ((hM0_lim.1.const_mul (-s * (s + 1) / Real.Gamma s)).congr
      (fun γ ↦ by dsimp [Abbg]; ring)).trans_eq (by field_simp [hG_pos.ne'])
  have t_Abgg : Tendsto Abgg atTop (𝓝 (-s)) :=
    ((hJ0_lim.1.const_mul (-s / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abgg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  let q : ℝ := (1 - 2 * alpha) / 2 ^ (s + 2)
  have h2pow : (2 : ℝ) ^ (s + 2) = 4 * 2 ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_two]; norm_num; ring
  have h2p1 : (2 : ℝ) ^ (s + 1) = 2 * 2 ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h2m1 : (2 : ℝ) ^ (s - 1) = 2 ^ s / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
  have h2m2 : (2 : ℝ) ^ (s - 2) = 2 ^ s / 4 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_two]; norm_num; ring
  have h2s_ne : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
  have t_Dbb : Tendsto Dbb atTop (𝓝 (-2 * s * (s + 1) * q)) :=
    (((hM1_lim.2.const_mul ((s + 1) / Real.Gamma s)).sub
      (hM0_lim.2.const_mul (s * (s + 1) / Real.Gamma s))).congr
      (fun γ ↦ by dsimp [Dbb]; ring)).trans_eq
      (by congr 1; rw [hGs1, h2p1]; dsimp [q]; rw [h2pow]; field_simp [hG_pos.ne', h2s_ne]; ring)
  have t_Dbg : Tendsto Dbg atTop (𝓝 (-4 * s * q)) :=
    (((hM0_lim.2.const_mul (s / Real.Gamma s)).sub
      (hJ0_lim.2.const_mul (s / Real.Gamma s))).congr
      (fun γ ↦ by dsimp [Dbg]; ring)).trans_eq
      (by congr 1; rw [h2m1]; dsimp [q]; rw [h2pow]; field_simp [hG_pos.ne', h2s_ne]; ring)
  have t_Dgg : Tendsto Dgg atTop (𝓝 (-8 * q)) :=
    (((hJ0_lim.2.const_mul (Real.Gamma s)⁻¹).add
      (hK0_lim.2.const_mul (Real.Gamma s)⁻¹)).congr (fun γ ↦ by dsimp [Dgg]; ring)).trans_eq
      (by congr 1; rw [h2m1, h2m2]; dsimp [q]; rw [h2pow]; field_simp [hG_pos.ne', h2s_ne]; ring)
  have hnum_t := (((t_Abb.mul ((t_Abbg.mul t_Dgg).sub (t_Abgg.mul t_Dbg))).sub
    (t_Abg.mul ((t_Abbb.mul t_Dgg).sub (t_Abgg.mul t_Dbb)))).add
    (t_Agg.mul ((t_Abbb.mul t_Dbg).sub (t_Abbg.mul t_Dbb)))).neg
  have hden_t := ((t_Abb.mul t_Agg).sub (t_Abg.pow 2)).pow 2 |>.const_mul 2
  have hden_val : 2 * (s * (s + 1) * 1 - s ^ 2) ^ 2 = 2 * s ^ 2 := by ring
  refine (hnum_t.div hden_t (by rw [hden_val]; positivity)).trans_eq ?_
  congr 1; rw [hden_val]; dsimp [q]; field_simp [hs_pos.ne']; ring

/-! ### Boundary case $\alpha = 1/2$ ($O(e^{-5\gamma})$ expansion) -/

/-- Exact physical-branch inverse $W(1/2, y) = \sqrt{1 + e^{2y}}$ for all $y \in \mathbb{R}$. -/
theorem wOfPhi_half (y : ℝ) : wOfPhi (1 / 2) y = Real.sqrt (1 + Real.exp (2 * y)) := by
  have hdom : inPhiDomain (1 / 2) y := Or.inl ⟨by norm_num, by norm_num⟩
  have h1e : 1 < 1 + Real.exp (2 * y) := by linarith [Real.exp_pos (2 * y)]
  have hw1 : 1 < Real.sqrt (1 + Real.exp (2 * y)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + Real.exp (2 * y)) := Real.sqrt_lt_sqrt zero_le_one h1e
  refine wOfPhi_eq_of_eq hdom ?_ ?_
  · rw [wLowerBound_def, ite_eq_right_iff.mpr (by norm_num)]; norm_num; exact hw1
  · set w : ℝ := Real.sqrt (1 + Real.exp (2 * y))
    have hw2 : w ^ 2 - 1 = Real.exp (2 * y) := by
      dsimp [w]; rw [Real.sq_sqrt (by linarith [Real.exp_pos (2 * y)])]; ring
    rw [phiAlpha_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← mul_add,
      ← Real.log_mul (by linarith) (by linarith),
      show (w + 1) * (w - 1) = w ^ 2 - 1 by ring, hw2, Real.log_exp]
    ring

/-- Closed-form occupation function $n(1/2, y) = (1 + e^{2y})^{-1/2}$ for all $y \in \mathbb{R}$. -/
theorem nOfPhi_half (y : ℝ) :
    nOfPhi (1 / 2) y = (Real.sqrt (1 + Real.exp (2 * y)))⁻¹ := by
  rw [nOfPhi_def, wOfPhi_half]

/-- Exponential-factored closed form $n(1/2, y) = e^{-y}(1 + e^{-2y})^{-1/2}$ for all
$y \in \mathbb{R}$. -/
theorem nOfPhi_half_eq_exp_mul_rpow (y : ℝ) :
    nOfPhi (1 / 2) y = Real.exp (-y) * (1 + Real.exp (-2 * y)) ^ (-(1 / 2 : ℝ)) := by
  rw [nOfPhi_half]
  have h1p : 0 < 1 + Real.exp (-2 * y) := by positivity
  have heq : 1 + Real.exp (2 * y) = (Real.exp y) ^ 2 * (1 + Real.exp (-2 * y)) := by
    have h1 : (Real.exp y) ^ 2 = Real.exp (2 * y) := by rw [sq, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (2 * y) * Real.exp (-2 * y) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_add, mul_one, h1, h2]; ring
  rw [heq, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (Real.exp_pos y).le, mul_inv,
    ← Real.exp_neg, Real.sqrt_eq_rpow, ← Real.rpow_neg h1p.le]

private theorem rpow_neg_half_sub_lin_le {t : ℝ} (ht : 0 ≤ t) :
    |(1 + t) ^ (-(1 / 2 : ℝ)) - (1 - t / 2)| ≤ t ^ 2 := by
  have h32 : ∀ u : ℝ, 0 ≤ u → |(1 + u) ^ (-(3 / 2 : ℝ)) - 1| ≤ (3 / 2) * u := by
    intro u hu
    let g : ℝ → ℝ := fun x ↦ (1 + x) ^ (-(3 / 2 : ℝ))
    have hg_diff : ∀ x ∈ Icc (0 : ℝ) u, DifferentiableAt ℝ g x := fun x hx ↦
      (((hasDerivAt_id' x).const_add 1).rpow_const
        (Or.inl (by linarith [hx.1]))).differentiableAt
    have hg_bd : ∀ x ∈ Icc (0 : ℝ) u, ‖deriv g x‖ ≤ 3 / 2 := fun x hx ↦ by
      have hx1 : 1 ≤ 1 + x := by linarith [hx.1]
      have hd : HasDerivAt g (-(3 / 2 : ℝ) * (1 + x) ^ (-(5 / 2 : ℝ))) x := by
        refine (((hasDerivAt_id' x).const_add 1).rpow_const
          (Or.inl (by linarith))).congr_deriv ?_
        ring_nf
      rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hpow : (1 + x) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : -(5 / 2 : ℝ) ≤ 0)
      linarith
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bd (convex_Icc 0 u)
      ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
    simpa [g, Real.norm_eq_abs, abs_of_nonneg hu] using hm
  let f : ℝ → ℝ := fun x ↦ (1 + x) ^ (-(1 / 2 : ℝ)) - (1 - x / 2)
  have hf_diff : ∀ x ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ f x := fun x hx ↦
    (((hasDerivAt_id' x).const_add 1).rpow_const
      (Or.inl (by linarith [hx.1]))).differentiableAt.sub
      ((differentiableAt_const 1).sub (differentiableAt_id.div_const 2))
  have hf_bd : ∀ x ∈ Icc (0 : ℝ) t, ‖deriv f x‖ ≤ t := fun x hx ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ (1 + v) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * (1 + x) ^ (-(3 / 2 : ℝ))) x := by
      refine (((hasDerivAt_id' x).const_add 1).rpow_const
        (Or.inl (by linarith [hx.1]))).congr_deriv ?_
      ring_nf
    have hd2 : HasDerivAt (fun v : ℝ ↦ 1 - v / 2) (-(1 / 2 : ℝ)) x := by
      refine ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).div_const 2)).congr_deriv ?_
      ring
    have hd : HasDerivAt f ((1 / 2 : ℝ) * (1 - (1 + x) ^ (-(3 / 2 : ℝ)))) x :=
      (hd1.sub hd2).congr_deriv (by ring)
    rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_sub_comm]
    calc (1 / 2 : ℝ) * |(1 + x) ^ (-(3 / 2 : ℝ)) - 1|
        ≤ (1 / 2 : ℝ) * ((3 / 2) * x) := mul_le_mul_of_nonneg_left (h32 x hx.1) (by norm_num)
      _ ≤ t := by linarith [hx.1, hx.2]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bd (convex_Icc 0 t)
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simpa [f, Real.norm_eq_abs, abs_of_nonneg ht, sq] using hm

private theorem nOfPhi_half_le_exp_neg (y : ℝ) : nOfPhi (1 / 2) y ≤ Real.exp (-y) := by
  rw [nOfPhi_half_eq_exp_mul_rpow]
  have hpow : (1 + Real.exp (-2 * y)) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (Real.exp_pos (-2 * y)).le) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  exact mul_le_of_le_one_right (Real.exp_pos _).le hpow

private theorem nOfPhi_half_large_y_expansion (y : ℝ) :
    |nOfPhi (1 / 2) y - (Real.exp (-y) - (1 / 2) * Real.exp (-3 * y))| ≤
      1 * Real.exp (-5 * y) := by
  rw [nOfPhi_half_eq_exp_mul_rpow, one_mul]
  have he3 : Real.exp (-y) * Real.exp (-2 * y) = Real.exp (-3 * y) := by
    rw [← Real.exp_add]; ring_nf
  have he5 : Real.exp (-y) * (Real.exp (-2 * y)) ^ 2 = Real.exp (-5 * y) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [show Real.exp (-y) * (1 + Real.exp (-2 * y)) ^ (-(1 / 2 : ℝ)) -
      (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y)) =
      Real.exp (-y) * ((1 + Real.exp (-2 * y)) ^ (-(1 / 2 : ℝ)) - (1 - Real.exp (-2 * y) / 2))
      by rw [← he3]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (rpow_neg_half_sub_lin_le (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq he5

private theorem nOfPhi_half_cube_sub_exp {y : ℝ} (hy : 1 ≤ y) :
    |(nOfPhi (1 / 2) y) ^ 3 - Real.exp (-3 * y)| ≤ (9 / 2) * Real.exp (-5 * y) := by
  set u : ℝ := nOfPhi (1 / 2) y
  have hu_pos : 0 < u := nOfPhi_pos (Or.inl ⟨by norm_num, by norm_num⟩)
  have hu_le : u ≤ Real.exp (-y) := nOfPhi_half_le_exp_neg y
  have he53 : Real.exp (-5 * y) ≤ Real.exp (-3 * y) := Real.exp_le_exp.mpr (by linarith)
  have hu_e1 : |u - Real.exp (-y)| ≤ (3 / 2) * Real.exp (-3 * y) := by
    rw [show u - Real.exp (-y) =
        (u - (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y))) - 1 / 2 * Real.exp (-3 * y) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
      linarith [nOfPhi_half_large_y_expansion y, he53])
  have he3_eq : Real.exp (-3 * y) = (Real.exp (-y)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he2_eq : (Real.exp (-y)) ^ 2 = Real.exp (-2 * y) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he5_eq : Real.exp (-3 * y) * Real.exp (-2 * y) = Real.exp (-5 * y) := by
    rw [← Real.exp_add]; ring_nf
  have hsum : 0 ≤ u ^ 2 + u * Real.exp (-y) + (Real.exp (-y)) ^ 2 ∧
      u ^ 2 + u * Real.exp (-y) + (Real.exp (-y)) ^ 2 ≤ 3 * Real.exp (-2 * y) := by
    rw [← he2_eq]; exact ⟨by positivity, by nlinarith [hu_pos, hu_le, Real.exp_pos (-y)]⟩
  rw [he3_eq, show u ^ 3 - (Real.exp (-y)) ^ 3 =
      (u - Real.exp (-y)) * (u ^ 2 + u * Real.exp (-y) + (Real.exp (-y)) ^ 2) by ring,
    abs_mul, abs_of_nonneg hsum.1]
  exact (mul_le_mul hu_e1 hsum.2 hsum.1 (by positivity)).trans_eq
    (by rw [← he5_eq]; ring)

private theorem neg_deriv_nOfPhi_half_large_y_expansion {y : ℝ} (hy : 1 ≤ y) :
    |-deriv (nOfPhi (1 / 2)) y - (Real.exp (-y) - (3 / 2) * Real.exp (-3 * y))| ≤
      (11 / 2) * Real.exp (-5 * y) := by
  have hdom : inPhiDomain (1 / 2) y := Or.inl ⟨by norm_num, by norm_num⟩
  have hnd : -deriv (nOfPhi (1 / 2)) y = nOfPhi (1 / 2) y - (nOfPhi (1 / 2) y) ^ 3 := by
    rw [(hasDerivAt_nOfPhi hdom).deriv, nDerivRhs_def]
    simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  rw [hnd, show nOfPhi (1 / 2) y - (nOfPhi (1 / 2) y) ^ 3 -
      (Real.exp (-y) - 3 / 2 * Real.exp (-3 * y)) =
      (nOfPhi (1 / 2) y - (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y))) -
        ((nOfPhi (1 / 2) y) ^ 3 - Real.exp (-3 * y)) by ring]
  exact (abs_sub _ _).trans (by
    linarith [nOfPhi_half_large_y_expansion y, nOfPhi_half_cube_sub_exp hy])

private theorem iteratedDeriv_two_nOfPhi_half_large_y_expansion {y : ℝ} (hy : 1 ≤ y) :
    |iteratedDeriv 2 (nOfPhi (1 / 2)) y - (Real.exp (-y) - (9 / 2) * Real.exp (-3 * y))| ≤
      22 * Real.exp (-5 * y) := by
  have hdom : inPhiDomain (1 / 2) y := Or.inl ⟨by norm_num, by norm_num⟩
  have hev : deriv (nOfPhi (1 / 2)) =ᶠ[𝓝 y] nDerivRhs (1 / 2) ∘ nOfPhi (1 / 2) :=
    Filter.eventuallyEq_of_mem ((isOpen_inPhiDomain (1 / 2)).mem_nhds hdom)
      fun _ ht ↦ (hasDerivAt_nOfPhi ht).deriv
  have hx_ok : (1 / 2 : ℝ) = 0 ∨ 1 + (2 * (1 / 2 : ℝ) - 1) * nOfPhi (1 / 2) y ≠ 0 :=
    Or.inr (by norm_num)
  have hcomp := (hasDerivAt_nDerivRhs hx_ok).comp y (hasDerivAt_nOfPhi hdom)
  have hd2 : iteratedDeriv 2 (nOfPhi (1 / 2)) y =
      nOfPhi (1 / 2) y - 4 * (nOfPhi (1 / 2) y) ^ 3 + 3 * (nOfPhi (1 / 2) y) ^ 5 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hcomp.deriv,
      nDeriv2Rhs, nDerivRhs_def]
    simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  have hu5 : |(nOfPhi (1 / 2) y) ^ 5| ≤ Real.exp (-5 * y) := by
    have hp : 0 ≤ (nOfPhi (1 / 2) y) ^ 5 := pow_nonneg (nOfPhi_pos hdom).le 5
    rw [abs_of_nonneg hp]
    refine (pow_le_pow_left₀ (nOfPhi_pos hdom).le (nOfPhi_half_le_exp_neg y) 5).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hd2, show nOfPhi (1 / 2) y - 4 * (nOfPhi (1 / 2) y) ^ 3 + 3 * (nOfPhi (1 / 2) y) ^ 5 -
      (Real.exp (-y) - 9 / 2 * Real.exp (-3 * y)) =
      (nOfPhi (1 / 2) y - (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y))) -
        4 * ((nOfPhi (1 / 2) y) ^ 3 - Real.exp (-3 * y)) + 3 * (nOfPhi (1 / 2) y) ^ 5 by ring]
  calc _ ≤ |nOfPhi (1 / 2) y - (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y)) -
          4 * ((nOfPhi (1 / 2) y) ^ 3 - Real.exp (-3 * y))| + |3 * (nOfPhi (1 / 2) y) ^ 5| :=
        abs_add_le _ _
    _ ≤ (|nOfPhi (1 / 2) y - (Real.exp (-y) - 1 / 2 * Real.exp (-3 * y))| +
          4 * |(nOfPhi (1 / 2) y) ^ 3 - Real.exp (-3 * y)|) + 3 * |(nOfPhi (1 / 2) y) ^ 5| := by
        gcongr
        · exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 22 * Real.exp (-5 * y) := by
        linarith [nOfPhi_half_large_y_expansion y, nOfPhi_half_cube_sub_exp hy, hu5]

private theorem momentIntegral_half_large_gamma_expansion {p : ℝ} (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain (1 / 2) y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |momentIntegral (1 / 2) p γ - Real.Gamma (p + 1) *
        (Real.exp (-γ) - 1 / (2 * 3 ^ (p + 1)) * Real.exp (-3 * γ))| ≤
        C * Real.exp (-5 * γ) := by
  refine ⟨1, 1 * Real.Gamma (p + 1) / 5 ^ (p + 1), Or.inl ⟨by norm_num, by norm_num⟩,
    div_pos (mul_pos one_pos (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  have hdom : inPhiDomain (1 / 2) γ := Or.inl ⟨by norm_num, by norm_num⟩
  have heq : Real.Gamma (p + 1) * (Real.exp (-γ) - 1 / (2 * 3 ^ (p + 1)) * Real.exp (-3 * γ)) =
      Real.Gamma (p + 1) *
        (1 * Real.exp (-γ) + (-(1 / 2 : ℝ)) / 3 ^ (p + 1) * Real.exp (-3 * γ)) := by ring
  rw [heq, momentIntegral_def]
  refine rpow_mul_exp_expansion_integral_of_rates (k₂ := 3) (k₃ := 5) (by norm_num) (by norm_num)
    hp (integrableOn_momentIntegral hp hdom) (fun y _ ↦ ?_) hγ
  simpa [sub_eq_add_neg, neg_mul] using nOfPhi_half_large_y_expansion y

private theorem negDerivMomentIntegral_half_large_gamma_expansion {p : ℝ} (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain (1 / 2) y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |negDerivMomentIntegral (1 / 2) p γ - Real.Gamma (p + 1) *
        (Real.exp (-γ) - 1 / (2 * 3 ^ p) * Real.exp (-3 * γ))| ≤
        C * Real.exp (-5 * γ) := by
  refine ⟨1, (11 / 2) * Real.Gamma (p + 1) / 5 ^ (p + 1), Or.inl ⟨by norm_num, by norm_num⟩,
    div_pos (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  have hdom : inPhiDomain (1 / 2) γ := Or.inl ⟨by norm_num, by norm_num⟩
  have hp3 : (3 : ℝ) ^ (p + 1) = 3 * 3 ^ p := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have heq : Real.Gamma (p + 1) * (Real.exp (-γ) - 1 / (2 * 3 ^ p) * Real.exp (-3 * γ)) =
      Real.Gamma (p + 1) *
        (1 * Real.exp (-γ) + (-(3 / 2 : ℝ)) / 3 ^ (p + 1) * Real.exp (-3 * γ)) := by
    rw [hp3]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) p).ne']; ring
  rw [heq, negDerivMomentIntegral_def]
  refine rpow_mul_exp_expansion_integral_of_rates (g := fun y ↦ -deriv (nOfPhi (1 / 2)) y)
    (k₂ := 3) (k₃ := 5) (by norm_num) (by norm_num) hp
    (integrableOn_negDerivMomentIntegral hp hdom) (fun y hy ↦ ?_) hγ
  simpa [sub_eq_add_neg, neg_mul] using neg_deriv_nOfPhi_half_large_y_expansion hy

private theorem secondDerivMomentIntegral_half_large_gamma_expansion {p : ℝ} (hp : -1 < p) :
    ∃ y₁ C : ℝ, inPhiDomain (1 / 2) y₁ ∧ 0 < C ∧ ∀ γ : ℝ, y₁ ≤ γ →
      |secondDerivMomentIntegral (1 / 2) p γ - Real.Gamma (p + 1) *
        (-Real.exp (-γ) + 1 / (2 * 3 ^ (p - 1)) * Real.exp (-3 * γ))| ≤
        C * Real.exp (-5 * γ) := by
  refine ⟨1, 22 * Real.Gamma (p + 1) / 5 ^ (p + 1), Or.inl ⟨by norm_num, by norm_num⟩,
    div_pos (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.rpow_pos_of_pos (by norm_num) _), fun γ hγ ↦ ?_⟩
  have hdom : inPhiDomain (1 / 2) γ := Or.inl ⟨by norm_num, by norm_num⟩
  have hp3 : (3 : ℝ) ^ (p + 1) = 9 * 3 ^ (p - 1) := by
    rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add (by norm_num), Real.rpow_two]
    norm_num; ring
  have heq : Real.Gamma (p + 1) *
      (-Real.exp (-γ) + 1 / (2 * 3 ^ (p - 1)) * Real.exp (-3 * γ)) =
      Real.Gamma (p + 1) *
        ((-1 : ℝ) * Real.exp (-γ) + (9 / 2 : ℝ) / 3 ^ (p + 1) * Real.exp (-3 * γ)) := by
    rw [hp3]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (p - 1)).ne']
  rw [heq, secondDerivMomentIntegral_def]
  refine rpow_mul_exp_expansion_integral_of_rates
    (g := fun y ↦ -iteratedDeriv 2 (nOfPhi (1 / 2)) y)
    (k₂ := 3) (k₃ := 5) (by norm_num) (by norm_num) hp
    (integrableOn_secondDerivMomentIntegral hp hdom) (fun y hy ↦ ?_) hγ
  rw [show -iteratedDeriv 2 (nOfPhi (1 / 2)) y -
      ((-1 : ℝ) * Real.exp (-y) + (9 / 2 : ℝ) * Real.exp (-3 * y)) =
      -(iteratedDeriv 2 (nOfPhi (1 / 2)) y - (Real.exp (-y) - 9 / 2 * Real.exp (-3 * y)))
      by ring, abs_neg]
  exact iteratedDeriv_two_nOfPhi_half_large_y_expansion hy

private theorem jm_exp_scale_cube (g11 g12 g22 g11_1 g12_1 g22_1 g22_2 e1 e3 : ℝ)
    (he : e1 ^ 3 = e3) (he1 : e1 ≠ 0) :
    e1 * (-((g11 * (g12_1 * g22_2 - g22_1 * g22_1) - g12 * (g11_1 * g22_2 - g22_1 * g12_1) +
        g22 * (g11_1 * g22_1 - g12_1 * g12_1))) / (2 * (g11 * g22 - g12 ^ 2) ^ 2)) =
      -((e1 * g11 * (e1 * g12_1 * (e3 * (g22 + g22_2)) - e1 * g22_1 * (e3 * (g12 + g22_1))) -
        e1 * g12 * (e1 * g11_1 * (e3 * (g22 + g22_2)) - e1 * g22_1 * (e3 * (g11 + g12_1))) +
        e1 * g22 * (e1 * g11_1 * (e3 * (g12 + g22_1)) - e1 * g12_1 * (e3 * (g11 + g12_1))))) /
        (2 * (e1 * g11 * (e1 * g22) - (e1 * g12) ^ 2) ^ 2) := by
  have hnum : e1 ^ 4 * (e1 * -((g11 * (g12_1 * g22_2 - g22_1 * g22_1) -
        g12 * (g11_1 * g22_2 - g22_1 * g12_1) + g22 * (g11_1 * g22_1 - g12_1 * g12_1)))) =
      -((e1 * g11 * (e1 * g12_1 * (e3 * (g22 + g22_2)) - e1 * g22_1 * (e3 * (g12 + g22_1))) -
        e1 * g12 * (e1 * g11_1 * (e3 * (g22 + g22_2)) - e1 * g22_1 * (e3 * (g11 + g12_1))) +
        e1 * g22 * (e1 * g11_1 * (e3 * (g12 + g22_1)) - e1 * g12_1 * (e3 * (g11 + g12_1))))) := by
    rw [← he]; ring
  have hden : e1 ^ 4 * (2 * (g11 * g22 - g12 ^ 2) ^ 2) =
      2 * (e1 * g11 * (e1 * g22) - (e1 * g12) ^ 2) ^ 2 := by ring
  rw [mul_div_assoc', ← hnum, ← hden, mul_div_mul_left _ _ (pow_ne_zero 4 he1)]

/-- At the boundary $\alpha = 1/2$ ($1 - 2\alpha = 0$), the leading $O(1)$ curvature cancels and
$e^\gamma R(1/2, 1, e^{-\gamma}) \longrightarrow -\frac{2(D/\sigma + 1)}{3^{D/\sigma + 1}} < 0$
as $\gamma \to +\infty$ (`BPT.tex:413`). -/
theorem tendsto_exp_mul_curvature_half_large_gamma {D sigma : ℝ} (hDs : 0 < D / sigma) :
    Tendsto (fun γ : ℝ ↦ Real.exp γ *
        alphaThermodynamicCurvature D sigma (1 / 2) 1 (Real.exp (-γ)) (wOfPhi (1 / 2) γ))
      atTop (𝓝 (-2 * (D / sigma + 1) / 3 ^ (D / sigma + 1))) := by
  set s : ℝ := D / sigma
  have hs_pos : 0 < s := hDs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hGs1 : Real.Gamma (s + 1) = s * Real.Gamma s := Real.Gamma_add_one hs_pos.ne'
  obtain ⟨y₁, _, _, _, hM1⟩ := momentIntegral_half_large_gamma_expansion (p := s) (by linarith)
  obtain ⟨y₂, _, _, _, hM0⟩ := momentIntegral_half_large_gamma_expansion (p := s - 1) (by linarith)
  obtain ⟨y₃, _, _, _, hJ0⟩ :=
    negDerivMomentIntegral_half_large_gamma_expansion (p := s - 1) (by linarith)
  obtain ⟨y₄, _, _, _, hK0⟩ :=
    secondDerivMomentIntegral_half_large_gamma_expansion (p := s - 1) (by linarith)
  have hM1_lim := tendsto_exp_mul_sub_of_expansion_of_rates (k₂ := 3) (k₃ := 5)
    (by norm_num) (by norm_num) (L₁ := Real.Gamma (s + 1))
    (L₂ := -(Real.Gamma (s + 1) / (2 * 3 ^ (s + 1)))) fun γ hγ ↦ by
      have h := hM1 γ hγ
      rwa [show Real.Gamma (s + 1) * Real.exp (-γ) +
          -(Real.Gamma (s + 1) / (2 * 3 ^ (s + 1))) * Real.exp (-3 * γ) =
        Real.Gamma (s + 1) * (Real.exp (-γ) - 1 / (2 * 3 ^ (s + 1)) * Real.exp (-3 * γ)) by ring]
  have hM0_lim := tendsto_exp_mul_sub_of_expansion_of_rates (k₂ := 3) (k₃ := 5)
    (by norm_num) (by norm_num) (L₁ := Real.Gamma s) (L₂ := -(Real.Gamma s / (2 * 3 ^ s)))
    fun γ hγ ↦ by
      have h := hM0 γ hγ
      rw [sub_add_cancel] at h
      rwa [show Real.Gamma s * Real.exp (-γ) +
          -(Real.Gamma s / (2 * 3 ^ s)) * Real.exp (-3 * γ) =
        Real.Gamma s * (Real.exp (-γ) - 1 / (2 * 3 ^ s) * Real.exp (-3 * γ)) by ring]
  have hJ0_lim := tendsto_exp_mul_sub_of_expansion_of_rates (k₂ := 3) (k₃ := 5)
    (by norm_num) (by norm_num) (L₁ := Real.Gamma s) (L₂ := -(Real.Gamma s / (2 * 3 ^ (s - 1))))
    fun γ hγ ↦ by
      have h := hJ0 γ hγ
      rw [sub_add_cancel] at h
      rwa [show Real.Gamma s * Real.exp (-γ) +
          -(Real.Gamma s / (2 * 3 ^ (s - 1))) * Real.exp (-3 * γ) =
        Real.Gamma s * (Real.exp (-γ) - 1 / (2 * 3 ^ (s - 1)) * Real.exp (-3 * γ)) by ring]
  have hK0_lim := tendsto_exp_mul_sub_of_expansion_of_rates (k₂ := 3) (k₃ := 5)
    (by norm_num) (by norm_num) (L₁ := -Real.Gamma s) (L₂ := Real.Gamma s / (2 * 3 ^ (s - 2)))
    fun γ hγ ↦ by
      have h := hK0 γ hγ
      rw [sub_add_cancel, show s - 1 - 1 = s - 2 by ring] at h
      rwa [show -Real.Gamma s * Real.exp (-γ) +
          Real.Gamma s / (2 * 3 ^ (s - 2)) * Real.exp (-3 * γ) =
        Real.Gamma s * (-Real.exp (-γ) + 1 / (2 * 3 ^ (s - 2)) * Real.exp (-3 * γ)) by ring]
  let y_min : ℝ := max (max y₁ y₂) (max y₃ y₄)
  let Abb : ℝ → ℝ := fun γ ↦ Real.exp γ * ((s + 1) / Real.Gamma s * momentIntegral (1 / 2) s γ)
  let Abg : ℝ → ℝ := fun γ ↦ Real.exp γ * (s / Real.Gamma s * momentIntegral (1 / 2) (s - 1) γ)
  let Agg : ℝ → ℝ := fun γ ↦
    Real.exp γ * ((Real.Gamma s)⁻¹ * negDerivMomentIntegral (1 / 2) (s - 1) γ)
  let Abbb : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-(s + 1) * (s + 2) / Real.Gamma s * momentIntegral (1 / 2) s γ)
  let Abbg : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-s * (s + 1) / Real.Gamma s * momentIntegral (1 / 2) (s - 1) γ)
  let Abgg : ℝ → ℝ := fun γ ↦
    Real.exp γ * (-s / Real.Gamma s * negDerivMomentIntegral (1 / 2) (s - 1) γ)
  let Dbb : ℝ → ℝ := fun γ ↦ Real.exp (3 * γ) *
    ((s + 1) / Real.Gamma s * (momentIntegral (1 / 2) s γ - Real.Gamma (s + 1) * Real.exp (-γ)) -
      s * (s + 1) / Real.Gamma s *
        (momentIntegral (1 / 2) (s - 1) γ - Real.Gamma s * Real.exp (-γ)))
  let Dbg : ℝ → ℝ := fun γ ↦ Real.exp (3 * γ) *
    (s / Real.Gamma s * (momentIntegral (1 / 2) (s - 1) γ - Real.Gamma s * Real.exp (-γ)) -
      s / Real.Gamma s *
        (negDerivMomentIntegral (1 / 2) (s - 1) γ - Real.Gamma s * Real.exp (-γ)))
  let Dgg : ℝ → ℝ := fun γ ↦ Real.exp (3 * γ) *
    ((Real.Gamma s)⁻¹ *
        (negDerivMomentIntegral (1 / 2) (s - 1) γ - Real.Gamma s * Real.exp (-γ)) +
      (Real.Gamma s)⁻¹ *
        (secondDerivMomentIntegral (1 / 2) (s - 1) γ - (-Real.Gamma s) * Real.exp (-γ)))
  have hev : (fun γ : ℝ ↦ Real.exp γ *
        alphaThermodynamicCurvature D sigma (1 / 2) 1 (Real.exp (-γ)) (wOfPhi (1 / 2) γ)) =ᶠ[
      atTop] fun γ : ℝ ↦ -((Abb γ * (Abbg γ * Dgg γ - Abgg γ * Dbg γ) -
        Abg γ * (Abbb γ * Dgg γ - Abgg γ * Dbb γ) +
        Agg γ * (Abbb γ * Dbg γ - Abbg γ * Dbb γ))) /
        (2 * (Abb γ * Agg γ - Abg γ ^ 2) ^ 2) := by
    filter_upwards [eventually_ge_atTop y_min] with γ _
    have hdom : inPhiDomain (1 / 2) γ := Or.inl ⟨by norm_num, by norm_num⟩
    rw [alphaThermodynamicCurvature_def, RiemannianGeometry.janyszekMrugalaFormula_def,
      metricBB_eq_momentIntegral hdom, metricBG_eq_momentIntegral hdom,
      metricGG_eq_negDerivMomentIntegral hdom, metricBBB_eq_momentIntegral hdom,
      metricBBG_eq_momentIntegral hdom, metricBGG_eq_negDerivMomentIntegral hdom,
      metricGGG_eq_secondDerivMomentIntegral hdom]
    simp only [Real.one_rpow, mul_one]
    have hcube_e : (Real.exp γ) ^ 3 = Real.exp (3 * γ) := by
      rw [← Real.exp_nat_mul]; congr 1
    have h12_eq : (s + 1) / Real.Gamma s * Real.Gamma (s + 1) -
        s * (s + 1) / Real.Gamma s * Real.Gamma s = 0 := by
      rw [hGs1]; field_simp [hG_pos.ne']; ring
    have hDbb : Dbb γ = Real.exp (3 * γ) *
        ((s + 1) / Real.Gamma s * momentIntegral (1 / 2) s γ +
          (-s * (s + 1) / Real.Gamma s * momentIntegral (1 / 2) (s - 1) γ)) := by
      dsimp [Dbb]
      rw [show (s + 1) / Real.Gamma s * (momentIntegral (1 / 2) s γ -
            Real.Gamma (s + 1) * Real.exp (-γ)) - s * (s + 1) / Real.Gamma s *
            (momentIntegral (1 / 2) (s - 1) γ - Real.Gamma s * Real.exp (-γ)) =
          (s + 1) / Real.Gamma s * momentIntegral (1 / 2) s γ +
            (-s * (s + 1) / Real.Gamma s * momentIntegral (1 / 2) (s - 1) γ) -
          ((s + 1) / Real.Gamma s * Real.Gamma (s + 1) -
            s * (s + 1) / Real.Gamma s * Real.Gamma s) * Real.exp (-γ) by ring,
        h12_eq, zero_mul, sub_zero]
    rw [hDbb, show Dbg γ = Real.exp (3 * γ) *
        (s / Real.Gamma s * momentIntegral (1 / 2) (s - 1) γ +
          (-s / Real.Gamma s * negDerivMomentIntegral (1 / 2) (s - 1) γ)) by dsimp [Dbg]; ring,
      show Dgg γ = Real.exp (3 * γ) *
        ((Real.Gamma s)⁻¹ * negDerivMomentIntegral (1 / 2) (s - 1) γ +
          (Real.Gamma s)⁻¹ * secondDerivMomentIntegral (1 / 2) (s - 1) γ) by dsimp [Dgg]; ring]
    dsimp [Abb, Abg, Agg, Abbb, Abbg, Abgg]
    exact jm_exp_scale_cube _ _ _ _ _ _ _ (Real.exp γ) (Real.exp (3 * γ)) hcube_e
      (Real.exp_pos _).ne'
  refine Tendsto.congr' hev.symm ?_
  have t_Abb : Tendsto Abb atTop (𝓝 (s * (s + 1))) :=
    ((hM1_lim.1.const_mul ((s + 1) / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abb]; ring)).trans_eq
      (by rw [hGs1]; field_simp [hG_pos.ne'])
  have t_Abg : Tendsto Abg atTop (𝓝 s) :=
    ((hM0_lim.1.const_mul (s / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  have t_Agg : Tendsto Agg atTop (𝓝 1) :=
    ((hJ0_lim.1.const_mul (Real.Gamma s)⁻¹).congr (fun γ ↦ by dsimp [Agg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  have t_Abbb : Tendsto Abbb atTop (𝓝 (-s * (s + 1) * (s + 2))) :=
    ((hM1_lim.1.const_mul (-(s + 1) * (s + 2) / Real.Gamma s)).congr
      (fun γ ↦ by dsimp [Abbb]; ring)).trans_eq (by rw [hGs1]; field_simp [hG_pos.ne'])
  have t_Abbg : Tendsto Abbg atTop (𝓝 (-s * (s + 1))) :=
    ((hM0_lim.1.const_mul (-s * (s + 1) / Real.Gamma s)).congr
      (fun γ ↦ by dsimp [Abbg]; ring)).trans_eq (by field_simp [hG_pos.ne'])
  have t_Abgg : Tendsto Abgg atTop (𝓝 (-s)) :=
    ((hJ0_lim.1.const_mul (-s / Real.Gamma s)).congr (fun γ ↦ by dsimp [Abgg]; ring)).trans_eq
      (by field_simp [hG_pos.ne'])
  have h3p1 : (3 : ℝ) ^ (s + 1) = 3 * 3 ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h3m1 : (3 : ℝ) ^ (s - 1) = 3 ^ s / 3 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
  have h3m2 : (3 : ℝ) ^ (s - 2) = 3 ^ s / 9 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_two]; norm_num; ring
  have h3s_ne : (3 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
  have t_Dbb : Tendsto Dbb atTop (𝓝 (s * (s + 1) / 3 ^ (s + 1))) :=
    (((hM1_lim.2.const_mul ((s + 1) / Real.Gamma s)).sub
      (hM0_lim.2.const_mul (s * (s + 1) / Real.Gamma s))).congr
      (fun γ ↦ by dsimp [Dbb]; ring)).trans_eq
      (by congr 1; rw [hGs1, h3p1]; field_simp [hG_pos.ne', h3s_ne]; ring)
  have t_Dbg : Tendsto Dbg atTop (𝓝 (s / 3 ^ s)) :=
    (((hM0_lim.2.const_mul (s / Real.Gamma s)).sub
      (hJ0_lim.2.const_mul (s / Real.Gamma s))).congr
      (fun γ ↦ by dsimp [Dbg]; ring)).trans_eq
      (by congr 1; rw [h3m1]; field_simp [hG_pos.ne', h3s_ne]; ring)
  have t_Dgg : Tendsto Dgg atTop (𝓝 (9 / 3 ^ (s + 1))) :=
    (((hJ0_lim.2.const_mul (Real.Gamma s)⁻¹).add
      (hK0_lim.2.const_mul (Real.Gamma s)⁻¹)).congr (fun γ ↦ by dsimp [Dgg]; ring)).trans_eq
      (by congr 1; rw [h3p1, h3m1, h3m2]; field_simp [hG_pos.ne', h3s_ne]; ring)
  have hnum_t := (((t_Abb.mul ((t_Abbg.mul t_Dgg).sub (t_Abgg.mul t_Dbg))).sub
    (t_Abg.mul ((t_Abbb.mul t_Dgg).sub (t_Abgg.mul t_Dbb)))).add
    (t_Agg.mul ((t_Abbb.mul t_Dbg).sub (t_Abbg.mul t_Dbb)))).neg
  have hden_t := ((t_Abb.mul t_Agg).sub (t_Abg.pow 2)).pow 2 |>.const_mul 2
  have hden_val : 2 * (s * (s + 1) * 1 - s ^ 2) ^ 2 = 2 * s ^ 2 := by ring
  refine (hnum_t.div hden_t (by rw [hden_val]; positivity)).trans_eq ?_
  congr 1; rw [hden_val, h3p1]; field_simp [hs_pos.ne', h3s_ne]; ring

/-! ### High-temperature curvature sign classification -/

/-- For $0 \le \alpha < 1/2$ and $D/\sigma > 0$, the thermodynamic curvature is strictly positive at
sufficiently high temperature / small fugacity ($\gamma > 0$ large, $z = e^{-\gamma}$ small),
corresponding to Bose-like attractive statistical interactions (`BPT.tex:413,447`). -/
theorem curvature_pos_large_gamma {D sigma alpha : ℝ} (ha0 : 0 ≤ alpha) (ha1 : alpha < 1 / 2)
    (hDs : 0 < D / sigma) :
    ∃ γ > 0, inPhiDomain alpha γ ∧
      0 < alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ) := by
  have hlim : 0 < (D / sigma + 1) * (1 - 2 * alpha) / 2 ^ (D / sigma + 2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_curvature_large_gamma (alpha :=
      alpha) (by linarith) hDs).eventually (lt_mem_nhds hlim))
  let γ : ℝ := max M 1
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨γ, hγ_pos, ha0.eq_or_lt.elim (fun h ↦ h ▸ Or.inr (Or.inl ⟨rfl, hγ_pos⟩))
    fun h ↦ Or.inl ⟨h, by linarith⟩, hM γ (le_max_left _ _)⟩

/-- For $1/2 \le \alpha \le 1$ and $D/\sigma > 0$, the thermodynamic curvature is strictly
negative at sufficiently high temperature / small fugacity ($\gamma > 0$ large, $z = e^{-\gamma}$
small), corresponding to Fermi-like repulsive statistical interactions (`BPT.tex:413`). -/
theorem curvature_neg_large_gamma {D sigma alpha : ℝ} (ha0 : 1 / 2 ≤ alpha) (ha1 : alpha ≤ 1)
    (hDs : 0 < D / sigma) :
    ∃ γ > 0, inPhiDomain alpha γ ∧
      alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ) < 0 := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0_lt
  · have hlim : -2 * (D / sigma + 1) / 3 ^ (D / sigma + 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by linarith))
        (Real.rpow_pos_of_pos (by norm_num) _)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_exp_mul_curvature_half_large_gamma hDs).eventually (gt_mem_nhds hlim))
    have hR := hM (max M 1) (le_max_left _ _)
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), Or.inl ⟨by norm_num, ha1⟩,
      lt_of_not_ge fun h ↦ hR.not_ge (mul_nonneg (Real.exp_pos _).le h)⟩
  · have hlim : (D / sigma + 1) * (1 - 2 * alpha) / 2 ^ (D / sigma + 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (Real.rpow_pos_of_pos (by norm_num) _)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_curvature_large_gamma (alpha := alpha) ha1 hDs).eventually (gt_mem_nhds hlim))
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), Or.inl ⟨by linarith, ha1⟩,
      hM (max M 1) (le_max_left _ _)⟩

end Papers.arxiv_2511_02546
