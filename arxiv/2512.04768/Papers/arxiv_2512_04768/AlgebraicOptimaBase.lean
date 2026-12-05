module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Algebraic Optima Primitives, Sharp Radius $r_0$, and Theorem C/D Majorants

This module collects the shared numerical bounds on $\sqrt{17}$, polynomial derivative and
monotonicity root-isolation lemmas, quotient-extrema theorems, the quadratic factor $L_a$, the
critical Bohr–Rogosinski derivative radius $r_0 = (\sqrt{17} - 3) / 4$, and the radial majorants
and sharpness estimates for Theorems C and D under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_04768.sqrt17_bounds`, `Papers.arxiv_2512_04768.sqrt17_pows`,
  `Papers.arxiv_2512_04768.term_bounds_nonneg`,
  `Papers.arxiv_2512_04768.term_bounds_nonpos`,
  `Papers.arxiv_2512_04768.sqrt_one_sub_sq_le`,
  `Papers.arxiv_2512_04768.inv_sqrt_eight_le`,
  `Papers.arxiv_2512_04768.inv_sqrt_three_le`: rational and square-root inequalities.
- `Papers.arxiv_2512_04768.hasDerivAt_poly12`,
  `Papers.arxiv_2512_04768.existsUnique_and_bounds_of_strictMonoOn`,
  `Papers.arxiv_2512_04768.existsUnique_and_bounds_of_strictAntiOn`,
  `Papers.arxiv_2512_04768.strictAntiOn_Icc_of_hasDerivAt_neg`,
  `Papers.arxiv_2512_04768.quotient_optima`,
  `Papers.arxiv_2512_04768.div_ge_at_stationary_of_deriv_sign`,
  `Papers.arxiv_2512_04768.sub_mul_nonneg_of_quot_stationary`: polynomial derivative, root
  isolation, and quotient-extrema calculus lemmas.
- `Papers.arxiv_2512_04768.polyL`, `Papers.arxiv_2512_04768.polyL_pos`: shared quadratic
  factor $L_a = Q_{10}(a)$ appearing in Theorems 2.1 and 2.2.
- `Papers.arxiv_2512_04768.bohrRogosinskiSharpRadius`,
  `Papers.arxiv_2512_04768.bohrRogosinskiDerivNoQuadMajorant`,
  `Papers.arxiv_2512_04768.bohrRogosinskiDerivMajorant`: critical derivative radius
  $r_0 = (\sqrt{17} - 3)/4$ and Theorem C/D radial majorants and sharpness bounds.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1 (Theorems C and D): `bohrRogosinskiSharpRadius`,
  `bohrRogosinskiDerivNoQuadMajorant`, `bohrRogosinskiDerivMajorant`,
  `bohrRogosinskiDerivMajorant_le_one`, `one_lt_bohrRogosinskiDerivNoQuadMajorant_of_gt`,
  `one_lt_bohrRogosinskiDerivMajorant_of_gt`.
- Section 2 (Theorems 2.1 and 2.2 proofs): `polyL`, `polyL_pos`,
  `existsUnique_and_bounds_of_strictAntiOn`, `sub_mul_nonneg_of_quot_stationary`.
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Numerical, Square-Root, and Monotonicity Helpers -/

/-- High-precision rational Pell bounds for $\sqrt{17}$ (accurate to $25$ decimal places). -/
theorem sqrt17_bounds :
    335241141044 / 81307919681 < Real.sqrt 17 ∧
      Real.sqrt 17 < 2723199198753 / 660472819768 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Power-reduction identities for $s = \sqrt{17}$ up to degree $8$. -/
theorem sqrt17_pows :
    let s := Real.sqrt 17
    s ^ 2 = 17 ∧ s ^ 3 = 17 * s ∧ s ^ 4 = 289 ∧ s ^ 5 = 289 * s ∧
      s ^ 6 = 4913 ∧ s ^ 7 = 4913 * s ∧ s ^ 8 = 83521 := by
  intro s
  have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨hs2, by linear_combination s * hs2, by linear_combination (s ^ 2 + 17) * hs2,
    by linear_combination (s ^ 3 + 17 * s) * hs2,
    by linear_combination (s ^ 4 + 17 * s ^ 2 + 289) * hs2,
    by linear_combination (s ^ 5 + 17 * s ^ 3 + 289 * s) * hs2,
    by linear_combination (s ^ 6 + 17 * s ^ 4 + 289 * s ^ 2 + 4913) * hs2⟩

/-- Termwise monotonicity bounds for `c * t ^ k` when `0 ≤ c` and `0 ≤ lo ≤ t ≤ hi`. -/
theorem term_bounds_nonneg {c lo t hi : ℝ} (hc : 0 ≤ c) (hlo0 : 0 ≤ lo) (hlo : lo ≤ t)
    (hhi : t ≤ hi) (k : ℕ) :
    c * lo ^ k ≤ c * t ^ k ∧ c * t ^ k ≤ c * hi ^ k :=
  ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo0 hlo k) hc,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlo0.trans hlo) hhi k) hc⟩

/-- Termwise monotonicity bounds for `c * t ^ k` when `c ≤ 0` and `0 ≤ lo ≤ t ≤ hi`. -/
theorem term_bounds_nonpos {c lo t hi : ℝ} (hc : c ≤ 0) (hlo0 : 0 ≤ lo) (hlo : lo ≤ t)
    (hhi : t ≤ hi) (k : ℕ) :
    c * hi ^ k ≤ c * t ^ k ∧ c * t ^ k ≤ c * lo ^ k :=
  ⟨mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (hlo0.trans hlo) hhi k) hc,
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hlo0 hlo k) hc⟩

/-- Upper quadratic tangent bound $\sqrt{1 - a^2} \le 1 - a^2 / 2$ on $[0, 1]$. -/
theorem sqrt_one_sub_sq_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.sqrt (1 - a ^ 2) ≤ 1 - a ^ 2 / 2 :=
  Real.sqrt_le_iff.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (a ^ 2)]⟩

/-- Rational upper bound $1 / \sqrt{8} \le 17 / 48$. -/
theorem inv_sqrt_eight_le : (1 : ℝ) / Real.sqrt 8 ≤ 17 / 48 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (48 / 17 : ℝ) ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- Rational upper bound $1 / \sqrt{3} \le 97 / 168$. -/
theorem inv_sqrt_three_le : (1 : ℝ) / Real.sqrt 3 ≤ 97 / 168 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (168 / 97 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-! ### Polynomial Derivatives, Root Isolation, and Quotient-Extrema Lemmas -/

/-- Derivative of a general degree-`12` real polynomial. -/
theorem hasDerivAt_poly12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : ℝ) :
    HasDerivAt
      (fun t ↦ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 +
        c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7 + c8 * t ^ 8 + c9 * t ^ 9 +
        c10 * t ^ 10 + c11 * t ^ 11 + c12 * t ^ 12)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 +
        6 * c6 * x ^ 5 + 7 * c7 * x ^ 6 + 8 * c8 * x ^ 7 + 9 * c9 * x ^ 8 +
        10 * c10 * x ^ 9 + 11 * c11 * x ^ 10 + 12 * c12 * x ^ 11) x := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c0) 0 x := hasDerivAt_const x c0
  have h1 := (hasDerivAt_id' x).const_mul c1
  have h2 := (hasDerivAt_pow 2 x).const_mul c2
  have h3 := (hasDerivAt_pow 3 x).const_mul c3
  have h4 := (hasDerivAt_pow 4 x).const_mul c4
  have h5 := (hasDerivAt_pow 5 x).const_mul c5
  have h6 := (hasDerivAt_pow 6 x).const_mul c6
  have h7 := (hasDerivAt_pow 7 x).const_mul c7
  have h8 := (hasDerivAt_pow 8 x).const_mul c8
  have h9 := (hasDerivAt_pow 9 x).const_mul c9
  have h10 := (hasDerivAt_pow 10 x).const_mul c10
  have h11 := (hasDerivAt_pow 11 x).const_mul c11
  have h12 := (hasDerivAt_pow 12 x).const_mul c12
  convert ((((((((((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7).fun_add h8).fun_add h9).fun_add h10).fun_add
    h11).fun_add h12) using 1
  norm_num; ring

/-- Root existence, uniqueness on `(0, 1)`, and rational bracketing `(lo, hi)` for a function
strictly increasing on `[0, c]` and positive on `[c, 1)`. -/
theorem existsUnique_and_bounds_of_strictMonoOn {g : ℝ → ℝ} {c lo hi : ℝ}
    (hcont : ContinuousOn g (Icc 0 c)) (hmono : StrictMonoOn g (Icc 0 c))
    (hc1 : c ≤ 1) (hlo0 : 0 ≤ lo) (hlohi : lo < hi) (hhic : hi ≤ c)
    (hglo : g lo < 0) (hghi : 0 < g hi) (htail : ∀ t ∈ Ico c 1, 0 < g t) :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ g t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → g t = 0 → lo < t ∧ t < hi := by
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc hlohi.le (hcont.mono (Icc_subset_Icc hlo0 hhic)) ⟨hglo.le, hghi.le⟩
  have hr_gt : lo < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_eq; linarith
  have hr_lt : r < hi := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_eq; linarith
  have hr_Ioo : r ∈ Ioo 0 1 := ⟨hlo0.trans_lt hr_gt, hr_lt.trans_le (hhic.trans hc1)⟩
  have hr_Icc : r ∈ Icc 0 c := ⟨hlo0.trans hr_gt.le, hr_lt.le.trans hhic⟩
  have huniq : ∀ t : ℝ, t ∈ Ioo 0 1 → g t = 0 → t = r := by
    intro t ht hgt
    have htc : t < c := by
      by_contra hge
      push Not at hge
      linarith [htail t ⟨hge, ht.2⟩]
    exact hmono.injOn ⟨ht.1.le, htc.le⟩ hr_Icc (hgt.trans hr_eq.symm)
  exact ⟨⟨r, ⟨hr_Ioo, hr_eq⟩, fun t ht ↦ huniq t ht.1 ht.2⟩,
    fun t ht hgt ↦ (huniq t ht hgt) ▸ ⟨hr_gt, hr_lt⟩⟩

/-- Root existence, uniqueness on `(0, 1)`, and rational bracketing `(lo, hi)` for a continuous
function strictly decreasing on `[0, 1]`. -/
theorem existsUnique_and_bounds_of_strictAntiOn {g : ℝ → ℝ} {lo hi : ℝ}
    (hcont : ContinuousOn g (Icc 0 1)) (hanti : StrictAntiOn g (Icc 0 1))
    (hlo0 : 0 ≤ lo) (hlohi : lo < hi) (hhi1 : hi ≤ 1)
    (hglo : 0 < g lo) (hghi : g hi < 0) :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ g t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → g t = 0 → lo < t ∧ t < hi := by
  have h := existsUnique_and_bounds_of_strictMonoOn (g := fun t ↦ -g t)
    hcont.neg hanti.neg le_rfl hlo0 hlohi hhi1 (by linarith) (by linarith)
    (fun _ ht ↦ absurd ht.1 ht.2.not_ge)
  simpa only [neg_eq_zero] using h

/-- A differentiable function on `ℝ` with strictly negative derivative on `[0, 1]` is strictly
decreasing on `[0, 1]`. -/
theorem strictAntiOn_Icc_of_hasDerivAt_neg {g g' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hneg : ∀ t ∈ Icc (0 : ℝ) 1, g' t < 0) :
    StrictAntiOn g (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn ?_
  intro t ht
  rw [(hderiv t).deriv]
  exact hneg t (interior_subset ht)

/-- Combined rational enclosure and global minimum certificate for a quotient $P / R = N / D$ on
`[0, 1)` attained at an interior stationary point $r \in (lo, hi) \subset (0, 1)$. -/
theorem quotient_optima {P R N D dN dD : ℝ → ℝ} {r lo hi mid L U : ℝ}
    (hr : r ∈ Ioo 0 1) (hlo0 : 0 ≤ lo) (hlor : lo < r) (hrhi : r < hi) (hhi1 : hi < 1)
    (hmid : mid ∈ Ico 0 1)
    (hR_pos : ∀ a ∈ Ico 0 1, 0 < R a)
    (hD_pos : ∀ a ∈ Ico 0 1, 0 < D a)
    (hPR : ∀ a ∈ Ico 0 1, P a / R a = N a / D a)
    (hN_cont : ContinuousOn N (Ico 0 1)) (hD_cont : ContinuousOn D (Ico 0 1))
    (hN_deriv : ∀ a ∈ Ioo 0 1, HasDerivAt N (dN a) a)
    (hD_deriv : ∀ a ∈ Ioo 0 1, HasDerivAt D (dD a) a)
    (hleft : ∀ a ∈ Ioo 0 r, dN a * D a - N a * dD a ≤ 0)
    (hright : ∀ a ∈ Ioo r 1, 0 ≤ dN a * D a - N a * dD a)
    (hderiv_ge : ∀ a ∈ Ioo lo r, -(1 / 10 : ℝ) ≤ (dN a * D a - N a * dD a) / D a ^ 2)
    (hL : L < N lo / D lo - (1 / 10 : ℝ) * (hi - lo))
    (hU : N mid / D mid < U) :
    (L < N r / D r ∧ N r / D r < U) ∧
      (∀ a ∈ Ico 0 1, 0 ≤ P a - (N r / D r) * R a) ∧
      (P r - (N r / D r) * R r = 0) := by
  let Q : ℝ → ℝ := fun a ↦ N a / D a
  have hQ_cont : ContinuousOn Q (Ico 0 1) :=
    hN_cont.div hD_cont fun a ha ↦ (hD_pos a ha).ne'
  have hQ_deriv : ∀ a ∈ Ioo 0 1,
      HasDerivAt Q ((dN a * D a - N a * dD a) / D a ^ 2) a := fun a ha ↦
    (hN_deriv a ha).div (hD_deriv a ha) (hD_pos a ⟨ha.1.le, ha.2⟩).ne'
  have hanti : AntitoneOn Q (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (hQ_cont.mono (Icc_subset_Ico_right hr.2)) ?_ ?_
    · rw [interior_Icc]
      exact fun a ha ↦ (hQ_deriv a ⟨ha.1, ha.2.trans hr.2⟩).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      rw [(hQ_deriv a ⟨ha.1, ha.2.trans hr.2⟩).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hleft a ha) (sq_nonneg _)
  have hmono : MonotoneOn Q (Ico r 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico r 1)
      (hQ_cont.mono (Ico_subset_Ico_left hr.1.le)) ?_ ?_
    · rw [interior_Ico]
      exact fun a ha ↦ (hQ_deriv a ⟨hr.1.trans ha.1, ha.2⟩).differentiableAt.differentiableWithinAt
    · intro a ha
      rw [interior_Ico] at ha
      rw [(hQ_deriv a ⟨hr.1.trans ha.1, ha.2⟩).deriv]
      exact div_nonneg (hright a ha) (sq_nonneg _)
  have hmin : ∀ a ∈ Ico 0 1, Q r ≤ Q a := fun a ha ↦ by
    rcases le_or_gt a r with har | hra
    · exact hanti ⟨ha.1, har⟩ ⟨hr.1.le, le_rfl⟩ har
    · exact hmono ⟨le_rfl, hr.2⟩ ⟨hra.le, ha.2⟩ hra.le
  have hmvt_cont : ContinuousOn Q (Icc lo r) :=
    hQ_cont.mono ((Icc_subset_Icc_left hlo0).trans (Icc_subset_Ico_right (hrhi.trans hhi1)))
  have hmvt_diff : DifferentiableOn ℝ Q (interior (Icc lo r)) := by
    rw [interior_Icc]
    exact fun a ha ↦
      (hQ_deriv a ⟨hlo0.trans_lt ha.1, ha.2.trans hr.2⟩).differentiableAt.differentiableWithinAt
  have hmvt : -(1 / 10 : ℝ) * (r - lo) ≤ Q r - Q lo := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc lo r) hmvt_cont hmvt_diff ?_
      lo ⟨le_rfl, hlor.le⟩ r ⟨hlor.le, le_rfl⟩ hlor.le
    intro a ha
    rw [interior_Icc] at ha
    rw [(hQ_deriv a ⟨hlo0.trans_lt ha.1, ha.2.trans hr.2⟩).deriv]
    exact hderiv_ge a ha
  have hlow : L < Q r := by
    have h1 : -(1 / 10 : ℝ) * (hi - lo) ≤ -(1 / 10 : ℝ) * (r - lo) := by nlinarith
    linarith
  have hnonneg : ∀ a ∈ Ico 0 1, 0 ≤ P a - Q r * R a := fun a ha ↦ by
    have hle : Q r ≤ P a / R a := (hmin a ha).trans_eq (hPR a ha).symm
    linarith [(le_div_iff₀ (hR_pos a ha)).mp hle]
  have hroot : P r - Q r * R r = 0 := by
    have hr_co : r ∈ Ico 0 1 := ⟨hr.1.le, hr.2⟩
    rw [show Q r = P r / R r from (hPR r hr_co).symm, div_mul_cancel₀ _ (hR_pos r hr_co).ne',
      sub_self]
  exact ⟨⟨hlow, (hmin mid hmid).trans_lt hU⟩, hnonneg, hroot⟩

/-- Global minimum of a quotient $P / R$ on `[0, 1)` at a stationary point $a_0 \in (0, 1)$ where
the numerator of $(P / R)'$ is nonpositive on `[0, a_0]` and nonnegative on `[a_0, 1)`. -/
theorem div_ge_at_stationary_of_deriv_sign {P R P' R' : ℝ → ℝ} {a₀ : ℝ}
    (ha₀ : a₀ ∈ Ioo 0 1) (hP : ∀ a, HasDerivAt P (P' a) a) (hR : ∀ a, HasDerivAt R (R' a) a)
    (hRpos : ∀ a ∈ Ico 0 1, 0 < R a) (hle : ∀ a ∈ Icc 0 a₀, P' a * R a - P a * R' a ≤ 0)
    (hge : ∀ a ∈ Ico a₀ 1, 0 ≤ P' a * R a - P a * R' a) :
    ∀ a ∈ Ico 0 1, P a₀ / R a₀ ≤ P a / R a := by
  let Q : ℝ → ℝ := fun a ↦ P a / R a
  have hQd : ∀ a ∈ Ico 0 1, HasDerivAt Q ((P' a * R a - P a * R' a) / R a ^ 2) a := fun a ha ↦
    (hP a).div (hR a) (hRpos a ha).ne'
  have hanti : AntitoneOn Q (Icc 0 a₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a₀)
      (fun a ha ↦ (hQd a ⟨ha.1, ha.2.trans_lt ha₀.2⟩).continuousAt.continuousWithinAt)
      (fun a ha ↦ (hQd a ⟨(interior_subset ha).1,
        (interior_subset ha).2.trans_lt ha₀.2⟩).differentiableAt.differentiableWithinAt)
      fun a ha ↦ ?_
    have hs : a ∈ Icc 0 a₀ := interior_subset ha
    rw [(hQd a ⟨hs.1, hs.2.trans_lt ha₀.2⟩).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hle a hs) (sq_nonneg _)
  intro a ha
  rcases le_or_gt a a₀ with ha_le | ha_gt
  · exact hanti ⟨ha.1, ha_le⟩ ⟨ha₀.1.le, le_rfl⟩ ha_le
  · refine (monotoneOn_of_deriv_nonneg (convex_Icc a₀ a)
      (fun x hx ↦ (hQd x ⟨ha₀.1.le.trans hx.1, hx.2.trans_lt ha.2⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hQd x ⟨ha₀.1.le.trans (interior_subset hx).1,
        (interior_subset hx).2.trans_lt ha.2⟩).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_) ⟨le_rfl, ha_gt.le⟩ ⟨ha_gt.le, le_rfl⟩ ha_gt.le
    have hs : x ∈ Icc a₀ a := interior_subset hx
    rw [(hQd x ⟨ha₀.1.le.trans hs.1, hs.2.trans_lt ha.2⟩).deriv]
    exact div_nonneg (hge x ⟨hs.1, hs.2.trans_lt ha.2⟩) (sq_nonneg _)

/-- Global nonnegativity of $P - (P'(a_0) / R'(a_0)) R$ on `[0, 1)` from quotient stationary
monotonicity. -/
theorem sub_mul_nonneg_of_quot_stationary {P R P' R' : ℝ → ℝ} {a₀ : ℝ}
    (ha₀ : a₀ ∈ Ioo 0 1) (hP : ∀ a, HasDerivAt P (P' a) a) (hR : ∀ a, HasDerivAt R (R' a) a)
    (hRpos : ∀ a ∈ Ico 0 1, 0 < R a) (hR'ne : R' a₀ ≠ 0)
    (hstat : P' a₀ * R a₀ - P a₀ * R' a₀ = 0)
    (hle : ∀ a ∈ Icc 0 a₀, P' a * R a - P a * R' a ≤ 0)
    (hge : ∀ a ∈ Ico a₀ 1, 0 ≤ P' a * R a - P a * R' a) :
    ∀ a ∈ Ico 0 1, 0 ≤ P a - (P' a₀ / R' a₀) * R a := by
  have hmin := div_ge_at_stationary_of_deriv_sign ha₀ hP hR hRpos hle hge
  have hquot : P' a₀ / R' a₀ = P a₀ / R a₀ := by
    rw [div_eq_div_iff hR'ne (hRpos a₀ ⟨ha₀.1.le, ha₀.2⟩).ne']
    linarith
  intro a ha
  have hmul : (P' a₀ / R' a₀) * R a ≤ P a :=
    (le_div_iff₀ (hRpos a ha)).mp (hquot ▸ hmin a ha)
  linarith

/-! ### Shared Quadratic Multiplier $L_a$ and Derivative Radius $r_0$ -/

/-- Quadratic factor $L_a = Q_{10}(a)$ appearing in the weight multipliers of $A_3$ and $E_3$. -/
noncomputable def polyL (a : ℝ) : ℝ :=
  (3580 - 868 * Real.sqrt 17) + 4 * (-3187 + 773 * Real.sqrt 17) * a +
    (11351 - 2753 * Real.sqrt 17) * a ^ 2

/-- Evaluation formula for `polyL`. -/
@[simp]
theorem polyL_apply (a : ℝ) :
    polyL a = (3580 - 868 * Real.sqrt 17) + 4 * (-3187 + 773 * Real.sqrt 17) * a +
      (11351 - 2753 * Real.sqrt 17) * a ^ 2 := by
  rfl

/-- Positivity of `polyL a` for `0 ≤ a`. -/
theorem polyL_pos {a : ℝ} (ha : 0 ≤ a) : 0 < polyL a := by
  rw [polyL_apply]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have hc0 : 0 < 3580 - 868 * Real.sqrt 17 := by linarith
  have hc1 : 0 < 4 * (-3187 + 773 * Real.sqrt 17) := by linarith
  have hc2 : 0 < 11351 - 2753 * Real.sqrt 17 := by linarith
  nlinarith [sq_nonneg a]

/-- The critical Bohr–Rogosinski derivative radius $r_0 = (\sqrt{17} - 3) / 4$. -/
noncomputable def bohrRogosinskiSharpRadius : ℝ :=
  (Real.sqrt 17 - 3) / 4

/-- Definitional formula for `bohrRogosinskiSharpRadius`. -/
theorem bohrRogosinskiSharpRadius_def :
    bohrRogosinskiSharpRadius = (Real.sqrt 17 - 3) / 4 := by
  rfl

/-- `bohrRogosinskiSharpRadius` is strictly positive. -/
theorem bohrRogosinskiSharpRadius_pos : 0 < bohrRogosinskiSharpRadius := by
  rw [bohrRogosinskiSharpRadius_def]
  have h3 : (3 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `bohrRogosinskiSharpRadius` is strictly less than `1`. -/
theorem bohrRogosinskiSharpRadius_lt_one : bohrRogosinskiSharpRadius < 1 := by
  rw [bohrRogosinskiSharpRadius_def]
  have h5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Quadratic equation $2 r_0^2 + 3 r_0 - 1 = 0$ satisfied by `bohrRogosinskiSharpRadius`. -/
theorem bohrRogosinskiSharpRadius_sq_eq :
    2 * bohrRogosinskiSharpRadius ^ 2 + 3 * bohrRogosinskiSharpRadius - 1 = 0 := by
  rw [bohrRogosinskiSharpRadius_def]
  have hs2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * hs2

/-- Strict inequality $r_0 < \sqrt{2} - 1$. -/
theorem bohrRogosinskiSharpRadius_lt_sqrt_two_sub_one :
    bohrRogosinskiSharpRadius < Real.sqrt 2 - 1 := by
  rw [bohrRogosinskiSharpRadius_def]
  have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 17 + 1) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by nlinarith
  have hlt : Real.sqrt 17 + 1 < 4 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 17, Real.sqrt_nonneg 2]
  linarith

/-- Strict inequality $r_0 < 1 / \sqrt{2}$. -/
theorem bohrRogosinskiSharpRadius_lt_inv_sqrt_two :
    bohrRogosinskiSharpRadius < 1 / Real.sqrt 2 := by
  have h1 := bohrRogosinskiSharpRadius_lt_sqrt_two_sub_one
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 2 - 1 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ h2_pos]; nlinarith
  exact h1.trans hlt

/-- Numerical enclosure $0.28077 < r_0 < 0.28078$. -/
theorem bohrRogosinskiSharpRadius_bounds :
    0.28077 < bohrRogosinskiSharpRadius ∧ bohrRogosinskiSharpRadius < 0.28078 := by
  rw [bohrRogosinskiSharpRadius_def]
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  exact ⟨by linarith, by linarith⟩

/-! ### Theorem C and Theorem D Radial Majorants and Sharpness -/

/-- Theorem C radial majorant (without the refined quadratic area remainder $A(f_0, r)$). -/
noncomputable def bohrRogosinskiDerivNoQuadMajorant (a r : ℝ) : ℝ :=
  (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 +
    a * (1 - a ^ 2) * r ^ 2 / (1 - a * r)

/-- Definitional formula for `bohrRogosinskiDerivNoQuadMajorant`. -/
theorem bohrRogosinskiDerivNoQuadMajorant_def (a r : ℝ) :
    bohrRogosinskiDerivNoQuadMajorant a r =
      (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 +
        a * (1 - a ^ 2) * r ^ 2 / (1 - a * r) := by
  rfl

/-- Theorem D radial majorant (including the refined quadratic remainder $A(f_0, r)$). -/
noncomputable def bohrRogosinskiDerivMajorant (a r : ℝ) : ℝ :=
  (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 + (1 - a ^ 2) * r ^ 2 / (1 - r)

/-- Definitional formula for `bohrRogosinskiDerivMajorant`. -/
theorem bohrRogosinskiDerivMajorant_def (a r : ℝ) :
    bohrRogosinskiDerivMajorant a r =
      (r + a) / (1 + r * a) + r * (1 - a ^ 2) / (1 + a * r) ^ 2 +
        (1 - a ^ 2) * r ^ 2 / (1 - r) := by
  rfl

/-- Theorem C's radial majorant is bounded above by Theorem D's radial majorant on
`[0, 1] × [0, 1)`. -/
theorem bohrRogosinskiDerivNoQuadMajorant_le_bohrRogosinskiDerivMajorant
    {a r : ℝ} (ha : a ∈ Icc 0 1) (hr : r ∈ Ico 0 1) :
    bohrRogosinskiDerivNoQuadMajorant a r ≤ bohrRogosinskiDerivMajorant a r := by
  rw [bohrRogosinskiDerivNoQuadMajorant_def, bohrRogosinskiDerivMajorant_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1ar : 0 < 1 - a * r := by nlinarith [ha.1, ha.2, hr.1, hr.2]
  have hnum : 0 ≤ (1 - a ^ 2) * r ^ 2 := mul_nonneg (by nlinarith [ha.1, ha.2]) (sq_nonneg _)
  have hfrac : a / (1 - a * r) ≤ 1 / (1 - r) := by
    rw [div_le_div_iff₀ h1ar h1r]; nlinarith [ha.1, ha.2, hr.1]
  have hmul : a * (1 - a ^ 2) * r ^ 2 / (1 - a * r) ≤ (1 - a ^ 2) * r ^ 2 / (1 - r) := by
    calc a * (1 - a ^ 2) * r ^ 2 / (1 - a * r)
        = (a / (1 - a * r)) * ((1 - a ^ 2) * r ^ 2) := by ring
      _ ≤ (1 / (1 - r)) * ((1 - a ^ 2) * r ^ 2) := mul_le_mul_of_nonneg_right hfrac hnum
      _ = (1 - a ^ 2) * r ^ 2 / (1 - r) := by ring
  linarith

private lemma derivPart_mono_radius {a r₁ r₂ : ℝ} (ha : a ∈ Icc 0 1)
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    (r₁ + a) / (1 + r₁ * a) + r₁ * (1 - a ^ 2) / (1 + a * r₁) ^ 2 ≤
      (r₂ + a) / (1 + r₂ * a) + r₂ * (1 - a ^ 2) / (1 + a * r₂) ^ 2 := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h12
  have hd₁ : 1 + a * r₁ ≠ 0 := by nlinarith [ha.1]
  have hd₂ : 1 + a * r₂ ≠ 0 := by nlinarith [ha.1]
  have h1r₁a : 1 + r₁ * a = 1 + a * r₁ := by ring
  have h1r₂a : 1 + r₂ * a = 1 + a * r₂ := by ring
  have hden_ne : (1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hd₁) (pow_ne_zero 2 hd₂)
  have hdiff : ((r₂ + a) / (1 + r₂ * a) + r₂ * (1 - a ^ 2) / (1 + a * r₂) ^ 2) -
      ((r₁ + a) / (1 + r₁ * a) + r₁ * (1 - a ^ 2) / (1 + a * r₁) ^ 2) =
      (r₂ - r₁) * (1 - a ^ 2) * (2 + a * r₁ + a * r₂) /
        ((1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2) := by
    rw [h1r₁a, h1r₂a]
    refine (eq_div_iff hden_ne).mpr ?_
    have hm1 : (r₂ + a) / (1 + a * r₂) * ((1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2) =
        (r₂ + a) * (1 + a * r₁) ^ 2 * (1 + a * r₂) := by
      rw [div_mul_eq_mul_div, div_eq_iff hd₂]; ring
    have hm2 : r₂ * (1 - a ^ 2) / (1 + a * r₂) ^ 2 * ((1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2) =
        r₂ * (1 - a ^ 2) * (1 + a * r₁) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hd₂)]; ring
    have hm3 : (r₁ + a) / (1 + a * r₁) * ((1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2) =
        (r₁ + a) * (1 + a * r₁) * (1 + a * r₂) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hd₁]; ring
    have hm4 : r₁ * (1 - a ^ 2) / (1 + a * r₁) ^ 2 * ((1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2) =
        r₁ * (1 - a ^ 2) * (1 + a * r₂) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hd₁)]; ring
    rw [sub_mul, add_mul, add_mul, hm1, hm2, hm3, hm4]
    ring
  have hnum_nn : 0 ≤ (r₂ - r₁) * (1 - a ^ 2) * (2 + a * r₁ + a * r₂) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h12) (by nlinarith [ha.1, ha.2]))
      (by nlinarith [ha.1, hr₁])
  linarith [div_nonneg hnum_nn (by positivity : 0 ≤ (1 + a * r₁) ^ 2 * (1 + a * r₂) ^ 2)]

/-- Radial monotonicity of `bohrRogosinskiDerivMajorant` for `a ∈ [0, 1]` and `0 ≤ r₁ ≤ r₂ < 1`. -/
theorem bohrRogosinskiDerivMajorant_mono_radius {a r₁ r₂ : ℝ} (ha : a ∈ Icc 0 1)
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    bohrRogosinskiDerivMajorant a r₁ ≤ bohrRogosinskiDerivMajorant a r₂ := by
  rw [bohrRogosinskiDerivMajorant_def, bohrRogosinskiDerivMajorant_def]
  have hpart := derivPart_mono_radius ha hr₁ h12
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have htail : (1 - a ^ 2) * r₁ ^ 2 / (1 - r₁) ≤ (1 - a ^ 2) * r₂ ^ 2 / (1 - r₂) :=
    div_le_div₀ (mul_nonneg h1a2 (sq_nonneg r₂))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h12 2) h1a2)
      (sub_pos.mpr hr₂) (by linarith)
  linarith

/-- Upper bound `bohrRogosinskiDerivMajorant a r ≤ 1` on `[0, 1] × [0, r₀]`. -/
theorem bohrRogosinskiDerivMajorant_le_one {a r : ℝ} (ha : a ∈ Icc 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    bohrRogosinskiDerivMajorant a r ≤ 1 := by
  refine (bohrRogosinskiDerivMajorant_mono_radius ha hr.1 hr.2
    bohrRogosinskiSharpRadius_lt_one).trans ?_
  rw [bohrRogosinskiDerivMajorant_def, bohrRogosinskiSharpRadius_def]
  obtain ⟨hslo, hshi⟩ := sqrt17_bounds
  obtain ⟨hs2, hs3, hs4, _, _, _, _⟩ := sqrt17_pows
  have h7s : 7 - Real.sqrt 17 ≠ 0 := by linarith
  have h4a : 4 + (Real.sqrt 17 - 3) * a ≠ 0 := by nlinarith [ha.1]
  have h1r0 : 1 - (Real.sqrt 17 - 3) / 4 = (7 - Real.sqrt 17) / 4 := by ring
  have h1ar0 : 1 + a * ((Real.sqrt 17 - 3) / 4) = (4 + (Real.sqrt 17 - 3) * a) / 4 := by ring
  have h1r0a : 1 + ((Real.sqrt 17 - 3) / 4) * a = (4 + (Real.sqrt 17 - 3) * a) / 4 := by ring
  have hid : 1 - ((Real.sqrt 17 - 3) / 4 + a) / (1 + ((Real.sqrt 17 - 3) / 4) * a) -
      ((Real.sqrt 17 - 3) / 4) * (1 - a ^ 2) / (1 + a * ((Real.sqrt 17 - 3) / 4)) ^ 2 -
      (1 - a ^ 2) * ((Real.sqrt 17 - 3) / 4) ^ 2 / (1 - (Real.sqrt 17 - 3) / 4) =
      (1 - a) ^ 2 * ((312 - 72 * Real.sqrt 17) + (284 - 68 * Real.sqrt 17) * a +
        (322 - 78 * Real.sqrt 17) * a ^ 2) /
        ((7 - Real.sqrt 17) * (4 + (Real.sqrt 17 - 3) * a) ^ 2) := by
    rw [h1r0, h1ar0, h1r0a]
    field_simp [h7s, h4a]
    ring_nf
    simp only [hs2, hs3, hs4]
    ring
  have h7s_pos : 0 < 7 - Real.sqrt 17 := by linarith
  have hc0 : 0 < 312 - 72 * Real.sqrt 17 := by linarith
  have hc1 : 0 < 284 - 68 * Real.sqrt 17 := by linarith
  have hc2 : 0 < 322 - 78 * Real.sqrt 17 := by linarith
  have hnonneg : 0 ≤ (1 - a) ^ 2 *
      ((312 - 72 * Real.sqrt 17) + (284 - 68 * Real.sqrt 17) * a +
        (322 - 78 * Real.sqrt 17) * a ^ 2) /
      ((7 - Real.sqrt 17) * (4 + (Real.sqrt 17 - 3) * a) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [ha.1, sq_nonneg a])) (by positivity)
  linarith

/-- Upper bound `bohrRogosinskiDerivNoQuadMajorant a r ≤ 1` on `[0, 1] × [0, r₀]`. -/
theorem bohrRogosinskiDerivNoQuadMajorant_le_one {a r : ℝ} (ha : a ∈ Icc 0 1)
    (hr : r ∈ Icc 0 bohrRogosinskiSharpRadius) :
    bohrRogosinskiDerivNoQuadMajorant a r ≤ 1 :=
  (bohrRogosinskiDerivNoQuadMajorant_le_bohrRogosinskiDerivMajorant ha
    ⟨hr.1, hr.2.trans_lt bohrRogosinskiSharpRadius_lt_one⟩).trans
    (bohrRogosinskiDerivMajorant_le_one ha hr)

/-- For $r_0 < r < 1$, Theorem C's majorant `bohrRogosinskiDerivNoQuadMajorant a r` strictly
exceeds $1$ for all $a$ sufficiently close to $1^-$. -/
theorem one_lt_bohrRogosinskiDerivNoQuadMajorant_eventually {r : ℝ}
    (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ a₀ ∈ Ioo 0 1, ∀ a ∈ Ico a₀ 1, 1 < bohrRogosinskiDerivNoQuadMajorant a r := by
  let F : ℝ → ℝ := fun a ↦
    a ^ 4 * r ^ 4 + a ^ 3 * r ^ 4 + 2 * a ^ 3 * r ^ 3 + a ^ 2 * r ^ 3 +
      a ^ 2 * r ^ 2 + a * r + 2 * r - 1
  have hrpos : 0 < r := bohrRogosinskiSharpRadius_pos.trans hr0
  have hqpos : 0 < 2 * r ^ 2 + 3 * r - 1 := by
    have hsq := bohrRogosinskiSharpRadius_sq_eq
    nlinarith [bohrRogosinskiSharpRadius_pos]
  have hF1 : 0 < F 1 := by
    have hF1_eq : F 1 = (2 * r ^ 2 + 3 * r - 1) * (1 + r ^ 2) := by
      dsimp only [F]; ring
    rw [hF1_eq]
    exact mul_pos hqpos (by positivity)
  have hev : ∀ᶠ a in nhds (1 : ℝ), 0 < F a :=
    (by fun_prop : Continuous F).continuousAt.eventually (lt_mem_nhds hF1)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let a₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have ha₀_mem : a₀ ∈ Ioo 0 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨a₀, ha₀_mem, fun a ha ↦ ?_⟩
  have hdist : dist a 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha.2)]
    linarith [(le_max_right (1 / 2) (1 - δ / 2)).trans ha.1]
  have hFa : 0 < F a := hδ hdist
  have ha0 : 0 ≤ a := ha₀_mem.1.le.trans ha.1
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have h1ar_pos : 0 < 1 - a * r := by nlinarith
  have h1arp_pos : 0 < 1 + a * r := by positivity
  have h1ar : 1 - a * r ≠ 0 := h1ar_pos.ne'
  have h1arp : 1 + a * r ≠ 0 := h1arp_pos.ne'
  have hden_ne : (1 - a * r) * (1 + a * r) ^ 2 ≠ 0 := mul_ne_zero h1ar (pow_ne_zero 2 h1arp)
  have h1ra_eq : 1 + r * a = 1 + a * r := by ring
  have hid : bohrRogosinskiDerivNoQuadMajorant a r - 1 =
      (1 - a) * F a / ((1 - a * r) * (1 + a * r) ^ 2) := by
    rw [bohrRogosinskiDerivNoQuadMajorant_def, h1ra_eq]
    dsimp only [F]
    refine (eq_div_iff hden_ne).mpr ?_
    have hm1 : (r + a) / (1 + a * r) * ((1 - a * r) * (1 + a * r) ^ 2) =
        (r + a) * (1 - a * r) * (1 + a * r) := by
      rw [div_mul_eq_mul_div, div_eq_iff h1arp]; ring
    have hm2 : r * (1 - a ^ 2) / (1 + a * r) ^ 2 * ((1 - a * r) * (1 + a * r) ^ 2) =
        r * (1 - a ^ 2) * (1 - a * r) := by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h1arp)]; ring
    have hm3 : a * (1 - a ^ 2) * r ^ 2 / (1 - a * r) * ((1 - a * r) * (1 + a * r) ^ 2) =
        a * (1 - a ^ 2) * r ^ 2 * (1 + a * r) ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff h1ar]; ring
    rw [sub_mul, add_mul, add_mul, hm1, hm2, hm3]
    ring
  have hpos : 0 < (1 - a) * F a / ((1 - a * r) * (1 + a * r) ^ 2) :=
    div_pos (mul_pos h1a hFa) (mul_pos h1ar_pos (sq_pos_of_pos h1arp_pos))
  linarith

/-- Sharpness of Theorem C's majorant: for $r_0 < r < 1$, there exists $a \in [0, 1)$ with
`1 < bohrRogosinskiDerivNoQuadMajorant a r`. -/
theorem one_lt_bohrRogosinskiDerivNoQuadMajorant_of_gt {r : ℝ}
    (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ a ∈ Ico 0 1, 1 < bohrRogosinskiDerivNoQuadMajorant a r := by
  obtain ⟨a₀, ha₀, h⟩ := one_lt_bohrRogosinskiDerivNoQuadMajorant_eventually hr0 hr1
  exact ⟨a₀, ⟨ha₀.1.le, ha₀.2⟩, h a₀ ⟨le_rfl, ha₀.2⟩⟩

/-- For $r_0 < r < 1$, Theorem D's majorant `bohrRogosinskiDerivMajorant a r` strictly exceeds
$1$ for all $a$ sufficiently close to $1^-$. -/
theorem one_lt_bohrRogosinskiDerivMajorant_eventually {r : ℝ}
    (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ a₀ ∈ Ioo 0 1, ∀ a ∈ Ico a₀ 1, 1 < bohrRogosinskiDerivMajorant a r := by
  obtain ⟨a₀, ha₀, h⟩ := one_lt_bohrRogosinskiDerivNoQuadMajorant_eventually hr0 hr1
  refine ⟨a₀, ha₀, fun a ha ↦ (h a ha).trans_le ?_⟩
  exact bohrRogosinskiDerivNoQuadMajorant_le_bohrRogosinskiDerivMajorant
    ⟨ha₀.1.le.trans ha.1, ha.2.le⟩ ⟨(bohrRogosinskiSharpRadius_pos.trans hr0).le, hr1⟩

/-- Sharpness of Theorem D's majorant: for $r_0 < r < 1$, there exists $a \in [0, 1)$ with
`1 < bohrRogosinskiDerivMajorant a r`. -/
theorem one_lt_bohrRogosinskiDerivMajorant_of_gt {r : ℝ}
    (hr0 : bohrRogosinskiSharpRadius < r) (hr1 : r < 1) :
    ∃ a ∈ Ico 0 1, 1 < bohrRogosinskiDerivMajorant a r := by
  obtain ⟨a₀, ha₀, h⟩ := one_lt_bohrRogosinskiDerivMajorant_eventually hr0 hr1
  exact ⟨a₀, ⟨ha₀.1.le, ha₀.2⟩, h a₀ ⟨le_rfl, ha₀.2⟩⟩

end Papers.arxiv_2512_04768
