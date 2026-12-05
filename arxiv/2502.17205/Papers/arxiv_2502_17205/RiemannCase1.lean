module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ElementaryWaves
public import Papers.arxiv_2502_17205.Diagonalization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riemann Problem Intermediate States and Case 1 ($J_1 + R_2 + J_3 + S_4/R_4$)

This module formalizes the shared intermediate-state parameterization (`case 1 relations`) and
Case 1 of the Riemann problem in Section 5.2 (`subsubsec: 5.1.1`, `eq: 5.2J`–`eq: 5.2`) of
Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
perfectly soluble anti-surfactant* (`arXiv:2502.17205`, DOI `10.1137/25m1736992`).

## Main declarations

* `riemannULStar`, `riemannUMStar`, `riemannURStar`: intermediate states
  $\mathbf{U}_L^*, \mathbf{U}_M^*, \mathbf{U}_R^*$ parameterized by $g_M^*$.
* `case1_intermediate_relations`, `riemannULStar_mem_inStateSpace`,
  `riemannUMStar_mem_inStateSpace_iff`, `riemannURStar_mem_inStateSpace_iff`: $J_1$/$J_3$ wave
  connections and exact admissibility characterization in $\mathcal{U}$.
* `case1Func`, `case1GMin`, `case1Func_eq_zero_iff_riemannInv`: algebraic equation $F_1(g_M^*) = 0$
  (`eq: 5.2`) and exact evaluation at $g_L$ and $g_{\min}$.
* `Case1Admissible`, `case1GMStar`, `case1_exists_unique_root`,
  `case1Admissible_iff_exists_root`: sharp admissibility threshold
  $2(f_R b_R)^{3/4} < \eta_L$, existence and uniqueness of $g_M^*$ in
  $(\sqrt{f_R b_R g_L / q_L}, g_L]$, and connection
  $\mathbf{U}_L^* \xrightarrow{R_2} \mathbf{U}_M^*$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### Shared intermediate-state parameterization (`case 1 relations`) -/

/-- Left intermediate state $\mathbf{U}_L^*(\mathbf{U}_L, \mathbf{U}_R) =
\left(\sqrt{\frac{f_L b_L f_R}{b_R}}, \sqrt{\frac{f_L b_L b_R}{f_R}}, g_L, q_L\right)^\top$
(`case 1 relations`). -/
def riemannULStar (UL UR : State) : State :=
  mkState (Real.sqrt (UL 0 * UL 1 * UR 0 / UR 1))
    (Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0)) (UL 2) (UL 3)

lemma riemannULStar_def (UL UR : State) :
    riemannULStar UL UR = mkState (Real.sqrt (UL 0 * UL 1 * UR 0 / UR 1))
      (Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0)) (UL 2) (UL 3) := by
  unfold riemannULStar; rfl

@[simp] lemma riemannULStar_zero (UL UR : State) :
    riemannULStar UL UR 0 = Real.sqrt (UL 0 * UL 1 * UR 0 / UR 1) := by simp [riemannULStar]
@[simp] lemma riemannULStar_one (UL UR : State) :
    riemannULStar UL UR 1 = Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0) := by simp [riemannULStar]
@[simp] lemma riemannULStar_two (UL UR : State) : riemannULStar UL UR 2 = UL 2 := by
  simp [riemannULStar]
@[simp] lemma riemannULStar_three (UL UR : State) : riemannULStar UL UR 3 = UL 3 := by
  simp [riemannULStar]

/-- Middle intermediate state $\mathbf{U}_M^*(\mathbf{U}_L, \mathbf{U}_R, g_M) =
\left(f_R, b_R, g_M, g_M \frac{q_L}{g_L}\right)^\top$ (`case 1 relations`). -/
def riemannUMStar (UL UR : State) (gM : ℝ) : State :=
  mkState (UR 0) (UR 1) gM (gM * (UL 3 / UL 2))

lemma riemannUMStar_def (UL UR : State) (gM : ℝ) :
    riemannUMStar UL UR gM = mkState (UR 0) (UR 1) gM (gM * (UL 3 / UL 2)) := by
  unfold riemannUMStar; rfl

@[simp] lemma riemannUMStar_zero (UL UR : State) (gM : ℝ) : riemannUMStar UL UR gM 0 = UR 0 := by
  simp [riemannUMStar]
@[simp] lemma riemannUMStar_one (UL UR : State) (gM : ℝ) : riemannUMStar UL UR gM 1 = UR 1 := by
  simp [riemannUMStar]
@[simp] lemma riemannUMStar_two (UL UR : State) (gM : ℝ) : riemannUMStar UL UR gM 2 = gM := by
  simp [riemannUMStar]
@[simp] lemma riemannUMStar_three (UL UR : State) (gM : ℝ) :
    riemannUMStar UL UR gM 3 = gM * (UL 3 / UL 2) := by simp [riemannUMStar]

/-- Right intermediate state $\mathbf{U}_R^*(\mathbf{U}_L, \mathbf{U}_R, g_M) =
\left(f_R, b_R, g_M \sqrt{\frac{q_L g_R}{g_L q_R}},
  g_M \sqrt{\frac{q_L q_R}{g_L g_R}}\right)^\top$ (`case 1 relations`). -/
def riemannURStar (UL UR : State) (gM : ℝ) : State :=
  mkState (UR 0) (UR 1)
    (gM * Real.sqrt ((UL 3 * UR 2) / (UL 2 * UR 3)))
    (gM * Real.sqrt ((UL 3 * UR 3) / (UL 2 * UR 2)))

lemma riemannURStar_def (UL UR : State) (gM : ℝ) :
    riemannURStar UL UR gM = mkState (UR 0) (UR 1)
      (gM * Real.sqrt ((UL 3 * UR 2) / (UL 2 * UR 3)))
      (gM * Real.sqrt ((UL 3 * UR 3) / (UL 2 * UR 2))) := by
  unfold riemannURStar; rfl

@[simp] lemma riemannURStar_zero (UL UR : State) (gM : ℝ) : riemannURStar UL UR gM 0 = UR 0 := by
  simp [riemannURStar]
@[simp] lemma riemannURStar_one (UL UR : State) (gM : ℝ) : riemannURStar UL UR gM 1 = UR 1 := by
  simp [riemannURStar]
@[simp] lemma riemannURStar_two (UL UR : State) (gM : ℝ) :
    riemannURStar UL UR gM 2 = gM * Real.sqrt ((UL 3 * UR 2) / (UL 2 * UR 3)) := by
  simp [riemannURStar]
@[simp] lemma riemannURStar_three (UL UR : State) (gM : ℝ) :
    riemannURStar UL UR gM 3 = gM * Real.sqrt ((UL 3 * UR 3) / (UL 2 * UR 2)) := by
  simp [riemannURStar]

lemma riemannULStar_prod_zero_one {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    riemannULStar UL UR 0 * riemannULStar UL UR 1 = UL 0 * UL 1 := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨hfL, hbL, _, _, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  have hfR0 : UR 0 ≠ 0 := hfR.ne'; have hbR0 : UR 1 ≠ 0 := hbR.ne'
  simp only [riemannULStar_zero, riemannULStar_one]
  rw [← Real.sqrt_mul (by positivity), show UL 0 * UL 1 * UR 0 / UR 1 *
    (UL 0 * UL 1 * UR 1 / UR 0) = (UL 0 * UL 1) ^ 2 by field_simp,
    Real.sqrt_sq (mul_pos hfL hbL).le]

lemma riemannULStar_div_zero_one {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    riemannULStar UL UR 0 / riemannULStar UL UR 1 = UR 0 / UR 1 := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨hfL, hbL, _, _, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  have hfR0 : UR 0 ≠ 0 := hfR.ne'; have hbR0 : UR 1 ≠ 0 := hbR.ne'
  simp only [riemannULStar_zero, riemannULStar_one]
  rw [← Real.sqrt_div (by positivity), show UL 0 * UL 1 * UR 0 / UR 1 /
    (UL 0 * UL 1 * UR 1 / UR 0) = (UR 0 / UR 1) ^ 2 by field_simp,
    Real.sqrt_sq (div_pos hfR hbR).le]

lemma riemannUMStar_prod_two_three (UL UR : State) (gM : ℝ) :
    riemannUMStar UL UR gM 2 * riemannUMStar UL UR gM 3 = gM ^ 2 * (UL 3 / UL 2) := by
  simp only [riemannUMStar_two, riemannUMStar_three]; ring

lemma riemannURStar_prod_two_three {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    riemannURStar UL UR gM 2 * riemannURStar UL UR gM 3 = gM ^ 2 * (UL 3 / UL 2) := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, _⟩; rcases hUR with ⟨_, _, hgR, hqR, _⟩
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hgR0 : UR 2 ≠ 0 := hgR.ne'
  have hqR0 : UR 3 ≠ 0 := hqR.ne'
  simp only [riemannURStar_two, riemannURStar_three]
  rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity)]
  have hsq : (UL 3 * UR 2) / (UL 2 * UR 3) * ((UL 3 * UR 3) / (UL 2 * UR 2)) =
      (UL 3 / UL 2) ^ 2 := by field_simp
  rw [hsq, Real.sqrt_sq (div_pos hqL hgL).le]; ring

lemma riemannURStar_div_three_two {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) {gM : ℝ} (hgM : gM ≠ 0) :
    riemannURStar UL UR gM 3 / riemannURStar UL UR gM 2 = UR 3 / UR 2 := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, _⟩; rcases hUR with ⟨_, _, hgR, hqR, _⟩
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hqL0 : UL 3 ≠ 0 := hqL.ne'
  have hgR0 : UR 2 ≠ 0 := hgR.ne'; have hqR0 : UR 3 ≠ 0 := hqR.ne'
  simp only [riemannURStar_two, riemannURStar_three]
  rw [mul_div_mul_left _ _ hgM, ← Real.sqrt_div (by positivity)]
  have hsq : (UL 3 * UR 3) / (UL 2 * UR 2) / ((UL 3 * UR 2) / (UL 2 * UR 3)) =
      (UR 3 / UR 2) ^ 2 := by field_simp
  rw [hsq, Real.sqrt_sq (div_pos hqR hgR).le]

/-- Intermediate-wave contact connections $J_1(\mathbf{U}_L, \mathbf{U}_L^*)$ and
$J_3(\mathbf{U}_M^*, \mathbf{U}_R^*)$ (`eq: 5.2J`). -/
theorem case1_intermediate_relations {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    InContact1Curve UL (riemannULStar UL UR) ∧
      InContact3Curve (riemannUMStar UL UR gM) (riemannURStar UL UR gM) := by
  refine ⟨?_, ?_⟩
  · rw [inContact1Curve_iff]
    exact ⟨riemannULStar_prod_zero_one hUL hUR, riemannULStar_two UL UR, riemannULStar_three UL UR⟩
  · rw [inContact3Curve_iff]
    refine ⟨by simp, by simp, ?_⟩
    rw [riemannURStar_prod_two_three hUL hUR gM, riemannUMStar_prod_two_three UL UR gM]

/-- The left intermediate state $\mathbf{U}_L^*$ always belongs to $\mathcal{U}$ for
$\mathbf{U}_L, \mathbf{U}_R \in \mathcal{U}$. -/
theorem riemannULStar_mem_inStateSpace {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) : InStateSpace (riemannULStar UL UR) := by
  have hprod := riemannULStar_prod_zero_one hUL hUR
  rw [inStateSpace_iff] at hUL hUR ⊢
  rcases hUL with ⟨hfL, hbL, hgL, hqL, hfbgL⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  simp only [riemannULStar_zero, riemannULStar_one, riemannULStar_two,
    riemannULStar_three] at hprod ⊢
  exact ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity), hgL, hqL,
    by rwa [hprod]⟩

private lemma sqrt_thresh_lt_iff {a gM : ℝ} (ha : 0 < a) :
    Real.sqrt a < gM ↔ 0 < gM ∧ a < gM ^ 2 := by
  constructor
  · intro hlt
    have hgM : 0 < gM := lt_of_le_of_lt (Real.sqrt_nonneg a) hlt
    have hsq : Real.sqrt a ^ 2 < gM ^ 2 := by nlinarith [Real.sqrt_nonneg a]
    exact ⟨hgM, by rwa [Real.sq_sqrt ha.le] at hsq⟩
  · rintro ⟨hgM, hlt⟩; rw [← Real.sqrt_sq hgM.le]; exact Real.sqrt_lt_sqrt ha.le hlt

/-- Admissibility of $\mathbf{U}_M^*$ in $\mathcal{U}$ holds if and only if
$\sqrt{f_R b_R g_L / q_L} < g_M$. -/
theorem riemannUMStar_mem_inStateSpace_iff {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    InStateSpace (riemannUMStar UL UR gM) ↔
      Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < gM := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  rw [inStateSpace_iff, sqrt_thresh_lt_iff (by positivity)]
  simp only [riemannUMStar_zero, riemannUMStar_one, riemannUMStar_two, riemannUMStar_three]
  have hmul : gM * (gM * (UL 3 / UL 2)) = gM ^ 2 * UL 3 / UL 2 := by ring
  constructor
  · rintro ⟨_, _, hgM, _, hlt⟩; rw [hmul, lt_div_iff₀ hgL] at hlt
    exact ⟨hgM, (div_lt_iff₀ hqL).mpr hlt⟩
  · rintro ⟨hgM, hlt⟩; refine ⟨hfR, hbR, hgM, mul_pos hgM (div_pos hqL hgL), ?_⟩
    rw [hmul, lt_div_iff₀ hgL]; exact (div_lt_iff₀ hqL).mp hlt

/-- Admissibility of $\mathbf{U}_R^*$ in $\mathcal{U}$ holds if and only if
$\sqrt{f_R b_R g_L / q_L} < g_M$. -/
theorem riemannURStar_mem_inStateSpace_iff {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    InStateSpace (riemannURStar UL UR gM) ↔
      Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < gM := by
  have hprod := riemannURStar_prod_two_three hUL hUR gM
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, _⟩; rcases hUR with ⟨hfR, hbR, hgR, hqR, _⟩
  have hs1 : 0 < Real.sqrt ((UL 3 * UR 2) / (UL 2 * UR 3)) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt ((UL 3 * UR 3) / (UL 2 * UR 2)) := Real.sqrt_pos.mpr (by positivity)
  rw [inStateSpace_iff, sqrt_thresh_lt_iff (by positivity)]
  simp only [riemannURStar_zero, riemannURStar_one, hprod]
  constructor
  · rintro ⟨_, _, hgR', _, hlt⟩; simp only [riemannURStar_two] at hgR'
    rw [mul_div_assoc', lt_div_iff₀ hgL] at hlt
    exact ⟨(mul_pos_iff_of_pos_right hs1).mp hgR', (div_lt_iff₀ hqL).mpr hlt⟩
  · rintro ⟨hgM, hlt⟩
    refine ⟨hfR, hbR, by simp only [riemannURStar_two]; positivity,
      by simp only [riemannURStar_three]; positivity, ?_⟩
    rw [mul_div_assoc', lt_div_iff₀ hgL]; exact (div_lt_iff₀ hqL).mp hlt

lemma riemannULStar_riemannInv4 {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) : riemannInv4 (riemannULStar UL UR) = riemannInv4 UL := by
  simp only [riemannInv4_apply, riemannULStar_two, riemannULStar_three,
    riemannULStar_prod_zero_one hUL hUR]

/-! ### Case 1 algebraic equation $F_1(g_M^*)$ (`eq: 5.2`) -/

/-- Nonlinear function $F_1(g_M^*) = (g_M^*)^2 q_L - \sqrt{g_M^* g_L}(f_L b_L + g_L q_L) +
f_R b_R g_L$ whose zero determines $g_M^*$ in Case 1 (`eq: 5.2`). -/
def case1Func (UL UR : State) (gM : ℝ) : ℝ :=
  gM ^ 2 * UL 3 - Real.sqrt (gM * UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) + UR 0 * UR 1 * UL 2

lemma case1Func_def (UL UR : State) (gM : ℝ) :
    case1Func UL UR gM =
      gM ^ 2 * UL 3 - Real.sqrt (gM * UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) +
        UR 0 * UR 1 * UL 2 := by unfold case1Func; rfl

/-- Minimum location $g_{\min} = \left(\frac{\sqrt{g_L}(f_L b_L + g_L q_L)}{4 q_L}\right)^{2/3}$
of $F_1$ on $(0, \infty)$ (`subsubsec: 5.1.1`). -/
def case1GMin (UL : State) : ℝ :=
  (Real.sqrt (UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) / (4 * UL 3)) ^ (2 / 3 : ℝ)

lemma case1GMin_def (UL : State) :
    case1GMin UL =
      (Real.sqrt (UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) / (4 * UL 3)) ^ (2 / 3 : ℝ) := by
  unfold case1GMin; rfl

theorem case1GMin_pos {UL : State} (hUL : InStateSpace UL) : 0 < case1GMin UL := by
  rw [inStateSpace_iff] at hUL; rcases hUL with ⟨hfL, hbL, hgL, hqL, _⟩
  rw [case1GMin_def]; exact Real.rpow_pos_of_pos (by positivity) _

theorem case1GMin_lt_gL {UL : State} (hUL : InStateSpace UL) : case1GMin UL < UL 2 := by
  rw [inStateSpace_iff] at hUL
  rcases hUL with ⟨hfL, hbL, hgL, hqL, _⟩
  have hc_pos : 0 < Real.sqrt (UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) / (4 * UL 3) := by positivity
  rw [case1GMin_def]
  have h1 : Real.sqrt (UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) / (4 * UL 3) <
      UL 2 ^ (3 / 2 : ℝ) := by
    have hpow : UL 2 ^ (3 / 2 : ℝ) = Real.sqrt (UL 2) * UL 2 := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hgL,
        Real.rpow_one]
    rw [hpow, div_lt_iff₀ (by positivity)]
    have hlt2 : UL 0 * UL 1 + UL 2 * UL 3 < 4 * UL 2 * UL 3 := by linarith [mul_pos hgL hqL]
    calc Real.sqrt (UL 2) * (UL 0 * UL 1 + UL 2 * UL 3)
        < Real.sqrt (UL 2) * (4 * UL 2 * UL 3) :=
          mul_lt_mul_of_pos_left hlt2 (Real.sqrt_pos.mpr hgL)
      _ = Real.sqrt (UL 2) * UL 2 * (4 * UL 3) := by ring
  have h2 := Real.rpow_lt_rpow hc_pos.le h1 (by norm_num : (0 : ℝ) < 2 / 3)
  rwa [← Real.rpow_mul hgL.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
    Real.rpow_one] at h2

theorem case1Func_at_gL {UL UR : State} (hUL : InStateSpace UL) :
    case1Func UL UR (UL 2) = UL 2 * (UR 0 * UR 1 - UL 0 * UL 1) := by
  rw [inStateSpace_iff] at hUL
  rw [case1Func_def, Real.sqrt_mul_self hUL.2.2.1.le]; ring

theorem case1Func_at_gL_nonneg {UL UR : State} (hUL : InStateSpace UL)
    (hle : UL 0 * UL 1 ≤ UR 0 * UR 1) : 0 ≤ case1Func UL UR (UL 2) := by
  rw [case1Func_at_gL hUL]; rw [inStateSpace_iff] at hUL
  exact mul_nonneg hUL.2.2.1.le (sub_nonneg.mpr hle)

theorem case1Func_at_gMin {UL UR : State} (hUL : InStateSpace UL) :
    case1Func UL UR (case1GMin UL) =
      UL 2 * (UR 0 * UR 1 - 3 * (riemannInv4 UL / 4) ^ (4 / 3 : ℝ)) := by
  rw [inStateSpace_iff] at hUL; rcases hUL with ⟨hfL, hbL, hgL, hqL, _⟩
  set S : ℝ := UL 0 * UL 1 + UL 2 * UL 3
  set c : ℝ := Real.sqrt (UL 2) * S / (4 * UL 3)
  have hqL0 : UL 3 ≠ 0 := hqL.ne'; have hvL : 0 < UL 2 * UL 3 := mul_pos hgL hqL
  have hS : 0 < S := by positivity
  have hc : 0 < c := by positivity
  have hsqrt_gMin : Real.sqrt (case1GMin UL * UL 2) = Real.sqrt (UL 2) * c ^ (1 / 3 : ℝ) := by
    rw [case1GMin_def, Real.sqrt_mul (Real.rpow_nonneg hc.le _), mul_comm]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]; norm_num
  have hgMin_sq : case1GMin UL ^ 2 = c ^ (4 / 3 : ℝ) := by
    rw [case1GMin_def, ← Real.rpow_natCast (c ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hc.le]; norm_num
  have hc43 : c ^ (4 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hc, Real.rpow_one]
  have hcomb : case1GMin UL ^ 2 * UL 3 - Real.sqrt (case1GMin UL * UL 2) * S =
      -3 * UL 3 * c ^ (4 / 3 : ℝ) := by
    have h4qc : 4 * UL 3 * c = Real.sqrt (UL 2) * S := by dsimp [c]; field_simp
    rw [hgMin_sq, hsqrt_gMin, show Real.sqrt (UL 2) * c ^ (1 / 3 : ℝ) * S =
      c ^ (1 / 3 : ℝ) * (Real.sqrt (UL 2) * S) by ring, ← h4qc, hc43]; ring
  have heta : c = (riemannInv4 UL / 4) * (UL 2 ^ (3 / 4 : ℝ) * UL 3 ^ (-3 / 4 : ℝ)) := by
    rw [riemannInv4_apply]
    have hq_exp : UL 3 ^ (1 / 4 : ℝ) / UL 3 = UL 3 ^ (-3 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (UL 3), ← Real.rpow_add hqL]; norm_num
    have hr1 : UL 2 ^ (1 / 2 : ℝ) * (UL 2 * UL 3) ^ (1 / 4 : ℝ) / UL 3 =
        UL 2 ^ (3 / 4 : ℝ) * UL 3 ^ (-3 / 4 : ℝ) := by
      rw [Real.mul_rpow hgL.le hqL.le,
        show UL 2 ^ (1 / 2 : ℝ) * (UL 2 ^ (1 / 4 : ℝ) * UL 3 ^ (1 / 4 : ℝ)) / UL 3 =
          (UL 2 ^ (1 / 2 : ℝ) * UL 2 ^ (1 / 4 : ℝ)) * (UL 3 ^ (1 / 4 : ℝ) / UL 3) by ring,
        ← Real.rpow_add hgL, hq_exp]; norm_num
    dsimp [c, S]; rw [Real.sqrt_eq_rpow, ← hr1]
    have hvr : (UL 2 * UL 3) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvL _).ne'; field_simp
  have hc_pow : 3 * UL 3 * c ^ (4 / 3 : ℝ) =
      UL 2 * (3 * (riemannInv4 UL / 4) ^ (4 / 3 : ℝ)) := by
    have heta_pos : 0 < riemannInv4 UL / 4 := by rw [riemannInv4_apply]; positivity
    rw [heta, Real.mul_rpow heta_pos.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hgL.le _) (Real.rpow_nonneg hqL.le _),
      ← Real.rpow_mul hgL.le, ← Real.rpow_mul hqL.le,
      show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num,
      show (-3 / 4 : ℝ) * (4 / 3 : ℝ) = -1 by norm_num, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  rw [case1Func_def]; dsimp [S] at hcomb; linarith

theorem case1Func_at_gMin_le_zero {UL UR : State} (hUL : InStateSpace UL) :
    case1Func UL UR (case1GMin UL) ≤ 0 ↔
      UR 0 * UR 1 ≤ 3 * (riemannInv4 UL / 4) ^ (4 / 3 : ℝ) := by
  rw [case1Func_at_gMin hUL]; rw [inStateSpace_iff] at hUL
  have hgL : 0 < UL 2 := hUL.2.2.1
  exact ⟨fun hle ↦ by linarith [nonpos_of_mul_nonpos_right hle hgL],
    fun hle ↦ mul_nonpos_of_nonneg_of_nonpos hgL.le (sub_nonpos.mpr hle)⟩

private lemma case1Func_factor {UL UR : State} (hUL : InStateSpace UL) {gM : ℝ} (hgM : 0 < gM) :
    let vM := gM ^ 2 * UL 3 / UL 2
    case1Func UL UR gM =
      UL 2 * vM ^ (1 / 4 : ℝ) * ((UR 0 * UR 1 + vM) / vM ^ (1 / 4 : ℝ) - riemannInv4 UL) := by
  rw [inStateSpace_iff] at hUL; rcases hUL with ⟨_, _, hgL, hqL, _⟩
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hqL0 : UL 3 ≠ 0 := hqL.ne'
  dsimp only; set vM := gM ^ 2 * UL 3 / UL 2
  have hvL : 0 < UL 2 * UL 3 := mul_pos hgL hqL; have hvM : 0 < vM := by positivity
  have hqM : vM ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvM _).ne'
  have hqL4 : (UL 2 * UL 3) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvL _).ne'
  have hratio : vM ^ (1 / 4 : ℝ) / (UL 2 * UL 3) ^ (1 / 4 : ℝ) =
      Real.sqrt (gM * UL 2) / UL 2 := by
    have hv_eq : vM = (gM / UL 2) ^ 2 * (UL 2 * UL 3) := by dsimp [vM]; field_simp
    rw [hv_eq, Real.mul_rpow (sq_nonneg _) hvL.le, ← Real.rpow_natCast (gM / UL 2) 2,
      ← Real.rpow_mul (div_pos hgM hgL).le, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, mul_div_cancel_right₀ _ hqL4, Real.sqrt_div hgM.le,
      Real.sqrt_mul hgM.le]
    have hs0 : Real.sqrt (UL 2) ≠ 0 := (Real.sqrt_pos.mpr hgL).ne'
    calc Real.sqrt gM / Real.sqrt (UL 2)
        = (Real.sqrt gM * Real.sqrt (UL 2)) / (Real.sqrt (UL 2) ^ 2) := by field_simp
      _ = Real.sqrt gM * Real.sqrt (UL 2) / UL 2 := by rw [Real.sq_sqrt hgL.le]
  calc case1Func UL UR gM
      = UL 2 * (UR 0 * UR 1 + vM) -
          UL 2 * (Real.sqrt (gM * UL 2) / UL 2) * (UL 0 * UL 1 + UL 2 * UL 3) := by
        rw [case1Func_def]; dsimp [vM]; field_simp; ring
    _ = UL 2 * vM ^ (1 / 4 : ℝ) *
          ((UR 0 * UR 1 + vM) / vM ^ (1 / 4 : ℝ) - riemannInv4 UL) := by
        rw [← hratio, riemannInv4_apply]; field_simp

/-- Equivalence between $F_1(g_M) = 0$ (`eq: 5.2`) and invariance of the 2-Riemann invariant
$\eta = (fb + gq)/(gq)^{1/4}$ across $\mathbf{U}_L^* \to \mathbf{U}_M^*$ (`eq: 5.2R`). -/
theorem case1Func_eq_zero_iff_riemannInv {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) {gM : ℝ} (hgM : 0 < gM) :
    case1Func UL UR gM = 0 ↔
      riemannInv4 (riemannULStar UL UR) = riemannInv4 (riemannUMStar UL UR gM) := by
  have hUL' := hUL; rw [inStateSpace_iff] at hUL'
  have hgL : 0 < UL 2 := hUL'.2.2.1; have hqL : 0 < UL 3 := hUL'.2.2.2.1
  have hfac : UL 2 * (gM ^ 2 * UL 3 / UL 2) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
  rw [case1Func_factor hUL hgM, mul_eq_zero, or_iff_right hfac, sub_eq_zero,
    riemannULStar_riemannInv4 hUL hUR]
  have hprod :
      riemannUMStar UL UR gM 2 * riemannUMStar UL UR gM 3 = gM ^ 2 * UL 3 / UL 2 := by
    rw [riemannUMStar_prod_two_three UL UR gM]; ring
  rw [riemannInv4_apply (riemannUMStar UL UR gM)]
  simp only [riemannUMStar_zero, riemannUMStar_one, hprod]
  exact eq_comm

/-! ### Sharp Case 1 admissibility, unique root $g_M^*$, and $R_2$ connection -/

/-- Sharp Case 1 admissibility condition: $f_L b_L \le f_R b_R$ and
$2(f_R b_R)^{3/4} < \eta_L = (f_L b_L + g_L q_L)/(g_L q_L)^{1/4}$. -/
def Case1Admissible (UL UR : State) : Prop :=
  UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ 2 * (UR 0 * UR 1) ^ (3 / 4 : ℝ) < riemannInv4 UL

lemma case1Admissible_iff (UL UR : State) :
    Case1Admissible UL UR ↔
      UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ 2 * (UR 0 * UR 1) ^ (3 / 4 : ℝ) < riemannInv4 UL := by
  unfold Case1Admissible; rfl

theorem case1Admissible_uR_lt_vL {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hAdm : Case1Admissible UL UR) :
    UR 0 * UR 1 < UL 2 * UL 3 := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, hqL, hfbL⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  have huR : 0 < UR 0 * UR 1 := mul_pos hfR hbR; have hvL : 0 < UL 2 * UL 3 := mul_pos hgL hqL
  have h1 : riemannInv4 UL < 2 * (UL 2 * UL 3) ^ (3 / 4 : ℝ) := by
    rw [riemannInv4_apply, div_lt_iff₀ (Real.rpow_pos_of_pos hvL _)]
    have hmul : (UL 2 * UL 3) ^ (3 / 4 : ℝ) * (UL 2 * UL 3) ^ (1 / 4 : ℝ) = UL 2 * UL 3 := by
      rw [← Real.rpow_add hvL]; norm_num
    linarith
  have hpow : (UR 0 * UR 1) ^ (3 / 4 : ℝ) < (UL 2 * UL 3) ^ (3 / 4 : ℝ) := by linarith [hAdm.2]
  by_contra hge; push Not at hge
  exact not_lt_of_ge (Real.rpow_le_rpow hvL.le hge (by norm_num)) hpow

theorem case1Func_at_gMin_neg_of_case1Admissible {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hAdm : Case1Admissible UL UR) :
    case1Func UL UR (case1GMin UL) < 0 := by
  rw [case1Func_at_gMin hUL]; rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨_, _, hgL, _, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  have huR : 0 < UR 0 * UR 1 := mul_pos hfR hbR
  have h1 : (1 / 2 : ℝ) ^ (4 / 3 : ℝ) * (UR 0 * UR 1) < (riemannInv4 UL / 4) ^ (4 / 3 : ℝ) := by
    have hpow : (1 / 2 * (UR 0 * UR 1) ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) =
        (1 / 2 : ℝ) ^ (4 / 3 : ℝ) * (UR 0 * UR 1) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg huR.le _), ← Real.rpow_mul huR.le]
      norm_num
    rw [← hpow]
    exact Real.rpow_lt_rpow (by positivity) (by linarith [hAdm.2]) (by norm_num)
  have hpow : (1 / 3 : ℝ) < (1 / 2 : ℝ) ^ (4 / 3 : ℝ) := by
    by_contra hle; push Not at hle
    have hcube : ((1 / 2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by gcongr
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)] at hcube
    norm_num at hcube
  have h4 : UR 0 * UR 1 < (3 * (1 / 2 : ℝ) ^ (4 / 3 : ℝ)) * (UR 0 * UR 1) :=
    lt_mul_of_one_lt_left huR (by linarith)
  exact mul_neg_of_pos_of_neg hgL (sub_neg.mpr (by linarith))

/-- Unique Case 1 intermediate depth $g_M^* = \sqrt{v_M^* g_L / q_L}$ where
$v_M^* = \mathrm{solveV}(f_R b_R, \eta_L)$. -/
def case1GMStar (UL UR : State) : ℝ :=
  Real.sqrt (solveV (UR 0 * UR 1) (riemannInv4 UL) * UL 2 / UL 3)

lemma case1GMStar_def (UL UR : State) :
    case1GMStar UL UR = Real.sqrt (solveV (UR 0 * UR 1) (riemannInv4 UL) * UL 2 / UL 3) := by
  unfold case1GMStar; rfl

private lemma phi_lt_of_lt {u v1 v2 : ℝ} (hu : 0 < u) (hv1 : u ≤ v1) (hlt : v1 < v2) :
    (u + v1) / v1 ^ (1 / 4 : ℝ) < (u + v2) / v2 ^ (1 / 4 : ℝ) := by
  have hv1p : 0 < v1 := lt_of_lt_of_le hu hv1; have hv2p : 0 < v2 := lt_trans hv1p hlt
  set a := u ^ (1 / 4 : ℝ); set c1 := v1 ^ (1 / 4 : ℝ); set c2 := v2 ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _; have hc1 : 0 < c1 := Real.rpow_pos_of_pos hv1p _
  have hc2 : 0 < c2 := Real.rpow_pos_of_pos hv2p _
  have hac1 : a ≤ c1 := Real.rpow_le_rpow hu.le hv1 (by norm_num)
  have hc12 : c1 < c2 := Real.rpow_lt_rpow hv1p.le hlt (by norm_num)
  have ha4 : a ^ 4 = u := by rw [← Real.rpow_natCast a 4, ← Real.rpow_mul hu.le]; norm_num
  have h14 : c1 ^ 4 = v1 := by rw [← Real.rpow_natCast c1 4, ← Real.rpow_mul hv1p.le]; norm_num
  have h24 : c2 ^ 4 = v2 := by rw [← Real.rpow_natCast c2 4, ← Real.rpow_mul hv2p.le]; norm_num
  rw [div_lt_div_iff₀ hc1 hc2, ← ha4, ← h14, ← h24]
  have hprod : a ^ 4 < c1 * c2 * (c1 ^ 2 + c1 * c2 + c2 ^ 2) := by
    have ha2 : a ^ 2 ≤ c1 * c2 := by nlinarith
    have hsum : a ^ 2 < c1 ^ 2 + c1 * c2 + c2 ^ 2 := by nlinarith
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ (c1 * c2) * a ^ 2 := by gcongr
      _ < (c1 * c2) * (c1 ^ 2 + c1 * c2 + c2 ^ 2) := mul_lt_mul_of_pos_left hsum (by positivity)
  have hfac : (a ^ 4 + c2 ^ 4) * c1 - (a ^ 4 + c1 ^ 4) * c2 =
      (c2 - c1) * (c1 * c2 * (c1 ^ 2 + c1 * c2 + c2 ^ 2) - a ^ 4) := by ring
  linarith [mul_pos (sub_pos.mpr hc12) (sub_pos.mpr hprod)]

/-- Existence, bounds, $R_2$ connection, and admissibility in $\mathcal{U}$ for `case1GMStar`
under `Case1Admissible`. -/
theorem case1GMStar_spec {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hAdm : Case1Admissible UL UR) :
    Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < case1GMStar UL UR ∧
      case1GMStar UL UR ≤ UL 2 ∧
      case1Func UL UR (case1GMStar UL UR) = 0 ∧
      InStateSpace (riemannUMStar UL UR (case1GMStar UL UR)) ∧
      InStateSpace (riemannURStar UL UR (case1GMStar UL UR)) ∧
      InRarefaction2Curve (riemannULStar UL UR) (riemannUMStar UL UR (case1GMStar UL UR)) := by
  have hUL' := hUL; have hUR' := hUR; rw [inStateSpace_iff] at hUL' hUR'
  rcases hUL' with ⟨_, _, hgL, hqL, _⟩; rcases hUR' with ⟨hfR, hbR, _, _, _⟩
  have huR : 0 < UR 0 * UR 1 := mul_pos hfR hbR
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hqL0 : UL 3 ≠ 0 := hqL.ne'
  obtain ⟨huv, heta⟩ := solveV_spec huR hAdm.2
  set vM := solveV (UR 0 * UR 1) (riemannInv4 UL)
  have hvM_pos : 0 < vM := lt_trans huR huv
  have hgt_thresh : Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < case1GMStar UL UR := by
    rw [case1GMStar_def]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right huv hgL) hqL)
  have hgM_pos : 0 < case1GMStar UL UR := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt_thresh
  have hvM_le_vL : vM ≤ UL 2 * UL 3 := by
    by_contra hlt; push Not at hlt
    have hphi := phi_lt_of_lt huR (case1Admissible_uR_lt_vL hUL hUR hAdm).le hlt
    rw [heta, riemannInv4_apply] at hphi
    have hr_pos : 0 < (UL 2 * UL 3) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (mul_pos hgL hqL) _
    linarith [(div_lt_div_iff_of_pos_right hr_pos).mp hphi, hAdm.1]
  have hle_gL : case1GMStar UL UR ≤ UL 2 := by
    rw [case1GMStar_def]; nth_rw 2 [← Real.sqrt_sq hgL.le]
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ hqL]; nlinarith
  have hprodM : riemannUMStar UL UR (case1GMStar UL UR) 2 *
      riemannUMStar UL UR (case1GMStar UL UR) 3 = vM := by
    rw [riemannUMStar_prod_two_three UL UR _, case1GMStar_def, Real.sq_sqrt (by positivity)]
    dsimp [vM]; field_simp
  have hR2 : InRarefaction2Curve (riemannULStar UL UR)
      (riemannUMStar UL UR (case1GMStar UL UR)) := by
    rw [inRarefaction2Curve_iff]
    refine ⟨by simp [(riemannULStar_div_zero_one hUL hUR).symm], ?_, ?_, ?_⟩
    · simp only [riemannUMStar_two, riemannUMStar_three, riemannULStar_two, riemannULStar_three]
      have hgM0 : case1GMStar UL UR ≠ 0 := hgM_pos.ne'; field_simp
    · simp only [riemannUMStar_zero, riemannUMStar_one, hprodM, riemannULStar_two,
        riemannULStar_three, riemannULStar_prod_zero_one hUL hUR]
      rwa [← riemannInv4_apply UL]
    · simp only [riemannUMStar_zero, riemannUMStar_one]
      rw [riemannULStar_prod_zero_one hUL hUR]; exact hAdm.1
  have hzero : case1Func UL UR (case1GMStar UL UR) = 0 := by
    rw [case1Func_eq_zero_iff_riemannInv hUL hUR hgM_pos, riemannULStar_riemannInv4 hUL hUR,
      riemannInv4_apply (riemannUMStar UL UR (case1GMStar UL UR))]
    simp only [riemannUMStar_zero, riemannUMStar_one, hprodM]; exact heta.symm
  exact ⟨hgt_thresh, hle_gL, hzero,
    (riemannUMStar_mem_inStateSpace_iff hUL hUR _).mpr hgt_thresh,
    (riemannURStar_mem_inStateSpace_iff hUL hUR _).mpr hgt_thresh, hR2⟩

theorem case1GMStar_unique {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hAdm : Case1Admissible UL UR) {gM : ℝ}
    (hgt : Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < gM) (hzero : case1Func UL UR gM = 0) :
    gM = case1GMStar UL UR := by
  have hUL' := hUL; have hUR' := hUR; rw [inStateSpace_iff] at hUL' hUR'
  rcases hUL' with ⟨_, _, hgL, hqL, _⟩; rcases hUR' with ⟨hfR, hbR, _, _, _⟩
  have huR : 0 < UR 0 * UR 1 := mul_pos hfR hbR
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hqL0 : UL 3 ≠ 0 := hqL.ne'
  obtain ⟨hgM, hsq⟩ := (sqrt_thresh_lt_iff (by positivity)).mp hgt
  set vM := gM ^ 2 * UL 3 / UL 2
  have huv : UR 0 * UR 1 < vM := by dsimp [vM]; rw [lt_div_iff₀ hgL]; exact (div_lt_iff₀ hqL).mp hsq
  have heq : (UR 0 * UR 1 + vM) / vM ^ (1 / 4 : ℝ) = riemannInv4 UL := by
    have hprodM : riemannUMStar UL UR gM 2 * riemannUMStar UL UR gM 3 = vM := by
      rw [riemannUMStar_prod_two_three UL UR gM]; ring
    have hinv := (case1Func_eq_zero_iff_riemannInv hUL hUR hgM).mp hzero
    rw [riemannULStar_riemannInv4 hUL hUR, riemannInv4_apply (riemannUMStar UL UR gM)] at hinv
    simp only [riemannUMStar_zero, riemannUMStar_one, hprodM] at hinv; exact hinv.symm
  rw [case1GMStar_def, solveV_unique huR hAdm.2 huv heq,
    show vM * UL 2 / UL 3 = gM ^ 2 by dsimp [vM]; field_simp, Real.sqrt_sq hgM.le]

/-- Existence and uniqueness of the Case 1 root $g_M^* \in (\sqrt{f_R b_R g_L / q_L}, g_L]$
under `Case1Admissible`. -/
theorem case1_exists_unique_root {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hAdm : Case1Admissible UL UR) :
    ∃! gM : ℝ, Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < gM ∧ gM ≤ UL 2 ∧
      case1Func UL UR gM = 0 := by
  have hs := case1GMStar_spec hUL hUR hAdm
  exact ⟨case1GMStar UL UR, ⟨hs.1, hs.2.1, hs.2.2.1⟩,
    fun gM ⟨hgt, _, hzero⟩ ↦ case1GMStar_unique hUL hUR hAdm hgt hzero⟩

/-- Sharp characterization: an admissible intermediate state $\mathbf{U}_M^* \in \mathcal{U}$
connected to $\mathbf{U}_L^*$ via $R_2$ exists if and only if `Case1Admissible UL UR` holds. -/
theorem case1Admissible_iff_exists_root {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    Case1Admissible UL UR ↔
      ∃ gM : ℝ, InStateSpace (riemannUMStar UL UR gM) ∧
        InRarefaction2Curve (riemannULStar UL UR) (riemannUMStar UL UR gM) := by
  constructor
  · intro hAdm; have hs := case1GMStar_spec hUL hUR hAdm
    exact ⟨case1GMStar UL UR, hs.2.2.2.1, hs.2.2.2.2.2⟩
  · rintro ⟨gM, hUM, hR2⟩
    rw [inRarefaction2Curve_iff] at hR2; rcases hR2 with ⟨_, _, heta, hle⟩
    rw [riemannULStar_prod_zero_one hUL hUR] at hle
    simp only [riemannUMStar_zero, riemannUMStar_one] at hle
    have hW := riemannInvMap_mem_inRiemannSpace hUM; rw [inRiemannSpace_iff] at hW
    simp only [riemannInvMap_one, riemannInvMap_three, riemannInv2_apply,
      riemannUMStar_zero, riemannUMStar_one] at hW
    have hetaL : riemannInv4 (riemannUMStar UL UR gM) = riemannInv4 UL := by
      rw [← riemannULStar_riemannInv4 hUL hUR, riemannInv4_apply, riemannInv4_apply]; exact heta
    rw [hetaL] at hW; exact ⟨hle, hW.2.2.2⟩

end Papers.arxiv_2502_17205
