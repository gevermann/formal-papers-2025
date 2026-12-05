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
public import Papers.arxiv_2502_17205.ShockWaves
public import Papers.arxiv_2502_17205.RiemannCase1
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Riemann Problem Case 2 ($J_1 + S_2 + J_3 + S_4/R_4$)

This module formalizes Case 2 ($f_R b_R < f_L b_L$) of the Riemann problem in Section 5.2
(`subsubsec: 5.1.2`, `eq: 5.3J`–`eq: 5.3`) of Rahul Barthwal and Christian Rohde, *A hyperbolic
model for two-layer thin film flow with a perfectly soluble anti-surfactant*
(`arXiv:2502.17205`, DOI `10.1137/25m1736992`).

## Main declarations

* `case2Func`, `case2Func_eq_zero_iff_shock2`, `case2Func_eq_zero_iff_inShock2Curve`: cubic
  polynomial $F_2(g_M^*)$ (`eq: 5.3`) and its exact equivalence with the 2-shock relation $S_2$
  between $\mathbf{U}_L^*$ and $\mathbf{U}_M^*$.
* `case2Func_at_gL_neg`, `case2Func_strictMonoOn`: strict negativity at $g_L$ when
  $f_R b_R < f_L b_L$ and strict monotonicity on $[g_L, \infty)$.
* `case2GMStar`, `case2GMStar_spec`, `case2GMStar_unique`, `case2_exists_unique_root`: existence
  and uniqueness of the Case 2 root $g_M^* > g_L$, admissibility of $\mathbf{U}_M^*, \mathbf{U}_R^*$
  in $\mathcal{U}$, Rankine–Hugoniot jump, and Lax 2-shock entropy inequalities.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### Case 2 cubic equation $F_2(g_M^*)$ (`eq: 5.3`) -/

/-- Cubic polynomial $F_2(g_M^*) = q_L (g_M^*)^3 +
g_M^* g_L (f_R b_R - f_L b_L - \sqrt{f_L b_L f_R b_R}) -
g_L^2 (g_L q_L + f_L b_L - f_R b_R - \sqrt{f_L b_L f_R b_R})$ (`eq: 5.3`). -/
def case2Func (UL UR : State) (gM : ℝ) : ℝ :=
  UL 3 * gM ^ 3 +
    gM * UL 2 * (UR 0 * UR 1 - UL 0 * UL 1 - Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1)) -
    UL 2 ^ 2 *
      (UL 2 * UL 3 + UL 0 * UL 1 - UR 0 * UR 1 - Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1))

lemma case2Func_def (UL UR : State) (gM : ℝ) :
    case2Func UL UR gM =
      UL 3 * gM ^ 3 +
        gM * UL 2 * (UR 0 * UR 1 - UL 0 * UL 1 - Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1)) -
        UL 2 ^ 2 *
          (UL 2 * UL 3 + UL 0 * UL 1 - UR 0 * UR 1 - Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1)) := by
  unfold case2Func; rfl

private lemma shock2_denom_factor {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    let ULStar := riemannULStar UL UR
    ULStar 1 * (ULStar 0 ^ 2 + ULStar 0 * UR 0 + UR 0 ^ 2) =
      ULStar 0 * (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1) := by
  have hprod := riemannULStar_prod_zero_one hUL hUR
  have hdiv := riemannULStar_div_zero_one hUL hUR
  have hULStar := riemannULStar_mem_inStateSpace hUL hUR
  rw [inStateSpace_iff] at hUL hUR hULStar
  rcases hUL with ⟨hfL, hbL, _, _, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  rcases hULStar with ⟨hfS, hbS, _, _, _⟩
  have hfR0 : UR 0 ≠ 0 := hfR.ne'; have hbR0 : UR 1 ≠ 0 := hbR.ne'
  have hbS0 : riemannULStar UL UR 1 ≠ 0 := hbS.ne'
  have hcross1 : riemannULStar UL UR 1 * UR 0 = riemannULStar UL UR 0 * UR 1 := by
    have := (div_eq_div_iff hbS0 hbR0).mp hdiv; linarith
  have hcross2 : riemannULStar UL UR 1 * UR 0 = Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) := by
    simp only [riemannULStar_one]
    calc Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0) * UR 0
        = Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0) * Real.sqrt (UR 0 ^ 2) := by
          rw [Real.sqrt_sq hfR.le]
      _ = Real.sqrt (UL 0 * UL 1 * UR 1 / UR 0 * UR 0 ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) := by congr 1; field_simp
  calc riemannULStar UL UR 1 *
        (riemannULStar UL UR 0 ^ 2 + riemannULStar UL UR 0 * UR 0 + UR 0 ^ 2)
      = riemannULStar UL UR 0 * (riemannULStar UL UR 0 * riemannULStar UL UR 1) +
          riemannULStar UL UR 0 * (riemannULStar UL UR 1 * UR 0) +
          (riemannULStar UL UR 1 * UR 0) * UR 0 := by ring
    _ = riemannULStar UL UR 0 * (UL 0 * UL 1) +
          riemannULStar UL UR 0 * Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) +
          (riemannULStar UL UR 0 * UR 1) * UR 0 := by
        rw [hprod]; nth_rw 1 [hcross2]; rw [hcross1]
    _ = riemannULStar UL UR 0 *
          (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1) := by ring

/-- Exact algebraic identity linking the 2-shock jump relation $g_M^* = g_L + \Phi(\dots)$
to the cubic $F_2(g_M^*)$. -/
theorem case2Func_shock2_identity {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR gM
    UL 2 * (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1) *
      (ULStar 2 + shock2Phi (ULStar 0) (ULStar 1) (ULStar 2) (ULStar 3)
        (UMStar 0) (UMStar 1) (UMStar 2) (UMStar 3) - UMStar 2) =
      case2Func UL UR gM := by
  have hden := shock2_denom_factor hUL hUR
  have hULStar := riemannULStar_mem_inStateSpace hUL hUR
  have hprod := riemannULStar_prod_zero_one hUL hUR
  rw [inStateSpace_iff] at hUL hUR hULStar
  rcases hUL with ⟨hfL, hbL, hgL, hqL, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  rcases hULStar with ⟨hfS, hbS, _, _, _⟩
  have hgL0 : UL 2 ≠ 0 := hgL.ne'; have hfS0 : riemannULStar UL UR 0 ≠ 0 := hfS.ne'
  have hS_pos : 0 < UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1 := by
    positivity
  have hden_ne : riemannULStar UL UR 1 *
      (riemannULStar UL UR 0 ^ 2 + riemannULStar UL UR 0 * UR 0 + UR 0 ^ 2) ≠ 0 := by
    rw [hden]; exact mul_ne_zero hfS0 hS_pos.ne'
  have hphi : shock2Phi (riemannULStar UL UR 0) (riemannULStar UL UR 1)
      (riemannULStar UL UR 2) (riemannULStar UL UR 3) (riemannUMStar UL UR gM 0)
      (riemannUMStar UL UR gM 1) (riemannUMStar UL UR gM 2) (riemannUMStar UL UR gM 3) =
      (2 / (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1)) *
        ((1 / 2 : ℝ) * gM ^ 2 * (gM * (UL 3 / UL 2)) - (1 / 2 : ℝ) * UL 2 ^ 2 * UL 3 +
          UR 0 * UR 1 * gM - UL 0 * UL 1 * UL 2) := by
    rw [shock2Phi_def]
    simp only [riemannUMStar_zero, riemannUMStar_one, riemannUMStar_two, riemannUMStar_three,
      riemannULStar_two, riemannULStar_three, hprod]
    congr 1
    rw [hden]
    have hS0 : UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1 ≠ 0 := hS_pos.ne'
    field_simp
  dsimp only
  rw [hphi]
  simp only [riemannULStar_two, riemannUMStar_two]
  rw [case2Func_def]
  have hS0 : UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1 ≠ 0 := hS_pos.ne'
  field_simp
  ring

theorem case2Func_eq_zero_iff_shock2 {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (gM : ℝ) :
    case2Func UL UR gM = 0 ↔
      riemannUMStar UL UR gM 2 =
        riemannULStar UL UR 2 +
          shock2Phi (riemannULStar UL UR 0) (riemannULStar UL UR 1) (riemannULStar UL UR 2)
            (riemannULStar UL UR 3) (riemannUMStar UL UR gM 0) (riemannUMStar UL UR gM 1)
            (riemannUMStar UL UR gM 2) (riemannUMStar UL UR gM 3) := by
  have hid := case2Func_shock2_identity hUL hUR gM
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨hfL, hbL, hgL, _, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  have hfac : UL 2 * (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1) + UR 0 * UR 1) ≠ 0 := by
    positivity
  rw [← hid, mul_eq_zero, or_iff_right hfac, sub_eq_zero, eq_comm]

theorem case2Func_eq_zero_iff_inShock2Curve {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) {gM : ℝ} (hgM : gM ≠ 0) :
    InShock2Curve (riemannULStar UL UR) (riemannUMStar UL UR gM) ↔ case2Func UL UR gM = 0 := by
  rw [inShock2Curve_iff, case2Func_eq_zero_iff_shock2 hUL hUR gM]
  have hdiv : riemannUMStar UL UR gM 0 / riemannUMStar UL UR gM 1 =
      riemannULStar UL UR 0 / riemannULStar UL UR 1 := by
    simp only [riemannUMStar_zero, riemannUMStar_one]
    exact (riemannULStar_div_zero_one hUL hUR).symm
  have hratio : riemannUMStar UL UR gM 2 / riemannUMStar UL UR gM 3 =
      riemannULStar UL UR 2 / riemannULStar UL UR 3 := by
    rw [inStateSpace_iff] at hUL
    have hgL0 : UL 2 ≠ 0 := hUL.2.2.1.ne'; have hqL0 : UL 3 ≠ 0 := hUL.2.2.2.1.ne'
    simp only [riemannUMStar_two, riemannUMStar_three, riemannULStar_two, riemannULStar_three]
    field_simp
  have hlt : riemannUMStar UL UR gM 0 * riemannUMStar UL UR gM 1 <
      riemannULStar UL UR 0 * riemannULStar UL UR 1 := by
    simp only [riemannUMStar_zero, riemannUMStar_one]
    rwa [riemannULStar_prod_zero_one hUL hUR]
  exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hdiv, hratio, h, hlt⟩⟩

/-! ### Value at $g_L$, monotonicity on $[g_L, \infty)$, and unique Case 2 root -/

theorem case2Func_at_gL (UL UR : State) :
    case2Func UL UR (UL 2) = 2 * UL 2 ^ 2 * (UR 0 * UR 1 - UL 0 * UL 1) := by
  rw [case2Func_def]; ring

theorem case2Func_at_gL_neg {UL UR : State} (hUL : InStateSpace UL)
    (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    case2Func UL UR (UL 2) < 0 := by
  rw [case2Func_at_gL]; rw [inStateSpace_iff] at hUL
  exact mul_neg_of_pos_of_neg (by positivity [hUL.2.2.1]) (sub_neg.mpr hcase2)

/-- Strict monotonicity of $F_2$ on $[g_L, \infty)$ for all $\mathbf{U}_L, \mathbf{U}_R \in
\mathcal{U}$. -/
theorem case2Func_strictMonoOn {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    StrictMonoOn (case2Func UL UR) (Set.Ici (UL 2)) := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨hfL, hbL, hgL, hqL, hfbL⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  set uL := UL 0 * UL 1; set uR := UR 0 * UR 1; set s := Real.sqrt (uL * uR)
  have huL : 0 < uL := mul_pos hfL hbL; have huR : 0 < uR := mul_pos hfR hbR
  have hs_le : s ≤ (uL + uR) / 2 := by
    have hsq : s ^ 2 = uL * uR := Real.sq_sqrt (mul_pos huL huR).le
    by_contra hlt; push Not at hlt
    have : ((uL + uR) / 2) ^ 2 < s ^ 2 := by nlinarith [Real.sqrt_nonneg (uL * uR)]
    linarith [sq_nonneg (uL - uR)]
  intro g1 hg1 g2 hg2 hlt
  have hquad : 3 * UL 2 ^ 2 ≤ g2 ^ 2 + g2 * g1 + g1 ^ 2 := by
    have h1 : UL 2 ≤ g1 := hg1; have h2 : UL 2 < g2 := lt_of_le_of_lt hg1 hlt; nlinarith
  have hcoeff : 0 < UL 3 * (g2 ^ 2 + g2 * g1 + g1 ^ 2) + UL 2 * (uR - uL - s) := by
    have hm : UL 2 * (UL 3 * (g2 ^ 2 + g2 * g1 + g1 ^ 2) + UL 2 * (uR - uL - s)) > 0 := by
      have h1 : 3 * UL 2 ^ 2 * (UL 2 * UL 3) ≤
          UL 2 * (UL 3 * (g2 ^ 2 + g2 * g1 + g1 ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_left hquad (mul_pos hgL hqL).le]
      have h2 : 0 < UL 2 ^ 2 * (3 * (UL 2 * UL 3) + (uR - uL - s)) := by
        refine mul_pos (sq_pos_of_pos hgL) ?_; linarith
      linarith
    exact pos_of_mul_pos_right hm hgL.le
  have hdiff : case2Func UL UR g2 - case2Func UL UR g1 =
      (g2 - g1) * (UL 3 * (g2 ^ 2 + g2 * g1 + g1 ^ 2) + UL 2 * (uR - uL - s)) := by
    simp only [case2Func_def, uL, uR, s, mul_assoc]; ring
  linarith [mul_pos (sub_pos.mpr hlt) hcoeff]

private lemma case2Func_pos_large {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) :
    ∃ gHi : ℝ, UL 2 < gHi ∧ 0 < case2Func UL UR gHi := by
  rw [inStateSpace_iff] at hUL hUR
  rcases hUL with ⟨hfL, hbL, hgL, hqL, _⟩; rcases hUR with ⟨hfR, hbR, _, _, _⟩
  set A : ℝ := UL 2 * (UL 0 * UL 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1))
  set B : ℝ := UL 2 ^ 2 * (UL 2 * UL 3 + UL 0 * UL 1)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  set gHi : ℝ := max (UL 2 + 1) ((A + B) / UL 3 + 1)
  have hg1 : 1 ≤ gHi := le_trans (by linarith) (le_max_left _ _)
  have hgHi : UL 2 < gHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hdom : A + B < UL 3 * gHi := by
    have : (A + B) / UL 3 < gHi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rwa [div_lt_iff₀ hqL, mul_comm] at this
  have hg2 : gHi ≤ gHi ^ 2 := by nlinarith
  have hmul : A + B < UL 3 * gHi ^ 2 := lt_of_lt_of_le hdom (by nlinarith)
  have hB' : B ≤ gHi * B := by nlinarith
  have hrem : 0 ≤ gHi * (UL 2 * (UR 0 * UR 1)) +
      UL 2 ^ 2 * (UR 0 * UR 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1)) := by
    have : 0 ≤ gHi := by linarith
    positivity
  have hsplit : case2Func UL UR gHi =
      gHi * (UL 3 * gHi ^ 2 - A - B) + (gHi * B - B) +
        (gHi * (UL 2 * (UR 0 * UR 1)) +
          UL 2 ^ 2 * (UR 0 * UR 1 + Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1))) := by
    rw [case2Func_def]; simp only [A, B]; ring
  have hmain : 0 < gHi * (UL 3 * gHi ^ 2 - A - B) := mul_pos (by linarith) (by linarith)
  exact ⟨gHi, hgHi, by linarith⟩

private lemma exists_unique_case2GMStar {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    ∃! gM : ℝ, UL 2 < gM ∧ case2Func UL UR gM = 0 := by
  obtain ⟨gHi, hgHi, hpos⟩ := case2Func_pos_large hUL hUR
  have hneg := case2Func_at_gL_neg hUL hcase2
  have hcont : ContinuousOn (case2Func UL UR) (Set.Icc (UL 2) gHi) := by
    have heq : case2Func UL UR = fun g : ℝ ↦
        UL 3 * g ^ 3 +
          g * (UL 2 * (UR 0 * UR 1 - UL 0 * UL 1 - Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1))) -
          UL 2 ^ 2 * (UL 2 * UL 3 + UL 0 * UL 1 - UR 0 * UR 1 -
            Real.sqrt (UL 0 * UL 1 * UR 0 * UR 1)) := by
      ext g; rw [case2Func_def]; ring
    rw [heq]
    exact (((continuousOn_const.mul (continuousOn_id.pow 3)).add
      (continuousOn_id.mul continuousOn_const)).sub continuousOn_const)
  obtain ⟨gM, hgIcc, hg0⟩ := intermediate_value_Icc hgHi.le hcont ⟨hneg.le, hpos.le⟩
  have hgt : UL 2 < gM := lt_of_le_of_ne hgIcc.1 fun h ↦ by
    rw [← h] at hg0; linarith
  refine ⟨gM, ⟨hgt, hg0⟩, fun g' ⟨hgt', hg0'⟩ ↦ ?_⟩
  exact (case2Func_strictMonoOn hUL hUR).injOn hgt'.le hgt.le (hg0'.trans hg0.symm)

/-- Unique Case 2 intermediate depth $g_M^* \in (g_L, \infty)$ solving $F_2(g_M^*) = 0$. -/
def case2GMStar (UL UR : State) : ℝ :=
  Classical.epsilon (fun gM : ℝ ↦ UL 2 < gM ∧ case2Func UL UR gM = 0)

theorem case2GMStar_spec {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    UL 2 < case2GMStar UL UR ∧
      case2Func UL UR (case2GMStar UL UR) = 0 ∧
      InStateSpace (riemannUMStar UL UR (case2GMStar UL UR)) ∧
      InStateSpace (riemannURStar UL UR (case2GMStar UL UR)) ∧
      InShock2Curve (riemannULStar UL UR) (riemannUMStar UL UR (case2GMStar UL UR)) ∧
      SatisfiesRankineHugoniot
        (shock2Speed (riemannULStar UL UR) (riemannUMStar UL UR (case2GMStar UL UR)))
        (riemannULStar UL UR) (riemannUMStar UL UR (case2GMStar UL UR)) := by
  obtain ⟨g0, hg0, _⟩ := exists_unique_case2GMStar hUL hUR hcase2
  have hspec : UL 2 < case2GMStar UL UR ∧ case2Func UL UR (case2GMStar UL UR) = 0 :=
    Classical.epsilon_spec (p := fun gM : ℝ ↦ UL 2 < gM ∧ case2Func UL UR gM = 0) ⟨g0, hg0⟩
  have hUL' := hUL; have hUR' := hUR; rw [inStateSpace_iff] at hUL' hUR'
  rcases hUL' with ⟨_, _, hgL, hqL, hfbL⟩; rcases hUR' with ⟨hfR, hbR, _, _, _⟩
  have hlt_gL : Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < UL 2 := by
    nth_rw 2 [← Real.sqrt_sq hgL.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_iff₀ hqL]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (lt_trans hcase2 hfbL) hgL) (by ring)
  have hgt_thresh : Real.sqrt (UR 0 * UR 1 * UL 2 / UL 3) < case2GMStar UL UR :=
    lt_trans hlt_gL hspec.1
  have hUM_in : InStateSpace (riemannUMStar UL UR (case2GMStar UL UR)) :=
    (riemannUMStar_mem_inStateSpace_iff hUL hUR _).mpr hgt_thresh
  have hUR_in : InStateSpace (riemannURStar UL UR (case2GMStar UL UR)) :=
    (riemannURStar_mem_inStateSpace_iff hUL hUR _).mpr hgt_thresh
  have hgM_ne : case2GMStar UL UR ≠ 0 := (lt_trans hgL hspec.1).ne'
  have hS2 : InShock2Curve (riemannULStar UL UR) (riemannUMStar UL UR (case2GMStar UL UR)) :=
    (case2Func_eq_zero_iff_inShock2Curve hUL hUR hcase2 hgM_ne).mpr hspec.2
  have hRH := satisfiesRankineHugoniot_shock2 (riemannULStar_mem_inStateSpace hUL hUR) hUM_in hS2
  exact ⟨hspec.1, hspec.2, hUM_in, hUR_in, hS2, hRH⟩

theorem case2GMStar_laxEntropy2 {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    let ULStar := riemannULStar UL UR
    let UMStar := riemannUMStar UL UR (case2GMStar UL UR)
    eigenval2 UMStar < shock2Speed ULStar UMStar ∧
      shock2Speed ULStar UMStar < eigenval2 ULStar ∧
      eigenval1 ULStar < shock2Speed ULStar UMStar := by
  have hs := case2GMStar_spec hUL hUR hcase2
  have hS2 := hs.2.2.2.2.1; rw [inShock2Curve_iff] at hS2
  exact (laxEntropy2_iff (riemannULStar_mem_inStateSpace hUL hUR) hs.2.2.1 hS2.1).mpr hS2.2.2.2

theorem case2GMStar_unique {UL UR : State} (hUL : InStateSpace UL) (hUR : InStateSpace UR)
    (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) {gM : ℝ} (hgt : UL 2 < gM)
    (hzero : case2Func UL UR gM = 0) :
    gM = case2GMStar UL UR := by
  obtain ⟨_, _, huniq⟩ := exists_unique_case2GMStar hUL hUR hcase2
  have hs := case2GMStar_spec hUL hUR hcase2
  exact (huniq gM ⟨hgt, hzero⟩).trans (huniq (case2GMStar UL UR) ⟨hs.1, hs.2.1⟩).symm

/-- Existence and uniqueness of the Case 2 root $g_M^* \in (g_L, \infty)$. -/
theorem case2_exists_unique_root {UL UR : State} (hUL : InStateSpace UL)
    (hUR : InStateSpace UR) (hcase2 : UR 0 * UR 1 < UL 0 * UL 1) :
    ∃! gM : ℝ, UL 2 < gM ∧ case2Func UL UR gM = 0 := by
  have hs := case2GMStar_spec hUL hUR hcase2
  exact ⟨case2GMStar UL UR, ⟨hs.1, hs.2.1⟩,
    fun gM ⟨hgt, hzero⟩ ↦ case2GMStar_unique hUL hUR hcase2 hgt hzero⟩

end Papers.arxiv_2502_17205
