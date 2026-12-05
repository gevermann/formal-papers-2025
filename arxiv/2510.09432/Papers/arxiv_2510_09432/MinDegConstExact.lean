module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_09432.Defs

import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 6.2: Exact Measure-and-Conquer Algorithm for Minimum Degree `δ ≥ 3`

This module formalizes Section 6.2 of Vroon and Bodlaender (`arXiv:2510.09432`,
`scsminimumdegreec.tex:30-111`):

* `StableCutsetMinDeg c`: decision problem for `StableCutset` restricted to graphs with minimum
  degree `≥ c`.
* **Algorithm 1** (`BranchForSCS`, `alg:pseudoCodeBranchAlg`, `scsminimumdegreec.tex:36-55`):
  recursive branching procedure `branchForSCS` on `(G, p)` (`applyRules`, branch 3-way on any `v`
  with `|p(v)| = 3`, else solve the resulting `(3, 2)`-CSP where every vertex has `|p(v)| ≤ 2`),
  together with its exact leaf counter `branchForSCSLeaves` and equivalence
  `branchForSCS_eq_true_iff`.
* Characteristic root `branchingRoot δ` (`λ`, unique positive root of `x^(δ + 2) - x^(δ + 1) - 6`),
  monotonicity in `δ`, and `branchingRoot δ < 1.2880` for all `11 ≤ δ` (`scsminimumdegreec.tex:31`).
* **Lemma 25** (`lem:worstCaseBranchingLemma`, `scsminimumdegreec.tex:73-75`): convexity proof that
  the Measure-and-Conquer branching objective over `t ∈ [0, δ]` attains its maximum at `t = 0` or
  `t = δ`.
* **Theorem 26** (`scsminimumdegreec.tex:93-111`): optimal weight `optimalWeightTwo δ ∈ (0, 1)`,
  unconditional recursion-tree leaf bound `branchForSCSLeaves G p ≤ (branchingRoot δ) ^ |V|` on all
  graphs with `δ ≤ G.minDegree` (`3 ≤ δ`, and in fact all `1 ≤ δ`), and multi-tape Turing-machine
  exponential-time decidability `decidableInExpTime_StableCutsetMinDeg` (`O*(λ^n)`).
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib

/-- The **Stable Cutset** problem restricted to graphs with minimum degree at least `c`
(`scsminimumdegreec.tex:6-8`). -/
def StableCutsetMinDeg (c : ℕ) : Set Cslib.Complexity.Graph :=
  {G | c ≤ Graph.minDeg G ∧ G ∈ StableCutset}

@[simp]
theorem mem_StableCutsetMinDeg_iff (c : ℕ) (G : Cslib.Complexity.Graph) :
    G ∈ StableCutsetMinDeg c ↔ c ≤ Graph.minDeg G ∧ G ∈ StableCutset := Iff.rfl

/-! ## Characteristic Polynomial `x^(δ + 2) - x^(δ + 1) - 6` and Positive Root `λ(δ)` -/

/-- Characteristic polynomial `P_δ(x) = x^(δ + 2) - x^(δ + 1) - 6` of the Measure-and-Conquer
recurrence (`scsminimumdegreec.tex:2, 94, 109`). -/
def branchingPoly (δ : ℕ) (x : ℝ) : ℝ :=
  x ^ (δ + 2) - x ^ (δ + 1) - 6

theorem branchingPoly_eq_mul (δ : ℕ) (x : ℝ) :
    branchingPoly δ x = x ^ (δ + 1) * (x - 1) - 6 := by
  unfold branchingPoly; ring

theorem branchingPoly_strictMonoOn_Ici_one (δ : ℕ) :
    StrictMonoOn (branchingPoly δ) (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [branchingPoly_eq_mul, branchingPoly_eq_mul]
  have hx_pow_pos : 0 < x ^ (δ + 1) := pow_pos (by linarith) _
  have hpow_le : x ^ (δ + 1) ≤ y ^ (δ + 1) := pow_le_pow_left₀ (by linarith) hxy.le _
  have hy_sub_pos : 0 < y - 1 := by linarith
  have h1 : x ^ (δ + 1) * (x - 1) < x ^ (δ + 1) * (y - 1) :=
    mul_lt_mul_of_pos_left (by linarith) hx_pow_pos
  have h2 : x ^ (δ + 1) * (y - 1) ≤ y ^ (δ + 1) * (y - 1) :=
    mul_le_mul_of_nonneg_right hpow_le hy_sub_pos.le
  linarith

theorem branchingPoly_neg_of_le_one (δ : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    branchingPoly δ x < 0 := by
  rw [branchingPoly_eq_mul]
  have hpow_nonneg : 0 ≤ x ^ (δ + 1) := pow_nonneg hx0 _
  have hmul_nonpos : x ^ (δ + 1) * (x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpow_nonneg (by linarith)
  linarith

private theorem exists_branchingRoot_Icc (δ : ℕ) :
    ∃ r ∈ Set.Icc (1 : ℝ) 3, branchingPoly δ r = 0 := by
  have hcont : ContinuousOn (branchingPoly δ) (Set.Icc 1 3) := by
    unfold branchingPoly
    exact ((continuous_pow (δ + 2)).sub (continuous_pow (δ +
      1)) |>.sub continuous_const).continuousOn
  have h1 : branchingPoly δ 1 ≤ 0 := by
    rw [branchingPoly_eq_mul]; norm_num
  have h3 : 0 ≤ branchingPoly δ 3 := by
    rw [branchingPoly_eq_mul]
    have hpow : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ (δ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  exact intermediate_value_Icc (by norm_num) hcont ⟨h1, h3⟩

/-- The unique positive root `λ(δ)` of `x^(δ + 2) - x^(δ + 1) - 6 = 0`
(`scsminimumdegreec.tex:2, 94`). -/
noncomputable def branchingRoot (δ : ℕ) : ℝ :=
  (exists_branchingRoot_Icc δ).choose

theorem branchingRoot_mem_Icc (δ : ℕ) : branchingRoot δ ∈ Set.Icc (1 : ℝ) 3 :=
  (exists_branchingRoot_Icc δ).choose_spec.1

theorem branchingPoly_branchingRoot (δ : ℕ) : branchingPoly δ (branchingRoot δ) = 0 :=
  (exists_branchingRoot_Icc δ).choose_spec.2

theorem branchingRoot_eq_iff (δ : ℕ) {x : ℝ} (hx : 0 < x) :
    branchingPoly δ x = 0 ↔ x = branchingRoot δ := by
  constructor
  · intro h0
    have hx_gt1 : 1 < x := by
      by_contra hle
      push Not at hle
      linarith [branchingPoly_neg_of_le_one δ hx.le hle]
    have hr1 : (1 : ℝ) ≤ branchingRoot δ := (branchingRoot_mem_Icc δ).1
    rcases lt_trichotomy x (branchingRoot δ) with hlt | heq | hgt
    · have := branchingPoly_strictMonoOn_Ici_one δ hx_gt1.le hr1 hlt
      linarith [branchingPoly_branchingRoot δ]
    · exact heq
    · have := branchingPoly_strictMonoOn_Ici_one δ hr1 hx_gt1.le hgt
      linarith [branchingPoly_branchingRoot δ]
  · rintro rfl; exact branchingPoly_branchingRoot δ

theorem one_lt_branchingRoot (δ : ℕ) : 1 < branchingRoot δ := by
  by_contra hle; push Not at hle
  have h0 : 0 ≤ branchingRoot δ := le_trans (by norm_num) (branchingRoot_mem_Icc δ).1
  linarith [branchingPoly_neg_of_le_one δ h0 hle, branchingPoly_branchingRoot δ]

theorem branchingRoot_lt_three {δ : ℕ} (hδ : 1 ≤ δ) : branchingRoot δ < 3 := by
  have hle3 : branchingRoot δ ≤ 3 := (branchingRoot_mem_Icc δ).2
  refine lt_of_le_of_ne hle3 fun heq ↦ ?_
  have h0 := branchingPoly_branchingRoot δ
  rw [heq, branchingPoly_eq_mul] at h0
  have hpow : (9 : ℝ) ≤ (3 : ℝ) ^ (δ + 1) := by
    calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 : ℝ) ^ (δ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem branchingRoot_lt_iff_pos (δ : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    branchingRoot δ < x ↔ 0 < branchingPoly δ x := by
  have hr1 : 1 ≤ branchingRoot δ := (branchingRoot_mem_Icc δ).1
  rw [← branchingPoly_branchingRoot δ]
  constructor
  · exact branchingPoly_strictMonoOn_Ici_one δ hr1 hx
  · intro hlt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · exact not_lt_of_gt (branchingPoly_strictMonoOn_Ici_one δ hx hr1 hgt) hlt

theorem branchingRoot_strictAnti : StrictAnti branchingRoot := by
  intro δ₁ δ₂ hlt
  have hr₁ : 1 < branchingRoot δ₁ := one_lt_branchingRoot δ₁
  rw [branchingRoot_lt_iff_pos δ₂ hr₁.le, branchingPoly_eq_mul]
  have h0 := branchingPoly_branchingRoot δ₁
  rw [branchingPoly_eq_mul] at h0
  have hpow_lt : (branchingRoot δ₁) ^ (δ₁ + 1) < (branchingRoot δ₁) ^ (δ₂ + 1) :=
    pow_lt_pow_right₀ hr₁ (by omega)
  have hsub_pos : 0 < branchingRoot δ₁ - 1 := by linarith
  have hmul_lt := mul_lt_mul_of_pos_right hpow_lt hsub_pos
  linarith

/-- Quantitative threshold of Section 6.2 (`scsminimumdegreec.tex:31`): for every `δ ≥ 11`,
`branchingRoot δ < 1.2880` (outperforming Section 4.2's `O*(1.2972^n)` general algorithm). -/
theorem branchingRoot_lt_12880_of_eleven_le {δ : ℕ} (hδ : 11 ≤ δ) :
    branchingRoot δ < (1.2880 : ℝ) := by
  have hle : branchingRoot δ ≤ branchingRoot 11 :=
    (eq_or_lt_of_le hδ).elim (fun h ↦ by rw [h]) (fun h ↦ (branchingRoot_strictAnti h).le)
  refine hle.trans_lt ((branchingRoot_lt_iff_pos 11 (by norm_num)).mpr ?_)
  unfold branchingPoly; norm_num

/-! ## Convexity of `Real.exp` and Lemma 25 (`lem:worstCaseBranchingLemma`) -/

/-- Elementary convexity of `Real.exp` derived directly from `Real.add_one_le_exp`. -/
theorem exp_convex_comb {u v θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (θ * u + (1 - θ) * v) ≤ θ * Real.exp u + (1 - θ) * Real.exp v := by
  set z := θ * u + (1 - θ) * v
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hu : (1 + (u - z)) * Real.exp z ≤ Real.exp u := by
    calc (1 + (u - z)) * Real.exp z
        ≤ Real.exp (u - z) * Real.exp z :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u - z)]) hexp_pos.le
      _ = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hv : (1 + (v - z)) * Real.exp z ≤ Real.exp v := by
    calc (1 + (v - z)) * Real.exp z
        ≤ Real.exp (v - z) * Real.exp z :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (v - z)]) hexp_pos.le
      _ = Real.exp v := by rw [← Real.exp_add]; ring_nf
  have hcomb : θ * ((1 + (u - z)) * Real.exp z) + (1 - θ) * ((1 + (v - z)) * Real.exp z) =
      Real.exp z := by dsimp only [z]; ring
  have h1θ : 0 ≤ 1 - θ := by linarith
  linarith [mul_le_mul_of_nonneg_left hu hθ0, mul_le_mul_of_nonneg_left hv h1θ]

/-- **Lemma 25** (`lem:worstCaseBranchingLemma`, `scsminimumdegreec.tex:73-75`): for any base
`x > 1`, weight `w₂ ∈ ℝ`, `δ : ℝ` with `0 ≤ δ`, and any `t ∈ [0, δ]`, the branching-sum expression
`x ^ (-(1 + t*(1 - w₂))) + 2 * x ^ (-(1 + t*(1 - w₂) + (δ - t)*w₂))` is bounded above by the
maximum of its values at `t = 0` and `t = δ`. -/
theorem worstCase_branching_at_zero_or_delta {x w₂ δ t : ℝ} (hx : 1 < x)
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    let F (s : ℝ) : ℝ :=
      x ^ (-(1 + s * (1 - w₂))) + 2 * x ^ (-(1 + s * (1 - w₂) + (δ - s) * w₂))
    F t ≤ max (F 0) (F δ) := by
  intro F
  have hx_pos : 0 < x := by linarith
  by_cases hδ0 : δ = 0
  · have ht_eq : t = 0 := by linarith
    rw [ht_eq]; exact le_max_left _ _
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (ht0.trans htδ) (Ne.symm hδ0)
    let θ := t / δ
    have hθ0 : 0 ≤ θ := div_nonneg ht0 hδ_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hδ_pos).mpr htδ
    have ht_comb : t = θ * δ + (1 - θ) * 0 := by dsimp only [θ]; field_simp; ring
    have hrw : ∀ s : ℝ, F s =
        Real.exp (Real.log x * (-(1 + s * (1 - w₂)))) +
          2 * Real.exp (Real.log x * (-(1 + s * (1 - w₂) + (δ - s) * w₂))) := fun s ↦ by
      dsimp only [F]
      rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hx_pos]
    have hc1 : Real.exp (Real.log x * (-(1 + t * (1 - w₂)))) ≤
        θ * Real.exp (Real.log x * (-(1 + δ * (1 - w₂)))) +
          (1 - θ) * Real.exp (Real.log x * (-(1 + 0 * (1 - w₂)))) := by
      have heq : Real.log x * (-(1 + t * (1 - w₂))) =
          θ * (Real.log x * (-(1 + δ * (1 - w₂)))) +
            (1 - θ) * (Real.log x * (-(1 + 0 * (1 - w₂)))) := by
        conv_lhs => rw [ht_comb]
        ring
      rw [heq]; exact exp_convex_comb hθ0 hθ1
    have hc2 : Real.exp (Real.log x * (-(1 + t * (1 - w₂) + (δ - t) * w₂))) ≤
        θ * Real.exp (Real.log x * (-(1 + δ * (1 - w₂) + (δ - δ) * w₂))) +
          (1 - θ) * Real.exp (Real.log x * (-(1 + 0 * (1 - w₂) + (δ - 0) * w₂))) := by
      have heq : Real.log x * (-(1 + t * (1 - w₂) + (δ - t) * w₂)) =
          θ * (Real.log x * (-(1 + δ * (1 - w₂) + (δ - δ) * w₂))) +
            (1 - θ) * (Real.log x * (-(1 + 0 * (1 - w₂) + (δ - 0) * w₂))) := by
        conv_lhs => rw [ht_comb]
        ring
      rw [heq]; exact exp_convex_comb hθ0 hθ1
    have hlin : F t ≤ θ * F δ + (1 - θ) * F 0 := by
      rw [hrw t, hrw δ, hrw 0]; linarith
    calc F t ≤ θ * F δ + (1 - θ) * F 0 := hlin
      _ ≤ θ * max (F 0) (F δ) + (1 - θ) * max (F 0) (F δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
      _ = max (F 0) (F δ) := by ring

/-- Optimal Measure-and-Conquer weight `w₂ = ln(2 / (λ - 1)) / (δ * ln λ)` equating `τ₁` and `τ₂`
(`scsminimumdegreec.tex:105-110`). -/
noncomputable def optimalWeightTwo (δ : ℕ) : ℝ :=
  Real.log (2 / (branchingRoot δ - 1)) / ((δ : ℝ) * Real.log (branchingRoot δ))

theorem optimalWeightTwo_mem_Ioo {δ : ℕ} (hδ : 1 ≤ δ) :
    0 < optimalWeightTwo δ ∧ optimalWeightTwo δ < 1 := by
  set r := branchingRoot δ
  have hr1 : 1 < r := one_lt_branchingRoot δ
  have hr3 : r < 3 := branchingRoot_lt_three hδ
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr1
  have hdenom_pos : 0 < (δ : ℝ) * Real.log r := mul_pos hδ_pos hlog_r_pos
  have hquot_gt1 : 1 < 2 / (r - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hlog_q_pos : 0 < Real.log (2 / (r - 1)) := Real.log_pos hquot_gt1
  refine ⟨div_pos hlog_q_pos hdenom_pos, (div_lt_one hdenom_pos).mpr ?_⟩
  have hpoly := branchingPoly_branchingRoot δ
  rw [branchingPoly_eq_mul] at hpoly
  have hrpow_eq : r ^ δ * (r - 1) = 6 / r := by
    have hr_pos : 0 < r := by linarith
    rw [eq_div_iff hr_pos.ne']
    have : r ^ (δ + 1) * (r - 1) = 6 := by linarith
    calc r ^ δ * (r - 1) * r = r ^ (δ + 1) * (r - 1) := by rw [pow_succ]; ring
      _ = 6 := this
  have h2_lt : 2 / (r - 1) < r ^ δ := by
    rw [div_lt_iff₀ (by linarith)]
    rw [hrpow_eq, lt_div_iff₀ (by linarith)]
    linarith
  have hlog_lt := Real.log_lt_log (by positivity) h2_lt
  rwa [Real.log_pow] at hlog_lt

/-- Exact Measure-and-Conquer recurrence bound for ALL neighbor splits `(t, a, b, c)` with
`a + b + c = m` and `t + m ≥ δ` (`1 ≤ δ`):
`r ^ (-(1 + t*(1 - w₂) + (m - a)*w₂)) + r ^ (-(1 + t*(1 - w₂) + (m - b)*w₂)) +
 r ^ (-(1 + t*(1 - w₂) + (m - c)*w₂)) ≤ 1`. -/
theorem branchingRoot_three_branch_sum_le_one {δ t m a b c : ℕ} (hδ : 1 ≤ δ)
    (hdeg : δ ≤ t + m) (habc : a + b + c = m) :
    let r := branchingRoot δ
    let w₂ := optimalWeightTwo δ
    r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - a : ℕ) : ℝ) * w₂)) +
      r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - b : ℕ) : ℝ) * w₂)) +
      r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - c : ℕ) : ℝ) * w₂)) ≤ 1 := by
  intro r w₂
  have hr1 : 1 < r := one_lt_branchingRoot δ
  have hr_pos : 0 < r := by linarith
  have ⟨hw0, hw1⟩ := optimalWeightTwo_mem_Ioo hδ
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr1
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_δw : r ^ ((δ : ℝ) * w₂) = 2 / (r - 1) := by
    rw [Real.rpow_def_of_pos hr_pos]
    dsimp only [w₂, optimalWeightTwo]
    have hne : (δ : ℝ) * Real.log r ≠ 0 := (mul_pos hδ_pos hlog_r_pos).ne'
    have hmul : Real.log r * ((δ : ℝ) * (Real.log (2 / (r - 1)) / ((δ : ℝ) * Real.log r))) =
        Real.log (2 / (r - 1)) := by field_simp
    rw [hmul, Real.exp_log (div_pos (by norm_num) (by linarith : 0 < r - 1))]
  have hF0 : r ^ (-(1 + (0 : ℝ) * (1 - w₂))) +
      2 * r ^ (-(1 + (0 : ℝ) * (1 - w₂) + ((δ : ℝ) - 0) * w₂)) = 1 := by
    simp only [zero_mul, add_zero, sub_zero]
    rw [show -(1 + (δ : ℝ) * w₂) = (-1 : ℝ) + -((δ : ℝ) * w₂) by ring,
      Real.rpow_add hr_pos, Real.rpow_neg_one, Real.rpow_neg hr_pos.le, hr_δw]
    field_simp; ring
  have hFδ : r ^ (-(1 + (δ : ℝ) * (1 - w₂))) +
      2 * r ^ (-(1 + (δ : ℝ) * (1 - w₂) + ((δ : ℝ) - (δ : ℝ)) * w₂)) = 1 := by
    simp only [sub_self, zero_mul, add_zero]
    have hsum3 : r ^ (-(1 + (δ : ℝ) * (1 - w₂))) + 2 * r ^ (-(1 + (δ : ℝ) * (1 - w₂))) =
        3 * r ^ (-(1 + (δ : ℝ) * (1 - w₂))) := by ring
    rw [hsum3, show -(1 + (δ : ℝ) * (1 - w₂)) = -((δ + 1 : ℕ) : ℝ) + (δ : ℝ) * w₂ by
        push_cast; ring,
      Real.rpow_add hr_pos, Real.rpow_neg hr_pos.le, Real.rpow_natCast, hr_δw]
    have hpoly := branchingPoly_branchingRoot δ
    rw [branchingPoly_eq_mul] at hpoly
    have h6 : r ^ (δ + 1) * (r - 1) = 6 := by linarith
    have hpow_ne : r ^ (δ + 1) ≠ 0 := (pow_pos hr_pos _).ne'
    have hr1_ne : r - 1 ≠ 0 := by linarith
    field_simp; linarith
  by_cases ht_ge : δ ≤ t
  · -- Each exponent is ≤ -(1 + δ*(1 - w₂)), so the sum is ≤ 3 * r^(-(1 + δ*(1 - w₂))) = 1:
    have hterm : ∀ k : ℕ,
        r ^ (-(1 + (t : ℝ) * (1 - w₂) + (k : ℝ) * w₂)) ≤ r ^ (-(1 + (δ : ℝ) * (1 - w₂))) := by
      intro k
      refine Real.rpow_le_rpow_of_exponent_le hr1.le ?_
      have htd : (δ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_ge
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * w₂ := mul_nonneg (Nat.cast_nonneg k) hw0.le
      nlinarith
    calc _ ≤ r ^ (-(1 + (δ : ℝ) * (1 - w₂))) + r ^ (-(1 + (δ : ℝ) * (1 - w₂))) +
            r ^ (-(1 + (δ : ℝ) * (1 - w₂))) :=
          add_le_add (add_le_add (hterm _) (hterm _)) (hterm _)
      _ = r ^ (-(1 + (δ : ℝ) * (1 - w₂))) +
            2 * r ^ (-(1 + (δ : ℝ) * (1 - w₂) + ((δ : ℝ) - (δ : ℝ)) * w₂)) := by ring_nf
      _ = 1 := hFδ
  · -- t < δ, so m ≥ δ - t ≥ 1; use convexity on [0, m] + Lemma 25!
    have hm_pos : 0 < m := by omega
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have ha_le : a ≤ m := by omega
    have hb_le : b ≤ m := by omega
    have hc_le : c ≤ m := by omega
    have hmajor :
        r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - a : ℕ) : ℝ) * w₂)) +
          r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - b : ℕ) : ℝ) * w₂)) +
          r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - c : ℕ) : ℝ) * w₂)) ≤
        r ^ (-(1 + (t : ℝ) * (1 - w₂))) +
          2 * r ^ (-(1 + (t : ℝ) * (1 - w₂) + (m : ℝ) * w₂)) := by
      set base := r ^ (-(1 + (t : ℝ) * (1 - w₂) + (m : ℝ) * w₂))
      set u := Real.log r * ((m : ℝ) * w₂)
      have hterm_eq : ∀ {z : ℕ}, z ≤ m →
          r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((m - z : ℕ) : ℝ) * w₂)) =
            base * Real.exp ((z : ℝ) / (m : ℝ) * u) := by
        intro z hz
        rw [Nat.cast_sub hz,
          show -(1 + (t : ℝ) * (1 - w₂) + ((m : ℝ) - (z : ℝ)) * w₂) =
            -(1 + (t : ℝ) * (1 - w₂) + (m : ℝ) * w₂) + (z : ℝ) * w₂ by ring,
          Real.rpow_add hr_pos]
        change base * r ^ ((z : ℝ) * w₂) = base * Real.exp ((z : ℝ) / (m : ℝ) * u)
        rw [Real.rpow_def_of_pos hr_pos]
        have hexp_eq : Real.log r * ((z : ℝ) * w₂) = (z : ℝ) / (m : ℝ) * u := by
          dsimp only [u]; field_simp
        rw [hexp_eq]
      have hgm_eq : r ^ (-(1 + (t : ℝ) * (1 - w₂))) = base * Real.exp u := by
        rw [show -(1 + (t : ℝ) * (1 - w₂)) =
            -(1 + (t : ℝ) * (1 - w₂) + (m : ℝ) * w₂) + (m : ℝ) * w₂ by ring,
          Real.rpow_add hr_pos]
        change base * r ^ ((m : ℝ) * w₂) = base * Real.exp u
        rw [Real.rpow_def_of_pos hr_pos]
      have hconv_z : ∀ {z : ℕ}, z ≤ m →
          Real.exp ((z : ℝ) / (m : ℝ) * u) ≤
            ((z : ℝ) / (m : ℝ)) * Real.exp u + (1 - (z : ℝ) / (m : ℝ)) := by
        intro z hz
        have h0 : 0 ≤ (z : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg z) hm_r_pos.le
        have h1 : (z : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r_pos).mpr (Nat.cast_le.mpr hz)
        have hc := exp_convex_comb (u := u) (v := 0) h0 h1
        simpa using hc
      rw [hterm_eq ha_le, hterm_eq hb_le, hterm_eq hc_le, hgm_eq]
      have hsum_θ : (a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) + (c : ℝ) / (m : ℝ) = 1 := by
        rw [← add_div, ← add_div, show (a : ℝ) + (b : ℝ) + (c : ℝ) = (m : ℝ) by exact_mod_cast habc,
          div_self hm_r_pos.ne']
      have hbase_pos : 0 < base := Real.rpow_pos_of_pos hr_pos _
      have hexp_sum :
          Real.exp ((a : ℝ) / (m : ℝ) * u) + Real.exp ((b : ℝ) / (m : ℝ) * u) +
            Real.exp ((c : ℝ) / (m : ℝ) * u) ≤ Real.exp u + 2 := by
        have hca := hconv_z ha_le
        have hcb := hconv_z hb_le
        have hcc := hconv_z hc_le
        have hlin : ((a : ℝ) / (m : ℝ)) * Real.exp u + (1 - (a : ℝ) / (m : ℝ)) +
            (((b : ℝ) / (m : ℝ)) * Real.exp u + (1 - (b : ℝ) / (m : ℝ))) +
            (((c : ℝ) / (m : ℝ)) * Real.exp u + (1 - (c : ℝ) / (m : ℝ))) =
            ((a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) + (c : ℝ) / (m : ℝ)) * Real.exp u +
              (3 - ((a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) + (c : ℝ) / (m : ℝ))) := by ring
        rw [hsum_θ, one_mul] at hlin
        linarith
      calc base * Real.exp ((a : ℝ) / (m : ℝ) * u) +
              base * Real.exp ((b : ℝ) / (m : ℝ) * u) +
              base * Real.exp ((c : ℝ) / (m : ℝ) * u)
          = base * (Real.exp ((a : ℝ) / (m : ℝ) * u) + Real.exp ((b : ℝ) / (m : ℝ) * u) +
              Real.exp ((c : ℝ) / (m : ℝ) * u)) := by ring
        _ ≤ base * (Real.exp u + 2) := mul_le_mul_of_nonneg_left hexp_sum hbase_pos.le
        _ = base * Real.exp u + 2 * base := by ring
    have hm_ge : ((δ : ℝ) - (t : ℝ)) ≤ (m : ℝ) := by
      have : (δ : ℝ) ≤ (t : ℝ) + (m : ℝ) := by exact_mod_cast hdeg
      linarith
    have hmono_m : r ^ (-(1 + (t : ℝ) * (1 - w₂) + (m : ℝ) * w₂)) ≤
        r ^ (-(1 + (t : ℝ) * (1 - w₂) + ((δ : ℝ) - (t : ℝ)) * w₂)) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by nlinarith)
    have hlem25 := worstCase_branching_at_zero_or_delta (w₂ := w₂) hr1
      (Nat.cast_nonneg t) (Nat.cast_le.mpr (by omega : t ≤ δ))
    dsimp only at hlem25
    rw [hF0, hFδ, max_self] at hlem25
    linarith

/-! ## Algorithm 1 (`branchForSCS`) and Theorem 26 -/

section BranchForSCS

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Total annotation cardinality `∑ v, |p(v)|`, used for well-founded recursion of Algorithm 1. -/
def totalLabels (p : Annotation V) : ℕ :=
  ∑ v : V, (p v).card

/-- **Algorithm 1** (`BranchForSCS`, `alg:pseudoCodeBranchAlg`, `scsminimumdegreec.tex:36-55`):
saturate `applyRules G p`, reject if any vertex has `p'(v) = ∅`, branch 3-way on any vertex `v`
with `|p'(v)| = 3`, and otherwise decide the resulting `≤ 2`-label `(3, 2)`-CSP instance. -/
noncomputable def branchForSCS (p : Annotation V) : Bool :=
  let p' := applyRules G p
  if ∃ v : V, p' v = ∅ then
    false
  else if h3 : ∃ v : V, (p' v).card = 3 then
    have hv := Classical.choose_spec h3
    let v := Classical.choose h3
    have hlt : ∀ c : SCSLabel, totalLabels (Function.update p' v {c}) < totalLabels p := by
      intro c
      have hle_p : totalLabels p' ≤ totalLabels p :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyRules_subset G p u)
      have hlt_p' : totalLabels (Function.update p' v {c}) < totalLabels p' := by
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
          · rw [Function.update_of_ne huv]
        · rw [Function.update_self, Finset.card_singleton, hv]; decide
      exact hlt_p'.trans_le hle_p
    have _ := hlt .A; have _ := hlt .B; have _ := hlt .S
    branchForSCS (Function.update p' v {.A}) ||
      branchForSCS (Function.update p' v {.B}) ||
      branchForSCS (Function.update p' v {.S})
  else
    @decide (annotationTo32CSP G p').Satisfiable (Classical.propDecidable _)
termination_by totalLabels p

/-- Number of `(3, 2)`-CSP leaf solver invocations (or empty-domain leaves) explored by
`branchForSCS G p`. -/
noncomputable def branchForSCSLeaves (p : Annotation V) : ℕ :=
  let p' := applyRules G p
  if ∃ v : V, p' v = ∅ then
    1
  else if h3 : ∃ v : V, (p' v).card = 3 then
    have hv := Classical.choose_spec h3
    let v := Classical.choose h3
    have hlt : ∀ c : SCSLabel, totalLabels (Function.update p' v {c}) < totalLabels p := by
      intro c
      have hle_p : totalLabels p' ≤ totalLabels p :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyRules_subset G p u)
      have hlt_p' : totalLabels (Function.update p' v {c}) < totalLabels p' := by
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
          · rw [Function.update_of_ne huv]
        · rw [Function.update_self, Finset.card_singleton, hv]; decide
      exact hlt_p'.trans_le hle_p
    have _ := hlt .A; have _ := hlt .B; have _ := hlt .S
    branchForSCSLeaves (Function.update p' v {.A}) +
      branchForSCSLeaves (Function.update p' v {.B}) +
      branchForSCSLeaves (Function.update p' v {.S})
  else
    1
termination_by totalLabels p

/-- Exact semantic correctness of **Algorithm 1** (`branchForSCS`): `branchForSCS G p = true` iff
`(annotationTo32CSP G p).Satisfiable` holds. -/
theorem branchForSCS_eq_true_iff (p : Annotation V) :
    branchForSCS G p = true ↔ (annotationTo32CSP G p).Satisfiable := by
  have hrec : ∀ (N : ℕ) (q : Annotation V), totalLabels q ≤ N →
      (branchForSCS G q = true ↔ (annotationTo32CSP G q).Satisfiable) := by
    intro N; induction N with
    | zero =>
      intro q h0
      rw [branchForSCS]
      dsimp only
      set q' := applyRules G q
      have hq_empty : ∀ v : V, q' v = ∅ := by
        intro v
        have hcard0 : (q' v).card = 0 := by
          have hle1 : (q' v).card ≤ (q v).card := Finset.card_le_card (applyRules_subset G q v)
          have hle2 : (q v).card ≤ totalLabels q := by
            dsimp only [totalLabels]
            exact Finset.single_le_sum (f := fun x : V ↦ (q x).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
          omega
        exact Finset.card_eq_zero.mp hcard0
      by_cases hneV : Nonempty V
      · obtain ⟨v₀⟩ := hneV
        have hex : ∃ v : V, q' v = ∅ := ⟨v₀, hq_empty v₀⟩
        simp only [hex, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨ℓ, hsat⟩
        have hm := ((satisfies_annotationTo32CSP_iff G q ℓ).mp hsat).1
        -- applyRules preserves CSP satisfiability even without shore nonemptiness!
        have hsat' : (annotationTo32CSP G q').Satisfiable :=
          (satisfiable_annotationTo32CSP_applyRules_iff G q).mpr ⟨ℓ, hsat⟩
        obtain ⟨ℓ', hsat''⟩ := hsat'
        have hm' := ((satisfies_annotationTo32CSP_iff G q' ℓ').mp hsat'').1 v₀
        rw [hq_empty v₀] at hm'; exact Finset.notMem_empty _ hm'
      · have hex : ¬ ∃ v : V, q' v = ∅ := fun ⟨v, _⟩ ↦ hneV ⟨v⟩
        have h3 : ¬ ∃ v : V, (q' v).card = 3 := fun ⟨v, _⟩ ↦ hneV ⟨v⟩
        simp only [hex, ↓reduceIte, h3, ↓reduceDIte, decide_eq_true_eq]
        exact ⟨fun _ ↦ ⟨fun v ↦ (hneV ⟨v⟩).elim,
          (satisfies_annotationTo32CSP_iff G q _).mpr ⟨fun v ↦ (hneV ⟨v⟩).elim,
            fun {u _} _ ↦ (hneV ⟨u⟩).elim⟩⟩,
          fun _ ↦ ⟨fun v ↦ (hneV ⟨v⟩).elim,
            (satisfies_annotationTo32CSP_iff G q' _).mpr ⟨fun v ↦ (hneV ⟨v⟩).elim,
              fun {u _} _ ↦ (hneV ⟨u⟩).elim⟩⟩⟩
    | succ N ih =>
      intro q hN
      have hsat_applyRules := satisfiable_annotationTo32CSP_applyRules_iff G q
      rw [branchForSCS]
      dsimp only
      set q' := applyRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Bool.false_eq_true, false_iff]
        rw [← hsat_applyRules]
        obtain ⟨v₀, hv₀⟩ := hempty
        rintro ⟨ℓ, hsat⟩
        have hm := ((satisfies_annotationTo32CSP_iff G q' ℓ).mp hsat).1 v₀
        rw [hv₀] at hm; exact Finset.notMem_empty _ hm
      · simp only [hempty, ↓reduceIte]
        by_cases h3 : ∃ v : V, (q' v).card = 3
        · simp only [h3, ↓reduceDIte, Bool.or_eq_true]
          let v := Classical.choose h3
          have hv : (q' v).card = 3 := Classical.choose_spec h3
          have hlt : ∀ c : SCSLabel, totalLabels (Function.update q' v {c}) ≤ N := by
            intro c
            have hle_q : totalLabels q' ≤ totalLabels q :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyRules_subset G q u)
            have hlt_q' : totalLabels (Function.update q' v {c}) < totalLabels q' := by
              refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
              · by_cases huv : u = v
                · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
                · rw [Function.update_of_ne huv]
              · rw [Function.update_self, Finset.card_singleton, hv]; decide
            omega
          rw [ih _ (hlt .A), ih _ (hlt .B), ih _ (hlt .S), ← hsat_applyRules]
          constructor
          · rintro ((⟨ℓ, hsat⟩ | ⟨ℓ, hsat⟩) | ⟨ℓ, hsat⟩) <;>
            · obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff G _ ℓ).mp hsat
              refine ⟨ℓ, (satisfies_annotationTo32CSP_iff G q' ℓ).mpr ⟨fun u ↦ ?_, hc⟩⟩
              by_cases huv : u = v
              · rw [huv]
                have hq'_all : q' v = Finset.univ :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hv]; rfl)
                rw [hq'_all]; exact Finset.mem_univ _
              · simpa [Function.update_of_ne huv] using hm u
          · rintro ⟨ℓ, hsat⟩
            obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff G q' ℓ).mp hsat
            have hup : ∀ (c : SCSLabel), ℓ v = c →
                (annotationTo32CSP G (Function.update q' v {c})).Satisfiable := fun c hvc ↦ by
              refine ⟨ℓ, (satisfies_annotationTo32CSP_iff G _ ℓ).mpr ⟨fun u ↦ ?_, hc⟩⟩
              by_cases huv : u = v
              · subst huv; simp [hvc]
              · simpa [Function.update_of_ne huv] using hm u
            cases hℓv : ℓ v
            · exact Or.inl (Or.inl (hup .A hℓv))
            · exact Or.inl (Or.inr (hup .B hℓv))
            · exact Or.inr (hup .S hℓv)
        · simp only [h3, ↓reduceDIte, decide_eq_true_eq]
          exact hsat_applyRules
  exact hrec (totalLabels p) p le_rfl

omit [DecidableEq V] in
/-- Measure-and-Conquer potential `κ(p) = w₂ * n₂ + n₃` (`scsminimumdegreec.tex:60, 70`). -/
noncomputable def scsMeasure (δ : ℕ) (p : Annotation V) : ℝ :=
  (optimalWeightTwo δ) * ((Finset.univ.filter fun v : V ↦ (p v).card = 2).card : ℝ) +
    ((Finset.univ.filter fun v : V ↦ (p v).card = 3).card : ℝ)

omit [DecidableEq V] in
theorem scsMeasure_nonneg {δ : ℕ} (hδ : 1 ≤ δ) (p : Annotation V) :
    0 ≤ scsMeasure δ p := by
  unfold scsMeasure
  have hw := (optimalWeightTwo_mem_Ioo hδ).1.le
  positivity

omit [DecidableEq V] in
theorem scsMeasure_le_card {δ : ℕ} (hδ : 1 ≤ δ) (p : Annotation V) :
    scsMeasure δ p ≤ (Fintype.card V : ℝ) := by
  classical
  unfold scsMeasure
  have hw1 := (optimalWeightTwo_mem_Ioo hδ).2.le
  have hw0 := (optimalWeightTwo_mem_Ioo hδ).1.le
  let S2 := Finset.univ.filter fun v : V ↦ (p v).card = 2
  let S3 := Finset.univ.filter fun v : V ↦ (p v).card = 3
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv3
    have h2 := (Finset.mem_filter.mp hv2).2
    have h3 := (Finset.mem_filter.mp hv3).2
    omega
  have hsum : S2.card + S3.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_r : (S2.card : ℝ) + (S3.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsum
  nlinarith [Nat.cast_nonneg (α := ℝ) S2.card]

omit [DecidableEq V] in
theorem scsMeasure_mono {δ : ℕ} (hδ : 1 ≤ δ) {p₁ p₂ : Annotation V}
    (hsub : ∀ u : V, p₁ u ⊆ p₂ u) :
    scsMeasure δ p₁ ≤ scsMeasure δ p₂ := by
  have ⟨hw0, hw1⟩ := optimalWeightTwo_mem_Ioo hδ
  let weight (k : ℕ) : ℝ := if k = 3 then 1 else if k = 2 then optimalWeightTwo δ else 0
  have heq : ∀ q : Annotation V, scsMeasure δ q = ∑ u : V, weight (q u).card := by
    intro q; unfold scsMeasure
    have hsplit : ∀ u : V, weight (q u).card =
        (if (q u).card = 2 then optimalWeightTwo δ else 0) +
          (if (q u).card = 3 then (1 : ℝ) else 0) := by
      intro u; dsimp only [weight]; split_ifs <;> linarith
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm _ (optimalWeightTwo δ), mul_one]
  rw [heq p₁, heq p₂]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hle : (p₁ u).card ≤ (p₂ u).card := Finset.card_le_card (hsub u)
  have hu3 : (p₂ u).card ≤ 3 := by simpa using Finset.card_le_univ (p₂ u)
  dsimp only [weight]
  split_ifs <;> first | omega | linarith

/-- **Theorem 26 (Measure-and-Conquer Recursion-Tree Leaf Bound)**
(`scsminimumdegreec.tex:93-111`): for any finite graph `G` with `δ ≤ G.minDegree` (`1 ≤ δ`, in
particular `3 ≤ δ`) and any annotation `p`, `branchForSCS G p` explores at most
`(branchingRoot δ) ^ (scsMeasure δ p) ≤ (branchingRoot δ) ^ |V|` leaves. -/
theorem branchForSCSLeaves_le_pow_branchingRoot {δ : ℕ} (hδ : 1 ≤ δ) (hdeg : δ ≤ G.minDegree)
    (p : Annotation V) :
    (branchForSCSLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (scsMeasure δ p) ∧
      (branchForSCSLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (Fintype.card V) := by
  have hr1 : 1 < branchingRoot δ := one_lt_branchingRoot δ
  have hr_pos : 0 < branchingRoot δ := by linarith
  have ⟨hw0, hw1⟩ := optimalWeightTwo_mem_Ioo hδ
  have hrec : ∀ (N : ℕ) (q : Annotation V), totalLabels q ≤ N →
      (branchForSCSLeaves G q : ℝ) ≤ (branchingRoot δ) ^ (scsMeasure δ (applyRules G q)) := by
    intro N; induction N with
    | zero =>
      intro q h0
      rw [branchForSCSLeaves]
      dsimp only
      set q' := applyRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (scsMeasure_nonneg hδ q')
      · have h3 : ¬ ∃ v : V, (q' v).card = 3 := by
          rintro ⟨v, hv⟩
          have hle1 : (q' v).card ≤ (q v).card := Finset.card_le_card (applyRules_subset G q v)
          have hle2 : (q v).card ≤ totalLabels q := by
            dsimp only [totalLabels]
            exact Finset.single_le_sum (f := fun x : V ↦ (q x).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
          omega
        simp only [hempty, ↓reduceIte, h3, ↓reduceDIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (scsMeasure_nonneg hδ q')
    | succ N ih =>
      intro q hN
      rw [branchForSCSLeaves]
      dsimp only
      set q' := applyRules G q
      by_cases hempty : ∃ v : V, q' v = ∅
      · simp only [hempty, ↓reduceIte, Nat.cast_one]
        exact Real.one_le_rpow hr1.le (scsMeasure_nonneg hδ q')
      · simp only [hempty, ↓reduceIte]
        push Not at hempty
        by_cases h3 : ∃ v : V, (q' v).card = 3
        · simp only [h3, ↓reduceDIte, Nat.cast_add]
          let v := Classical.choose h3
          have hv : (q' v).card = 3 := Classical.choose_spec h3
          have hlt : ∀ c : SCSLabel, totalLabels (Function.update q' v {c}) ≤ N := by
            intro c
            have hle_q : totalLabels q' ≤ totalLabels q :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (applyRules_subset G q u)
            have hlt_q' : totalLabels (Function.update q' v {c}) < totalLabels q' := by
              refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨v, Finset.mem_univ v, ?_⟩
              · by_cases huv : u = v
                · subst huv; rw [Function.update_self, Finset.card_singleton, hv]; decide
                · rw [Function.update_of_ne huv]
              · rw [Function.update_self, Finset.card_singleton, hv]; decide
            omega
          have hN_two_or_three : ∀ u ∈ G.neighborFinset v,
              (q' u).card = 2 ∨ (q' u).card = 3 := by
            intro u hu
            have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
            have hne0 : 1 ≤ (q' u).card := Finset.card_pos.mpr (hempty u)
            have hne1 : (q' u).card ≠ 1 := by
              intro h1
              obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
              have hcl := applyRules_closed (p := q) G hadj
              have hle2 : (q' v).card ≤ 2 := by
                cases d
                · exact (Finset.card_le_card (Finset.subset_erase.mpr
                    ⟨Finset.subset_univ _, hcl.1 hd⟩)).trans (by decide)
                · exact (Finset.card_le_card (Finset.subset_erase.mpr
                    ⟨Finset.subset_univ _, hcl.2.1 hd⟩)).trans (by decide)
                · exact (Finset.card_le_card (Finset.subset_erase.mpr
                    ⟨Finset.subset_univ _, hcl.2.2 hd⟩)).trans (by decide)
              omega
            have hle3 : (q' u).card ≤ 3 := by simpa using Finset.card_le_univ (q' u)
            omega
          let N3 := (G.neighborFinset v).filter fun u ↦ (q' u).card = 3
          let N2 := (G.neighborFinset v).filter fun u ↦ (q' u).card = 2
          let N_AS := N2.filter fun u ↦ q' u = {.A, .S}
          let N_BS := N2.filter fun u ↦ q' u = {.B, .S}
          let N_AB := N2.filter fun u ↦ q' u ≠ {.A, .S} ∧ q' u ≠ {.B, .S}
          have ht_add_m : N3.card + N2.card = G.degree v := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
              fun _ _ h1 h2 ↦ by omega)]
            have heq : N3 ∪ N2 = G.neighborFinset v := by
              ext u; simp only [N3, N2, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun h ↦ h.elim And.left And.left,
                fun hu ↦ (hN_two_or_three u hu).elim (fun h ↦ Or.inr ⟨hu, h⟩)
                  (fun h ↦ Or.inl ⟨hu, h⟩)⟩
            rw [heq, _root_.SimpleGraph.card_neighborFinset_eq_degree]
          have habc_eq : N_AS.card + N_BS.card + N_AB.card = N2.card := by
            have hd1 : Disjoint N_AS N_BS := Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by
              have : SCSLabel.A ∈ ({.B, .S} : Finset SCSLabel) := h2 ▸ h1 ▸ (by simp)
              simp at this
            have hd2 : Disjoint (N_AS ∪ N_BS) N_AB := by
              rw [Finset.disjoint_left]
              intro u hu hAB
              obtain ⟨_, hn1, hn2⟩ := Finset.mem_filter.mp hAB
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact hn1 (Finset.mem_filter.mp h1).2
              · exact hn2 (Finset.mem_filter.mp h2).2
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            congr 1; ext u
            simp only [N_AS, N_BS, N_AB, Finset.mem_union, Finset.mem_filter]
            tauto
          -- In branch c, applyRulesStep G (Function.update q' v {c}) ALREADY achieves the drop!
          have hbranch_drop : ∀ (c : SCSLabel),
              let forb : SCSLabel := match c with | .A => .B | .B => .A | .S => .S
              let surv : Finset V := match c with | .A => N_AS | .B => N_BS | .S => N_AB
              surv ⊆ N2 →
              (∀ u ∈ N2 \ surv, forb ∈ q' u) →
              scsMeasure δ (applyRules G (Function.update q' v {c})) ≤
                scsMeasure δ q' -
                  (1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                    ((N2.card - surv.card : ℕ) : ℝ) * optimalWeightTwo δ) := by
            intro c forb surv hsurv_sub hforb_mem
            let r1 := applyRulesStep G (Function.update q' v {c})
            have hr_sub_r1 : ∀ u : V, applyRules G (Function.update q' v {c}) u ⊆ r1 u :=
              applyRules_subset_applyRulesStep G _
            have hκ_r1 := scsMeasure_mono hδ hr_sub_r1
            refine hκ_r1.trans ?_
            let weight (k : ℕ) : ℝ :=
              if k = 3 then 1 else if k = 2 then optimalWeightTwo δ else 0
            have heq : ∀ f : Annotation V, scsMeasure δ f = ∑ u : V, weight (f u).card := by
              intro f; unfold scsMeasure
              have hsplit : ∀ u : V, weight (f u).card =
                  (if (f u).card = 2 then optimalWeightTwo δ else 0) +
                    (if (f u).card = 3 then (1 : ℝ) else 0) := by
                intro u; dsimp only [weight]; split_ifs <;> linarith
              simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
                add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm _ (optimalWeightTwo δ), mul_one]
            rw [heq r1, heq q']
            -- Pointwise drop bound delta_u ≤ weight (q' u).card - weight (r1 u).card:
            let drop (u : V) : ℝ :=
              if u = v then 1
              else if u ∈ N3 then 1 - optimalWeightTwo δ
              else if u ∈ N2 \ surv then optimalWeightTwo δ
              else 0
            have hpoint : ∀ u : V, weight (r1 u).card + drop u ≤ weight (q' u).card := by
              intro u
              have hr1_sub_up : r1 u ⊆ Function.update q' v {c} u := applyRulesStep_subset G _ u
              by_cases huv : u = v
              · rw [huv] at hr1_sub_up ⊢
                have hle1 : (r1 v).card ≤ 1 :=
                  (Finset.card_le_card hr1_sub_up).trans (by simp)
                have hw_r1 : weight (r1 v).card = 0 := by
                  dsimp only [weight]; rcases (by omega : (r1 v).card = 0 ∨ (r1 v).card = 1) with
                    h | h <;> simp [h]
                simp [drop, hw_r1, weight, hv]
              · have hr1_sub_q' : r1 u ⊆ q' u := by
                  simpa [Function.update_of_ne huv] using hr1_sub_up
                have hforb_erase : u ∈ G.neighborFinset v → r1 u ⊆ (q' u).erase forb := by
                  intro huN x hx
                  obtain ⟨hx_up, hno_sing⟩ := (mem_applyRulesStep_iff G _ u x).mp hx
                  rw [Function.update_of_ne huv] at hx_up
                  refine Finset.mem_erase.mpr ⟨fun hxf ↦ ?_, hx_up⟩
                  subst hxf
                  have hvu : v ∈ G.neighborFinset u :=
                    (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp huN).symm
                  cases c <;> exact hno_sing v hvu (Function.update_self v _ q')
                by_cases hu3 : u ∈ N3
                · obtain ⟨huN, hcard3⟩ := Finset.mem_filter.mp hu3
                  have hq'_univ : q' u = Finset.univ :=
                    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard3]; rfl)
                  have hle2 : (r1 u).card ≤ 2 := (Finset.card_le_card (hforb_erase huN)).trans
                    (by rw [hq'_univ]; cases c <;> decide)
                  have hw_le : weight (r1 u).card ≤ optimalWeightTwo δ := by
                    dsimp only [weight]
                    rcases (by omega : (r1 u).card = 0 ∨ (r1 u).card = 1 ∨ (r1 u).card = 2) with
                      h | h | h <;> simp [h] <;> linarith
                  simp [drop, huv, hu3, weight, hcard3]; linarith
                · by_cases hu2s : u ∈ N2 \ surv
                  · obtain ⟨hu2, _⟩ := Finset.mem_sdiff.mp hu2s
                    obtain ⟨huN, hcard2⟩ := Finset.mem_filter.mp hu2
                    have hfm := hforb_mem u hu2s
                    have hle1 : (r1 u).card ≤ 1 := (Finset.card_le_card (hforb_erase huN)).trans
                      (by rw [Finset.card_erase_of_mem hfm, hcard2])
                    have hw_0 : weight (r1 u).card = 0 := by
                      dsimp only [weight]
                      rcases (by omega : (r1 u).card = 0 ∨ (r1 u).card = 1) with h | h <;> simp [h]
                    dsimp only [drop]
                    rw [ite_eq_right huv, ite_eq_right hu3, ite_eq_left hu2s, hw_0]
                    simp [weight, hcard2]
                  · dsimp only [drop]
                    rw [ite_eq_right huv, ite_eq_right hu3, ite_eq_right hu2s, add_zero]
                    have hle_c : (r1 u).card ≤ (q' u).card := Finset.card_le_card hr1_sub_q'
                    have h3_c : (q' u).card ≤ 3 := by simpa using Finset.card_le_univ (q' u)
                    dsimp only [weight]
                    split_ifs <;> first | omega | linarith
            have hsum_drop : ∑ u : V, drop u =
                1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                  ((N2.card - surv.card : ℕ) : ℝ) * optimalWeightTwo δ := by
              have hvn3 : v ∉ N3 := fun hm ↦
                G.notMem_neighborFinset_self v (Finset.mem_filter.mp hm).1
              have hvn2 : v ∉ N2 \ surv := fun hm ↦
                G.notMem_neighborFinset_self v
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
              have hd_3_2 : Disjoint N3 (N2 \ surv) := by
                rw [Finset.disjoint_left]
                intro u hu3 hu2
                have c3 := (Finset.mem_filter.mp hu3).2
                have c2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2).1).2
                omega
              have hsplit : ∀ u : V, drop u =
                  (if u = v then (1 : ℝ) else 0) +
                  (if u ∈ N3 then 1 - optimalWeightTwo δ else 0) +
                  (if u ∈ N2 \ surv then optimalWeightTwo δ else 0) := by
                intro u; dsimp only [drop]
                by_cases h1 : u = v
                · subst h1; simp [hvn3, hvn2]
                · by_cases h2 : u ∈ N3
                  · have hn2 : u ∉ N2 \ surv := Finset.disjoint_left.mp hd_3_2 h2
                    simp [h1, h2, hn2]
                  · by_cases h3' : u ∈ N2 \ surv <;> simp [h1, h2, h3']
              have hcard_sd : (N2 \ surv).card = N2.card - surv.card := by
                have := Finset.card_sdiff_add_card_eq_card hsurv_sub
                omega
              simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ite_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                hcard_sd]
            have htot := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hpoint u
            rw [Finset.sum_add_distrib, hsum_drop] at htot
            linarith
          have hforb_A : ∀ u ∈ N2 \ N_AS, SCSLabel.B ∈ q' u := by
            intro u hu
            obtain ⟨hu2, hunAS⟩ := Finset.mem_sdiff.mp hu
            have hcard2 := (Finset.mem_filter.mp hu2).2
            by_contra hnB
            have hsub : q' u ⊆ {.A, .S} := fun d hd ↦ by
              cases d <;> simp_all
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; decide)
            exact hunAS (Finset.mem_filter.mpr ⟨hu2, heq⟩)
          have hforb_B : ∀ u ∈ N2 \ N_BS, SCSLabel.A ∈ q' u := by
            intro u hu
            obtain ⟨hu2, hunBS⟩ := Finset.mem_sdiff.mp hu
            have hcard2 := (Finset.mem_filter.mp hu2).2
            by_contra hnA
            have hsub : q' u ⊆ {.B, .S} := fun d hd ↦ by
              cases d <;> simp_all
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; decide)
            exact hunBS (Finset.mem_filter.mpr ⟨hu2, heq⟩)
          have hforb_S : ∀ u ∈ N2 \ N_AB, SCSLabel.S ∈ q' u := by
            intro u hu
            obtain ⟨hu2, hunAB⟩ := Finset.mem_sdiff.mp hu
            have hcard2 := (Finset.mem_filter.mp hu2).2
            by_contra hnS
            apply hunAB (Finset.mem_filter.mpr ⟨hu2, ?_, ?_⟩)
            · intro heq; exact hnS (heq ▸ by simp)
            · intro heq; exact hnS (heq ▸ by simp)
          have hA_bound := (ih _ (hlt .A)).trans (Real.rpow_le_rpow_of_exponent_le hr1.le
            (hbranch_drop .A (Finset.filter_subset _ _) hforb_A))
          have hB_bound := (ih _ (hlt .B)).trans (Real.rpow_le_rpow_of_exponent_le hr1.le
            (hbranch_drop .B (Finset.filter_subset _ _) hforb_B))
          have hS_bound := (ih _ (hlt .S)).trans (Real.rpow_le_rpow_of_exponent_le hr1.le
            (hbranch_drop .S (Finset.filter_subset _ _) hforb_S))
          have hdeg_v : δ ≤ N3.card + N2.card := by
            rw [ht_add_m]; exact hdeg.trans (G.minDegree_le_degree v)
          have hsum_le1 := branchingRoot_three_branch_sum_le_one hδ hdeg_v habc_eq
          calc (branchForSCSLeaves G (Function.update q' v {.A}) : ℝ) +
                (branchForSCSLeaves G (Function.update q' v {.B}) : ℝ) +
                (branchForSCSLeaves G (Function.update q' v {.S}) : ℝ)
              ≤ (branchingRoot δ) ^ (scsMeasure δ q') *
                  ((branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_AS.card : ℕ) : ℝ) * optimalWeightTwo δ)) +
                    (branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_BS.card : ℕ) : ℝ) * optimalWeightTwo δ)) +
                    (branchingRoot δ) ^
                      (-(1 + (N3.card : ℝ) * (1 - optimalWeightTwo δ) +
                        ((N2.card - N_AB.card : ℕ) : ℝ) * optimalWeightTwo δ))) := by
                rw [sub_eq_add_neg (scsMeasure δ q'), Real.rpow_add hr_pos]
                  at hA_bound hB_bound hS_bound
                rw [mul_add, mul_add]
                exact add_le_add (add_le_add hA_bound hB_bound) hS_bound
            _ ≤ (branchingRoot δ) ^ (scsMeasure δ q') * 1 :=
                mul_le_mul_of_nonneg_left hsum_le1 (Real.rpow_nonneg hr_pos.le _)
            _ = (branchingRoot δ) ^ (scsMeasure δ q') := mul_one _
        · simp only [h3, ↓reduceDIte, Nat.cast_one]
          exact Real.one_le_rpow hr1.le (scsMeasure_nonneg hδ q')
  have h1 : (branchForSCSLeaves G p : ℝ) ≤ (branchingRoot δ) ^ (scsMeasure δ p) :=
    (hrec (totalLabels p) p le_rfl).trans
      (Real.rpow_le_rpow_of_exponent_le hr1.le (scsMeasure_mono hδ (applyRules_subset G p)))
  refine ⟨h1, ?_⟩
  rw [← Real.rpow_natCast]
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hr1.le (scsMeasure_le_card hδ p))

end BranchForSCS

private def hasMinDegAtLeastBool (c : ℕ) (G : Cslib.Complexity.Graph) : Bool :=
  let V := G.distinctVertices
  V.all fun u ↦ decide (c ≤ V.countP fun w ↦ G.adjBool u w)

open Turing.MultiTapeTM in
private theorem computableInPolyTime_hasMinDegAtLeastBool (c : ℕ) :
    ComputableInPolyTime (hasMinDegAtLeastBool c) Cslib.Complexity.encGraph encBool := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hdeg : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        p.1.distinctVertices.countP fun w ↦ p.1.adjBool p.2 w)
      (encPair Cslib.Complexity.encGraph encNat) encUnary :=
    ComputableInPolyTime.countPWithInput (hV.comp (ComputableInPolyTime.fst _ _)) (by fun_prop)
  unfold hasMinDegAtLeastBool
  exact ComputableInPolyTime.allWithInput hV (by fun_prop)

private theorem hasMinDegAtLeastBool_eq_true_iff (c : ℕ) (G : Cslib.Complexity.Graph) :
    hasMinDegAtLeastBool c G = true ↔ (G.distinctVertices = [] ∨ c ≤ Graph.minDeg G) := by
  simp only [hasMinDegAtLeastBool, List.all_eq_true, decide_eq_true_eq]
  have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
      (G.distinctVertices.countP fun w ↦ G.adjBool u w) =
        G.induced.degree ⟨u, G.mem_distinctVertices.mp hu⟩ := by
    intro u hu
    let u' : {w // w ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp hu⟩
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
    have hcard_map : (G.induced.neighborFinset u').card =
        ((G.induced.neighborFinset u').map (Function.Embedding.subtype _)).card :=
      (Finset.card_map _).symm
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hcard_map]
    congr 1; ext w
    simp only [List.mem_toFinset, List.mem_filter, G.mem_distinctVertices, G.adjBool_eq_true_iff,
      Finset.mem_map, Function.Embedding.coe_subtype, _root_.SimpleGraph.mem_neighborFinset,
      Cslib.Complexity.Graph.induced_adj]
    exact ⟨fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩,
      fun ⟨⟨w', hw'V⟩, hadj, heq⟩ ↦ by subst heq; exact ⟨hw'V, hadj⟩⟩
  by_cases hV : G.distinctVertices = []
  · simp [hV]
  · simp only [hV, false_or]
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil G.distinctVertices hV
    have _ : Nonempty {w // w ∈ G.vertices} := ⟨⟨u₀, G.mem_distinctVertices.mp hu₀⟩⟩
    obtain ⟨v_min, hv_min⟩ := G.induced.exists_minimal_degree_vertex
    constructor
    · intro hall
      have hv_DV : v_min.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr v_min.2
      have h1 := hall v_min.1 hv_DV
      rwa [hdeg_eq v_min.1 hv_DV, ← hv_min] at h1
    · intro hle u hu
      rw [hdeg_eq u hu]
      exact hle.trans (G.induced.minDegree_le_degree _)

/-- **Theorem 26 (Multi-Tape Turing-Machine Exponential-Time Complexity Form)**
(`scsminimumdegreec.tex:93-95`): for every `δ ≥ 3`, `StableCutsetMinDeg δ` is decidable in time
`O*((branchingRoot δ)^n)` (`n = Graph.numVertices G`) on multi-tape Turing machines. -/
theorem decidableInExpTime_StableCutsetMinDeg (δ : ℕ) (_hδ : 3 ≤ δ) :
    Cslib.Complexity.DecidableInExpTime (StableCutsetMinDeg δ) Cslib.Complexity.encGraph
      Graph.numVertices (Real.logb 2 (branchingRoot δ)) := by
  open Turing.MultiTapeTM in
  -- Reduce `StableCutsetMinDeg δ` to `KSAT 3` by outputting `[[(0, true)], [(0, false)]]` when the
  -- polytime `δ ≤ Graph.minDeg G` guard fails, and `graphSCSToThreeSAT G` otherwise:
  let guard (G : Cslib.Complexity.Graph) : Bool :=
    if δ = 0 then true else decide (1 ≤ G.distinctVertices.length) && hasMinDegAtLeastBool δ G
  let unsatCNF : Cslib.Logic.PL.CNF ℕ := [[(0, true)], [(0, false)]]
  let f (G : Cslib.Complexity.Graph) : Cslib.Logic.PL.CNF ℕ :=
    if guard G then graphSCSToThreeSAT G else unsatCNF
  have hguard_poly : ComputableInPolyTime guard Cslib.Complexity.encGraph encBool := by
    have hlen := (ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    have hmd := computableInPolyTime_hasMinDegAtLeastBool δ
    dsimp only [guard]
    split_ifs
    · exact .const true
    · fun_prop
  have hf_poly : ComputableInPolyTime f Cslib.Complexity.encGraph Cslib.Complexity.encCNF :=
    hguard_poly.ite computableInPolyTime_graphSCSToThreeSAT (.const unsatCNF)
  have hf_iff : ∀ G : Cslib.Complexity.Graph,
      G ∈ StableCutsetMinDeg δ ↔ f G ∈ Cslib.Complexity.KSAT 3 := by
    intro G
    have hguard_iff : guard G = true ↔ δ ≤ Graph.minDeg G := by
      dsimp only [guard]
      split_ifs with h0
      · subst h0; simp
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hasMinDegAtLeastBool_eq_true_iff]
        by_cases hnil : G.distinctVertices = []
        · have hmd0 : Graph.minDeg G = 0 := by
            have _ : IsEmpty {w // w ∈ G.vertices} :=
              ⟨fun w ↦ List.not_mem_nil (hnil ▸ G.mem_distinctVertices.mpr w.2)⟩
            change G.induced.minDegree = 0
            simp [_root_.SimpleGraph.minDegree]
          simp [hnil, hmd0, h0]
        · have h1 : 1 ≤ G.distinctVertices.length :=
            Nat.pos_iff_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hnil |>.ne')
          simp [hnil, h1]
    have hunsat : unsatCNF ∉ Cslib.Complexity.KSAT 3 := by
      rintro ⟨_, σ, hσ⟩
      have hev := (Cslib.Logic.PL.CNF.eval_eq_true_iff _ _).mp hσ
      have h1 := hev [(0, true)] (by simp [unsatCNF])
      have h2 := hev [(0, false)] (by simp [unsatCNF])
      cases h0 : σ 0 <;> simp [Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval, h0] at h1 h2
    dsimp only [f]
    by_cases hg : guard G = true
    · rw [ite_eq_left hg, mem_KSAT_three_graphSCSToThreeSAT_iff, mem_StableCutsetMinDeg_iff,
        and_iff_right (hguard_iff.mp hg)]
    · rw [ite_eq_right hg, mem_StableCutsetMinDeg_iff]
      exact ⟨fun ⟨hmd, _⟩ ↦ (hg (hguard_iff.mpr hmd)).elim, fun h ↦ (hunsat h).elim⟩
  have hf_vars : ∀ G : Cslib.Complexity.Graph, (f G).numVars ≤ 5 * Graph.numVertices G + 5 := by
    intro G; dsimp only [f]; split_ifs
    · exact numVars_graphSCSToThreeSAT_le G
    · have : unsatCNF.numVars ≤ 1 := by decide
      omega
  have hsub : Cslib.Complexity.DecidableInSubexpTime (StableCutsetMinDeg δ)
      Cslib.Complexity.encGraph Graph.numVertices :=
    Cslib.Complexity.DecidableInSubexpTime.of_reduction hf_poly hf_iff hf_vars
      (Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT 3)
  exact hsub _ (Real.logb_pos (by norm_num) (one_lt_branchingRoot δ))

end Papers.arxiv_2510_09432
