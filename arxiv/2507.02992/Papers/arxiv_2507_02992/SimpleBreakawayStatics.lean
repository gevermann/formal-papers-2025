module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02992.SimpleBreakawayOptimality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Breakaway Comparative Statics, Winning Thresholds, and Benchmark

This module formalizes under standard Lean axioms the winning energy and risk thresholds,
comparative statics (§4.2.1–§4.2.4), zero-risk and no-crash limits (§3, §4.2.1), and benchmark
verification of J. Chico-Vázquez and I. M. Griffiths, *A mathematical model for optimal breakaways
in cycling: balancing energy expenditure and crash risk* (`arXiv:2507.02992v1`):

1. **Winning thresholds `E_{min}(β)` and `β_{min}(E*)`**: exact positivity criterion
   `0 < Δt(x_a^*) ↔ β* < β ∨ C_{d,1} < E*`, exact `sInf` evaluations for `E_{min}(β)` and
   `β_{min}(E*)`, and impossibility of winning when `E* ≤ C_{d,i}`.
2. **Comparative statics and extremal risk limits**: strict monotonicity of `x_a^*`, `P_a^*`, and
   `Δt` with risk `β`, linear variation of `x_a^*` and `Δt` with energy `E*`, `E*`-independence of
   `P_a^*`, strict monotonicity with crash-decay parameter `ω`, risk-averse `β = 0` boundary cases,
   no-crash `β = 1` maximization of `Δt(x_a)`, and the `β → 1⁻` asymptote.
3. **Representative benchmark verification**: `β* ∈ (0.09, 0.10)` and positive winning margin at
   `E* = 0.6 < 1`, `β = 0.5`.

## Main declarations

* `Papers.arxiv_2507_02992.deltaTByPos_optimalAttackPos_pos_iff`,
  `Papers.arxiv_2507_02992.minWinningEnergy_sInf`,
  `Papers.arxiv_2507_02992.minWinningRisk_sInf`,
  `Papers.arxiv_2507_02992.no_winning_attack_of_le_cLurk` — winning thresholds and infima.
* `Papers.arxiv_2507_02992.optimalEta_strictAntiOn_Ioc`,
  `Papers.arxiv_2507_02992.risk_comparative_statics`,
  `Papers.arxiv_2507_02992.energy_comparative_statics`,
  `Papers.arxiv_2507_02992.criticalRisk_strictAntiOn_omega`,
  `Papers.arxiv_2507_02992.omega_comparative_statics` — comparative statics in `β`, `E*`, and `ω`.
* `Papers.arxiv_2507_02992.deltaTByPos_isMaxOn_at_risk_one`,
  `Papers.arxiv_2507_02992.optimalAttackPos_zero_risk_cases`,
  `Papers.arxiv_2507_02992.requiredAttackPower_optimalAttackPos_eq_powerOfEta`,
  `Papers.arxiv_2507_02992.tendsto_optimalEta_one_left`,
  `Papers.arxiv_2507_02992.simpleBreakaway_paper_benchmark` — extremal risk regimes and benchmark.

## Source correspondence

* `cycling_project.tex`, §3 (lines 385–387): `deltaTByPos_isMaxOn_at_risk_one`.
* `cycling_project.tex`, §4.2.1 (lines 460–475): `optimalAttackPos_zero_risk_cases`,
  `optimalEta_strictAntiOn_Ioc`, `risk_comparative_statics`,
  `requiredAttackPower_optimalAttackPos_eq_powerOfEta`, and `tendsto_optimalEta_one_left`.
* `cycling_project.tex`, §4.2.2 (lines 476–490): `energy_comparative_statics`.
* `cycling_project.tex`, §4.2.3 (lines 493–536): `minWinningEnergy_sInf` (eq. (30)),
  `minWinningRisk_sInf` (eq. (32)), `no_winning_attack_of_le_cLurk`, and
  `simpleBreakaway_paper_benchmark`.
* `cycling_project.tex`, §4.2.4 (lines 540–553): `criticalRisk_strictAntiOn_omega` and
  `omega_comparative_statics`.
-/

public section

namespace Papers.arxiv_2507_02992

private lemma inv_zpow_two_mul_sq {x : ℝ} (hx : x ≠ 0) : x ^ (-2 : ℤ) * x ^ 2 = 1 := by
  rw [zpow_neg, zpow_two, sq, inv_mul_cancel₀ (mul_ne_zero hx hx)]

private lemma rpow_three_halves_stat {u : ℝ} (hu : 0 < u) :
    u ^ ((3 : ℝ) / 2) = u * u ^ ((1 : ℝ) / 2) := by
  conv_lhs => rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num]
  rw [Real.rpow_add hu, Real.rpow_one]

/-- Exact winning condition at `optimalAttackPos`: the rider finishes strictly ahead of the peloton
iff `β* < β` or `C_{d,1} < E*`. -/
theorem deltaTByPos_optimalAttackPos_pos_iff {β cSolo cLurk eBudget pCrash : ℝ}
    (hβ1 : β ≤ 1) (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget)
    (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    0 < deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i) ↔
      criticalRisk cSolo cLurk pCrash N ω i < β ∨ cSolo < eBudget := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hopt_mem := optimalAttackPos_mem_Ico hβ1 hcL hc he hp hN hω hi
  have hx0 : 0 ≤ optimalAttackPos β cSolo cLurk eBudget pCrash N ω i :=
    (minAttackPos_nonneg _ _ _).trans hopt_mem.1
  rw [deltaTByPos_pos_iff hcL hc he ⟨hx0, hopt_mem.2⟩]
  by_cases hEs : cSolo < eBudget
  · exact ⟨fun _ ↦ Or.inr hEs,
      fun _ ↦ (div_neg_of_neg_of_pos (sub_neg.mpr hEs) (sub_pos.mpr hc)).trans_le hx0⟩
  · have hmin_eq := minAttackPos_eq_of_le hc (not_lt.mp hEs)
    rw [← hmin_eq]; constructor
    · intro hlt; by_contra hnot; push Not at hnot
      rw [show optimalAttackPos β cSolo cLurk eBudget pCrash N ω i =
          minAttackPos cSolo cLurk eBudget by
        rw [optimalAttackPos_def, ite_eq_right (not_lt.mpr hnot.1)]] at hlt
      exact hlt.false
    · rintro (hgt | hbad)
      · obtain ⟨hspec_mem, _⟩ := optimalEta_spec hcL hc hp hN hω hi hgt hβ1
        have hcs_lt_cL := Real.rpow_lt_rpow_of_neg hcL hc (by norm_num : (-(1 : ℝ) / 2) < 0)
        rw [optimalAttackPos_def, ite_eq_left hgt]
        exact lt_max_of_lt_left (by
          rw [hmin_eq, ← posOfEta_cSolo_inv_sqrt hc0 hc]
          exact posOfEta_strictAntiOn hcL he ⟨hspec_mem.1.le, hspec_mem.2.trans hcs_lt_cL⟩
            ⟨(Real.rpow_pos_of_pos hc0 _).le, hcs_lt_cL⟩ hspec_mem.2)
      · exact absurd hbad hEs

private lemma sInf_Ioi_real (a : ℝ) :
    (Set.Ioi a).Nonempty ∧ BddBelow (Set.Ioi a) ∧ sInf (Set.Ioi a) = a :=
  ⟨⟨a + 1, Set.mem_Ioi.mpr (by linarith)⟩, ⟨a, fun _ hx ↦ le_of_lt (Set.mem_Ioi.mp hx)⟩,
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨a + 1, Set.mem_Ioi.mpr (by linarith)⟩
      (fun _ hx ↦ le_of_lt (Set.mem_Ioi.mp hx))
      fun w hw ↦ ⟨(a + w) / 2, Set.mem_Ioi.mpr (by linarith), by linarith⟩⟩

/-- Nonemptiness, lower-boundedness, and exact `sInf` evaluation for `E_{min}(β)`. -/
theorem minWinningEnergy_sInf {β cSolo cLurk pCrash : ℝ} (hβ1 : β ≤ 1)
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    let S := {eBudget : ℝ | cLurk < eBudget ∧
      0 < deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i)}
    S.Nonempty ∧ BddBelow S ∧
      sInf S = if β ≤ criticalRisk cSolo cLurk pCrash N ω i then cSolo else cLurk := by
  intro S
  have hS_eq : S = if β ≤ criticalRisk cSolo cLurk pCrash N ω i then Set.Ioi cSolo
      else Set.Ioi cLurk := by
    ext E
    by_cases hE : cLurk < E
    · have hiff := deltaTByPos_optimalAttackPos_pos_iff hβ1 hcL hc hE hp hN hω hi
      split_ifs with hle <;> simp only [S, Set.mem_ofPred_eq, Set.mem_Ioi]
      · exact ⟨fun ⟨_, hdt⟩ ↦ (hiff.mp hdt).resolve_left (not_lt.mpr hle),
          fun hcs ↦ ⟨hc.trans hcs, hiff.mpr (Or.inr hcs)⟩⟩
      · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hiff.mpr (Or.inl (not_le.mp hle))⟩⟩
    · split_ifs <;> simp only [S, Set.mem_ofPred_eq, Set.mem_Ioi]
      · exact ⟨fun h ↦ absurd h.1 hE, fun h ↦ absurd (hc.trans h) hE⟩
      · exact ⟨fun h ↦ absurd h.1 hE, fun h ↦ absurd h hE⟩
  change S.Nonempty ∧ BddBelow S ∧
    sInf S = if β ≤ criticalRisk cSolo cLurk pCrash N ω i then cSolo else cLurk
  rw [hS_eq]; split_ifs <;> [exact sInf_Ioi_real cSolo; exact sInf_Ioi_real cLurk]

/-- Nonemptiness, lower-boundedness, and exact `sInf` evaluation for `β_{min}(E*)`. -/
theorem minWinningRisk_sInf {cSolo cLurk eBudget pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    let S := {β : ℝ | β ∈ Set.Icc 0 1 ∧
      0 < deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i)}
    S.Nonempty ∧ BddBelow S ∧
      sInf S = if eBudget ≤ cSolo then criticalRisk cSolo cLurk pCrash N ω i else 0 := by
  intro S
  have hcr := criticalRisk_mem_Ioo hcL hc hp hN hω hi
  have hS_eq : S = if eBudget ≤ cSolo then Set.Ioc (criticalRisk cSolo cLurk pCrash N ω i) 1
      else Set.Icc 0 1 := by
    ext β
    by_cases hβ : β ∈ Set.Icc (0 : ℝ) 1
    · have hiff := deltaTByPos_optimalAttackPos_pos_iff hβ.2 hcL hc he hp hN hω hi
      split_ifs with hEs <;> simp only [S, Set.mem_ofPred_eq, Set.mem_Ioc]
      · exact ⟨fun h ↦ ⟨(hiff.mp h.2).resolve_right (not_lt.mpr hEs), hβ.2⟩,
          fun h ↦ ⟨hβ, hiff.mpr (Or.inl h.1)⟩⟩
      · exact ⟨fun h ↦ h.1, fun _ ↦ ⟨hβ, hiff.mpr (Or.inr (not_le.mp hEs))⟩⟩
    · split_ifs <;> simp only [S, Set.mem_ofPred_eq, Set.mem_Ioc]
      · exact ⟨fun h ↦ absurd h.1 hβ, fun h ↦ absurd ⟨hcr.1.le.trans h.1.le, h.2⟩ hβ⟩
      · exact ⟨fun h ↦ absurd h.1 hβ, fun h ↦ absurd h hβ⟩
  change S.Nonempty ∧ BddBelow S ∧
    sInf S = if eBudget ≤ cSolo then criticalRisk cSolo cLurk pCrash N ω i else 0
  rw [hS_eq]; split_ifs
  · refine ⟨⟨1, Set.mem_Ioc.mpr ⟨hcr.2, le_rfl⟩⟩,
      ⟨criticalRisk cSolo cLurk pCrash N ω i, fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le⟩, ?_⟩
    exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨1, Set.mem_Ioc.mpr ⟨hcr.2, le_rfl⟩⟩
      (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le) fun w hw ↦
        ⟨min ((criticalRisk cSolo cLurk pCrash N ω i + w) / 2) 1,
          Set.mem_Ioc.mpr ⟨lt_min (by linarith) hcr.2, min_le_right _ _⟩,
          (min_le_left _ _).trans_lt (by linarith)⟩
  · exact ⟨⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩⟩,
      ⟨0, fun _ hx ↦ (Set.mem_Icc.mp hx).1⟩, csInf_Icc zero_le_one⟩

/-- When `E* ≤ C_{d,i}`, no attack position `x_a ∈ [0, 1)` achieves `1 < v_a`. -/
theorem no_winning_attack_of_le_cLurk {cSolo cLurk eBudget : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (he : eBudget ≤ cLurk) {x_a : ℝ} (hx : x_a ∈ Set.Ico 0 1) :
    attackVelocity cSolo (requiredAttackPower cSolo cLurk eBudget x_a) ≤ 1 := by
  have hc0 : 0 < cSolo := hcL.trans hc
  by_cases hE : cLurk * x_a < eBudget
  · rw [← not_lt, one_lt_attackVelocity_iff hc0 (requiredAttackPower_pos hc0 hE hx.2),
      cSolo_lt_requiredAttackPower_iff hc0 hc hE hx.2]
    exact not_lt.mpr (hx.2.le.trans ((le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith)))
  · have hnum : (eBudget - cLurk * x_a) / (cSolo ^ ((1 : ℝ) / 3) * (1 - x_a)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hE))
        (mul_pos (Real.rpow_pos_of_pos hc0 _) (sub_pos.mpr hx.2)).le
    have hP0 : requiredAttackPower cSolo cLurk eBudget x_a = 0 := by
      rw [requiredAttackPower_def]
      rcases eq_or_lt_of_le hnum with h0 | hlt
      · rw [h0, Real.zero_rpow (by norm_num)]
      · rw [Real.rpow_def_of_neg hlt, show ((3 : ℝ) / 2) * Real.pi = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
    rw [hP0, attackVelocity_def, zero_div, Real.zero_rpow (by norm_num)]; exact zero_le_one

/-- On `(β*, 1]`, `optimalEta` is strictly decreasing in the risk tolerance `β`. -/
theorem optimalEta_strictAntiOn_Ioc {cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω)
    {i : ℕ} (hi : 2 ≤ i) :
    StrictAntiOn (fun β ↦ optimalEta β cSolo cLurk pCrash N ω i)
      (Set.Ioc (criticalRisk cSolo cLurk pCrash N ω i) 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hc0 : 0 < cSolo := hcL.trans hc
  have hβ₁_pos : 0 < β₁ := (criticalRisk_mem_Ioo hcL hc hp hN hω hi).1.trans hβ₁.1
  have hβ₂_pos : 0 < β₂ := hβ₁_pos.trans hlt
  obtain ⟨hmem1, hroot1⟩ := optimalEta_spec hcL hc hp hN hω hi hβ₁.1 hβ₁.2
  obtain ⟨hmem2, hroot2⟩ := optimalEta_spec hcL hc hp hN hω hi hβ₂.1 hβ₂.2
  set η₁ := optimalEta β₁ cSolo cLurk pCrash N ω i
  set η₂ := optimalEta β₂ cSolo cLurk pCrash N ω i
  have hA : 0 < ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) := by
    rw [crashSlope_eq pCrash hN ω i]; exact simpleAttackCrashProb_deriv_pos hp hN hω hi
  have hpoly : etaDerivPoly cSolo cLurk η₁ < 0 := by
    rw [depressedCubicLHS_eq_etaDerivPoly] at hroot1
    have hmul : β₁ * etaDerivPoly cSolo cLurk η₁ < 0 := by
      linarith [mul_pos (sub_pos.mpr (hlt.trans_le hβ₂.2)) hA]
    exact (mul_neg_iff.mp hmul).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt.mpr hβ₁_pos.le))
  have hneg2 : depressedCubicLHS β₂ cSolo cLurk pCrash N ω i η₁ < 0 := by
    have hdiff : depressedCubicLHS β₂ cSolo cLurk pCrash N ω i η₁ -
        depressedCubicLHS β₁ cSolo cLurk pCrash N ω i η₁ =
        (β₂ - β₁) * (etaDerivPoly cSolo cLurk η₁ -
          ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ))) := by
      rw [depressedCubicLHS_eq_etaDerivPoly, depressedCubicLHS_eq_etaDerivPoly]; ring
    linarith [hroot1, hdiff, mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith :
      etaDerivPoly cSolo cLurk η₁ -
        ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) < 0)]
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  dsimp only; by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt'
  · dsimp only [η₁] at hneg2; rw [heq] at hneg2; linarith [hroot2]
  · have := depressedCubicLHS_strictAntiOn pCrash hβ₂_pos hc0 hcL N ω i
      ⟨hmem1.1.le, hmem1.2.le.trans hcs_le_cL⟩ ⟨hmem2.1.le, hmem2.2.le.trans hcs_le_cL⟩ hlt'
    linarith [hneg2, hroot2]

private lemma posOfEta_nonneg_of_le_inv_sq {cLurk eBudget η : ℝ} (hη : 0 < η)
    (hdom : cLurk * η ^ 2 < 1) (hE : eBudget ≤ η ^ (-2 : ℤ)) :
    0 ≤ posOfEta cLurk eBudget η := by
  rw [posOfEta_def]; refine div_nonneg (sub_nonneg.mpr ?_) (sub_pos.mpr hdom).le
  have he1 := mul_le_mul_of_nonneg_right hE (sq_nonneg η)
  rwa [inv_zpow_two_mul_sq hη.ne'] at he1

private lemma optimalAttackPos_lt_and_deltaT_lt_of_eta_lt {cSolo cLurk eBudget pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {i : ℕ} (hi : 2 ≤ i)
    {β₁ β₂ : ℝ} (hβ₁_gt : criticalRisk cSolo cLurk pCrash N ω₁ i < β₁) (hβ₁_le : β₁ ≤ 1)
    (hβ₂_gt : criticalRisk cSolo cLurk pCrash N ω₂ i < β₂) (hβ₂_le : β₂ ≤ 1)
    (heta_lt : optimalEta β₂ cSolo cLurk pCrash N ω₂ i < optimalEta β₁ cSolo cLurk pCrash N ω₁ i)
    (hE_int : eBudget ≤ (optimalEta β₁ cSolo cLurk pCrash N ω₁ i) ^ (-2 : ℤ)) :
    optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω₁ i =
        posOfEta cLurk eBudget (optimalEta β₁ cSolo cLurk pCrash N ω₁ i) ∧
      optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω₂ i =
        posOfEta cLurk eBudget (optimalEta β₂ cSolo cLurk pCrash N ω₂ i) ∧
      optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω₁ i <
        optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω₂ i ∧
      deltaTByPos cSolo cLurk eBudget (optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω₁ i) <
        deltaTByPos cSolo cLurk eBudget
          (optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω₂ i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hβ₁_pos : 0 < β₁ := (criticalRisk_mem_Ioo hcL hc hp hN hω₁ hi).1.trans hβ₁_gt
  have hβ₂_pos : 0 < β₂ := (criticalRisk_mem_Ioo hcL hc hp hN hω₂ hi).1.trans hβ₂_gt
  obtain ⟨hmem1, _⟩ := optimalEta_spec hcL hc hp hN hω₁ hi hβ₁_gt hβ₁_le
  obtain ⟨hmem2, hroot2⟩ := optimalEta_spec hcL hc hp hN hω₂ hi hβ₂_gt hβ₂_le
  set η₁ := optimalEta β₁ cSolo cLurk pCrash N ω₁ i
  set η₂ := optimalEta β₂ cSolo cLurk pCrash N ω₂ i
  have hcs_lt_cL := Real.rpow_lt_rpow_of_neg hcL hc (by norm_num : (-(1 : ℝ) / 2) < 0)
  have hdom1 := cLurk_mul_sq_lt_one hcL hc hmem1.1.le hmem1.2
  have hdom2 := cLurk_mul_sq_lt_one hcL hc hmem2.1.le hmem2.2
  have hpos1_nn := posOfEta_nonneg_of_le_inv_sq hmem1.1 hdom1 hE_int
  have hpos_lt : posOfEta cLurk eBudget η₁ < posOfEta cLurk eBudget η₂ :=
    posOfEta_strictAntiOn hcL he ⟨hmem2.1.le, hmem2.2.trans hcs_lt_cL⟩
      ⟨hmem1.1.le, hmem1.2.trans hcs_lt_cL⟩ heta_lt
  have hopt1 : optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω₁ i =
      posOfEta cLurk eBudget η₁ := by
    rw [optimalAttackPos_def, ite_eq_left hβ₁_gt, max_eq_left hpos1_nn]
  have hopt2 : optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω₂ i =
      posOfEta cLurk eBudget η₂ := by
    rw [optimalAttackPos_def, ite_eq_left hβ₂_gt, max_eq_left (hpos1_nn.trans hpos_lt.le)]
  have hx1_lt1 : posOfEta cLurk eBudget η₁ < 1 := by
    have hm := (optimalAttackPos_mem_Ico hβ₁_le hcL hc he hp hN hω₁ hi).2
    rwa [hopt1] at hm
  have hx2_lt1 : posOfEta cLurk eBudget η₂ < 1 := by
    have hm := (optimalAttackPos_mem_Ico hβ₂_le hcL hc he hp hN hω₂ hi).2
    rwa [hopt2] at hm
  have hpoly2_le : etaDerivPoly cSolo cLurk η₂ ≤ 0 := by
    rw [depressedCubicLHS_eq_etaDerivPoly] at hroot2
    have hA : 0 < ((N : ℝ) * condCrashProb N ω₂ i - 1) * (pCrash / (N : ℝ)) := by
      rw [crashSlope_eq pCrash hN ω₂ i]; exact simpleAttackCrashProb_deriv_pos hp hN hω₂ hi
    have hmul : β₂ * etaDerivPoly cSolo cLurk η₂ ≤ 0 := by
      linarith [mul_nonneg (sub_nonneg.mpr hβ₂_le) hA.le]
    by_contra hpos; linarith [mul_pos hβ₂_pos (not_le.mp hpos)]
  have hmono : StrictMonoOn (deltaTByPos cSolo cLurk eBudget)
      (Set.Icc (posOfEta cLurk eBudget η₁) (posOfEta cLurk eBudget η₂)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuousOn_deltaTByPos hcL he hx2_lt1.le)
      (fun x hx ↦ (hasDerivAt_deltaTByPos cSolo
        (by rw [interior_Icc] at hx; nlinarith [hx.2.trans hx2_lt1])
        (by rw [interior_Icc] at hx; exact hx.2.trans hx2_lt1)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_lt1 := hx.2.trans hx2_lt1
    have heta_gt_2 : η₂ < etaOfPos cLurk eBudget x := by
      rw [← etaOfPos_posOfEta hmem2.1.le he hdom2]
      exact etaOfPos_strictAntiOn_Iic hcL he hx_lt1.le hx2_lt1.le hx.2
    have heta_lt_1 : etaOfPos cLurk eBudget x < η₁ := by
      rw [← etaOfPos_posOfEta hmem1.1.le he hdom1]
      exact etaOfPos_strictAntiOn_Iic hcL he hx1_lt1.le hx_lt1.le hx.1
    have hcmp := etaDerivPoly_strictAntiOn hc0 hcL
      ⟨hmem2.1.le, hmem2.2.le.trans hcs_lt_cL.le⟩
      ⟨(hmem2.1.trans heta_gt_2).le, (heta_lt_1.trans hmem1.2).le.trans hcs_lt_cL.le⟩ heta_gt_2
    simp only [etaDerivPoly_def] at hcmp hpoly2_le; linarith
  exact ⟨hopt1, hopt2, by rwa [hopt1, hopt2],
    by rw [hopt1, hopt2]; exact hmono ⟨le_rfl, hpos_lt.le⟩ ⟨hpos_lt.le, le_rfl⟩ hpos_lt⟩

/-- For `β₁ < β₂` in `(β*, 1]` and `C_{d,i} < E* ≤ (optimalEta β₁)^{-2}`, optimal attack
position, attack power, and finish-time advantage strictly increase with risk tolerance `β`. -/
theorem risk_comparative_statics {β₁ β₂ cSolo cLurk eBudget pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hβ₁ : β₁ ∈ Set.Ioc (criticalRisk cSolo cLurk pCrash N ω i) 1)
    (hβ₂ : β₂ ∈ Set.Ioc (criticalRisk cSolo cLurk pCrash N ω i) 1) (hlt : β₁ < β₂)
    (hE_int : eBudget ≤ (optimalEta β₁ cSolo cLurk pCrash N ω i) ^ (-2 : ℤ)) :
    optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω i <
        optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω i ∧
      requiredAttackPower cSolo cLurk eBudget
          (optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω i) <
        requiredAttackPower cSolo cLurk eBudget
          (optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω i) ∧
      deltaTByPos cSolo cLurk eBudget (optimalAttackPos β₁ cSolo cLurk eBudget pCrash N ω i) <
        deltaTByPos cSolo cLurk eBudget (optimalAttackPos β₂ cSolo cLurk eBudget pCrash N ω i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have heta_lt := optimalEta_strictAntiOn_Ioc hcL hc hp hN hω hi hβ₁ hβ₂ hlt
  obtain ⟨hopt1, hopt2, hpos_lt, hdt_lt⟩ := optimalAttackPos_lt_and_deltaT_lt_of_eta_lt hcL hc he hp
    hN hω hω hi hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2 heta_lt hE_int
  obtain ⟨hmem1, _⟩ := optimalEta_spec hcL hc hp hN hω hi hβ₁.1 hβ₁.2
  obtain ⟨hmem2, _⟩ := optimalEta_spec hcL hc hp hN hω hi hβ₂.1 hβ₂.2
  have hx1_lt1 : posOfEta cLurk eBudget (optimalEta β₁ cSolo cLurk pCrash N ω i) < 1 := by
    have hm := (optimalAttackPos_mem_Ico hβ₁.2 hcL hc he hp hN hω hi).2
    rwa [hopt1] at hm
  have hx2_lt1 : posOfEta cLurk eBudget (optimalEta β₂ cSolo cLurk pCrash N ω i) < 1 := by
    have hm := (optimalAttackPos_mem_Ico hβ₂.2 hcL hc he hp hN hω hi).2
    rwa [hopt2] at hm
  have hpow1 := requiredAttackPower_eq_powerOfEta cLurk eBudget hc0 (by nlinarith [hx1_lt1]) hx1_lt1
  have hpow2 := requiredAttackPower_eq_powerOfEta cLurk eBudget hc0 (by nlinarith [hx2_lt1]) hx2_lt1
  rw [etaOfPos_posOfEta hmem1.1.le he (cLurk_mul_sq_lt_one hcL hc hmem1.1.le hmem1.2)] at hpow1
  rw [etaOfPos_posOfEta hmem2.1.le he (cLurk_mul_sq_lt_one hcL hc hmem2.1.le hmem2.2)] at hpow2
  refine ⟨hpos_lt, ?_, hdt_lt⟩
  rw [hopt1, hopt2, hpow1, hpow2, powerOfEta_def, powerOfEta_def]
  exact one_div_lt_one_div_of_lt (mul_pos (Real.rpow_pos_of_pos hc0 _) (pow_pos hmem2.1 3))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ heta_lt hmem2.1.le (by norm_num))
      (Real.rpow_pos_of_pos hc0 _))

/-- In the interior regime `β* < β ≤ 1` and `C_{d,i} < E* < (optimalEta ...)^{-2}`,
`optimalAttackPos` decreases strictly linearly in `E*` while
`deltaTByPos(..., optimalAttackPos(...))` increases strictly linearly in `E*`. -/
theorem energy_comparative_statics {β cSolo cLurk e₁ e₂ pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N)
    {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω i < β) (hβ2 : β ≤ 1)
    (he₁ : cLurk < e₁) (he₁₂ : e₁ < e₂)
    (he₂ : e₂ < (optimalEta β cSolo cLurk pCrash N ω i) ^ (-2 : ℤ)) :
    (∀ eBudget ∈ Set.Icc e₁ e₂,
      optimalAttackPos β cSolo cLurk eBudget pCrash N ω i =
        (1 - eBudget * optimalEta β cSolo cLurk pCrash N ω i ^ 2) /
          (1 - cLurk * optimalEta β cSolo cLurk pCrash N ω i ^ 2) ∧
      deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i) =
        (eBudget - cLurk) * optimalEta β cSolo cLurk pCrash N ω i ^ 2 *
          (1 - optimalEta β cSolo cLurk pCrash N ω i * cSolo ^ ((1 : ℝ) / 2)) /
            (1 - cLurk * optimalEta β cSolo cLurk pCrash N ω i ^ 2)) ∧
      optimalAttackPos β cSolo cLurk e₂ pCrash N ω i <
        optimalAttackPos β cSolo cLurk e₁ pCrash N ω i ∧
      deltaTByPos cSolo cLurk e₁ (optimalAttackPos β cSolo cLurk e₁ pCrash N ω i) <
        deltaTByPos cSolo cLurk e₂ (optimalAttackPos β cSolo cLurk e₂ pCrash N ω i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  set η := optimalEta β cSolo cLurk pCrash N ω i
  obtain ⟨hmem, _⟩ := optimalEta_spec hcL hc hp hN hω hi hβ1 hβ2
  have hdom_lt := cLurk_mul_sq_lt_one hcL hc hmem.1.le hmem.2
  have hdom : 0 < 1 - cLurk * η ^ 2 := sub_pos.mpr hdom_lt
  have heta_cSolo : 0 < 1 - η * cSolo ^ ((1 : ℝ) / 2) := by
    have hmul := mul_lt_mul_of_pos_right hmem.2 (Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 2))
    rw [← Real.rpow_add hc0] at hmul; norm_num at hmul; linarith
  have hform : ∀ eBudget ∈ Set.Icc e₁ e₂,
      optimalAttackPos β cSolo cLurk eBudget pCrash N ω i =
        (1 - eBudget * η ^ 2) / (1 - cLurk * η ^ 2) ∧
      deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i) =
        (eBudget - cLurk) * η ^ 2 * (1 - η * cSolo ^ ((1 : ℝ) / 2)) / (1 - cLurk * η ^ 2) := by
    intro eBudget heB
    have heB_pos : 0 < 1 - eBudget * η ^ 2 := by
      have hlt_inv := mul_lt_mul_of_pos_right (heB.2.trans_lt he₂) (pow_pos hmem.1 2)
      rw [inv_zpow_two_mul_sq hmem.1.ne'] at hlt_inv; exact sub_pos.mpr hlt_inv
    set x := posOfEta cLurk eBudget η
    have hopt_eq : optimalAttackPos β cSolo cLurk eBudget pCrash N ω i = x := by
      rw [optimalAttackPos_def, ite_eq_left hβ1]
      change max (posOfEta cLurk eBudget η) 0 = x
      exact max_eq_left (by rw [posOfEta_def]; exact (div_pos heB_pos hdom).le)
    have hEc : cLurk < eBudget := he₁.trans_le heB.1
    have h1x : 1 - x = (eBudget - cLurk) * η ^ 2 / (1 - cLurk * η ^ 2) := by
      dsimp only [x]; rw [posOfEta_def, eq_div_iff hdom.ne', sub_mul, one_mul,
        div_mul_cancel₀ _ hdom.ne']; ring
    have hEm : eBudget - cLurk * x = (eBudget - cLurk) / (1 - cLurk * η ^ 2) := by
      dsimp only [x]; rw [posOfEta_def, eq_div_iff hdom.ne', sub_mul, mul_assoc,
        div_mul_cancel₀ _ hdom.ne']; ring
    have h1x_pos : 0 < 1 - x := by
      rw [h1x]; exact div_pos (mul_pos (sub_pos.mpr hEc) (pow_pos hmem.1 2)) hdom
    have heta_eq : (1 - x) ^ ((1 : ℝ) / 2) / (eBudget - cLurk * x) ^ ((1 : ℝ) / 2) = η := by
      rw [← Real.div_rpow h1x_pos.le (by rw [hEm]; exact (div_pos (sub_pos.mpr hEc) hdom).le),
        ← etaOfPos_def]
      exact etaOfPos_posOfEta hmem.1.le hEc hdom_lt
    refine ⟨by rw [hopt_eq]; exact posOfEta_def _ _ _, ?_⟩
    rw [hopt_eq, deltaTByPos_def, rpow_three_halves_stat h1x_pos,
      show (1 - x) * (1 - x) ^ ((1 : ℝ) / 2) * cSolo ^ ((1 : ℝ) / 2) /
        (eBudget - cLurk * x) ^ ((1 : ℝ) / 2) =
        (1 - x) * (((1 - x) ^ ((1 : ℝ) / 2) / (eBudget - cLurk * x) ^ ((1 : ℝ) / 2)) *
          cSolo ^ ((1 : ℝ) / 2)) by ring, heta_eq, ← mul_one_sub, h1x]; ring
  obtain ⟨hx1, hdt1⟩ := hform e₁ ⟨le_rfl, he₁₂.le⟩
  obtain ⟨hx2, hdt2⟩ := hform e₂ ⟨he₁₂.le, le_rfl⟩
  refine ⟨hform, ?_, ?_⟩
  · rw [hx1, hx2, div_lt_div_iff_of_pos_right hdom]; nlinarith [pow_pos hmem.1 2]
  · rw [hdt1, hdt2, div_lt_div_iff_of_pos_right hdom]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (pow_pos hmem.1 2))
      heta_cSolo

/-- The critical risk index `β*` is strictly decreasing in the crash-decay rate `ω > 0`. -/
theorem criticalRisk_strictAntiOn_omega {cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {i : ℕ} (hi : 2 ≤ i) :
    StrictAntiOn (fun ω ↦ criticalRisk cSolo cLurk pCrash N ω i) (Set.Ioi 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA1 := simpleAttackCrashProb_deriv_pos hp hN hω₁ hi
  have hA2 := simpleAttackCrashProb_deriv_pos hp hN hω₂ hi
  have hA_lt : (pCrash / (N : ℝ)) * ((1 - Real.exp (-ω₂ * (i : ℝ))) / (1 - Real.exp (-ω₂)) - 1) <
      (pCrash / (N : ℝ)) * ((1 - Real.exp (-ω₁ * (i : ℝ))) / (1 - Real.exp (-ω₁)) - 1) := by
    rw [← crashSlope_eq pCrash hN ω₁ i, ← crashSlope_eq pCrash hN ω₂ i]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left
      (condCrashProb_strictAntiOn_omega hN hi hω₁ hω₂ hlt) hN_pos) 1) (div_pos hp hN_pos)
  have hB : 0 < (1 / 2) * (1 - cLurk / cSolo) :=
    mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one (hcL.trans hc)).mpr hc))
  dsimp only; rw [criticalRisk_def, criticalRisk_def,
    div_lt_div_iff₀ (add_pos hA2 hB) (add_pos hA1 hB)]; nlinarith

/-- For `0 < ω₁ < ω₂` and `β ∈ (β*(ω₁), 1)` with `C_{d,i} < E* ≤ (optimalEta ... ω₁ ...)^{-2}`,
smaller `ω` yields larger `η^†`, earlier optimal attack position, and smaller winning margin
`Δt`. -/
theorem omega_comparative_statics {β cSolo cLurk eBudget pCrash ω₁ ω₂ : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) (hω₁ : 0 < ω₁) (hω_lt : ω₁ < ω₂) {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω₁ i < β) (hβ2 : β < 1)
    (hE_int : eBudget ≤ (optimalEta β cSolo cLurk pCrash N ω₁ i) ^ (-2 : ℤ)) :
    optimalEta β cSolo cLurk pCrash N ω₂ i < optimalEta β cSolo cLurk pCrash N ω₁ i ∧
      optimalAttackPos β cSolo cLurk eBudget pCrash N ω₁ i <
        optimalAttackPos β cSolo cLurk eBudget pCrash N ω₂ i ∧
      deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω₁ i) <
        deltaTByPos cSolo cLurk eBudget (optimalAttackPos β cSolo cLurk eBudget pCrash N ω₂ i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hω₂ : 0 < ω₂ := hω₁.trans hω_lt
  have hβ1' : criticalRisk cSolo cLurk pCrash N ω₂ i < β :=
    (criticalRisk_strictAntiOn_omega hcL hc hp hN hi hω₁ hω₂ hω_lt).trans hβ1
  have hβ_pos : 0 < β := (criticalRisk_mem_Ioo hcL hc hp hN hω₁ hi).1.trans hβ1
  obtain ⟨hmem1, hroot1⟩ := optimalEta_spec hcL hc hp hN hω₁ hi hβ1 hβ2.le
  obtain ⟨hmem2, hroot2⟩ := optimalEta_spec hcL hc hp hN hω₂ hi hβ1' hβ2.le
  set η₁ := optimalEta β cSolo cLurk pCrash N ω₁ i
  set η₂ := optimalEta β cSolo cLurk pCrash N ω₂ i
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcubic_lt : depressedCubicLHS β cSolo cLurk pCrash N ω₂ i η₁ < 0 := by
    have hdiff : depressedCubicLHS β cSolo cLurk pCrash N ω₂ i η₁ -
        depressedCubicLHS β cSolo cLurk pCrash N ω₁ i η₁ =
        (1 - β) * ((N : ℝ) * (condCrashProb N ω₂ i - condCrashProb N ω₁ i)) *
          (pCrash / (N : ℝ)) := by rw [depressedCubicLHS_def, depressedCubicLHS_def]; ring
    linarith [hroot1, hdiff, mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hβ2)
      (mul_neg_of_pos_of_neg hN_pos (sub_neg.mpr
        (condCrashProb_strictAntiOn_omega hN hi hω₁ hω₂ hω_lt)))) (div_pos hp hN_pos)]
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  have heta_lt : η₂ < η₁ := by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt'
    · rw [heq] at hcubic_lt; linarith [hroot2]
    · have := depressedCubicLHS_strictAntiOn pCrash hβ_pos hc0 hcL N ω₂ i
        ⟨hmem1.1.le, hmem1.2.le.trans hcs_le_cL⟩ ⟨hmem2.1.le, hmem2.2.le.trans hcs_le_cL⟩ hlt'
      linarith [hcubic_lt, hroot2]
  obtain ⟨_, _, hpos_lt, hdt_lt⟩ := optimalAttackPos_lt_and_deltaT_lt_of_eta_lt hcL hc he hp hN
    hω₁ hω₂ hi hβ1 hβ2.le hβ1' hβ2.le heta_lt hE_int
  exact ⟨heta_lt, hpos_lt, hdt_lt⟩

/-- Without crash penalty (`β = 1`), `optimalAttackPos 1` is the unique global maximizer of
`deltaTByPos` over `[x_a^{min}, 1]`. -/
theorem deltaTByPos_isMaxOn_at_risk_one {cSolo cLurk eBudget pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    IsMaxOn (deltaTByPos cSolo cLurk eBudget)
        (Set.Icc (minAttackPos cSolo cLurk eBudget) 1)
        (optimalAttackPos 1 cSolo cLurk eBudget pCrash N ω i) ∧
      ∀ x ∈ Set.Icc (minAttackPos cSolo cLurk eBudget) 1,
        IsMaxOn (deltaTByPos cSolo cLurk eBudget)
          (Set.Icc (minAttackPos cSolo cLurk eBudget) 1) x →
        x = optimalAttackPos 1 cSolo cLurk eBudget pCrash N ω i := by
  have hobj_eq : ∀ x,
      simpleAttackObjective 1 cSolo cLurk eBudget pCrash N ω i x =
        -deltaTByPos cSolo cLurk eBudget x := fun x ↦ by
    rw [simpleAttackObjective_eq_breakawayObjective, breakawayObjective_one]
  have hmin := isMinOn_optimalAttackPos (zero_le_one : (0 : ℝ) ≤ 1) le_rfl hcL hc he hp hN hω hi
  refine ⟨isMaxOn_iff.mpr fun x hx ↦ ?_, fun x hx hmax ↦ ?_⟩
  · have hle := isMinOn_iff.mp hmin x hx
    rw [hobj_eq, hobj_eq] at hle; linarith
  · refine eq_optimalAttackPos_of_isMinOn zero_le_one le_rfl hcL hc he hp hN hω hi hx
        (isMinOn_iff.mpr fun y hy ↦ ?_)
    have hy' := isMaxOn_iff.mp hmax y hy
    rw [hobj_eq x, hobj_eq y]; linarith

/-- When completely risk-averse (`β = 0`), `optimalAttackPos` equals `minAttackPos`, so it
vanishes iff `C_{d,1} ≤ E*` and is strictly positive iff `E* < C_{d,1}`. -/
theorem optimalAttackPos_zero_risk_cases {cSolo cLurk : ℝ} (eBudget : ℝ) {pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i) :
    optimalAttackPos 0 cSolo cLurk eBudget pCrash N ω i = minAttackPos cSolo cLurk eBudget ∧
      (optimalAttackPos 0 cSolo cLurk eBudget pCrash N ω i = 0 ↔ cSolo ≤ eBudget) ∧
      (0 < optimalAttackPos 0 cSolo cLurk eBudget pCrash N ω i ↔ eBudget < cSolo) := by
  have hopt0 : optimalAttackPos 0 cSolo cLurk eBudget pCrash N ω i =
      minAttackPos cSolo cLurk eBudget := by
    rw [optimalAttackPos_def,
      ite_eq_right (not_lt.mpr (criticalRisk_mem_Ioo hcL hc hp hN hω hi).1.le)]
  refine ⟨hopt0, ?_, ?_⟩
  · rw [hopt0, minAttackPos_eq_zero_iff hc eBudget]
  · rw [hopt0, show (0 < minAttackPos cSolo cLurk eBudget ↔
        minAttackPos cSolo cLurk eBudget ≠ 0) from
      ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (minAttackPos_nonneg cSolo cLurk eBudget) h.symm⟩,
      ne_eq, minAttackPos_eq_zero_iff hc eBudget, not_le]

/-- In the interior regime (`β* < β ≤ 1` and `C_{d,i} < E* < (optimalEta ...)^{-2}`), the
optimal attack position is strictly positive and the associated optimal attack power equals
`powerOfEta cSolo (optimalEta ...)`, independent of the energy budget `E*`. -/
theorem requiredAttackPower_optimalAttackPos_eq_powerOfEta {β cSolo cLurk eBudget pCrash : ℝ}
    (hcL : 0 < cLurk) (hc : cLurk < cSolo) (he : cLurk < eBudget) (hp : 0 < pCrash)
    {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω) {i : ℕ} (hi : 2 ≤ i)
    (hβ1 : criticalRisk cSolo cLurk pCrash N ω i < β) (hβ2 : β ≤ 1)
    (hE_int : eBudget < (optimalEta β cSolo cLurk pCrash N ω i) ^ (-2 : ℤ)) :
    0 < optimalAttackPos β cSolo cLurk eBudget pCrash N ω i ∧
      requiredAttackPower cSolo cLurk eBudget
          (optimalAttackPos β cSolo cLurk eBudget pCrash N ω i) =
        powerOfEta cSolo (optimalEta β cSolo cLurk pCrash N ω i) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  obtain ⟨hmem, _⟩ := optimalEta_spec hcL hc hp hN hω hi hβ1 hβ2
  set η := optimalEta β cSolo cLurk pCrash N ω i
  have hdom := cLurk_mul_sq_lt_one hcL hc hmem.1.le hmem.2
  have hpos_pos : 0 < posOfEta cLurk eBudget η := by
    rw [posOfEta_def]
    have hlt_inv := mul_lt_mul_of_pos_right hE_int (pow_pos hmem.1 2)
    rw [inv_zpow_two_mul_sq hmem.1.ne'] at hlt_inv
    exact div_pos (sub_pos.mpr hlt_inv) (sub_pos.mpr hdom)
  have hopt_eq : optimalAttackPos β cSolo cLurk eBudget pCrash N ω i =
      posOfEta cLurk eBudget η := by
    rw [optimalAttackPos_def, ite_eq_left hβ1, max_eq_left hpos_pos.le]
  have hx_lt1 : posOfEta cLurk eBudget η < 1 := by
    have hm := (optimalAttackPos_mem_Ico hβ2 hcL hc he hp hN hω hi).2
    rwa [hopt_eq] at hm
  have hpow := requiredAttackPower_eq_powerOfEta cLurk eBudget hc0 (by nlinarith [hx_lt1]) hx_lt1
  rw [etaOfPos_posOfEta hmem.1.le he hdom] at hpow
  exact ⟨by rwa [hopt_eq], by rwa [hopt_eq]⟩

/-- As risk tolerance approaches full boldness (`β → 1⁻`), `optimalEta β` converges to the
no-crash limit `optimalEta 1`. -/
theorem tendsto_optimalEta_one_left {cSolo cLurk pCrash : ℝ} (hcL : 0 < cLurk)
    (hc : cLurk < cSolo) (hp : 0 < pCrash) {N : ℕ} (hN : 1 ≤ N) {ω : ℝ} (hω : 0 < ω)
    {i : ℕ} (hi : 2 ≤ i) :
    Filter.Tendsto (fun β ↦ optimalEta β cSolo cLurk pCrash N ω i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (optimalEta 1 cSolo cLurk pCrash N ω i)) := by
  have hc0 : 0 < cSolo := hcL.trans hc
  have hcr := criticalRisk_mem_Ioo hcL hc hp hN hω hi
  set βstar := criticalRisk cSolo cLurk pCrash N ω i
  set η1 := optimalEta 1 cSolo cLurk pCrash N ω i
  obtain ⟨hmem1, hroot1⟩ := optimalEta_spec hcL hc hp hN hω hi hcr.2 le_rfl
  have hpoly1 : etaDerivPoly cSolo cLurk η1 = 0 := by
    rw [depressedCubicLHS_eq_etaDerivPoly] at hroot1; simpa using hroot1
  have hcs_le_cL := Real.rpow_le_rpow_of_nonpos hcL hc.le (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  rw [Metric.tendsto_nhds]; intro ε hε
  set ηHi := min ((η1 + cSolo ^ (-(1 : ℝ) / 2)) / 2) (η1 + ε / 2)
  have hη1_lt : η1 < ηHi := lt_min (by linarith [hmem1.2]) (by linarith)
  have hηHi_lt : ηHi < cSolo ^ (-(1 : ℝ) / 2) := (min_le_left _ _).trans_lt (by linarith [hmem1.2])
  have hpolyHi_neg : etaDerivPoly cSolo cLurk ηHi < 0 := by
    rw [← hpoly1]
    exact etaDerivPoly_strictAntiOn hc0 hcL ⟨hmem1.1.le, hmem1.2.le.trans hcs_le_cL⟩
      ⟨(hmem1.1.trans hη1_lt).le, hηHi_lt.le.trans hcs_le_cL⟩ hη1_lt
  have hcont_β : Continuous (fun β ↦ depressedCubicLHS β cSolo cLurk pCrash N ω i ηHi) := by
    have hrew : (fun β ↦ depressedCubicLHS β cSolo cLurk pCrash N ω i ηHi) =
        fun β ↦ (1 - β) * ((N : ℝ) * condCrashProb N ω i - 1) * (pCrash / (N : ℝ)) +
          β * etaDerivPoly cSolo cLurk ηHi := by
      ext β; exact depressedCubicLHS_eq_etaDerivPoly β cSolo cLurk pCrash N ω i ηHi
    rw [hrew]; fun_prop
  have hev_neg : ∀ᶠ β in nhdsWithin (1 : ℝ) (Set.Iio 1),
      depressedCubicLHS β cSolo cLurk pCrash N ω i ηHi < 0 := by
    have h1 : depressedCubicLHS 1 cSolo cLurk pCrash N ω i ηHi < 0 := by
      rw [depressedCubicLHS_eq_etaDerivPoly]; simpa using hpolyHi_neg
    exact ((hcont_β.continuousAt (x := 1)).tendsto.eventually (gt_mem_nhds h1)).filter_mono
      nhdsWithin_le_nhds
  have hev_gt : ∀ᶠ β in nhdsWithin (1 : ℝ) (Set.Iio 1), βstar < β :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT hcr.2) fun _ h ↦ h.1
  filter_upwards [self_mem_nhdsWithin, hev_gt, hev_neg] with β hβ_lt hβ_gt hneg
  rw [Set.mem_Iio] at hβ_lt
  have hβ_pos : 0 < β := hcr.1.trans hβ_gt
  obtain ⟨hmem_β, hroot_β⟩ := optimalEta_spec hcL hc hp hN hω hi hβ_gt hβ_lt.le
  have hlt1 : η1 < optimalEta β cSolo cLurk pCrash N ω i :=
    optimalEta_strictAntiOn_Ioc hcL hc hp hN hω hi ⟨hβ_gt, hβ_lt.le⟩ ⟨hcr.2, le_rfl⟩ hβ_lt
  have hlt2 : optimalEta β cSolo cLurk pCrash N ω i < ηHi := by
    by_contra hle
    have hanti := depressedCubicLHS_strictAntiOn pCrash hβ_pos hc0 hcL N ω i
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · rw [heq] at hneg; linarith [hroot_β]
    · have := hanti ⟨(hmem1.1.trans hη1_lt).le, hηHi_lt.le.trans hcs_le_cL⟩
        ⟨hmem_β.1.le, hmem_β.2.le.trans hcs_le_cL⟩ hgt
      linarith [hneg, hroot_β]
  have hηHi_le : ηHi ≤ η1 + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exp_neg_half_bounds :
    (923 / 1536 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) ∧ Real.exp (-(1 / 2 : ℝ)) ≤ 933 / 1536 := by
  have hb := Real.exp_bound (x := -(1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  rw [show (∑ m ∈ Finset.range 4, (-(1 / 2 : ℝ)) ^ m / (m.factorial : ℝ)) = 29 / 48 by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num,
    show |(-(1 / 2 : ℝ))| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = 5 / 1536
      by norm_num [Nat.factorial], abs_sub_le_iff] at hb
  constructor <;> linarith

/-- **Concrete Benchmark Theorem**: on the paper's representative parameters (`N = 75`, `i = 5`,
`C_{d,1} = 1.43`, `C_{d,i} = 0.46`, `ω = 0.5`, `P(C) = 2`), `β* ∈ (0.09, 0.10)` (matching
`β* ≈ 0.0949`), and at `E* = 0.6 < 1`, `β = 0.5 > β*` the rider finishes strictly ahead. -/
theorem simpleBreakaway_paper_benchmark :
    ((0 : ℝ) < 46 / 100 ∧ (46 / 100 : ℝ) < 143 / 100 ∧ (0 : ℝ) < 2 ∧ 1 ≤ 75 ∧
        (0 : ℝ) < 1 / 2 ∧ 2 ≤ 5) ∧
      criticalRisk (143 / 100) (46 / 100) 2 75 (1 / 2) 5 ∈ Set.Ioo (9 / 100) (10 / 100) ∧
      0 < deltaTByPos (143 / 100) (46 / 100) (3 / 5)
        (optimalAttackPos (1 / 2) (143 / 100) (46 / 100) (3 / 5) 2 75 (1 / 2) 5) := by
  have hexp := exp_neg_half_bounds
  have he_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
  set R := (1 - Real.exp (-(1 / 2 : ℝ) * (5 : ℝ))) / (1 - Real.exp (-(1 / 2 : ℝ)))
  have hR_eq : R = 1 + Real.exp (-(1 / 2 : ℝ)) + Real.exp (-(1 / 2 : ℝ)) ^ 2 +
      Real.exp (-(1 / 2 : ℝ)) ^ 3 + Real.exp (-(1 / 2 : ℝ)) ^ 4 := by
    dsimp only [R]; rw [show Real.exp (-(1 / 2 : ℝ) * (5 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) ^ 5 by
      rw [← Real.exp_nat_mul]; ring_nf, div_eq_iff (by linarith [hexp.2])]; ring
  set A := (2 / 75 : ℝ) * (R - 1)
  set B := (1 / 2 : ℝ) * (1 - (46 / 100 : ℝ) / (143 / 100))
  have hA_lo : (9 / 91 : ℝ) * B < A := by
    dsimp only [A, B]
    linarith [hR_eq, hexp.1, pow_le_pow_left₀ (by norm_num) hexp.1 2,
      pow_le_pow_left₀ (by norm_num) hexp.1 3, pow_le_pow_left₀ (by norm_num) hexp.1 4,
      show (2 / 75 : ℝ) * ((923 / 1536 : ℝ) + (923 / 1536) ^ 2 + (923 / 1536) ^ 3 +
        (923 / 1536) ^ 4) > (9 / 91 : ℝ) * (1 / 2 * (1 - 46 / 100 / (143 / 100))) by norm_num]
  have hA_hi : A < (1 / 9 : ℝ) * B := by
    dsimp only [A, B]
    linarith [hR_eq, hexp.2, pow_le_pow_left₀ he_nn hexp.2 2, pow_le_pow_left₀ he_nn hexp.2 3,
      pow_le_pow_left₀ he_nn hexp.2 4,
      show (2 / 75 : ℝ) * ((933 / 1536 : ℝ) + (933 / 1536) ^ 2 + (933 / 1536) ^ 3 +
        (933 / 1536) ^ 4) < (1 / 9 : ℝ) * (1 / 2 * (1 - 46 / 100 / (143 / 100))) by norm_num]
  have hAB : 0 < A + B := add_pos ((mul_pos (by norm_num) (by norm_num [B])).trans hA_lo)
    (by norm_num [B])
  have hcr : criticalRisk (143 / 100) (46 / 100) 2 75 (1 / 2) 5 ∈
      Set.Ioo (9 / 100) (10 / 100) := by
    rw [criticalRisk_def]; change A / (A + B) ∈ Set.Ioo (9 / 100 : ℝ) (10 / 100)
    exact ⟨(lt_div_iff₀ hAB).mpr (by nlinarith), (div_lt_iff₀ hAB).mpr (by nlinarith)⟩
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, hcr,
    (deltaTByPos_optimalAttackPos_pos_iff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      (Or.inl (hcr.2.trans (by norm_num)))⟩

end Papers.arxiv_2507_02992
