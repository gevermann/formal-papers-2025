module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16640.MonotoneComplexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iteration-Complexity Regimes of `IneIREG`: Diminishing and Constant Regularization

This module specializes the monotone ergodic bounds of `IneIREG` to diminishing power-law
regularization schedules and constant regularization schedules:

1. **Diminishing regularization** (`diminishingReg`, `IsDiminishingReg`): power-law schedule
   $\eta_k = \eta_0 / (k + 1)^b$ with $\eta_0 \in (0, 1]$ and $b \in (0, 1)$, optimality rate
   $O(k^{-(1 - b)})$, feasibility rate $O(k^{-b})$ via $\sum_{j=1}^k j^{-b} \le k^{1 - b} /
   (1 - b)$, weak-sharpness negative lower bound on $\mathrm{Gap}(\overline{y}_k, H, Q)$,
   non-inertial specializations when $\alpha_k \equiv 0$, and step-ratio limit
   $\eta_{k+1} / \eta_k \to 1$.
2. **Constant regularization and $\varepsilon$-complexity** (`IsConstantReg`): constant schedule
   $\eta_k \equiv \eta_{\mathrm{Const}} > 0$, equivalences with `Antitone α` and summability of
   $\hat{s} = \sum_{k=0}^\infty \delta_k$, optimality, feasibility, and weak-sharpness bounds for
   all $k \ge 1$, and explicit $O(\varepsilon^{-2})$ iteration-complexity threshold ensuring
   $-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
   \varepsilon$, $0 \le \mathrm{Gap}(\overline{y}_k, F, X) \le \varepsilon$, and
   $\mathrm{Gap}(\overline{y}_k, H, Q) \ge -(B_H / \sigma^{1 / M}) \varepsilon^{1 / M}$ when
   $\eta_{\mathrm{Const}} = \varepsilon / (2 \mathcal{D}_0)$.

## Main declarations

- `diminishingReg`, `IsDiminishingReg`, `sum_one_div_add_one_rpow_le`,
  `diminishingReg_optimality`, `diminishingReg_feasibility`,
  `diminishingReg_lowerBound_of_weaklySharp`, `diminishingReg_optimality_zero`,
  `diminishingReg_feasibility_zero`, `diminishingReg_lowerBound_of_weaklySharp_zero`,
  `tendsto_diminishingReg_succ_div`.
- `IsConstantReg`, `IsConstantReg.antitone_div_iff`, `IsConstantReg.summable_delta_div_iff`,
  `IsConstantReg.tsum_delta_div_eq`, `constantReg_optimality`, `constantReg_feasibility`,
  `constantReg_lowerBound_of_weaklySharp`, `one_le_of_ceil_max_le_of_diam_pos`,
  `constantReg_eps_complexity`, `constantReg_eps_lowerBound_of_weaklySharp`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{subsec:dimish}`, `\label{assu:dimish}`, `\label{eq:def.etak}`: `diminishingReg`,
  `IsDiminishingReg`, `IsDiminishingReg.eta_pos`, `IsDiminishingReg.eta_antitone`,
  `IsDiminishingReg.eta_le_one`.
- `\label{the:main}` (`\label{theo:main.seg}`, `\label{eq:sadnight}`, `\label{theo:main.ter}`,
  `\label{eq:sadnight02}`, `\label{eq:integral}`, `\label{theo:main.qua}`,
  `\label{eq:sadnight03}`): `sum_one_div_add_one_rpow_le`, `diminishingReg_optimality`,
  `diminishingReg_feasibility`, `diminishingReg_lowerBound_of_weaklySharp`.
- `\label{rem:wets}`: `diminishingReg_optimality_zero`, `diminishingReg_feasibility_zero`,
  `diminishingReg_lowerBound_of_weaklySharp_zero`, `tendsto_diminishingReg_succ_div`.
- `\label{subsec:constant}`, `\label{assu:etacons}`, `\label{eq:play02}`, `\label{rem:block}`,
  `\label{eq:def.heta}`: `IsConstantReg`, `IsConstantReg.eta_antitone`,
  `IsConstantReg.antitone_div_iff`, `IsConstantReg.summable_delta_div_iff`,
  `IsConstantReg.tsum_delta_div_eq`.
- `\label{the:ofcons}` (`\label{the:ofcons.seg}`, `\label{eq:sadday}`, `\label{the:ofcons.ter}`,
  `\label{eq:sadday02}`, `\label{the:ofcons.qua}`, `\label{eq:sadday03}`):
  `constantReg_optimality`, `constantReg_feasibility`, `constantReg_lowerBound_of_weaklySharp`.
- `\label{the:ofcons02}` (`\label{eq:etaconsb}`, `\label{eq:ubdz}`, `\label{eq:lagrange}`,
  `\label{eq:bertsekas}`, `\label{eq:bertsekas02}`), `\label{rem:bertsekas}`:
  `one_le_of_ceil_max_le_of_diam_pos`, `constantReg_eps_complexity`,
  `constantReg_eps_lowerBound_of_weaklySharp`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

section WeakSharpnessHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem ergodicY_lowerBound_of_feasibility_le {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {lamLow lamHigh σ M B : ℝ} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X)
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) (hk : 1 ≤ k)
    (hfeas_lb : 0 ≤ dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k))
    (hfeas_ub : dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ≤ B) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) * B ^ (1 / M) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) := by
  set ybar := ineIregErgodicY X Ω F H α lam η x₀ k
  set Q := lowerLevelSolSet X F
  have hQ_bdd : Bornology.IsBounded Q := isBounded_lowerLevelSolSet hX_bdd F
  have hybar_mem : ybar ∈ X := ineIregErgodicY_mem hp.X_nonempty hp.X_isClosed hp.X_convex
    (fun j _ ↦ (hlam.lam_pos j).le)
    (ineIregLambdaSum_pos hlam.lamLow_pos (fun j _ ↦ hlam.lamLow_le j) hk)
  have hbase := neg_opNormSup_div_rpow_mul_dualGap_rpow_le_dualGap hp.solSet_nonempty
    (lowerLevelSolSet_subset X F)
    (bddAbove_norm_image_of_isBounded_of_lipschitz hQ_bdd hp.solSet_subset_domH hp.LH_pos.le
      hp.lipH)
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hQ_bdd hp.solSet_subset_domH hp.LH_pos.le
      hp.lipH ybar)
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domF hp.LF_pos.le
      hp.lipF ybar) hsharp hybar_mem
  have hM_pos : 0 < 1 / M := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hsharp.one_le_order)
  have hrpow := Real.rpow_le_rpow hfeas_lb hfeas_ub hM_pos.le
  have hcoef : 0 ≤ opNormSup H Q / σ ^ (1 / M) :=
    div_nonneg (opNormSup_nonneg H Q) (Real.rpow_pos_of_pos hsharp.sigma_pos (1 / M)).le
  linarith [mul_le_mul_of_nonneg_left hrpow hcoef]

end WeakSharpnessHelper

/-! ### Diminishing regularization regime -/

section DiminishingReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diminishing power-law regularization sequence $\eta_k = \eta_0 / (k + 1)^b$. -/
noncomputable def diminishingReg (η₀ b : ℝ) (k : ℕ) : ℝ := η₀ / ((k : ℝ) + 1) ^ b

/-- Definitional formula for `diminishingReg`. -/
theorem diminishingReg_def (η₀ b : ℝ) (k : ℕ) :
    diminishingReg η₀ b k = η₀ / ((k : ℝ) + 1) ^ b := by rfl

@[simp, grind =]
theorem diminishingReg_apply (η₀ b : ℝ) (k : ℕ) :
    diminishingReg η₀ b k = η₀ / ((k : ℝ) + 1) ^ b := by rfl

/-- At iteration `0`, `diminishingReg η₀ b 0` equals `η₀`. -/
theorem diminishingReg_zero (η₀ b : ℝ) : diminishingReg η₀ b 0 = η₀ := by simp

/-- Predicate asserting that $\{\eta_k\}$ follows the diminishing power-law schedule
$\eta_k = \eta_0 / (k + 1)^b$ with $0 < \eta_0 \le 1$ and $0 < b < 1$. -/
def IsDiminishingReg (η : ℕ → ℝ) (η₀ b : ℝ) : Prop :=
  0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < b ∧ b < 1 ∧ ∀ k, η k = diminishingReg η₀ b k

/-- Definitional equality for `IsDiminishingReg`. -/
theorem isDiminishingReg_def (η : ℕ → ℝ) (η₀ b : ℝ) :
    IsDiminishingReg η η₀ b =
      (0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < b ∧ b < 1 ∧ ∀ k, η k = diminishingReg η₀ b k) := by rfl

@[simp, grind =]
theorem isDiminishingReg_iff {η : ℕ → ℝ} {η₀ b : ℝ} :
    IsDiminishingReg η η₀ b ↔
      0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < b ∧ b < 1 ∧ ∀ k, η k = diminishingReg η₀ b k := Iff.rfl

/-- Under `IsDiminishingReg`, every $\eta_k$ is strictly positive. -/
theorem IsDiminishingReg.eta_pos {η : ℕ → ℝ} {η₀ b : ℝ} (h : IsDiminishingReg η η₀ b) (k : ℕ) :
    0 < η k := by
  rw [h.2.2.2.2 k, diminishingReg_apply]
  exact div_pos h.1 (Real.rpow_pos_of_pos (by positivity) b)

/-- Under `IsDiminishingReg`, $\{\eta_k\}$ is nonincreasing. -/
theorem IsDiminishingReg.eta_antitone {η : ℕ → ℝ} {η₀ b : ℝ} (h : IsDiminishingReg η η₀ b) :
    Antitone η := fun i j hij ↦ by
  rw [h.2.2.2.2 i, h.2.2.2.2 j, diminishingReg_apply, diminishingReg_apply]
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  exact div_le_div_of_nonneg_left h.1.le (Real.rpow_pos_of_pos hi_pos b)
    (Real.rpow_le_rpow hi_pos.le (add_le_add_left (Nat.cast_le.mpr hij) 1) h.2.2.1.le)

/-- Under `IsDiminishingReg`, every regularization parameter satisfies $\eta_k \le 1$. -/
theorem IsDiminishingReg.eta_le_one {η : ℕ → ℝ} {η₀ b : ℝ} (h : IsDiminishingReg η η₀ b) (k : ℕ) :
    η k ≤ 1 := by
  refine (h.eta_antitone (Nat.zero_le k)).trans ?_
  rw [h.2.2.2.2 0, diminishingReg_zero]; exact h.2.1

/-- Assembly of `IsMonotoneSchedule` from `IsDiminishingReg` and inertial/stepsize conditions. -/
theorem IsDiminishingReg.toIsMonotoneSchedule {X Ω : Set E} {F H : E → E} {L_F L_H : ℝ}
    {α lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh : ℝ} (hdim : IsDiminishingReg η η₀ b)
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1) (hαη : Antitone (fun k ↦ α k / η k))
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k)) :
    IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh :=
  isMonotoneSchedule_iff.mpr ⟨hα_nonneg, hdim.eta_pos, hdim.eta_antitone, hα0, hαη, hlam, hsum⟩

private theorem one_div_add_one_rpow_le_sub_div {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    1 / ((m : ℝ) + 1) ^ b ≤ (((m : ℝ) + 1) ^ (1 - b) - (m : ℝ) ^ (1 - b)) / (1 - b) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
  set g : ℝ → ℝ := fun x ↦ x ^ (1 - b) / (1 - b)
  set g' : ℝ → ℝ := fun x ↦ x ^ (-b)
  have hd : ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hm_pos.trans_le hx.1
    have hd1 := (Real.hasDerivAt_rpow_const (p := 1 - b) (Or.inl hx_pos.ne')).div_const (1 - b)
    have hval : (1 - b) * x ^ (1 - b - 1) / (1 - b) = g' x := by
      dsimp only [g']; rw [mul_div_cancel_left₀ _ h1b_pos.ne', show (1 : ℝ) - b - 1 = -b by ring]
    rwa [hval] at hd1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (m : ℝ) < (m : ℝ) + 1)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Set.Ioo_subset_Icc_self hx))
  have hc_pos : 0 < c := hm_pos.trans hc.1
  have hslope_eq : g' c = (((m : ℝ) + 1) ^ (1 - b) - (m : ℝ) ^ (1 - b)) / (1 - b) := by
    rw [hslope, show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, div_one]; dsimp only [g]; ring
  rw [← hslope_eq]
  calc 1 / ((m : ℝ) + 1) ^ b
      ≤ 1 / c ^ b := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos b)
        (Real.rpow_le_rpow hc_pos.le hc.2.le hb0.le)
    _ = g' c := by dsimp only [g']; rw [Real.rpow_neg hc_pos.le, one_div]

/-- Power-sum integral comparison bound: for $0 < b < 1$ and $k \ge 1$,
$\sum_{j=0}^{k-1} \frac{1}{(j + 1)^b} \le \frac{k^{1 - b}}{1 - b}$. -/
theorem sum_one_div_add_one_rpow_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ b) ≤ (k : ℝ) ^ (1 - b) / (1 - b) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, Real.one_rpow,
      div_one, Nat.cast_one]
    exact (le_div_iff₀ (sub_pos.mpr hb1)).mpr (by linarith)
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have hstep := one_div_add_one_rpow_le_sub_div hb0 hb1 hm
    rw [sub_div] at hstep; linarith

/-- Ergodic optimality rate of `IneIREG` under diminishing regularization: for $k \ge 1$,
$-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
\frac{1}{k^{1 - b}} \frac{D_X^2}{2^{1 - b} \underline{\lambda} \eta_0} +
\frac{1}{k} \frac{s}{2 \underline{\lambda}}$, where $s = \sum_{j=0}^\infty \delta_j / \eta_j$. -/
theorem diminishingReg_optimality [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hαη : Antitone (fun k ↦ α k / η k)) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k)) {k : ℕ} (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H α lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / (k : ℝ) ^ (1 - b) * (Metric.diam X ^ 2 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀)) +
        1 / (k : ℝ) * ((∑' j, ineIregDelta X Ω F H α lam η x₀ j / η j) / (2 * lamLow)) := by
  have hsched := hdim.toIsMonotoneSchedule hα_nonneg hα0 hαη hlam hsum
  obtain ⟨hlb, hub⟩ := dualGap_ergodicY_optimality hp hX_bdd hx₀ hsched hk
  refine ⟨hlb, hub.trans (add_le_add ?_ ?_)⟩
  · have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_one
    have hlamLow_pos := hlam.lamLow_pos
    have hη₀_pos : 0 < η₀ := hdim.1
    have hk1_le : ((k : ℝ) + 1) ^ b ≤ (2 : ℝ) ^ b * (k : ℝ) ^ b :=
      (Real.rpow_le_rpow (by positivity) (by linarith) hdim.2.2.1.le).trans_eq
        (Real.mul_rpow zero_le_two hk_pos.le)
    have h2_pow : (2 : ℝ) ^ b * (2 : ℝ) ^ (1 - b) = 2 := by
      rw [← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_one]
    have hk_pow : (k : ℝ) ^ b * (k : ℝ) ^ (1 - b) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, add_sub_cancel, Real.rpow_one]
    have h2_1b_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos two_pos (1 - b)
    have hk_1b_pos : (0 : ℝ) < (k : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos hk_pos (1 - b)
    have hprod_le :
        ((k : ℝ) + 1) ^ b * ((2 : ℝ) ^ (1 - b) * (k : ℝ) ^ (1 - b)) ≤ 2 * (k : ℝ) :=
      calc ((k : ℝ) + 1) ^ b * ((2 : ℝ) ^ (1 - b) * (k : ℝ) ^ (1 - b))
          ≤ ((2 : ℝ) ^ b * (k : ℝ) ^ b) * ((2 : ℝ) ^ (1 - b) * (k : ℝ) ^ (1 - b)) :=
            mul_le_mul_of_nonneg_right hk1_le (mul_pos h2_1b_pos hk_1b_pos).le
        _ = ((2 : ℝ) ^ b * (2 : ℝ) ^ (1 - b)) * ((k : ℝ) ^ b * (k : ℝ) ^ (1 - b)) := by ring
        _ = 2 * (k : ℝ) := by rw [h2_pow, hk_pow]
    have hk1_b_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ b := Real.rpow_pos_of_pos (by positivity) b
    have hcoeff : 1 / ((k : ℝ) * η k) * (1 / (2 * lamLow)) ≤
        1 / (k : ℝ) ^ (1 - b) * (1 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀)) := by
      rw [hdim.2.2.2.2 k, diminishingReg_apply]
      have hlhs : 1 / ((k : ℝ) * (η₀ / ((k : ℝ) + 1) ^ b)) * (1 / (2 * lamLow)) =
          ((k : ℝ) + 1) ^ b / (2 * (k : ℝ) * lamLow * η₀) := by
        field_simp [hk_pos.ne', hη₀_pos.ne', hlamLow_pos.ne', hk1_b_pos.ne']
      have hrhs : 1 / (k : ℝ) ^ (1 - b) * (1 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀)) =
          1 / ((2 : ℝ) ^ (1 - b) * (k : ℝ) ^ (1 - b) * lamLow * η₀) := by
        field_simp [hk_1b_pos.ne', h2_1b_pos.ne', hlamLow_pos.ne', hη₀_pos.ne']
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hprod_le (mul_pos hlamLow_pos hη₀_pos).le]
    calc 1 / ((k : ℝ) * η k) * (Metric.diam X ^ 2 / (2 * lamLow))
        = Metric.diam X ^ 2 * (1 / ((k : ℝ) * η k) * (1 / (2 * lamLow))) := by ring
      _ ≤ Metric.diam X ^ 2 *
            (1 / (k : ℝ) ^ (1 - b) * (1 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀))) :=
          mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
      _ = 1 / (k : ℝ) ^ (1 - b) *
            (Metric.diam X ^ 2 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀)) := by ring
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hlamLow_pos := hlam.lamLow_pos
    have hpart := hsum.sum_le_tsum (Finset.range k) fun j _ ↦
      div_nonneg (ineIregDelta_nonneg (hα_nonneg j)) (hdim.eta_pos j).le
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpart hk_pos.le)
      (by positivity)).trans_eq (by ring)

/-- Ergodic feasibility rate of `IneIREG` under diminishing regularization: for $k \ge 1$,
$0 \le \mathrm{Gap}(\overline{y}_k, F, X) \le \frac{1}{k} \frac{D_X^2}{2 \underline{\lambda}} +
\frac{1}{k} \frac{s}{2 \underline{\lambda}} +
\frac{1}{k^b} \frac{\eta_0 \overline{\lambda} C_H D_X}{(1 - b) \underline{\lambda}}$. -/
theorem diminishingReg_feasibility [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hαη : Antitone (fun k ↦ α k / η k)) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k)) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        1 / (k : ℝ) * ((∑' j, ineIregDelta X Ω F H α lam η x₀ j / η j) / (2 * lamLow)) +
        1 / (k : ℝ) ^ b *
          (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow)) := by
  have hsched := hdim.toIsMonotoneSchedule hα_nonneg hα0 hαη hlam hsum
  obtain ⟨hlb, hub⟩ := dualGap_ergodicY_feasibility hp hX_bdd hx₀ hsched hk
  refine ⟨hlb, hub.trans (add_le_add (add_le_add le_rfl ?_) ?_)⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hlamLow_pos := hlam.lamLow_pos
    have hδ_le_div : ∀ j, ineIregDelta X Ω F H α lam η x₀ j ≤
        ineIregDelta X Ω F H α lam η x₀ j / η j := fun j ↦ by
      have hη_pos := hdim.eta_pos j
      calc ineIregDelta X Ω F H α lam η x₀ j
          = (ineIregDelta X Ω F H α lam η x₀ j / η j) * η j := (div_mul_cancel₀ _ hη_pos.ne').symm
        _ ≤ (ineIregDelta X Ω F H α lam η x₀ j / η j) * 1 := mul_le_mul_of_nonneg_left
            (hdim.eta_le_one j) (div_nonneg (ineIregDelta_nonneg (hα_nonneg j)) hη_pos.le)
        _ = _ := mul_one _
    have hsum_δ := (Finset.sum_le_sum fun j _ ↦ hδ_le_div j).trans
      (hsum.sum_le_tsum (Finset.range k) fun j _ ↦
        div_nonneg (ineIregDelta_nonneg (hα_nonneg j)) (hdim.eta_pos j).le)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_δ hk_pos.le)
      (by positivity)).trans_eq (by ring)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hlamLow_pos := hlam.lamLow_pos
    have hlamHigh_pos := hlamLow_pos.trans_le hlam.lamLow_le_lamHigh
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hdim.2.2.2.1
    have hη_sum : (∑ j ∈ Finset.range k, η j) ≤ η₀ * ((k : ℝ) ^ (1 - b) / (1 - b)) := by
      have heq : (∑ j ∈ Finset.range k, η j) =
          η₀ * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hdim.2.2.2.2 j, diminishingReg_apply, mul_one_div]
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (sum_one_div_add_one_rpow_le hdim.2.2.1 hdim.2.2.2.1 hk) hdim.1.le
    have hkb_pos : (0 : ℝ) < (k : ℝ) ^ b := Real.rpow_pos_of_pos hk_pos b
    have hk1b_pos : (0 : ℝ) < (k : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos hk_pos (1 - b)
    have hk_div : (k : ℝ) ^ (1 - b) / (k : ℝ) = 1 / (k : ℝ) ^ b := by
      rw [div_eq_iff hk_pos.ne', one_div_mul_eq_div, eq_div_iff hkb_pos.ne',
        ← Real.rpow_add hk_pos, sub_add_cancel, Real.rpow_one]
    have hCH : 0 ≤ opNormSup H X := opNormSup_nonneg H X
    have hD : 0 ≤ Metric.diam X := Metric.diam_nonneg
    calc (∑ j ∈ Finset.range k, η j) / (k : ℝ) *
            (lamHigh * opNormSup H X * Metric.diam X / lamLow)
        ≤ (η₀ * ((k : ℝ) ^ (1 - b) / (1 - b))) / (k : ℝ) *
            (lamHigh * opNormSup H X * Metric.diam X / lamLow) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη_sum hk_pos.le) (by positivity)
      _ = ((k : ℝ) ^ (1 - b) / (k : ℝ)) *
            (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow)) := by
          field_simp [hk_pos.ne', h1b_pos.ne', hlamLow_pos.ne']
      _ = 1 / (k : ℝ) ^ b *
            (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow)) := by rw [hk_div]

/-- Weak-sharpness negative lower bound on $\mathrm{Gap}(\overline{y}_k, H, Q)$ under diminishing
regularization when $Q$ is $\sigma$-weakly sharp of order $M \ge 1$. -/
theorem diminishingReg_lowerBound_of_weaklySharp [CompleteSpace E] {X Ω domF domH : Set E}
    {F H : E → E} {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh σ M : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hαη : Antitone (fun k ↦ α k / η k)) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k))
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) {k : ℕ} (hk : 1 ≤ k) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) *
        (1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
          1 / (k : ℝ) * ((∑' j, ineIregDelta X Ω F H α lam η x₀ j / η j) / (2 * lamLow)) +
          1 / (k : ℝ) ^ b *
            (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow))) ^
          (1 / M) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) := by
  obtain ⟨hlb, hub⟩ :=
    diminishingReg_feasibility hp hX_bdd hx₀ hdim hα_nonneg hα0 hαη hlam hsum hk
  exact ergodicY_lowerBound_of_feasibility_le hp hX_bdd hlam hsharp hk hlb hub

/-- Non-inertial specialization ($\alpha_k \equiv 0$) of `diminishingReg_optimality`. -/
theorem diminishingReg_optimality_zero [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    {k : ℕ} (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ≤
      1 / (k : ℝ) ^ (1 - b) *
        (Metric.diam X ^ 2 / ((2 : ℝ) ^ (1 - b) * lamLow * η₀)) := by
  have hsched := isMonotoneSchedule_zero X Ω F H x₀ hdim.eta_pos hdim.eta_antitone hlam
  simpa using diminishingReg_optimality hp hX_bdd hx₀ hdim hsched.alpha_nonneg
    hsched.alpha_zero_mem hsched.alpha_div_eta_antitone hlam hsched.summable_delta_div_eta hk

/-- Non-inertial specialization ($\alpha_k \equiv 0$) of `diminishingReg_feasibility`. -/
theorem diminishingReg_feasibility_zero [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ≤
      1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        1 / (k : ℝ) ^ b *
          (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow)) := by
  have hsched := isMonotoneSchedule_zero X Ω F H x₀ hdim.eta_pos hdim.eta_antitone hlam
  simpa using diminishingReg_feasibility hp hX_bdd hx₀ hdim hsched.alpha_nonneg
    hsched.alpha_zero_mem hsched.alpha_div_eta_antitone hlam hsched.summable_delta_div_eta hk

/-- Non-inertial specialization ($\alpha_k \equiv 0$) of
`diminishingReg_lowerBound_of_weaklySharp`. -/
theorem diminishingReg_lowerBound_of_weaklySharp_zero [CompleteSpace E] {X Ω domF domH : Set E}
    {F H : E → E} {L_F L_H : ℝ} {lam η : ℕ → ℝ} {x₀ : E} {η₀ b lamLow lamHigh σ M : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hdim : IsDiminishingReg η η₀ b) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) {k : ℕ} (hk : 1 ≤ k) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) *
        (1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
          1 / (k : ℝ) ^ b *
            (η₀ * lamHigh * opNormSup H X * Metric.diam X / ((1 - b) * lamLow))) ^
          (1 / M) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) := by
  have hsched := isMonotoneSchedule_zero X Ω F H x₀ hdim.eta_pos hdim.eta_antitone hlam
  simpa using diminishingReg_lowerBound_of_weaklySharp hp hX_bdd hx₀ hdim hsched.alpha_nonneg
    hsched.alpha_zero_mem hsched.alpha_div_eta_antitone hlam hsched.summable_delta_div_eta
    hsharp hk

/-- Consecutive-term ratio limit $\lim_{k \to \infty} \eta_{k+1} / \eta_k = 1$ for
`diminishingReg η₀ b` whenever $\eta_0 > 0$. -/
theorem tendsto_diminishingReg_succ_div {η₀ : ℝ} (hη₀ : 0 < η₀) (b : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ diminishingReg η₀ b (k + 1) / diminishingReg η₀ b k)
      Filter.atTop (nhds 1) := by
  have heq : (fun k : ℕ ↦ diminishingReg η₀ b (k + 1) / diminishingReg η₀ b k) =
      fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) ^ b := by
    ext k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1_rpow := Real.rpow_pos_of_pos hk1_pos b
    have hk2_rpow := Real.rpow_pos_of_pos hk2_pos b
    rw [diminishingReg_apply, diminishingReg_apply, Nat.cast_add_one,
      show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    have hdiv : (η₀ / ((k : ℝ) + 2) ^ b) / (η₀ / ((k : ℝ) + 1) ^ b) =
        ((k : ℝ) + 1) ^ b / ((k : ℝ) + 2) ^ b := by
      field_simp [hη₀.ne', hk1_rpow.ne', hk2_rpow.ne']
    have hbase : ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 - ((k : ℝ) + 2)⁻¹ := by
      field_simp [hk2_pos.ne']; ring
    rw [hdiv, ← Real.div_rpow hk1_pos.le hk2_pos.le b, hbase]
  rw [heq]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  have hsub : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  simpa only [Real.one_rpow] using hsub.rpow_const (Or.inl one_ne_zero)

end DiminishingReg

/-! ### Constant regularization regime and $\varepsilon$-complexity -/

section ConstantReg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate asserting that $\{\eta_k\}$ is a positive constant sequence
$\eta_k \equiv \eta_{\mathrm{Const}} > 0$. -/
def IsConstantReg (η : ℕ → ℝ) (ηConst : ℝ) : Prop := 0 < ηConst ∧ ∀ k, η k = ηConst

/-- Definitional equality for `IsConstantReg`. -/
theorem isConstantReg_def (η : ℕ → ℝ) (ηConst : ℝ) :
    IsConstantReg η ηConst = (0 < ηConst ∧ ∀ k, η k = ηConst) := by rfl

@[simp, grind =]
theorem isConstantReg_iff {η : ℕ → ℝ} {ηConst : ℝ} :
    IsConstantReg η ηConst ↔ 0 < ηConst ∧ ∀ k, η k = ηConst := Iff.rfl

/-- Positivity `0 < η k` at every iteration `k` under `IsConstantReg`. -/
theorem IsConstantReg.eta_pos {η : ℕ → ℝ} {ηConst : ℝ} (h : IsConstantReg η ηConst) (k : ℕ) :
    0 < η k := h.2 k ▸ h.1

/-- Under `IsConstantReg`, $\{\eta_k\}$ is nonincreasing. -/
theorem IsConstantReg.eta_antitone {η : ℕ → ℝ} {ηConst : ℝ} (h : IsConstantReg η ηConst) :
    Antitone η := fun i j _ ↦ by rw [h.2 i, h.2 j]

/-- Under `IsConstantReg`, `Antitone (fun k ↦ α k / η k)` is equivalent to `Antitone α`. -/
theorem IsConstantReg.antitone_div_iff {η : ℕ → ℝ} {ηConst : ℝ} (h : IsConstantReg η ηConst)
    (α : ℕ → ℝ) : Antitone (fun k ↦ α k / η k) ↔ Antitone α := by
  refine ⟨fun hdiv i j hij ↦ ?_, fun hα i j hij ↦ ?_⟩
  · have hle := hdiv hij; dsimp only at hle
    rwa [h.2 i, h.2 j, div_le_div_iff_of_pos_right h.1] at hle
  · dsimp only; rw [h.2 i, h.2 j, div_le_div_iff_of_pos_right h.1]; exact hα hij

/-- Under `IsConstantReg`, summability of $\delta_k / \eta_k$ is equivalent to summability of
$\delta_k$. -/
theorem IsConstantReg.summable_delta_div_iff {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ : E} {ηConst : ℝ} (h : IsConstantReg η ηConst) :
    Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) ↔
      Summable (ineIregDelta X Ω F H α lam η x₀) := by
  have heq : (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) =
      fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / ηConst := by ext k; rw [h.2 k]
  rw [heq]
  exact ⟨fun hdiv ↦ by simpa only [div_mul_cancel₀ _ h.1.ne'] using hdiv.mul_right ηConst,
    fun hsum ↦ hsum.div_const ηConst⟩

/-- Under `IsConstantReg`, $\sum_{k=0}^\infty \delta_k / \eta_k = (\sum_{k=0}^\infty \delta_k) /
\eta_{\mathrm{Const}}$. -/
theorem IsConstantReg.tsum_delta_div_eq {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ : E} {ηConst : ℝ} (h : IsConstantReg η ηConst) :
    (∑' k, ineIregDelta X Ω F H α lam η x₀ k / η k) =
      (∑' k, ineIregDelta X Ω F H α lam η x₀ k) / ηConst := by
  simp only [h.2, tsum_div_const]

/-- Assembly of `IsMonotoneSchedule` from `IsConstantReg`, `Antitone α`, and
`Summable (ineIregDelta ...)`. -/
theorem IsConstantReg.toIsMonotoneSchedule {X Ω : Set E} {F H : E → E} {L_F L_H : ℝ}
    {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh : ℝ} (hconst : IsConstantReg η ηConst)
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1) (hα_anti : Antitone α)
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀)) :
    IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh :=
  isMonotoneSchedule_iff.mpr
    ⟨hα_nonneg, hconst.eta_pos, hconst.eta_antitone, hα0,
      (hconst.antitone_div_iff α).mpr hα_anti, hlam, hconst.summable_delta_div_iff.mpr hsum⟩

/-- Ergodic optimality bound of `IneIREG` under constant regularization: for $k \ge 1$,
$-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
\frac{1}{k} \frac{D_X^2 + \hat{s}}{2 \underline{\lambda} \eta_{\mathrm{Const}}}$,
where $\hat{s} = \sum_{j=0}^\infty \delta_j$. -/
theorem constantReg_optimality [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hconst : IsConstantReg η ηConst) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hα_anti : Antitone α) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀)) {k : ℕ} (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H α lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / (k : ℝ) *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) /
          (2 * lamLow * ηConst)) := by
  have hsched := hconst.toIsMonotoneSchedule hα_nonneg hα0 hα_anti hlam hsum
  obtain ⟨hlb, hub⟩ := dualGap_ergodicY_optimality hp hX_bdd hx₀ hsched hk
  refine ⟨hlb, hub.trans ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlamLow_pos := hlam.lamLow_pos
  have hη_pos := hconst.1
  have hpart : (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j / η j) ≤
      (∑' j, ineIregDelta X Ω F H α lam η x₀ j) / ηConst := by
    simp only [hconst.2, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (hsum.sum_le_tsum (Finset.range k) fun j _ ↦ ineIregDelta_nonneg (hα_nonneg j)) hη_pos.le
  have hterm : (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j / η j) / (k : ℝ) *
        (1 / (2 * lamLow)) ≤
      ((∑' j, ineIregDelta X Ω F H α lam η x₀ j) / ηConst) / (k : ℝ) * (1 / (2 * lamLow)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpart hk_pos.le) (by positivity)
  rw [hconst.2 k]
  have hrhs : 1 / ((k : ℝ) * ηConst) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        ((∑' j, ineIregDelta X Ω F H α lam η x₀ j) / ηConst) / (k : ℝ) * (1 / (2 * lamLow)) =
      1 / (k : ℝ) *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) /
          (2 * lamLow * ηConst)) := by
    field_simp [hk_pos.ne', hlamLow_pos.ne', hη_pos.ne']
  linarith

/-- Ergodic feasibility bound of `IneIREG` under constant regularization: for $k \ge 1$,
$0 \le \mathrm{Gap}(\overline{y}_k, F, X) \le \frac{1}{k} \frac{D_X^2 + \hat{s}}{2
\underline{\lambda}} +
\eta_{\mathrm{Const}} \frac{\overline{\lambda} C_H D_X}{\underline{\lambda}}$. -/
theorem constantReg_feasibility [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hconst : IsConstantReg η ηConst) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hα_anti : Antitone α) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀)) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / (k : ℝ) *
          ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / (2 * lamLow)) +
        ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
  have hsched := hconst.toIsMonotoneSchedule hα_nonneg hα0 hα_anti hlam hsum
  obtain ⟨hlb, hub⟩ := dualGap_ergodicY_feasibility hp hX_bdd hx₀ hsched hk
  refine ⟨hlb, hub.trans ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlamLow_pos := hlam.lamLow_pos
  have hpart := hsum.sum_le_tsum (Finset.range k) fun j _ ↦ ineIregDelta_nonneg (hα_nonneg j)
  have hterm : (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j) / (k : ℝ) *
        (1 / (2 * lamLow)) ≤
      (∑' j, ineIregDelta X Ω F H α lam η x₀ j) / (k : ℝ) * (1 / (2 * lamLow)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpart hk_pos.le) (by positivity)
  have hη_sum : (∑ j ∈ Finset.range k, η j) / (k : ℝ) = ηConst := by
    have heq : (∑ j ∈ Finset.range k, η j) = (k : ℝ) * ηConst := by simp [hconst.2]
    rw [heq, mul_div_cancel_left₀ _ hk_pos.ne']
  rw [hη_sum]
  have hrhs : 1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        (∑' j, ineIregDelta X Ω F H α lam η x₀ j) / (k : ℝ) * (1 / (2 * lamLow)) =
      1 / (k : ℝ) *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / (2 * lamLow)) := by
    field_simp [hk_pos.ne', hlamLow_pos.ne']
  linarith

/-- Weak-sharpness negative lower bound on $\mathrm{Gap}(\overline{y}_k, H, Q)$ under constant
regularization when $Q$ is $\sigma$-weakly sharp of order $M \ge 1$. -/
theorem constantReg_lowerBound_of_weaklySharp [CompleteSpace E] {X Ω domF domH : Set E}
    {F H : E → E} {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh σ M : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hconst : IsConstantReg η ηConst) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hα_anti : Antitone α) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀))
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) {k : ℕ} (hk : 1 ≤ k) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) *
        (1 / (k : ℝ) *
            ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / (2 * lamLow)) +
          ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow)) ^ (1 / M) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) := by
  obtain ⟨hlb, hub⟩ :=
    constantReg_feasibility hp hX_bdd hx₀ hconst hα_nonneg hα0 hα_anti hlam hsum hk
  exact ergodicY_lowerBound_of_feasibility_le hp hX_bdd hlam hsharp hk hlb hub

/-- Whenever $\mathrm{diam}(X) > 0$, $\varepsilon > 0$, $\underline{\lambda} > 0$, and
$\alpha_j \ge 0$, the ceiling complexity threshold automatically implies $1 \le k$. -/
theorem one_le_of_ceil_max_le_of_diam_pos {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ : E} {ε D₀ lamLow : ℝ} {k : ℕ} (hdiam : 0 < Metric.diam X) (hε : 0 < ε)
    (hlamLow : 0 < lamLow) (hα_nonneg : ∀ j, 0 ≤ α j)
    (hk : max
      ⌈1 / ε ^ 2 *
        (D₀ * (Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉
      ⌈1 / ε *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉ ≤ (k : ℤ)) :
    1 ≤ k := by
  have hA_pos : 0 < Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hdiam)
      (tsum_nonneg fun j ↦ ineIregDelta_nonneg (hα_nonneg j))
  have hceil_pos : (0 : ℤ) < ⌈1 / ε *
      ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉ :=
    Int.ceil_pos.mpr (by positivity)
  exact Int.ofNat_le.mp ((Int.add_one_le_iff.mpr hceil_pos).trans ((le_max_right _ _).trans hk))

/-- Explicit $\varepsilon$-iteration complexity under tuned constant regularization
$\eta_{\mathrm{Const}} = \varepsilon / (2 \mathcal{D}_0)$ with
$\mathcal{D}_0 \ge \overline{\lambda} C_H D_X / \underline{\lambda}$: for every $k \ge 1$ above
the ceiling threshold, both optimality and feasibility dual gaps are bounded above by
$\varepsilon$. -/
theorem constantReg_eps_complexity [CompleteSpace E] {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh ε D₀ : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hconst : IsConstantReg η ηConst) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hα_anti : Antitone α) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀)) (hε : 0 < ε) (hD₀ : 0 < D₀)
    (hub : lamHigh * opNormSup H X * Metric.diam X / lamLow ≤ D₀)
    (hηConst : ηConst = ε / (2 * D₀)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : max
      ⌈1 / ε ^ 2 *
        (D₀ * (Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉
      ⌈1 / ε *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉ ≤ (k : ℤ)) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H α lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ≤ ε ∧
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ≤ ε := by
  obtain ⟨hopt_lb, hopt_ub⟩ :=
    constantReg_optimality hp hX_bdd hx₀ hconst hα_nonneg hα0 hα_anti hlam hsum hk1
  obtain ⟨hfeas_lb, hfeas_ub⟩ :=
    constantReg_feasibility hp hX_bdd hx₀ hconst hα_nonneg hα0 hα_anti hlam hsum hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hlamLow_pos := hlam.lamLow_pos
  set A := Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j
  have hk_left : 1 / ε ^ 2 * (D₀ * A / lamLow) ≤ (k : ℝ) := by
    have h1 : (⌈1 / ε ^ 2 * (D₀ * A / lamLow)⌉ : ℝ) ≤ ((k : ℤ) : ℝ) :=
      Int.cast_mono ((le_max_left _ _).trans hk)
    rw [Int.cast_natCast] at h1; exact (Int.le_ceil _).trans h1
  have hk_right : 1 / ε * (A / lamLow) ≤ (k : ℝ) := by
    have h1 : (⌈1 / ε * (A / lamLow)⌉ : ℝ) ≤ ((k : ℤ) : ℝ) :=
      Int.cast_mono ((le_max_right _ _).trans hk)
    rw [Int.cast_natCast] at h1; exact (Int.le_ceil _).trans h1
  refine ⟨hopt_lb, hopt_ub.trans ?_, hfeas_lb, hfeas_ub.trans ?_⟩
  · rw [hηConst]
    have hrewrite : 1 / (k : ℝ) * (A / (2 * lamLow * (ε / (2 * D₀)))) =
        (1 / ε ^ 2 * (D₀ * A / lamLow)) * ε / (k : ℝ) := by
      field_simp [hk_pos.ne', hlamLow_pos.ne', hε.ne', hD₀.ne']
    rw [hrewrite, div_le_iff₀ hk_pos]
    nlinarith [mul_le_mul_of_nonneg_right hk_left hε.le]
  · have hfirst : 1 / (k : ℝ) * (A / (2 * lamLow)) ≤ ε / 2 := by
      have hrewrite : 1 / (k : ℝ) * (A / (2 * lamLow)) =
          (1 / ε * (A / lamLow)) * (ε / 2) / (k : ℝ) := by
        field_simp [hk_pos.ne', hlamLow_pos.ne', hε.ne']
      rw [hrewrite, div_le_iff₀ hk_pos]
      nlinarith [mul_le_mul_of_nonneg_right hk_right hε.le]
    have hsecond : ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow) ≤ ε / 2 :=
      calc ηConst * (lamHigh * opNormSup H X * Metric.diam X / lamLow)
          ≤ ηConst * D₀ := mul_le_mul_of_nonneg_left hub hconst.1.le
        _ = ε / 2 := by rw [hηConst]; field_simp [hD₀.ne']
    linarith

/-- Under the hypotheses of `constantReg_eps_complexity` together with $\sigma$-weak sharpness of
order $M \ge 1$ on $Q$, the optimality dual gap also satisfies
$-(B_H / \sigma^{1 / M}) \varepsilon^{1 / M} \le \mathrm{Gap}(\overline{y}_k, H, Q)$. -/
theorem constantReg_eps_lowerBound_of_weaklySharp [CompleteSpace E] {X Ω domF domH : Set E}
    {F H : E → E} {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {ηConst lamLow lamHigh ε D₀ σ M : ℝ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hconst : IsConstantReg η ηConst) (hα_nonneg : ∀ k, 0 ≤ α k) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hα_anti : Antitone α) (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (hsum : Summable (ineIregDelta X Ω F H α lam η x₀))
    (hsharp : IsWeaklySharpVISolSet F X (lowerLevelSolSet X F) σ M) (hε : 0 < ε) (hD₀ : 0 < D₀)
    (hub : lamHigh * opNormSup H X * Metric.diam X / lamLow ≤ D₀)
    (hηConst : ηConst = ε / (2 * D₀)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : max
      ⌈1 / ε ^ 2 *
        (D₀ * (Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉
      ⌈1 / ε *
        ((Metric.diam X ^ 2 + ∑' j, ineIregDelta X Ω F H α lam η x₀ j) / lamLow)⌉ ≤ (k : ℤ)) :
    -(opNormSup H (lowerLevelSolSet X F) / σ ^ (1 / M)) * ε ^ (1 / M) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) := by
  obtain ⟨_, _, hfeas_lb, hfeas_ub⟩ :=
    constantReg_eps_complexity hp hX_bdd hx₀ hconst hα_nonneg hα0 hα_anti hlam hsum
      hε hD₀ hub hηConst hk1 hk
  exact ergodicY_lowerBound_of_feasibility_le hp hX_bdd hlam hsharp hk1 hfeas_lb hfeas_ub

end ConstantReg

end Papers.arxiv_2507_16640
