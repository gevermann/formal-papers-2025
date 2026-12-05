module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2505_13680.CoreTrichotomy

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Utility Profiles, Deviation Profiles, and Weakest-Type Best Responses

This module formalizes utility profiles, deviation profiles, Lemma 4.1, and Theorem 4.2 from
Section 4
("Our New Core-Selecting CAs and their Properties", lines 155–184) of
Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New
Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`):

1. **Utility and deviation profiles (`Section 4`, line 155)**:
   defines the canonical domain of valid normalized non-negative bidder bids
   `nonnegValuationSet` ($\mathbb{R}_{\ge 0}^{2^M}$ with $v_i(\emptyset) = 0$), bidder $i$'s
   maximum obtainable utility from misreporting over an arbitrary bid domain $D$
   (`maxMisreportUtilityOn D` and unrestricted `maxMisreportUtility`) and deviation gain
   (`deviationGainOn D` and `deviationGain`), bridging directly to `GameTheory.playerRegretOn`
   (`deviationGainOn_eq_playerRegretOn`, `deviationGain_eq_playerRegretOn`).
2. **Upper bound on misreport utility above WT (Lemma 4.1)**:
   proves that if $\hat{\vec{p}}$ implements the efficient allocation with $\hat{p}_i \ge
   p_i^{\mathrm{WT}}$ on bid domain $D$, then $\mu_i^{\hat{p}}(\vec{v}) \le v_i(S_i(\vec{v})) -
   p_i^{\mathrm{WT}}(\vec{v})$ (`maxMisreportUtilityOn_le_wtUtility`,
   `maxMisreportUtility_le_wtUtility`) and
   $\delta_i^{\hat{p}}(\vec{v}) \le \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$
   (`deviationGainOn_le_sub_wtPayment`, `deviationGain_le_sub_wtPayment`).
3. **Weakest-type misreport best response (Theorem 4.2)**:
   defines `weakestTypeMisreport` ($v_i'(S_i^*) = p_i^{\mathrm{WT}}(\vec{v})$, $v_i'(S) = 0$ for
   $S \neq S_i^*$), proves it preserves $S_i^*$ strictly when $p_i^{\mathrm{VCG}} <
   p_i^{\mathrm{WT}}$ (`eq_of_isEfficientAllocation_weakestTypeMisreport`) and admits a boundary
   tie-breaking counterexample at $p_i^{\mathrm{VCG}} = p_i^{\mathrm{WT}}$
   (`counterexample_theorem_4_2_unfavorable_tie_breaking`), and defines the $\varepsilon$-perturbed
   single-bundle bids `weakestTypeEpsMisreport` ($\varepsilon > 0$) lying in
   `nonnegValuationSet` that preserve $S_i^*$ without tie-breaking
   (`eq_of_isEfficientAllocation_weakestTypeEpsMisreport`), yielding exact identities
   $\mu_i^{\hat{p}}(\vec{v}) = v_i(S_i^*) - p_i^{\mathrm{WT}}(\vec{v})$ and
   $\delta_i^{\hat{p}}(\vec{v}) = \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$ on both
   `nonnegValuationSet` and `Set.univ`.

## Main declarations

- `Papers.arxiv_2505_13680.nonnegValuationSet`,
  `Papers.arxiv_2505_13680.maxMisreportUtilityOn`,
  `Papers.arxiv_2505_13680.deviationGainOn`,
  `Papers.arxiv_2505_13680.maxMisreportUtility`,
  `Papers.arxiv_2505_13680.deviationGain`,
  `Papers.arxiv_2505_13680.deviationGainOn_eq_playerRegretOn`,
  `Papers.arxiv_2505_13680.deviationGain_eq_playerRegretOn`.
- `Papers.arxiv_2505_13680.maxMisreportUtilityOn_le_wtUtility`,
  `Papers.arxiv_2505_13680.maxMisreportUtility_le_wtUtility`,
  `Papers.arxiv_2505_13680.deviationGainOn_le_sub_wtPayment`,
  `Papers.arxiv_2505_13680.deviationGain_le_sub_wtPayment`.
- `Papers.arxiv_2505_13680.weakestTypeMisreport`,
  `Papers.arxiv_2505_13680.isNonnegValuation_weakestTypeMisreport`,
  `Papers.arxiv_2505_13680.isEfficientAllocation_weakestTypeMisreport_of_vcg_le`,
  `Papers.arxiv_2505_13680.eq_of_isEfficientAllocation_weakestTypeMisreport`,
  `Papers.arxiv_2505_13680.weakestTypeMisreport_best_responseOn`,
  `Papers.arxiv_2505_13680.weakestTypeMisreport_best_response`,
  `Papers.arxiv_2505_13680.counterexample_theorem_4_2_unfavorable_tie_breaking`.
- `Papers.arxiv_2505_13680.weakestTypeEpsMisreport`,
  `Papers.arxiv_2505_13680.isNonnegValuation_weakestTypeEpsMisreport`,
  `Papers.arxiv_2505_13680.eq_of_isEfficientAllocation_weakestTypeEpsMisreport`,
  `Papers.arxiv_2505_13680.wtPayment_update_weakestTypeEpsMisreport`,
  `Papers.arxiv_2505_13680.maxMisreportUtilityOn_eq_wtUtility`,
  `Papers.arxiv_2505_13680.maxMisreportUtility_eq_wtUtility`,
  `Papers.arxiv_2505_13680.maxMisreportUtilityOn_nonnegValuationSet_eq_wtUtility`,
  `Papers.arxiv_2505_13680.deviationGainOn_eq_sub_wtPayment`,
  `Papers.arxiv_2505_13680.deviationGain_eq_sub_wtPayment`,
  `Papers.arxiv_2505_13680.deviationGainOn_nonnegValuationSet_eq_sub_wtPayment`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 4,
lines 151–184):
- Utility and deviation profiles (Section 4, line 155): `nonnegValuationSet`,
  `maxMisreportUtilityOn`, `deviationGainOn`, `maxMisreportUtility`, `deviationGain`,
  `deviationGainOn_eq_playerRegretOn`, `deviationGain_eq_playerRegretOn`,
  `reportingUtility_le_maxMisreportUtilityOn`, `reportingUtility_le_maxMisreportUtility`,
  `deviationGainOn_nonneg`, `deviationGain_nonneg`,
  `deviationGainOn_eq_zero_of_isIncentiveCompatible`,
  `deviationGain_eq_zero_of_isIncentiveCompatible`.
- Lemma 4.1 (`\label{lemma:max_utility}`, line 168): `maxMisreportUtilityOn_le_wtUtility`,
  `maxMisreportUtility_le_wtUtility`, `deviationGainOn_le_sub_wtPayment`,
  `deviationGain_le_sub_wtPayment`.
- Theorem 4.2 (`\label{theorem:best_response}`, line 178): `weakestTypeMisreport`,
  `isNonnegValuation_weakestTypeMisreport`,
  `isEfficientAllocation_weakestTypeMisreport_of_vcg_le`,
  `eq_of_isEfficientAllocation_weakestTypeMisreport`, `weakestTypeMisreport_best_responseOn`,
  `weakestTypeMisreport_best_response`, `counterexample_theorem_4_2_unfavorable_tie_breaking`,
  `weakestTypeEpsMisreport`, `isNonnegValuation_weakestTypeEpsMisreport`,
  `eq_of_isEfficientAllocation_weakestTypeEpsMisreport`,
  `wtPayment_update_weakestTypeEpsMisreport`, `maxMisreportUtilityOn_eq_wtUtility`,
  `maxMisreportUtility_eq_wtUtility`, `maxMisreportUtilityOn_nonnegValuationSet_eq_wtUtility`,
  `deviationGainOn_eq_sub_wtPayment`, `deviationGain_eq_sub_wtPayment`,
  `deviationGainOn_nonnegValuationSet_eq_sub_wtPayment`.

## Formalization Notes

In Theorem 4.2 (`\label{theorem:best_response}`, `arxiv.tex:178–184`,
`arXiv:2505.13680v1`), at the boundary $p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$,
$v_i'$ ties in welfare between $\vec{S}^*$ and bidder-$i$ exclusion and requires favorable
tie-breaking (`counterexample_theorem_4_2_unfavorable_tie_breaking`), whereas the
$\varepsilon$-perturbed single-bundle bids $v_i^{(\varepsilon)}$ ($\varepsilon > 0$) lie in
`nonnegValuationSet` and preserve $S_i^*$ unconditionally
(`eq_of_isEfficientAllocation_weakestTypeEpsMisreport`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Utility and deviation profiles (Section 4, line 155) -/

section UtilityAndDeviationProfiles

variable {N M : Type*} [DecidableEq N]

/-- The domain $\{v_i : 2^M \to \mathbb{R}_{\ge 0} \mid v_i(\emptyset) = 0\}$ of valid
normalized non-negative bidder valuations. -/
def nonnegValuationSet (M : Type*) : Set (Finset M → ℝ) :=
  {v_i | IsNonnegValuation v_i}

/-- Definitional equality for `nonnegValuationSet`. -/
theorem nonnegValuationSet_def (M : Type*) :
    nonnegValuationSet M = {v_i | IsNonnegValuation v_i} := by rfl

/-- Membership characterization for `nonnegValuationSet`. -/
@[simp, grind =]
theorem mem_nonnegValuationSet_iff {v_i : Finset M → ℝ} :
    v_i ∈ nonnegValuationSet M ↔ IsNonnegValuation v_i := Iff.rfl

/-- The zero valuation belongs to `nonnegValuationSet M`. -/
theorem zero_mem_nonnegValuationSet : (0 : Finset M → ℝ) ∈ nonnegValuationSet M :=
  isNonnegValuation_zero

/-- `nonnegValuationSet M` is always nonempty. -/
theorem nonempty_nonnegValuationSet : (nonnegValuationSet M).Nonempty :=
  ⟨0, zero_mem_nonnegValuationSet⟩

omit [DecidableEq N] in
/-- Any component of a profile satisfying `IsNonnegValuationMap` belongs to
`nonnegValuationSet M`. -/
theorem mem_nonnegValuationSet_of_isNonnegValuationMap {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) (i : N) :
    v i ∈ nonnegValuationSet M :=
  isNonnegValuationMap_iff.mp hv i

/-- Bidder $i$'s maximum obtainable utility from misreporting within bid domain
$D \subseteq 2^M \to \mathbb{R}$ under $(S_{\mathrm{rule}}, \vec{p})$ at true profile $\vec{v}$:
$$\mu_{i, D}^{\vec{p}}(\vec{v}) = \sup_{\hat{v}_i \in D}
  \big(v_i(S_i(\hat{v}_i, \vec{v}_{-i})) - p_i(\hat{v}_i, \vec{v}_{-i})\big).$$ -/
noncomputable def maxMisreportUtilityOn (D : Set (Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) : ℝ :=
  sSup ((fun v_hat ↦ reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D)

/-- Definitional equality for `maxMisreportUtilityOn`. -/
theorem maxMisreportUtilityOn_def (D : Set (Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    maxMisreportUtilityOn D S_rule p_rule v i =
      sSup ((fun v_hat ↦ reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D) := by
  rfl

/-- Bidder $i$'s maximum utility gain over truthful bidding from misreporting within bid domain
$D \subseteq 2^M \to \mathbb{R}$:
$$\delta_{i, D}^{\vec{p}}(\vec{v}) = \mu_{i, D}^{\vec{p}}(\vec{v}) -
  \big(v_i(S_i(\vec{v})) - p_i(\vec{v})\big).$$ -/
noncomputable def deviationGainOn (D : Set (Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) : ℝ :=
  maxMisreportUtilityOn D S_rule p_rule v i - reportingUtility S_rule p_rule v i v

/-- Definitional equality for `deviationGainOn`. -/
theorem deviationGainOn_def (D : Set (Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    deviationGainOn D S_rule p_rule v i =
      maxMisreportUtilityOn D S_rule p_rule v i - reportingUtility S_rule p_rule v i v := by rfl

/-- Bidder $i$'s maximum obtainable utility from unrestricted misreporting:
$$\mu_i^{\vec{p}}(\vec{v}) = \sup_{\hat{v}_i} \big(v_i(S_i(\hat{v}_i, \vec{v}_{-i})) -
p_i(\hat{v}_i, \vec{v}_{-i})\big).$$ -/
noncomputable def maxMisreportUtility
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) : ℝ :=
  maxMisreportUtilityOn Set.univ S_rule p_rule v i

/-- Definitional equality for `maxMisreportUtility`. -/
theorem maxMisreportUtility_def
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    maxMisreportUtility S_rule p_rule v i =
      maxMisreportUtilityOn Set.univ S_rule p_rule v i := by rfl

/-- Explicit `Set.range` characterization of `maxMisreportUtility`. -/
theorem maxMisreportUtility_eq_sSup_range
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    maxMisreportUtility S_rule p_rule v i =
      sSup (Set.range fun v_hat : Finset M → ℝ ↦
        reportingUtility S_rule p_rule v i (Function.update v i v_hat)) := by
  rw [maxMisreportUtility_def, maxMisreportUtilityOn_def, Set.image_univ]

/-- Bidder $i$'s maximum utility gain over truthful bidding (`deviationGain`):
$$\delta_i^{\vec{p}}(\vec{v}) = \mu_i^{\vec{p}}(\vec{v}) - \big(v_i(S_i(\vec{v})) -
p_i(\vec{v})\big).$$ -/
noncomputable def deviationGain
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) : ℝ :=
  deviationGainOn Set.univ S_rule p_rule v i

/-- Definitional equality for `deviationGain`. -/
theorem deviationGain_def
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    deviationGain S_rule p_rule v i =
      deviationGainOn Set.univ S_rule p_rule v i := by rfl

/-- Explicit difference expression for `deviationGain`. -/
theorem deviationGain_eq_maxMisreportUtility_sub
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ)
    (v : N → Finset M → ℝ) (i : N) :
    deviationGain S_rule p_rule v i =
      maxMisreportUtility S_rule p_rule v i - reportingUtility S_rule p_rule v i v := by rfl

/-- `deviationGainOn D` coincides with `GameTheory.playerRegretOn (fun _ ↦ D)` for the
normal-form reporting game with utility `reportingUtility S_rule p_rule v` whenever $D$ is nonempty
and achievable misreport utilities on $D$ are bounded above. -/
theorem deviationGainOn_eq_playerRegretOn
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D)) :
    deviationGainOn D S_rule p_rule v i =
      GameTheory.playerRegretOn (fun _ ↦ D)
        (reportingUtility S_rule p_rule v) i v := by
  rw [deviationGainOn_def, maxMisreportUtilityOn_def, GameTheory.playerRegretOn_def]
  have hbdd_sub : BddAbove ((fun y : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i y) -
        reportingUtility S_rule p_rule v i v) '' D) :=
    GameTheory.bddAbove_sub_self_image_iff (S := fun _ ↦ D).mpr hbdd
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine csSup_le (hD.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [le_csSup hbdd_sub (Set.mem_image_of_mem _ hy)]
  · refine csSup_le (hD.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_right (le_csSup hbdd (Set.mem_image_of_mem _ hy)) _

/-- `deviationGain` coincides with `GameTheory.playerRegretOn (fun _ ↦ Set.univ)` whenever
achievable misreport utilities are bounded above. -/
theorem deviationGain_eq_playerRegretOn
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove (Set.range fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat))) :
    deviationGain S_rule p_rule v i =
      GameTheory.playerRegretOn (fun _ ↦ Set.univ)
        (reportingUtility S_rule p_rule v) i v := by
  rw [deviationGain_def]
  refine deviationGainOn_eq_playerRegretOn Set.univ_nonempty ?_
  rwa [Set.image_univ]

/-- Truthful reporting gives at most `maxMisreportUtilityOn D` whenever $v_i \in D$ and
achievable misreport utilities on $D$ are bounded above. -/
theorem reportingUtility_le_maxMisreportUtilityOn
    {D : Set (Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N} (hvi : v i ∈ D)
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D)) :
    reportingUtility S_rule p_rule v i v ≤ maxMisreportUtilityOn D S_rule p_rule v i := by
  rw [maxMisreportUtilityOn_def]
  refine le_csSup hbdd ⟨v i, hvi, ?_⟩
  simp only [update_eq_self]

/-- Truthful reporting gives at most the unrestricted supremum misreport utility. -/
theorem reportingUtility_le_maxMisreportUtility
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove (Set.range fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat))) :
    reportingUtility S_rule p_rule v i v ≤ maxMisreportUtility S_rule p_rule v i :=
  reportingUtility_le_maxMisreportUtilityOn (Set.mem_univ _) (by rwa [Set.image_univ])

/-- Bidder $i$'s deviation gain on $D$ is non-negative when $v_i \in D$ and utilities are
bounded above on $D$. -/
theorem deviationGainOn_nonneg
    {D : Set (Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N} (hvi : v i ∈ D)
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D)) :
    0 ≤ deviationGainOn D S_rule p_rule v i :=
  sub_nonneg.mpr (reportingUtility_le_maxMisreportUtilityOn hvi hbdd)

/-- Bidder $i$'s unrestricted deviation gain is non-negative:
$0 \le \delta_i^{\vec{p}}(\vec{v})$. -/
theorem deviationGain_nonneg
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove (Set.range fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat))) :
    0 ≤ deviationGain S_rule p_rule v i :=
  deviationGainOn_nonneg (Set.mem_univ _) (by rwa [Set.image_univ])

/-- Monotonicity of `maxMisreportUtilityOn` in the misreporting domain $D_1 \subseteq D_2$. -/
theorem maxMisreportUtilityOn_mono
    {D₁ D₂ : Set (Finset M → ℝ)} (hsub : D₁ ⊆ D₂) (hD₁ : D₁.Nonempty)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D₂)) :
    maxMisreportUtilityOn D₁ S_rule p_rule v i ≤ maxMisreportUtilityOn D₂ S_rule p_rule v i :=
  csSup_le_csSup hbdd (hD₁.image _) (Set.image_mono hsub)

/-- Monotonicity of `deviationGainOn` in the misreporting domain $D_1 \subseteq D_2$. -/
theorem deviationGainOn_mono
    {D₁ D₂ : Set (Finset M → ℝ)} (hsub : D₁ ⊆ D₂) (hD₁ : D₁.Nonempty)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_rule v i (Function.update v i v_hat)) '' D₂)) :
    deviationGainOn D₁ S_rule p_rule v i ≤ deviationGainOn D₂ S_rule p_rule v i :=
  sub_le_sub_right (maxMisreportUtilityOn_mono hsub hD₁ hbdd) _

/-- Under any incentive-compatible mechanism, $\delta_{i, D}^{\vec{p}}(\vec{v}) = 0$ on every
domain $D$ containing $v_i$. -/
theorem deviationGainOn_eq_zero_of_isIncentiveCompatible
    {D : Set (Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hIC : IsIncentiveCompatible S_rule p_rule)
    {v : N → Finset M → ℝ} {i : N} (hvi : v i ∈ D) :
    deviationGainOn D S_rule p_rule v i = 0 := by
  have hIC_ineq := isIncentiveCompatible_iff.mp hIC v i
  have hub : ∀ v_hat : Finset M → ℝ,
      reportingUtility S_rule p_rule v i (Function.update v i v_hat) ≤
        reportingUtility S_rule p_rule v i v := fun v_hat ↦ by
    simpa only [reportingUtility_apply] using hIC_ineq v_hat
  have hD_ne : D.Nonempty := ⟨v i, hvi⟩
  rw [deviationGainOn_def, maxMisreportUtilityOn_def]
  refine sub_eq_zero.mpr (le_antisymm (csSup_le (hD_ne.image _) ?_) ?_)
  · rintro _ ⟨v_hat, _, rfl⟩; exact hub v_hat
  · refine le_csSup ⟨reportingUtility S_rule p_rule v i v, ?_⟩ ⟨v i, hvi, ?_⟩
    · rintro _ ⟨v_hat, _, rfl⟩; exact hub v_hat
    · simp only [update_eq_self]

/-- Under any incentive-compatible mechanism, $\mu_i^{\vec{p}}(\vec{v}) = v_i(S_i(\vec{v})) -
p_i(\vec{v})$ and $\delta_i^{\vec{p}}(\vec{v}) = 0$. -/
theorem deviationGain_eq_zero_of_isIncentiveCompatible
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hIC : IsIncentiveCompatible S_rule p_rule)
    (v : N → Finset M → ℝ) (i : N) :
    deviationGain S_rule p_rule v i = 0 :=
  deviationGainOn_eq_zero_of_isIncentiveCompatible hIC (Set.mem_univ _)

/-- Under the Weakest-Type VCG (WT) mechanism, every bidder's deviation gain on $D$ is zero when
$v_i \in D$. -/
theorem deviationGainOn_wtPayment_eq_zero [Fintype N]
    {D : Set (Finset M → ℝ)}
    {B : N → Finset (Finset M)} (Θ : Set (N → Finset M → ℝ))
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {v : N → Finset M → ℝ} {i : N} (hvi : v i ∈ D) :
    deviationGainOn D S_rule (fun w j ↦ wtPayment B Θ w (S_rule w) j) v i = 0 :=
  deviationGainOn_eq_zero_of_isIncentiveCompatible (isIncentiveCompatible_wtPayment Θ hEff) hvi

/-- Under the Weakest-Type VCG (WT) mechanism, every bidder's deviation gain is zero:
$\delta_i^{\vec{p}^{\mathrm{WT}}}(\vec{v}) = 0$. -/
theorem deviationGain_wtPayment_eq_zero [Fintype N]
    {B : N → Finset (Finset M)} (Θ : Set (N → Finset M → ℝ))
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    (v : N → Finset M → ℝ) (i : N) :
    deviationGain S_rule (fun w j ↦ wtPayment B Θ w (S_rule w) j) v i = 0 :=
  deviationGain_eq_zero_of_isIncentiveCompatible (isIncentiveCompatible_wtPayment Θ hEff) v i

end UtilityAndDeviationProfiles

/-! ### 2. Upper bound above WT and best response (Lemma 4.1 & Theorem 4.2) -/

section Lemma41AndTheorem42

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

omit [DecidableEq M] in
private lemma reportingUtility_le_wtUtility
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    {v_hat : Finset M → ℝ}
    (hge : wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
      p_hat (Function.update v i v_hat) i) :
    reportingUtility S_rule p_hat v i (Function.update v i v_hat) ≤
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  have h1 : reportingUtility S_rule p_hat v i (Function.update v i v_hat) ≤
      reportingUtility S_rule (fun w j ↦ wtPayment B Θ w (S_rule w) j)
        v i (Function.update v i v_hat) := by
    simp only [reportingUtility_apply]
    exact sub_le_sub_left hge _
  have h2 := isIncentiveCompatible_iff.mp (isIncentiveCompatible_wtPayment Θ hEff) v i v_hat
  simp only [reportingUtility_apply] at h1 ⊢
  exact h1.trans h2

omit [DecidableEq M] in
/-- Bid-domain form of Lemma 4.1: if $\hat{\vec{p}}$ implements the efficient allocation
$S_{\mathrm{rule}}$ and satisfies $\hat{p}_i(v_i', \vec{v}_{-i}) \ge p_i^{\mathrm{WT}}(v_i',
\vec{v}_{-i})$ for every unilateral report $v_i' \in D$, then
$\mu_{i, D}^{\hat{\vec{p}}}(\vec{v}) \le v_i(S_i(\vec{v})) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem maxMisreportUtilityOn_le_wtUtility
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hge : ∀ v_hat ∈ D,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i) :
    maxMisreportUtilityOn D S_rule p_hat v i ≤
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  rw [maxMisreportUtilityOn_def]
  refine csSup_le (hD.image _) ?_
  rintro _ ⟨v_hat, hv_hat, rfl⟩
  exact reportingUtility_le_wtUtility hEff (hge v_hat hv_hat)

omit [DecidableEq M] in
/-- If $\hat{\vec{p}}$ implements the efficient allocation $S_{\mathrm{rule}}$ and satisfies
$\hat{p}_i(v_i', \vec{v}_{-i}) \ge p_i^{\mathrm{WT}}(v_i', \vec{v}_{-i})$ for every unilateral
report $v_i'$, then bidder $i$'s maximum obtainable utility from misreporting under $\hat{\vec{p}}$
is at most her truthful utility under $\vec{p}^{\mathrm{WT}}$:
$$\mu_i^{\hat{\vec{p}}}(\vec{v}) \le v_i(S_i(\vec{v})) - p_i^{\mathrm{WT}}(\vec{v}).$$ -/
theorem maxMisreportUtility_le_wtUtility
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hge : ∀ v_hat : Finset M → ℝ,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i) :
    maxMisreportUtility S_rule p_hat v i ≤
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i :=
  maxMisreportUtilityOn_le_wtUtility Set.univ_nonempty hEff fun v_hat _ ↦ hge v_hat

omit [DecidableEq M] in
/-- Bid-domain form of Lemma 4.1 deviation bound:
$\delta_{i, D}^{\hat{\vec{p}}}(\vec{v}) \le \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem deviationGainOn_le_sub_wtPayment
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hge : ∀ v_hat ∈ D,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i) :
    deviationGainOn D S_rule p_hat v i ≤ p_hat v i - wtPayment B Θ v (S_rule v) i := by
  rw [deviationGainOn_def, reportingUtility_apply]
  have hmu := maxMisreportUtilityOn_le_wtUtility hD hEff hge
  linarith

omit [DecidableEq M] in
/-- If $\hat{\vec{p}}$ implements the efficient allocation $S_{\mathrm{rule}}$ and satisfies
$\hat{p}_i(v_i', \vec{v}_{-i}) \ge p_i^{\mathrm{WT}}(v_i', \vec{v}_{-i})$ for every unilateral
report $v_i'$, then bidder $i$'s deviation gain satisfies
$\delta_i^{\hat{\vec{p}}}(\vec{v}) \le \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem deviationGain_le_sub_wtPayment
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hge : ∀ v_hat : Finset M → ℝ,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i) :
    deviationGain S_rule p_hat v i ≤ p_hat v i - wtPayment B Θ v (S_rule v) i :=
  deviationGainOn_le_sub_wtPayment Set.univ_nonempty hEff fun v_hat _ ↦ hge v_hat

/-- The single-bundle weakest-type misreport $v_i'$ for winner $i$ at profile $\vec{v}$ and
allocation $\vec{S}^*$:
$$v_i'(S) = \begin{cases} p_i^{\mathrm{WT}}(\vec{v}) & \text{if } S = S_i^*, \\
0 & \text{if } S \neq S_i^*. \end{cases}$$ -/
noncomputable def weakestTypeMisreport
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) : Finset M → ℝ :=
  fun S ↦ if S = S_star i then wtPayment B Θ v S_star i else 0

/-- Definitional equality for `weakestTypeMisreport`. -/
theorem weakestTypeMisreport_def
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) (S : Finset M) :
    weakestTypeMisreport B Θ v S_star i S =
      if S = S_star i then wtPayment B Θ v S_star i else 0 := by rfl

/-- Evaluating `weakestTypeMisreport` at $S_i^*$ yields $p_i^{\mathrm{WT}}(\vec{v})$. -/
@[simp]
theorem weakestTypeMisreport_self
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) :
    weakestTypeMisreport B Θ v S_star i (S_star i) = wtPayment B Θ v S_star i := by
  simp only [weakestTypeMisreport_def, ↓reduceIte]

/-- Evaluating `weakestTypeMisreport` at any bundle $S \neq S_i^*$ yields $0$. -/
theorem weakestTypeMisreport_of_ne
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) {S : Finset M}
    (hS : S ≠ S_star i) :
    weakestTypeMisreport B Θ v S_star i S = 0 := by
  simp only [weakestTypeMisreport_def, hS, ↓reduceIte]

/-- For a winner $i \in W$ with $0 \le p_i^{\mathrm{WT}}(\vec{v})$, `weakestTypeMisreport` is a
valid normalized non-negative valuation (`IsNonnegValuation`, i.e., in `nonnegValuationSet M`). -/
theorem isNonnegValuation_weakestTypeMisreport
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {i : N}
    (hi : i ∈ winningBidders S_star)
    (hwt : 0 ≤ wtPayment B Θ v S_star i) :
    IsNonnegValuation (weakestTypeMisreport B Θ v S_star i) := by
  rw [isNonnegValuation_iff]
  refine ⟨weakestTypeMisreport_of_ne B Θ v S_star i (Ne.symm (mem_winningBidders_iff.mp hi)),
    fun S ↦ ?_⟩
  rw [weakestTypeMisreport_def]
  split_ifs
  · exact hwt
  · exact le_rfl

/-- Welfare of $\vec{S}^*$ under $(v_i', \vec{v}_{-i})$ equals
$\mathrm{wtPivot}(B, \bTheta, \vec{v}, i)$. -/
theorem allocationWelfare_update_weakestTypeMisreport
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) :
    allocationWelfare (Function.update v i (weakestTypeMisreport B Θ v S_star i)) S_star =
      wtPivot B Θ v i := by
  rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S_star, update_self,
    weakestTypeMisreport_self, allocationWelfareWithout_update_self, wtPayment_def]
  ring

/-- Whenever $p_i^{\mathrm{VCG}}(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$ and $\vec{S}^* \in
\Gamma(B)$ is efficient under $\vec{v}$, $\vec{S}^*$ remains an efficient allocation under the
weakest-type misreport profile $(v_i', \vec{v}_{-i})$. -/
theorem isEfficientAllocation_weakestTypeMisreport_of_vcg_le
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) {i : N}
    (hvcg : vcgPayment B v S_star i ≤ wtPayment B Θ v S_star i) :
    IsEfficientAllocation B
      (Function.update v i (weakestTypeMisreport B Θ v S_star i)) S_star := by
  rw [isEfficientAllocation_iff]
  refine ⟨hS.mem_feasibleAllocations, fun S hS' ↦ ?_⟩
  rw [allocationWelfare_update_weakestTypeMisreport]
  have hpiv : efficientWelfare B (zeroBidderValuations i v) ≤ wtPivot B Θ v i := by
    simpa only [vcgPayment_def, wtPayment_def, sub_le_sub_iff_right] using hvcg
  have hw0 : ∀ T ∈ feasibleAllocations B,
      allocationWelfareWithout i v T ≤ efficientWelfare B (zeroBidderValuations i v) := by
    intro T hT
    have hz : allocationWelfare (zeroBidderValuations i v) T =
        allocationWelfareWithout i v T := by
      rw [allocationWelfare_eq_add_allocationWelfareWithout i _ T,
        zeroBidderValuations_self, Pi.zero_apply, zero_add,
        zeroBidderValuations_def, allocationWelfareWithout_update_self]
    rw [← hz]
    exact allocationWelfare_le_efficientWelfare _ hT
  by_cases hSi : S i = S_star i
  · rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S, update_self, hSi,
      weakestTypeMisreport_self, allocationWelfareWithout_update_self, wtPayment_def]
    have hv_opt := hS.allocationWelfare_le hS'
    rw [allocationWelfare_eq_add_allocationWelfareWithout i v S,
      allocationWelfare_eq_add_allocationWelfareWithout i v S_star, hSi] at hv_opt
    linarith
  · rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S, update_self,
      weakestTypeMisreport_of_ne B Θ v S_star i hSi, zero_add,
      allocationWelfareWithout_update_self]
    exact (hw0 S hS').trans hpiv

/-- Strict uniqueness of bidder $i$'s bundle under $(v_i', \vec{v}_{-i})$: whenever
$p_i^{\mathrm{VCG}}(\vec{v}) < p_i^{\mathrm{WT}}(\vec{v})$ and $\vec{S}^*$ is efficient under
$\vec{v}$, every efficient allocation $\vec{S}'$ under $(v_i', \vec{v}_{-i})$ satisfies
$S'_i = S_i^*$. -/
theorem eq_of_isEfficientAllocation_weakestTypeMisreport
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star S' : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) {i : N}
    (hvcg_lt : vcgPayment B v S_star i < wtPayment B Θ v S_star i)
    (hS' : IsEfficientAllocation B
      (Function.update v i (weakestTypeMisreport B Θ v S_star i)) S') :
    S' i = S_star i := by
  by_contra hne
  have hw_eq : efficientWelfare B (Function.update v i (weakestTypeMisreport B Θ v S_star i)) =
      wtPivot B Θ v i :=
    (isEfficientAllocation_weakestTypeMisreport_of_vcg_le hS
      (le_of_lt hvcg_lt)).allocationWelfare_eq.symm.trans
      (allocationWelfare_update_weakestTypeMisreport B Θ v S_star i)
  have hS'_eq := hS'.allocationWelfare_eq
  rw [hw_eq, allocationWelfare_eq_add_allocationWelfareWithout i _ S', update_self,
    weakestTypeMisreport_of_ne B Θ v S_star i hne, zero_add,
    allocationWelfareWithout_update_self] at hS'_eq
  have hz : allocationWelfare (zeroBidderValuations i v) S' =
      allocationWelfareWithout i v S' := by
    rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S',
      zeroBidderValuations_self, Pi.zero_apply, zero_add,
      zeroBidderValuations_def, allocationWelfareWithout_update_self]
  have hle : allocationWelfareWithout i v S' ≤ efficientWelfare B (zeroBidderValuations i v) := by
    rw [← hz]; exact allocationWelfare_le_efficientWelfare _ hS'.mem_feasibleAllocations
  have hlt : efficientWelfare B (zeroBidderValuations i v) < wtPivot B Θ v i := by
    simpa only [vcgPayment_def, wtPayment_def, sub_lt_sub_iff_right] using hvcg_lt
  linarith

/-- Bid-domain form of Theorem 4.2: let $\hat{\vec{p}}$
implement the efficient allocation $S_{\mathrm{rule}}$ with $\hat{p}_i \ge p_i^{\mathrm{WT}}$ on
$D$, be IR at $v_i' = \mathrm{weakestTypeMisreport}(B, \bTheta, \vec{v}, S_{\mathrm{rule}}(\vec{v}),
i)$, and satisfy $v_i' \in D$. Provided either $p_i^{\mathrm{VCG}}(\vec{v}) <
p_i^{\mathrm{WT}}(\vec{v})$ or
$S_{\mathrm{rule}}(v_i', \vec{v}_{-i})_i = S_{\mathrm{rule}}(\vec{v})_i$,
$v_i'$ is a best response on $D$ achieving utility
$v_i(S_i(\vec{v})) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem weakestTypeMisreport_best_responseOn
    {D : Set (Finset M → ℝ)}
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hv'D : weakestTypeMisreport B Θ v (S_rule v) i ∈ D)
    (hge : ∀ v_hat ∈ D,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_misreport :
      let v_i' := weakestTypeMisreport B Θ v (S_rule v) i
      p_hat (Function.update v i v_i') i ≤ v_i' (S_rule (Function.update v i v_i') i))
    (hpreserve :
      vcgPayment B v (S_rule v) i < wtPayment B Θ v (S_rule v) i ∨
        S_rule (Function.update v i (weakestTypeMisreport B Θ v (S_rule v) i)) i =
          S_rule v i) :
    let v_i' := weakestTypeMisreport B Θ v (S_rule v) i
    (∀ v_hat ∈ D,
      reportingUtility S_rule p_hat v i (Function.update v i v_hat) ≤
        reportingUtility S_rule p_hat v i (Function.update v i v_i')) ∧
    reportingUtility S_rule p_hat v i (Function.update v i v_i') =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  intro v_i'
  have hS_eq : S_rule (Function.update v i v_i') i = S_rule v i := by
    rcases hpreserve with hlt | heq
    · exact eq_of_isEfficientAllocation_weakestTypeMisreport (hEff v) hlt
        (hEff (Function.update v i v_i'))
    · exact heq
  have hp_eq : p_hat (Function.update v i v_i') i = wtPayment B Θ v (S_rule v) i := by
    refine le_antisymm ?_ ?_
    · have hir := hIR_misreport
      dsimp only [v_i'] at hir
      rw [hS_eq, weakestTypeMisreport_self] at hir
      exact hir
    · have hwithout_le :
          allocationWelfareWithout i v (S_rule (Function.update v i v_i')) ≤
            allocationWelfareWithout i v (S_rule v) := by
        have hv_opt := (hEff v).allocationWelfare_le
          (hEff (Function.update v i v_i')).mem_feasibleAllocations
        rw [allocationWelfare_eq_add_allocationWelfareWithout i v _,
          allocationWelfare_eq_add_allocationWelfareWithout i v (S_rule v), hS_eq] at hv_opt
        linarith
      have hwt_le : wtPayment B Θ v (S_rule v) i ≤
          wtPayment B Θ (Function.update v i v_i') (S_rule (Function.update v i v_i')) i := by
        rw [wtPayment_def, wtPayment_def, wtPivot_update_self,
          allocationWelfareWithout_update_self]
        linarith
      exact hwt_le.trans (hge v_i' hv'D)
  have hutil : reportingUtility S_rule p_hat v i (Function.update v i v_i') =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
    rw [reportingUtility_apply, hS_eq, hp_eq]
  refine ⟨fun v_hat hv_hat ↦ ?_, hutil⟩
  rw [hutil]
  exact reportingUtility_le_wtUtility hEff (hge v_hat hv_hat)

/-- Unrestricted form of Theorem 4.2. -/
theorem weakestTypeMisreport_best_response
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hge : ∀ v_hat : Finset M → ℝ,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_misreport :
      let v_i' := weakestTypeMisreport B Θ v (S_rule v) i
      p_hat (Function.update v i v_i') i ≤ v_i' (S_rule (Function.update v i v_i') i))
    (hpreserve :
      vcgPayment B v (S_rule v) i < wtPayment B Θ v (S_rule v) i ∨
        S_rule (Function.update v i (weakestTypeMisreport B Θ v (S_rule v) i)) i =
          S_rule v i) :
    let v_i' := weakestTypeMisreport B Θ v (S_rule v) i
    (∀ v_hat : Finset M → ℝ,
      reportingUtility S_rule p_hat v i (Function.update v i v_hat) ≤
        reportingUtility S_rule p_hat v i (Function.update v i v_i')) ∧
    reportingUtility S_rule p_hat v i (Function.update v i v_i') =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  have h := weakestTypeMisreport_best_responseOn (D := Set.univ) hEff (Set.mem_univ _)
    (fun v_hat _ ↦ hge v_hat) hIR_misreport hpreserve
  exact ⟨fun v_hat ↦ h.1 v_hat (Set.mem_univ _), h.2⟩

/-- Concrete 2-bidder (`Fin 2`), 1-item (`Fin 1`) single-item auction demonstrating that at the
boundary $p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$, the exact weakest-type
misreport $v_i'$ ties in welfare with bidder-$i$ exclusion, so under an efficient allocation rule
$S_{\mathrm{rule}}$ breaking ties in favor of bidder $1$, $v_0'$ loses the item and achieves
strictly smaller utility ($0$) than $v_0(S_0^*) - p_0^{\mathrm{WT}}(\vec{v}) = 6$. -/
theorem counterexample_theorem_4_2_unfavorable_tie_breaking :
    let B : Fin 2 → Finset (Finset (Fin 1)) := fun _ ↦ {∅, {0}}
    let Θ : Set (Fin 2 → Finset (Fin 1) → ℝ) := unrestrictedTypeSpace (Fin 2) (Fin 1)
    let v : Fin 2 → Finset (Fin 1) → ℝ :=
      fun j S ↦ if S = {0} then (if j = 0 then 10 else 4) else 0
    let S_rule : (Fin 2 → Finset (Fin 1) → ℝ) → Fin 2 → Finset (Fin 1) :=
      fun w ↦
        if w 0 ∅ + w 1 ∅ ≤ w 0 ∅ + w 1 {0} ∧ w 0 {0} + w 1 ∅ ≤ w 0 ∅ + w 1 {0} then ![∅, {0}]
        else if w 0 ∅ + w 1 ∅ ≤ w 0 {0} + w 1 ∅ then ![{0}, ∅]
        else ![∅, ∅]
    let p_hat : (Fin 2 → Finset (Fin 1) → ℝ) → Fin 2 → ℝ :=
      fun w j ↦ wtPayment B Θ w (S_rule w) j
    let v_0' : Finset (Fin 1) → ℝ := weakestTypeMisreport B Θ v (S_rule v) 0
    v ∈ Θ ∧ IsNonnegValuationMap v ∧
      (∀ w, IsEfficientAllocation B w (S_rule w)) ∧
      IsIndividuallyRationalOn Θ S_rule p_hat ∧
      Function.update v 0 v_0' ∈ Θ ∧
      (∀ w j, wtPayment B Θ w (S_rule w) j ≤ p_hat w j) ∧
      (0 : Fin 2) ∈ winningBidders (S_rule v) ∧
      reportingUtility S_rule p_hat v 0 (Function.update v 0 v_0') <
        v 0 (S_rule v 0) - wtPayment B Θ v (S_rule v) 0 ∧
      reportingUtility S_rule p_hat v 0 (Function.update v 0 v_0') <
        reportingUtility S_rule p_hat v 0 v := by
  intro B Θ v S_rule p_hat v_0'
  have h0B : ∀ j : Fin 2, ∅ ∈ B j := fun _ ↦ by decide
  have hvΘ : v ∈ Θ := by
    rw [mem_unrestrictedTypeSpace_iff, isNonnegValuationMap_iff]
    intro j
    rw [isNonnegValuation_iff]
    refine ⟨?_, fun S ↦ ?_⟩
    · dsimp [v]
    · dsimp [v]; split_ifs <;> norm_num
  have hfeas00 : (![∅, ∅] : Fin 2 → Finset (Fin 1)) ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    exact ⟨fun j ↦ by fin_cases j <;> decide,
      fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide⟩
  have hfeas10 : (![{0}, ∅] : Fin 2 → Finset (Fin 1)) ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    exact ⟨fun j ↦ by fin_cases j <;> decide,
      fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide⟩
  have hfeas01 : (![∅, {0}] : Fin 2 → Finset (Fin 1)) ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    exact ⟨fun j ↦ by fin_cases j <;> decide,
      fun {a b} hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide⟩
  have hfeas_cases : ∀ S ∈ feasibleAllocations B,
      (S 0 = ∅ ∧ S 1 = ∅) ∨ (S 0 = {0} ∧ S 1 = ∅) ∨ (S 0 = ∅ ∧ S 1 = {0}) := by
    intro S hS
    have hS' := isFeasibleAllocation_iff.mp (mem_feasibleAllocations_iff.mp hS)
    have hS0 := hS'.1 0
    have hS1 := hS'.1 1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hS0 hS1
    rcases hS0 with h0 | h0 <;> rcases hS1 with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inr ⟨h0, h1⟩)
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · exfalso
      have hd := hS'.2 (by decide : (0 : Fin 2) ≠ 1)
      rw [Function.onFun, h0, h1] at hd
      exact absurd hd (by decide)
  have hEff : ∀ w, IsEfficientAllocation B w (S_rule w) := by
    intro w
    rw [isEfficientAllocation_iff]
    dsimp [S_rule]
    split_ifs with hc1 hc2
    · refine ⟨hfeas01, fun S hS ↦ ?_⟩
      rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp
      rcases hfeas_cases S hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rw [h0, h1] <;> linarith [hc1.1, hc1.2]
    · refine ⟨hfeas10, fun S hS ↦ ?_⟩
      rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp
      have hnot : ¬ (w 0 {0} + w 1 ∅ ≤ w 0 ∅ + w 1 {0}) := fun h ↦ hc1 ⟨hc2.trans h, h⟩
      rcases hfeas_cases S hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rw [h0, h1] <;> linarith
    · refine ⟨hfeas00, fun S hS ↦ ?_⟩
      rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp
      have hnot2 : w 0 {0} + w 1 ∅ < w 0 ∅ + w 1 ∅ := lt_of_not_ge hc2
      have hnot1 : w 0 ∅ + w 1 {0} < w 0 ∅ + w 1 ∅ := by
        by_contra hge
        push Not at hge
        exact hc1 ⟨hge, (le_of_lt hnot2).trans hge⟩
      rcases hfeas_cases S hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rw [h0, h1] <;> linarith
  have hIR : IsIndividuallyRationalOn Θ S_rule p_hat := by
    refine isIndividuallyRationalOn_wtPayment (fun w _ i ↦ ?_) hEff
    refine bddBelow_wtPivot_image_of_nonneg h0B fun v_tilde hv_tilde S _ ↦ ?_
    simpa only [update_self] using
      (isNonnegValuationMap_iff.mp (mem_unrestrictedTypeSpace_iff.mp
        (mem_projectedTypeSpace_iff.mp hv_tilde)) i).nonneg S
  have hSv : S_rule v = ![{0}, ∅] := by
    dsimp [S_rule, v]
    norm_num
  have h0_win : (0 : Fin 2) ∈ winningBidders (S_rule v) := by
    rw [hSv, mem_winningBidders_iff]
    decide
  have hwel_zero0 : efficientWelfare B (zeroBidderValuations 0 v) = 4 := by
    have hS01 : IsEfficientAllocation B (zeroBidderValuations 0 v) ![∅, {0}] := by
      rw [isEfficientAllocation_iff]
      refine ⟨hfeas01, fun S hS ↦ ?_⟩
      rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [zeroBidderValuations_self,
        zeroBidderValuations_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply]
      rcases hfeas_cases S hS with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rw [h1] <;> dsimp [v] <;> norm_num
    rw [← hS01.allocationWelfare_eq, allocationWelfare_def, Fin.sum_univ_two]
    simp only [zeroBidderValuations_self,
      zeroBidderValuations_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply]
    dsimp [v]; norm_num
  have hwt_v0 : wtPayment B Θ v (S_rule v) 0 = 4 := by
    rw [wtPayment_unrestrictedTypeSpace h0B hvΘ (S_rule v) 0, vcgPayment_def, hwel_zero0,
      allocationWelfareWithout_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton, hSv]
    dsimp [v]; norm_num
  have hv0'_val : v_0' = fun S ↦ if S = {0} then 4 else 0 := by
    ext S
    dsimp [v_0', weakestTypeMisreport]
    rw [hwt_v0, hSv]
    rfl
  have hupd_Θ : Function.update v 0 v_0' ∈ Θ := by
    rw [mem_unrestrictedTypeSpace_iff, isNonnegValuationMap_iff]
    intro j
    fin_cases j
    · change IsNonnegValuation (update v 0 v_0' 0)
      rw [update_self, hv0'_val, isNonnegValuation_iff]
      exact ⟨by norm_num, fun S ↦ by split_ifs <;> norm_num⟩
    · change IsNonnegValuation (update v 0 v_0' 1)
      rw [update_of_ne (by decide)]
      exact isNonnegValuationMap_iff.mp (mem_unrestrictedTypeSpace_iff.mp hvΘ) 1
  have hS_upd : S_rule (Function.update v 0 v_0') = ![∅, {0}] := by
    dsimp [S_rule]
    simp only [update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0), hv0'_val]
    dsimp [v]
    norm_num
  have hp_upd : p_hat (Function.update v 0 v_0') 0 = 0 := by
    dsimp [p_hat]
    rw [wtPayment_unrestrictedTypeSpace h0B hupd_Θ _ 0, vcgPayment_def,
      zeroBidderValuations_update_self, hwel_zero0, allocationWelfareWithout_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton, update_of_ne (by decide : (1 : Fin 2) ≠ 0), hS_upd]
    dsimp [v]; norm_num
  have hutil_mis : reportingUtility S_rule p_hat v 0 (Function.update v 0 v_0') = 0 := by
    rw [reportingUtility_apply, hS_upd, hp_upd]
    dsimp [v]; norm_num
  have hutil_true : reportingUtility S_rule p_hat v 0 v = 6 := by
    rw [reportingUtility_apply]
    dsimp [p_hat]
    rw [hwt_v0, hSv]
    dsimp [v]; norm_num
  have hwt_util : v 0 (S_rule v 0) - wtPayment B Θ v (S_rule v) 0 = 6 := by
    rw [hwt_v0, hSv]
    dsimp [v]; norm_num
  exact ⟨hvΘ, mem_unrestrictedTypeSpace_iff.mp hvΘ, hEff, hIR, hupd_Θ, fun _ _ ↦ le_rfl, h0_win,
    by linarith, by linarith⟩

/-- The $\varepsilon$-perturbed single-bundle weakest-type misreport $v_i^{(\varepsilon)}$:
$$v_i^{(\varepsilon)}(S) = \begin{cases} p_i^{\mathrm{WT}}(\vec{v}) + \varepsilon &
\text{if } S = S_i^*, \\ 0 & \text{if } S \neq S_i^*. \end{cases}$$ -/
noncomputable def weakestTypeEpsMisreport
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) (ε : ℝ) : Finset M → ℝ :=
  fun S ↦ if S = S_star i then wtPayment B Θ v S_star i + ε else 0

/-- Definitional equality for `weakestTypeEpsMisreport`. -/
theorem weakestTypeEpsMisreport_def
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) (ε : ℝ) (S : Finset M) :
    weakestTypeEpsMisreport B Θ v S_star i ε S =
      if S = S_star i then wtPayment B Θ v S_star i + ε else 0 := by rfl

/-- Evaluating `weakestTypeEpsMisreport` at $S_i^*$ yields
$p_i^{\mathrm{WT}}(\vec{v}) + \varepsilon$. -/
@[simp]
theorem weakestTypeEpsMisreport_self
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) (ε : ℝ) :
    weakestTypeEpsMisreport B Θ v S_star i ε (S_star i) =
      wtPayment B Θ v S_star i + ε := by
  simp only [weakestTypeEpsMisreport_def, ↓reduceIte]

/-- Evaluating `weakestTypeEpsMisreport` at any bundle $S \neq S_i^*$ yields $0$. -/
theorem weakestTypeEpsMisreport_of_ne
    (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) (ε : ℝ) {S : Finset M}
    (hS : S ≠ S_star i) :
    weakestTypeEpsMisreport B Θ v S_star i ε S = 0 := by
  simp only [weakestTypeEpsMisreport_def, hS, ↓reduceIte]

/-- For a winner $i \in W$, $0 \le p_i^{\mathrm{WT}}(\vec{v})$, and $0 \le \varepsilon$,
`weakestTypeEpsMisreport` satisfies `IsNonnegValuation` (lies in `nonnegValuationSet M`). -/
theorem isNonnegValuation_weakestTypeEpsMisreport
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {i : N}
    (hi : i ∈ winningBidders S_star)
    (hwt : 0 ≤ wtPayment B Θ v S_star i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsNonnegValuation (weakestTypeEpsMisreport B Θ v S_star i ε) := by
  rw [isNonnegValuation_iff]
  refine ⟨weakestTypeEpsMisreport_of_ne B Θ v S_star i ε (Ne.symm (mem_winningBidders_iff.mp hi)),
    fun S ↦ ?_⟩
  rw [weakestTypeEpsMisreport_def]
  split_ifs
  · linarith
  · exact le_rfl

/-- Unconditional bundle preservation under $\varepsilon$-perturbed weakest-type misreports:
whenever $p_i^{\mathrm{VCG}}(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$, $\vec{S}^*$ is efficient
under $\vec{v}$, and $\varepsilon > 0$, every efficient allocation $\vec{S}'$ under
$(v_i^{(\varepsilon)}, \vec{v}_{-i})$ satisfies $S'_i = S_i^*$ without any tie-breaking
assumption. -/
theorem eq_of_isEfficientAllocation_weakestTypeEpsMisreport
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star S' : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) {i : N}
    (hvcg : vcgPayment B v S_star i ≤ wtPayment B Θ v S_star i)
    {ε : ℝ} (hε : 0 < ε)
    (hS' : IsEfficientAllocation B
      (Function.update v i (weakestTypeEpsMisreport B Θ v S_star i ε)) S') :
    S' i = S_star i := by
  by_contra hne
  have hstar_wel :
      allocationWelfare (Function.update v i (weakestTypeEpsMisreport B Θ v S_star i ε)) S_star =
        wtPivot B Θ v i + ε := by
    rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S_star, update_self,
      weakestTypeEpsMisreport_self, allocationWelfareWithout_update_self, wtPayment_def]
    ring
  have hle_S' : wtPivot B Θ v i + ε ≤
      allocationWelfare (Function.update v i (weakestTypeEpsMisreport B Θ v S_star i ε)) S' := by
    rw [← hstar_wel]
    exact hS'.allocationWelfare_le hS.mem_feasibleAllocations
  rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S', update_self,
    weakestTypeEpsMisreport_of_ne B Θ v S_star i ε hne, zero_add,
    allocationWelfareWithout_update_self] at hle_S'
  have hz : allocationWelfare (zeroBidderValuations i v) S' =
      allocationWelfareWithout i v S' := by
    rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S',
      zeroBidderValuations_self, Pi.zero_apply, zero_add,
      zeroBidderValuations_def, allocationWelfareWithout_update_self]
  have hw0 : allocationWelfareWithout i v S' ≤ efficientWelfare B (zeroBidderValuations i v) := by
    rw [← hz]; exact allocationWelfare_le_efficientWelfare _ hS'.mem_feasibleAllocations
  have hpiv : efficientWelfare B (zeroBidderValuations i v) ≤ wtPivot B Θ v i := by
    simpa only [vcgPayment_def, wtPayment_def, sub_le_sub_iff_right] using hvcg
  linarith

/-- Under $(v_i^{(\varepsilon)}, \vec{v}_{-i})$ with $\varepsilon > 0$ and
$p_i^{\mathrm{VCG}}(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$, bidder $i$'s WT payment at any
efficient allocation $\vec{S}'$ remains equal to $p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem wtPayment_update_weakestTypeEpsMisreport
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star S' : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) {i : N}
    (hvcg : vcgPayment B v S_star i ≤ wtPayment B Θ v S_star i)
    {ε : ℝ} (hε : 0 < ε)
    (hS' : IsEfficientAllocation B
      (Function.update v i (weakestTypeEpsMisreport B Θ v S_star i ε)) S') :
    wtPayment B Θ (Function.update v i (weakestTypeEpsMisreport B Θ v S_star i ε)) S' i =
      wtPayment B Θ v S_star i := by
  have hSi : S' i = S_star i :=
    eq_of_isEfficientAllocation_weakestTypeEpsMisreport hS hvcg hε hS'
  have h1 : allocationWelfareWithout i v S' ≤ allocationWelfareWithout i v S_star := by
    have hv_opt := hS.allocationWelfare_le hS'.mem_feasibleAllocations
    rw [allocationWelfare_eq_add_allocationWelfareWithout i v S',
      allocationWelfare_eq_add_allocationWelfareWithout i v S_star, hSi] at hv_opt
    linarith
  have h2 : allocationWelfareWithout i v S_star ≤ allocationWelfareWithout i v S' := by
    have hw_opt := hS'.allocationWelfare_le hS.mem_feasibleAllocations
    rw [allocationWelfare_eq_add_allocationWelfareWithout i _ S_star,
      allocationWelfare_eq_add_allocationWelfareWithout i _ S', hSi,
      allocationWelfareWithout_update_self, allocationWelfareWithout_update_self] at hw_opt
    linarith
  rw [wtPayment_def, wtPayment_def, wtPivot_update_self, allocationWelfareWithout_update_self,
    le_antisymm h1 h2]

/-- Bid-domain exact maximum misreport utility identity without tie-breaking assumptions: on any
bid domain $D$ containing every $v_i^{(\varepsilon)}$ ($\varepsilon > 0$),
$$\mu_{i, D}^{\hat{\vec{p}}}(\vec{v}) = v_i(S_i(\vec{v})) - p_i^{\mathrm{WT}}(\vec{v}).$$ -/
theorem maxMisreportUtilityOn_eq_wtUtility
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat ∈ D,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      v_e ∈ D ∧ p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    maxMisreportUtilityOn D S_rule p_hat v i =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  have hbdd : BddAbove ((fun v_hat : Finset M → ℝ ↦
      reportingUtility S_rule p_hat v i (Function.update v i v_hat)) '' D) := by
    refine ⟨v i (S_rule v i) - wtPayment B Θ v (S_rule v) i, ?_⟩
    rintro _ ⟨v_hat, hv_hat, rfl⟩
    exact reportingUtility_le_wtUtility hEff (hge v_hat hv_hat)
  refine le_antisymm (maxMisreportUtilityOn_le_wtUtility hD hEff hge) ?_
  by_contra hlt
  push Not at hlt
  set gap := (v i (S_rule v i) - wtPayment B Θ v (S_rule v) i) -
    maxMisreportUtilityOn D S_rule p_hat v i
  have hgap : 0 < gap / 2 := by dsimp [gap]; linarith
  let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i (gap / 2)
  have hSi : S_rule (Function.update v i v_e) i = S_rule v i :=
    eq_of_isEfficientAllocation_weakestTypeEpsMisreport (hEff v) hvcg hgap
      (hEff (Function.update v i v_e))
  obtain ⟨hv_e_D, hir⟩ := hIR_eps (gap / 2) hgap
  change p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i) at hir
  dsimp only [v_e] at hir
  rw [hSi, weakestTypeEpsMisreport_self] at hir
  have hle_sup : reportingUtility S_rule p_hat v i (Function.update v i v_e) ≤
      maxMisreportUtilityOn D S_rule p_hat v i := by
    rw [maxMisreportUtilityOn_def]
    exact le_csSup hbdd ⟨v_e, hv_e_D, rfl⟩
  rw [reportingUtility_apply, hSi] at hle_sup
  dsimp [gap] at hir hle_sup
  linarith

/-- Exact maximum misreport utility identity without tie-breaking assumptions: if $\hat{\vec{p}}$
implements the efficient allocation $S_{\mathrm{rule}}$, satisfies $\hat{p}_i \ge p_i^{\mathrm{WT}}$
on unilateral reports, and is individually rational on $\varepsilon$-perturbed weakest-type
misreports $v_i^{(\varepsilon)}$ ($\varepsilon > 0$), then whenever
$p_i^{\mathrm{VCG}}(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$,
$$\mu_i^{\hat{\vec{p}}}(\vec{v}) = v_i(S_i(\vec{v})) - p_i^{\mathrm{WT}}(\vec{v}).$$ -/
theorem maxMisreportUtility_eq_wtUtility
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat : Finset M → ℝ,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    maxMisreportUtility S_rule p_hat v i =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i :=
  maxMisreportUtilityOn_eq_wtUtility Set.univ_nonempty hEff hvcg (fun v_hat _ ↦ hge v_hat)
    fun ε hε ↦ ⟨Set.mem_univ _, hIR_eps ε hε⟩

/-- Specialization of `maxMisreportUtilityOn_eq_wtUtility` to valid normalized non-negative bids
`nonnegValuationSet M` for a winner $i \in W$. -/
theorem maxMisreportUtilityOn_nonnegValuationSet_eq_wtUtility
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat ∈ nonnegValuationSet M,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    maxMisreportUtilityOn (nonnegValuationSet M) S_rule p_hat v i =
      v i (S_rule v i) - wtPayment B Θ v (S_rule v) i := by
  refine maxMisreportUtilityOn_eq_wtUtility nonempty_nonnegValuationSet hEff hvcg hge ?_
  intro ε hε
  have hwt_nn : 0 ≤ wtPayment B Θ v (S_rule v) i :=
    (vcgPayment_nonneg v (hEff v).mem_feasibleAllocations i).trans hvcg
  exact ⟨mem_nonnegValuationSet_iff.mpr
    (isNonnegValuation_weakestTypeEpsMisreport hi hwt_nn (le_of_lt hε)), hIR_eps ε hε⟩

/-- Bid-domain exact deviation gain identity without tie-breaking assumptions:
$\delta_{i, D}^{\hat{\vec{p}}}(\vec{v}) = \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem deviationGainOn_eq_sub_wtPayment
    {D : Set (Finset M → ℝ)} (hD : D.Nonempty)
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat ∈ D,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      v_e ∈ D ∧ p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    deviationGainOn D S_rule p_hat v i = p_hat v i - wtPayment B Θ v (S_rule v) i := by
  rw [deviationGainOn_def, reportingUtility_apply,
    maxMisreportUtilityOn_eq_wtUtility hD hEff hvcg hge hIR_eps]
  ring

/-- Exact deviation gain identity without tie-breaking assumptions:
$\delta_i^{\hat{\vec{p}}}(\vec{v}) = \hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem deviationGain_eq_sub_wtPayment
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N}
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat : Finset M → ℝ,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    deviationGain S_rule p_hat v i = p_hat v i - wtPayment B Θ v (S_rule v) i := by
  rw [deviationGain_eq_maxMisreportUtility_sub, reportingUtility_apply,
    maxMisreportUtility_eq_wtUtility hEff hvcg hge hIR_eps]
  ring

/-- Exact deviation gain identity on `nonnegValuationSet M`:
$\delta_{i, \mathbb{R}_{\ge 0}^{2^M}}^{\hat{\vec{p}}}(\vec{v}) =
\hat{p}_i(\vec{v}) - p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem deviationGainOn_nonnegValuationSet_eq_sub_wtPayment
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {p_hat : (N → Finset M → ℝ) → N → ℝ}
    {v : N → Finset M → ℝ} {i : N} (hi : i ∈ winningBidders (S_rule v))
    (hvcg : vcgPayment B v (S_rule v) i ≤ wtPayment B Θ v (S_rule v) i)
    (hge : ∀ v_hat ∈ nonnegValuationSet M,
      wtPayment B Θ (Function.update v i v_hat) (S_rule (Function.update v i v_hat)) i ≤
        p_hat (Function.update v i v_hat) i)
    (hIR_eps : ∀ ε : ℝ, 0 < ε →
      let v_e := weakestTypeEpsMisreport B Θ v (S_rule v) i ε
      p_hat (Function.update v i v_e) i ≤ v_e (S_rule (Function.update v i v_e) i)) :
    deviationGainOn (nonnegValuationSet M) S_rule p_hat v i =
      p_hat v i - wtPayment B Θ v (S_rule v) i := by
  rw [deviationGainOn_def, reportingUtility_apply,
    maxMisreportUtilityOn_nonnegValuationSet_eq_wtUtility hEff hi hvcg hge hIR_eps]
  ring

end Lemma41AndTheorem42

end Papers.arxiv_2505_13680
