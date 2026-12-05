module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.SleepingExperts
public import Papers.arxiv_2502_17427.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigroup Neyman Regret Metrics and OLO / Sleeping Experts Recalls

This module formalizes the multigroup Neyman regret definitions of *Stronger Neyman Regret
Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arxiv_version.tex`), covering Definition 4: active group indicators, group subsequence Neyman
regret,
group-conditional expected Neyman regret, and $\mathcal{G}$-multigroup Neyman regret, together
with 1-to-1 recalls of the Appendix C.1--C.2 OLO and sleeping-experts primitives proved in
`PaperLib.Probability.Decision.OnlineRegret.SleepingExperts`.

## Main declarations

- `Papers.arxiv_2502_17427.groupActiveIndicator`: Boolean indicator
  $a_{t, i} = \mathbf{1}[x_t \in G_i]$.
- `Papers.arxiv_2502_17427.groupSubsequenceRegret`: realized Neyman regret on the subsequence
  of rounds with $x_t \in G$.
- `Papers.arxiv_2502_17427.groupConditionalNeymanRegret`: group-conditional expected Neyman
  regret $\mathrm{RegVar}_T(\mathcal{A}; G)$.
- `Papers.arxiv_2502_17427.multigroupNeymanRegret`: $\mathcal{G}$-multigroup Neyman regret
  $\mathrm{RegVarMG}_T(\mathcal{A}; \mathcal{G})$.
- `Papers.arxiv_2502_17427.corollary_solo_ftrl`,
  `Papers.arxiv_2502_17427.fact_se_to_olo_reduction`, and
  `Papers.arxiv_2502_17427.theorem_scalefree_se`: 1-to-1 recalls of Corollary `\label{cor:SOLO}`,
  Fact 2 (Sleeping Experts to OLO reduction), and Theorem `\label{thm:scalefree-SE}`.

## Source correspondence

Corresponds to `arxiv_version.tex` (Section 4, Definition 4) and `appendix.tex`
(Appendix C.1--C.2).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section MultigroupMetrics

variable {𝒳 Ω : Type*} {d : ℕ}

/-- Boolean indicator $a_{t, i} = \mathbf{1}[x_t \in G_i]$ of whether context $x_t \in G_i$. -/
noncomputable def groupActiveIndicator (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (t : ℕ) (i : Fin d) :
    Bool := by
  classical exact decide (x t ∈ G i)

/-- Definitional unfolding of `groupActiveIndicator`. -/
lemma groupActiveIndicator_def (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (t : ℕ) (i : Fin d) :
    groupActiveIndicator G x t i = @decide (x t ∈ G i) (Classical.propDecidable _) := by
  classical rfl

@[simp]
lemma groupActiveIndicator_eq_true (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (t : ℕ) (i : Fin d) :
    groupActiveIndicator G x t i = true ↔ x t ∈ G i := by
  classical exact decide_eq_true_iff

@[simp]
lemma groupActiveIndicator_eq_false (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (t : ℕ) (i : Fin d) :
    groupActiveIndicator G x t i = false ↔ x t ∉ G i := by
  classical exact decide_eq_false_iff_not

/-- Realized Neyman regret on the subsequence of units in $G \subseteq \mathcal{X}$. -/
noncomputable def groupSubsequenceRegret (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (p : ℕ → ℝ) (T : ℕ) : ℝ :=
  sSup ((fun pStar : ℝ ↦ ∑ t ∈ Finset.range T,
    G.indicator (fun _ ↦ neymanObjective y t (p t) - neymanObjective y t pStar) (x t)) ''
      Set.Ioo 0 1)

/-- Definitional unfolding of `groupSubsequenceRegret`. -/
lemma groupSubsequenceRegret_def (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (p : ℕ → ℝ) (T : ℕ) :
    groupSubsequenceRegret G x y p T =
      sSup ((fun pStar : ℝ ↦ ∑ t ∈ Finset.range T,
        G.indicator (fun _ ↦ neymanObjective y t (p t) - neymanObjective y t pStar) (x t)) ''
          Set.Ioo 0 1) := by
  rfl

private lemma neymanObjective_nonneg {y : ℕ → Bool → ℝ} {t : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : 0 < 1 - p) : 0 ≤ neymanObjective y t p := by
  rw [neymanObjective_def]
  positivity

@[simp]
lemma groupSubsequenceRegret_zero (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) :
    groupSubsequenceRegret G x y p 0 = 0 := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  simp [groupSubsequenceRegret, hne.image_const]

lemma groupSubsequenceRegret_bddAbove (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (p : ℕ → ℝ) (T : ℕ) :
    BddAbove ((fun pStar : ℝ ↦ ∑ t ∈ Finset.range T,
      G.indicator (fun _ ↦ neymanObjective y t (p t) - neymanObjective y t pStar) (x t)) ''
        Set.Ioo 0 1) := by
  classical
  refine ⟨∑ t ∈ Finset.range T, |neymanObjective y t (p t)|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hx : x t ∈ G
  · rw [Set.indicator_of_mem hx]
    have := neymanObjective_nonneg (y := y) (t := t)
      (Set.mem_Ioo.mp hq).1 (sub_pos.mpr (Set.mem_Ioo.mp hq).2)
    linarith [le_abs_self (neymanObjective y t (p t))]
  · rw [Set.indicator_of_notMem hx]
    exact abs_nonneg _

lemma groupSubsequenceRegret_le {G : Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ}
    {p : ℕ → ℝ} {T : ℕ} {B : ℝ}
    (hB : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      (∑ t ∈ Finset.range T,
        G.indicator (fun _ ↦ neymanObjective y t (p t) - neymanObjective y t q) (x t)) ≤ B) :
    groupSubsequenceRegret G x y p T ≤ B := by
  rw [groupSubsequenceRegret_def]
  refine csSup_le (Set.Nonempty.image _ ⟨1 / 2, by norm_num, by norm_num⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hB q hq

lemma le_groupSubsequenceRegret (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ)
    (p : ℕ → ℝ) (T : ℕ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ t ∈ Finset.range T,
      G.indicator (fun _ ↦ neymanObjective y t (p t) - neymanObjective y t q) (x t)) ≤
      groupSubsequenceRegret G x y p T := by
  rw [groupSubsequenceRegret_def]
  exact le_csSup (groupSubsequenceRegret_bddAbove G x y p T) ⟨q, hq, rfl⟩

/-- Group-conditional expected Neyman regret $\mathrm{RegVar}_T(\mathcal{A}; G)$
(`\label{def:multigroup_regret}`, Definition 4). -/
noncomputable def groupConditionalNeymanRegret [MeasurableSpace Ω] (P : Measure Ω)
    (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (T : ℕ) : ℝ :=
  ∫ ω, groupSubsequenceRegret G x y (fun t ↦ p t ω) T ∂P

/-- Definitional unfolding of `groupConditionalNeymanRegret`. -/
lemma groupConditionalNeymanRegret_def [MeasurableSpace Ω] (P : Measure Ω)
    (G : Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (T : ℕ) :
    groupConditionalNeymanRegret P G x y p T =
      ∫ ω, groupSubsequenceRegret G x y (fun t ↦ p t ω) T ∂P := by
  rfl

/-- $\mathcal{G}$-multigroup Neyman regret
$\mathrm{RegVarMG}_T(\mathcal{A}; \mathcal{G}) = \max_{G \in \mathcal{G}}
  \mathrm{RegVar}_T(\mathcal{A}; G)$ (`\label{def:multigroup_regret}`, Definition 4). -/
noncomputable def multigroupNeymanRegret [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (T : ℕ) : ℝ :=
  sSup (Set.range fun i : Fin d ↦ groupConditionalNeymanRegret P (G i) x y p T)

/-- Definitional unfolding of `multigroupNeymanRegret`. -/
lemma multigroupNeymanRegret_def [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin d → Set 𝒳) (x : ℕ → 𝒳) (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (T : ℕ) :
    multigroupNeymanRegret P G x y p T =
      sSup (Set.range fun i : Fin d ↦ groupConditionalNeymanRegret P (G i) x y p T) := by
  rfl

lemma multigroupNeymanRegret_le_iff [MeasurableSpace Ω] [NeZero d] {P : Measure Ω}
    {G : Fin d → Set 𝒳} {x : ℕ → 𝒳} {y : ℕ → Bool → ℝ} {p : ℕ → Ω → ℝ} {T : ℕ} {B : ℝ} :
    multigroupNeymanRegret P G x y p T ≤ B ↔
      ∀ i : Fin d, groupConditionalNeymanRegret P (G i) x y p T ≤ B := by
  rw [multigroupNeymanRegret_def,
    csSup_le_iff (Set.Finite.bddAbove (Set.finite_range _)) (Set.range_nonempty _),
    Set.forall_mem_range]

end MultigroupMetrics

section OnlinePrimitivesRecall

variable {d : ℕ}

/-- Recall of OLO comparator regret (Appendix C.1, `appendix.tex:175-182`). -/
abbrev paperOloRegret := @ProbabilityTheory.oloRegret

/-- Recall of worst-case OLO regret (Appendix C.1, `appendix.tex:180`). -/
noncomputable abbrev paperOloMaxRegret := @ProbabilityTheory.oloMaxRegret

/-- Recall of sleeping experts regret (Appendix C.1, `appendix.tex:184-193`). -/
noncomputable abbrev paperSleepingExpertsRegret := @ProbabilityTheory.sleepingExpertsRegret

/-- Recall of SOLO FTRL iterates on $\mathbb{R}^d_{\ge 0}$ (Algorithm 4). -/
noncomputable abbrev paperSoloFtrlIterate := @ProbabilityTheory.soloFtrlIterate

/-- Recall of the OLO-to-Sleeping-Experts reduction weights (Algorithm 5). -/
noncomputable abbrev paperOloToSeWeights := @ProbabilityTheory.oloToSleepingExpertsWeights

/-- Recall of the OLO-to-Sleeping-Experts surrogate loss (Algorithm 5). -/
abbrev paperOloToSeSurrogateLoss := @ProbabilityTheory.oloToSleepingExpertsSurrogateLoss

/-- Recall of $\mathcal{A}_{\mathrm{SOLO\,SE}}$ sleeping experts weights (Algorithm 6). -/
noncomputable abbrev paperSoloSeWeights := @ProbabilityTheory.soloSleepingExpertsWeights

/-- Corollary of Fact 1 (`\label{cor:SOLO}`, `appendix.tex:227-234`): scale-free SOLO FTRL regret
bound on the nonnegative orthant $V = \mathbb{R}^d_{\ge 0}$ with squared $L_2$ regularizer:
$\mathrm{Reg}_T(\mathrm{SOLO\,FTRL}; v) \le (\|v\|_2^2 + 6.25) M \sqrt{T}$. -/
theorem corollary_solo_ftrl {ℓ : ℕ → Fin d → ℝ} {T : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hℓ : ∀ t < T, ‖WithLp.toLp 2 (ℓ t)‖ ≤ M) {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    oloRegret ℓ (soloFtrlIterate ℓ) T v ≤
      (‖WithLp.toLp 2 v‖ ^ 2 + 6.25) * M * Real.sqrt T :=
  soloFtrl_regret_le hM hℓ hv

/-- Fact 2 (Sleeping Experts to OLO Reduction, `appendix.tex:255-262`): exact identity equating
sleeping experts regret of Algorithm 5 to worst-case surrogate OLO
regret over standard basis vectors, plus the surrogate loss bound
$\|\widetilde{\ell}_t\|_\infty \le 2 \|\ell_t\|_\infty$. -/
theorem fact_se_to_olo_reduction (a : ℕ → Fin d → Bool) (ℓ w : ℕ → Fin d → ℝ)
    (hw : ∀ t i, 0 ≤ w t i) (T : ℕ) :
    let v : ℕ → Fin d → ℝ := fun t ↦ oloToSleepingExpertsWeights (a t) (w t)
    let surr : ℕ → Fin d → ℝ := fun t ↦ oloToSleepingExpertsSurrogateLoss (a t) (ℓ t) (v t)
    sleepingExpertsRegret a ℓ v T =
      sSup (Set.range fun i : Fin d ↦ oloRegret surr w T (Pi.single i (1 : ℝ))) ∧
    ∀ t i, |surr t i| ≤ 2 * ‖ℓ t‖ := by
  refine ⟨sleepingExpertsRegret_oloToSleepingExperts_eq a ℓ w hw T, fun t i ↦ ?_⟩
  exact abs_oloToSleepingExpertsSurrogateLoss_le
    (fun j ↦ oloToSleepingExpertsWeights_nonneg (hw t) j)
    (sum_oloToSleepingExpertsWeights_le_one (w t)) i

/-- Theorem (`\label{thm:scalefree-SE}`, `appendix.tex:282-287`, Scale-Free Sleeping Experts
Algorithm): $\mathcal{A}_{\mathrm{SOLO\,SE}}$ (Algorithm 6) attains sleeping
experts regret at most $15 M \sqrt{d T}$ for any loss sequence bounded by $M$ in $\ell_\infty$. -/
theorem theorem_scalefree_se [NeZero d] (a : ℕ → Fin d → Bool) {ℓ : ℕ → Fin d → ℝ}
    {T : ℕ} {M : ℝ} (hM : 0 ≤ M) (hℓ : ∀ t < T, ‖ℓ t‖ ≤ M) :
    sleepingExpertsRegret a ℓ (soloSleepingExpertsWeights a ℓ) T ≤
      15 * M * Real.sqrt ((d : ℝ) * T) :=
  sleepingExpertsRegret_soloSleepingExperts_le a hM hℓ

end OnlinePrimitivesRecall

end Papers.arxiv_2502_17427
