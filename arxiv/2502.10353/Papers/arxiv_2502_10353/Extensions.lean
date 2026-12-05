module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10353.Defs

/-!
# Semi-Synthetic Match Quality and Sample-Average MILP (`arXiv:2502.10353v3`, Appendices A & B)

This module formalizes the empirical data-generation formula of Appendix A
(`appendix/experimental_details.tex`) and the exact sample-average MILP characterization of
Appendix B (`appendix/milp.tex`, `eq:milp`) under standard Lean axioms:

1. **Clipped semi-synthetic match quality (`appendix/experimental_details.tex`)**:
   `semiSyntheticQuality` combining comorbidity--specialty alignment $\beta_{i, j}$ and clipped
   inverse distance $\mathrm{Clip}(\bar{d} / d_{i, j} - 1, 0, 1)$, together with threshold
   calibration (`semiSyntheticQuality_at_threshold`), distance monotonicity
   (`semiSyntheticQuality_antitone_distance`), and $[0, 1]$ quality-entry bounds
   (`isQualityEntry_semiSyntheticQuality`).
2. **Sample-average optimal menu MILP (`appendix/milp.tex`, `eq:milp`)**: sampled scenarios
   (`MILPScenario`), running provider capacity (`milpCap`), full MILP feasibility (`IsMILPSol`),
   sample-average objective (`milpObj`), sequential-dynamics feasibility (`finalChoice_isMILPSol`,
   `milpObj_choiceIndicator`), uniqueness under strict per-patient preferences
   (`milpSol_unique_of_strict`, `milpObj_eq_sampleAverage_of_strict`), and a concrete non-degenerate
   witness (`exists_isMILPSol_strict`).

## Source correspondence

* `appendix/experimental_details.tex`, lines 5–17 (`\label{app:experimental_details}`): clipped
  semi-synthetic match quality $\hat{\theta}_{i, j}$.
* `appendix/milp.tex`, lines 9–51 (`\label{app:milp}`, `\label{eq:milp}`): sample-average MILP
  formulation and exact equivalence with sequential choice dynamics.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

/-! ## Section 1: Clipped Semi-Synthetic Match Quality (Appendix A) -/

/-- Clipped semi-synthetic match quality matrix
$\hat{\theta}_{i, j} = \alpha + (1 - \alpha)\bigl(\omega \beta_{i, j} +
(1 - \omega)\,\mathrm{Clip}(\bar{d}/d_{i, j} - 1, 0, 1)\bigr)$. -/
def semiSyntheticQuality {N M : ℕ} (α ω dBar : ℝ) (β d : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    α + (1 - α) * (ω * β i j + (1 - ω) * max 0 (min 1 (dBar / d i j - 1)))

@[simp]
theorem semiSyntheticQuality_apply {N M : ℕ} (α ω dBar : ℝ) (β d : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) :
    semiSyntheticQuality α ω dBar β d i j =
      α + (1 - α) * (ω * β i j + (1 - ω) * max 0 (min 1 (dBar / d i j - 1))) := by
  unfold semiSyntheticQuality; rfl

/-- At the threshold distance $d_{i, j} = \bar{d} \ne 0$ without comorbidity match
($\beta_{i, j} = 0$), the clipped semi-synthetic match quality equals $\alpha$. -/
theorem semiSyntheticQuality_at_threshold {N M : ℕ} (α ω dBar : ℝ)
    (β d : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M)
    (hd : d i j = dBar) (hd0 : dBar ≠ 0) (hβ : β i j = 0) :
    semiSyntheticQuality α ω dBar β d i j = α := by
  rw [semiSyntheticQuality_apply, hd, div_self hd0, hβ]
  norm_num

/-- At the threshold distance $d_{i, j} = \bar{d} \ne 0$, comorbidity alignment shifts match quality
by $(1 - \alpha) \omega \beta_{i, j}$ above the baseline $\alpha$. -/
theorem semiSyntheticQuality_at_threshold_comorbidity {N M : ℕ} (α ω dBar : ℝ)
    (β d : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M)
    (hd : d i j = dBar) (hd0 : dBar ≠ 0) :
    semiSyntheticQuality α ω dBar β d i j = α + (1 - α) * ω * β i j := by
  rw [semiSyntheticQuality_apply, hd, div_self hd0]
  norm_num
  ring

/-- For fixed comorbidity alignment, increasing positive patient--provider distance weakly decreases
clipped semi-synthetic match quality whenever $\alpha \le 1$, $\omega \le 1$, and
$\bar{d} \ge 0$. -/
theorem semiSyntheticQuality_antitone_distance {N M : ℕ} {α ω dBar : ℝ}
    (hα : α ≤ 1) (hω : ω ≤ 1) (hdBar : 0 ≤ dBar)
    (β d₁ d₂ : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M)
    (hd₁ : 0 < d₁ i j) (hdle : d₁ i j ≤ d₂ i j) :
    semiSyntheticQuality α ω dBar β d₂ i j ≤ semiSyntheticQuality α ω dBar β d₁ i j := by
  simp only [semiSyntheticQuality_apply]
  have hdiv : dBar / d₂ i j ≤ dBar / d₁ i j :=
    div_le_div_of_nonneg_left hdBar hd₁ hdle
  have hclip :
      max (0 : ℝ) (min 1 (dBar / d₂ i j - 1)) ≤ max (0 : ℝ) (min 1 (dBar / d₁ i j - 1)) :=
    max_le_max_left 0 (min_le_min_left 1 (by linarith))
  have hcoeff : 0 ≤ (1 - α) * (1 - ω) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Lower bound: for $\alpha \le 1$, $\omega \in [0, 1]$, and $\beta_{i, j} \ge 0$, the
hyperparameter $\alpha$ sets a lower limit on `semiSyntheticQuality`. -/
theorem alpha_le_semiSyntheticQuality {N M : ℕ} {α ω dBar : ℝ}
    {β d : Matrix (Fin N) (Fin M) ℝ} (hα1 : α ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {i : Fin N} {j : Fin M} (hβ0 : 0 ≤ β i j) :
    α ≤ semiSyntheticQuality α ω dBar β d i j := by
  rw [semiSyntheticQuality_apply]
  have hc0 : (0 : ℝ) ≤ max 0 (min 1 (dBar / d i j - 1)) := le_max_left _ _
  have hinner : 0 ≤ ω * β i j + (1 - ω) * max 0 (min 1 (dBar / d i j - 1)) := by nlinarith
  nlinarith

/-- Every entry of `semiSyntheticQuality` lies in $[0, 1]$ for all $\alpha, \omega \in [0, 1]$ and
$\beta_{i, j} \in [0, 1]$ (for any $\bar{d}$ and distance matrix $d$). -/
theorem isQualityEntry_semiSyntheticQuality {N M : ℕ} {α ω dBar : ℝ}
    {β d : Matrix (Fin N) (Fin M) ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {i : Fin N} {j : Fin M} (hβ0 : 0 ≤ β i j) (hβ1 : β i j ≤ 1) :
    0 ≤ semiSyntheticQuality α ω dBar β d i j ∧
      semiSyntheticQuality α ω dBar β d i j ≤ 1 := by
  constructor
  · exact le_trans hα0 (alpha_le_semiSyntheticQuality hα1 hω0 hω1 hβ0)
  · rw [semiSyntheticQuality_apply]
    have hc1 : max (0 : ℝ) (min 1 (dBar / d i j - 1)) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have hinner : ω * β i j + (1 - ω) * max 0 (min 1 (dBar / d i j - 1)) ≤ 1 := by nlinarith
    nlinarith

/-- Default parameter instantiation $\alpha = \omega = 1/2$ lies in $[0, 1]$ whenever
$\beta_{i, j} \in [0, 1]$. -/
theorem isQualityEntry_semiSyntheticQuality_default {N M : ℕ} {dBar : ℝ}
    {β d : Matrix (Fin N) (Fin M) ℝ} {i : Fin N} {j : Fin M}
    (hβ0 : 0 ≤ β i j) (hβ1 : β i j ≤ 1) :
    0 ≤ semiSyntheticQuality (1 / 2) (1 / 2) dBar β d i j ∧
      semiSyntheticQuality (1 / 2) (1 / 2) dBar β d i j ≤ 1 :=
  isQualityEntry_semiSyntheticQuality (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hβ0 hβ1

/-! ## Section 2: Sample-Average MILP Formulation (Appendix B, `eq:milp`) -/

/-- Sampled scenario $s$ pairing a realized utility matrix $\boldsymbol{\theta}^{(s)}$ with a
realized patient response order $\boldsymbol{\sigma}^{(s)}$. -/
structure MILPScenario (N M : ℕ) where
  /-- Realized utility matrix $\boldsymbol{\theta}^{(s)} \in \mathbb{R}^{N \times (M + 1)}$. -/
  θ : Matrix (Fin N) (Fin (M + 1)) ℝ
  /-- Realized patient response order $\boldsymbol{\sigma}^{(s)}$. -/
  σ : Equiv.Perm (Fin N)

/-- Remaining capacity $c_{t, j, s} = \bar{c}_j - \sum_{t' < t} y_{\sigma_{t'}^{(s)}, j, s}$ of
provider $j$ entering arrival position $t$ in scenario $s$. -/
def milpCap {N M S : ℕ} (cBar : Fin M → ℕ) (scenarios : Fin S → MILPScenario N M)
    (y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ) (s : Fin S) (t : Fin N) (j : Fin M) : ℝ :=
  (cBar j : ℝ) - ∑ t' ∈ Finset.univ.filter (fun t' : Fin N ↦ t' < t),
    y s ((scenarios s).σ t') (providerOpt j)

theorem milpCap_def {N M S : ℕ} (cBar : Fin M → ℕ) (scenarios : Fin S → MILPScenario N M)
    (y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ) (s : Fin S) (t : Fin N) (j : Fin M) :
    milpCap cBar scenarios y s t j =
      (cBar j : ℝ) - ∑ t' ∈ Finset.univ.filter (fun t' : Fin N ↦ t' < t),
        y s ((scenarios s).σ t') (providerOpt j) := by
  unfold milpCap; rfl

/-- Full feasibility predicate encoding every constraint of the sample-average MILP (`eq:milp`,
`appendix/milp.tex`, lines 16–43). -/
structure IsMILPSol {N M S : ℕ} (k : ℕ) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) (X : Matrix (Fin N) (Fin M) ℝ)
    (y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ) : Prop where
  /-- Binary menu entries $X_{i, j} \in \{0, 1\}$. -/
  menu_binary : IsBinaryMenu X
  /-- Menu size budget $\sum_{j = 1}^M X_{i, j} \le k$ for every patient $i$. -/
  menu_size : ∀ i : Fin N, menuSize X i ≤ (k : ℝ)
  /-- Binary selection indicators $y_{i, o, s} \in \{0, 1\}$. -/
  y_binary : ∀ (s : Fin S) (i : Fin N) (o : Fin (M + 1)), y s i o = 0 ∨ y s i o = 1
  /-- Each patient selects exactly one option in each scenario: $\sum_{o = 1}^{M + 1} y_{i, o, s}
  = 1$. -/
  y_sum_one : ∀ (s : Fin S) (i : Fin N), ∑ o : Fin (M + 1), y s i o = 1
  /-- Patients only select offered providers: $y_{i, j, s} \le X_{i, j}$. -/
  y_le_menu : ∀ (s : Fin S) (i : Fin N) (j : Fin M), y s i (providerOpt j) ≤ X i j
  /-- Provider capacity constraint $\sum_{i = 1}^N y_{i, j, s} \le \bar{c}_j$. -/
  cap_total : ∀ (s : Fin S) (j : Fin M), ∑ i : Fin N, y s i (providerOpt j) ≤ (cBar j : ℝ)
  /-- Non-negative running capacity $c_{t, j, s} \ge 0$. -/
  cap_nonneg : ∀ (s : Fin S) (t : Fin N) (j : Fin M), 0 ≤ milpCap cBar scenarios y s t j
  /-- Greedy utility optimality against every offered available provider at arrival position $t$. -/
  choice_provider : ∀ (s : Fin S) (t : Fin N) (j : Fin M),
    (scenarios s).θ ((scenarios s).σ t) (providerOpt j) *
      (if 0 < milpCap cBar scenarios y s t j then (1 : ℝ) else 0) *
      X ((scenarios s).σ t) j ≤
      ∑ o : Fin (M + 1),
        y s ((scenarios s).σ t) o * (scenarios s).θ ((scenarios s).σ t) o
  /-- Greedy utility optimality against the exit option at arrival position $t$. -/
  choice_exit : ∀ (s : Fin S) (t : Fin N),
    (scenarios s).θ ((scenarios s).σ t) (exitOpt M) ≤
      ∑ o : Fin (M + 1),
        y s ((scenarios s).σ t) o * (scenarios s).θ ((scenarios s).σ t) o

/-- Sample-average MILP objective
$\frac{1}{S} \sum_{s = 1}^S \sum_{i = 1}^N \sum_{o = 1}^{M + 1} y_{i, o, s} \theta^{(s)}_{i, o}$. -/
def milpObj {N M S : ℕ} (scenarios : Fin S → MILPScenario N M)
    (y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ) : ℝ :=
  (S : ℝ)⁻¹ * ∑ s : Fin S, ∑ i : Fin N, ∑ o : Fin (M + 1), y s i o * (scenarios s).θ i o

theorem milpObj_def {N M S : ℕ} (scenarios : Fin S → MILPScenario N M)
    (y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ) :
    milpObj scenarios y =
      (S : ℝ)⁻¹ * ∑ s : Fin S, ∑ i : Fin N, ∑ o : Fin (M + 1),
        y s i o * (scenarios s).θ i o := by
  unfold milpObj; rfl

/-- Binary selection indicator matrix $y_{i, o, s} = \mathbf{1}[s_i(\mathbf{X}, \sigma^{(s)};
\theta^{(s)}) = o]$ induced by the sequential response dynamics. -/
def choiceIndicator {N M S : ℕ} (tie : TieRule N M) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) (X : Matrix (Fin N) (Fin M) ℝ) :
    Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ :=
  fun s ↦ Matrix.of fun i o ↦
    if finalChoice tie (scenarios s).θ X cBar (scenarios s).σ i = o then 1 else 0

@[simp]
theorem choiceIndicator_apply {N M S : ℕ} (tie : TieRule N M) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) (X : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin S) (i : Fin N) (o : Fin (M + 1)) :
    choiceIndicator tie cBar scenarios X s i o =
      if finalChoice tie (scenarios s).θ X cBar (scenarios s).σ i = o then 1 else 0 := by
  unfold choiceIndicator; rfl

private theorem permList_split_at {N : ℕ} (σ : Equiv.Perm (Fin N)) (t : Fin N) :
    permList σ = (permList σ).take t.1 ++ σ t :: (permList σ).drop (t.1 + 1) := by
  have hlt : t.1 < (permList σ).length := by rw [length_permList]; exact t.2
  have hdrop : (permList σ).drop t.1 = σ t :: (permList σ).drop (t.1 + 1) := by
    have h1 := List.cons_getElem_drop_succ (l := permList σ) (n := t.1) (h := hlt)
    rw [permList_getElem σ t.1 t.2] at h1
    exact h1.symm
  rw [← hdrop, List.take_append_drop]

private theorem finalChoice_at_pos {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (t : Fin N) :
    finalChoice tie θ X cBar σ (σ t) =
      selectOption tie θ X (runList tie θ X cBar ((permList σ).take t.1)).cap (σ t) :=
  finalChoice_eq_selectOption_of_split tie θ X cBar σ (permList_split_at σ t)

private theorem runList_take_cap_add_prefix_fill {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (j : Fin M) :
    ∀ m : ℕ, m ≤ N →
      (runList tie θ X cBar ((permList σ).take m)).cap j +
        (Finset.univ.filter fun t' : Fin N ↦
          t'.1 < m ∧ finalChoice tie θ X cBar σ (σ t') = providerOpt j).card = cBar j
  | 0, _ => by
      simp
  | m + 1, hm => by
      have hm_lt : m < N := by omega
      have hm_le : m ≤ N := by omega
      have ih := runList_take_cap_add_prefix_fill tie θ X cBar σ j m hm_le
      let tm : Fin N := ⟨m, hm_lt⟩
      have htake : (permList σ).take (m + 1) = (permList σ).take m ++ [σ tm] := by
        have hlt : m < (permList σ).length := by rw [length_permList]; exact hm_lt
        rw [List.take_succ_eq_append_getElem hlt, permList_getElem σ m hm_lt]
      have hfc : finalChoice tie θ X cBar σ (σ tm) =
          selectOption tie θ X (runList tie θ X cBar ((permList σ).take m)).cap (σ tm) :=
        finalChoice_at_pos tie θ X cBar σ tm
      have hcap_step :
          (runList tie θ X cBar ((permList σ).take (m + 1))).cap j =
            decCap (runList tie θ X cBar ((permList σ).take m)).cap
              (finalChoice tie θ X cBar σ (σ tm)) j := by
        rw [htake, runList_concat, stepSeq_cap, hfc]
      have hfilt :
          (Finset.univ.filter fun t' : Fin N ↦
              t'.1 < m + 1 ∧ finalChoice tie θ X cBar σ (σ t') = providerOpt j) =
            if finalChoice tie θ X cBar σ (σ tm) = providerOpt j then
              insert tm (Finset.univ.filter fun t' : Fin N ↦
                t'.1 < m ∧ finalChoice tie θ X cBar σ (σ t') = providerOpt j)
            else
              Finset.univ.filter fun t' : Fin N ↦
                t'.1 < m ∧ finalChoice tie θ X cBar σ (σ t') = providerOpt j := by
        ext t'
        by_cases htm : t' = tm
        · subst htm
          by_cases hfcj : finalChoice tie θ X cBar σ (σ tm) = providerOpt j <;>
            simp [tm, hfcj]
        · have hne_val : t'.1 ≠ m := fun h ↦ htm (Fin.ext h)
          have hle_iff : t'.1 ≤ m ↔ t'.1 < m := by omega
          by_cases hfcj : finalChoice tie θ X cBar σ (σ tm) = providerOpt j <;>
            simp [htm, hfcj, hle_iff]
      have htm_notMem : tm ∉ Finset.univ.filter (fun t' : Fin N ↦
          t'.1 < m ∧ finalChoice tie θ X cBar σ (σ t') = providerOpt j) := by
        simp [tm]
      rw [hcap_step, hfilt]
      by_cases hfcj : finalChoice tie θ X cBar σ (σ tm) = providerOpt j
      · have hpos : 0 < (runList tie θ X cBar ((permList σ).take m)).cap j := by
          have havail := selectOption_mem_availOptions tie θ X
            (runList tie θ X cBar ((permList σ).take m)).cap (σ tm)
          rw [← hfc, hfcj, providerOpt_mem_availOptions] at havail
          exact havail.2
        simp only [hfcj, decCap_providerOpt_self, ↓reduceIte,
          Finset.card_insert_of_notMem htm_notMem]
        omega
      · simp only [hfcj, decCap_apply, ↓reduceIte]
        exact ih

private theorem milpCap_choiceIndicator_eq {N M S : ℕ} (tie : TieRule N M) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) (X : Matrix (Fin N) (Fin M) ℝ)
    (s : Fin S) (t : Fin N) (j : Fin M) :
    milpCap cBar scenarios (choiceIndicator tie cBar scenarios X) s t j =
      ((runList tie (scenarios s).θ X cBar ((permList (scenarios s).σ).take t.1)).cap j : ℝ) := by
  rw [milpCap_def]
  have hsum :
      (∑ t' ∈ Finset.univ.filter (fun t' : Fin N ↦ t' < t),
        choiceIndicator tie cBar scenarios X s ((scenarios s).σ t') (providerOpt j)) =
      ((Finset.univ.filter fun t' : Fin N ↦
        t'.1 < t.1 ∧ finalChoice tie (scenarios s).θ X cBar (scenarios s).σ ((scenarios s).σ t') =
          providerOpt j).card : ℝ) := by
    simp only [choiceIndicator_apply, Finset.sum_boole]
    congr 2
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [hsum]
  have hinv := runList_take_cap_add_prefix_fill tie (scenarios s).θ X cBar (scenarios s).σ j
    t.1 t.2.le
  have hinvR :
      ((runList tie (scenarios s).θ X cBar ((permList (scenarios s).σ).take t.1)).cap j : ℝ) +
        ((Finset.univ.filter fun t' : Fin N ↦
          t'.1 < t.1 ∧
            finalChoice tie (scenarios s).θ X cBar (scenarios s).σ ((scenarios s).σ t') =
              providerOpt j).card : ℝ) = (cBar j : ℝ) := by
    exact_mod_cast hinv
  linarith

/-- The MILP objective evaluated on `choiceIndicator` equals the exact sample-average realized
welfare across the $S$ scenarios. -/
theorem milpObj_choiceIndicator {N M S : ℕ} (tie : TieRule N M) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) (X : Matrix (Fin N) (Fin M) ℝ) :
    milpObj scenarios (choiceIndicator tie cBar scenarios X) =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        realizedWelfare tie (scenarios s).θ X cBar (scenarios s).σ := by
  rw [milpObj_def]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [realizedWelfare_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [choiceIndicator_apply]

/-- **Sequential Dynamics Produce a Valid MILP Solution (`eq:milp`)**: for every $k$-feasible binary
menu $\mathbf{X}$ and valid utility matrices $\boldsymbol{\theta}^{(s)} \in [0, 1]^{N \times
(M + 1)}$, the sequential choices `choiceIndicator tie cBar scenarios X` satisfy all constraints of
`IsMILPSol`. -/
theorem finalChoice_isMILPSol {N M S : ℕ} (tie : TieRule N M) (k : ℕ) (cBar : Fin M → ℕ)
    (scenarios : Fin S → MILPScenario N M) {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsFeasibleMenu k X) (hθ : ∀ s : Fin S, IsUtilityMatrix (scenarios s).θ) :
    IsMILPSol k cBar scenarios X (choiceIndicator tie cBar scenarios X) := by
  rcases isFeasibleMenu_iff.mp hX with ⟨hXbin, hXsize⟩
  refine
    { menu_binary := hXbin
      menu_size := hXsize
      y_binary := fun s i o ↦ by
        simp only [choiceIndicator_apply]
        split_ifs <;> simp
      y_sum_one := fun s i ↦ by
        simp [choiceIndicator_apply]
      y_le_menu := fun s i j ↦ by
        simp only [choiceIndicator_apply]
        split_ifs with hfc
        · rw [menu_eq_one_of_finalChoice tie (scenarios s).θ X cBar (scenarios s).σ hfc]
        · exact hXbin.entry_nonneg i j
      cap_total := fun s j ↦ by
        simp only [choiceIndicator_apply, Finset.sum_boole]
        exact_mod_cast fill_le_cap tie (scenarios s).θ X cBar (scenarios s).σ j
      cap_nonneg := fun s t j ↦ by
        rw [milpCap_choiceIndicator_eq]
        exact Nat.cast_nonneg _
      choice_provider := fun s t j ↦ by
        have hlhs :
            ∑ o : Fin (M + 1),
              choiceIndicator tie cBar scenarios X s ((scenarios s).σ t) o *
                (scenarios s).θ ((scenarios s).σ t) o =
              (scenarios s).θ ((scenarios s).σ t)
                (finalChoice tie (scenarios s).θ X cBar (scenarios s).σ ((scenarios s).σ t)) := by
          simp [choiceIndicator_apply]
        rw [hlhs, milpCap_choiceIndicator_eq]
        rcases isBinaryMenu_iff.mp hXbin ((scenarios s).σ t) j with hX0 | hX1
        · rw [hX0, mul_zero]
          exact (isUtilityMatrix_iff.mp (hθ s) ((scenarios s).σ t) _).1
        · rw [hX1, mul_one]
          split_ifs with hpos
          · rw [mul_one]
            have hposN :
                0 < (runList tie (scenarios s).θ X cBar
                  ((permList (scenarios s).σ).take t.1)).cap j :=
              Nat.cast_pos.mp hpos
            rw [finalChoice_at_pos]
            exact le_utility_selectOption tie (scenarios s).θ X _ ((scenarios s).σ t)
              ((providerOpt_mem_availOptions X _ ((scenarios s).σ t) j).mpr ⟨hX1, hposN⟩)
          · rw [mul_zero]
            exact (isUtilityMatrix_iff.mp (hθ s) ((scenarios s).σ t) _).1
      choice_exit := fun s t ↦ by
        have hlhs :
            ∑ o : Fin (M + 1),
              choiceIndicator tie cBar scenarios X s ((scenarios s).σ t) o *
                (scenarios s).θ ((scenarios s).σ t) o =
              (scenarios s).θ ((scenarios s).σ t)
                (finalChoice tie (scenarios s).θ X cBar (scenarios s).σ ((scenarios s).σ t)) := by
          simp [choiceIndicator_apply]
        rw [hlhs]
        exact exit_utility_le_finalChoice tie (scenarios s).θ X cBar (scenarios s).σ
          ((scenarios s).σ t) }

private theorem exists_unique_chosen_of_milp {N M S : ℕ} {k : ℕ} {cBar : Fin M → ℕ}
    {scenarios : Fin S → MILPScenario N M} {X : Matrix (Fin N) (Fin M) ℝ}
    {y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ}
    (hsol : IsMILPSol k cBar scenarios X y) (s : Fin S) (i : Fin N) :
    ∃ o₀ : Fin (M + 1), ∀ o : Fin (M + 1), y s i o = if o₀ = o then 1 else 0 := by
  have hsum_card :
      (∑ o : Fin (M + 1), y s i o) =
        ((Finset.univ.filter fun o : Fin (M + 1) ↦ y s i o = 1).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rcases hsol.y_binary s i o with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard1 : (Finset.univ.filter fun o : Fin (M + 1) ↦ y s i o = 1).card = 1 := by
    have h1 : ((Finset.univ.filter fun o : Fin (M + 1) ↦ y s i o = 1).card : ℝ) = 1 := by
      rw [← hsum_card, hsol.y_sum_one s i]
    exact_mod_cast h1
  rcases Finset.card_eq_one.mp hcard1 with ⟨o₀, ho₀⟩
  refine ⟨o₀, fun o ↦ ?_⟩
  by_cases hoo : o₀ = o
  · subst hoo
    have hmem : o₀ ∈ Finset.univ.filter (fun o : Fin (M + 1) ↦ y s i o = 1) := by
      rw [ho₀]; exact Finset.mem_singleton_self o₀
    simp [(Finset.mem_filter.mp hmem).2]
  · have hnotMem : o ∉ Finset.univ.filter (fun o : Fin (M + 1) ↦ y s i o = 1) := by
      rw [ho₀, Finset.mem_singleton]
      exact Ne.symm hoo
    have hne1 : y s i o ≠ 1 := by simpa using hnotMem
    rcases hsol.y_binary s i o with h0 | h1
    · simp [hoo, h0]
    · exact False.elim (hne1 h1)

/-- **MILP Uniqueness under Strict Preferences (`eq:milp`)**: whenever every patient has strict
preferences across all $M + 1$ options in each scenario, every feasible MILP selection `y`
coincides with the sequential dynamics indicator `choiceIndicator tie cBar scenarios X`. -/
theorem milpSol_unique_of_strict {N M S : ℕ} (tie : TieRule N M) {k : ℕ} {cBar : Fin M → ℕ}
    {scenarios : Fin S → MILPScenario N M} {X : Matrix (Fin N) (Fin M) ℝ}
    {y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ}
    (hsol : IsMILPSol k cBar scenarios X y)
    (hstrict : ∀ (s : Fin S) (i : Fin N) (o₁ o₂ : Fin (M + 1)),
      o₁ ≠ o₂ → (scenarios s).θ i o₁ ≠ (scenarios s).θ i o₂) :
    y = choiceIndicator tie cBar scenarios X := by
  funext s
  ext i o
  let chosen : Fin N → Fin (M + 1) := fun u ↦ (exists_unique_chosen_of_milp hsol s u).choose
  have hchosen_spec : ∀ (u : Fin N) (o' : Fin (M + 1)),
      y s u o' = if chosen u = o' then 1 else 0 :=
    fun u ↦ (exists_unique_chosen_of_milp hsol s u).choose_spec
  have hmain : ∀ m : ℕ, ∀ hm : m < N,
      chosen ((scenarios s).σ ⟨m, hm⟩) =
        finalChoice tie (scenarios s).θ X cBar (scenarios s).σ ((scenarios s).σ ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let tm : Fin N := ⟨m, hm⟩
      let σ := (scenarios s).σ
      let θ := (scenarios s).θ
      let cap_m : Fin M → ℕ := (runList tie θ X cBar ((permList σ).take m)).cap
      have hcap_eq : ∀ j : Fin M, milpCap cBar scenarios y s tm j = (cap_m j : ℝ) := by
        intro j
        rw [← milpCap_choiceIndicator_eq tie cBar scenarios X s tm j, milpCap_def, milpCap_def]
        congr 1
        refine Finset.sum_congr rfl fun t' ht' ↦ ?_
        have ht'_lt : t'.1 < m := (Finset.mem_filter.mp ht').2
        have hEq_t' : chosen (σ t') = finalChoice tie θ X cBar σ (σ t') := ih t'.1 ht'_lt t'.2
        rw [hchosen_spec (σ t') (providerOpt j), choiceIndicator_apply, hEq_t']
      have hy_nonneg : ∀ (u : Fin N) (o' : Fin (M + 1)), 0 ≤ y s u o' := fun u o' ↦ by
        rcases hsol.y_binary s u o' with h0 | h1 <;> linarith
      have hchosen_avail : chosen (σ tm) ∈ availOptions X cap_m (σ tm) := by
        rcases eq_exitOpt_or_exists_providerOpt (chosen (σ tm)) with hexit | ⟨j, hj⟩
        · rw [hexit]; exact exitOpt_mem_availOptions X cap_m (σ tm)
        · rw [hj, providerOpt_mem_availOptions]
          have hy1 : y s (σ tm) (providerOpt j) = 1 := by
            simp [hchosen_spec (σ tm) (providerOpt j), hj]
          have hX1 : X (σ tm) j = 1 := by
            have hle := hsol.y_le_menu s (σ tm) j
            rw [hy1] at hle
            rcases isBinaryMenu_iff.mp hsol.menu_binary (σ tm) j with h0 | h1
            · linarith
            · exact h1
          have hcap_pos : 0 < cap_m j := by
            let preSet : Finset (Fin N) := Finset.univ.filter (fun t' : Fin N ↦ t' < tm)
            have htm_notMem : tm ∉ preSet := by simp [preSet]
            have hsum_le :
                (∑ t' ∈ insert tm preSet, y s (σ t') (providerOpt j)) ≤
                  ∑ t' : Fin N, y s (σ t') (providerOpt j) :=
              Finset.sum_le_univ_sum_of_nonneg fun t' ↦ hy_nonneg (σ t') (providerOpt j)
            have hsum_eq_total :
                (∑ t' : Fin N, y s (σ t') (providerOpt j)) =
                  ∑ u : Fin N, y s u (providerOpt j) :=
              Equiv.sum_comp σ fun u ↦ y s u (providerOpt j)
            have htot := hsol.cap_total s j
            rw [Finset.sum_insert htm_notMem, hy1] at hsum_le
            have hcapR : (1 : ℝ) ≤ (cap_m j : ℝ) := by
              rw [← hcap_eq j, milpCap_def]
              linarith
            exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
          exact ⟨hX1, hcap_pos⟩
      have hsum_y_theta :
          (∑ o' : Fin (M + 1), y s (σ tm) o' * θ (σ tm) o') = θ (σ tm) (chosen (σ tm)) := by
        simp [hchosen_spec]
      have hchosen_ge : ∀ o' ∈ availOptions X cap_m (σ tm),
          θ (σ tm) o' ≤ θ (σ tm) (chosen (σ tm)) := by
        intro o' ho'
        rw [mem_availOptions] at ho'
        rcases ho' with rfl | ⟨j, rfl, hXj, hcapj⟩
        · have hce := hsol.choice_exit s tm
          rw [hsum_y_theta] at hce
          exact hce
        · have hcp := hsol.choice_provider s tm j
          rw [hsum_y_theta, hcap_eq j, hXj, mul_one] at hcp
          have hposR : (0 : ℝ) < (cap_m j : ℝ) := Nat.cast_pos.mpr hcapj
          simp only [hposR, ↓reduceIte, mul_one] at hcp
          exact hcp
      have hfc_eq : finalChoice tie θ X cBar σ (σ tm) = selectOption tie θ X cap_m (σ tm) :=
        finalChoice_at_pos tie θ X cBar σ tm
      have h1 : θ (σ tm) (selectOption tie θ X cap_m (σ tm)) ≤ θ (σ tm) (chosen (σ tm)) :=
        hchosen_ge _ (selectOption_mem_availOptions tie θ X cap_m (σ tm))
      have h2 : θ (σ tm) (chosen (σ tm)) ≤ θ (σ tm) (selectOption tie θ X cap_m (σ tm)) :=
        le_utility_selectOption tie θ X cap_m (σ tm) hchosen_avail
      have hθ_eq : θ (σ tm) (chosen (σ tm)) = θ (σ tm) (selectOption tie θ X cap_m (σ tm)) :=
        le_antisymm h2 h1
      rw [hfc_eq]
      by_contra hne
      exact hstrict s (σ tm) _ _ hne hθ_eq
  have hi_eq : chosen i = finalChoice tie (scenarios s).θ X cBar (scenarios s).σ i := by
    have h := hmain ((scenarios s).σ.symm i).1 ((scenarios s).σ.symm i).2
    simpa using h
  rw [hchosen_spec i o, choiceIndicator_apply, hi_eq]

/-- **Exact Sample-Average Welfare Characterization (`eq:milp`)**: under strict per-patient
preferences, the MILP objective of any feasible solution `y` equals the exact sample-average
realized welfare of the menu $\mathbf{X}$. -/
theorem milpObj_eq_sampleAverage_of_strict {N M S : ℕ} (tie : TieRule N M) {k : ℕ}
    {cBar : Fin M → ℕ} {scenarios : Fin S → MILPScenario N M} {X : Matrix (Fin N) (Fin M) ℝ}
    {y : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ}
    (hsol : IsMILPSol k cBar scenarios X y)
    (hstrict : ∀ (s : Fin S) (i : Fin N) (o₁ o₂ : Fin (M + 1)),
      o₁ ≠ o₂ → (scenarios s).θ i o₁ ≠ (scenarios s).θ i o₂) :
    milpObj scenarios y =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        realizedWelfare tie (scenarios s).θ X cBar (scenarios s).σ := by
  rw [milpSol_unique_of_strict tie hsol hstrict, milpObj_choiceIndicator]

/-- Non-vacuity witness: there exists a non-degenerate ($N = 2, M = 2, S = 1, k = 1$) instance with
strict per-patient utilities in $[0, 1]$ and a feasible MILP solution. -/
theorem exists_isMILPSol_strict :
    ∃ (cBar : Fin 2 → ℕ) (scenarios : Fin 1 → MILPScenario 2 2)
      (X : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → Matrix (Fin 2) (Fin 3) ℝ),
      (∀ s, IsUtilityMatrix (scenarios s).θ) ∧
      (∀ s i o₁ o₂, o₁ ≠ o₂ → (scenarios s).θ i o₁ ≠ (scenarios s).θ i o₂) ∧
      IsMILPSol 1 cBar scenarios X y := by
  let θ₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun _ o ↦ ((o.1 : ℝ) + 1) / 4
  let scenarios : Fin 1 → MILPScenario 2 2 := fun _ ↦ ⟨θ₀, Equiv.refl (Fin 2)⟩
  let cBar : Fin 2 → ℕ := fun _ ↦ 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let y := choiceIndicator (defaultTieRule 2 2) cBar scenarios X
  have hθ : ∀ s, IsUtilityMatrix (scenarios s).θ := fun _ ↦ by
    rw [isUtilityMatrix_iff]
    intro i o
    have ho : o.1 ≤ 2 := Nat.le_of_lt_succ o.2
    have hoR : (o.1 : ℝ) ≤ 2 := by exact_mod_cast ho
    have ho0 : (0 : ℝ) ≤ (o.1 : ℝ) := Nat.cast_nonneg _
    dsimp [scenarios, θ₀]
    constructor <;> linarith
  have hstrict : ∀ s i o₁ o₂, o₁ ≠ o₂ → (scenarios s).θ i o₁ ≠ (scenarios s).θ i o₂ := by
    intro _ _ o₁ o₂ hne hEq
    dsimp [scenarios, θ₀] at hEq
    have hval : (o₁.1 : ℝ) = (o₂.1 : ℝ) := by linarith
    exact hne (Fin.ext (Nat.cast_injective hval))
  have hX : IsFeasibleMenu 1 X := by
    rw [isFeasibleMenu_iff]
    refine ⟨isBinaryMenu_iff.mpr fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [X]; split_ifs <;> simp
    · rw [menuSize_def]
      dsimp [X]
      simp
  exact ⟨cBar, scenarios, X, y, hθ, hstrict,
    finalChoice_isMILPSol (defaultTieRule 2 2) 1 cBar scenarios hX hθ⟩

end
end Papers.arxiv_2502_10353
