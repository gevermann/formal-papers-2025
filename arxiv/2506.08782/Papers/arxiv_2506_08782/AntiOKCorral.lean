module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.PolyaModel

import Mathlib.Data.Finset.Powerset

/-!
# The Anti-OK Corral Model for the First-to-Reach-$n$ Game

This module formalizes Section 4 of Volkov and Wiktorsson, *First to reach $n$ game*
(`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.FullUrnPath`, `Papers.arxiv_2506_08782.balancedPaths`,
  `Papers.arxiv_2506_08782.fullUrnMeasure`, `Papers.arxiv_2506_08782.truncToGamePath`,
  `Papers.arxiv_2506_08782.antiOKCorralMeasure`: without-replacement urn measure on
  `GamePath n` obtained by drawing uniformly from an urn initially containing $n$ balls of each
  type.
- `Papers.arxiv_2506_08782.remainingBallDiff`: difference $D_k = (n - W_1(k)) - (n - W_2(k))$
  between remaining balls of type 1 and type 2 after $k$ draws.
- `Papers.arxiv_2506_08782.antiOKCorralMeasure_cond_player1_round`,
  `Papers.arxiv_2506_08782.antiOKCorralMeasure_cond_player2_round`: Markov bridge transition
  probabilities $\frac{1}{2}(1 \pm \frac{D_k}{2n - k})$.
- `Papers.arxiv_2506_08782.antiOKCorralMeasure_real_player1Wins_and_opponentWins`,
  `Papers.arxiv_2506_08782.antiOKCorralMeasure_real_player2Wins_and_opponentWins`: exact
  combinatorial PMF $\frac{n (2n - 1 - k)! n!}{(2n)! (n - k)!}$ (Equation `\label{Eq:urn}`).
- `Papers.arxiv_2506_08782.antiOKCorralMeasure_real_player1Wins_and_opponentWins_sub_one`,
  `Papers.arxiv_2506_08782.tendsto_antiOKCorralMeasure_real_player1Wins_sub_one`: special case
  $k = 1$ (lines 251–254) giving $\frac{1}{2}\frac{n}{2n - 1} \to \frac{1}{4}$.
- `Papers.arxiv_2506_08782.tendsto_antiOKCorralMeasure_real_player1Wins`,
  `Papers.arxiv_2506_08782.tendsto_antiOKCorralMeasure_real_player2Wins`,
  `Papers.arxiv_2506_08782.tendsto_antiOKCorralMeasure_real_netProfit`: asymptotic
  $2^{-(k + 1)}$ and two-sided $\mathrm{Geometric}(1/2)$ limits (Theorem `\ref{thAntiOK}`).
- `Papers.arxiv_2506_08782.exists_nondegenerate_antiOKCorral_witness`: non-vacuity witness at
  $n = 2, k = 1$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

/-! ### Section 4: Anti-OK Corral Model -/

section AntiOKCorralModel

/-- Full sequence of $2n$ without-replacement draws from an urn initially containing $n$ balls of
type 1 (`true`) and $n$ balls of type 2 (`false`). -/
abbrev FullUrnPath (n : ℕ) : Type := Fin (2 * n) → Bool

/-- Finite set of all $\binom{2n}{n}$ balanced full urn sequences containing $n$ balls of each
type. -/
@[expose] def balancedPaths (n : ℕ) : Finset (FullUrnPath n) :=
  Finset.univ.filter (fun η ↦ (Finset.univ.filter (fun i ↦ η i = true)).card = n)

/-- Cardinality of `balancedPaths n` is $\binom{2n}{n}$. -/
theorem card_balancedPaths (n : ℕ) : (balancedPaths n).card = Nat.choose (2 * n) n := by
  have hbij :
      (balancedPaths n).card = ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).card := by
    refine Finset.card_bij (fun η _ ↦ Finset.univ.filter (fun i ↦ η i = true))
      (fun _ hη ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hη).2⟩)
      (fun η₁ _ η₂ _ h ↦ by
        funext i
        have hi : (η₁ i = true) ↔ (η₂ i = true) := by
          have hmem : i ∈ Finset.univ.filter (fun j ↦ η₁ j = true) ↔
              i ∈ Finset.univ.filter (fun j ↦ η₂ j = true) := by rw [h]
          simpa using hmem
        cases h1 : η₁ i <;> cases h2 : η₂ i <;> simp_all)
      (fun S hS ↦ by
        obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hS
        refine ⟨fun i ↦ decide (i ∈ S), ?_, by ext i; simp⟩
        simp only [balancedPaths, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        convert hcard using 2; ext i; simp)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Uniform probability measure over all $\binom{2n}{n}$ balanced full urn draw sequences. -/
@[expose] noncomputable def fullUrnMeasure (n : ℕ) : Measure (FullUrnPath n) :=
  ((balancedPaths n).card : ℝ≥0∞)⁻¹ • ∑ η ∈ balancedPaths n, Measure.dirac η

/-- `fullUrnMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureFullUrnMeasure (n : ℕ) :
    IsProbabilityMeasure (fullUrnMeasure n) := by
  refine ⟨?_⟩
  have hpos : 0 < (balancedPaths n).card := by
    rw [card_balancedPaths]; exact Nat.choose_pos (by omega)
  simp [fullUrnMeasure, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne')
    (ENNReal.natCast_ne_top _)]

/-- Truncation of a full $2n$-draw sequence to the first $2n - 1$ game rounds. -/
@[expose] def truncToGamePath (n : ℕ) (η : FullUrnPath n) : GamePath n :=
  fun i ↦ η ⟨i.val, by omega⟩

/-- Anti-OK Corral probability measure on `GamePath n`: uniform without-replacement draws from an
urn initially containing $n$ balls of each type, restricted to the first $2n - 1$ rounds. -/
@[expose] noncomputable def antiOKCorralMeasure (n : ℕ) : Measure (GamePath n) :=
  (fullUrnMeasure n).map (truncToGamePath n)

/-- Definitional expansion of `antiOKCorralMeasure`. -/
theorem antiOKCorralMeasure_def (n : ℕ) :
    antiOKCorralMeasure n = (fullUrnMeasure n).map (truncToGamePath n) := rfl

/-- `antiOKCorralMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureAntiOKCorralMeasure (n : ℕ) :
    IsProbabilityMeasure (antiOKCorralMeasure n) := by
  have hmeas : Measurable (truncToGamePath n) := Measurable.of_eval fun i ↦ measurable_pi_apply _
  refine ⟨?_⟩
  rw [antiOKCorralMeasure_def, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, add_apply, ih]

/-- Exact counting formula for the probability of any event under `antiOKCorralMeasure n`. -/
theorem antiOKCorralMeasure_real_apply (n : ℕ) (E : Set (GamePath n))
    [DecidablePred fun η : FullUrnPath n ↦ truncToGamePath n η ∈ E] :
    (antiOKCorralMeasure n).real E =
      (((balancedPaths n).filter (fun η ↦ truncToGamePath n η ∈ E)).card : ℝ) /
        (Nat.choose (2 * n) n : ℝ) := by
  have hmeas_trunc : Measurable (truncToGamePath n) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hmeas_E : MeasurableSet E := (Set.to_countable E).measurableSet
  rw [measureReal_def, antiOKCorralMeasure_def, Measure.map_apply hmeas_trunc hmeas_E,
    fullUrnMeasure, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  have hsum :
      (∑ η ∈ balancedPaths n, Measure.dirac η (truncToGamePath n ⁻¹' E)) =
        (((balancedPaths n).filter (fun η ↦ truncToGamePath n η ∈ E)).card : ℝ≥0∞) := by
    have hterm :
        ∀ η ∈ balancedPaths n,
          Measure.dirac η (truncToGamePath n ⁻¹' E) =
            if truncToGamePath n η ∈ E then (1 : ℝ≥0∞) else 0 := fun η _ ↦ by
      rw [Measure.dirac_apply' _ (hmeas_trunc hmeas_E)]
      by_cases hη : truncToGamePath n η ∈ E <;> simp [hη]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  rw [hsum, card_balancedPaths, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

private lemma card_balancedPaths_inter_prefix {n k : ℕ} (hk : k ≤ 2 * n - 1) (c : Fin k → Bool)
    (hw₁ : (Finset.univ.filter (fun i ↦ c i = true)).card ≤ n)
    (hw₂ : (Finset.univ.filter (fun i ↦ c i = false)).card ≤ n)
    [DecidablePred fun η : FullUrnPath n ↦
      truncToGamePath n η ∈ prefixCylinder n k hk c] :
    ((balancedPaths n).filter
        (fun η ↦ truncToGamePath n η ∈ prefixCylinder n k hk c)).card =
      Nat.choose (2 * n - k)
        (n - (Finset.univ.filter
          (fun i ↦ c i = true)).card) := by
  let w₁ := (Finset.univ.filter (fun i ↦ c i = true)).card
  have hw_sum : w₁ + (Finset.univ.filter (fun i ↦ c i = false)).card = k :=
    card_true_add_card_false c
  let preF : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ i.val < k)
  let sufF : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ k ≤ i.val)
  have huniv : (Finset.univ : Finset (Fin (2 * n))) = preF ∪ sufF := by
    ext i; simp [preF, sufF]; omega
  have hdisj : Disjoint preF sufF := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hcard_suf : sufF.card = 2 * n - k := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [← huniv, Finset.card_univ, Fintype.card_fin,
      card_filter_lt_fin (2 * n) k (by omega)] at htot
    omega
  have hbij :
      ((balancedPaths n).filter (fun η ↦ truncToGamePath n η ∈ prefixCylinder n k hk c)).card =
        (sufF.powersetCard (n - w₁)).card := by
    refine Finset.card_bij (fun η _ ↦ sufF.filter (fun i ↦ η i = true)) ?_ ?_ ?_
    · intro η hη
      obtain ⟨hbal, hpref⟩ := Finset.mem_filter.mp hη
      have htot := (Finset.mem_filter.mp hbal).2
      have hpre_card : (preF.filter (fun i ↦ η i = true)).card = w₁ := by
        rw [card_filter_prefixEmb (by omega : k ≤ 2 * n)]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ (hpref j).symm.trans h, fun h ↦ (hpref j).trans h⟩
      rw [huniv, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)), hpre_card] at htot
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by omega⟩
    · intro η₁ hη₁ η₂ hη₂ h
      obtain ⟨_, hpref₁⟩ := Finset.mem_filter.mp hη₁
      obtain ⟨_, hpref₂⟩ := Finset.mem_filter.mp hη₂
      funext i
      by_cases hi : i.val < k
      · simpa [truncToGamePath] using (hpref₁ ⟨i.val, hi⟩).trans (hpref₂ ⟨i.val, hi⟩).symm
      · have hisuf : i ∈ sufF := by simp [sufF, not_lt.mp hi]
        have hmem : (η₁ i = true) ↔ (η₂ i = true) := by
          have : i ∈ sufF.filter (fun j ↦ η₁ j = true) ↔
              i ∈ sufF.filter (fun j ↦ η₂ j = true) := by rw [h]
          simpa [hisuf] using this
        cases b1 : η₁ i <;> cases b2 : η₂ i <;> simp_all
    · intro S hS
      obtain ⟨hsub, hcardS⟩ := Finset.mem_powersetCard.mp hS
      let η : FullUrnPath n := fun i ↦ if hi : i.val < k then c ⟨i.val, hi⟩ else decide (i ∈ S)
      have hsuf_filt : sufF.filter (fun i ↦ η i = true) = S := by
        ext i; simp only [Finset.mem_filter, sufF, Finset.mem_univ, true_and, η]
        constructor
        · rintro ⟨hik, hdec⟩; rw [dite_eq_right (not_lt.mpr hik), decide_eq_true_eq] at hdec
          exact hdec
        · intro hiS; have hik : k ≤ i.val := by simpa [sufF] using hsub hiS
          exact ⟨hik, by rw [dite_eq_right (not_lt.mpr hik), decide_eq_true_eq]; exact hiS⟩
      have hpre_card : (preF.filter (fun i ↦ η i = true)).card = w₁ := by
        rw [card_filter_prefixEmb (by omega : k ≤ 2 * n)]
        congr 1; ext j; simp [η]
      have hbal_η : η ∈ balancedPaths n := by
        simp only [balancedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [huniv, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)), hpre_card, hsuf_filt, hcardS]
        omega
      exact ⟨η, Finset.mem_filter.mpr ⟨hbal_η, fun j ↦ by simp [truncToGamePath, η]⟩, hsuf_filt⟩
  rw [hbij, Finset.card_powersetCard, hcard_suf]

/-- Difference $D_k = (n - W_1(k)) - (n - W_2(k))$ between the numbers of remaining balls of type 1
and type 2 in the anti-OK Corral urn after $k$ draws. -/
@[expose] def remainingBallDiff (n : ℕ) (ω : GamePath n) (k : ℕ) : ℤ :=
  ((n : ℤ) - (wins1Before ω k : ℤ)) - ((n : ℤ) - (wins2Before ω k : ℤ))

/-- Definitional expansion of `remainingBallDiff`. -/
theorem remainingBallDiff_def (n : ℕ) (ω : GamePath n) (k : ℕ) :
    remainingBallDiff n ω k =
      ((n : ℤ) - (wins1Before ω k : ℤ)) - ((n : ℤ) - (wins2Before ω k : ℤ)) := rfl

private lemma choose_succ_div_choose_real {a b : ℕ} (hb : b < a) :
    (Nat.choose (a - 1) b : ℝ) / (Nat.choose a b : ℝ) = ((a : ℝ) - b) / (a : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a - 1)
  rw [show a - 1 - b = (a - b) - 1 by omega] at hc2
  have hfac_ab :
      (Nat.factorial (a - b) : ℝ) = ((a : ℝ) - b) * (Nat.factorial ((a - b) - 1) : ℝ) := by
    have h := factorial_eq_mul_sub_one_real (m := a - b) (by omega)
    rwa [Nat.cast_sub hb.le] at h
  have hchoose_ne : (Nat.choose a b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hb.le).ne'
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  have hfb_ne : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfab1_ne : (Nat.factorial ((a - b) - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1_real :
      (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ) =
        (Nat.factorial a : ℝ) := by exact_mod_cast hc1
  have hc2_real :
      (Nat.choose (a - 1) b : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial ((a - b) - 1) : ℝ) =
        (Nat.factorial (a - 1) : ℝ) := by exact_mod_cast hc2
  rw [factorial_eq_mul_sub_one_real ha1, hfac_ab] at hc1_real
  field_simp [hchoose_ne, ha_ne]
  have h1 : (Nat.choose (a - 1) b : ℝ) * (a : ℝ) *
      ((Nat.factorial b : ℝ) * (Nat.factorial ((a - b) - 1) : ℝ)) =
      (Nat.factorial (a - 1) : ℝ) * (a : ℝ) := by
    calc _ = ((Nat.choose (a - 1) b : ℝ) * (Nat.factorial b : ℝ) *
          (Nat.factorial ((a - b) - 1) : ℝ)) * (a : ℝ) := by ring
      _ = (Nat.factorial (a - 1) : ℝ) * (a : ℝ) := by rw [hc2_real]
  have h2 : (Nat.choose a b : ℝ) * ((a : ℝ) - b) *
      ((Nat.factorial b : ℝ) * (Nat.factorial ((a - b) - 1) : ℝ)) =
      (Nat.factorial (a - 1) : ℝ) * (a : ℝ) := by
    calc _ = (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) *
          (((a : ℝ) - b) * (Nat.factorial ((a - b) - 1) : ℝ)) := by ring
      _ = (a : ℝ) * (Nat.factorial (a - 1) : ℝ) := hc1_real
      _ = (Nat.factorial (a - 1) : ℝ) * (a : ℝ) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hfb_ne hfab1_ne) (h1.trans h2.symm)

private lemma choose_sub_div_choose_real {a b : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a) :
    (Nat.choose (a - 1) (b - 1) : ℝ) / (Nat.choose a b : ℝ) = (b : ℝ) / (a : ℝ) := by
  have h1 : Nat.choose (a - 1) (b - 1) = Nat.choose (a - 1) (a - b) := by
    rw [← Nat.choose_symm (by omega : b - 1 ≤ a - 1)]; congr 1; omega
  have h2 : Nat.choose a b = Nat.choose a (a - b) := (Nat.choose_symm hba).symm
  rw [h1, h2, choose_succ_div_choose_real (by omega : a - b < a), Nat.cast_sub hba]
  ring

private lemma card_filter_snoc_eq {k : ℕ} (c : Fin k → Bool) (b target : Bool) :
    (Finset.univ.filter
        (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ Bool) c b i = target)).card =
      (Finset.univ.filter (fun i : Fin k ↦ c i = target)).card + if b = target then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Anti-OK Corral transition probability (Player 1 wins round $k + 1$, so $D_{k+1} = D_k - 1$)**:
given a round-$k$ prefix `c` with $w_1 < n$ wins for Player 1 and $w_2 \le n$ wins for Player 2,
the conditional probability that Player 1 wins round $k + 1$ equals
$\frac{n - w_1}{2n - k} = \frac{1}{2}\left(1 + \frac{D_k}{2n - k}\right)$. -/
theorem antiOKCorralMeasure_cond_player1_round {n k : ℕ} (hk : k < 2 * n - 1) (c : Fin k → Bool)
    (hw₁ : (Finset.univ.filter (fun i ↦ c i = true)).card < n)
    (hw₂ : (Finset.univ.filter (fun i ↦ c i = false)).card ≤ n) :
    (antiOKCorralMeasure n).real
        (prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = true}) /
      (antiOKCorralMeasure n).real (prefixCylinder n k hk.le c) =
      (1 / 2 : ℝ) *
        (1 + (((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ) -
          ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ)) / (2 * (n : ℝ) - k)) := by
  classical
  rw [prefixCylinder_inter_round_eq hk c true, antiOKCorralMeasure_real_apply,
    antiOKCorralMeasure_real_apply,
    card_balancedPaths_inter_prefix hk (Fin.snoc (α := fun _ ↦ Bool) c true)
      (by rw [card_filter_snoc_eq]; simp; omega)
      (by rw [card_filter_snoc_eq]; simp; omega),
    card_balancedPaths_inter_prefix hk.le c hw₁.le hw₂,
    card_filter_snoc_eq c true true]
  simp only [↓reduceIte]
  set w₁ := (Finset.univ.filter (fun i ↦ c i = true)).card
  set w₂ := (Finset.univ.filter (fun i ↦ c i = false)).card
  have hw_sum : w₁ + w₂ = k := card_true_add_card_false c
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'),
    show 2 * n - (k + 1) = (2 * n - k) - 1 by omega,
    show n - (w₁ + 1) = (n - w₁) - 1 by omega,
    choose_sub_div_choose_real (by omega) (by omega)]
  have hcast1 : ((n - w₁ : ℕ) : ℝ) = (n : ℝ) - w₁ := Nat.cast_sub hw₁.le
  have hcast2 : ((2 * n - k : ℕ) : ℝ) = 2 * (n : ℝ) - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcastk : (k : ℝ) = (w₁ : ℝ) + (w₂ : ℝ) := by exact_mod_cast hw_sum.symm
  have hden_ne : 2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) ≠ 0 := by
    have hlt : (w₁ : ℝ) + (w₂ : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : w₁ + w₂ < 2 * n)
    linarith
  rw [hcast1, hcast2, hcastk]
  apply mul_right_cancel₀ hden_ne
  calc
    ((n : ℝ) - (w₁ : ℝ)) / (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) *
        (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) =
      (n : ℝ) - (w₁ : ℝ) := div_mul_cancel₀ _ hden_ne
    _ = (1 / 2 : ℝ) * (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) + ((w₂ : ℝ) - (w₁ : ℝ))) := by ring
    _ = (1 / 2 : ℝ) * (1 + ((w₂ : ℝ) - (w₁ : ℝ)) / (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)))) *
          (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) := by
        rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hden_ne]

/-- **Anti-OK Corral transition probability (Player 2 wins round $k + 1$, so $D_{k+1} = D_k + 1$)**:
given a round-$k$ prefix `c` with $w_1 \le n$ wins for Player 1 and $w_2 < n$ wins for Player 2,
the conditional probability that Player 2 wins round $k + 1$ equals
$\frac{n - w_2}{2n - k} = \frac{1}{2}\left(1 - \frac{D_k}{2n - k}\right)$. -/
theorem antiOKCorralMeasure_cond_player2_round {n k : ℕ} (hk : k < 2 * n - 1) (c : Fin k → Bool)
    (hw₁ : (Finset.univ.filter (fun i ↦ c i = true)).card ≤ n)
    (hw₂ : (Finset.univ.filter (fun i ↦ c i = false)).card < n) :
    (antiOKCorralMeasure n).real
        (prefixCylinder n k hk.le c ∩ {ω | ω ⟨k, hk⟩ = false}) /
      (antiOKCorralMeasure n).real (prefixCylinder n k hk.le c) =
      (1 / 2 : ℝ) *
        (1 - (((Finset.univ.filter (fun i ↦ c i = false)).card : ℝ) -
          ((Finset.univ.filter (fun i ↦ c i = true)).card : ℝ)) / (2 * (n : ℝ) - k)) := by
  classical
  rw [prefixCylinder_inter_round_eq hk c false, antiOKCorralMeasure_real_apply,
    antiOKCorralMeasure_real_apply,
    card_balancedPaths_inter_prefix hk (Fin.snoc (α := fun _ ↦ Bool) c false)
      (by rw [card_filter_snoc_eq]; simp; omega)
      (by rw [card_filter_snoc_eq]; simp; omega),
    card_balancedPaths_inter_prefix hk.le c hw₁ hw₂.le,
    card_filter_snoc_eq c false true]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  set w₁ := (Finset.univ.filter (fun i ↦ c i = true)).card
  set w₂ := (Finset.univ.filter (fun i ↦ c i = false)).card
  have hw_sum : w₁ + w₂ = k := card_true_add_card_false c
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'),
    show 2 * n - (k + 1) = (2 * n - k) - 1 by omega,
    choose_succ_div_choose_real (by omega)]
  have hcast1 : ((n - w₁ : ℕ) : ℝ) = (n : ℝ) - w₁ := Nat.cast_sub hw₁
  have hcast2 : ((2 * n - k : ℕ) : ℝ) = 2 * (n : ℝ) - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcastk : (k : ℝ) = (w₁ : ℝ) + (w₂ : ℝ) := by exact_mod_cast hw_sum.symm
  have hden_ne : 2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) ≠ 0 := by
    have hlt : (w₁ : ℝ) + (w₂ : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : w₁ + w₂ < 2 * n)
    linarith
  rw [hcast1, hcast2, hcastk]
  apply mul_right_cancel₀ hden_ne
  calc
    (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) - ((n : ℝ) - (w₁ : ℝ))) /
          (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) *
        (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) =
      2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) - ((n : ℝ) - (w₁ : ℝ)) := div_mul_cancel₀ _ hden_ne
    _ = (1 / 2 : ℝ) * (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)) - ((w₂ : ℝ) - (w₁ : ℝ))) := by ring
    _ = (1 / 2 : ℝ) * (1 - ((w₂ : ℝ) - (w₁ : ℝ)) / (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ)))) *
          (2 * (n : ℝ) - ((w₁ : ℝ) + (w₂ : ℝ))) := by
        rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hden_ne]

private lemma choose_sub_one_div_choose_two_mul_eq_factorial {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (Nat.choose (2 * n - 1 - k) (n - 1) : ℝ) / (Nat.choose (2 * n) n : ℝ) =
      ((n : ℝ) * (Nat.factorial (2 * n - 1 - k) : ℝ) * (Nat.factorial n : ℝ)) /
        ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 ≤ 2 * n - 1 - k)
  rw [show 2 * n - 1 - k - (n - 1) = n - k by omega] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at hc2
  have hchoose2_ne : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hfac_nk_ne : (Nat.factorial (n - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_2n_ne : (Nat.factorial (2 * n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1_real :
      (Nat.choose (2 * n - 1 - k) (n - 1) : ℝ) * (Nat.factorial (n - 1) : ℝ) *
          (Nat.factorial (n - k) : ℝ) =
        (Nat.factorial (2 * n - 1 - k) : ℝ) := by exact_mod_cast hc1
  have hc2_real :
      (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hc2
  field_simp [hchoose2_ne, hfac_2n_ne, hfac_nk_ne]
  rw [← hc2_real, factorial_eq_mul_sub_one_real hn]
  calc
    (Nat.choose (2 * n - 1 - k) (n - 1) : ℝ) *
        ((Nat.choose (2 * n) n : ℝ) * ((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) *
          ((n : ℝ) * (Nat.factorial (n - 1) : ℝ))) *
        (Nat.factorial (n - k) : ℝ) =
      ((Nat.choose (2 * n - 1 - k) (n - 1) : ℝ) * (Nat.factorial (n - 1) : ℝ) *
          (Nat.factorial (n - k) : ℝ)) *
        ((Nat.choose (2 * n) n : ℝ) * (n : ℝ) * ((n : ℝ) * (Nat.factorial (n - 1) : ℝ))) := by
      ring
    _ = (Nat.choose (2 * n) n : ℝ) * (n : ℝ) * (Nat.factorial (2 * n - 1 - k) : ℝ) *
          ((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by rw [hc1_real]; ring

private lemma player1Wins_and_opponentWins_sub_iff {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (ω : GamePath n) :
    (player1Wins n ω ∧ opponentWins n ω = n - k) ↔
      wins1Before ω (2 * n - 1 - k) = n - 1 ∧ ω ⟨2 * n - 1 - k, by omega⟩ = true := by
  let j := n - k
  have hlast_lt : 2 * n - 1 - k < 2 * n - 1 := by omega
  have hnj_eq : 2 * n - 1 - k + 1 = n + j := by omega
  constructor
  · rintro ⟨h1, hopp⟩
    have htau : stoppingRound n ω = n + j := by
      rw [stoppingRound_eq_add_opponentWins hn ω, hopp]
    have hlt : wins1Before ω (2 * n - 1 - k) < n :=
      wins1Before_lt_of_lt_stoppingRound hn ω (by omega)
    have hsucc := wins1Before_succ ω (2 * n - 1 - k)
    rw [hnj_eq, dite_eq_left hlast_lt] at hsucc
    have h1' : wins1Before ω (n + j) = n := by simpa [player1Wins_def, htau] using h1
    rw [h1'] at hsucc
    have hw_last : ω ⟨2 * n - 1 - k, hlast_lt⟩ = true := by
      by_contra hf; rw [ite_eq_right hf] at hsucc; omega
    rw [ite_eq_left hw_last] at hsucc
    exact ⟨by omega, hw_last⟩
  · rintro ⟨hpre, hw_last⟩
    have hsum_prev := wins1Before_add_wins2Before ω (2 * n - 1 - k)
    rw [min_eq_left (by omega : 2 * n - 1 - k ≤ 2 * n - 1), hpre] at hsum_prev
    have hw2_prev : wins2Before ω (2 * n - 1 - k) = j := by omega
    have hsucc1 := wins1Before_succ ω (2 * n - 1 - k)
    rw [hnj_eq, dite_eq_left hlast_lt, ite_eq_left hw_last, hpre] at hsucc1
    have hw1_nj : wins1Before ω (n + j) = n := by omega
    have hsucc2 := wins2Before_succ ω (2 * n - 1 - k)
    have hnot_false : ¬(ω ⟨2 * n - 1 - k, hlast_lt⟩ = false) := by simp [hw_last]
    rw [hnj_eq, dite_eq_left hlast_lt, ite_eq_right hnot_false, hw2_prev] at hsucc2
    have hw2_nj : wins2Before ω (n + j) = j := by omega
    have htau : stoppingRound n ω = n + j := by
      rcases lt_trichotomy (stoppingRound n ω) (n + j) with hlt | heq | hgt
      · have hm_le : stoppingRound n ω ≤ 2 * n - 1 - k := by omega
        have hm1 : wins1Before ω (stoppingRound n ω) ≤ n - 1 := hpre ▸ wins1Before_mono ω hm_le
        have hm2 : wins2Before ω (stoppingRound n ω) ≤ j := hw2_prev ▸ wins2Before_mono ω hm_le
        rcases wins1Before_or_wins2Before_stoppingRound hn ω with h1 | h2 <;> omega
      · exact heq
      · have hlt1 := wins1Before_lt_of_lt_stoppingRound hn ω hgt
        omega
    have hp1 : player1Wins n ω := by rw [player1Wins_def, htau]; exact hw1_nj
    refine ⟨hp1, ?_⟩
    rw [opponentWins_def, ite_eq_left hp1, htau]
    exact hw2_nj

private lemma card_balancedPaths_player1Wins_and_opponentWins {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((balancedPaths n).filter
        (fun η ↦ player1Wins n (truncToGamePath n η) ∧
          opponentWins n (truncToGamePath n η) = n - k)).card =
      Nat.choose (2 * n - 1 - k) (n - 1) := by
  classical
  let preIdx : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ i.val < 2 * n - 1 - k)
  let idxLast : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
  let sufIdx : Finset (Fin (2 * n)) := Finset.univ.filter (fun i ↦ 2 * n - k ≤ i.val)
  have hlast_val : idxLast.val = 2 * n - 1 - k := rfl
  have huniv : (Finset.univ : Finset (Fin (2 * n))) = (preIdx ∪ {idxLast}) ∪ sufIdx := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Fin.ext_iff, hlast_val, true_and, true_iff, preIdx, sufIdx]
    rcases Nat.lt_trichotomy i.val (2 * n - 1 - k) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr (by omega)
  have hdisj1 : Disjoint preIdx {idxLast} := by
    rw [Finset.disjoint_singleton_right]; simp [preIdx, idxLast]
  have hdisj2 : Disjoint (preIdx ∪ {idxLast}) sufIdx := by
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    simp only [Finset.mem_union, preIdx, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, hlast_val, sufIdx] at hi1 hi2
    omega
  have hcount_split :
      ∀ η : FullUrnPath n,
        (Finset.univ.filter (fun i ↦ η i = true)).card =
          (preIdx.filter (fun i ↦ η i = true)).card +
            (({idxLast} : Finset (Fin (2 * n))).filter (fun i ↦ η i = true)).card +
            (sufIdx.filter (fun i ↦ η i = true)).card := fun η ↦ by
    rw [huniv, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj2.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj1.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  have hpre_eq_wins :
      ∀ η : FullUrnPath n,
        (preIdx.filter (fun i ↦ η i = true)).card =
          wins1Before (truncToGamePath n η) (2 * n - 1 - k) := by
    intro η
    rw [wins1Before_def, ← Finset.filter_filter,
      card_filter_prefixEmb (by omega : 2 * n - 1 - k ≤ 2 * n),
      card_filter_prefixEmb (by omega : 2 * n - 1 - k ≤ 2 * n - 1)]
    rfl
  have hcard_pre : preIdx.card = 2 * n - 1 - k :=
    card_filter_lt_fin (2 * n) (2 * n - 1 - k) (by omega)
  have hbij :
      ((balancedPaths n).filter
          (fun η ↦ player1Wins n (truncToGamePath n η) ∧
            opponentWins n (truncToGamePath n η) = n - k)).card =
        (preIdx.powersetCard (n - 1)).card := by
    refine Finset.card_bij (fun η _ ↦ preIdx.filter (fun i ↦ η i = true)) ?_ ?_ ?_
    · intro η hη
      obtain ⟨_, hout⟩ := Finset.mem_filter.mp hη
      have hiff := (player1Wins_and_opponentWins_sub_iff hn hk1 hkn _).mp hout
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (hpre_eq_wins η).trans hiff.1⟩
    · intro η₁ hη₁ η₂ hη₂ h
      obtain ⟨hbal₁, hout₁⟩ := Finset.mem_filter.mp hη₁
      obtain ⟨hbal₂, hout₂⟩ := Finset.mem_filter.mp hη₂
      have hiff₁ := (player1Wins_and_opponentWins_sub_iff hn hk1 hkn _).mp hout₁
      have hiff₂ := (player1Wins_and_opponentWins_sub_iff hn hk1 hkn _).mp hout₂
      have hlast₁ : η₁ idxLast = true := hiff₁.2
      have hlast₂ : η₂ idxLast = true := hiff₂.2
      have htot₁ := (Finset.mem_filter.mp hbal₁).2
      have htot₂ := (Finset.mem_filter.mp hbal₂).2
      rw [hcount_split, hpre_eq_wins, hiff₁.1] at htot₁
      rw [hcount_split, hpre_eq_wins, hiff₂.1] at htot₂
      simp only [Finset.filter_singleton, hlast₁, ↓reduceIte, Finset.card_singleton] at htot₁
      simp only [Finset.filter_singleton, hlast₂, ↓reduceIte, Finset.card_singleton] at htot₂
      have hsuf₁ : sufIdx.filter (fun i ↦ η₁ i = true) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hsuf₂ : sufIdx.filter (fun i ↦ η₂ i = true) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      ext (i : Fin (2 * n))
      by_cases hi1 : i.val < 2 * n - 1 - k
      · have hipre : i ∈ preIdx := by simp [preIdx, hi1]
        have hmem : (η₁ i = true) ↔ (η₂ i = true) := by
          have : i ∈ preIdx.filter (fun m ↦ η₁ m = true) ↔
              i ∈ preIdx.filter (fun m ↦ η₂ m = true) := by rw [h]
          simpa [hipre] using this
        cases b1 : η₁ i <;> cases b2 : η₂ i <;> simp_all
      · by_cases hi2 : i.val = 2 * n - 1 - k
        · have hi_eq : i = idxLast := Fin.ext hi2; rw [hi_eq, hlast₁, hlast₂]
        · have hisuf : i ∈ sufIdx := by simp [sufIdx]; omega
          have hf1 : η₁ i = false := by
            by_contra ht
            have hm : i ∈ sufIdx.filter (fun m ↦ η₁ m = true) :=
              Finset.mem_filter.mpr ⟨hisuf, (Bool.not_eq_false _).mp ht⟩
            rw [hsuf₁] at hm; simp at hm
          have hf2 : η₂ i = false := by
            by_contra ht
            have hm : i ∈ sufIdx.filter (fun m ↦ η₂ m = true) :=
              Finset.mem_filter.mpr ⟨hisuf, (Bool.not_eq_false _).mp ht⟩
            rw [hsuf₂] at hm; simp at hm
          rw [hf1, hf2]
    · intro S hS
      obtain ⟨hsub, hcardS⟩ := Finset.mem_powersetCard.mp hS
      let η : FullUrnPath n :=
        fun i ↦ if i.val < 2 * n - 1 - k then decide (i ∈ S)
          else if i.val = 2 * n - 1 - k then true else false
      have hpre_filt : preIdx.filter (fun i ↦ η i = true) = S := by
        ext i; simp only [Finset.mem_filter, preIdx, Finset.mem_univ, true_and, η]
        constructor
        · rintro ⟨hi, hdec⟩; rw [ite_eq_left hi, decide_eq_true_eq] at hdec; exact hdec
        · intro hiS
          have hi : i.val < 2 * n - 1 - k := by simpa [preIdx] using hsub hiS
          exact ⟨hi, by rw [ite_eq_left hi, decide_eq_true_eq]; exact hiS⟩
      have hlast_η : η idxLast = true := by simp [η, idxLast]
      have hc3 : (sufIdx.filter (fun i ↦ η i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi; simp only [sufIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [η, show ¬(i.val < 2 * n - 1 - k) by omega, show ¬(i.val = 2 * n - 1 - k) by omega]
      have hbal_η : η ∈ balancedPaths n := by
        simp only [balancedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcount_split, hpre_filt, hcardS, hc3]
        simp [Finset.filter_singleton, hlast_η]; omega
      have hout_η :
          player1Wins n (truncToGamePath n η) ∧
            opponentWins n (truncToGamePath n η) = n - k :=
        (player1Wins_and_opponentWins_sub_iff hn hk1 hkn _).mpr
          ⟨by rw [← hpre_eq_wins, hpre_filt, hcardS],
            by simpa [truncToGamePath, idxLast] using hlast_η⟩
      exact ⟨η, Finset.mem_filter.mpr ⟨hbal_η, hout_η⟩, hpre_filt⟩
  rw [hbij, Finset.card_powersetCard, hcard_pre]

/-- In the anti-OK Corral model with $n \ge 1$ balls of
each type, for $1 \le k \le n$, the probability that Player 1 wins the match while Player 2 wins
$n - k$ rounds equals $\frac{n (2n - 1 - k)! n!}{(2n)! (n - k)!}$. -/
theorem antiOKCorralMeasure_real_player1Wins_and_opponentWins {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - k} =
      ((n : ℝ) * (Nat.factorial (2 * n - 1 - k) : ℝ) * (Nat.factorial n : ℝ)) /
        ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
  classical
  rw [antiOKCorralMeasure_real_apply]
  simp only [Set.mem_ofPred_eq]
  rw [card_balancedPaths_player1Wins_and_opponentWins hn hk1 hkn,
    choose_sub_one_div_choose_two_mul_eq_factorial hn hkn]

private theorem antiOKCorralMeasure_map_flipConfig (n : ℕ) :
    (antiOKCorralMeasure n).map flipConfig = antiOKCorralMeasure n := by
  have hcomm : flipConfig ∘ truncToGamePath n = truncToGamePath n ∘ flipConfig := by
    funext η i; simp [flipConfig_apply, truncToGamePath]
  have hmeas_trunc : Measurable (truncToGamePath n) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  rw [antiOKCorralMeasure_def, Measure.map_map measurable_flipConfig hmeas_trunc, hcomm,
    ← Measure.map_map hmeas_trunc measurable_flipConfig]
  congr 1
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_flipConfig hs, fullUrnMeasure, smul_apply, smul_apply,
    finset_sum_measure_apply, finset_sum_measure_apply]
  congr 1
  have hbal_flip : ∀ η : FullUrnPath n, flipConfig η ∈ balancedPaths n ↔ η ∈ balancedPaths n := by
    intro η
    simp only [balancedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpart :
        (Finset.univ.filter (fun i : Fin (2 * n) ↦ flipConfig η i = true)).card +
          (Finset.univ.filter (fun i : Fin (2 * n) ↦ η i = true)).card =
        (Finset.univ : Finset (Fin (2 * n))).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; cases η i <;> simp [flipConfig_apply]
      · rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [flipConfig_apply, h2] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  refine Finset.sum_bij (fun η _ ↦ flipConfig η)
    (fun η hη ↦ (hbal_flip η).mpr hη)
    (fun η₁ _ η₂ _ h ↦ by simpa using congrArg flipConfig h)
    (fun η hη ↦ ⟨flipConfig η, (hbal_flip η).mpr hη, by simp⟩)
    (fun η _ ↦ ?_)
  rw [Measure.dirac_apply' _ (measurable_flipConfig hs), Measure.dirac_apply' _ hs]
  rfl

/-- By symmetry of the balanced anti-OK Corral urn, for $n \ge 1$ and $1 \le k \le n$, the
probability that Player 2 wins while Player 1 wins $n - k$ rounds equals
$\frac{n (2n - 1 - k)! n!}{(2n)! (n - k)!}$. -/
theorem antiOKCorralMeasure_real_player2Wins_and_opponentWins {n k : ℕ} (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (antiOKCorralMeasure n).real {ω | player2Wins n ω ∧ opponentWins n ω = n - k} =
      ((n : ℝ) * (Nat.factorial (2 * n - 1 - k) : ℝ) * (Nat.factorial n : ℝ)) /
        ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
  have hstop_flip : ∀ ω : GamePath n, stoppingRound n (flipConfig ω) = stoppingRound n ω := by
    intro ω
    have hw1 : ∀ m, wins1Before (flipConfig ω) m = wins2Before ω m := fun m ↦ by
      simp [wins1Before_def, wins2Before_def, flipConfig_apply]
    have hw2 : ∀ m, wins2Before (flipConfig ω) m = wins1Before ω m := fun m ↦ by
      simp [wins1Before_def, wins2Before_def, flipConfig_apply]
    rcases lt_trichotomy (stoppingRound n (flipConfig ω)) (stoppingRound n ω) with hlt | heq | hgt
    · have hlt1 := wins1Before_lt_of_lt_stoppingRound hn ω hlt
      have hlt2 := wins2Before_lt_of_lt_stoppingRound hn ω hlt
      have hor := wins1Before_or_wins2Before_stoppingRound hn (flipConfig ω)
      rw [hw1, hw2] at hor; omega
    · exact heq
    · have hlt1 := wins1Before_lt_of_lt_stoppingRound hn (flipConfig ω) hgt
      have hlt2 := wins2Before_lt_of_lt_stoppingRound hn (flipConfig ω) hgt
      rw [hw1] at hlt1; rw [hw2] at hlt2
      rcases wins1Before_or_wins2Before_stoppingRound hn ω with h1 | h2 <;> omega
  have hp1_flip : ∀ ω : GamePath n, player1Wins n (flipConfig ω) ↔ player2Wins n ω := fun ω ↦ by
    simp [player1Wins_def, player2Wins_def, hstop_flip, wins1Before_def, wins2Before_def,
      flipConfig_apply]
  have hopp_flip : ∀ ω : GamePath n, opponentWins n (flipConfig ω) = opponentWins n ω := by
    intro ω; rw [opponentWins_def, opponentWins_def, hstop_flip]
    by_cases h1 : player1Wins n ω
    · have hnot1 : ¬ player1Wins n (flipConfig ω) := by
        rw [hp1_flip, player2Wins_iff_not_player1Wins hn ω, not_not]; exact h1
      rw [ite_eq_right hnot1, ite_eq_left h1]
      simp [wins1Before_def, wins2Before_def, flipConfig_apply]
    · have h1f : player1Wins n (flipConfig ω) :=
        (hp1_flip ω).mpr ((player2Wins_iff_not_player1Wins hn ω).mpr h1)
      rw [ite_eq_left h1f, ite_eq_right h1]
      simp [wins1Before_def, wins2Before_def, flipConfig_apply]
  have hpre :
      {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = n - k} =
        flipConfig ⁻¹' {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = n - k} := by
    ext ω; simp [hp1_flip, hopp_flip]
  have hmeas :
      MeasurableSet {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = n - k} :=
    (Set.to_countable _).measurableSet
  rw [hpre, ← map_measureReal_apply measurable_flipConfig hmeas,
    antiOKCorralMeasure_map_flipConfig,
    antiOKCorralMeasure_real_player1Wins_and_opponentWins hn hk1 hkn]

/-- Special case $k = 1$: for $n \ge 1$, the probability that Player 1 wins while Player 2 wins
$n - 1$ rounds equals $\frac{1}{2} \cdot \frac{n}{2n - 1}$. -/
theorem antiOKCorralMeasure_real_player1Wins_and_opponentWins_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - 1} =
      (1 / 2 : ℝ) * ((n : ℝ) / (2 * (n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [antiOKCorralMeasure_real_player1Wins_and_opponentWins hn le_rfl hn]
  have hfac_2n1 :
      (Nat.factorial (2 * n - 1) : ℝ) =
        (2 * (n : ℝ) - 1) * (Nat.factorial (2 * n - 1 - 1) : ℝ) := by
    have h := factorial_eq_mul_sub_one_real (m := 2 * n - 1) (by omega)
    rw [Nat.cast_sub (by omega)] at h; push_cast at h; exact h
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hfac_n1_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_2n2_ne : (Nat.factorial (2 * n - 1 - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [factorial_eq_mul_sub_one_real hn, factorial_two_mul_eq hn, hfac_2n1]
  field_simp [hn_ne, h2n1_ne, hfac_n1_ne, hfac_2n2_ne]

/-- **Limit of the $k = 1$ special case**: as $n \to \infty$, the probability that Player 1 wins
by a single round ($W = n - 1$) converges to $1 / 4$. -/
theorem tendsto_antiOKCorralMeasure_real_player1Wins_sub_one :
    Tendsto
      (fun n ↦ (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - 1})
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) / (2 * (n : ℝ) - 1))) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 / 2))) := by
    refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun n : ℕ ↦ 2 - (1 : ℝ) / n) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div h1 two_ne_zero).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [Pi.div_apply, one_div]; field_simp [hn_ne, h2n1_ne]
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (antiOKCorralMeasure_real_player1Wins_and_opponentWins_sub_one hn).symm

private lemma factorial_eq_factorial_sub_mul_prod (a m : ℕ) (hma : m ≤ a) :
    (Nat.factorial a : ℝ) =
      (Nat.factorial (a - m) : ℝ) * ∏ i ∈ Finset.range m, ((a : ℝ) - (i : ℝ)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [ih (by omega), Finset.prod_range_succ, ← mul_assoc]
    have hnat : Nat.factorial (a - r) = Nat.factorial (a - (r + 1)) * (a - r) := by
      have hsub : a - r = (a - (r + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, Nat.mul_comm]
      congr 1; omega
    have hcast_ar : ((a - r : ℕ) : ℝ) = (a : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
    have hreal :
        (Nat.factorial (a - r) : ℝ) =
          (Nat.factorial (a - (r + 1)) : ℝ) * ((a - r : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast_ar] at hreal
    rw [hreal]; ring

private lemma factorial_ratio_eq_half_prod {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) * (Nat.factorial (2 * n - 1 - k) : ℝ) * (Nat.factorial n : ℝ)) /
        ((Nat.factorial (2 * n) : ℝ) * (Nat.factorial (n - k) : ℝ)) =
      (1 / 2 : ℝ) * ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) / (2 * (n : ℝ) - (i : ℝ) - 1) := by
  have hn_pos : 1 ≤ n := by omega
  have hnum := factorial_eq_factorial_sub_mul_prod n k hkn
  have hden := factorial_eq_factorial_sub_mul_prod (2 * n - 1) k (by omega)
  have hcast_den :
      (∏ i ∈ Finset.range k, (((2 * n - 1 : ℕ) : ℝ) - (i : ℝ))) =
        ∏ i ∈ Finset.range k, (2 * (n : ℝ) - (i : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (show 1 ≤ 2 * n by omega)]; push_cast; ring
  rw [hcast_den] at hden
  have hfac_nk_ne : (Nat.factorial (n - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_2nk_ne : (Nat.factorial (2 * n - 1 - k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hden_prod_ne : (∏ i ∈ Finset.range k, (2 * (n : ℝ) - (i : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hle : (i : ℝ) + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ 2 * n)
    linarith
  rw [hnum, factorial_two_mul_eq hn_pos, hden, Finset.prod_div_distrib]
  field_simp [hfac_nk_ne, hfac_2nk_ne, hn_ne, hden_prod_ne]

/-- Asymptotic Player 1 win probability at margin $k$: in the anti-OK Corral model, for every
fixed $k \ge 1$, as $n \to \infty$, the probability that Player 1 wins overall while Player 2 wins
$n - k$ rounds converges to $2^{-(k + 1)}$. -/
theorem tendsto_antiOKCorralMeasure_real_player1Wins {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n ↦ (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - k})
      atTop (𝓝 ((1 / 2 : ℝ) ^ (k + 1))) := by
  have hfactor :
      ∀ i ∈ Finset.range k,
        Tendsto (fun n : ℕ ↦ ((n : ℝ) - (i : ℝ)) / (2 * (n : ℝ) - (i : ℝ) - 1)) atTop
          (𝓝 (1 / 2 : ℝ)) := by
    intro i hi
    have hnum : Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have hden : Tendsto (fun n : ℕ ↦ 2 - ((i : ℝ) + 1) / n) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at hnum hden
    refine (hnum.div hden two_ne_zero).congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hden_ne : 2 * (n : ℝ) - (i : ℝ) - 1 ≠ 0 := by
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hle : (i : ℝ) + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ 2 * n)
      linarith
    simp only [Pi.div_apply]; field_simp [hn_ne, hden_ne]; ring
  have hprod_aux :
      ∀ s : Finset ℕ,
        (∀ i ∈ s, Tendsto (fun n : ℕ ↦ ((n : ℝ) - (i : ℝ)) / (2 * (n : ℝ) - (i : ℝ) - 1))
          atTop (𝓝 (1 / 2 : ℝ))) →
        Tendsto (fun n : ℕ ↦ ∏ i ∈ s, ((n : ℝ) - (i : ℝ)) / (2 * (n : ℝ) - (i : ℝ) - 1))
          atTop (𝓝 (∏ _i ∈ s, (1 / 2 : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      simpa [Finset.prod_insert ha] using
        (hs a (Finset.mem_insert_self a s)).mul
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  have hprod :
      Tendsto
        (fun n : ℕ ↦
          (1 / 2 : ℝ) * ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) / (2 * (n : ℝ) - (i : ℝ) - 1))
        atTop (𝓝 ((1 / 2 : ℝ) * ∏ _i ∈ Finset.range k, (1 / 2 : ℝ))) :=
    tendsto_const_nhds.mul (hprod_aux (Finset.range k) hfactor)
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [← pow_succ'] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [antiOKCorralMeasure_real_player1Wins_and_opponentWins (by omega) hk hn,
    factorial_ratio_eq_half_prod hk hn]

/-- Asymptotic Player 2 win probability at margin $k$: in the anti-OK Corral model, for every
fixed $k \ge 1$, as $n \to \infty$, the probability that Player 2 wins overall while Player 1 wins
$n - k$ rounds converges to $2^{-(k + 1)}$. -/
theorem tendsto_antiOKCorralMeasure_real_player2Wins {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n ↦ (antiOKCorralMeasure n).real {ω | player2Wins n ω ∧ opponentWins n ω = n - k})
      atTop (𝓝 ((1 / 2 : ℝ) ^ (k + 1))) := by
  refine (tendsto_antiOKCorralMeasure_real_player1Wins hk).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [antiOKCorralMeasure_real_player1Wins_and_opponentWins (by omega) hk hn,
    antiOKCorralMeasure_real_player2Wins_and_opponentWins (by omega) hk hn]

/-- Limiting net profit distribution in the anti-OK Corral model: for every $z : \mathbb{Z}$, as
$n \to \infty$, $\mathbb{P}(Z_n = z)$ converges to $\frac{1}{2} \cdot 2^{-|z|}$ if $z \ne 0$ and
$0$ if $z = 0$ (an equal mixture of two $\mathrm{Geometric}(1/2)$ laws on positive integers). -/
theorem tendsto_antiOKCorralMeasure_real_netProfit (z : ℤ) :
    Tendsto (fun n ↦ (antiOKCorralMeasure n).real {ω | netProfit n ω = z}) atTop
      (𝓝 (if z = 0 then 0 else (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ z.natAbs)) := by
  by_cases hz : z = 0
  · subst hz; simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hemp : {ω : GamePath n | netProfit n ω = 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hlt := opponentWins_lt hn ω
      rw [netProfit_def]; split_ifs <;> omega
    rw [hemp, measureReal_empty]
  · simp only [hz, ↓reduceIte]
    have hk : 1 ≤ z.natAbs := Int.natAbs_pos.mpr hz
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · rw [← show (1 / 2 : ℝ) ^ (z.natAbs + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ z.natAbs from
        pow_succ' _ _]
      refine (tendsto_antiOKCorralMeasure_real_player2Wins hk).congr' ?_
      filter_upwards [eventually_ge_atTop z.natAbs] with n hn
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hn1 : 1 ≤ n := by omega
      have hlt := opponentWins_lt hn1 ω
      have h1_iff_2 := player2Wins_iff_not_player1Wins hn1 ω
      have hz_eq : z = -(z.natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hz_neg.le; omega
      rw [netProfit_def]
      by_cases h1 : player1Wins n ω
      · rw [ite_eq_left h1]
        have hnot2 : ¬ player2Wins n ω := fun h2 ↦ (h1_iff_2.mp h2) h1
        simp only [hnot2, false_and, false_iff]; omega
      · have h2 : player2Wins n ω := h1_iff_2.mpr h1
        rw [ite_eq_right h1]; simp only [h2, true_and]; omega
    · rw [← show (1 / 2 : ℝ) ^ (z.natAbs + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ z.natAbs from
        pow_succ' _ _]
      refine (tendsto_antiOKCorralMeasure_real_player1Wins hk).congr' ?_
      filter_upwards [eventually_ge_atTop z.natAbs] with n hn
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hn1 : 1 ≤ n := by omega
      have hlt := opponentWins_lt hn1 ω
      have hz_eq : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz_pos.le).symm
      rw [netProfit_def]
      by_cases h1 : player1Wins n ω
      · rw [ite_eq_left h1]; simp only [h1, true_and]; omega
      · rw [ite_eq_right h1]; simp only [h1, false_and, false_iff]; omega

/-- Non-vacuity witness for the anti-OK Corral urn model at $n = 2, k = 1$, where
`antiOKCorralMeasure 2` is a genuine probability measure and the exact probability that Player 1
wins while Player 2 wins $n - k = 1$ round equals $1 / 3 \in (0, 1)$. -/
theorem exists_nondegenerate_antiOKCorral_witness :
    ∃ (n k : ℕ),
      2 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
        IsProbabilityMeasure (antiOKCorralMeasure n) ∧
        (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - k} = 1 / 3 ∧
        0 < (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - k} ∧
        (antiOKCorralMeasure n).real {ω | player1Wins n ω ∧ opponentWins n ω = n - k} < 1 := by
  have hprob :
      (antiOKCorralMeasure 2).real {ω | player1Wins 2 ω ∧ opponentWins 2 ω = 2 - 1} = 1 / 3 := by
    rw [antiOKCorralMeasure_real_player1Wins_and_opponentWins (by omega) le_rfl (by omega)]
    norm_num [Nat.factorial]
  exact ⟨2, 1, le_rfl, le_rfl, by omega, instIsProbabilityMeasureAntiOKCorralMeasure 2,
    hprob, by linarith, by linarith⟩

end AntiOKCorralModel

end Papers.arxiv_2506_08782
