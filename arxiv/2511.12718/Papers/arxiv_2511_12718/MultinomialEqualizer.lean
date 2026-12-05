module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Multinomial Leave-One-Out Equalizer Property

Formalization of the featureless multinomial leave-one-out log-loss reduction, the empirical
number of appearances graph, compactness attainment of the minimax learner, and the equalizer
theorem (`arXiv:2511.12718v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.countLearnerToLoo`,
  `Papers.arxiv_2511_12718.looRegret_countLearnerToLoo`,
  `Papers.arxiv_2511_12718.worstCaseLooRegret_countLearnerToLoo`,
  `Papers.arxiv_2511_12718.minimaxLooRegret_multinomialClass`,
  `Papers.arxiv_2511_12718.coe_multinomialMinimaxRegretReal`: reduction of sequence-based
  leave-one-out regret and minimax regret to empirical-count form via KL non-negativity and
  permutation symmetrization.
- `Papers.arxiv_2511_12718.AreKLConnected`,
  `Papers.arxiv_2511_12718.empiricalCountGraph`,
  `Papers.arxiv_2511_12718.empiricalCountGraph_connected`,
  `Papers.arxiv_2511_12718.empiricalCountGraph_three_five`: $(k, l)$-connectivity and graph
  connectedness of empirical count vectors, together with the $m = 3, N = 5$ instance on $21$
  vertices.
- `Papers.arxiv_2511_12718.exists_minimax_multinomialCountLearner`,
  `Papers.arxiv_2511_12718.multinomial_minimax_is_equalizer`,
  `Papers.arxiv_2511_12718.multinomialLooRegret_eq_minimax_of_optimal`: existence of a minimax
  count learner and the equalizer property of every minimax-optimal multinomial learner.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/Multinomial.tex`: `countLearnerToLoo`, `looRegret_countLearnerToLoo`,
  `worstCaseLooRegret_countLearnerToLoo`, `minimaxLooRegret_multinomialClass`,
  `exists_minimax_multinomialCountLearner`, `multinomial_minimax_is_equalizer`.
- `appendix_sections/multinomial.tex`:
  `AreKLConnected`, `empiricalCountGraph`, `empiricalCountGraph_connected`,
  `empiricalCountGraph_three_five`, `exists_strictly_smaller_worstRegret_of_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Convexity Finset Filter Real Set SimpleGraph
open scoped BigOperators Topology

/-! ### 1. Sequence-to-Count Bridge and Minimax Symmetrization -/

/-- Leave-one-out learner induced by a count-based multinomial probability assignment evaluated on
the empirical symbol counts of the $N - 1$ training outcomes. -/
def countLearnerToLoo {m N : ℕ} (q : MultinomialCountLearner m N) :
    LooLearner N Unit (Fin m) :=
  fun _ w ↦ q (empiricalCounts (fun i ↦ (w i).2))

theorem countLearnerToLoo_def {m N : ℕ} (q : MultinomialCountLearner m N) :
    countLearnerToLoo q = fun _ w ↦ q (empiricalCounts (fun i ↦ (w i).2)) := by rfl

@[simp]
theorem countLearnerToLoo_apply {m N : ℕ} (q : MultinomialCountLearner m N) (u : Unit)
    (w : Fin (N - 1) → Unit × Fin m) :
    countLearnerToLoo q u w = q (empiricalCounts (fun i ↦ (w i).2)) := by rfl

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.toEReal (∑ i ∈ s, f i) = ∑ i ∈ s, Real.toEReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma hypLooRegret_eq_toEReal {N : ℕ} {X Y : Type*} (hN : N ≠ 0)
    (x : Fin N → X) (y : Fin N → Y) (θ : CondHypothesis X Y) (q : LooLearner N X Y)
    (hθ : ∀ t : Fin N, 0 < (θ (x t)).weights (y t))
    (hq : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    hypLooRegret x y θ q = Real.toEReal ((N : ℝ)⁻¹ * ∑ t : Fin N,
      Real.log ((θ (x t)).weights (y t) /
        (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) := by
  rw [hypLooRegret_eq_coe_of_pos hN x y θ q hθ hq, EReal.coe_mul]

private def countRegretReal {m N : ℕ} (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N) : ℝ :=
  ∑ j : Fin m, if hj : 1 ≤ v.1 j then
    ((v.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j)
  else 0

private lemma multinomialLooRegret_eq_toEReal {m N : ℕ} (hN : N ≠ 0) (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N)
    (hq : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j) :
    multinomialLooRegret v q = Real.toEReal (countRegretReal v q) := by
  rw [multinomialLooRegret_eq_coe hN v q hq, countRegretReal, ereal_coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [EReal.coe_mul, EReal.coe_div, EReal.coe_natCast, EReal.coe_natCast]
  · rfl

private lemma empiricalCounts_apply_sum {m N : ℕ} (y : Fin N → Fin m) (j : Fin m) :
    (empiricalCounts y).1 j = ∑ t : Fin N, if y t = j then 1 else 0 := by
  rw [empiricalCounts_apply, Finset.card_filter]

/-- Every symbol appearing in $y : \mathrm{Fin}\,N \to \mathrm{Fin}\,m$ has empirical count at
least $1$. -/
theorem one_le_empiricalCounts_at {m N : ℕ} (y : Fin N → Fin m) (t : Fin N) :
    1 ≤ (empiricalCounts y).1 (y t) := by
  rw [empiricalCounts_apply]; exact Finset.card_pos.mpr ⟨t, by simp⟩

private lemma leaveOneOut_succ_eq_succAbove {α : Type*} {n : ℕ} (z : Fin (n + 1) → α)
    (t : Fin (n + 1)) (i : Fin n) :
    leaveOneOut z t i = z (t.succAbove i) := by
  rw [leaveOneOut_apply]; congr 1; ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

/-- Removing the $t$-th outcome from $y : \mathrm{Fin}\,N \to \mathrm{Fin}\,m$ decrements the
empirical count of $y_t$ by $1$ and preserves all other symbol counts. -/
theorem empiricalCounts_leaveOneOut {m N : ℕ} (y : Fin N → Fin m) (t : Fin N) :
    empiricalCounts (leaveOneOut y t) =
      subUnitCount (empiricalCounts y) (y t) (one_le_empiricalCounts_at y t) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt t.2)).symm⟩
  ext j
  rw [subUnitCount_apply, empiricalCounts_apply_sum, empiricalCounts_apply_sum]
  have hsplit := Fin.sum_univ_succAbove (fun s : Fin (n + 1) ↦ if y s = j then 1 else 0) t
  have hloo : (∑ i : Fin n, if leaveOneOut y t i = j then 1 else 0) =
      ∑ i : Fin n, if y (t.succAbove i) = j then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [leaveOneOut_succ_eq_succAbove]
  change (∑ i : Fin n, if leaveOneOut y t i = j then 1 else 0) = _
  rw [hloo]
  by_cases hj : j = y t
  · subst hj; simp only [↓reduceIte] at hsplit ⊢; omega
  · have hne : y t ≠ j := Ne.symm hj
    simp only [hj, hne, ↓reduceIte, zero_add] at hsplit ⊢; exact hsplit.symm

private lemma empiricalCounts_cons {m n : ℕ} (j₀ : Fin m) (u : Fin n → Fin m) (j : Fin m) :
    (empiricalCounts (Fin.cons j₀ u)).1 j =
      (if j₀ = j then 1 else 0) + (empiricalCounts u).1 j := by
  rw [empiricalCounts_apply_sum, Fin.sum_univ_succ, empiricalCounts_apply_sum]; simp

/-- Every empirical count vector of length $N$ arises as `empiricalCounts y` whenever $N = 0$ or
$1 \le m$. -/
theorem empiricalCounts_surjective_of_zero_or_pos {m N : ℕ} (h : N = 0 ∨ 1 ≤ m) :
    Function.Surjective (empiricalCounts (m := m) (N := N)) := by
  induction N with
  | zero =>
    intro v; refine ⟨Fin.elim0, ?_⟩; ext j
    have hv0 : v.1 j = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans v.2.le)
    simp [hv0]
  | succ n ih =>
    intro v
    have hex : ∃ j₀ : Fin m, 1 ≤ v.1 j₀ := by
      by_contra! hall
      have h0 : ∀ j : Fin m, v.1 j = 0 := fun j ↦ Nat.lt_one_iff.mp (hall j)
      have hsum := v.2; simp [h0] at hsum
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨u, hu⟩ := ih (Or.inr (Nat.one_le_of_lt j₀.2)) (subUnitCount v j₀ hj₀)
    refine ⟨Fin.cons j₀ u, ?_⟩; ext j
    rw [empiricalCounts_cons, hu, subUnitCount_apply]
    by_cases hjj : j = j₀
    · subst hjj; simp only [↓reduceIte]; omega
    · simp [hjj, Ne.symm hjj]

/-- Every empirical count vector of length $N$ over a nonempty alphabet `Fin m` ($1 \le m$) is
realized by some symbol sequence $y : \mathrm{Fin}\,N \to \mathrm{Fin}\,m$. -/
theorem empiricalCounts_surjective {m N : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (empiricalCounts (m := m) (N := N)) :=
  empiricalCounts_surjective_of_zero_or_pos (Or.inr hm)

private def empiricalSimplex {m N : ℕ} (hN : 1 ≤ N) (v : EmpiricalCountVec m N) :
    StdSimplex ℝ (Fin m) :=
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  mkStdSimplex (fun j ↦ (v.1 j : ℝ) / (N : ℝ)) (fun _ ↦ by positivity) (by
    rw [← Finset.sum_div]
    have hsum : (∑ j : Fin m, (v.1 j : ℝ)) = (N : ℝ) := by exact_mod_cast v.2
    rw [hsum, div_self hN_pos.ne'])

private lemma empiricalSimplex_weights_apply {m N : ℕ} (hN : 1 ≤ N) (v : EmpiricalCountVec m N)
    (j : Fin m) :
    (empiricalSimplex hN v).weights j = (v.1 j : ℝ) / (N : ℝ) :=
  mkStdSimplex_weights_apply _ _ _ j

private lemma empiricalSimplex_pos_at {m N : ℕ} (hN : 1 ≤ N) (y : Fin N → Fin m) (t : Fin N) :
    0 < (empiricalSimplex hN (empiricalCounts y)).weights (y t) := by
  rw [empiricalSimplex_weights_apply]
  have ht : (1 : ℝ) ≤ ((empiricalCounts y).1 (y t) : ℝ) := by
    exact_mod_cast one_le_empiricalCounts_at y t
  exact div_pos (by linarith) (Nat.cast_pos.mpr hN)

private lemma countLearnerToLoo_leaveOneOut {m N : ℕ} (q : MultinomialCountLearner m N)
    (y : Fin N → Fin m) (t : Fin N) :
    countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t) =
      q (subUnitCount (empiricalCounts y) (y t) (one_le_empiricalCounts_at y t)) := by
  have h2 : (fun i : Fin (N - 1) ↦ (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t i).2) =
      leaveOneOut y t := funext fun i ↦ by simp
  rw [countLearnerToLoo_apply, h2, empiricalCounts_leaveOneOut]

private lemma seq_sum_eq_countRegretReal {m N : ℕ} (hN : 1 ≤ N) (y : Fin N → Fin m)
    (q : MultinomialCountLearner m N) :
    (N : ℝ)⁻¹ * ∑ t : Fin N,
      Real.log ((empiricalSimplex hN (empiricalCounts y)).weights (y t) /
        (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) =
      countRegretReal (empiricalCounts y) q := by
  rw [countRegretReal, ← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
    (fun t _ ↦ Finset.mem_univ (y t)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hcongr : ∑ t ∈ Finset.univ with y t = j,
          Real.log ((empiricalSimplex hN (empiricalCounts y)).weights (y t) /
            (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) =
        ∑ _t ∈ Finset.univ with y _t = j,
          Real.log ((((empiricalCounts y).1 j : ℝ) / (N : ℝ)) /
            (q (subUnitCount (empiricalCounts y) j hj)).weights j) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hyt : y t = j := (Finset.mem_filter.mp ht).2
        rw [countLearnerToLoo_leaveOneOut]; subst hyt; rw [empiricalSimplex_weights_apply]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← empiricalCounts_apply y j]; ring
  · have hemp : ({t : Fin N | y t = j} : Finset (Fin N)) = ∅ := by
      rw [← Finset.card_eq_zero, ← empiricalCounts_apply y j]; exact Nat.eq_zero_of_not_pos hj
    simp [hemp]

/-- For a count-based multinomial learner lifted via `countLearnerToLoo`, sequence leave-one-out
regret over `multinomialClass m` equals `multinomialLooRegret (empiricalCounts y) q`. -/
theorem looRegret_countLearnerToLoo {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (y : Fin N → Fin m) (q : MultinomialCountLearner m N) :
    looRegret (fun _ : Fin N ↦ ()) y (multinomialClass m) (countLearnerToLoo q) =
      multinomialLooRegret (empiricalCounts y) q := by
  have _ := hm
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set v := empiricalCounts y
  set θStar := empiricalSimplex hN v
  have hθStar_mem : (fun _ : Unit ↦ θStar) ∈ multinomialClass m :=
    mem_multinomialClass_iff.mpr ⟨θStar, rfl⟩
  have hθStar_pos : ∀ t : Fin N, 0 < θStar.weights (y t) := empiricalSimplex_pos_at hN y
  by_cases hq0 : ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q (subUnitCount v j hj)).weights j = 0
  · rw [multinomialLooRegret_eq_top hN0 v q hq0]
    obtain ⟨j, hj, hqj0⟩ := hq0
    have hcard : 0 < #{t : Fin N | y t = j} := by rwa [← empiricalCounts_apply y j]
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hcard
    have hyt₀ : y t₀ = j := (Finset.mem_filter.mp ht₀).2
    have hqt0 : (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t₀)).weights
        (y t₀) = 0 := by rw [countLearnerToLoo_leaveOneOut]; subst hyt₀; exact hqj0
    have htop := hypLooRegret_eq_top_of_q_zero hN0 (fun _ : Fin N ↦ ()) y (fun _ ↦ θStar)
      (countLearnerToLoo q) hθStar_pos ⟨t₀, hqt0⟩
    rw [looRegret_def, eq_top_iff, ← htop]
    exact le_sSup ⟨fun _ ↦ θStar, hθStar_mem, rfl⟩
  · push Not at hq0
    have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j :=
      fun j hj ↦ lt_of_le_of_ne ((q (subUnitCount v j hj)).weights_nonneg j) (hq0 j hj).symm
    have hq_seq_pos : ∀ t : Fin N, 0 <
        (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t) :=
      fun t ↦ by
        rw [countLearnerToLoo_leaveOneOut]
        exact hq_pos (y t) (one_le_empiricalCounts_at y t)
    rw [multinomialLooRegret_eq_toEReal hN0 v q hq_pos, looRegret_def]
    have hStar_eq := seq_sum_eq_countRegretReal hN y q
    have hAttain : hypLooRegret (fun _ : Fin N ↦ ()) y (fun _ ↦ θStar) (countLearnerToLoo q) =
        Real.toEReal (countRegretReal v q) := by
      rw [hypLooRegret_eq_toEReal hN0 _ y (fun _ ↦ θStar) (countLearnerToLoo q)
        hθStar_pos hq_seq_pos, hStar_eq]
    refine le_antisymm (sSup_le ?_) (hAttain ▸ le_sSup ⟨fun _ ↦ θStar, hθStar_mem, rfl⟩)
    rintro _ ⟨h, hh, rfl⟩; dsimp only
    obtain ⟨θ, rfl⟩ := mem_multinomialClass_iff.mp hh
    by_cases hθ0 : ∃ t : Fin N, θ.weights (y t) = 0
    · rw [hypLooRegret_eq_bot_of_zero hN0 _ y (fun _ ↦ θ) (countLearnerToLoo q) hθ0]
      exact bot_le
    · push Not at hθ0
      have hθ_pos : ∀ t : Fin N, 0 < θ.weights (y t) := fun t ↦
        lt_of_le_of_ne (θ.weights_nonneg (y t)) (hθ0 t).symm
      rw [hypLooRegret_eq_toEReal hN0 _ y (fun _ ↦ θ) (countLearnerToLoo q) hθ_pos hq_seq_pos,
        EReal.coe_le_coe_iff, ← hStar_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      rw [← sub_nonpos, ← Finset.sum_sub_distrib]
      have hkl : ∀ t : Fin N,
          Real.log (θ.weights (y t) /
            (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) -
          Real.log (θStar.weights (y t) /
            (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) ≤
          θ.weights (y t) / θStar.weights (y t) - 1 := fun t ↦ by
        have hw := hq_seq_pos t
        have hlog : Real.log (θ.weights (y t) /
              (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) -
            Real.log (θStar.weights (y t) /
              (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) =
            Real.log (θ.weights (y t) / θStar.weights (y t)) := by
          rw [Real.log_div (hθ_pos t).ne' hw.ne', Real.log_div (hθStar_pos t).ne' hw.ne',
            Real.log_div (hθ_pos t).ne' (hθStar_pos t).ne']; ring
        rw [hlog]; exact Real.log_le_sub_one_of_pos (div_pos (hθ_pos t) (hθStar_pos t))
      refine (Finset.sum_le_sum fun t _ ↦ hkl t).trans ?_
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
        (fun t _ ↦ Finset.mem_univ (y t))]
      have hfib : ∀ j : Fin m,
          (∑ t ∈ Finset.univ with y t = j, θ.weights (y t) / θStar.weights (y t)) ≤
            (N : ℝ) * θ.weights j := fun j ↦ by
        by_cases hj : 1 ≤ v.1 j
        · have hcongr : (∑ t ∈ Finset.univ with y t = j, θ.weights (y t) / θStar.weights (y t)) =
              ∑ _t ∈ Finset.univ with y _t = j, θ.weights j / ((v.1 j : ℝ) / (N : ℝ)) :=
            Finset.sum_congr rfl fun t ht ↦ by
              have hyt : y t = j := (Finset.mem_filter.mp ht).2
              subst hyt; rw [empiricalSimplex_weights_apply]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← empiricalCounts_apply y j]
          change (v.1 j : ℝ) * (θ.weights j / ((v.1 j : ℝ) / (N : ℝ))) ≤ (N : ℝ) * θ.weights j
          have hvj_ne : (v.1 j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
          have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
          exact le_of_eq (by field_simp [hvj_ne, hN_ne])
        · have hemp : ({t : Fin N | y t = j} : Finset (Fin N)) = ∅ := by
            rw [← Finset.card_eq_zero, ← empiricalCounts_apply y j]
            exact Nat.eq_zero_of_not_pos hj
          rw [hemp, Finset.sum_empty]; exact mul_nonneg hN_pos.le (θ.weights_nonneg j)
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦ hfib j
      rw [← Finset.mul_sum, θ.total_of_fintype, mul_one] at hsum_le; linarith

/-- Worst-case sequence leave-one-out regret of `countLearnerToLoo q` over `multinomialClass m`
equals `multinomialWorstRegret m N q`. -/
theorem worstCaseLooRegret_countLearnerToLoo {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (q : MultinomialCountLearner m N) :
    worstCaseLooRegret (fun _ : Fin N ↦ ()) (multinomialClass m) (countLearnerToLoo q) =
      multinomialWorstRegret m N q := by
  rw [worstCaseLooRegret_def, multinomialWorstRegret_def]
  simp_rw [looRegret_countLearnerToLoo hm hN]
  exact (empiricalCounts_surjective hm).iSup_comp (fun v ↦ multinomialLooRegret v q)

private def avgStdSimplex {ι Y : Type*} [Fintype ι] [Nonempty ι] [Fintype Y]
    (f : ι → StdSimplex ℝ Y) : StdSimplex ℝ Y :=
  mkStdSimplex (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i).weights y)
    (fun y ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (f i).weights_nonneg y))
    (by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp [StdSimplex.total_of_fintype, hcard.ne'])

private lemma avgStdSimplex_weights_apply {ι Y : Type*} [Fintype ι] [Nonempty ι] [Fintype Y]
    (f : ι → StdSimplex ℝ Y) (y : Y) :
    (avgStdSimplex f).weights y = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i).weights y :=
  mkStdSimplex_weights_apply _ _ _ y

private lemma empiricalCounts_comp_perm {m K : ℕ} (u : Fin K → Fin m) (τ : Equiv.Perm (Fin K)) :
    empiricalCounts (u ∘ τ) = empiricalCounts u := by
  ext j; rw [empiricalCounts_apply_sum, empiricalCounts_apply_sum]
  exact Equiv.sum_comp τ (fun i ↦ if u i = j then 1 else 0)

private lemma exists_perm_of_empiricalCounts_eq {m K : ℕ} {u₁ u₂ : Fin K → Fin m}
    (h : empiricalCounts u₁ = empiricalCounts u₂) :
    ∃ τ : Equiv.Perm (Fin K), u₁ ∘ τ = u₂ := by
  induction K with
  | zero => exact ⟨1, funext fun x ↦ Fin.elim0 x⟩
  | succ k ih =>
    have hcard : #{i : Fin (k + 1) | u₁ i = u₂ 0} = #{i : Fin (k + 1) | u₂ i = u₂ 0} := by
      simpa only [empiricalCounts_apply] using congrArg (fun v ↦ v.1 (u₂ 0)) h
    have hpos : 0 < #{i : Fin (k + 1) | u₁ i = u₂ 0} := by
      rw [hcard]; exact Finset.card_pos.mpr ⟨0, by simp⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hi₀_eq : u₁ i₀ = u₂ 0 := (Finset.mem_filter.mp hi₀).2
    let u₁' : Fin (k + 1) → Fin m := u₁ ∘ Equiv.swap 0 i₀
    have hu₁'0 : u₁' 0 = u₂ 0 := by simp [u₁', hi₀_eq]
    have hcounts' : empiricalCounts u₁' = empiricalCounts u₂ := by
      rw [empiricalCounts_comp_perm, h]
    have htail : empiricalCounts (u₁' ∘ Fin.succ) = empiricalCounts (u₂ ∘ Fin.succ) := by
      ext j
      have hj := congrArg (fun v ↦ v.1 j) hcounts'
      rw [empiricalCounts_apply_sum, Fin.sum_univ_succ,
        empiricalCounts_apply_sum, Fin.sum_univ_succ] at hj
      rw [empiricalCounts_apply_sum, empiricalCounts_apply_sum]
      simp only [Function.comp_apply, hu₁'0] at hj ⊢; omega
    obtain ⟨τ', hτ'⟩ := ih htail
    refine ⟨Equiv.swap 0 i₀ * Equiv.Perm.decomposeFin.symm (0, τ'), funext fun x ↦ ?_⟩
    refine Fin.cases (by simp [Equiv.Perm.decomposeFin_symm_apply_zero, hi₀_eq]) (fun i ↦ ?_) x
    simpa [u₁', Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun hτ' i

private lemma log_div_avg_le_avg_log_div {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ}
    (hp : 0 < p) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log (p / ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i)) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (p / a i) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set bar := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i
  have hbar : 0 < bar :=
    mul_pos (inv_pos.mpr hcard) (Finset.sum_pos (fun i _ ↦ ha i) univ_nonempty)
  have hdiff : ∑ i : ι, (Real.log (p / bar) - Real.log (p / a i)) ≤ 0 := by
    have hterm : ∀ i : ι, Real.log (p / bar) - Real.log (p / a i) ≤ a i / bar - 1 := fun i ↦ by
      have hlog : Real.log (p / bar) - Real.log (p / a i) = Real.log (a i / bar) := by
        rw [Real.log_div hp.ne' hbar.ne', Real.log_div hp.ne' (ha i).ne',
          Real.log_div (ha i).ne' hbar.ne']; ring
      rw [hlog]; exact Real.log_le_sub_one_of_pos (div_pos (ha i) hbar)
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum : ∑ i : ι, a i = (Fintype.card ι : ℝ) * bar := by
      dsimp only [bar]; rw [mul_inv_cancel_left₀ hcard.ne']
    rw [hsum, mul_div_cancel_right₀ _ hbar.ne', sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_nonpos] at hdiff
  calc
    Real.log (p / bar) =
        (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * Real.log (p / bar)) := by
      rw [inv_mul_cancel_left₀ hcard.ne']
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (p / a i) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hcard.le)

private lemma perm_sum_leaveOneOut_eq {m n : ℕ} (y : Fin (n + 2) → Fin m)
    (F : Fin m → (Fin (n + 1) → Unit × Fin m) → ℝ) (t : Fin (n + 2)) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
      F (y (σ t)) (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)) =
    ∑ s : Fin (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
      F (y s) (fun i ↦ ((), leaveOneOut y s (τ i))) := by
  let πt : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin'Symm t 1
  let φt : Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
    Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight πt.symm)
  rw [← Equiv.sum_comp φt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hπ0 : πt.symm t = 0 := by simp [πt]
  have hσt : φt (s, τ) t = s := by
    change (Equiv.Perm.decomposeFin'Symm s τ * πt.symm) t = s
    simp [Equiv.Perm.mul_apply, hπ0, Equiv.Perm.decomposeFin'Symm_zero]
  have hloo_eq : leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ φt (s, τ))) t =
      fun i ↦ ((), leaveOneOut y s (τ i)) := funext fun i ↦ by
    rw [leaveOneOut_succ_eq_succAbove, pairedSeq_apply, leaveOneOut_succ_eq_succAbove]
    simp only [Function.comp_apply]
    have hπsucc : πt.symm (t.succAbove i) = i.succ := by
      simpa [πt] using Equiv.Perm.decomposeFin'Symm_symm_succAbove t 1 i
    change ((), y ((Equiv.Perm.decomposeFin'Symm s τ * πt.symm) (t.succAbove i))) =
      ((), y (s.succAbove (τ i)))
    simp [Equiv.Perm.mul_apply, hπsucc, Equiv.Perm.decomposeFin'Symm_succ]
  change F (y (φt (s, τ) t)) (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ φt (s, τ))) t) = _
  rw [hσt, hloo_eq]

private lemma weights_pos_of_seq_worstRegret_ne_top {m k : ℕ} (hm : 1 ≤ m)
    {Q : LooLearner (k + 1) Unit (Fin m)}
    (hQtop : worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q ≠ ⊤)
    (u : Fin k → Fin m) (j : Fin m) :
    0 < (Q () (fun i ↦ ((), u i))).weights j := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra hle
  have h0 : (Q () (fun i ↦ ((), u i))).weights j = 0 :=
    le_antisymm (not_lt.mp hle) ((Q () (fun i ↦ ((), u i))).weights_nonneg j)
  let y₀ : Fin (k + 1) → Fin m := Fin.cons j u
  have hloo0 : leaveOneOut (pairedSeq (fun _ : Fin (k + 1) ↦ ()) y₀) 0 = fun i ↦ ((), u i) :=
    funext fun i ↦ by
      rw [leaveOneOut_succ_eq_succAbove, pairedSeq_apply, Fin.succAbove_zero]; simp [y₀]
  have hunif_pos : ∀ t : Fin (k + 1), 0 < (uniformSimplex (Fin m)).weights (y₀ t) :=
    fun _ ↦ by simp [Nat.cast_pos.mpr hm]
  have hq0 : (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y₀) 0)).weights (y₀ 0) = 0 := by
    rw [hloo0]; simpa [y₀] using h0
  have htop_hyp := hypLooRegret_eq_top_of_q_zero (Nat.succ_ne_zero k) (fun _ ↦ ()) y₀
    (fun _ ↦ uniformSimplex (Fin m)) Q hunif_pos ⟨0, hq0⟩
  have htop_loo : looRegret (fun _ : Fin (k + 1) ↦ ()) y₀ (multinomialClass m) Q = ⊤ := by
    rw [looRegret_def, eq_top_iff, ← htop_hyp]
    exact le_sSup ⟨fun _ ↦ uniformSimplex (Fin m),
      mem_multinomialClass_iff.mpr ⟨uniformSimplex (Fin m), rfl⟩, rfl⟩
  exact hQtop (eq_top_iff.mpr (htop_loo ▸ worstCaseLooRegret_def _ _ _ ▸
    le_iSup (fun y ↦ looRegret (fun _ : Fin (k + 1) ↦ ()) y (multinomialClass m) Q) y₀))

/-- Minimax leave-one-out regret over `multinomialClass m` coincides with the count-based
minimax regret `multinomialMinimaxRegret m N` via permutation symmetrization and convexity of
$-\log$. -/
theorem minimaxLooRegret_multinomialClass {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    minimaxLooRegret (fun _ : Fin N ↦ ()) (multinomialClass m) =
      multinomialMinimaxRegret m N := by
  apply le_antisymm
  · rw [minimaxLooRegret_def, multinomialMinimaxRegret_def]
    exact le_iInf fun q ↦ worstCaseLooRegret_countLearnerToLoo hm hN q ▸
      iInf_le _ (countLearnerToLoo q)
  · rw [minimaxLooRegret_def]
    refine le_iInf fun Q ↦ ?_
    by_cases hQtop : worstCaseLooRegret (fun _ : Fin N ↦ ()) (multinomialClass m) Q = ⊤
    · rw [hQtop]; exact le_top
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    have hQ_pos := weights_pos_of_seq_worstRegret_ne_top hm hQtop
    let avgQ : (Fin k → Fin m) → StdSimplex ℝ (Fin m) := fun u ↦
      avgStdSimplex (fun τ : Equiv.Perm (Fin k) ↦ Q () (fun i ↦ ((), u (τ i))))
    have havgQ_perm : ∀ {u₁ u₂ : Fin k → Fin m},
        empiricalCounts u₁ = empiricalCounts u₂ → avgQ u₁ = avgQ u₂ := fun {u₁ u₂} heq ↦ by
      obtain ⟨τ₀, rfl⟩ := exists_perm_of_empiricalCounts_eq heq
      ext j; rw [avgStdSimplex_weights_apply, avgStdSimplex_weights_apply]; congr 1
      exact (Equiv.sum_comp (Equiv.mulLeft τ₀)
        (fun τ : Equiv.Perm (Fin k) ↦ (Q () (fun i ↦ ((), u₁ (τ i)))).weights j)).symm
    let rep : EmpiricalCountVec m k → (Fin k → Fin m) := fun e ↦
      (empiricalCounts_surjective hm e).choose
    let qSym : MultinomialCountLearner m (k + 1) := fun e ↦ avgQ (rep e)
    have hqSym_eq : ∀ u : Fin k → Fin m, qSym (empiricalCounts u) = avgQ u := fun u ↦
      havgQ_perm (empiricalCounts_surjective hm (empiricalCounts u)).choose_spec
    have hqSym_pos : ∀ (e : EmpiricalCountVec m k) (j : Fin m), 0 < (qSym e).weights j :=
      fun e j ↦ by
        change 0 < (avgQ (rep e)).weights j; rw [avgStdSimplex_weights_apply]
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
          (Finset.sum_pos (fun τ _ ↦ hQ_pos (rep e ∘ τ) j) univ_nonempty)
    rw [multinomialMinimaxRegret_def]
    refine iInf_le_of_le qSym ?_
    rw [multinomialWorstRegret_def, iSup_le_iff]; intro v
    obtain ⟨y, rfl⟩ := empiricalCounts_surjective hm v
    set θStar := empiricalSimplex hN (empiricalCounts y)
    have hθStar_mem : (fun _ : Unit ↦ θStar) ∈ multinomialClass m :=
      mem_multinomialClass_iff.mpr ⟨θStar, rfl⟩
    have hσ_le : ∀ σ : Equiv.Perm (Fin (k + 1)),
        Real.toEReal (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (k + 1),
          Real.log (θStar.weights (y (σ t)) /
            (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)).weights (y (σ t)))) ≤
        worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q := fun σ ↦ by
      have hθ_pos : ∀ t : Fin (k + 1), 0 < θStar.weights (y (σ t)) := fun t ↦
        empiricalSimplex_pos_at hN y (σ t)
      have hQ_seq_pos : ∀ t : Fin (k + 1),
          0 < (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)).weights (y (σ t)) :=
        fun t ↦ by
          have hrew : leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t =
              fun i ↦ ((), leaveOneOut (y ∘ σ) t i) := funext fun i ↦ by simp
          rw [hrew]; exact hQ_pos (leaveOneOut (y ∘ σ) t) (y (σ t))
      have hhyp_eq := hypLooRegret_eq_toEReal hN0 (fun _ : Fin (k + 1) ↦ ()) (y ∘ σ)
        (fun _ ↦ θStar) Q hθ_pos hQ_seq_pos
      dsimp only [Function.comp_apply] at hhyp_eq
      rw [← hhyp_eq, worstCaseLooRegret_def]
      refine le_trans ?_ (le_iSup
        (fun y' ↦ looRegret (fun _ : Fin (k + 1) ↦ ()) y' (multinomialClass m) Q) (y ∘ σ))
      rw [looRegret_def]; exact le_sSup ⟨fun _ ↦ θStar, hθStar_mem, rfl⟩
    have hQbot : worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q ≠ ⊥ :=
      fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ hσ_le 1))
    set RQ : ℝ := (worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q).toReal
    have hRQ_coe :
        Real.toEReal RQ = worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q :=
      EReal.coe_toReal hQtop hQbot
    have hσ_real : ∀ σ : Equiv.Perm (Fin (k + 1)),
        (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (k + 1),
          Real.log (θStar.weights (y (σ t)) /
            (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)).weights (y (σ t)))) ≤ RQ :=
      fun σ ↦ EReal.coe_le_coe_iff.mp ((hσ_le σ).trans_eq hRQ_coe.symm)
    rw [← hRQ_coe, multinomialLooRegret_eq_toEReal hN0 (empiricalCounts y) qSym
      (fun j _ ↦ hqSym_pos _ j), EReal.coe_le_coe_iff, ← seq_sum_eq_countRegretReal hN y qSym]
    have hrew_avg : ∑ s : Fin (k + 1), Real.log (θStar.weights (y s) /
          (countLearnerToLoo qSym () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) s)).weights (y s)) =
        ∑ s : Fin (k + 1),
          Real.log (θStar.weights (y s) / (avgQ (leaveOneOut y s)).weights (y s)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [countLearnerToLoo_leaveOneOut, ← empiricalCounts_leaveOneOut, hqSym_eq]
    rw [hrew_avg]
    cases k with
    | zero =>
      have hcongr :
          ∑ s : Fin 1, Real.log (θStar.weights (y s) / (avgQ (leaveOneOut y s)).weights (y s)) =
          ∑ t : Fin 1, Real.log (θStar.weights (y ((1 : Equiv.Perm (Fin 1)) t)) /
            (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ (1 : Equiv.Perm (Fin 1)))) t)).weights
              (y ((1 : Equiv.Perm (Fin 1)) t))) := Finset.sum_congr rfl fun t _ ↦ by
        have havg1 : (avgQ (leaveOneOut y t)).weights (y t) =
            (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t) := by
          rw [avgStdSimplex_weights_apply]
          have hcard1 : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by simp
          rw [hcard1, Finset.univ_unique, Finset.sum_singleton]
          simp only [Nat.cast_one, inv_one, one_mul]
          exact congrArg (fun f ↦ (Q () f).weights (y t)) (funext fun i ↦ Fin.elim0 i)
        simpa using congrArg (fun w ↦ Real.log (θStar.weights (y t) / w)) havg1
      rw [hcongr]; exact hσ_real 1
    | succ n =>
      have hjensen : ∀ s : Fin (n + 2),
          Real.log (θStar.weights (y s) / (avgQ (leaveOneOut y s)).weights (y s)) ≤
            (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin (n + 1)),
                Real.log (θStar.weights (y s) /
                  (Q () (fun i ↦ ((), leaveOneOut y s (τ i)))).weights (y s)) := fun s ↦ by
        rw [avgStdSimplex_weights_apply]
        exact log_div_avg_le_avg_log_div (empiricalSimplex_pos_at hN y s)
          (fun τ ↦ hQ_pos (leaveOneOut y s ∘ τ) (y s))
      have hcard_perm : (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ) =
          ((n + 2 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) := by
        rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
          Nat.factorial_succ, Nat.cast_mul]
      have hcard_pos2 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hperm_t : ∀ t : Fin (n + 2),
          (∑ σ : Equiv.Perm (Fin (n + 2)),
            Real.log (θStar.weights (y (σ t)) /
              (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)).weights (y (σ t)))) =
          ∑ s : Fin (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
            Real.log (θStar.weights (y s) /
              (Q () (fun i ↦ ((), leaveOneOut y s (τ i)))).weights (y s)) := fun t ↦
        perm_sum_leaveOneOut_eq y (fun a w ↦ Real.log (θStar.weights a / (Q () w).weights a)) t
      calc
        ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n + 2),
            Real.log (θStar.weights (y s) / (avgQ (leaveOneOut y s)).weights (y s))
          ≤ ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n + 2),
              (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
                ∑ τ : Equiv.Perm (Fin (n + 1)), Real.log (θStar.weights (y s) /
                  (Q () (fun i ↦ ((), leaveOneOut y s (τ i)))).weights (y s)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hjensen s)
              (inv_nonneg.mpr hN_pos.le)
        _ = (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin (n + 2)), (((n + 2 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 2),
                Real.log (θStar.weights (y (σ t)) /
                  (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)).weights
                    (y (σ t)))) := by
            symm
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [hperm_t]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, hcard_perm, mul_inv]
            have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
            field_simp [hn2]
        _ ≤ (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ)⁻¹ *
              ∑ _σ : Equiv.Perm (Fin (n + 2)), RQ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_real σ)
              (inv_nonneg.mpr hcard_pos2.le)
        _ = RQ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              inv_mul_cancel_left₀ hcard_pos2.ne']

/-- Worst-case multinomial count regret is nonnegative whenever $1 \le m$ and $1 \le N$. -/
theorem multinomialWorstRegret_nonneg {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (q : MultinomialCountLearner m N) :
    (0 : EReal) ≤ multinomialWorstRegret m N q := by
  let j₀ : Fin m := ⟨0, hm⟩
  let v₀ : EmpiricalCountVec m N := ⟨fun j ↦ if j = j₀ then N else 0, by simp⟩
  rw [multinomialWorstRegret_def]
  refine le_trans ?_ (le_iSup (fun v ↦ multinomialLooRegret v q) v₀)
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hq0 : ∃ (j : Fin m) (hj : 1 ≤ v₀.1 j), (q (subUnitCount v₀ j hj)).weights j = 0
  · rw [multinomialLooRegret_eq_top hN0 v₀ q hq0]; exact le_top
  · push Not at hq0
    have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v₀.1 j), 0 < (q (subUnitCount v₀ j hj)).weights j :=
      fun j hj ↦ lt_of_le_of_ne ((q (subUnitCount v₀ j hj)).weights_nonneg j) (hq0 j hj).symm
    rw [multinomialLooRegret_eq_toEReal hN0 v₀ q hq_pos, EReal.coe_nonneg, countRegretReal]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hj
    · have hjj : j = j₀ := by by_contra hne; simp [v₀, hne] at hj
      subst hjj
      have hv0 : (v₀.1 j₀ : ℝ) / (N : ℝ) = 1 := by simp [v₀, div_self hN_pos.ne']
      rw [hv0, one_mul]
      exact Real.log_nonneg ((one_le_div (hq_pos j₀ hj)).mpr
        ((q (subUnitCount v₀ j₀ hj)).weights_apply_le_one j₀))
    · norm_num

/-- Minimax multinomial leave-one-out regret is nonnegative whenever $1 \le m$ and $1 \le N$. -/
theorem multinomialMinimaxRegret_nonneg {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (0 : EReal) ≤ multinomialMinimaxRegret m N := by
  rw [multinomialMinimaxRegret_def]; exact le_iInf fun q ↦ multinomialWorstRegret_nonneg hm hN q

/-- Minimax multinomial leave-one-out regret is bounded above by $\log m$ when $1 \le m$ and
$1 \le N$. -/
theorem multinomialMinimaxRegret_le_log {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    multinomialMinimaxRegret m N ≤ (Real.log (m : ℝ) : EReal) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← minimaxLooRegret_multinomialClass hm hN]
  simpa using minimaxLooRegret_le_log_card hN (fun _ : Fin N ↦ ()) (multinomialClass m)

/-- Real-valued minimax multinomial regret coerces back to `multinomialMinimaxRegret m N` in
`EReal` whenever $1 \le m$ and $1 \le N$. -/
theorem coe_multinomialMinimaxRegretReal {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (multinomialMinimaxRegretReal m N : EReal) = multinomialMinimaxRegret m N := by
  rw [multinomialMinimaxRegretReal_def]
  exact EReal.coe_toReal
    (ne_of_lt ((multinomialMinimaxRegret_le_log hm hN).trans_lt (EReal.coe_lt_top _)))
    (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (multinomialMinimaxRegret_nonneg hm hN)))

/-- Real-valued minimax multinomial leave-one-out regret is nonnegative when $1 \le m$ and
$1 \le N$. -/
theorem multinomialMinimaxRegretReal_nonneg {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    0 ≤ multinomialMinimaxRegretReal m N := by
  rw [← EReal.coe_nonneg, coe_multinomialMinimaxRegretReal hm hN]
  exact multinomialMinimaxRegret_nonneg hm hN

/-- Real-valued minimax multinomial leave-one-out regret is at most $\log m$ when $1 \le m$ and
$1 \le N$. -/
theorem multinomialMinimaxRegretReal_le_log {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    multinomialMinimaxRegretReal m N ≤ Real.log (m : ℝ) := by
  rw [← EReal.coe_le_coe_iff, coe_multinomialMinimaxRegretReal hm hN]
  exact multinomialMinimaxRegret_le_log hm hN

/-! ### 2. Empirical Number of Appearances Graph -/

/-- Scoped finite-type instance on `EmpiricalCountVec m N` induced by bounding each symbol count
by $N$. -/
scoped instance instFintypeEmpiricalCountVec (m N : ℕ) : Fintype (EmpiricalCountVec m N) :=
  Fintype.ofEquiv {w : Fin m → Fin (N + 1) // ∑ j : Fin m, (w j).1 = N}
    { toFun := fun w ↦ ⟨fun j ↦ (w.1 j).1, w.2⟩
      invFun := fun v ↦ ⟨fun j ↦ ⟨v.1 j, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans v.2.le)⟩, v.2⟩
      left_inv := fun w ↦ by ext j; rfl
      right_inv := fun _ ↦ rfl }

/-- Two empirical count vectors $\vec{v}, \vec{v}'$ of length $N$ are $(k, l)$-connected if
$k \ne l$, $\vec{v}(k) \ge 1$, $\vec{v}'(l) \ge 1$, and removing one count of $k$ from $\vec{v}$
yields the same $(N - 1)$-sample training count vector as removing one count of $l$ from
$\vec{v}'$. -/
def AreKLConnected {m N : ℕ} (v v' : EmpiricalCountVec m N) (k l : Fin m) : Prop :=
  k ≠ l ∧ ∃ (hk : 1 ≤ v.1 k) (hl : 1 ≤ v'.1 l), subUnitCount v k hk = subUnitCount v' l hl

@[simp]
theorem areKLConnected_iff {m N : ℕ} {v v' : EmpiricalCountVec m N} {k l : Fin m} :
    AreKLConnected v v' k l ↔
      k ≠ l ∧ ∃ (hk : 1 ≤ v.1 k) (hl : 1 ≤ v'.1 l), subUnitCount v k hk = subUnitCount v' l hl :=
  Iff.rfl

/-- Symmetry of $(k, l)$-connectivity under swapping $(v, k)$ and $(v', l)$. -/
theorem areKLConnected_symm {m N : ℕ} {v v' : EmpiricalCountVec m N} {k l : Fin m}
    (h : AreKLConnected v v' k l) : AreKLConnected v' v l k := by
  rcases h with ⟨hne, hk, hl, heq⟩; exact ⟨hne.symm, hl, hk, heq.symm⟩

/-- Equivalence between $(k, l)$-connectivity and the signed count-difference relation
$\vec{v} - \vec{v}' = \hat{i}_k - \hat{i}_l$. -/
theorem areKLConnected_iff_sub_eq {m N : ℕ} {v v' : EmpiricalCountVec m N} {k l : Fin m} :
    AreKLConnected v v' k l ↔
      k ≠ l ∧ ∀ j : Fin m,
        (v.1 j : ℤ) - (v'.1 j : ℤ) = (if j = k then 1 else 0) - (if j = l then 1 else 0) := by
  constructor
  · rintro ⟨hne, hk, hl, heq⟩
    refine ⟨hne, fun j ↦ ?_⟩
    have hj := congrArg (fun e ↦ e.1 j) heq
    simp only [subUnitCount_apply] at hj
    by_cases hjk : j = k
    · subst hjk; simp only [hne, ↓reduceIte] at hj ⊢; omega
    · by_cases hjl : j = l
      · subst hjl; simp only [hjk, ↓reduceIte] at hj ⊢; omega
      · simp only [hjk, hjl, ↓reduceIte] at hj ⊢; omega
  · rintro ⟨hne, hdiff⟩
    have hk : 1 ≤ v.1 k := by have := hdiff k; simp only [hne, ↓reduceIte] at this; omega
    have hl : 1 ≤ v'.1 l := by have := hdiff l; simp only [hne.symm, ↓reduceIte] at this; omega
    refine ⟨hne, hk, hl, Subtype.ext (funext fun j ↦ ?_)⟩
    have hj := hdiff j
    simp only [subUnitCount_apply]
    by_cases hjk : j = k
    · subst hjk; simp only [hne, ↓reduceIte] at hj ⊢; omega
    · by_cases hjl : j = l
      · subst hjl; simp only [hjk, ↓reduceIte] at hj ⊢; omega
      · simp only [hjk, hjl, ↓reduceIte] at hj ⊢; omega

/-- No empirical count vector is $(k, l)$-connected to itself. -/
theorem not_areKLConnected_self {m N : ℕ} (v : EmpiricalCountVec m N) (k l : Fin m) :
    ¬ AreKLConnected v v k l := by
  rw [areKLConnected_iff_sub_eq]; rintro ⟨hne, hdiff⟩
  have := hdiff k; simp [hne] at this

/-- Empirical-appearances graph whose vertices are `EmpiricalCountVec m N` and whose edges join
pairs that are $(k, l)$-connected for some $k, l \in \mathrm{Fin}\,m$. -/
def empiricalCountGraph (m N : ℕ) : SimpleGraph (EmpiricalCountVec m N) where
  Adj u v := ∃ k l : Fin m, AreKLConnected u v k l
  symm := ⟨fun _ _ ⟨k, l, h⟩ ↦ ⟨l, k, areKLConnected_symm h⟩⟩
  loopless := ⟨fun u ⟨k, l, h⟩ ↦ not_areKLConnected_self u k l h⟩

@[simp]
theorem empiricalCountGraph_adj {m N : ℕ} {u v : EmpiricalCountVec m N} :
    (empiricalCountGraph m N).Adj u v ↔ ∃ k l : Fin m, AreKLConnected u v k l := Iff.rfl

private lemma reachable_of_posCountDiff {m N : ℕ} :
    ∀ (d : ℕ) (u v : EmpiricalCountVec m N),
      (∑ j : Fin m, (u.1 j - v.1 j)) = d → (empiricalCountGraph m N).Reachable u v
  | 0, u, v, hd => by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), u.1 j ≤ v.1 j := fun j _ ↦ by
      have hj := Finset.sum_eq_zero_iff.mp hd j (Finset.mem_univ j); omega
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (u.2.trans v.2.symm)
    exact Subtype.ext (funext fun j ↦ heq j (Finset.mem_univ j)) ▸ Reachable.refl u
  | d + 1, u, v, hd => by
    have hex_k : ∃ k : Fin m, v.1 k < u.1 k := by
      by_contra! hall
      have h0 := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ Nat.sub_eq_zero_of_le (hall j)
      omega
    obtain ⟨k, hk_lt⟩ := hex_k
    have hex_l : ∃ l : Fin m, u.1 l < v.1 l := by
      by_contra! hall
      have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hall j)).mp (v.2.trans u.2.symm)
      exact (ne_of_lt hk_lt) (heq k (Finset.mem_univ k))
    obtain ⟨l, hl_lt⟩ := hex_l
    have hne : k ≠ l := fun h ↦ by subst h; omega
    let u' : EmpiricalCountVec m N :=
      ⟨fun j ↦ if j = k then u.1 k - 1 else if j = l then u.1 l + 1 else u.1 j, by
        have hu := u.2
        have hmk : k ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k
        have hml : l ∈ (Finset.univ.erase k : Finset (Fin m)) :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩
        rw [← Finset.add_sum_erase _ _ hmk, ← Finset.add_sum_erase _ _ hml] at hu ⊢
        simp only [↓reduceIte, hne.symm]
        have hrest : ∑ x ∈ (Finset.univ.erase k).erase l,
              (if x = k then u.1 k - 1 else if x = l then u.1 l + 1 else u.1 x) =
            ∑ x ∈ (Finset.univ.erase k).erase l, u.1 x :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
        rw [hrest]; omega⟩
    have hadj : (empiricalCountGraph m N).Adj u u' := by
      refine ⟨k, l, areKLConnected_iff_sub_eq.mpr ⟨hne, fun j ↦ ?_⟩⟩
      by_cases hjk : j = k
      · subst hjk; simp only [u', ↓reduceIte, hne, Nat.cast_sub (Nat.one_le_of_lt hk_lt),
          Nat.cast_one]; ring
      · by_cases hjl : j = l
        · subst hjl; simp [u', hjk]
        · simp [u', hjk, hjl]
    have hd' : (∑ j : Fin m, (u'.1 j - v.1 j)) = d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hd ⊢
      have herase : ∑ x ∈ Finset.univ.erase k, (u'.1 x - v.1 x) =
          ∑ x ∈ Finset.univ.erase k, (u.1 x - v.1 x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
          by_cases hxl : x = l
          · subst hxl; simp only [u', hxk, ↓reduceIte]; omega
          · simp [u', hxk, hxl]
      rw [herase]; simp only [u', ↓reduceIte]; omega
    exact hadj.reachable.trans (reachable_of_posCountDiff d u' v hd')

/-- The empirical-appearances graph `empiricalCountGraph m N` is connected whenever $1 \le m$ and
$1 \le N$. -/
theorem empiricalCountGraph_connected {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (empiricalCountGraph m N).Connected := by
  have _ := hN
  let v₀ : EmpiricalCountVec m N := ⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩
  exact (connected_iff_exists_forall_reachable (empiricalCountGraph m N)).mpr
    ⟨v₀, fun w ↦ reachable_of_posCountDiff _ v₀ w rfl⟩

private def empiricalCountVecThreeFiveEquiv :
    EmpiricalCountVec 3 5 ≃ {p : Fin 6 × Fin 6 // p.1.1 + p.2.1 ≤ 5} where
  toFun v := ⟨(⟨v.1 0, by have h := v.2; rw [Fin.sum_univ_three] at h; omega⟩,
      ⟨v.1 1, by have h := v.2; rw [Fin.sum_univ_three] at h; omega⟩),
    by have h := v.2; rw [Fin.sum_univ_three] at h; change v.1 0 + v.1 1 ≤ 5; omega⟩
  invFun p := ⟨fun i ↦
      if i = 0 then p.1.1.1 else if i = 1 then p.1.2.1 else 5 - (p.1.1.1 + p.1.2.1),
    by
      rw [Fin.sum_univ_three]; have hp := p.2
      change p.1.1.1 + p.1.2.1 + (5 - (p.1.1.1 + p.1.2.1)) = 5; omega⟩
  left_inv v := by
    ext i; have hv := v.2; rw [Fin.sum_univ_three] at hv
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · rfl
    · rfl
    · change 5 - (v.1 0 + v.1 1) = v.1 2; omega
    · omega
  right_inv p := by ext <;> rfl

/-- For $m = 3$ and $N = 5$, there are exactly $21$ empirical count vectors. -/
theorem card_empiricalCountVec_three_five : Fintype.card (EmpiricalCountVec 3 5) = 21 := by
  rw [Fintype.card_congr empiricalCountVecThreeFiveEquiv]; decide

/-- Concrete benchmark for $m = 3, N = 5$: `EmpiricalCountVec 3 5` has $21$ vertices and
`empiricalCountGraph 3 5` is connected. -/
theorem empiricalCountGraph_three_five :
    Fintype.card (EmpiricalCountVec 3 5) = 21 ∧ (empiricalCountGraph 3 5).Connected :=
  ⟨card_empiricalCountVec_three_five, empiricalCountGraph_connected (by decide) (by decide)⟩

/-! ### 3. Minimax Attainment and Equalizer Property -/

private lemma continuous_eval_weights {m N : ℕ} (e : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    Continuous (fun q : MultinomialCountLearner m N ↦ (q e).weights j) :=
  (StdSimplex.continuous_weights_apply ℝ j).comp (continuous_apply e)

private lemma continuousAt_sum_real {α ι : Type*} [TopologicalSpace α] {x : α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma lowerSemicontinuous_multinomialLooRegret {m N : ℕ} (hN : 1 ≤ N)
    (v : EmpiricalCountVec m N) :
    LowerSemicontinuous (fun q : MultinomialCountLearner m N ↦ multinomialLooRegret v q) := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro q r hr
  change r < multinomialLooRegret v q at hr
  by_cases hr_bot : r = ⊥
  · subst hr_bot
    refine Filter.Eventually.of_forall fun q' ↦ ?_
    change (⊥ : EReal) < multinomialLooRegret v q'
    by_cases hq0 : ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q' (subUnitCount v j hj)).weights j = 0
    · rw [multinomialLooRegret_eq_top hN0 v q' hq0]; exact bot_lt_top
    · push Not at hq0
      have hpos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q' (subUnitCount v j hj)).weights j :=
        fun j hj ↦ lt_of_le_of_ne ((q' (subUnitCount v j hj)).weights_nonneg j) (hq0 j hj).symm
      rw [multinomialLooRegret_eq_toEReal hN0 v q' hpos]; exact EReal.bot_lt_coe _
  · lift r to ℝ using ⟨ne_top_of_lt hr, hr_bot⟩
    by_cases hq0 : ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q (subUnitCount v j hj)).weights j = 0
    · obtain ⟨j₀, hj₀, hqj₀⟩ := hq0
      let p₀ : ℝ := (v.1 j₀ : ℝ) / (N : ℝ)
      have hp₀ : 0 < p₀ := div_pos (Nat.cast_pos.mpr hj₀) hN_pos
      let L : ℝ := ∑ j ∈ Finset.univ.erase j₀,
        if 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) * Real.log ((v.1 j : ℝ) / (N : ℝ)) else 0
      let M : ℝ := (r + 1 - L) / p₀
      let δ : ℝ := p₀ * Real.exp (-M)
      have hlt_δ : (q (subUnitCount v j₀ hj₀)).weights j₀ < δ :=
        hqj₀.symm ▸ mul_pos hp₀ (Real.exp_pos _)
      have hev : ∀ᶠ q' : MultinomialCountLearner m N in 𝓝 q,
          (q' (subUnitCount v j₀ hj₀)).weights j₀ < δ :=
        ((continuous_eval_weights (subUnitCount v j₀ hj₀) j₀).continuousAt (x := q)).eventually
          (gt_mem_nhds hlt_δ)
      filter_upwards [hev] with q' hq'δ
      change (r : EReal) < multinomialLooRegret v q'
      by_cases hq'0 : ∃ (j : Fin m) (hj : 1 ≤ v.1 j), (q' (subUnitCount v j hj)).weights j = 0
      · rw [multinomialLooRegret_eq_top hN0 v q' hq'0]; exact EReal.coe_lt_top r
      · push Not at hq'0
        have hq'_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j),
            0 < (q' (subUnitCount v j hj)).weights j :=
          fun j hj ↦ lt_of_le_of_ne ((q' (subUnitCount v j hj)).weights_nonneg j) (hq'0 j hj).symm
        rw [multinomialLooRegret_eq_toEReal hN0 v q' hq'_pos, EReal.coe_lt_coe_iff,
          countRegretReal, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hexp_lt : Real.exp M < p₀ / (q' (subUnitCount v j₀ hj₀)).weights j₀ := by
          rw [lt_div_iff₀ (hq'_pos j₀ hj₀), mul_comm]
          calc
            (q' (subUnitCount v j₀ hj₀)).weights j₀ * Real.exp M < δ * Real.exp M :=
              mul_lt_mul_of_pos_right hq'δ (Real.exp_pos M)
            _ = p₀ := by
              dsimp only [δ]
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have hlog_gt : M < Real.log (p₀ / (q' (subUnitCount v j₀ hj₀)).weights j₀) :=
          (Real.log_exp M) ▸ Real.log_lt_log (Real.exp_pos M) hexp_lt
        have hhead : r + 1 - L < (if hj : 1 ≤ v.1 j₀ then ((v.1 j₀ : ℝ) / (N : ℝ)) *
              Real.log (((v.1 j₀ : ℝ) / (N : ℝ)) / (q' (subUnitCount v j₀ hj)).weights j₀)
            else 0) := by
          simp only [hj₀, dite_true]
          exact (mul_div_cancel₀ (r + 1 - L) hp₀.ne') ▸ mul_lt_mul_of_pos_left hlog_gt hp₀
        have htail : L ≤ ∑ j ∈ Finset.univ.erase j₀, if hj : 1 ≤ v.1 j then
              ((v.1 j : ℝ) / (N : ℝ)) *
                Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q' (subUnitCount v j hj)).weights j)
            else 0 := Finset.sum_le_sum fun j _ ↦ by
          split_ifs with hj
          · have hpj : 0 < (v.1 j : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hj) hN_pos
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hpj (le_div_self hpj.le
              (hq'_pos j hj) ((q' (subUnitCount v j hj)).weights_apply_le_one j))) hpj.le
          · norm_num
        linarith
    · push Not at hq0
      have hq_pos : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j :=
        fun j hj ↦ lt_of_le_of_ne ((q (subUnitCount v j hj)).weights_nonneg j) (hq0 j hj).symm
      rw [multinomialLooRegret_eq_toEReal hN0 v q hq_pos, EReal.coe_lt_coe_iff] at hr
      have hev_pos : ∀ᶠ q' : MultinomialCountLearner m N in 𝓝 q,
          ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q' (subUnitCount v j hj)).weights j := by
        rw [Filter.eventually_all]; intro j
        by_cases hj : 1 ≤ v.1 j
        · filter_upwards [((continuous_eval_weights (subUnitCount v j hj) j).continuousAt
            (x := q)).eventually (lt_mem_nhds (hq_pos j hj))] with q' hq' _
          exact hq'
        · exact Filter.Eventually.of_forall fun _ h ↦ (hj h).elim
      have hcont : ContinuousAt (fun q' ↦ countRegretReal v q') q := by
        simp only [countRegretReal]
        refine continuousAt_sum_real _ fun j _ ↦ ?_
        by_cases hj : 1 ≤ v.1 j
        · have hfun : (fun q' : MultinomialCountLearner m N ↦ if h : 1 ≤ v.1 j then
                ((v.1 j : ℝ) / (N : ℝ)) *
                  Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q' (subUnitCount v j h)).weights j)
              else 0) = fun q' ↦ ((v.1 j : ℝ) / (N : ℝ)) *
              Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q' (subUnitCount v j hj)).weights j) := by
            funext q'; simp [hj]
          rw [hfun]
          have hw_cont := (continuous_eval_weights (subUnitCount v j hj) j).continuousAt (x := q)
          have hw_ne : (q (subUnitCount v j hj)).weights j ≠ 0 := (hq_pos j hj).ne'
          have hp_ne : ((v.1 j : ℝ) / (N : ℝ)) ≠ 0 := (div_pos (Nat.cast_pos.mpr hj) hN_pos).ne'
          exact continuousAt_const.mul
            ((continuousAt_const.div hw_cont hw_ne).log (div_ne_zero hp_ne hw_ne))
        · have hfun : (fun q' : MultinomialCountLearner m N ↦ if h : 1 ≤ v.1 j then
                ((v.1 j : ℝ) / (N : ℝ)) *
                  Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q' (subUnitCount v j h)).weights j)
              else 0) = fun _ ↦ 0 := by funext q'; simp [hj]
          rw [hfun]; exact continuousAt_const
      filter_upwards [hev_pos, hcont.eventually (lt_mem_nhds hr)] with q' hq'_pos hq'_gt
      change (r : EReal) < multinomialLooRegret v q'
      rw [multinomialLooRegret_eq_toEReal hN0 v q' hq'_pos, EReal.coe_lt_coe_iff]
      exact hq'_gt

/-- Existence of a minimax-optimal count learner attaining `multinomialMinimaxRegret m N` when
$1 \le m$ and $1 \le N$. -/
theorem exists_minimax_multinomialCountLearner {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ q : MultinomialCountLearner m N,
      multinomialWorstRegret m N q = multinomialMinimaxRegret m N := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlsc : LowerSemicontinuous (multinomialWorstRegret m N) := by
    rw [funext (multinomialWorstRegret_def m N)]
    exact lowerSemicontinuous_iSup fun v ↦ lowerSemicontinuous_multinomialLooRegret hN v
  obtain ⟨qStar, -, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn Set.univ).exists_isMinOn Set.univ_nonempty isCompact_univ
  refine ⟨qStar, le_antisymm ?_ ?_⟩
  · rw [multinomialMinimaxRegret_def]
    exact le_iInf fun q ↦ isMinOn_iff.mp hmin q (Set.mem_univ q)
  · rw [multinomialMinimaxRegret_def]; exact iInf_le _ qStar

private lemma weights_pos_of_worstRegret_lt_top {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hq : multinomialWorstRegret m N q < ⊤)
    (e : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    0 < (q e).weights j := by
  have hN0 : N ≠ 0 := by omega
  by_contra hle
  have h0 : (q e).weights j = 0 := le_antisymm (not_lt.mp hle) ((q e).weights_nonneg j)
  let v : EmpiricalCountVec m N :=
    ⟨fun i ↦ if i = j then e.1 i + 1 else e.1 i, by
      have he := e.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he ⊢
      simp only [↓reduceIte]
      have hcongr : ∑ x ∈ Finset.univ.erase j, (if x = j then e.1 x + 1 else e.1 x) =
          ∑ x ∈ Finset.univ.erase j, e.1 x := Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun hxj ↦ (Finset.ne_of_mem_erase hx hxj).elim
      rw [hcongr]; omega⟩
  have hj : 1 ≤ v.1 j := by simp [v]
  have hsub : subUnitCount v j hj = e := by
    ext i; simp only [subUnitCount_apply, v]; split_ifs with hij <;> omega
  have htop : multinomialLooRegret v q = ⊤ :=
    multinomialLooRegret_eq_top hN0 v q ⟨j, hj, by rw [hsub]; exact h0⟩
  have hle_top : (⊤ : EReal) ≤ multinomialWorstRegret m N q := by
    rw [← htop, multinomialWorstRegret_def]; exact le_iSup (fun w ↦ multinomialLooRegret w q) v
  exact (not_le_of_gt hq) hle_top

private lemma subUnitCount_inj_of_eq {m N : ℕ} {w₁ w₂ : EmpiricalCountVec m N} {j : Fin m}
    (h₁ : 1 ≤ w₁.1 j) (h₂ : 1 ≤ w₂.1 j) (heq : subUnitCount w₁ j h₁ = subUnitCount w₂ j h₂) :
    w₁ = w₂ := by
  ext i
  have hi := congrArg (fun e ↦ e.1 i) heq
  simp only [subUnitCount_apply] at hi
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hi; omega
  · simp only [hij, ↓reduceIte] at hi; exact hi

private def perturbSimplex {m : ℕ} (p : StdSimplex ℝ (Fin m)) (k l : Fin m) (hne : k ≠ l)
    (α : ℝ) (hα0 : 0 ≤ α) (hαβ : α ≤ p.weights k + p.weights l) : StdSimplex ℝ (Fin m) :=
  mkStdSimplex
    (fun j ↦ if j = k then α else if j = l then p.weights k + p.weights l - α else p.weights j)
    (fun j ↦ by split_ifs <;> linarith [p.weights_nonneg j])
    (by
      have htot := p.total_of_fintype
      have hmk : k ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k
      have hml : l ∈ (Finset.univ.erase k : Finset (Fin m)) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩
      rw [← Finset.add_sum_erase _ _ hmk, ← Finset.add_sum_erase _ _ hml] at htot ⊢
      simp only [↓reduceIte, hne.symm]
      have hrest : ∑ x ∈ (Finset.univ.erase k).erase l,
            (if x = k then α else if x = l then p.weights k + p.weights l - α else p.weights x) =
          ∑ x ∈ (Finset.univ.erase k).erase l, p.weights x :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
      rw [hrest]; linarith)

private def perturbLearner {m N : ℕ} (q : MultinomialCountLearner m N)
    (e : EmpiricalCountVec m (N - 1)) (k l : Fin m) (hne : k ≠ l) (α : ℝ) (hα0 : 0 ≤ α)
    (hαβ : α ≤ (q e).weights k + (q e).weights l) : MultinomialCountLearner m N :=
  let _ := Classical.propDecidable
  fun e' ↦ if e' = e then perturbSimplex (q e) k l hne α hα0 hαβ else q e'

private lemma perturbLearner_weights_ne_e {m N : ℕ} (q : MultinomialCountLearner m N)
    (e e' : EmpiricalCountVec m (N - 1)) (k l : Fin m) (hne : k ≠ l) (α : ℝ) (hα0 : 0 ≤ α)
    (hαβ : α ≤ (q e).weights k + (q e).weights l) (hee : e' ≠ e) (j : Fin m) :
    (perturbLearner q e k l hne α hα0 hαβ e').weights j = (q e').weights j := by
  classical simp [perturbLearner, hee]

private lemma perturbLearner_weights_eq_e {m N : ℕ} (q : MultinomialCountLearner m N)
    (e : EmpiricalCountVec m (N - 1)) (k l : Fin m) (hne : k ≠ l) (α : ℝ) (hα0 : 0 ≤ α)
    (hαβ : α ≤ (q e).weights k + (q e).weights l) (j : Fin m) :
    (perturbLearner q e k l hne α hα0 hαβ e).weights j =
      if j = k then α else if j = l then (q e).weights k + (q e).weights l - α
      else (q e).weights j := by
  classical simp [perturbLearner, perturbSimplex]

private lemma perturbLearner_pos {m N : ℕ} {q : MultinomialCountLearner m N}
    (hq : ∀ e' j, 0 < (q e').weights j) (e : EmpiricalCountVec m (N - 1)) (k l : Fin m)
    (hne : k ≠ l) {α : ℝ} (hα0 : 0 < α) (hαβ : α < (q e).weights k + (q e).weights l)
    (e' : EmpiricalCountVec m (N - 1)) (j : Fin m) :
    0 < (perturbLearner q e k l hne α hα0.le hαβ.le e').weights j := by
  by_cases hee : e' = e
  · subst hee; rw [perturbLearner_weights_eq_e]; split_ifs <;> linarith [hq e' j]
  · rw [perturbLearner_weights_ne_e _ _ _ _ _ _ _ _ _ hee]; exact hq e' j

private lemma countRegretReal_perturb_other {m N : ℕ} (q : MultinomialCountLearner m N)
    {v v' w : EmpiricalCountVec m N} {k l : Fin m} (hne : k ≠ l) (hk : 1 ≤ v.1 k)
    (hl : 1 ≤ v'.1 l) (he : subUnitCount v k hk = subUnitCount v' l hl)
    (hwv : w ≠ v) (hwv' : w ≠ v') (α : ℝ) (hα0 : 0 ≤ α)
    (hαβ : α ≤ (q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l) :
    countRegretReal w (perturbLearner q (subUnitCount v k hk) k l hne α hα0 hαβ) =
      countRegretReal w q := by
  simp only [countRegretReal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · congr 2
    by_cases hsub : subUnitCount w j hj = subUnitCount v k hk
    · rw [hsub, perturbLearner_weights_eq_e]
      have hjk : j ≠ k := fun h ↦ by subst h; exact hwv (subUnitCount_inj_of_eq hj hk hsub)
      have hjl : j ≠ l := fun h ↦ by
        subst h; exact hwv' (subUnitCount_inj_of_eq hj hl (hsub.trans he))
      simp [hjk, hjl]
    · rw [perturbLearner_weights_ne_e _ _ _ _ _ _ _ _ _ hsub]
  · rfl

private lemma countRegretReal_perturb_left {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hq : ∀ e' j, 0 < (q e').weights j)
    {v : EmpiricalCountVec m N} {k l : Fin m} (hne : k ≠ l) (hk : 1 ≤ v.1 k)
    {α : ℝ} (hα0 : 0 < α)
    (hαβ : α < (q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l) :
    countRegretReal v (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le) =
      countRegretReal v q +
        ((v.1 k : ℝ) / (N : ℝ)) * Real.log ((q (subUnitCount v k hk)).weights k / α) := by
  simp only [countRegretReal]
  have hmem : k ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ k
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j) else 0) hmem]
  have hrest : ∑ j ∈ Finset.univ.erase k,
        (if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) * Real.log (((v.1 j : ℝ) / (N : ℝ)) /
          (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le
            (subUnitCount v j hj)).weights j) else 0) =
      ∑ j ∈ Finset.univ.erase k,
        (if hj : 1 ≤ v.1 j then ((v.1 j : ℝ) / (N : ℝ)) * Real.log (((v.1 j : ℝ) / (N : ℝ)) /
          (q (subUnitCount v j hj)).weights j) else 0) :=
    Finset.sum_congr rfl fun j hj_mem ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.mp hj_mem).1
      split_ifs with hj
      · have hsub_ne : subUnitCount v j hj ≠ subUnitCount v k hk := fun hsub ↦ by
          have hc := congrArg (fun u ↦ u.1 k) hsub
          simp only [subUnitCount_apply, hjk.symm, ↓reduceIte] at hc; omega
        rw [perturbLearner_weights_ne_e _ _ _ _ _ _ _ _ _ hsub_ne]
      · rfl
  rw [hrest]; simp only [hk, dite_true]
  have hqk : (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le
      (subUnitCount v k hk)).weights k = α := by rw [perturbLearner_weights_eq_e]; simp
  rw [hqk]
  have hp_ne : ((v.1 k : ℝ) / (N : ℝ)) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hN)).ne'
  have hα0_ne : (q (subUnitCount v k hk)).weights k ≠ 0 := (hq (subUnitCount v k hk) k).ne'
  rw [Real.log_div hp_ne hα0.ne', Real.log_div hp_ne hα0_ne, Real.log_div hα0_ne hα0.ne']; ring

private lemma countRegretReal_perturb_right {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hq : ∀ e' j, 0 < (q e').weights j)
    {v v' : EmpiricalCountVec m N} {k l : Fin m} (hne : k ≠ l) (hk : 1 ≤ v.1 k)
    (hl : 1 ≤ v'.1 l) (he : subUnitCount v k hk = subUnitCount v' l hl) {α : ℝ} (hα0 : 0 < α)
    (hαβ : α < (q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l) :
    countRegretReal v' (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le) =
      countRegretReal v' q +
        ((v'.1 l : ℝ) / (N : ℝ)) *
          Real.log ((q (subUnitCount v k hk)).weights l /
            ((q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l - α)) := by
  simp only [countRegretReal]
  have hmem : l ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ l
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ if hj : 1 ≤ v'.1 j then ((v'.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v'.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v' j hj)).weights j) else 0) hmem]
  have hrest : ∑ j ∈ Finset.univ.erase l,
        (if hj : 1 ≤ v'.1 j then ((v'.1 j : ℝ) / (N : ℝ)) * Real.log (((v'.1 j : ℝ) / (N : ℝ)) /
          (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le
            (subUnitCount v' j hj)).weights j) else 0) =
      ∑ j ∈ Finset.univ.erase l,
        (if hj : 1 ≤ v'.1 j then ((v'.1 j : ℝ) / (N : ℝ)) * Real.log (((v'.1 j : ℝ) / (N : ℝ)) /
          (q (subUnitCount v' j hj)).weights j) else 0) :=
    Finset.sum_congr rfl fun j hj_mem ↦ by
      have hjl : j ≠ l := (Finset.mem_erase.mp hj_mem).1
      split_ifs with hj
      · have hsub_ne : subUnitCount v' j hj ≠ subUnitCount v k hk := fun hsub ↦ by
          have hc := congrArg (fun u ↦ u.1 l) (hsub.trans he)
          simp only [subUnitCount_apply, hjl.symm, ↓reduceIte] at hc; omega
        rw [perturbLearner_weights_ne_e _ _ _ _ _ _ _ _ _ hsub_ne]
      · rfl
  rw [hrest]; simp only [hl, dite_true, ← he]
  have hql : (perturbLearner q (subUnitCount v k hk) k l hne α hα0.le hαβ.le
      (subUnitCount v k hk)).weights l =
      (q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l - α := by
    rw [perturbLearner_weights_eq_e]; simp [hne.symm]
  rw [hql]
  have hp_ne : ((v'.1 l : ℝ) / (N : ℝ)) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr hN)).ne'
  have hβ0_ne : (q (subUnitCount v k hk)).weights l ≠ 0 := (hq (subUnitCount v k hk) l).ne'
  have hβα_ne : (q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l - α ≠
      0 := (sub_pos.mpr hαβ).ne'
  rw [Real.log_div hp_ne hβα_ne, Real.log_div hp_ne hβ0_ne, Real.log_div hβ0_ne hβα_ne]; ring

private lemma exists_edge_equalizer_lt {m N : ℕ} (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hq : ∀ e' j, 0 < (q e').weights j)
    {v v' : EmpiricalCountVec m N} {k l : Fin m} (hkl : AreKLConnected v v' k l)
    (hlt : countRegretReal v' q < countRegretReal v q) :
    ∃ q' : MultinomialCountLearner m N,
      (∀ e' j, 0 < (q' e').weights j) ∧
      countRegretReal v q' = countRegretReal v' q' ∧
      countRegretReal v q' < countRegretReal v q ∧
      ∀ w : EmpiricalCountVec m N,
        w ≠ v → w ≠ v' → countRegretReal w q' = countRegretReal w q := by
  rcases hkl with ⟨hne, hk, hl, he⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let e := subUnitCount v k hk
  let α₀ := (q e).weights k
  let β := (q e).weights k + (q e).weights l
  have hα₀_pos : 0 < α₀ := hq e k
  have hβ_sub_pos : 0 < β - α₀ := by dsimp [β, α₀]; linarith [hq e l]
  let pk : ℝ := (v.1 k : ℝ) / (N : ℝ)
  let pl : ℝ := (v'.1 l : ℝ) / (N : ℝ)
  have hpk_pos : 0 < pk := div_pos (Nat.cast_pos.mpr hk) hN_pos
  have hpl_pos : 0 < pl := div_pos (Nat.cast_pos.mpr hl) hN_pos
  let Δ : ℝ := countRegretReal v q - countRegretReal v' q
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  let α₁ : ℝ := β - (β - α₀) * Real.exp (-Δ / pl)
  have hexp_lt_one : Real.exp (-Δ / pl) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hΔ_pos) hpl_pos)
  have hα₀_lt_α₁ : α₀ < α₁ := by
    dsimp only [α₁]; nlinarith [mul_lt_mul_of_pos_left hexp_lt_one hβ_sub_pos]
  have hα₁_lt_β : α₁ < β := by
    dsimp only [α₁]; linarith [mul_pos hβ_sub_pos (Real.exp_pos (-Δ / pl))]
  let g : ℝ → ℝ := fun α ↦ Δ + pk * Real.log (α₀ / α) - pl * Real.log ((β - α₀) / (β - α))
  have hg_cont : ContinuousOn g (Set.Icc α₀ α₁) := by
    refine (continuousOn_const.add (continuousOn_const.mul ?_)).sub (continuousOn_const.mul ?_)
    · exact (continuousOn_const.div continuousOn_id
        fun x (hx : x ∈ Set.Icc α₀ α₁) ↦ (hα₀_pos.trans_le hx.1).ne').log
        fun x hx ↦ div_ne_zero hα₀_pos.ne' (hα₀_pos.trans_le hx.1).ne'
    · exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun x (hx : x ∈ Set.Icc α₀ α₁) ↦ (sub_pos.mpr (hx.2.trans_lt hα₁_lt_β)).ne').log
        fun x hx ↦ div_ne_zero hβ_sub_pos.ne' (sub_pos.mpr (hx.2.trans_lt hα₁_lt_β)).ne'
  have hg_α₀ : g α₀ = Δ := by
    dsimp only [g]
    rw [div_self hα₀_pos.ne', div_self hβ_sub_pos.ne', Real.log_one, mul_zero, mul_zero]; ring
  have hg_α₁ : g α₁ < 0 := by
    dsimp only [g]
    have hsub_eq : β - α₁ = (β - α₀) * Real.exp (-Δ / pl) := by dsimp [α₁]; ring
    have hdiv_eq : (β - α₀) / (β - α₁) = Real.exp (Δ / pl) := by
      rw [hsub_eq, div_mul_eq_div_div, div_self hβ_sub_pos.ne', one_div, ← Real.exp_neg, neg_div,
        neg_neg]
    have hlog_neg : Real.log (α₀ / α₁) < 0 :=
      Real.log_neg (div_pos hα₀_pos (hα₀_pos.trans hα₀_lt_α₁))
        ((div_lt_one (hα₀_pos.trans hα₀_lt_α₁)).mpr hα₀_lt_α₁)
    rw [hdiv_eq, Real.log_exp, mul_div_cancel₀ _ hpl_pos.ne']
    nlinarith [mul_neg_of_pos_of_neg hpk_pos hlog_neg]
  obtain ⟨αStar, hαStar_mem, hg_zero⟩ :=
    intermediate_value_Icc' hα₀_lt_α₁.le hg_cont ⟨hg_α₁.le, by linarith⟩
  have hα₀_lt_Star : α₀ < αStar := lt_of_le_of_ne hαStar_mem.1 fun h ↦ by subst h; linarith
  have hStar_pos : 0 < αStar := hα₀_pos.trans hα₀_lt_Star
  have hStar_lt_β : αStar < β := lt_of_le_of_lt hαStar_mem.2 hα₁_lt_β
  let q' := perturbLearner q e k l hne αStar hStar_pos.le hStar_lt_β.le
  have hleft := countRegretReal_perturb_left hN hq hne hk hStar_pos hStar_lt_β
  have hright := countRegretReal_perturb_right hN hq hne hk hl he hStar_pos hStar_lt_β
  refine ⟨q', perturbLearner_pos hq e k l hne hStar_pos hStar_lt_β, ?_, ?_, fun w hwv hwv' ↦
    countRegretReal_perturb_other q hne hk hl he hwv hwv' αStar hStar_pos.le hStar_lt_β.le⟩
  · have hβ_sub : β - α₀ = (q e).weights l := by dsimp [β, α₀]; ring
    dsimp only [g, Δ, pk, pl] at hg_zero
    rw [hβ_sub] at hg_zero
    change countRegretReal v q - countRegretReal v' q +
      ((v.1 k : ℝ) / (N : ℝ)) * Real.log ((q (subUnitCount v k hk)).weights k / αStar) -
      ((v'.1 l : ℝ) / (N : ℝ)) * Real.log ((q (subUnitCount v k hk)).weights l /
        ((q (subUnitCount v k hk)).weights k + (q (subUnitCount v k hk)).weights l - αStar)) = 0
      at hg_zero
    rw [hleft, hright]; linarith
  · rw [hleft]
    have hlog_neg : Real.log (α₀ / αStar) < 0 :=
      Real.log_neg (div_pos hα₀_pos hStar_pos) ((div_lt_one hStar_pos).mpr hα₀_lt_Star)
    nlinarith [mul_neg_of_pos_of_neg hpk_pos hlog_neg]

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ v v' : V, G.Adj v v' ∧ v ∈ S ∧ v' ∉ S := by
  classical
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b c hab pbc ih => exact if hb : b ∈ S then ih hb hw else ⟨a, b, hab, hu, hb⟩

private lemma maxCountRegret_eq_worstRegret {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hq : ∀ e j, 0 < (q e).weights j) :
    multinomialWorstRegret m N q =
      Real.toEReal (Finset.univ.sup'
        ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩, Finset.mem_univ _⟩
        (fun v ↦ countRegretReal v q)) := by
  have hN0 : N ≠ 0 := by omega
  let hne : (Finset.univ : Finset (EmpiricalCountVec m N)).Nonempty :=
    ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩, Finset.mem_univ _⟩
  rw [multinomialWorstRegret_def]
  apply le_antisymm
  · rw [iSup_le_iff]; intro v
    rw [multinomialLooRegret_eq_toEReal hN0 v q (fun j _ ↦ hq _ j), EReal.coe_le_coe_iff]
    exact Finset.le_sup' (fun w ↦ countRegretReal w q) (Finset.mem_univ v)
  · obtain ⟨vMax, -, hvMax⟩ := Finset.exists_mem_eq_sup' hne (fun w ↦ countRegretReal w q)
    change Real.toEReal (Finset.univ.sup' hne (fun w ↦ countRegretReal w q)) ≤ _
    rw [hvMax, ← multinomialLooRegret_eq_toEReal hN0 vMax q (fun j _ ↦ hq _ j)]
    exact le_iSup (fun w ↦ multinomialLooRegret w q) vMax

private lemma improve_by_argmax_card {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (c : ℕ) :
    ∀ (q : MultinomialCountLearner m N) (_ : ∀ e j, 0 < (q e).weights j) (M : ℝ),
      M = Finset.univ.sup'
        ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩, Finset.mem_univ _⟩
        (fun v ↦ countRegretReal v q) →
      #{v : EmpiricalCountVec m N | countRegretReal v q = M} = c →
      (∃ u₀ : EmpiricalCountVec m N, countRegretReal u₀ q < M) →
      ∃ qImp : MultinomialCountLearner m N,
        multinomialWorstRegret m N qImp < multinomialWorstRegret m N q := by
  classical
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q hq M hM hcard ⟨u₀, hu₀⟩
    let hne : (Finset.univ : Finset (EmpiricalCountVec m N)).Nonempty :=
      ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩, Finset.mem_univ _⟩
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_sup' hne (fun v ↦ countRegretReal v q)
    let A : Finset (EmpiricalCountVec m N) :=
      Finset.univ.filter (fun v ↦ countRegretReal v q = M)
    have hv₀A : v₀ ∈ (A : Set (EmpiricalCountVec m N)) := by simp [A, hM, hv₀.symm]
    have hu₀A : u₀ ∉ (A : Set (EmpiricalCountVec m N)) := by simp [A, ne_of_lt hu₀]
    obtain ⟨p⟩ := (empiricalCountGraph_connected hm hN).preconnected v₀ u₀
    obtain ⟨v, v', hadj, hvA, hv'A⟩ := exists_adj_mem_notMem_of_walk p hv₀A hu₀A
    obtain ⟨k, l, hkl⟩ := hadj
    have hv_eq : countRegretReal v q = M := (Finset.mem_filter.mp hvA).2
    have hv'_lt : countRegretReal v' q < M := lt_of_le_of_ne
      (hM ▸ Finset.le_sup' (fun w ↦ countRegretReal w q) (Finset.mem_univ v'))
      (by simpa [A] using hv'A)
    obtain ⟨q', hq'_pos, hvv'_eq, hv_lt_old, hother⟩ :=
      exists_edge_equalizer_lt hN hq hkl (hv'_lt.trans_eq hv_eq.symm)
    have hvv'_lt_M : countRegretReal v q' < M := hv_lt_old.trans_eq hv_eq
    have hv'_lt_M : countRegretReal v' q' < M := hvv'_eq ▸ hvv'_lt_M
    have hall_le_M : ∀ w : EmpiricalCountVec m N, countRegretReal w q' ≤ M := fun w ↦ by
      by_cases hwv : w = v
      · subst hwv; exact hvv'_lt_M.le
      · by_cases hwv' : w = v'
        · subst hwv'; exact hv'_lt_M.le
        · rw [hother w hwv hwv', hM]
          exact Finset.le_sup' (fun z ↦ countRegretReal z q) (Finset.mem_univ w)
    by_cases hsingle : (A.erase v).Nonempty
    · obtain ⟨v₂, hv₂_mem⟩ := hsingle
      have hv₂_ne_v : v₂ ≠ v := (Finset.mem_erase.mp hv₂_mem).1
      have hv₂A : v₂ ∈ A := (Finset.mem_erase.mp hv₂_mem).2
      have hv₂_ne_v' : v₂ ≠ v' := fun h ↦ hv'A (h ▸ hv₂A)
      have hv₂_eq : countRegretReal v₂ q' = M :=
        (hother v₂ hv₂_ne_v hv₂_ne_v').trans (Finset.mem_filter.mp hv₂A).2
      have hM' : Finset.univ.sup' hne (fun w ↦ countRegretReal w q') = M :=
        le_antisymm (Finset.sup'_le hne _ fun w _ ↦ hall_le_M w)
          (hv₂_eq ▸ Finset.le_sup' (fun w ↦ countRegretReal w q') (Finset.mem_univ v₂))
      have hA' : Finset.univ.filter (fun w ↦ countRegretReal w q' = M) = A.erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, A]
        by_cases hwv : w = v
        · subst hwv; simp [ne_of_lt hvv'_lt_M]
        · by_cases hwv' : w = v'
          · subst hwv'; simp [hwv, ne_of_lt hv'_lt_M, ne_of_lt hv'_lt]
          · simp [hwv, hother w hwv hwv']
      have hc_pos : 1 ≤ c := hcard ▸ Finset.card_pos.mpr ⟨v, hvA⟩
      have hcard' : #{w : EmpiricalCountVec m N | countRegretReal w q' = M} = c - 1 := by
        rw [hA', Finset.card_erase_of_mem hvA]; exact congrArg (· - 1) hcard
      obtain ⟨qImp, hqImp⟩ := ih (c - 1) (by omega) q' hq'_pos M hM'.symm hcard' ⟨v, hvv'_lt_M⟩
      refine ⟨qImp, hqImp.trans_eq ?_⟩
      rw [maxCountRegret_eq_worstRegret hm hN hq'_pos,
        maxCountRegret_eq_worstRegret hm hN hq, ← hM]
      exact congrArg Real.toEReal hM'
    · rw [Finset.not_nonempty_iff_eq_empty] at hsingle
      have hall_lt_M : ∀ w : EmpiricalCountVec m N, countRegretReal w q' < M := fun w ↦ by
        by_cases hwv : w = v
        · subst hwv; exact hvv'_lt_M
        · by_cases hwv' : w = v'
          · subst hwv'; exact hv'_lt_M
          · rw [hother w hwv hwv']
            refine lt_of_le_of_ne
              (hM ▸ Finset.le_sup' (fun z ↦ countRegretReal z q) (Finset.mem_univ w)) fun heq ↦ ?_
            have hw_erase : w ∈ A.erase v :=
              Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩⟩
            rw [hsingle] at hw_erase; exact Finset.notMem_empty w hw_erase
      refine ⟨q', ?_⟩
      rw [maxCountRegret_eq_worstRegret hm hN hq'_pos,
        maxCountRegret_eq_worstRegret hm hN hq, EReal.coe_lt_coe_iff, ← hM]
      obtain ⟨wMax, -, hwMax⟩ := Finset.exists_mem_eq_sup' hne (fun w ↦ countRegretReal w q')
      change Finset.univ.sup' hne (fun w ↦ countRegretReal w q') < M
      rw [hwMax]; exact hall_lt_M wMax

/-- Any count learner with finite worst-case regret that is not an equalizer across all empirical
count vectors can be strictly improved in worst-case regret. -/
theorem exists_strictly_smaller_worstRegret_of_ne {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N} (hfin : multinomialWorstRegret m N q < ⊤)
    {v₁ v₂ : EmpiricalCountVec m N}
    (hne_reg : multinomialLooRegret v₁ q ≠ multinomialLooRegret v₂ q) :
    ∃ q' : MultinomialCountLearner m N,
      multinomialWorstRegret m N q' < multinomialWorstRegret m N q := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hq_pos := weights_pos_of_worstRegret_lt_top hN hfin
  let hne_univ : (Finset.univ : Finset (EmpiricalCountVec m N)).Nonempty :=
    ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩, Finset.mem_univ _⟩
  let M := Finset.univ.sup' hne_univ (fun v ↦ countRegretReal v q)
  have hne_real : countRegretReal v₁ q ≠ countRegretReal v₂ q := fun heq ↦ hne_reg (by
    rw [multinomialLooRegret_eq_toEReal hN0 v₁ q (fun j _ ↦ hq_pos _ j),
      multinomialLooRegret_eq_toEReal hN0 v₂ q (fun j _ ↦ hq_pos _ j), heq])
  have hex_lt : ∃ u₀ : EmpiricalCountVec m N, countRegretReal u₀ q < M := by
    by_cases h1 : countRegretReal v₁ q < M
    · exact ⟨v₁, h1⟩
    · refine ⟨v₂, lt_of_le_of_ne
        (Finset.le_sup' (fun v ↦ countRegretReal v q) (Finset.mem_univ v₂)) ?_⟩
      have hv₁_eq : countRegretReal v₁ q = M := le_antisymm
        (Finset.le_sup' (fun v ↦ countRegretReal v q) (Finset.mem_univ v₁)) (not_lt.mp h1)
      exact fun hv₂_eq ↦ hne_real (hv₁_eq.trans hv₂_eq.symm)
  exact improve_by_argmax_card hm hN #{v : EmpiricalCountVec m N | countRegretReal v q = M}
    q hq_pos M rfl rfl hex_lt

/-- Every minimax-optimal multinomial count learner is an equalizer, inducing identical
leave-one-out regret across all empirical count vectors of length $N$. -/
theorem multinomial_minimax_is_equalizer {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N}
    (hq : multinomialWorstRegret m N q = multinomialMinimaxRegret m N)
    (v₁ v₂ : EmpiricalCountVec m N) :
    multinomialLooRegret v₁ q = multinomialLooRegret v₂ q := by
  by_contra hne
  have hfin : multinomialWorstRegret m N q < ⊤ :=
    hq ▸ (multinomialMinimaxRegret_le_log hm hN).trans_lt (EReal.coe_lt_top _)
  obtain ⟨q', hq'⟩ := exists_strictly_smaller_worstRegret_of_ne hm hN hfin hne
  rw [hq] at hq'
  have hmin : multinomialMinimaxRegret m N ≤ multinomialWorstRegret m N q' := by
    rw [multinomialMinimaxRegret_def]; exact iInf_le _ q'
  exact (not_le_of_gt hq') hmin

/-- For any minimax-optimal multinomial count learner $q$, the leave-one-out regret at every
empirical count vector $\vec{v}$ equals `multinomialMinimaxRegret m N`. -/
theorem multinomialLooRegret_eq_minimax_of_optimal {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : MultinomialCountLearner m N}
    (hq : multinomialWorstRegret m N q = multinomialMinimaxRegret m N)
    (v : EmpiricalCountVec m N) :
    multinomialLooRegret v q = multinomialMinimaxRegret m N := by
  have : Nonempty (EmpiricalCountVec m N) :=
    ⟨⟨fun j ↦ if j = ⟨0, hm⟩ then N else 0, by simp⟩⟩
  rw [← hq, multinomialWorstRegret_def]
  have hconst : (fun w : EmpiricalCountVec m N ↦ multinomialLooRegret w q) =
      fun _ ↦ multinomialLooRegret v q :=
    funext fun w ↦ multinomial_minimax_is_equalizer hm hN hq w v
  rw [hconst, ciSup_const]

end Papers.arxiv_2511_12718
