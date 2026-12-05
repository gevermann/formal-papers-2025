module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine El-Hayek, Robert Elsässer, Stefan
   Schmid, "An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in
   the Population Protocol Model", arXiv:2505.02765, https://arxiv.org/abs/2505.02765. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02765.Defs
public import Papers.arxiv_2505_02765.UndecidedBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_02765.RandomWalk

/-!
# Slow Opinion Growth and Pairwise Difference Bounds (Lemmas 3.3 and 3.4)

Formalization of Lemmas 3.3 and 3.4 of
`arXiv:2505.02765`, Section 3:

* `lemma_xone`: if opinion `i` has at most `3n / (2k)` agents at time
  `t₀ ≤ n²`, then with probability at least `1 - 2 n⁻²` it does not reach `2n / k` agents within
  the next `kn / 25` interactions.
* `deltas_phase_bound_given_goodU`: parameterized phase bound showing that whenever `u(t)` stays
  below `undecidedUpperBound n k`, all pairwise differences `Δ_{ij} = x_i - x_j` starting at most
  `α / 2` stay strictly below `α` for `kn / (4 c_q)` interactions with failure probability at most
  `k² n⁻⁶` (applied at `c_q = 6` for Lemma 3.4's `kn / 24`, and at `c_q = 7/2` for Theorem 3.5's
  `kn / 14` doubling phases).
* `lemma_deltas`: combining `deltas_phase_bound_given_goodU` at `c_q = 6`
  with Lemma 3.1 gives that within `kn / 24` interactions from `t₀ ≤ n k log² n`, no pairwise
  difference reaches `α` (and every opinion remains `≤ 3n / (2k)`) with probability at least
  `1 - 2 k² / n²`.
-/

public section

namespace Papers.arxiv_2505_02765

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Shared halted random walk machinery -/

/-- A halted integer random walk along `protocolProcess P s₁` tracking `f(state t) - f(s₁)` while
`Good` holds at every previous state, and freezing (`Δ = 0`) once `Good` fails. -/
private noncomputable def haltedWalk {S : Type*} (s₁ : S) (f : S → ℤ) (Good : S → Prop) :
    ∀ (t : ℕ), (Fin t → S) → ℤ
  | 0, _ => 0
  | t + 1, h =>
    @ite ℤ (∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj (Fin.init h))))
      (Classical.propDecidable _)
      (f (trajState s₁ (t + 1) h) - f s₁)
      (haltedWalk s₁ f Good t (Fin.init h))

private theorem haltedWalk_zero {S : Type*} (s₁ : S) (f : S → ℤ) (Good : S → Prop)
    (h : Fin 0 → S) : haltedWalk s₁ f Good 0 h = 0 := rfl

private theorem haltedWalk_eq_sub_of_allGood {S : Type*} (s₁ : S) (f : S → ℤ) (Good : S → Prop) :
    ∀ {t : ℕ} (h : Fin t → S),
      (∀ (j : ℕ) (hj : j < t), Good (trajState s₁ j (Fin.take j hj.le h))) →
      haltedWalk s₁ f Good t h = f (trajState s₁ t h) - f s₁
  | 0, h, _ => by simp [haltedWalk, trajState_zero]
  | t + 1, h, hall => by
    simp only [haltedWalk]
    refine ite_eq_left fun j hj => ?_
    have htake : Fin.take j hj (Fin.init h) = Fin.take j (Nat.le_succ_of_le hj) h :=
      funext fun _ => rfl
    rw [htake]
    exact hall j (Nat.lt_succ_of_le hj)

private theorem haltedWalk_snoc_sub_of_allGood {S : Type*} (s₁ : S) (f : S → ℤ) (Good : S → Prop)
    (t : ℕ) (h : Fin t → S) (x : S)
    (hgood : ∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj h))) :
    haltedWalk s₁ f Good (t + 1) (Fin.snoc (α := fun _ => S) h x) - haltedWalk s₁ f Good t h =
      f x - f (trajState s₁ t h) := by
  simp only [haltedWalk, Fin.init_snoc, trajState_snoc]
  rw [ite_eq_left (by simpa only [Fin.init_snoc] using hgood),
    haltedWalk_eq_sub_of_allGood s₁ f Good h fun j hj => hgood j hj.le]
  ring

private theorem haltedWalk_snoc_sub_of_not_allGood {S : Type*} (s₁ : S) (f : S → ℤ)
    (Good : S → Prop) (t : ℕ) (h : Fin t → S) (x : S)
    (hbad : ¬ ∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj h))) :
    haltedWalk s₁ f Good (t + 1) (Fin.snoc (α := fun _ => S) h x) - haltedWalk s₁ f Good t h =
      0 := by
  simp only [haltedWalk, Fin.init_snoc]
  rw [ite_eq_right (by simpa only [Fin.init_snoc] using hbad)]
  ring

/-- Applying `adaptive_random_walk_upper_bound` to `haltedWalk` along a Markov chain `P`. -/
private theorem haltedWalk_upper_bound {S : Type*} (P : MarkovChain S) (s₁ : S) (f : S → ℤ)
    (Good : S → Prop) {p q T : ℝ} {m M : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hq_half : q < 1 / 2) (hm : 2 ≤ m)
    (hT : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log m ≤ T)
    (hM : (M : ℝ) ≤ T / (2 * q))
    (hf_mem : ∀ c : S, Good c → ∀ x ∈ (P c).support, f x - f c ∈ ({-1, 0, 1} : Set ℤ))
    (hf_p : ∀ c : S, Good c →
      ((P c).toOuterMeasure {x | f x = f c + 1}).toReal +
        ((P c).toOuterMeasure {x | f x = f c - 1}).toReal ≤ p)
    (hf_q : ∀ c : S, Good c →
      ((P c).toOuterMeasure {x | f x = f c + 1}).toReal -
        ((P c).toOuterMeasure {x | f x = f c - 1}).toReal ≤ q) :
    ((protocolProcess P s₁ M).toOuterMeasure
        {h : Fin M → S | ∃ (t : ℕ) (ht : t ≤ M),
          T ≤ (haltedWalk s₁ f Good t (Fin.take t ht h) : ℝ)}).toReal ≤
      (m : ℝ) ^ (-4 : ℤ) := by
  classical
  rw [protocolProcess_eq_seqProcess]
  refine adaptive_random_walk_upper_bound (chainStep P s₁) (haltedWalk s₁ f Good)
    (haltedWalk_zero s₁ f Good Fin.elim0) hp hq hq_half hm hT hM ?_ ?_ ?_
  · intro t _ h _ x hx
    rw [chainStep_eq] at hx
    by_cases hgood : ∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj h))
    · rw [haltedWalk_snoc_sub_of_allGood s₁ f Good t h x hgood]
      have hgt : Good (trajState s₁ t h) := by
        simpa [show Fin.take t le_rfl h = h from funext fun _ => rfl] using hgood t le_rfl
      exact hf_mem (trajState s₁ t h) hgt x hx
    · rw [haltedWalk_snoc_sub_of_not_allGood s₁ f Good t h x hgood]
      simp
  · intro t _ h _
    rw [chainStep_eq]
    by_cases hgood : ∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj h))
    · have hgt : Good (trajState s₁ t h) := by
        simpa [show Fin.take t le_rfl h = h from funext fun _ => rfl] using hgood t le_rfl
      have hpos : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h + 1} =
          {x | f x = f (trajState s₁ t h) + 1} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        have hd := haltedWalk_snoc_sub_of_allGood s₁ f Good t h x hgood
        omega
      have hneg : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h - 1} =
          {x | f x = f (trajState s₁ t h) - 1} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        have hd := haltedWalk_snoc_sub_of_allGood s₁ f Good t h x hgood
        omega
      rw [hpos, hneg]
      exact hf_p (trajState s₁ t h) hgt
    · have hpos : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h + 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hd := haltedWalk_snoc_sub_of_not_allGood s₁ f Good t h x hgood
        omega
      have hneg : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h - 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hd := haltedWalk_snoc_sub_of_not_allGood s₁ f Good t h x hgood
        omega
      rw [hpos, hneg]
      simp [hp.le]
  · intro t _ h _
    rw [chainStep_eq]
    by_cases hgood : ∀ (j : ℕ) (hj : j ≤ t), Good (trajState s₁ j (Fin.take j hj h))
    · have hgt : Good (trajState s₁ t h) := by
        simpa [show Fin.take t le_rfl h = h from funext fun _ => rfl] using hgood t le_rfl
      have hpos : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h + 1} =
          {x | f x = f (trajState s₁ t h) + 1} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        have hd := haltedWalk_snoc_sub_of_allGood s₁ f Good t h x hgood
        omega
      have hneg : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h - 1} =
          {x | f x = f (trajState s₁ t h) - 1} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        have hd := haltedWalk_snoc_sub_of_allGood s₁ f Good t h x hgood
        omega
      rw [hpos, hneg]
      exact hf_q (trajState s₁ t h) hgt
    · have hpos : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h + 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hd := haltedWalk_snoc_sub_of_not_allGood s₁ f Good t h x hgood
        omega
      have hneg : {x | haltedWalk s₁ f Good (t + 1) (Fin.snoc h x) =
            haltedWalk s₁ f Good t h - 1} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hd := haltedWalk_snoc_sub_of_not_allGood s₁ f Good t h x hgood
        omega
      rw [hpos, hneg]
      simp [hq.le]

/-! ### Standing-regime arithmetic helpers -/

private theorem sub_one_pos_of_ge_1000 {n : ℕ} (hn : 1000 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem div_sub_one_le_1000_999 {n : ℕ} (hn : 1000 ≤ n) :
    (n : ℝ) / ((n : ℝ) - 1) ≤ 1000 / 999 := by
  rw [div_le_iff₀ (sub_one_pos_of_ge_1000 hn)]
  have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- From `n ≥ 1000`, `k ≥ 805`, and `k ≤ √n / (220000 log n)`, deduce the smallness hypothesis
of Lemma 3.1 (`2641 √(log n / n) ≤ 1 / 24`). -/
theorem small_sqrt_log_div_of_k_upper {n k : ℕ} (hn : 1000 ≤ n) (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤ Real.sqrt (n : ℝ) / (220000 * Real.log (n : ℝ))) :
    (20 * 132 + 1 : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 24 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hmul : (k : ℝ) * (220000 * Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hk_upper
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
      Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  have hlog_div : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / (220000 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity)]
    nlinarith
  have hk_inv : 1 / (220000 * (k : ℝ)) ≤ 1 / (220000 * 805 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hle := hsqrt_le.trans (hlog_div.trans hk_inv)
  linarith

private theorem k_mul_sqrt_log_div_le {n k : ℕ} (hn : 1000 ≤ n) (hk : 1 ≤ k)
    (hk_upper : (k : ℝ) ≤ Real.sqrt (n : ℝ) / (220000 * Real.log (n : ℝ))) :
    (k : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 220000 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmul : (k : ℝ) * (220000 * Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hk_upper
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤
      Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  calc (k : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      ≤ (k : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hk_pos.le
    _ ≤ 1 / 220000 := by
        rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num)]
        linarith

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3** (`arXiv:2505.02765`):
for any fixed opinion `i : Fin k` and time `t₀ ≤ n²`, under the standing regime
`n ≥ 1000`, `k ≥ 805`, `k ≤ √n / (220000 log n)` and any initial configuration `c₀` with
`u(0) = 0`, the probability that `x_i(t₀) ≤ 3n / (2k)` and `x_i` reaches `2n / k` within
`M ≤ kn / 25` additional interactions is at most `2 n⁻²` (in fact `2 n⁻⁴`). -/
theorem lemma_xone {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    (i : Fin k) (t₀ : ℕ) (ht₀ : t₀ ≤ Fintype.card V ^ 2)
    (M : ℕ) (hM : (M : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / 25) :
    ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
        {h | (opinionCount (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) i : ℝ) ≤
              3 * (Fintype.card V : ℝ) / (2 * (k : ℝ)) ∧
            ∃ (s : ℕ) (hs : s ≤ M),
              2 * (Fintype.card V : ℝ) / (k : ℝ) ≤
                (opinionCount (trajState c₀ (t₀ + s)
                  (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) i : ℝ)}).toReal ≤
      2 * (Fintype.card V : ℝ) ^ (-2 : ℤ) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_ge_1000 hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := (le_div_iff₀ (by positivity)).mp hk_upper
    nlinarith
  have hM_le_n2 : M ≤ n ^ 2 := by
    have hk_le_n : (k : ℝ) ≤ n := by
      have hsq : Real.sqrt (n : ℝ) ≤ n := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith
      exact hk_le_sqrt.trans hsq
    have hMR : (M : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast hMR
  have htM_le_n4 : t₀ + M ≤ n ^ 4 := by
    have h1 : t₀ + M ≤ 2 * n ^ 2 := by omega
    have hnsq : 2 ≤ n ^ 2 := by nlinarith
    have h2 : 2 * n ^ 2 ≤ n ^ 4 :=
      (Nat.mul_le_mul_right (n ^ 2) hnsq).trans_eq (by ring)
    omega
  set E : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | (opinionCount (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) i : ℝ) ≤
          3 * (n : ℝ) / (2 * (k : ℝ)) ∧
        ∃ (s : ℕ) (hs : s ≤ M),
          2 * (n : ℝ) / (k : ℝ) ≤
            (opinionCount (trajState c₀ (t₀ + s)
              (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) i : ℝ)}
  set BadU : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | ∃ (t : ℕ) (ht : t ≤ t₀ + M),
      undecidedUpperBound n k ≤ (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ)}
  set E_good : Set (Fin (t₀ + M) → (V → Option (Fin k))) := E \ BadU
  have hsub_union : E ⊆ BadU ∪ E_good := fun h hh => by
    by_cases hbu : h ∈ BadU
    · exact Or.inl hbu
    · exact Or.inr ⟨hh, hbu⟩
  have hbadU : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure BadU).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) :=
    undecided_count_upper_bound_all_steps (by omega) (by omega)
      (small_sqrt_log_div_of_k_upper hn hk hk_upper) c₀ hc₀ (t₀ + M) htM_le_n4
  let GoodX (c : V → Option (Fin k)) : Prop :=
    (undecidedCount c : ℝ) ≤ undecidedUpperBound n k ∧
      (opinionCount c i : ℝ) < 2 * (n : ℝ) / (k : ℝ)
  set p := (5 : ℝ) / (k : ℝ)
  set q := (25 / 4 : ℝ) / (k : ℝ) ^ 2
  set T := (n : ℝ) / (2 * (k : ℝ))
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hq_half : q < 1 / 2 := by
    dsimp only [q]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hT_cond : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log (n : ℝ) ≤ T := by
    have hpq : (p - q ^ 2) / (2 * q) ≤ (2 / 5 : ℝ) * (k : ℝ) := by
      have h1 : (p - q ^ 2) / (2 * q) ≤ p / (2 * q) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg q]) (by positivity)
      have h2 : p / (2 * q) = (2 / 5 : ℝ) * (k : ℝ) := by
        dsimp only [p, q]; field_simp [hk_pos.ne']; ring
      linarith
    have hbr : (p - q ^ 2) / (2 * q) + 2 / 3 ≤ (1 / 2 : ℝ) * (k : ℝ) := by linarith
    have hk_sq : (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / 220000 ^ 2 := by
      have h1 := (le_div_iff₀ (by positivity)).mp hk_upper
      have hsq : ((k : ℝ) * (220000 * Real.log (n : ℝ))) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [Real.sq_sqrt hn_pos.le] at hsq
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlog_le : 16 * (k : ℝ) * Real.log (n : ℝ) ≤ T := by
      dsimp only [T]
      rw [le_div_iff₀ (by positivity)]
      have h32 : 32 * (k : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
        have h2 : (k : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
          calc (k : ℝ) ^ 2 * Real.log (n : ℝ)
              = (k : ℝ) ^ 2 * (Real.log (n : ℝ) * 1) := by ring
            _ ≤ (k : ℝ) ^ 2 * (Real.log (n : ℝ) * Real.log (n : ℝ)) := by
                gcongr; linarith
            _ = (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
        nlinarith
      linarith [show 16 * (k : ℝ) * Real.log (n : ℝ) * (2 * (k : ℝ)) =
        32 * (k : ℝ) ^ 2 * Real.log (n : ℝ) by ring]
    have hstep : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log (n : ℝ) ≤
        32 * ((1 / 2 : ℝ) * (k : ℝ)) * Real.log (n : ℝ) := by gcongr
    linarith
  have hM_le_T : (M : ℝ) ≤ T / (2 * q) := by
    have heq : T / (2 * q) = (k : ℝ) * (n : ℝ) / 25 := by
      dsimp only [T, q]; field_simp [hk_pos.ne']; ring
    rwa [heq]
  have hEgood_le : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure E_good).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) := by
    refine usdProcess_add_toOuterMeasure_le (by omega) k c₀ t₀ M E_good
      (fun s₁ => {h₂ : Fin M → (V → Option (Fin k)) |
        ∃ (t : ℕ) (ht : t ≤ M),
          T ≤ (haltedWalk s₁ (fun c => (opinionCount c i : ℤ)) GoodX t (Fin.take t ht h₂) : ℝ)})
      (by positivity) ?_ ?_
    · intro h₁ h₂ ⟨⟨hx0, hex⟩, hnotU⟩
      have hgoodU : ∀ (t : ℕ) (ht : t ≤ t₀ + M),
          (undecidedCount (trajState c₀ t (Fin.take t ht (trajAppend h₁ h₂))) : ℝ) ≤
            undecidedUpperBound n k := by
        intro t ht
        by_contra hlt
        push Not at hlt
        exact hnotU ⟨t, ht, hlt.le⟩
      have hx0' : (opinionCount (trajState c₀ t₀ h₁) i : ℝ) ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) := by
        simpa [take_trajAppend_left] using hx0
      have hex' : ∃ s : ℕ, ∃ hs : s ≤ M,
          2 * (n : ℝ) / (k : ℝ) ≤
            (opinionCount (trajState (trajState c₀ t₀ h₁) s (Fin.take s hs h₂)) i : ℝ) := by
        obtain ⟨s, hs, hxs⟩ := hex
        refine ⟨s, hs, ?_⟩
        rwa [trajState_take_trajAppend] at hxs
      let s₀ := Nat.find hex'
      obtain ⟨hs₀M, hxs₀⟩ := Nat.find_spec hex'
      refine ⟨s₀, hs₀M, ?_⟩
      have hallGood : ∀ (j : ℕ) (hj : j < s₀),
          GoodX (trajState (trajState c₀ t₀ h₁) j (Fin.take j (hj.le.trans hs₀M) h₂)) := by
        intro j hj
        have hnot := Nat.find_min hex' hj
        push Not at hnot
        have hjM : j ≤ M := hj.le.trans hs₀M
        have hlt_x := hnot hjM
        have hu_j := hgoodU (t₀ + j) (Nat.add_le_add_left hjM t₀)
        rw [trajState_take_trajAppend c₀ hjM h₁ h₂] at hu_j
        exact ⟨hu_j, hlt_x⟩
      rw [haltedWalk_eq_sub_of_allGood _ _ _ (Fin.take s₀ hs₀M h₂) (fun j hj => by
        have htk : Fin.take j hj.le (Fin.take s₀ hs₀M h₂) = Fin.take j (hj.le.trans hs₀M) h₂ :=
          funext fun _ => rfl
        rw [htk]
        exact hallGood j hj)]
      push_cast
      dsimp only [T]
      have hfr : 2 * (n : ℝ) / (k : ℝ) - 3 * (n : ℝ) / (2 * (k : ℝ)) =
          (n : ℝ) / (2 * (k : ℝ)) := by ring
      linarith
    · intro s₁
      rw [usdProcess_eq_protocolProcess]
      refine haltedWalk_upper_bound (usdChain V (by omega) k) s₁ (fun c => (opinionCount c i : ℤ))
        GoodX hp_pos hq_pos hq_half (by omega) hT_cond hM_le_T ?_ ?_ ?_
      · intro c _ x hx
        exact opinionCount_step_mem (by omega) c i hx
      · intro c hc
        rw [opinionCount_prob_inc (by omega) c i, opinionCount_prob_dec (by omega) c i]
        have hsum_eq :
            2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) +
              2 * (opinionCount c i : ℝ) *
                ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ)) /
                ((n : ℝ) * ((n : ℝ) - 1)) =
            2 * (opinionCount c i : ℝ) * ((n : ℝ) - (opinionCount c i : ℝ)) /
              ((n : ℝ) * ((n : ℝ) - 1)) := by ring
        rw [hsum_eq]
        have hxi_nn : (0 : ℝ) ≤ opinionCount c i := Nat.cast_nonneg _
        have hxi_le : (opinionCount c i : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := hc.2.le
        have hn_sub : (n : ℝ) - (opinionCount c i : ℝ) ≤ (n : ℝ) := by linarith
        have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 5 / 4 := by
          rw [div_le_iff₀ hn1_pos]
          have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        calc 2 * (opinionCount c i : ℝ) * ((n : ℝ) - (opinionCount c i : ℝ)) /
              ((n : ℝ) * ((n : ℝ) - 1))
            ≤ 2 * (2 * (n : ℝ) / (k : ℝ)) * (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have h1 : 2 * (opinionCount c i : ℝ) ≤ 2 * (2 * (n : ℝ) / (k : ℝ)) := by linarith
              have hnu_nn : 0 ≤ (n : ℝ) - (opinionCount c i : ℝ) := by
                have := opinionCount_le_card c i
                have : (opinionCount c i : ℝ) ≤ n := by exact_mod_cast this
                linarith
              exact mul_le_mul h1 hn_sub hnu_nn (by positivity)
          _ = (4 / (k : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
              field_simp [hn_pos.ne', hn1_pos.ne']; ring
          _ ≤ (4 / (k : ℝ)) * (5 / 4) := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = p := by dsimp only [p]; ring
      · intro c hc
        rw [opinionCount_prob_inc (by omega) c i, opinionCount_prob_dec (by omega) c i]
        have hdiff_eq :
            2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) -
              2 * (opinionCount c i : ℝ) *
                ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ)) /
                ((n : ℝ) * ((n : ℝ) - 1)) =
            2 * (opinionCount c i : ℝ) *
              (2 * (undecidedCount c : ℝ) - (n : ℝ) + (opinionCount c i : ℝ)) /
              ((n : ℝ) * ((n : ℝ) - 1)) := by ring
        rw [hdiff_eq]
        set B := 2 * (undecidedCount c : ℝ) - (n : ℝ) + (opinionCount c i : ℝ)
        by_cases hB : B ≤ 0
        · have hnonpos : 2 * (opinionCount c i : ℝ) * B / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB) (by positivity)
          exact hnonpos.trans hq_pos.le
        · push Not at hB
          have hB_le : B ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) + 20 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 +
              2 * (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            have hu := hc.1
            have hx := hc.2.le
            have hu2 := two_mul_undecidedUpperBound_sub_card n k
            have hfr : -(n : ℝ) / (2 * (k : ℝ)) + 2 * (n : ℝ) / (k : ℝ) =
                3 * (n : ℝ) / (2 * (k : ℝ)) := by ring
            dsimp only [B]
            linarith
          have hxi_le : (opinionCount c i : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := hc.2.le
          have hsqrt_eq := sqrt_mul_log_eq (by omega : 150 ≤ n)
          have h1 : 2 * (opinionCount c i : ℝ) * B / ((n : ℝ) * ((n : ℝ) - 1)) ≤
              ((n : ℝ) / ((n : ℝ) - 1)) *
                ((6 + 80 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
                  8 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
                    Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) / (k : ℝ) ^ 2) := by
            have hnum : 2 * (opinionCount c i : ℝ) * B ≤
                2 * (2 * (n : ℝ) / (k : ℝ)) *
                  (3 * (n : ℝ) / (2 * (k : ℝ)) + 20 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 +
                    2 * (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
              mul_le_mul (by linarith) hB_le hB.le (by positivity)
            refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
            rw [hsqrt_eq]
            have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hn_pos.ne', hn1_pos.ne', hk_pos.ne', hk1_ne]
            ring
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have hterm1 : 80 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 10 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hterm2 : 8 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
              Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 10 := by
            have hks := k_mul_sqrt_log_div_le hn (by omega) hk_upper
            linarith
          have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 1000 / 999 := div_sub_one_le_1000_999 hn
          refine h1.trans ?_
          have hpar : (6 + 80 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
              8 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
                Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) / (k : ℝ) ^ 2 ≤
              (62 / 10 : ℝ) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hmul := mul_le_mul hfrac hpar (by positivity) (by norm_num)
          refine hmul.trans ?_
          dsimp only [q]
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsum : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure E).toReal ≤
      ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure BadU).toReal +
        ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure E_good).toReal := by
    have h1 := (MeasureTheory.measure_mono hsub_union).trans
      (MeasureTheory.measure_union_le (μ := (usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure)
        BadU E_good)
    exact ENNReal.toReal_le_add h1 (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hpow : (n : ℝ) ^ (-4 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact zpow_le_zpow_right₀ hn1 (by omega)
  linarith

/-! ### Lemma 3.4 and parameterized phase bound -/

private theorem trajState_take_eq {S : Type*} (s₀ : S) {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hab : a = b) (h : Fin N → S) :
    trajState s₀ a (Fin.take a ha h) = trajState s₀ b (Fin.take b hb h) := by
  subst hab
  rfl

private theorem usdProcess_toOuterMeasure_cast {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (c₀ : V → Option (Fin k)) {N₁ N₂ : ℕ} (heq : N₁ = N₂)
    (E : Set (Fin N₁ → (V → Option (Fin k)))) :
    ((usdProcess V hn k c₀ N₁).toOuterMeasure E).toReal =
      ((usdProcess V hn k c₀ N₂).toOuterMeasure
        ((fun h u => h (Fin.cast heq u)) ⁻¹' E)).toReal := by
  subst heq
  have hid : (fun (h : Fin N₁ → (V → Option (Fin k))) (u : Fin N₁) => h (Fin.cast rfl u)) = id :=
    funext fun _ => funext fun _ => rfl
  rw [hid, Set.preimage_id]

private theorem deltas_hT_cond {n k : ℕ} (hn : 1000 ≤ n) (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤ Real.sqrt (n : ℝ) / (220000 * Real.log (n : ℝ)))
    {α c_q : ℝ} (hcq_lo : 7 / 2 ≤ c_q)
    (hα_lo : 20 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ α) :
    32 * (((9 : ℝ) / (k : ℝ) - (c_q * α / ((n : ℝ) * (k : ℝ))) ^ 2) /
        (2 * (c_q * α / ((n : ℝ) * (k : ℝ)))) + 2 / 3) *
      Real.log ((n ^ 2 : ℕ) : ℝ) ≤ α / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  set p := (9 : ℝ) / (k : ℝ)
  set q := c_q * α / ((n : ℝ) * (k : ℝ))
  have hq_pos : 0 < q := by positivity
  have hlog_sq : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [hlog_sq]
  have hpq : (p - q ^ 2) / (2 * q) ≤ 9 * (n : ℝ) / (7 * α) := by
    have h1 : (p - q ^ 2) / (2 * q) ≤ p / (2 * q) :=
      div_le_div_of_nonneg_right (by linarith [sq_nonneg q]) (by positivity)
    have h2 : p / (2 * q) = 9 * (n : ℝ) / (2 * c_q * α) := by
      dsimp only [p, q]; field_simp [hk_pos.ne', hn_pos.ne', hα_pos.ne']
    have h3 : 9 * (n : ℝ) / (2 * c_q * α) ≤ 9 * (n : ℝ) / (7 * α) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact h1.trans (h2.le.trans h3)
  have hlog_small : Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 1000 := by
    have h1 := (le_div_iff₀ (by positivity)).mp hk_upper
    have hlog_le_sq : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) / 1000 := by nlinarith
    have hsqrt_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hterm1 : 64 * (9 * (n : ℝ) / (7 * α)) * Real.log (n : ℝ) ≤ (9 / 20 : ℝ) * α := by
    have hsq : 400 * ((n : ℝ) * Real.log (n : ℝ)) ≤ α ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hα_lo 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    rw [show 64 * (9 * (n : ℝ) / (7 * α)) * Real.log (n : ℝ) =
        (576 * (n : ℝ) * Real.log (n : ℝ)) / (7 * α) by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hterm2 : 64 * (2 / 3 : ℝ) * Real.log (n : ℝ) ≤ (1 / 20 : ℝ) * α := by nlinarith
  have hstep : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * (2 * Real.log (n : ℝ)) ≤
      64 * (9 * (n : ℝ) / (7 * α)) * Real.log (n : ℝ) +
        64 * (2 / 3 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (p - q ^ 2) / (2 * q) + 2 / 3 ≤ 9 * (n : ℝ) / (7 * α) + 2 / 3 := by linarith
    nlinarith
  linarith

private theorem deltas_step_p_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k) {α : ℝ}
    (hα_hi : α ≤ (Fintype.card V : ℝ) / (4 * (k : ℝ)))
    {i j : Fin k} (hij : i ≠ j) (c : V → Option (Fin k))
    (hdiff : ∀ a b : Fin k, (opinionDiff c a b : ℝ) < α) :
    ((usdChain V (by omega) k c).toOuterMeasure
        {x | opinionDiff x i j = opinionDiff c i j + 1}).toReal +
      ((usdChain V (by omega) k c).toOuterMeasure
        {x | opinionDiff x i j = opinionDiff c i j - 1}).toReal ≤ (9 : ℝ) / (k : ℝ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_ge_1000 hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [opinionDiff_prob_inc (by omega) c hij, opinionDiff_prob_dec (by omega) c hij]
  have hsum_eq :
      (2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c j : ℝ) *
          ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1)) +
      (2 * (opinionCount c j : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c i : ℝ) *
          ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1)) =
      2 * ((opinionCount c i : ℝ) + (opinionCount c j : ℝ)) *
        ((n : ℝ) - (opinionCount c i : ℝ) - (opinionCount c j : ℝ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by ring
  rw [hsum_eq]
  have hxi : (opinionCount c i : ℝ) ≤ (n : ℝ) / (k : ℝ) + α :=
    opinionCount_le_card_div_add_of_diff_le (by omega) c (fun a b => (hdiff a b).le) i
  have hxj : (opinionCount c j : ℝ) ≤ (n : ℝ) / (k : ℝ) + α :=
    opinionCount_le_card_div_add_of_diff_le (by omega) c (fun a b => (hdiff a b).le) j
  have hsum_ij : (opinionCount c i : ℝ) + (opinionCount c j : ℝ) ≤ 4 * (n : ℝ) / (k : ℝ) := by
    have hfr : (n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) + 2 * ((n : ℝ) / (4 * (k : ℝ))) ≤
        4 * (n : ℝ) / (k : ℝ) := by
      have h1 : 4 * (n : ℝ) / (k : ℝ) -
          ((n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) + 2 * ((n : ℝ) / (4 * (k : ℝ)))) =
          3 * (n : ℝ) / (2 * (k : ℝ)) := by ring
      have hnn : 0 ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) := by positivity
      linarith
    linarith
  have hrem_nn : 0 ≤ (n : ℝ) - (opinionCount c i : ℝ) - (opinionCount c j : ℝ) := by
    have h1 := opinionCount_add_opinionCount_le_decided c hij
    have h2 : (opinionCount c i : ℝ) + (opinionCount c j : ℝ) + (undecidedCount c : ℝ) ≤
        (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) (undecidedCount c)]
  have hrem_le : (n : ℝ) - (opinionCount c i : ℝ) - (opinionCount c j : ℝ) ≤ (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (opinionCount c i),
      Nat.cast_nonneg (α := ℝ) (opinionCount c j)]
  have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 9 / 8 := by
    rw [div_le_iff₀ hn1_pos]
    have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc 2 * ((opinionCount c i : ℝ) + (opinionCount c j : ℝ)) *
        ((n : ℝ) - (opinionCount c i : ℝ) - (opinionCount c j : ℝ)) /
        ((n : ℝ) * ((n : ℝ) - 1))
      ≤ 2 * (4 * (n : ℝ) / (k : ℝ)) * (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (by linarith) hrem_le hrem_nn (by positivity)) (by positivity)
    _ = (8 / (k : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']; ring
    _ ≤ (8 / (k : ℝ)) * (9 / 8) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (9 : ℝ) / (k : ℝ) := by ring

private theorem deltas_step_q_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    {α c_q : ℝ} (hcq_lo : 7 / 2 ≤ c_q) (hα_pos : 0 < α)
    (hα_drift : (1000 / 999 : ℝ) * (31 / 10 + 4 * (k : ℝ) * α / (Fintype.card V : ℝ)) ≤ c_q)
    {i j : Fin k} (hij : i ≠ j) (c : V → Option (Fin k))
    (hu : (undecidedCount c : ℝ) ≤ undecidedUpperBound (Fintype.card V) k)
    (hd_nn_int : 0 ≤ opinionDiff c i j)
    (hdiff : ∀ a b : Fin k, (opinionDiff c a b : ℝ) < α) :
    ((usdChain V (by omega) k c).toOuterMeasure
        {x | opinionDiff x i j = opinionDiff c i j + 1}).toReal -
      ((usdChain V (by omega) k c).toOuterMeasure
        {x | opinionDiff x i j = opinionDiff c i j - 1}).toReal ≤
      c_q * α / ((Fintype.card V : ℝ) * (k : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_ge_1000 hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hq_pos : 0 < c_q * α / ((n : ℝ) * (k : ℝ)) := by positivity
  rw [opinionDiff_prob_inc (by omega) c hij, opinionDiff_prob_dec (by omega) c hij]
  have hdiff_eq :
      (2 * (opinionCount c i : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c j : ℝ) *
          ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1)) -
      (2 * (opinionCount c j : ℝ) * (undecidedCount c : ℝ) +
        2 * (opinionCount c i : ℝ) *
          ((n : ℝ) - (undecidedCount c : ℝ) - (opinionCount c i : ℝ) -
            (opinionCount c j : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1)) =
      2 * (opinionDiff c i j : ℝ) *
        (2 * (undecidedCount c : ℝ) - (n : ℝ) + (opinionCount c i : ℝ) +
          (opinionCount c j : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [opinionDiff_eq_sub]; push_cast; ring
  rw [hdiff_eq]
  set B := 2 * (undecidedCount c : ℝ) - (n : ℝ) + (opinionCount c i : ℝ) +
    (opinionCount c j : ℝ)
  have hd_nn : (0 : ℝ) ≤ (opinionDiff c i j : ℝ) := by exact_mod_cast hd_nn_int
  by_cases hB : B ≤ 0
  · have hnonpos : 2 * (opinionDiff c i j : ℝ) * B / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB) (by positivity)
    exact hnonpos.trans hq_pos.le
  · push Not at hB
    have hxi : (opinionCount c i : ℝ) ≤ (n : ℝ) / (k : ℝ) + α :=
      opinionCount_le_card_div_add_of_diff_le (by omega) c (fun a b => (hdiff a b).le) i
    have hxj : (opinionCount c j : ℝ) ≤ (n : ℝ) / (k : ℝ) + α :=
      opinionCount_le_card_div_add_of_diff_le (by omega) c (fun a b => (hdiff a b).le) j
    have hB_le : B ≤ 3 * (n : ℝ) / (2 * (k : ℝ)) + 20 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 +
        2 * (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 2 * α := by
      have hu2 := two_mul_undecidedUpperBound_sub_card n k
      have hfr : -(n : ℝ) / (2 * (k : ℝ)) + (n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) =
          3 * (n : ℝ) / (2 * (k : ℝ)) := by ring
      dsimp only [B]
      linarith
    have hd_le : (opinionDiff c i j : ℝ) ≤ α := (hdiff i j).le
    have hsqrt_eq := sqrt_mul_log_eq (by omega : 150 ≤ n)
    have h1 : 2 * (opinionDiff c i j : ℝ) * B / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        (α / ((n : ℝ) * (k : ℝ))) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (3 + 40 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
            4 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
              Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            4 * (k : ℝ) * α / (n : ℝ))) := by
      have hnum : 2 * (opinionDiff c i j : ℝ) * B ≤
          2 * α * (3 * (n : ℝ) / (2 * (k : ℝ)) + 20 * (n : ℝ) / ((k : ℝ) - 1) ^ 2 +
            2 * (20 * 132 + 1 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 2 * α) :=
        mul_le_mul (by linarith) hB_le hB.le (by positivity)
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
      rw [hsqrt_eq]
      field_simp [hn_pos.ne', hn1_pos.ne', hk_pos.ne', hk1_pos.ne']
      ring
    have hterm1 : 40 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hterm2 : 4 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 20 := by
      have hks := k_mul_sqrt_log_div_le hn (by omega) hk_upper
      linarith
    have hfrac : (n : ℝ) / ((n : ℝ) - 1) ≤ 1000 / 999 := div_sub_one_le_1000_999 hn
    have hcoef : ((n : ℝ) / ((n : ℝ) - 1)) *
        (3 + 40 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
          4 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
            Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
          4 * (k : ℝ) * α / (n : ℝ)) ≤ c_q := by
      have hpar : 3 + 40 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
          4 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
            Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
          4 * (k : ℝ) * α / (n : ℝ) ≤
          31 / 10 + 4 * (k : ℝ) * α / (n : ℝ) := by linarith
      exact (mul_le_mul hfrac hpar (by positivity) (by norm_num)).trans hα_drift
    refine h1.trans ?_
    calc (α / ((n : ℝ) * (k : ℝ))) * (((n : ℝ) / ((n : ℝ) - 1)) *
          (3 + 40 * (k : ℝ) / ((k : ℝ) - 1) ^ 2 +
            4 * (20 * 132 + 1 : ℝ) * (k : ℝ) *
              Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) +
            4 * (k : ℝ) * α / (n : ℝ)))
        ≤ (α / ((n : ℝ) * (k : ℝ))) * c_q :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = c_q * α / ((n : ℝ) * (k : ℝ)) := by ring

/-- Parameterized phase bound for pairwise opinion differences conditioned on `u(t)` staying below
`undecidedUpperBound n k`.
Setting `c_q = 6` yields Lemma 3.4 (`M ≤ kn / 24`); setting `c_q = 7 / 2` yields the tightened
phase length `M ≤ kn / 14` used in the main theorem induction. -/
theorem deltas_phase_bound_given_goodU {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    (c₀ : V → Option (Fin k))
    {α c_q : ℝ} (hcq_lo : 7 / 2 ≤ c_q) (hcq_hi : c_q ≤ 6)
    (hα_lo : 20 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ α)
    (hα_hi : α ≤ (Fintype.card V : ℝ) / (4 * (k : ℝ)))
    (hα_drift : (1000 / 999 : ℝ) * (31 / 10 + 4 * (k : ℝ) * α / (Fintype.card V : ℝ)) ≤ c_q)
    (t₀ M : ℕ) (hM : (M : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / (4 * c_q)) :
    ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
        {h | (∀ (t : ℕ) (ht : t ≤ t₀ + M),
                (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤
                  undecidedUpperBound (Fintype.card V) k) ∧
              (∀ a b : Fin k,
                (opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) a b : ℝ) ≤
                  α / 2) ∧
              (∃ (s : ℕ) (hs : s ≤ M), ∃ a b : Fin k,
                α ≤ (opinionDiff (trajState c₀ (t₀ + s)
                  (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ))}).toReal ≤
      (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (-6 : ℤ) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge : (805 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
  set p := (9 : ℝ) / (k : ℝ)
  set q := c_q * α / ((n : ℝ) * (k : ℝ))
  set T := α / 2
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hq_half : q < 1 / 2 := by
    dsimp only [q]
    have h1 : c_q * α ≤ 6 * ((n : ℝ) / (4 * (k : ℝ))) :=
      mul_le_mul hcq_hi hα_hi hα_pos.le (by norm_num)
    have h2 : c_q * α / ((n : ℝ) * (k : ℝ)) ≤ 6 / (4 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : c_q * α * (4 * (k : ℝ) ^ 2) ≤
          6 * ((n : ℝ) / (4 * (k : ℝ))) * (4 * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have heq : 6 * ((n : ℝ) / (4 * (k : ℝ))) * (4 * (k : ℝ) ^ 2) = 6 * ((n : ℝ) * (k : ℝ)) := by
        field_simp [hk_pos.ne']
      linarith
    have h3 : 6 / (4 * (k : ℝ) ^ 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_of_le_of_lt h2 h3
  have hT_cond : 32 * ((p - q ^ 2) / (2 * q) + 2 / 3) * Real.log ((n ^ 2 : ℕ) : ℝ) ≤ T :=
    deltas_hT_cond hn hk hk_upper hcq_lo hα_lo
  set m₀ : ℕ := Nat.floor (α / 2)
  have hm₀_le : (m₀ : ℝ) ≤ α / 2 := Nat.floor_le (by positivity)
  set GoodEvent : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | (∀ (t : ℕ) (ht : t ≤ t₀ + M),
            (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤ undecidedUpperBound n k) ∧
          (∀ a b : Fin k,
            (opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) a b : ℝ) ≤
              α / 2) ∧
          (∃ (s : ℕ) (hs : s ≤ M), ∃ a b : Fin k,
            α ≤ (opinionDiff (trajState c₀ (t₀ + s)
              (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ))}
  let GoodDelta (i j : Fin k) (c : V → Option (Fin k)) : Prop :=
    (undecidedCount c : ℝ) ≤ undecidedUpperBound n k ∧
      0 ≤ opinionDiff c i j ∧
      ∀ a b : Fin k, (opinionDiff c a b : ℝ) < α
  let SliceBad (idx : (Fin k × Fin k) × Fin M) : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | idx.1.1 ≠ idx.1.2 ∧
      ∃ (r : ℕ) (hr : idx.2.1 + r ≤ M),
        let h_start : Fin (t₀ + idx.2.1) → (V → Option (Fin k)) :=
          Fin.take (t₀ + idx.2.1) (Nat.add_le_add_left idx.2.isLt.le t₀) h
        let s₁ := trajState c₀ (t₀ + idx.2.1) h_start
        let h₂ : Fin (M - idx.2.1) → (V → Option (Fin k)) :=
          fun u => h ⟨t₀ + idx.2.1 + u.1, by omega⟩
        T ≤ (haltedWalk s₁ (fun c => opinionDiff c idx.1.1 idx.1.2)
          (GoodDelta idx.1.1 idx.1.2) r (Fin.take r (by omega) h₂) : ℝ)}
  -- Cover GoodEvent ∩ support by ⋃ idx, SliceBad idx
  have hcover : GoodEvent ∩ (usdProcess V (by omega) k c₀ (t₀ + M)).support ⊆
      ⋃ idx ∈ (Finset.univ : Finset ((Fin k × Fin k) × Fin M)), SliceBad idx := by
    intro h ⟨⟨hgoodU, hinit_diff, hex⟩, hsupp⟩
    have hex' : ∃ s : ℕ, ∃ hs : s ≤ M, ∃ a b : Fin k,
        α ≤ (opinionDiff (trajState c₀ (t₀ + s)
          (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ) := hex
    let s_min := Nat.find hex'
    obtain ⟨hs_min_le, i, j, hij_ge⟩ := Nat.find_spec hex'
    have hij : i ≠ j := by
      intro heq; subst heq
      simp only [opinionDiff_self, Int.cast_zero] at hij_ge
      linarith
    have hlt_before : ∀ (s : ℕ) (hs : s < s_min) (a b : Fin k),
        (opinionDiff (trajState c₀ (t₀ + s)
          (Fin.take (t₀ + s) (Nat.add_le_add_left (hs.le.trans hs_min_le) t₀) h)) a b : ℝ) < α := by
      intro s hs a b
      have hnot := Nat.find_min hex' hs
      push Not at hnot
      exact hnot (hs.le.trans hs_min_le) a b
    let S_low : Finset ℕ := (Finset.range (s_min + 1)).filter fun s =>
      if hs : s ≤ M then
        opinionDiff (trajState c₀ (t₀ + s)
          (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) i j ≤ (m₀ : ℤ)
      else False
    have h0_mem : 0 ∈ S_low := by
      simp only [S_low, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
        Nat.zero_le, ↓reduceDIte]
      have hd0 := hinit_diff i j
      have htake0 :
          trajState c₀ (t₀ + 0)
            (Fin.take (t₀ + 0) (Nat.add_le_add_left (Nat.zero_le M) t₀) h) =
          trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h) :=
        trajState_take_eq c₀ _ _ (Nat.add_zero t₀) h
      rw [htake0]
      set z := opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) i j
      by_cases hz : 0 ≤ z
      · have hzInt : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
        have hzNat : (z.toNat : ℝ) ≤ α / 2 := by
          rw [← Int.cast_natCast z.toNat, hzInt]
          exact hd0
        have hfl : z.toNat ≤ m₀ := Nat.le_floor hzNat
        omega
      · omega
    let d := S_low.max' ⟨0, h0_mem⟩
    have hd_mem : d ∈ S_low := Finset.max'_mem S_low ⟨0, h0_mem⟩
    have hd_lt_smin : d < s_min := by
      have hd_le : d ≤ s_min :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1)
      rcases lt_or_eq_of_le hd_le with hlt | heq
      · exact hlt
      · exfalso
        have hcond := (Finset.mem_filter.mp hd_mem).2
        split_ifs at hcond with hdM
        have hst := trajState_take_eq c₀ (Nat.add_le_add_left hdM t₀)
          (Nat.add_le_add_left hs_min_le t₀) (by omega) h
        rw [hst] at hcond
        have hcondR : (opinionDiff (trajState c₀ (t₀ + s_min)
            (Fin.take (t₀ + s_min) (Nat.add_le_add_left hs_min_le t₀) h)) i j : ℝ) ≤
            (m₀ : ℝ) := by
          exact_mod_cast hcond
        linarith
    have hd_lt_M : d < M := lt_of_lt_of_le hd_lt_smin hs_min_le
    have hd_eq_m0 :
        opinionDiff (trajState c₀ (t₀ + d)
          (Fin.take (t₀ + d) (Nat.add_le_add_left hd_lt_M.le t₀) h)) i j = (m₀ : ℤ) := by
      have hd_le : opinionDiff (trajState c₀ (t₀ + d)
          (Fin.take (t₀ + d) (Nat.add_le_add_left hd_lt_M.le t₀) h)) i j ≤ (m₀ : ℤ) := by
        have hcond := (Finset.mem_filter.mp hd_mem).2
        simpa only [hd_lt_M.le, ↓reduceDIte] using hcond
      have hd1_gt : (m₀ : ℤ) < opinionDiff (trajState c₀ (t₀ + (d + 1))
          (Fin.take (t₀ + (d + 1)) (Nat.add_le_add_left hd_lt_M t₀) h)) i j := by
        by_contra hle
        push Not at hle
        have hmem1 : d + 1 ∈ S_low := by
          simp only [S_low, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          split_ifs with hM1
          · exact hle
          · omega
        have hmax := Finset.le_max' S_low (d + 1) hmem1
        omega
      have hsupp_d1 : Fin.take (t₀ + d + 1) (by omega) h ∈
          (usdProcess V (by omega) k c₀ (t₀ + d + 1)).support := by
        have hmap := usdProcess_map_take (V := V) (by omega) k c₀
          (by omega : t₀ + d + 1 ≤ t₀ + M)
        rw [← hmap, PMF.support_map]
        exact Set.mem_image_of_mem _ hsupp
      have hstep_supp : trajState c₀ (t₀ + d + 1) (Fin.take (t₀ + d + 1) (by omega) h) ∈
          (usdChain V (by omega) k
            (trajState c₀ (t₀ + d)
              (Fin.take (t₀ + d) (Nat.add_le_add_left hd_lt_M.le t₀) h))).support := by
        have h1 := (mem_support_usdProcess_succ (by omega) hsupp_d1).2
        have hinit : Fin.init (Fin.take (t₀ + d + 1) (by omega) h) =
            Fin.take (t₀ + d) (Nat.add_le_add_left hd_lt_M.le t₀) h := funext fun _ => rfl
        rw [hinit] at h1
        rwa [trajState_succ]
      have hstep := opinionDiff_step_mem (by omega) _ hij hstep_supp
      have hst_eq :
          trajState c₀ (t₀ + (d + 1))
            (Fin.take (t₀ + (d + 1)) (Nat.add_le_add_left hd_lt_M t₀) h) =
          trajState c₀ (t₀ + d + 1) (Fin.take (t₀ + d + 1) (by omega) h) :=
        trajState_take_eq c₀ _ _ (by omega) h
      rw [hst_eq] at hd1_gt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
      rcases hstep with h1 | h1 | h1 <;> omega
    refine Set.mem_iUnion₂.mpr ⟨((i, j), ⟨d, hd_lt_M⟩), Finset.mem_univ _, hij, s_min - d,
      by dsimp only; omega, ?_⟩
    dsimp only
    set h_start := Fin.take (t₀ + d) (Nat.add_le_add_left hd_lt_M.le t₀) h
    set s₁ := trajState c₀ (t₀ + d) h_start
    let h₂ : Fin (M - d) → (V → Option (Fin k)) := fun u => h ⟨t₀ + d + u.1, by omega⟩
    have htraj_eq (u : ℕ) (hu : u ≤ M - d) :
        trajState s₁ u (Fin.take u hu h₂) =
          trajState c₀ (t₀ + (d + u)) (Fin.take (t₀ + (d + u)) (by omega) h) := by
      cases u with
      | zero =>
        simp only [trajState_zero, Nat.add_zero]
        rfl
      | succ m =>
        have h1 := trajState_take_eq c₀ (by omega : t₀ + (d + (m + 1)) ≤ t₀ + M)
          (by omega : (t₀ + d + m) + 1 ≤ t₀ + M) (by omega) h
        rw [h1, trajState_succ, trajState_succ]
        simp only [Fin.take, h₂]
        congr 1
    have hallGood : ∀ (u : ℕ) (hu : u < s_min - d),
        GoodDelta i j (trajState s₁ u (Fin.take u (hu.le.trans (by omega)) h₂)) := by
      intro u hu
      rw [htraj_eq u (hu.le.trans (by omega))]
      refine ⟨hgoodU (t₀ + (d + u)) (by omega), ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos u with rfl | hu_pos
        · have h0eq := trajState_take_eq c₀ (by omega : t₀ + (d + 0) ≤ t₀ + M)
            (Nat.add_le_add_left hd_lt_M.le t₀) (by omega) h
          rw [h0eq, hd_eq_m0]
          exact Nat.cast_nonneg m₀
        · have hnot_mem : d + u ∉ S_low := fun hm => by
            have := Finset.le_max' S_low (d + u) hm
            omega
          simp only [S_low, Finset.mem_filter, Finset.mem_range, not_and] at hnot_mem
          have hgt := hnot_mem (by omega)
          simp only [show d + u ≤ M by omega, ↓reduceDIte] at hgt
          omega
      · exact hlt_before (d + u) (by omega)
    rw [haltedWalk_eq_sub_of_allGood s₁ (fun c => opinionDiff c i j) (GoodDelta i j)
      (Fin.take (s_min - d) (by omega) h₂) (fun u hu => by
        have htk : Fin.take u hu.le (Fin.take (s_min - d) (by omega) h₂) =
            Fin.take u (hu.le.trans (by omega)) h₂ := funext fun _ => rfl
        rw [htk]
        exact hallGood u hu)]
    rw [htraj_eq (s_min - d) (by omega)]
    have hst_final :
        trajState c₀ (t₀ + (d + (s_min - d)))
          (Fin.take (t₀ + (d + (s_min - d))) (by omega) h) =
        trajState c₀ (t₀ + s_min)
          (Fin.take (t₀ + s_min) (Nat.add_le_add_left hs_min_le t₀) h) :=
      trajState_take_eq c₀ _ _ (by omega) h
    rw [hst_final]
    have hs1_diff : opinionDiff s₁ i j = (m₀ : ℤ) := hd_eq_m0
    rw [hs1_diff]
    push_cast
    dsimp only [T]
    linarith
  -- Bound each SliceBad idx by n ^ (-8) via Markov suffix property + haltedWalk_upper_bound
  have hslice_le (idx : (Fin k × Fin k) × Fin M) :
      ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure (SliceBad idx)).toReal ≤
        (n : ℝ) ^ (-8 : ℤ) := by
    rcases idx with ⟨⟨i, j⟩, ⟨d, hdM⟩⟩
    by_cases hij : i = j
    · have hempty : SliceBad ((i, j), ⟨d, hdM⟩) = ∅ := by
        ext h; simp [SliceBad, hij]
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    have heq_len : t₀ + M = (t₀ + d) + (M - d) := by omega
    let castFun : (Fin ((t₀ + d) + (M - d)) → (V → Option (Fin k))) →
        (Fin (t₀ + M) → (V → Option (Fin k))) := fun h u => h (Fin.cast heq_len u)
    rw [usdProcess_toOuterMeasure_cast (by omega) k c₀ heq_len (SliceBad ((i, j), ⟨d, hdM⟩))]
    have hMd_le : ((M - d : ℕ) : ℝ) ≤ T / (2 * q) := by
      have heq_T : T / (2 * q) = (k : ℝ) * (n : ℝ) / (4 * c_q) := by
        dsimp only [T, q]; field_simp [hk_pos.ne', hn_pos.ne', hα_pos.ne']; ring
      rw [heq_T]
      have hle : ((M - d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M d
      exact hle.trans hM
    have hpow8 : ((n ^ 2 : ℕ) : ℝ) ^ (-4 : ℤ) = (n : ℝ) ^ (-8 : ℤ) := by
      rw [Nat.cast_pow, ← zpow_natCast, ← zpow_mul]; norm_num
    rw [← hpow8]
    refine usdProcess_add_toOuterMeasure_le (by omega) k c₀ (t₀ + d) (M - d)
      (castFun ⁻¹' SliceBad ((i, j), ⟨d, hdM⟩))
      (fun s₁ => {h₂ : Fin (M - d) → (V → Option (Fin k)) |
        ∃ (r : ℕ) (hr : r ≤ M - d),
          T ≤ (haltedWalk s₁ (fun c => opinionDiff c i j) (GoodDelta i j) r
            (Fin.take r hr h₂) : ℝ)})
      (by positivity) ?_ ?_
    · intro h₁ h₂ hh
      simp only [Set.mem_preimage, SliceBad, Set.mem_ofPred_eq] at hh
      obtain ⟨_, r, hr, hwalk⟩ := hh
      refine ⟨r, by omega, ?_⟩
      have hstart_eq :
          Fin.take (t₀ + d) (Nat.add_le_add_left hdM.le t₀) (castFun (trajAppend h₁ h₂)) = h₁ := by
        ext u
        simp only [Fin.take, castFun]
        have hidx : Fin.cast heq_len (Fin.castLE (Nat.add_le_add_left hdM.le t₀) u) =
            Fin.castAdd (M - d) u := by ext; simp
        rw [hidx, trajAppend_castAdd]
      have hsuf_eq :
          (fun u : Fin (M - d) => castFun (trajAppend h₁ h₂) ⟨t₀ + d + u.1, by omega⟩) = h₂ := by
        ext u
        simp only [castFun]
        have hidx : Fin.cast heq_len ⟨t₀ + d + u.1, by omega⟩ = Fin.natAdd (t₀ + d) u := by
          ext; simp
        rw [hidx, trajAppend_natAdd]
      exact by simpa only [hstart_eq, hsuf_eq] using hwalk
    · intro s₁
      rw [usdProcess_eq_protocolProcess]
      refine haltedWalk_upper_bound (usdChain V (by omega) k) s₁ (fun c => opinionDiff c i j)
        (GoodDelta i j) hp_pos hq_pos hq_half (by nlinarith) hT_cond hMd_le ?_ ?_ ?_
      · intro c _ x hx
        exact opinionDiff_step_mem (by omega) c hij hx
      · intro c hc
        exact deltas_step_p_bound hn hk hα_hi hij c hc.2.2
      · intro c hc
        exact deltas_step_q_bound hn hk hk_upper hcq_lo hα_pos hα_drift hij c hc.1 hc.2.1 hc.2.2
  -- Union bound over (Fin k × Fin k) × Fin M
  have heq_supp : (usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure GoodEvent =
      (usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
        (GoodEvent ∩ (usdProcess V (by omega) k c₀ (t₀ + M)).support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun h => ?_
    by_cases hs : h ∈ (usdProcess V (by omega) k c₀ (t₀ + M)).support
    · by_cases hg : h ∈ GoodEvent <;> simp [hg, hs]
    · have h0 := ((usdProcess V (by omega) k c₀ (t₀ + M)).apply_eq_zero_iff h).mpr hs
      by_cases hg : h ∈ GoodEvent <;> simp [hg, hs, h0]
  rw [heq_supp]
  have hunion :
      ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
        (GoodEvent ∩ (usdProcess V (by omega) k c₀ (t₀ + M)).support)).toReal ≤
      ((Fintype.card ((Fin k × Fin k) × Fin M) : ℝ)) * (n : ℝ) ^ (-8 : ℤ) := by
    calc ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure _).toReal
        ≤ ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
            (⋃ idx ∈ (Finset.univ : Finset ((Fin k × Fin k) × Fin M)), SliceBad idx)).toReal :=
          toOuterMeasure_toReal_mono _ hcover
      _ ≤ ∑ idx : (Fin k × Fin k) × Fin M,
            ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure (SliceBad idx)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _idx : (Fin k × Fin k) × Fin M, (n : ℝ) ^ (-8 : ℤ) :=
          Finset.sum_le_sum fun idx _ => hslice_le idx
      _ = (Fintype.card ((Fin k × Fin k) × Fin M) : ℝ) * (n : ℝ) ^ (-8 : ℤ) := by simp
  refine hunion.trans ?_
  have hcard : (Fintype.card ((Fin k × Fin k) × Fin M) : ℝ) = (k : ℝ) ^ 2 * (M : ℝ) := by
    simp [Fintype.card_prod, sq]
  rw [hcard]
  have hM_le_n2 : (M : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 := (le_div_iff₀ (by positivity)).mp hk_upper; nlinarith
    have hk_le_n : (k : ℝ) ≤ n :=
      hk_le_sqrt.trans ((Real.sqrt_le_left hn_pos.le).mpr (by nlinarith))
    have h4cq : (14 : ℝ) ≤ 4 * c_q := by linarith
    have h1 : (k : ℝ) * (n : ℝ) / (4 * c_q) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact hM.trans h1
  calc (k : ℝ) ^ 2 * (M : ℝ) * (n : ℝ) ^ (-8 : ℤ)
      ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-8 : ℤ) := by gcongr
    _ = (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) := by
        rw [mul_assoc, ← zpow_natCast (n : ℝ) 2, ← zpow_add₀ hn_pos.ne']
        norm_num

/-- **Lemma 3.4** (`arXiv:2505.02765`):
if at time `t₀ ≤ n k log² n` all pairwise opinion differences are at most `α / 2` (with
`20 √(n log n) ≤ α ≤ n / (4k)`), then within the next `M ≤ kn / 24` interactions, with
probability at least `1 - 2 k² / n²`, no pairwise difference reaches `α` (and consequently every
opinion count remains `≤ 3n / (2k)`). -/
theorem lemma_deltas {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 1000 ≤ Fintype.card V) {k : ℕ} (hk : 805 ≤ k)
    (hk_upper : (k : ℝ) ≤
      Real.sqrt (Fintype.card V : ℝ) / (220000 * Real.log (Fintype.card V : ℝ)))
    (c₀ : V → Option (Fin k)) (hc₀ : undecidedCount c₀ = 0)
    {α : ℝ}
    (hα_lo : 20 * Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ α)
    (hα_hi : α ≤ (Fintype.card V : ℝ) / (4 * (k : ℝ)))
    (t₀ : ℕ)
    (ht₀ : (t₀ : ℝ) ≤ (Fintype.card V : ℝ) * (k : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ 2)
    (M : ℕ) (hM : (M : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / 24) :
    ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure
        {h | (∀ a b : Fin k,
                (opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) a b : ℝ) ≤
                  α / 2) ∧
              (∃ (s : ℕ) (hs : s ≤ M), ∃ a b : Fin k,
                α ≤ (opinionDiff (trajState c₀ (t₀ + s)
                  (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ))}).toReal ≤
      2 * (k : ℝ) ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  set n := Fintype.card V
  have hn1000 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := five_lt_log_of_ge_150 (by omega)
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := (le_div_iff₀ (by positivity)).mp hk_upper; nlinarith
  have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := (Real.sqrt_le_left hn_pos.le).mpr (by nlinarith)
  have hk_le_n : (k : ℝ) ≤ n := hk_le_sqrt.trans hsq_le_n
  have hlog_le_n : Real.log (n : ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have htM_le_n4 : t₀ + M ≤ n ^ 4 := by
    have ht₀R : (t₀ : ℝ) ≤ (n : ℝ) ^ 4 / 2 := by
      have hkl : (k : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) / 220000 := by
        have := (le_div_iff₀ (by positivity)).mp hk_upper; linarith
      have h1 : (k : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hprod : ((k : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
            (Real.sqrt (n : ℝ) / 220000) * (n : ℝ) :=
          mul_le_mul hkl hlog_le_n (by linarith) (by positivity)
        have heq : (k : ℝ) * (Real.log (n : ℝ)) ^ 2 =
            ((k : ℝ) * Real.log (n : ℝ)) * Real.log (n : ℝ) := by ring
        rw [heq]
        nlinarith
      have h2 : (n : ℝ) * ((k : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤ (n : ℝ) ^ 3 := by
        calc (n : ℝ) * ((k : ℝ) * (Real.log (n : ℝ)) ^ 2)
            ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
          _ = (n : ℝ) ^ 3 := by ring
      have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 / 2 := by
        have hnsq : (2 : ℝ) ≤ n := by linarith
        calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := by ring
          _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (n : ℝ) ^ 4 / 2 := by ring
      have ht0_eq : (n : ℝ) * (k : ℝ) * (Real.log (n : ℝ)) ^ 2 =
          (n : ℝ) * ((k : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
      linarith
    have hMR : (M : ℝ) ≤ (n : ℝ) ^ 4 / 2 := by
      have h1 : (k : ℝ) * (n : ℝ) / 24 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 / 2 := by
        have hnsq : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := by ring
          _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (n : ℝ) ^ 4 / 2 := by ring
      linarith
    have hsumR : ((t₀ + M : ℕ) : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hsumR
  set E : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | (∀ a b : Fin k,
            (opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) a b : ℝ) ≤
              α / 2) ∧
          (∃ (s : ℕ) (hs : s ≤ M), ∃ a b : Fin k,
            α ≤ (opinionDiff (trajState c₀ (t₀ + s)
              (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ))}
  set BadU : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | ∃ (t : ℕ) (ht : t ≤ t₀ + M),
      undecidedUpperBound n k ≤ (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ)}
  set GoodPhase : Set (Fin (t₀ + M) → (V → Option (Fin k))) :=
    {h | (∀ (t : ℕ) (ht : t ≤ t₀ + M),
            (undecidedCount (trajState c₀ t (Fin.take t ht h)) : ℝ) ≤ undecidedUpperBound n k) ∧
          (∀ a b : Fin k,
            (opinionDiff (trajState c₀ t₀ (Fin.take t₀ (Nat.le_add_right t₀ M) h)) a b : ℝ) ≤
              α / 2) ∧
          (∃ (s : ℕ) (hs : s ≤ M), ∃ a b : Fin k,
            α ≤ (opinionDiff (trajState c₀ (t₀ + s)
              (Fin.take (t₀ + s) (Nat.add_le_add_left hs t₀) h)) a b : ℝ))}
  have hsub : E ⊆ BadU ∪ GoodPhase := fun h hh => by
    by_cases hbu : h ∈ BadU
    · exact Or.inl hbu
    · refine Or.inr ⟨?_, hh.1, hh.2⟩
      intro t ht
      by_contra hlt
      push Not at hlt
      exact hbu ⟨t, ht, hlt.le⟩
  have hbadU : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure BadU).toReal ≤
      (n : ℝ) ^ (-4 : ℤ) :=
    undecided_count_upper_bound_all_steps (by omega) (by omega)
      (small_sqrt_log_div_of_k_upper hn hk hk_upper) c₀ hc₀ (t₀ + M) htM_le_n4
  have hα_drift : (1000 / 999 : ℝ) * (31 / 10 + 4 * (k : ℝ) * α / (n : ℝ)) ≤ 6 := by
    have h4 : 4 * (k : ℝ) * α / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have h1 := (le_div_iff₀ (by positivity)).mp hα_hi
      linarith
    linarith
  have hphase : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure GoodPhase).toReal ≤
      (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) :=
    deltas_phase_bound_given_goodU hn hk hk_upper c₀ (by norm_num : (7 / 2 : ℝ) ≤ 6)
      le_rfl hα_lo hα_hi hα_drift t₀ M (by simpa [show (4 : ℝ) * 6 = 24 by norm_num] using hM)
  have hsum : ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure E).toReal ≤
      ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure BadU).toReal +
        ((usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure GoodPhase).toReal := by
    have h1 := (MeasureTheory.measure_mono hsub).trans
      (MeasureTheory.measure_union_le (μ := (usdProcess V (by omega) k c₀ (t₀ + M)).toOuterMeasure)
        BadU GoodPhase)
    exact ENNReal.toReal_le_add h1 (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hpow2 : (n : ℝ) ^ (-2 : ℤ) = 1 / (n : ℝ) ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
  have hp4 : (n : ℝ) ^ (-4 : ℤ) ≤ (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ (-4 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ hn1 (by omega)
    rw [hpow2] at h1
    exact h1.trans (div_le_div_of_nonneg_right hk1 (by positivity))
  have hp6 : (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ) ≤ (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ (-6 : ℤ) ≤ (n : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ hn1 (by omega)
    rw [hpow2] at h1
    calc (k : ℝ) ^ 2 * (n : ℝ) ^ (-6 : ℤ)
        ≤ (k : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
  have h2eq : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 + (k : ℝ) ^ 2 / (n : ℝ) ^ 2 =
      2 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
  linarith

end Papers.arxiv_2505_02765
