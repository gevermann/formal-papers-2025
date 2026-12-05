module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_21175.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Lower Bound for the `BestFirst` Heuristic

Formalization of Theorem 4.5 (`thm:bestfirst`, `main.tex:843-882`) of Alexander Dobler and Martin
Nöllenburg, *On Minimizing Wiggle in Stacked Area Charts* (`arXiv:2506.21175`): the greedy
`BestFirst` heuristic has approximation factor at least `Ω(n^(1/3))` for `Min-Σ|Prefixsum|`,
`1-WiggleMin`, and `Weighted-1-WiggleMin`.

## Main definitions

* `Papers.arxiv_2506_21175.IsBestFirstPrefSum`: greedy `BestFirst` condition for
  `Min-Σ|Prefixsum|` (`main.tex:844`).
* `Papers.arxiv_2506_21175.IsBestFirstOneWiggle`: greedy `BestFirst` condition for
  `1-WiggleMin` (`main.tex:844`).
* `Papers.arxiv_2506_21175.IsBestFirstWeightedOneWiggle`: greedy `BestFirst` condition for
  `Weighted-1-WiggleMin` (`main.tex:844`).
* `Papers.arxiv_2506_21175.bestFirstPrefSum` and `Papers.arxiv_2506_21175.bestFirstWiggle`:
  explicit hard instance families of size `n = 3m² + 2m³` (`main.tex:852-880`).
* `Papers.arxiv_2506_21175.bestFirstOptPerm`: explicit low-cost ordering `π*` (`main.tex:870`).

## Main results

* `Papers.arxiv_2506_21175.exists_bestFirstPrefSum`: every finite instance admits a `BestFirst`
  ordering (non-vacuity of the greedy condition).
* `Papers.arxiv_2506_21175.theorem_bestFirst_prefSum_lower_bound`,
  `Papers.arxiv_2506_21175.theorem_bestFirst_oneWiggle_lower_bound`, and
  `Papers.arxiv_2506_21175.theorem_bestFirst_weightedOneWiggle_lower_bound`: Theorem 4.5
  (`thm:bestfirst`, `main.tex:845-847`).
-/

public section

namespace Papers.arxiv_2506_21175

/-- A permutation `π` is produced by `BestFirst` on `Min-Σ|Prefixsum|` instance `S` if at each
step `i`, `π(i)` minimizes the next absolute prefix sum `|P^π_{i-1} + S(x)|` among all unchosen
elements `x` (`main.tex:844`). -/
def IsBestFirstPrefSum {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val →
    |prefixSum S π i.val + S (π i)| ≤ |prefixSum S π i.val + S (π j)|

/-- A permutation `π` is produced by `BestFirst` on `1-WiggleMin` instance `F` if at each step `i`,
`π(i)` minimizes the sum of absolute new wiggles among all unchosen series (`main.tex:844`). -/
def IsBestFirstOneWiggle {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val →
    ∑ t : Fin (ℓ - 1),
      |wiggle F π i.val t + (F (π i) ⟨t.val + 1, by omega⟩ - F (π i) ⟨t.val, by omega⟩)| ≤
    ∑ t : Fin (ℓ - 1),
      |wiggle F π i.val t + (F (π j) ⟨t.val + 1, by omega⟩ - F (π j) ⟨t.val, by omega⟩)|

/-- Incremental objective increase of appending time series `x` at step `i` in
`Weighted-1-WiggleMin` (`main.tex:844`): updates border `i - 1` (if `i > 0`) and adds border `i`. -/
noncomputable def weightedOneStepIncrease {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (x : Fin n) : ℝ :=
  ∑ t : Fin (ℓ - 1),
    let w := (F x ⟨t.val, by omega⟩ + F x ⟨t.val + 1, by omega⟩) / 4
    (if i.val = 0 then 0 else w * |wiggle F π i.val t|) +
      w * |wiggle F π i.val t + (F x ⟨t.val + 1, by omega⟩ - F x ⟨t.val, by omega⟩)|

/-- A permutation `π` is produced by `BestFirst` on `Weighted-1-WiggleMin` instance `F` if at each
step `i`, `π(i)` minimizes `weightedOneStepIncrease F π i x` among all unchosen `x`
(`main.tex:844`). -/
def IsBestFirstWeightedOneWiggle {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val →
    weightedOneStepIncrease F π i (π i) ≤ weightedOneStepIncrease F π i (π j)

/-- Helper: existence of a greedy ordering starting from any initial offset `c`. -/
private lemma exists_bestFirst_offset :
    ∀ (n : ℕ) (S : Fin n → ℝ) (c : ℝ),
      ∃ π : Equiv.Perm (Fin n),
        ∀ i j : Fin n, i.val ≤ j.val →
          |c + prefixSum S π i.val + S (π i)| ≤ |c + prefixSum S π i.val + S (π j)|
  | 0, _, _ => ⟨Equiv.refl _, fun i => i.elim0⟩
  | n + 1, S, c => by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
      (fun k => |c + S k|) Finset.univ_nonempty
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
    let S' : Fin n → ℝ := fun r => S (sw r.succ)
    obtain ⟨π', hπ'⟩ := exists_bestFirst_offset n S' (c + S k₀)
    let lift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun i => Fin.cases 0 (fun r => (π' r).succ) i
        invFun := fun i => Fin.cases 0 (fun r => (π'.symm r).succ) i
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun i => by cases i using Fin.cases <;> simp }
    let π : Equiv.Perm (Fin (n + 1)) := lift.trans sw
    have hπ0 : π 0 = k₀ := by simp [π, lift, sw]
    have hπ_succ (r : Fin n) : S (π r.succ) = S' (π' r) := by simp [π, lift, S']
    have hpref_succ (r : Fin n) : prefixSum S π r.succ.val = S k₀ + prefixSum S' π' r.val := by
      rw [prefixSum_eq_sum, prefixSum_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun j : Fin (n + 1) => j.val < r.succ.val)
        (p := fun j : Fin (n + 1) => j.val = 0)]
      have h0 :
          ∑ j ∈ (Finset.univ.filter fun j : Fin (n + 1) => j.val < r.succ.val).filter
              (fun j => j.val = 0), S (π j) = S k₀ := by
        have heq :
            (Finset.univ.filter fun j : Fin (n + 1) => j.val < r.succ.val).filter
                (fun j => j.val = 0) = {0} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          constructor
          · intro ⟨_, h0⟩; exact h0
          · intro h0; exact ⟨by simp [h0], h0⟩
        rw [heq, Finset.sum_singleton, hπ0]
      rw [h0]
      congr 1
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
        have hne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        have hlt : j.val < n + 1 := j.isLt
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : j.val < r.succ.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; simp at hlt; omega⟩
      · intro j₁ hj₁ j₂ hj₂ h
        have hne1 : j₁.val ≠ 0 := (Finset.mem_filter.mp hj₁).2
        have hne2 : j₂.val ≠ 0 := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.val - 1 = j₂.val - 1 := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro b hb
        have hlt : b.val < r.val := (Finset.mem_filter.mp hb).2
        refine ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp; omega⟩, by simp⟩, ?_⟩
        ext; simp
      · intro j hj
        have hne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        have hlt : j.val < n + 1 := j.isLt
        have hj_eq : j = (⟨j.val - 1, by omega⟩ : Fin n).succ := by ext; simp; omega
        conv_lhs => rw [hj_eq]
        exact hπ_succ _
    refine ⟨π, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, prefixSum_zero, add_zero, hπ0]
      exact hk₀ (π j) (Finset.mem_univ _)
    | succ r =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ s =>
        have hrs : r.val ≤ s.val := by simp at hij; omega
        rw [hpref_succ r, hπ_succ r, hπ_succ s]
        have h := hπ' r s hrs
        simpa only [add_assoc] using h

/-- Every finite instance `S` admits a `BestFirst` ordering
(non-vacuity of `IsBestFirstPrefSum`). -/
theorem exists_bestFirstPrefSum {n : ℕ} (S : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsBestFirstPrefSum S π := by
  obtain ⟨π, hπ⟩ := exists_bestFirst_offset n S 0
  exact ⟨π, fun i j hij => by simpa only [zero_add] using hπ i j hij⟩

/-! ### Hard instance family of size `n = 3m² + 2m³` (`main.tex:852-880`) -/

/-- Size `n = 3m² + 2m³` of the `BestFirst` lower-bound instance (`main.tex:860`). -/
abbrev bestFirstN (m : ℕ) : ℕ := 3 * m ^ 2 + 2 * m ^ 3

/-- The `Min-Σ|Prefixsum|` instance `S` consisting of `2m³` copies of `1`, `2m²` copies of
`m² - m`, and `m²` copies of `-2m²` (`main.tex:853-860`). -/
def bestFirstPrefSum (m : ℕ) : Fin (bestFirstN m) → ℝ :=
  fun i =>
    if i.val < 2 * m ^ 3 then 1
    else if i.val < 2 * m ^ 3 + 2 * m ^ 2 then (m : ℝ) ^ 2 - m
    else -2 * (m : ℝ) ^ 2

/-- The corresponding balanced 2-time-point instance `F` for `1-WiggleMin` and
`Weighted-1-WiggleMin`: `f(1) = m² - s/2`, `f(2) = m² + s/2` (`main.tex:880`). -/
noncomputable def bestFirstWiggle (m : ℕ) : Fin (bestFirstN m) → Fin 2 → ℝ :=
  fun i j =>
    if j.val = 0 then (m : ℝ) ^ 2 - bestFirstPrefSum m i / 2
    else (m : ℝ) ^ 2 + bestFirstPrefSum m i / 2

private lemma bestFirstPrefSum_values (m : ℕ) (i : Fin (bestFirstN m)) :
    bestFirstPrefSum m i = 1 ∨
    bestFirstPrefSum m i = (m : ℝ) ^ 2 - m ∨
    bestFirstPrefSum m i = -2 * (m : ℝ) ^ 2 := by
  unfold bestFirstPrefSum
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Every data point of `bestFirstWiggle m` is nonnegative for `m ≥ 2`. -/
theorem bestFirstWiggle_nonneg {m : ℕ} (hm : 2 ≤ m) :
    IsTimeSeriesFamily (bestFirstWiggle m) := by
  rw [isTimeSeriesFamily_iff]
  intro i j
  unfold bestFirstWiggle
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases bestFirstPrefSum_values m i with h | h | h <;> rw [h] <;> split_ifs <;> nlinarith

/-- The sum of all elements in `bestFirstPrefSum m` is `0`. -/
theorem bestFirstPrefSum_sum_zero (m : ℕ) : ∑ i : Fin (bestFirstN m), bestFirstPrefSum m i = 0 := by
  have h1 :
      ∑ i : Fin (bestFirstN m), bestFirstPrefSum m i =
        (2 * m ^ 3 : ℕ) * (1 : ℝ) + (2 * m ^ 2 : ℕ) * ((m : ℝ) ^ 2 - m) +
          (m ^ 2 : ℕ) * (-2 * (m : ℝ) ^ 2) := by
    let A := Finset.univ.filter fun i : Fin (bestFirstN m) => i.val < 2 * m ^ 3
    let B := Finset.univ.filter fun i : Fin (bestFirstN m) =>
      2 * m ^ 3 ≤ i.val ∧ i.val < 2 * m ^ 3 + 2 * m ^ 2
    let C := Finset.univ.filter fun i : Fin (bestFirstN m) => 2 * m ^ 3 + 2 * m ^ 2 ≤ i.val
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hdisjABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]; intro i hi hc
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hc
      omega
    have hunion : A ∪ B ∪ C = Finset.univ := by
      ext i
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisjABC, Finset.sum_union hdisjAB]
    have hsumA : ∑ i ∈ A, bestFirstPrefSum m i = (2 * m ^ 3 : ℕ) * (1 : ℝ) := by
      have hconst : ∑ i ∈ A, bestFirstPrefSum m i = ∑ _i ∈ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by
          have hlt : i.val < 2 * m ^ 3 := (Finset.mem_filter.mp hi).2
          simp [bestFirstPrefSum, hlt]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : A.card = 2 * m ^ 3 := by
        trans (Finset.univ : Finset (Fin (2 * m ^ 3))).card
        · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro b _; exact ⟨⟨b.val, by dsimp [bestFirstN]; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
        · simp
      rw [hcard]
    have hsumB : ∑ i ∈ B, bestFirstPrefSum m i = (2 * m ^ 2 : ℕ) * ((m : ℝ) ^ 2 - m) := by
      have hconst : ∑ i ∈ B, bestFirstPrefSum m i = ∑ _i ∈ B, ((m : ℝ) ^ 2 - m) :=
        Finset.sum_congr rfl fun i hi => by
          have hb := (Finset.mem_filter.mp hi).2
          have hnot : ¬ i.val < 2 * m ^ 3 := by omega
          simp [bestFirstPrefSum, hnot, hb.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : B.card = 2 * m ^ 2 := by
        trans (Finset.univ : Finset (Fin (2 * m ^ 2))).card
        · refine Finset.card_bij (fun i hi => ⟨i.val - 2 * m ^ 3, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hv : i₁.val - 2 * m ^ 3 = i₂.val - 2 * m ^ 3 := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro b _
            refine ⟨⟨2 * m ^ 3 + b.val, by dsimp [bestFirstN]; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
        · simp
      rw [hcard]
    have hsumC : ∑ i ∈ C, bestFirstPrefSum m i = (m ^ 2 : ℕ) * (-2 * (m : ℝ) ^ 2) := by
      have hconst : ∑ i ∈ C, bestFirstPrefSum m i = ∑ _i ∈ C, (-2 * (m : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun i hi => by
          have hc := (Finset.mem_filter.mp hi).2
          have h1 : ¬ i.val < 2 * m ^ 3 := by omega
          have h2 : ¬ i.val < 2 * m ^ 3 + 2 * m ^ 2 := by omega
          simp [bestFirstPrefSum, h1, h2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : C.card = m ^ 2 := by
        trans (Finset.univ : Finset (Fin (m ^ 2))).card
        · refine Finset.card_bij (fun i hi => ⟨i.val - (2 * m ^ 3 + 2 * m ^ 2), by
            have hge := (Finset.mem_filter.mp hi).2
            have hlt : i.val < 3 * m ^ 2 + 2 * m ^ 3 := i.isLt
            omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hv : i₁.val - (2 * m ^ 3 + 2 * m ^ 2) = i₂.val - (2 * m ^ 3 + 2 * m ^ 2) := by
              simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro b _
            refine ⟨⟨2 * m ^ 3 + 2 * m ^ 2 + b.val, by dsimp [bestFirstN]; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
        · simp
      rw [hcard]
    rw [hsumA, hsumB, hsumC]
  rw [h1]
  push_cast
  ring

/-- `bestFirstWiggle m` is balanced (`main.tex:880`). -/
theorem bestFirstWiggle_isBalanced (m : ℕ) : IsBalanced (bestFirstWiggle m) := by
  rw [isBalanced_iff]
  have hdiff : ∀ i : Fin (bestFirstN m),
      bestFirstWiggle m i 1 - bestFirstWiggle m i 0 = bestFirstPrefSum m i := by
    intro i; simp only [bestFirstWiggle, Fin.val_one, Fin.val_zero, one_ne_zero, ↓reduceIte]; ring
  have h01 : ∑ i : Fin (bestFirstN m), bestFirstWiggle m i 0 =
      ∑ i : Fin (bestFirstN m), bestFirstWiggle m i 1 := by
    have h := bestFirstPrefSum_sum_zero m
    simp_rw [← hdiff] at h
    rw [Finset.sum_sub_distrib] at h
    linarith
  intro j₁ j₂
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-- `bestFirstWiggle m` has identical `1-WiggleMin` cost to `bestFirstPrefSum m`. -/
theorem pWiggleCost_one_bestFirstWiggle (m : ℕ) (π : Equiv.Perm (Fin (bestFirstN m))) :
    pWiggleCost 1 (bestFirstWiggle m) π = minPrefixSumCost (bestFirstPrefSum m) π := by
  rw [pWiggleCost_eq_sum, minPrefixSumCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one, pow_one, wiggle_eq_sum, prefixSum_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [bestFirstWiggle, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte]
  ring

/-- `bestFirstWiggle m` scales `Weighted-1-WiggleMin` cost by exactly `m²` (`main.tex:880`). -/
theorem weightedPWiggleCost_one_bestFirstWiggle (m : ℕ) (π : Equiv.Perm (Fin (bestFirstN m))) :
    weightedPWiggleCost 1 (bestFirstWiggle m) π =
      (m : ℝ) ^ 2 * minPrefixSumCost (bestFirstPrefSum m) π := by
  rw [weightedPWiggleCost_eq_sum, minPrefixSumCost_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_one, pow_one]
  have hw_eq : wiggle (bestFirstWiggle m) π (i.val + 1) 0 =
      prefixSum (bestFirstPrefSum m) π (i.val + 1) := by
    rw [wiggle_eq_sum, prefixSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [bestFirstWiggle, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte]
    ring
  rw [hw_eq]
  by_cases hi : i.val + 1 < bestFirstN m
  · have hbw : borderWeight (bestFirstWiggle m) π i 0 = (m : ℝ) ^ 2 := by
      rw [borderWeight_eq]
      simp only [hi, ↓reduceDIte, bestFirstWiggle, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte]
      ring
    rw [hbw]
  · have hin : i.val + 1 = bestFirstN m := by omega
    rw [hin, prefixSum_full, bestFirstPrefSum_sum_zero, abs_zero, mul_zero, mul_zero]

/-- `IsBestFirstOneWiggle` on `bestFirstWiggle m` coincides with `IsBestFirstPrefSum`. -/
theorem isBestFirstOneWiggle_bestFirstWiggle_iff (m : ℕ) (π : Equiv.Perm (Fin (bestFirstN m))) :
    IsBestFirstOneWiggle (bestFirstWiggle m) π ↔ IsBestFirstPrefSum (bestFirstPrefSum m) π := by
  have hw (i : Fin (bestFirstN m)) :
      wiggle (bestFirstWiggle m) π i.val 0 = prefixSum (bestFirstPrefSum m) π i.val := by
    rw [wiggle_eq_sum, prefixSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [bestFirstWiggle, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte]
    ring
  have hd (x : Fin (bestFirstN m)) :
      bestFirstWiggle m x ⟨1, by omega⟩ - bestFirstWiggle m x ⟨0, by omega⟩ =
        bestFirstPrefSum m x := by
    simp only [bestFirstWiggle, one_ne_zero, ↓reduceIte]; ring
  unfold IsBestFirstOneWiggle IsBestFirstPrefSum
  refine forall₃_congr fun i j _ => ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add]
  rw [hw i, hd (π i), hd (π j)]

/-- `IsBestFirstWeightedOneWiggle` on `bestFirstWiggle m` coincides with `IsBestFirstPrefSum` for
`m ≥ 1` (`main.tex:880`). -/
theorem isBestFirstWeightedOneWiggle_bestFirstWiggle_iff {m : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin (bestFirstN m))) :
    IsBestFirstWeightedOneWiggle (bestFirstWiggle m) π ↔
      IsBestFirstPrefSum (bestFirstPrefSum m) π := by
  have hw (i : Fin (bestFirstN m)) :
      wiggle (bestFirstWiggle m) π i.val 0 = prefixSum (bestFirstPrefSum m) π i.val := by
    rw [wiggle_eq_sum, prefixSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [bestFirstWiggle, Fin.val_zero, zero_add, one_ne_zero, ↓reduceIte]
    ring
  have hinc (i x : Fin (bestFirstN m)) :
      weightedOneStepIncrease (bestFirstWiggle m) π i x =
        (if i.val = 0 then 0 else ((m : ℝ) ^ 2 / 2) * |prefixSum (bestFirstPrefSum m) π i.val|) +
          ((m : ℝ) ^ 2 / 2) * |prefixSum (bestFirstPrefSum m) π i.val + bestFirstPrefSum m x| := by
    unfold weightedOneStepIncrease
    rw [Fin.sum_univ_one]
    have hsum : (bestFirstWiggle m x ⟨0, by omega⟩ + bestFirstWiggle m x ⟨1, by omega⟩) / 4 =
        (m : ℝ) ^ 2 / 2 := by
      simp only [bestFirstWiggle, one_ne_zero, ↓reduceIte]; ring
    have hd : bestFirstWiggle m x ⟨1, by omega⟩ - bestFirstWiggle m x ⟨0, by omega⟩ =
        bestFirstPrefSum m x := by
      simp only [bestFirstWiggle, one_ne_zero, ↓reduceIte]; ring
    simp only [Fin.val_zero, zero_add, hsum, hw, hd]
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    positivity
  unfold IsBestFirstWeightedOneWiggle IsBestFirstPrefSum
  refine forall₃_congr fun i j _ => ?_
  rw [hinc i (π i), hinc i (π j), add_le_add_iff_left, mul_le_mul_iff_right₀ hmpos]

/-! ### Upper bound on the optimum via `π*` (`main.tex:870-877`) -/

/-- Witness permutation `π*` grouping `bestFirstPrefSum m` into `m²` blocks of
`[1 (× m), m² - m, -2m², m² - m, 1 (× m)]` (`main.tex:870-871`). -/
noncomputable def bestFirstOptPerm (m : ℕ) : Equiv.Perm (Fin (bestFirstN m)) :=
  let blockLen := 2 * m + 3
  have hmul : m ^ 2 * blockLen = bestFirstN m := by dsimp [blockLen, bestFirstN]; ring
  let toBlock : Fin (bestFirstN m) ≃ Fin (m ^ 2) × Fin blockLen :=
    { toFun := fun i => (⟨i.val / blockLen, by
        have hi := i.isLt
        have hb : 0 < blockLen := by omega
        exact (Nat.div_lt_iff_lt_mul hb).mpr (by rw [hmul]; exact hi)⟩,
        ⟨i.val % blockLen, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p => ⟨p.1.val * blockLen + p.2.val, by
        have h1 : (p.1.val + 1) * blockLen ≤ m ^ 2 * blockLen :=
          Nat.mul_le_mul_right blockLen p.1.isLt
        have h2 := p.2.isLt
        rw [Nat.add_mul, one_mul] at h1
        omega⟩
      left_inv := fun i => by
        ext; dsimp
        have := Nat.div_add_mod i.val blockLen
        linarith
      right_inv := fun p => by
        have hb : 0 < blockLen := by omega
        ext <;> dsimp
        · rw [mul_comm p.1.val blockLen, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · rw [mul_comm p.1.val blockLen, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] }
  let mapIdx : Fin (m ^ 2) × Fin blockLen → Fin (bestFirstN m) := fun p =>
    let b := p.1.val
    let s := p.2.val
    if hs1 : s < m then
      ⟨b * (2 * m) + s, by
        have hb : b + 1 ≤ m ^ 2 := p.1.isLt
        have h1 : (b + 1) * (2 * m) ≤ m ^ 2 * (2 * m) := Nat.mul_le_mul_right _ hb
        have h2 : m ^ 2 * (2 * m) = 2 * m ^ 3 := by ring
        dsimp [bestFirstN]; nlinarith⟩
    else if hs2 : s = m then
      ⟨2 * m ^ 3 + 2 * b, by dsimp [bestFirstN]; have := p.1.isLt; omega⟩
    else if hs3 : s = m + 1 then
      ⟨2 * m ^ 3 + 2 * m ^ 2 + b, by dsimp [bestFirstN]; have := p.1.isLt; omega⟩
    else if hs4 : s = m + 2 then
      ⟨2 * m ^ 3 + 2 * b + 1, by dsimp [bestFirstN]; have := p.1.isLt; omega⟩
    else
      ⟨b * (2 * m) + m + (s - (m + 3)), by
        have hb : b + 1 ≤ m ^ 2 := p.1.isLt
        have hs : s < 2 * m + 3 := p.2.isLt
        have hsub : s - (m + 3) < m := by omega
        have h1 : (b + 1) * (2 * m) ≤ m ^ 2 * (2 * m) := Nat.mul_le_mul_right _ hb
        have h2 : m ^ 2 * (2 * m) = 2 * m ^ 3 := by ring
        dsimp [bestFirstN]; nlinarith⟩
  have hmap_inj : Function.Injective mapIdx := by
    intro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    have hv := congrArg Fin.val h
    dsimp only [mapIdx] at hv
    have hb1 := b₁.isLt; have hb2 := b₂.isLt
    have hs1lt : s₁.val < 2 * m + 3 := s₁.isLt
    have hs2lt : s₂.val < 2 * m + 3 := s₂.isLt
    have hmul1 : ∀ b < m ^ 2, ∀ r < 2 * m, b * (2 * m) + r < 2 * m ^ 3 := by
      intro b hb r hr
      have h1 : (b + 1) * (2 * m) ≤ m ^ 2 * (2 * m) := Nat.mul_le_mul_right _ hb
      have h2 : m ^ 2 * (2 * m) = 2 * m ^ 3 := by ring
      nlinarith
    have hdiv_eq : ∀ b₁ b₂ r₁ r₂, r₁ < 2 * m → r₂ < 2 * m →
        b₁ * (2 * m) + r₁ = b₂ * (2 * m) + r₂ → b₁ = b₂ ∧ r₁ = r₂ := by
      intro b₁ b₂ r₁ r₂ hr1 hr2 heq
      have hpos : 0 < 2 * m := by omega
      have hq := congrArg (· / (2 * m)) heq
      have hr := congrArg (· % (2 * m)) heq
      rw [mul_comm b₁ (2 * m), mul_comm b₂ (2 * m), Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hq
      rw [mul_comm b₁ (2 * m), mul_comm b₂ (2 * m), Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hr
      omega
    split_ifs at hv <;> simp only at hv
    · have := hdiv_eq b₁.val b₂.val s₁.val s₂.val (by omega) (by omega) hv
      exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    · exfalso; have := hmul1 b₁.val hb1 s₁.val (by omega); omega
    · exfalso; have := hmul1 b₁.val hb1 s₁.val (by omega); omega
    · exfalso; have := hmul1 b₁.val hb1 s₁.val (by omega); omega
    · have := hdiv_eq b₁.val b₂.val s₁.val (m + (s₂.val - (m + 3))) (by omega) (by omega)
        (by omega)
      omega
    · exfalso; have := hmul1 b₂.val hb2 s₂.val (by omega); omega
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · omega
    · omega
    · exfalso; have := hmul1 b₂.val hb2 (m + (s₂.val - (m + 3))) (by omega); omega
    · exfalso; have := hmul1 b₂.val hb2 s₂.val (by omega); omega
    · omega
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · omega
    · exfalso; have := hmul1 b₂.val hb2 (m + (s₂.val - (m + 3))) (by omega); omega
    · exfalso; have := hmul1 b₂.val hb2 s₂.val (by omega); omega
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · exfalso; have := hmul1 b₂.val hb2 (m + (s₂.val - (m + 3))) (by omega); omega
    · have := hdiv_eq b₁.val b₂.val (m + (s₁.val - (m + 3))) s₂.val (by omega) (by omega)
        (by omega)
      omega
    · exfalso; have := hmul1 b₁.val hb1 (m + (s₁.val - (m + 3))) (by omega); omega
    · exfalso; have := hmul1 b₁.val hb1 (m + (s₁.val - (m + 3))) (by omega); omega
    · exfalso; have := hmul1 b₁.val hb1 (m + (s₁.val - (m + 3))) (by omega); omega
    · have hde := hdiv_eq b₁.val b₂.val (m + (s₁.val - (m + 3))) (m + (s₂.val - (m + 3)))
        (by omega) (by omega) (by omega)
      exact Prod.ext (Fin.ext hde.1) (Fin.ext (by dsimp; omega))
  have hcard : Fintype.card (Fin (m ^ 2) × Fin blockLen) = Fintype.card (Fin (bestFirstN m)) := by
    simp [hmul]
  have hbij : Function.Bijective mapIdx :=
    (Fintype.bijective_iff_injective_and_card mapIdx).mpr ⟨hmap_inj, hcard⟩
  toBlock.trans (Equiv.ofBijective mapIdx hbij)

private lemma bestFirstPrefSum_optPerm (m : ℕ) (b : Fin (m ^ 2)) (s : Fin (2 * m + 3)) :
    bestFirstPrefSum m (bestFirstOptPerm m ⟨b.val * (2 * m + 3) + s.val, by
      have h1 : (b.val + 1) * (2 * m + 3) ≤ m ^ 2 * (2 * m + 3) :=
        Nat.mul_le_mul_right _ b.isLt
      have _h2 : m ^ 2 * (2 * m + 3) = bestFirstN m := by dsimp [bestFirstN]; ring
      nlinarith [s.isLt]⟩) =
      if s.val < m then 1
      else if s.val = m then (m : ℝ) ^ 2 - m
      else if s.val = m + 1 then -2 * (m : ℝ) ^ 2
      else if s.val = m + 2 then (m : ℝ) ^ 2 - m
      else 1 := by
  have hbpos : 0 < 2 * m + 3 := by omega
  have hdiv : (b.val * (2 * m + 3) + s.val) / (2 * m + 3) = b.val := by
    rw [mul_comm b.val (2 * m + 3), Nat.mul_add_div hbpos, Nat.div_eq_of_lt s.isLt, add_zero]
  have hmod : (b.val * (2 * m + 3) + s.val) % (2 * m + 3) = s.val := by
    rw [mul_comm b.val (2 * m + 3), Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  have hbound : ∀ r < 2 * m, b.val * (2 * m) + r < 2 * m ^ 3 := by
    intro r hr
    have h1 : (b.val + 1) * (2 * m) ≤ m ^ 2 * (2 * m) := Nat.mul_le_mul_right _ b.isLt
    have h2 : m ^ 2 * (2 * m) = 2 * m ^ 3 := by ring
    nlinarith
  dsimp only [bestFirstOptPerm, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.ofBijective_apply]
  simp only [hdiv, hmod]
  by_cases h1 : s.val < m
  · simp only [h1, ↓reduceIte]
    have hlt := hbound s.val (by omega)
    unfold bestFirstPrefSum
    simp [hlt]
  · by_cases h2 : s.val = m
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      have hlt1 : ¬ (2 * m ^ 3 + 2 * b.val < 2 * m ^ 3) := by omega
      have hlt2 : 2 * m ^ 3 + 2 * b.val < 2 * m ^ 3 + 2 * m ^ 2 := by have := b.isLt; omega
      unfold bestFirstPrefSum
      simp [hlt1, hlt2]
    · by_cases h3 : s.val = m + 1
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
          ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        have hlt1 : ¬ (2 * m ^ 3 + 2 * m ^ 2 + b.val < 2 * m ^ 3) := by omega
        have hlt2 : ¬ (2 * m ^ 3 + 2 * m ^ 2 + b.val < 2 * m ^ 3 + 2 * m ^ 2) := by omega
        unfold bestFirstPrefSum
        simp [hlt1, hlt2]
      · by_cases h4 : s.val = m + 2
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4,
            ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          have hlt1 : ¬ (2 * m ^ 3 + 2 * b.val + 1 < 2 * m ^ 3) := by omega
          have hlt2 : 2 * m ^ 3 + 2 * b.val + 1 < 2 * m ^ 3 + 2 * m ^ 2 := by have := b.isLt; omega
          unfold bestFirstPrefSum
          simp [hlt1, hlt2]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
            ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          have := hbound (m + (s.val - (m + 3))) (by have := s.isLt; omega)
          have hlt : b.val * (2 * m) + m + (s.val - (m + 3)) < 2 * m ^ 3 := by omega
          unfold bestFirstPrefSum
          simp [hlt]

/-- Exact block profile formula for `prefixSum` under `bestFirstOptPerm m`. -/
private def optBlockVal (m s : ℕ) : ℝ :=
  if s ≤ m then (s : ℝ)
  else if s = m + 1 then (m : ℝ) ^ 2
  else if s = m + 2 then -(m : ℝ) ^ 2
  else if s = m + 3 then -(m : ℝ)
  else -(((2 * m + 3 - s : ℕ) : ℝ))

private lemma optBlockVal_step (m s : ℕ) (hs : s < 2 * m + 3) :
    optBlockVal m s +
      (if s < m then 1
       else if s = m then (m : ℝ) ^ 2 - m
       else if s = m + 1 then -2 * (m : ℝ) ^ 2
       else if s = m + 2 then (m : ℝ) ^ 2 - m
       else 1) =
    optBlockVal m (s + 1) := by
  unfold optBlockVal
  by_cases h1 : s < m
  · have ha : s ≤ m := by omega
    have hb : s + 1 ≤ m := by omega
    simp only [h1, ha, hb, ↓reduceIte]; push_cast; ring
  · by_cases h2 : s = m
    · rw [h2]
      have hb : ¬ m + 1 ≤ m := by omega
      simp only [lt_irrefl, le_refl, hb, ↓reduceIte]; ring
    · by_cases h3 : s = m + 1
      · rw [h3]
        have ha : ¬ m + 1 ≤ m := by omega
        have hb : ¬ m + 2 ≤ m := by omega
        have hc : m + 1 + 1 ≠ m + 1 := by omega
        have hd : m + 1 + 1 = m + 2 := by omega
        have h1' : ¬ m + 1 < m := by omega
        have h2' : m + 1 ≠ m := by omega
        simp only [h1', h2', ha, hb, hc, hd, ↓reduceIte]; ring
      · by_cases h4 : s = m + 2
        · rw [h4]
          have ha : ¬ m + 2 ≤ m := by omega
          have hb : m + 2 ≠ m + 1 := by omega
          have hc : ¬ m + 2 + 1 ≤ m := by omega
          have hd : m + 2 + 1 ≠ m + 1 := by omega
          have he : m + 2 + 1 ≠ m + 2 := by omega
          have hf : m + 2 + 1 = m + 3 := by omega
          have h1' : ¬ m + 2 < m := by omega
          have h2' : m + 2 ≠ m := by omega
          simp only [h1', h2', ha, hb, hc, hd, he, hf, ↓reduceIte]; ring
        · by_cases h5 : s = m + 3
          · rw [h5]
            have ha : ¬ m + 3 ≤ m := by omega
            have hb : m + 3 ≠ m + 1 := by omega
            have hc : m + 3 ≠ m + 2 := by omega
            have hd : ¬ m + 3 + 1 ≤ m := by omega
            have he : m + 3 + 1 ≠ m + 1 := by omega
            have hf : m + 3 + 1 ≠ m + 2 := by omega
            have hg : m + 3 + 1 ≠ m + 3 := by omega
            have h1' : ¬ m + 3 < m := by omega
            have h2' : m + 3 ≠ m := by omega
            simp only [h1', h2', ha, hb, hc, hd, he, hf, hg, ↓reduceIte]
            have hsub : ((2 * m + 3 - (m + 3 + 1) : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [show 2 * m + 3 - (m + 3 + 1) = m - 1 by omega, Nat.cast_sub (by omega)]
              push_cast; ring
            rw [hsub]; ring
          · have ha : ¬ s ≤ m := by omega
            have hb : ¬ s + 1 ≤ m := by omega
            have hc : s + 1 ≠ m + 1 := by omega
            have hd : s + 1 ≠ m + 2 := by omega
            have he : s + 1 ≠ m + 3 := by omega
            simp only [h1, h2, h3, h4, h5, ha, hb, hc, hd, he, ↓reduceIte]
            have hsub1 : ((2 * m + 3 - s : ℕ) : ℝ) = 2 * (m : ℝ) + 3 - (s : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hsub2 : ((2 * m + 3 - (s + 1) : ℕ) : ℝ) = 2 * (m : ℝ) + 3 - ((s : ℝ) + 1) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hsub1, hsub2]; ring

/-- Upper bound `minPrefixSumCost (bestFirstPrefSum m) (bestFirstOptPerm m) ≤ 5 * m⁴`
(`main.tex:873-876`). -/
theorem minPrefixSumCost_optPerm_le (m : ℕ) (hm : 1 ≤ m) :
    minPrefixSumCost (bestFirstPrefSum m) (bestFirstOptPerm m) ≤ 5 * (m : ℝ) ^ 4 := by
  let L := 2 * m + 3
  have hmul : m ^ 2 * L = bestFirstN m := by dsimp [L, bestFirstN]; ring
  have hpref : ∀ (b : ℕ) (hb : b ≤ m ^ 2),
      prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b * L) = 0 ∧
      (∀ (hb' : b < m ^ 2) (s : ℕ) (hs : s ≤ L),
        prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b * L + s) = optBlockVal m s) := by
    intro b hb
    induction b with
    | zero =>
      refine ⟨by simp, fun hb' s hs => ?_⟩
      induction s with
      | zero => simp [optBlockVal]
      | succ s ihs =>
        have hlt_n : 0 * L + s < bestFirstN m := by dsimp [L] at hs; dsimp [bestFirstN]; nlinarith
        have hstep := prefixSum_succ (bestFirstPrefSum m) (bestFirstOptPerm m) ⟨0 * L + s, hlt_n⟩
        have hval := bestFirstPrefSum_optPerm m ⟨0, hb'⟩ ⟨s, by omega⟩
        have hadd : 0 * L + (s + 1) = (0 * L + s) + 1 := by omega
        rw [hadd, hstep, ihs (by omega)]
        dsimp only at hval ⊢
        rw [hval]
        exact optBlockVal_step m s (by omega)
    | succ b ih =>
      have ⟨_, hblk_prev⟩ := ih (by omega)
      have hzero : prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) ((b + 1) * L) = 0 := by
        have heq : (b + 1) * L = b * L + L := by ring
        rw [heq, hblk_prev (by omega) L le_rfl]
        unfold optBlockVal
        dsimp only [L]
        have h1 : ¬ 2 * m + 3 ≤ m := by omega
        have h2 : 2 * m + 3 ≠ m + 1 := by omega
        have h3 : 2 * m + 3 ≠ m + 2 := by omega
        have h4 : 2 * m + 3 ≠ m + 3 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, Nat.sub_self, Nat.cast_zero, neg_zero]
      refine ⟨hzero, fun hb' s hs => ?_⟩
      induction s with
      | zero => simpa [optBlockVal] using hzero
      | succ s ihs =>
        have hlt_n : (b + 1) * L + s < bestFirstN m := by
          have h1 : (b + 1 + 1) * L ≤ m ^ 2 * L := Nat.mul_le_mul_right L hb'
          rw [hmul] at h1
          nlinarith
        have hstep := prefixSum_succ (bestFirstPrefSum m) (bestFirstOptPerm m)
          ⟨(b + 1) * L + s, hlt_n⟩
        have hval := bestFirstPrefSum_optPerm m ⟨b + 1, hb'⟩ ⟨s, by omega⟩
        have hadd : (b + 1) * L + (s + 1) = ((b + 1) * L + s) + 1 := by omega
        rw [hadd, hstep, ihs (by omega)]
        dsimp only at hval ⊢
        rw [hval]
        exact optBlockVal_step m s (by omega)
  rw [minPrefixSumCost_eq_sum]
  have hLpos : 0 < L := by omega
  let e : Fin (bestFirstN m) ≃ Fin (m ^ 2) × Fin L :=
    { toFun := fun i => (⟨i.val / L,
        (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [hmul]; exact i.isLt)⟩,
        ⟨i.val % L, Nat.mod_lt _ hLpos⟩)
      invFun := fun p => ⟨p.1.val * L + p.2.val, by
        have h1 : (p.1.val + 1) * L ≤ m ^ 2 * L := Nat.mul_le_mul_right L p.1.isLt
        rw [hmul] at h1; nlinarith [p.2.isLt]⟩
      left_inv := fun i => by ext; dsimp; have := Nat.div_add_mod i.val L; linarith
      right_inv := fun p => by
        ext <;> dsimp
        · rw [mul_comm p.1.val L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · rw [mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] }
  have hgroup :
      ∑ i : Fin (bestFirstN m), |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (i.val + 1)| =
        ∑ b : Fin (m ^ 2), ∑ s : Fin L,
          |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b.val * L + (s.val + 1))| := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hval : (e i).1.val * L + ((e i).2.val + 1) = i.val + 1 := by
      dsimp [e]; have := Nat.div_add_mod i.val L; linarith
    rw [hval]
  rw [hgroup]
  calc
    ∑ b : Fin (m ^ 2), ∑ s : Fin L,
        |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b.val * L + (s.val + 1))|
        ≤ ∑ _b : Fin (m ^ 2), (5 * (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          let big := Finset.univ.filter fun s : Fin L =>
            s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : Fin L => s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)]
          have hbig_le :
              ∑ s ∈ big,
                  |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b.val * L + (s.val + 1))| ≤
                3 * (m : ℝ) ^ 2 := by
            have hcard : big.card ≤ 3 := by
              have hsub : big ⊆ {⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} := by
                intro s hs
                have h := (Finset.mem_filter.mp hs).2
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                omega
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_insert_le (⟨m, by omega⟩ : Fin L)
                {⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩}
              have h3 := Finset.card_insert_le (⟨m + 1, by omega⟩ : Fin L)
                {⟨m + 2, by omega⟩}
              simp only [Finset.card_singleton] at h3
              omega
            calc
              ∑ s ∈ big,
                  |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b.val * L + (s.val + 1))|
                  ≤ ∑ _s ∈ big, (m : ℝ) ^ 2 := by
                    refine Finset.sum_le_sum fun s hs => ?_
                    rw [(hpref b.val b.isLt.le).2 b.isLt (s.val + 1) s.isLt]
                    unfold optBlockVal
                    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                    have h := (Finset.mem_filter.mp hs).2
                    rcases h with h | h | h
                    · rw [h]
                      have h1 : ¬ m + 1 ≤ m := by omega
                      simp only [h1, ↓reduceIte, abs_of_nonneg (sq_nonneg (m : ℝ))]
                      exact le_rfl
                    · rw [h]
                      have h1 : ¬ m + 2 ≤ m := by omega
                      have h2 : m + 2 ≠ m + 1 := by omega
                      simp only [h1, h2, ↓reduceIte, abs_neg, abs_of_nonneg (sq_nonneg (m : ℝ))]
                      exact le_rfl
                    · rw [h]
                      have h1 : ¬ m + 3 ≤ m := by omega
                      have h2 : m + 3 ≠ m + 1 := by omega
                      have h3 : m + 3 ≠ m + 2 := by omega
                      have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                      simp only [h1, h2, h3, ↓reduceIte, abs_neg, abs_of_nonneg hnn]
                      nlinarith
              _ = (big.card : ℝ) * (m : ℝ) ^ 2 := by simp
              _ ≤ 3 * (m : ℝ) ^ 2 := by
                    gcongr; exact_mod_cast hcard
          have hsmall_le :
              ∑ s ∈ Finset.univ.filter (fun s : Fin L =>
                  ¬ (s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)),
                |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (b.val * L + (s.val + 1))| ≤
                2 * (m : ℝ) ^ 2 := by
            have hcard :
                (Finset.univ.filter fun s : Fin L =>
                  ¬ (s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)).card ≤ 2 * m := by
              have htot := Finset.card_filter_add_card_filter_not (s :=
                (Finset.univ : Finset (Fin L)))
                (p := fun s : Fin L => s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)
              have hbig_ge : 3 ≤ big.card := by
                have hsub : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} :
                    Finset (Fin L)) ⊆ big := by
                  intro s hs
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases hs with rfl | rfl | rfl <;> dsimp <;> omega
                have hcard3 : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩} :
                    Finset (Fin L)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton]
                  · simp [Fin.ext_iff]
                  · simp [Fin.ext_iff]
                exact hcard3 ▸ Finset.card_le_card hsub
              simp only [Finset.card_univ, Fintype.card_fin] at htot
              dsimp [L, big] at htot hbig_ge ⊢
              omega
            calc
              _ ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin L =>
                    ¬ (s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)), (m : ℝ) := by
                    refine Finset.sum_le_sum fun s hs => ?_
                    rw [(hpref b.val b.isLt.le).2 b.isLt (s.val + 1) s.isLt]
                    unfold optBlockVal
                    have hnot := (Finset.mem_filter.mp hs).2
                    split_ifs with h1 h2 h3 h4
                    · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h1
                    · exact absurd (Or.inl h2) hnot
                    · exact absurd (Or.inr (Or.inl h3)) hnot
                    · exact absurd (Or.inr (Or.inr h4)) hnot
                    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
                      have : 2 * m + 3 - (s.val + 1) ≤ m := by dsimp [L] at s; omega
                      exact_mod_cast this
              _ = ((Finset.univ.filter fun s : Fin L =>
                    ¬ (s.val + 1 = m + 1 ∨ s.val + 1 = m + 2 ∨ s.val + 1 = m + 3)).card : ℝ) *
                    (m : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * m : ℝ) * (m : ℝ) := by
                    gcongr; exact_mod_cast hcard
              _ = 2 * (m : ℝ) ^ 2 := by ring
          linarith
    _ = 5 * (m : ℝ) ^ 4 := by simp; ring

/-! ### Lower bound for ANY `BestFirst` ordering (`main.tex:861-869`) -/

private lemma bestFirst_val_distinct {m : ℕ} (hm : 4 ≤ m) :
    (1 : ℝ) ≠ (m : ℝ) ^ 2 - m ∧
    (1 : ℝ) ≠ -2 * (m : ℝ) ^ 2 ∧
    ((m : ℝ) ^ 2 - m) ≠ -2 * (m : ℝ) ^ 2 := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma bestFirst_card1 {m : ℕ} (hm : 4 ≤ m) :
    (Finset.univ.filter fun i : Fin (bestFirstN m) => bestFirstPrefSum m i = 1).card =
      2 * m ^ 3 := by
  have hdist := bestFirst_val_distinct hm
  have heq : (Finset.univ.filter fun i : Fin (bestFirstN m) => bestFirstPrefSum m i = 1) =
      (Finset.univ.filter fun i : Fin (bestFirstN m) => i.val < 2 * m ^ 3) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold bestFirstPrefSum
    split_ifs with h1 h2
    · exact iff_of_true rfl h1
    · exact iff_of_false hdist.1.symm h1
    · exact iff_of_false hdist.2.1.symm h1
  rw [heq]
  trans (Finset.univ : Finset (Fin (2 * m ^ 3))).card
  · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨⟨b.val, by dsimp [bestFirstN]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  · simp

private lemma bestFirst_card2 {m : ℕ} (hm : 4 ≤ m) :
    (Finset.univ.filter fun i : Fin (bestFirstN m) =>
      bestFirstPrefSum m i = (m : ℝ) ^ 2 - m).card = 2 * m ^ 2 := by
  have hdist := bestFirst_val_distinct hm
  have heq : (Finset.univ.filter fun i : Fin (bestFirstN m) =>
        bestFirstPrefSum m i = (m : ℝ) ^ 2 - m) =
      (Finset.univ.filter fun i : Fin (bestFirstN m) =>
        2 * m ^ 3 ≤ i.val ∧ i.val < 2 * m ^ 3 + 2 * m ^ 2) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold bestFirstPrefSum
    split_ifs with h1 h2
    · exact iff_of_false hdist.1 (by omega)
    · exact iff_of_true rfl ⟨by omega, h2⟩
    · exact iff_of_false hdist.2.2.symm (by omega)
  rw [heq]
  trans (Finset.univ : Finset (Fin (2 * m ^ 2))).card
  · refine Finset.card_bij (fun i hi => ⟨i.val - 2 * m ^ 3, by
      have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.val - 2 * m ^ 3 = i₂.val - 2 * m ^ 3 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨2 * m ^ 3 + b.val, by dsimp [bestFirstN]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  · simp

private lemma bestFirst_card3 {m : ℕ} (hm : 4 ≤ m) :
    (Finset.univ.filter fun i : Fin (bestFirstN m) =>
      bestFirstPrefSum m i = -2 * (m : ℝ) ^ 2).card = m ^ 2 := by
  have hdist := bestFirst_val_distinct hm
  have heq : (Finset.univ.filter fun i : Fin (bestFirstN m) =>
        bestFirstPrefSum m i = -2 * (m : ℝ) ^ 2) =
      (Finset.univ.filter fun i : Fin (bestFirstN m) => 2 * m ^ 3 + 2 * m ^ 2 ≤ i.val) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold bestFirstPrefSum
    split_ifs with h1 h2
    · exact iff_of_false hdist.2.1 (by omega)
    · exact iff_of_false hdist.2.2 (by omega)
    · exact iff_of_true rfl (by omega)
  rw [heq]
  trans (Finset.univ : Finset (Fin (m ^ 2))).card
  · refine Finset.card_bij (fun i hi => ⟨i.val - (2 * m ^ 3 + 2 * m ^ 2), by
      have hge := (Finset.mem_filter.mp hi).2
      have hlt : i.val < 3 * m ^ 2 + 2 * m ^ 3 := i.isLt
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.val - (2 * m ^ 3 + 2 * m ^ 2) = i₂.val - (2 * m ^ 3 + 2 * m ^ 2) := by
        simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨2 * m ^ 3 + 2 * m ^ 2 + b.val, by dsimp [bestFirstN]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  · simp

private lemma bestFirst_exists_rem {m : ℕ} (π : Equiv.Perm (Fin (bestFirstN m)))
    (t : ℕ) (v : ℝ) (c : ℕ)
    (htot : (Finset.univ.filter fun i : Fin (bestFirstN m) => bestFirstPrefSum m i = v).card = c)
    (hused : (Finset.univ.filter fun j : Fin (bestFirstN m) =>
      j.val < t ∧ bestFirstPrefSum m (π j) = v).card < c) :
    ∃ j : Fin (bestFirstN m), t ≤ j.val ∧ bestFirstPrefSum m (π j) = v := by
  have hperm :
      (Finset.univ.filter fun j : Fin (bestFirstN m) => bestFirstPrefSum m (π j) = v).card = c := by
    rw [← htot]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro y hy
      exact ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hy).2⟩, π.apply_symm_apply y⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin (bestFirstN m) => bestFirstPrefSum m (π j) = v)
    (p := fun j : Fin (bestFirstN m) => j.val < t)
  have h1 :
      ((Finset.univ.filter fun j : Fin (bestFirstN m) => bestFirstPrefSum m (π j) = v).filter
        (fun j => j.val < t)) =
        (Finset.univ.filter fun j : Fin (bestFirstN m) => j.val < t ∧
          bestFirstPrefSum m (π j) = v) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  rw [hperm, h1] at hsplit
  have hpos : 0 < ((Finset.univ.filter fun j : Fin (bestFirstN m) => bestFirstPrefSum m (π j) =
    v).filter (fun j => ¬ j.val < t)).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  exact ⟨j, not_lt.mp (Finset.mem_filter.mp hj).2,
    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩

/-- Block length `B = m² + m + 2` in the `BestFirst` trace (`main.tex:861-869`). -/
private abbrev bfBlock (m : ℕ) : ℕ := m ^ 2 + m + 2

private lemma bfBlock_total_lt {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (m / 2) * bfBlock m < 2 * m ^ 3 := by
  dsimp [bfBlock]; rcases heven with ⟨r, hr⟩; subst hr
  have hr2 : 2 ≤ r := by omega
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv]; nlinarith

private lemma bf_avail1 {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {π : Equiv.Perm (Fin (bestFirstN m))} {t : ℕ} (ht : t < (m / 2) * bfBlock m) :
    ∃ j : Fin (bestFirstN m), t ≤ j.val ∧ bestFirstPrefSum m (π j) = 1 := by
  have hlt_ones := bfBlock_total_lt hm heven
  have hlt_n : t < bestFirstN m := by dsimp [bestFirstN]; omega
  refine bestFirst_exists_rem π t 1 (2 * m ^ 3) (bestFirst_card1 hm) ?_
  have hsub :
      (Finset.univ.filter fun j : Fin (bestFirstN m) =>
        j.val < t ∧ bestFirstPrefSum m (π j) = 1) ⊆
      (Finset.univ.filter fun j : Fin (bestFirstN m) => j.val < t) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  have hct : (Finset.univ.filter fun j : Fin (bestFirstN m) => j.val < t).card = t := by
    trans (Finset.univ : Finset (Fin t)).card
    · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x _; exact ⟨⟨x.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩
    · simp
  exact (Finset.card_le_card hsub).trans_lt (by rw [hct]; omega)

private lemma bf_phase1 {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {π : Equiv.Perm (Fin (bestFirstN m))} (hbf : IsBestFirstPrefSum (bestFirstPrefSum m) π)
    {b : ℕ} (hb : b + 1 ≤ m / 2)
    (hzero_b : prefixSum (bestFirstPrefSum m) π (b * bfBlock m) = 0) :
    ∀ s ≤ m ^ 2,
      prefixSum (bestFirstPrefSum m) π (b * bfBlock m + s) = (s : ℝ) ∧
      ∀ u < s,
        ∀ (hidx : b * bfBlock m + u < bestFirstN m),
          bestFirstPrefSum m (π ⟨b * bfBlock m + u, hidx⟩) = 1 := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt_ones := bfBlock_total_lt hm heven
  have hstart_lt : (b + 1) * bfBlock m ≤ (m / 2) * bfBlock m := Nat.mul_le_mul_right _ hb
  have hB_exp : b * bfBlock m + bfBlock m = (b + 1) * bfBlock m := by ring
  intro s hs
  induction s with
  | zero => exact ⟨by simpa using hzero_b, fun _ hu => by omega⟩
  | succ s ihs =>
    obtain ⟨hp_s, hu_s⟩ := ihs (by omega)
    have hs_B : s < bfBlock m := by dsimp [bfBlock]; omega
    have hlt_tot : b * bfBlock m + s < (m / 2) * bfBlock m := by omega
    have hidx_lt : b * bfBlock m + s < bestFirstN m := by dsimp [bestFirstN]; omega
    let idx : Fin (bestFirstN m) := ⟨b * bfBlock m + s, hidx_lt⟩
    obtain ⟨j1, hj1_ge, hj1_val⟩ := bf_avail1 hm heven hlt_tot
    have hle := hbf idx j1 hj1_ge
    dsimp only [idx] at hle
    rw [hp_s, hj1_val] at hle
    have hs_val : bestFirstPrefSum m (π idx) = 1 := by
      rcases bestFirstPrefSum_values m (π idx) with h | h | h
      · exact h
      · rw [h] at hle
        have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)] at hle
        nlinarith
      · rw [h] at hle
        have hs_lt : (s : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hs
        have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by linarith)] at hle
        nlinarith
    refine ⟨?_, fun u hu hidx => ?_⟩
    · have hstep := prefixSum_succ (bestFirstPrefSum m) π idx
      have hadd : b * bfBlock m + (s + 1) = idx.val + 1 := rfl
      rw [hadd, hstep, hp_s, hs_val]; push_cast; ring
    · by_cases hus : u < s
      · exact hu_s u hus hidx
      · have hueq : u = s := by omega
        subst hueq; exact hs_val

private lemma bf_phase4 {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {π : Equiv.Perm (Fin (bestFirstN m))} (hbf : IsBestFirstPrefSum (bestFirstPrefSum m) π)
    {b : ℕ} (hb : b + 1 ≤ m / 2)
    (hp_start : prefixSum (bestFirstPrefSum m) π (b * bfBlock m + m ^ 2 + 2) = -(m : ℝ)) :
    ∀ u ≤ m,
      prefixSum (bestFirstPrefSum m) π (b * bfBlock m + m ^ 2 + 2 + u) = -(m : ℝ) + (u : ℝ) ∧
      ∀ w < u,
        ∀ (hidx : b * bfBlock m + m ^ 2 + 2 + w < bestFirstN m),
          bestFirstPrefSum m (π ⟨b * bfBlock m + m ^ 2 + 2 + w, hidx⟩) = 1 := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt_ones := bfBlock_total_lt hm heven
  have hstart_lt : (b + 1) * bfBlock m ≤ (m / 2) * bfBlock m := Nat.mul_le_mul_right _ hb
  have hB_exp : b * bfBlock m + bfBlock m = (b + 1) * bfBlock m := by ring
  intro u hu
  induction u with
  | zero => exact ⟨by simpa using hp_start, fun _ hw => by omega⟩
  | succ u ihu =>
    obtain ⟨hp_u, hw_u⟩ := ihu (by omega)
    have hu_B : m ^ 2 + 2 + u < bfBlock m := by dsimp [bfBlock]; omega
    have hlt_tot : b * bfBlock m + m ^ 2 + 2 + u < (m / 2) * bfBlock m := by omega
    have hidx_lt : b * bfBlock m + m ^ 2 + 2 + u < bestFirstN m := by dsimp [bestFirstN]; omega
    let idx : Fin (bestFirstN m) := ⟨b * bfBlock m + m ^ 2 + 2 + u, hidx_lt⟩
    obtain ⟨j1, hj1_ge, hj1_val⟩ := bf_avail1 hm heven hlt_tot
    have hle := hbf idx j1 hj1_ge
    dsimp only [idx] at hle
    rw [hp_u, hj1_val] at hle
    have hu_val : bestFirstPrefSum m (π idx) = 1 := by
      have huR : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      have hu_le : (u : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hu
      rcases bestFirstPrefSum_values m (π idx) with h | h | h
      · exact h
      · rw [h] at hle
        rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)] at hle
        nlinarith
      · rw [h] at hle
        rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)] at hle
        nlinarith
    refine ⟨?_, fun w hw hidx => ?_⟩
    · have hstep := prefixSum_succ (bestFirstPrefSum m) π idx
      have hadd : b * bfBlock m + m ^ 2 + 2 + (u + 1) = idx.val + 1 := by dsimp [idx]; omega
      rw [hadd, hstep, hp_u, hu_val]; push_cast; ring
    · by_cases hwu : w < u
      · exact hw_u w hwu hidx
      · have hweq : w = u := by omega
        subst hweq; exact hu_val

/-- Single forced block step for any `BestFirst` permutation on `bestFirstPrefSum m`. -/
private lemma bestFirst_block_step {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {π : Equiv.Perm (Fin (bestFirstN m))} (hbf : IsBestFirstPrefSum (bestFirstPrefSum m) π)
    {b : ℕ} (hb : b + 1 ≤ m / 2)
    (hzero_b : prefixSum (bestFirstPrefSum m) π (b * bfBlock m) = 0)
    (hc2_b : (Finset.univ.filter fun j : Fin (bestFirstN m) =>
      j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m).card ≤ b)
    (hc3_b : (Finset.univ.filter fun j : Fin (bestFirstN m) =>
      j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2).card ≤ b) :
    prefixSum (bestFirstPrefSum m) π ((b + 1) * bfBlock m) = 0 ∧
    (Finset.univ.filter fun j : Fin (bestFirstN m) =>
      j.val < (b + 1) * bfBlock m ∧
        bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m).card ≤ b + 1 ∧
    (Finset.univ.filter fun j : Fin (bestFirstN m) =>
      j.val < (b + 1) * bfBlock m ∧
        bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2).card ≤ b + 1 ∧
    ∀ s < m ^ 2, prefixSum (bestFirstPrefSum m) π (b * bfBlock m + s + 1) = (s + 1 : ℝ) := by
  have hdist := bestFirst_val_distinct hm
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt_ones := bfBlock_total_lt hm heven
  have hlt_m2 : m / 2 < m ^ 2 := by
    have : m / 2 ≤ m := Nat.div_le_self m 2
    nlinarith
  have hstart_lt : (b + 1) * bfBlock m ≤ (m / 2) * bfBlock m := Nat.mul_le_mul_right _ hb
  have hB_exp : b * bfBlock m + bfBlock m = (b + 1) * bfBlock m := by ring
  have hstep_lt : ∀ k < bfBlock m, b * bfBlock m + k < bestFirstN m := by
    intro k hk; dsimp [bestFirstN]; omega
  -- Phase 1
  have hphase1 := bf_phase1 hm heven hbf hb hzero_b
  obtain ⟨hp_m2, hones_p1⟩ := hphase1 (m ^ 2) le_rfl
  push_cast at hp_m2
  -- Phase 2 (`s = m^2`): forced to pick `-2*m^2`.
  have hused3_m2 :
      (Finset.univ.filter fun j : Fin (bestFirstN m) =>
        j.val < b * bfBlock m + m ^ 2 ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2).card ≤ b := by
    have hsub :
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m + m ^ 2 ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2) ⊆
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2) := by
      intro j hj
      obtain ⟨hjt, hval⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hval⟩
      by_contra hge
      have hjeq : b * bfBlock m + (j.val - b * bfBlock m) = j.val := by omega
      have h1 := hones_p1 (j.val - b * bfBlock m) (by omega) (hjeq.symm ▸ j.isLt)
      have hfin : (⟨b * bfBlock m + (j.val - b * bfBlock m), hjeq.symm ▸ j.isLt⟩ :
          Fin (bestFirstN m)) = j := Fin.ext hjeq
      rw [hfin] at h1
      exact hdist.2.1 (h1.symm.trans hval)
    exact (Finset.card_le_card hsub).trans hc3_b
  let idx_m2 : Fin (bestFirstN m) :=
    ⟨b * bfBlock m + m ^ 2, hstep_lt (m ^ 2) (by dsimp [bfBlock]; omega)⟩
  obtain ⟨j3, hj3_ge, hj3_val⟩ := bestFirst_exists_rem π (b * bfBlock m + m ^ 2)
    (-2 * (m : ℝ) ^ 2) (m ^ 2) (bestFirst_card3 hm) (by omega)
  have hval_m2 : bestFirstPrefSum m (π idx_m2) = -2 * (m : ℝ) ^ 2 := by
    have hle := hbf idx_m2 j3 hj3_ge
    dsimp only [idx_m2] at hle
    rw [hp_m2, hj3_val] at hle
    rcases bestFirstPrefSum_values m (π idx_m2) with h | h | h
    · rw [h] at hle
      rw [abs_of_nonneg (by positivity), abs_of_nonpos (by nlinarith)] at hle
      nlinarith
    · rw [h] at hle
      rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)] at hle
      nlinarith
    · exact h
  have hp_m2_1 : prefixSum (bestFirstPrefSum m) π (b * bfBlock m + m ^ 2 + 1) = -(m : ℝ) ^ 2 := by
    have hstep := prefixSum_succ (bestFirstPrefSum m) π idx_m2
    have hadd : b * bfBlock m + m ^ 2 + 1 = idx_m2.val + 1 := rfl
    rw [hadd, hstep, hp_m2, hval_m2]; ring
  -- Phase 3 (`s = m^2 + 1`): forced to pick `m^2 - m`.
  have hused2_m21 :
      (Finset.univ.filter fun j : Fin (bestFirstN m) =>
        j.val < b * bfBlock m + m ^ 2 + 1 ∧
          bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m).card ≤ b := by
    have hsub :
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m + m ^ 2 + 1 ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m) ⊆
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m) := by
      intro j hj
      obtain ⟨hjt, hval⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hval⟩
      by_contra hge
      by_cases hlt : j.val < b * bfBlock m + m ^ 2
      · have hjeq : b * bfBlock m + (j.val - b * bfBlock m) = j.val := by omega
        have h1 := hones_p1 (j.val - b * bfBlock m) (by omega) (hjeq.symm ▸ j.isLt)
        have hfin : (⟨b * bfBlock m + (j.val - b * bfBlock m), hjeq.symm ▸ j.isLt⟩ :
            Fin (bestFirstN m)) = j := Fin.ext hjeq
        rw [hfin] at h1
        exact hdist.1 (h1.symm.trans hval)
      · have hjeq : j = idx_m2 := Fin.ext (by dsimp [idx_m2]; omega)
        rw [hjeq] at hval
        exact hdist.2.2 (hval.symm.trans hval_m2)
    exact (Finset.card_le_card hsub).trans hc2_b
  let idx_m21 : Fin (bestFirstN m) :=
    ⟨b * bfBlock m + m ^ 2 + 1, by
      have := hstep_lt (m ^ 2 + 1) (by dsimp [bfBlock]; omega); omega⟩
  obtain ⟨j2, hj2_ge, hj2_val⟩ := bestFirst_exists_rem π (b * bfBlock m + m ^ 2 + 1)
    ((m : ℝ) ^ 2 - m) (2 * m ^ 2) (bestFirst_card2 hm) (by omega)
  have hval_m21 : bestFirstPrefSum m (π idx_m21) = (m : ℝ) ^ 2 - m := by
    have hle := hbf idx_m21 j2 hj2_ge
    dsimp only [idx_m21] at hle
    rw [hp_m2_1, hj2_val] at hle
    rcases bestFirstPrefSum_values m (π idx_m21) with h | h | h
    · rw [h] at hle
      rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)] at hle
      nlinarith
    · exact h
    · rw [h] at hle
      rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)] at hle
      nlinarith
  have hp_m2_2 : prefixSum (bestFirstPrefSum m) π (b * bfBlock m + m ^ 2 + 2) = -(m : ℝ) := by
    have hstep := prefixSum_succ (bestFirstPrefSum m) π idx_m21
    have hadd : b * bfBlock m + m ^ 2 + 2 = idx_m21.val + 1 := rfl
    rw [hadd, hstep, hp_m2_1, hval_m21]; ring
  -- Phase 4
  obtain ⟨hp_end, hones_p4⟩ := bf_phase4 hm heven hbf hb hp_m2_2 m le_rfl
  have hB_eq : (b + 1) * bfBlock m = b * bfBlock m + m ^ 2 + 2 + m := by dsimp [bfBlock]; ring
  have hc2_next :
      (Finset.univ.filter fun j : Fin (bestFirstN m) =>
        j.val < (b + 1) * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m).card ≤ b + 1 := by
    have hsub :
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < (b + 1) * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m) ⊆
        insert idx_m21 (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m) := by
      intro j hj
      obtain ⟨hjt, hval⟩ := (Finset.mem_filter.mp hj).2
      by_cases hjlt : j.val < b * bfBlock m
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hval⟩)
      · by_cases hj1 : j.val < b * bfBlock m + m ^ 2
        · exfalso
          have hjeq : b * bfBlock m + (j.val - b * bfBlock m) = j.val := by omega
          have h1 := hones_p1 (j.val - b * bfBlock m) (by omega) (hjeq.symm ▸ j.isLt)
          have hfin : (⟨b * bfBlock m + (j.val - b * bfBlock m), hjeq.symm ▸ j.isLt⟩ :
              Fin (bestFirstN m)) = j := Fin.ext hjeq
          rw [hfin] at h1
          exact hdist.1 (h1.symm.trans hval)
        · by_cases hj2 : j.val = b * bfBlock m + m ^ 2
          · exfalso
            have hjeq : j = idx_m2 := Fin.ext hj2
            rw [hjeq] at hval
            exact hdist.2.2 (hval.symm.trans hval_m2)
          · by_cases hj3 : j.val = b * bfBlock m + m ^ 2 + 1
            · exact (Fin.ext hj3 : j = idx_m21) ▸ Finset.mem_insert_self _ _
            · exfalso
              have hjeq : b * bfBlock m + m ^ 2 + 2 + (j.val - (b * bfBlock m + m ^ 2 + 2)) =
                  j.val := by omega
              have h1 := hones_p4 (j.val - (b * bfBlock m + m ^ 2 + 2)) (by omega)
                (hjeq.symm ▸ j.isLt)
              have hfin : (⟨b * bfBlock m + m ^ 2 + 2 + (j.val - (b * bfBlock m + m ^ 2 + 2)),
                  hjeq.symm ▸ j.isLt⟩ : Fin (bestFirstN m)) = j := Fin.ext hjeq
              rw [hfin] at h1
              exact hdist.1 (h1.symm.trans hval)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hc3_next :
      (Finset.univ.filter fun j : Fin (bestFirstN m) =>
        j.val < (b + 1) * bfBlock m ∧
          bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2).card ≤ b + 1 := by
    have hsub :
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < (b + 1) * bfBlock m ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2) ⊆
        insert idx_m2 (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2) := by
      intro j hj
      obtain ⟨hjt, hval⟩ := (Finset.mem_filter.mp hj).2
      by_cases hjlt : j.val < b * bfBlock m
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hval⟩)
      · by_cases hj1 : j.val < b * bfBlock m + m ^ 2
        · exfalso
          have hjeq : b * bfBlock m + (j.val - b * bfBlock m) = j.val := by omega
          have h1 := hones_p1 (j.val - b * bfBlock m) (by omega) (hjeq.symm ▸ j.isLt)
          have hfin : (⟨b * bfBlock m + (j.val - b * bfBlock m), hjeq.symm ▸ j.isLt⟩ :
              Fin (bestFirstN m)) = j := Fin.ext hjeq
          rw [hfin] at h1
          exact hdist.2.1 (h1.symm.trans hval)
        · by_cases hj2 : j.val = b * bfBlock m + m ^ 2
          · exact (Fin.ext hj2 : j = idx_m2) ▸ Finset.mem_insert_self _ _
          · by_cases hj3 : j.val = b * bfBlock m + m ^ 2 + 1
            · exfalso
              have hjeq : j = idx_m21 := Fin.ext hj3
              rw [hjeq] at hval
              exact hdist.2.2 (hval_m21.symm.trans hval)
            · exfalso
              have hjeq : b * bfBlock m + m ^ 2 + 2 + (j.val - (b * bfBlock m + m ^ 2 + 2)) =
                  j.val := by omega
              have h1 := hones_p4 (j.val - (b * bfBlock m + m ^ 2 + 2)) (by omega)
                (hjeq.symm ▸ j.isLt)
              have hfin : (⟨b * bfBlock m + m ^ 2 + 2 + (j.val - (b * bfBlock m + m ^ 2 + 2)),
                  hjeq.symm ▸ j.isLt⟩ : Fin (bestFirstN m)) = j := Fin.ext hjeq
              rw [hfin] at h1
              exact hdist.2.1 (h1.symm.trans hval)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  refine ⟨?_, hc2_next, hc3_next, fun s hs => ?_⟩
  · rw [hB_eq, hp_end]; ring
  · have h := (hphase1 (s + 1) (by omega)).1
    simpa [Nat.add_assoc] using h

/-- Exact forcing of the first `m / 2` blocks of ANY `BestFirst` ordering `π` on
`bestFirstPrefSum m` when `m ≥ 4` is even (`main.tex:861-869`). -/
theorem minPrefixSumCost_bestFirst_ge {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {π : Equiv.Perm (Fin (bestFirstN m))} (hbf : IsBestFirstPrefSum (bestFirstPrefSum m) π) :
    (m : ℝ) ^ 5 / 8 ≤ minPrefixSumCost (bestFirstPrefSum m) π := by
  have hB_total : (m / 2) * bfBlock m < bestFirstN m := by
    have := bfBlock_total_lt hm heven; dsimp [bestFirstN]; omega
  have hblocks :
      ∀ b ≤ m / 2,
        prefixSum (bestFirstPrefSum m) π (b * bfBlock m) = 0 ∧
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = (m : ℝ) ^ 2 - m).card ≤ b ∧
        (Finset.univ.filter fun j : Fin (bestFirstN m) =>
          j.val < b * bfBlock m ∧ bestFirstPrefSum m (π j) = -2 * (m : ℝ) ^ 2).card ≤ b ∧
        ∀ b' < b, ∀ s < m ^ 2,
          prefixSum (bestFirstPrefSum m) π (b' * bfBlock m + s + 1) = (s + 1 : ℝ) := by
    intro b hb
    induction b with
    | zero =>
      refine ⟨by simp, by simp, by simp, fun _ h => by omega⟩
    | succ b ih =>
      obtain ⟨hzero_b, hc2_b, hc3_b, hprev_pref⟩ := ih (by omega)
      obtain ⟨hzero_next, hc2_next, hc3_next, hcur_pref⟩ :=
        bestFirst_block_step hm heven hbf hb hzero_b hc2_b hc3_b
      refine ⟨hzero_next, hc2_next, hc3_next, fun b' hb' s hs => ?_⟩
      by_cases hb'b : b' < b
      · exact hprev_pref b' hb'b s hs
      · have heq : b' = b := by omega
        subst heq
        exact hcur_pref s hs
  obtain ⟨-, -, -, hpref_val⟩ := hblocks (m / 2) le_rfl
  rw [minPrefixSumCost_eq_sum]
  let good : Finset (Fin (bestFirstN m)) :=
    (Finset.univ : Finset (Fin (m / 2) × Fin (m ^ 2 / 2))).map
      ⟨fun p => ⟨p.1.val * bfBlock m + (m ^ 2 / 2 + p.2.val), by
        have h1 : (p.1.val + 1) * bfBlock m ≤ (m / 2) * bfBlock m :=
          Nat.mul_le_mul_right _ p.1.isLt
        have h2 : m ^ 2 / 2 + p.2.val < bfBlock m := by dsimp [bfBlock]; omega
        have h3 : p.1.val * bfBlock m + bfBlock m = (p.1.val + 1) * bfBlock m := by ring
        omega⟩, fun p₁ p₂ h => by
          have hv := congrArg Fin.val h
          dsimp only at hv
          have hBpos : 0 < bfBlock m := by dsimp [bfBlock]; omega
          have hr1 : m ^ 2 / 2 + p₁.2.val < bfBlock m := by dsimp [bfBlock]; omega
          have hr2 : m ^ 2 / 2 + p₂.2.val < bfBlock m := by dsimp [bfBlock]; omega
          have hq := congrArg (· / bfBlock m) hv
          have hr := congrArg (· % bfBlock m) hv
          rw [mul_comm p₁.1.val (bfBlock m), mul_comm p₂.1.val (bfBlock m), Nat.mul_add_div hBpos,
            Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hq
          rw [mul_comm p₁.1.val (bfBlock m), mul_comm p₂.1.val (bfBlock m), Nat.mul_add_mod,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hr
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have heven_half : (m / 2 : ℕ) * 2 = m := by rcases heven with ⟨r, rfl⟩; omega
  have heven_sq : (m ^ 2 / 2 : ℕ) * 2 = m ^ 2 := by
    rcases heven with ⟨r, rfl⟩
    have hsq : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  calc
    (m : ℝ) ^ 5 / 8
        = ((m / 2 : ℕ) * (m ^ 2 / 2 : ℕ) : ℝ) * ((m ^ 2 / 2 : ℕ) : ℝ) := by
          have h1 : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
            have : (((m / 2 : ℕ) * 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast heven_half
            push_cast at this; linarith
          have h2 : ((m ^ 2 / 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 / 2 := by
            have : (((m ^ 2 / 2 : ℕ) * 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast heven_sq
            push_cast at this; linarith
          rw [h1, h2]; ring
    _ = ∑ _i ∈ good, ((m ^ 2 / 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [good]
    _ ≤ ∑ i ∈ good, |prefixSum (bestFirstPrefSum m) π (i.val + 1)| := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases Finset.mem_map.mp hi with ⟨⟨b, t⟩, -, rfl⟩
          change ((m ^ 2 / 2 : ℕ) : ℝ) ≤
            |prefixSum (bestFirstPrefSum m) π (b.val * bfBlock m + (m ^ 2 / 2 + t.val) + 1)|
          have hs_lt : m ^ 2 / 2 + t.val < m ^ 2 := by omega
          have hval := hpref_val b.val b.isLt (m ^ 2 / 2 + t.val) hs_lt
          rw [hval, abs_of_nonneg (by positivity)]
          have : (m ^ 2 / 2 : ℕ) ≤ m ^ 2 / 2 + t.val := by omega
          have hle : ((m ^ 2 / 2 : ℕ) : ℝ) ≤ ((m ^ 2 / 2 + t.val : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hle ⊢
          linarith
    _ ≤ ∑ i : Fin (bestFirstN m), |prefixSum (bestFirstPrefSum m) π (i.val + 1)| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

private lemma rpow_one_third_bestFirstN_le {m : ℕ} (hm : 4 ≤ m) :
    ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (m : ℝ) := by
  have hmR : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  have hle : ((bestFirstN m : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnat : bestFirstN m ≤ (2 * m) ^ 3 := by dsimp [bestFirstN]; nlinarith
    have hcast : ((bestFirstN m : ℕ) : ℝ) ≤ (((2 * m) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
  calc
    ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((2 * (m : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
    _ = (2 * (m : ℝ)) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := (Real.rpow_mul hmR 3 (1 / 3)).symm
    _ = 2 * (m : ℝ) := by norm_num

/-- **Theorem 4.5 for `Min-Σ|Prefixsum|`** (`thm:bestfirst`, `main.tex:845-847`): for every even
`m ≥ 4`, the instance `bestFirstPrefSum m` of size `n = 3m² + 2m³` satisfies
`cost(π) ≥ (1 / 80) * n^(1/3) * cost(π*)` for EVERY `BestFirst` ordering `π` and some optimal
witness `π*` (with `cost(π*) > 0`). -/
theorem theorem_bestFirst_prefSum_lower_bound {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    ∃ π_opt : Equiv.Perm (Fin (bestFirstN m)),
      0 < minPrefixSumCost (bestFirstPrefSum m) π_opt ∧
      ∀ π : Equiv.Perm (Fin (bestFirstN m)),
        IsBestFirstPrefSum (bestFirstPrefSum m) π →
        (1 / 80 : ℝ) * ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
          minPrefixSumCost (bestFirstPrefSum m) π_opt ≤
            minPrefixSumCost (bestFirstPrefSum m) π := by
  refine ⟨bestFirstOptPerm m, ?_, fun π hbf => ?_⟩
  · rw [minPrefixSumCost_eq_sum]
    let i0 : Fin (bestFirstN m) := ⟨0, by dsimp [bestFirstN]; nlinarith⟩
    have h0 : i0 ∈ (Finset.univ : Finset (Fin (bestFirstN m))) := Finset.mem_univ _
    have hpos : 0 < |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (i0.val + 1)| := by
      have hstep := prefixSum_succ (bestFirstPrefSum m) (bestFirstOptPerm m) i0
      have hval := bestFirstPrefSum_optPerm m ⟨0, by nlinarith⟩ ⟨0, by omega⟩
      simp only [Nat.zero_mul, zero_add] at hstep hval ⊢
      have hm0 : (0 : ℕ) < m := by omega
      simp only [hm0, ↓reduceIte] at hval
      change 0 < |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (0 + 1)|
      rw [hstep, prefixSum_zero, zero_add, hval]; norm_num
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum
        (f := fun i : Fin (bestFirstN m) =>
          |prefixSum (bestFirstPrefSum m) (bestFirstOptPerm m) (i.val + 1)|)
        (fun _ _ => abs_nonneg _) h0)
  · have hup := minPrefixSumCost_optPerm_le m (by omega)
    have hlo := minPrefixSumCost_bestFirst_ge hm heven hbf
    have hrt := rpow_one_third_bestFirstN_le hm
    have hopt_nn := minPrefixSumCost_nonneg (bestFirstPrefSum m) (bestFirstOptPerm m)
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      (1 / 80 : ℝ) * ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
          minPrefixSumCost (bestFirstPrefSum m) (bestFirstOptPerm m)
          ≤ (1 / 80 : ℝ) * (2 * (m : ℝ)) * (5 * (m : ℝ) ^ 4) := by
            have h1 : (1 / 80 : ℝ) * ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
                (1 / 80 : ℝ) * (2 * (m : ℝ)) := by gcongr
            exact mul_le_mul h1 hup hopt_nn (by positivity)
      _ = (m : ℝ) ^ 5 / 8 := by ring
      _ ≤ minPrefixSumCost (bestFirstPrefSum m) π := hlo

/-- **Theorem 4.5 for `1-WiggleMin`** (`thm:bestfirst`, `main.tex:845-847`): for every even
`m ≥ 4`, the balanced 2-time-point instance `bestFirstWiggle m` of size `n = 3m² + 2m³` exhibits
an `Ω(n^(1/3))` approximation ratio for EVERY `BestFirst` ordering. -/
theorem theorem_bestFirst_oneWiggle_lower_bound {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    IsTimeSeriesFamily (bestFirstWiggle m) ∧
    IsBalanced (bestFirstWiggle m) ∧
    ∃ π_opt : Equiv.Perm (Fin (bestFirstN m)),
      0 < pWiggleCost 1 (bestFirstWiggle m) π_opt ∧
      ∀ π : Equiv.Perm (Fin (bestFirstN m)),
        IsBestFirstOneWiggle (bestFirstWiggle m) π →
        (1 / 80 : ℝ) * ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
          pWiggleCost 1 (bestFirstWiggle m) π_opt ≤
            pWiggleCost 1 (bestFirstWiggle m) π := by
  obtain ⟨π_opt, hpos, hbound⟩ := theorem_bestFirst_prefSum_lower_bound hm heven
  refine ⟨bestFirstWiggle_nonneg (by omega), bestFirstWiggle_isBalanced m, π_opt, ?_,
    fun π hbf => ?_⟩
  · rwa [pWiggleCost_one_bestFirstWiggle]
  · rw [pWiggleCost_one_bestFirstWiggle, pWiggleCost_one_bestFirstWiggle]
    exact hbound π ((isBestFirstOneWiggle_bestFirstWiggle_iff m π).mp hbf)

/-- **Theorem 4.5 for `Weighted-1-WiggleMin`** (`thm:bestfirst`, `main.tex:845-847`): for every
even `m ≥ 4`, the balanced 2-time-point instance `bestFirstWiggle m` of size `n = 3m² + 2m³`
exhibits an `Ω(n^(1/3))` approximation ratio for EVERY `BestFirst` ordering. -/
theorem theorem_bestFirst_weightedOneWiggle_lower_bound {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    IsTimeSeriesFamily (bestFirstWiggle m) ∧
    IsBalanced (bestFirstWiggle m) ∧
    ∃ π_opt : Equiv.Perm (Fin (bestFirstN m)),
      0 < weightedPWiggleCost 1 (bestFirstWiggle m) π_opt ∧
      ∀ π : Equiv.Perm (Fin (bestFirstN m)),
        IsBestFirstWeightedOneWiggle (bestFirstWiggle m) π →
        (1 / 80 : ℝ) * ((bestFirstN m : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
          weightedPWiggleCost 1 (bestFirstWiggle m) π_opt ≤
            weightedPWiggleCost 1 (bestFirstWiggle m) π := by
  obtain ⟨π_opt, hpos, hbound⟩ := theorem_bestFirst_prefSum_lower_bound hm heven
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    positivity
  refine ⟨bestFirstWiggle_nonneg (by omega), bestFirstWiggle_isBalanced m, π_opt, ?_,
    fun π hbf => ?_⟩
  · rw [weightedPWiggleCost_one_bestFirstWiggle]
    exact mul_pos hm2 hpos
  · rw [weightedPWiggleCost_one_bestFirstWiggle, weightedPWiggleCost_one_bestFirstWiggle]
    have h := hbound π ((isBestFirstWeightedOneWiggle_bestFirstWiggle_iff (by omega) π).mp hbf)
    have hmul := mul_le_mul_of_nonneg_left h hm2.le
    linarith

end Papers.arxiv_2506_21175
