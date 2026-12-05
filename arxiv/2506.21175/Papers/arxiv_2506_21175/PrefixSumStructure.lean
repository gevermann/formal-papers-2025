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

public import Papers.arxiv_2506_21175.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Properties of Bound-Achieving `Min-Σ|Prefixsum|` Solutions

Structural lemmas from Section 3.1 (`section:prefsumsum`) of Alexander Dobler and Martin
Nöllenburg, *On Minimizing Wiggle in Stacked Area Charts* (`arXiv:2506.21175`).

## Main definitions

* `Papers.arxiv_2506_21175.IsBoundAchieving`: achieves the `∑ |s| / 2` lower bound
  (`main.tex:398`).
* `Papers.arxiv_2506_21175.IsNiceInstance`: properties `(IP1)`–`(IP3)` (`main.tex:410-418`).

## Main results

* `Papers.arxiv_2506_21175.lemma_lowerbound`: Lemma 3.1 (`lemma:lowerbound`, `main.tex:384-386`).
* `Papers.arxiv_2506_21175.lemma_abovelowerbound`: Lemma 3.2 (`lemma:abovelowerbound`,
  `main.tex:400-403`).
* `Papers.arxiv_2506_21175.lemma_nobothpositive`: Lemma 3.3 (`lemma:nobothpositive`,
  `main.tex:419-422`).
* `Papers.arxiv_2506_21175.lemma_two_consecutive_prefix_zero`: Lemma 3.4
  (`lemma:2conspi0`, `main.tex:429-431`).
* `Papers.arxiv_2506_21175.corollary_no_three_consecutive`: Corollary 3.5
  (`lemma:threeconsecutive`, `main.tex:442-444`).
* `Papers.arxiv_2506_21175.lemma_sign_properties`: Lemma 3.6 (`lemma:signproperties`,
  `main.tex:446-453`).
-/

public section

namespace Papers.arxiv_2506_21175

/-- A permutation `π` is *bound-achieving* for `S` if its `Min-Σ|Prefixsum|` objective equals
`(∑ s ∈ S, |s|) / 2` (`main.tex:398`). -/
def IsBoundAchieving {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  minPrefixSumCost S π = (∑ i : Fin n, |S i|) / 2

/-- Characterization of `IsBoundAchieving`. -/
theorem isBoundAchieving_iff {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    IsBoundAchieving S π ↔ minPrefixSumCost S π = (∑ i : Fin n, |S i|) / 2 := by
  rfl

/-- Properties `(IP1)`–`(IP3)` defining a *nice* instance of `Min-Σ|Prefixsum|`
(`main.tex:410-418`): zero total sum, `3 ∣ n`, exactly `2n/3` positive elements, and `n/3`
negative elements. -/
def IsNiceInstance {n : ℕ} (S : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, S i = 0) ∧
  3 ∣ n ∧
  (Finset.univ.filter fun i : Fin n => 0 < S i).card = 2 * (n / 3) ∧
  (Finset.univ.filter fun i : Fin n => S i < 0).card = n / 3

/-- Characterization of `IsNiceInstance`. -/
theorem isNiceInstance_iff {n : ℕ} (S : Fin n → ℝ) :
    IsNiceInstance S ↔
      (∑ i : Fin n, S i = 0) ∧
      3 ∣ n ∧
      (Finset.univ.filter fun i : Fin n => 0 < S i).card = 2 * (n / 3) ∧
      (Finset.univ.filter fun i : Fin n => S i < 0).card = n / 3 := by
  rfl

private lemma abs_step_le_prefixSum_add {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) :
    |S (π i)| ≤ |prefixSum S π (i.val + 1)| + |prefixSum S π i.val| := by
  have hsub : S (π i) = prefixSum S π (i.val + 1) - prefixSum S π i.val := by
    rw [prefixSum_succ]; ring
  rw [hsub]
  exact abs_sub _ _

private lemma sum_prefixSum_add_prev {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (|prefixSum S π (i.val + 1)| + |prefixSum S π i.val|) =
      2 * minPrefixSumCost S π - |prefixSum S π n| := by
  rw [minPrefixSumCost_eq_sum, Finset.sum_add_distrib]
  by_cases hn : n = 0
  · subst hn; simp
  · have hshift :
        ∑ i : Fin n, |prefixSum S π i.val| =
          (∑ i : Fin n, |prefixSum S π (i.val + 1)|) - |prefixSum S π n| := by
      have h1 :
          ∑ i : Fin n, |prefixSum S π i.val| =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
              |prefixSum S π (i.val + 1)| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val = 0)]
        have hzero :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val = 0), |prefixSum S π i.val| = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have h0 : i.val = 0 := (Finset.mem_filter.mp hi).2
            rw [h0, prefixSum_zero, abs_zero]
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have hne1 : i₁.val ≠ 0 := (Finset.mem_filter.mp hi₁).2
          have hne2 : i₂.val ≠ 0 := (Finset.mem_filter.mp hi₂).2
          have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro b hb
          have hlt : b.val + 1 < n := (Finset.mem_filter.mp hb).2
          refine ⟨⟨b.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext; dsimp
        · intro i hi
          have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
          have hval : i.val - 1 + 1 = i.val := by omega
          simp [hval]
      have h2 :
          ∑ i : Fin n, |prefixSum S π (i.val + 1)| =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
              |prefixSum S π (i.val + 1)|) + |prefixSum S π n| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val + 1 < n)]
        congr 1
        have hsing :
            (Finset.univ.filter fun i : Fin n => ¬ i.val + 1 < n) =
              {⟨n - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hsing, Finset.sum_singleton]
        have hval : n - 1 + 1 = n := by omega
        rw [hval]
      linarith
    linarith

/-- **Lemma 3.1** (`lemma:lowerbound`, `main.tex:384-386`): `(∑ s ∈ S, |s|) / 2` is a lower bound
for the `Min-Σ|Prefixsum|` objective of every permutation `π`. -/
theorem lemma_lowerbound {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, |S i|) / 2 ≤ minPrefixSumCost S π := by
  have hsum :
      ∑ i : Fin n, |S (π i)| ≤
        ∑ i : Fin n, (|prefixSum S π (i.val + 1)| + |prefixSum S π i.val|) :=
    Finset.sum_le_sum fun i _ => abs_step_le_prefixSum_add S π i
  rw [Equiv.sum_comp π (fun i => |S i|), sum_prefixSum_add_prev] at hsum
  have hnn : 0 ≤ |prefixSum S π n| := abs_nonneg _
  linarith

/-- **Lemma 3.2** (`lemma:abovelowerbound`, `main.tex:400-403`): when `∑ S = 0`, a solution `π`
strictly exceeds the lower bound `(∑ |s|) / 2` iff some step satisfies the strict triangle
inequality `|P^π_j| + |P^π_{j-1}| > |π(j)|`. -/
theorem lemma_abovelowerbound {n : ℕ} {S : Fin n → ℝ} (hsum : ∑ i : Fin n, S i = 0)
    (π : Equiv.Perm (Fin n)) :
    (∃ j : Fin n, |S (π j)| < |prefixSum S π (j.val + 1)| + |prefixSum S π j.val|) ↔
      (∑ i : Fin n, |S i|) / 2 < minPrefixSumCost S π := by
  have hfull : prefixSum S π n = 0 := (prefixSum_full S π).trans hsum
  have htot :
      ∑ i : Fin n, (|prefixSum S π (i.val + 1)| + |prefixSum S π i.val|) =
        2 * minPrefixSumCost S π := by
    rw [sum_prefixSum_add_prev, hfull, abs_zero, sub_zero]
  have hperm : ∑ i : Fin n, |S (π i)| = ∑ i : Fin n, |S i| :=
    Equiv.sum_comp π (fun i => |S i|)
  constructor
  · rintro ⟨j, hj⟩
    have hlt :
        ∑ i : Fin n, |S (π i)| <
          ∑ i : Fin n, (|prefixSum S π (i.val + 1)| + |prefixSum S π i.val|) :=
      Finset.sum_lt_sum (fun i _ => abs_step_le_prefixSum_add S π i) ⟨j, Finset.mem_univ j, hj⟩
    rw [hperm, htot] at hlt
    linarith
  · intro hlt
    by_contra hno
    push Not at hno
    have hle :
        ∑ i : Fin n, (|prefixSum S π (i.val + 1)| + |prefixSum S π i.val|) ≤
          ∑ i : Fin n, |S (π i)| :=
      Finset.sum_le_sum fun i _ => hno i
    rw [hperm, htot] at hle
    linarith

/-- In a bound-achieving zero-sum solution, every step achieves equality in the triangle
inequality `|P^π_j| + |P^π_{j-1}| = |π(j)|`. -/
theorem boundAchieving_step_eq {n : ℕ} {S : Fin n → ℝ} (hsum : ∑ i : Fin n, S i = 0)
    {π : Equiv.Perm (Fin n)} (hba : IsBoundAchieving S π) (j : Fin n) :
    |prefixSum S π (j.val + 1)| + |prefixSum S π j.val| = |S (π j)| := by
  have hle : |S (π j)| ≤ |prefixSum S π (j.val + 1)| + |prefixSum S π j.val| :=
    abs_step_le_prefixSum_add S π j
  have hnotlt : ¬ (|S (π j)| < |prefixSum S π (j.val + 1)| + |prefixSum S π j.val|) := by
    intro hlt
    have hgt := (lemma_abovelowerbound hsum π).mp ⟨j, hlt⟩
    rw [hba] at hgt
    exact lt_irrefl _ hgt
  linarith

/-- Every element of a nice instance is nonzero (`main.tex:417`). -/
theorem IsNiceInstance.ne_zero {n : ℕ} {S : Fin n → ℝ} (hS : IsNiceInstance S) (i : Fin n) :
    S i ≠ 0 := by
  rcases hS with ⟨-, hdiv, hpos, hneg⟩
  let P := Finset.univ.filter fun j : Fin n => 0 < S j
  let N := Finset.univ.filter fun j : Fin n => S j < 0
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro j _ hp hn
    linarith
  have hcard : (P ∪ N).card = Fintype.card (Fin n) := by
    rw [Finset.card_union_of_disjoint hdisj, hpos, hneg, Fintype.card_fin]
    omega
  have huniv : P ∪ N = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hmem : i ∈ P ∪ N := by rw [huniv]; exact Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with hp | hn
  · exact ne_of_gt (Finset.mem_filter.mp hp).2
  · exact ne_of_lt (Finset.mem_filter.mp hn).2

/-- **Lemma 3.3** (`lemma:nobothpositive`, `main.tex:419-422`): in a bound-achieving solution of a
nonempty nice instance `S`, at least one of `π(1), π(2)` is negative and at least one of
`π(n-1), π(n)` is negative. -/
theorem lemma_nobothpositive {n : ℕ} (hn : 0 < n) {S : Fin n → ℝ} (hS : IsNiceInstance S)
    {π : Equiv.Perm (Fin n)} (hba : IsBoundAchieving S π) :
    (S (π ⟨0, hn⟩) < 0 ∨ S (π ⟨1, by rcases hS with ⟨-, ⟨k, hk⟩, -, -⟩; omega⟩) < 0) ∧
    (S (π ⟨n - 2, by rcases hS with ⟨-, ⟨k, hk⟩, -, -⟩; omega⟩) < 0 ∨
      S (π ⟨n - 1, by omega⟩) < 0) := by
  have hn3 : 3 ≤ n := by rcases hS with ⟨-, ⟨k, hk⟩, -, -⟩; omega
  have hsum := hS.1
  constructor
  · by_contra h
    push Not at h
    have h0 : 0 < S (π ⟨0, hn⟩) := lt_of_le_of_ne h.1 (hS.ne_zero _).symm
    have h1 : 0 < S (π ⟨1, by omega⟩) := lt_of_le_of_ne h.2 (hS.ne_zero _).symm
    have hp1 : prefixSum S π 1 = S (π ⟨0, hn⟩) := by
      rw [show (1 : ℕ) = (⟨0, hn⟩ : Fin n).val + 1 from rfl, prefixSum_succ, prefixSum_zero,
        zero_add]
    have hp2 : prefixSum S π 2 = S (π ⟨0, hn⟩) + S (π ⟨1, by omega⟩) := by
      rw [show (2 : ℕ) = (⟨1, by omega⟩ : Fin n).val + 1 from rfl, prefixSum_succ, hp1]
    have heq := boundAchieving_step_eq hsum hba ⟨1, by omega⟩
    dsimp only at heq
    rw [hp1, hp2, abs_of_pos h0, abs_of_pos h1, abs_of_pos (by linarith)] at heq
    linarith
  · by_contra h
    push Not at h
    have hnm2 : 0 < S (π ⟨n - 2, by omega⟩) := lt_of_le_of_ne h.1 (hS.ne_zero _).symm
    have hnm1 : 0 < S (π ⟨n - 1, by omega⟩) := lt_of_le_of_ne h.2 (hS.ne_zero _).symm
    have hpn : prefixSum S π n = 0 := (prefixSum_full S π).trans hsum
    have hpn1 : prefixSum S π (n - 1) = -S (π ⟨n - 1, by omega⟩) := by
      have hs := prefixSum_succ S π ⟨n - 1, by omega⟩
      have hv : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
      rw [hv, hpn] at hs
      dsimp only at hs
      linarith
    have hpn2 : prefixSum S π (n - 2) = -(S (π ⟨n - 2, by omega⟩) + S (π ⟨n - 1, by omega⟩)) := by
      have hs := prefixSum_succ S π ⟨n - 2, by omega⟩
      have hv : (⟨n - 2, by omega⟩ : Fin n).val + 1 = n - 1 := by dsimp; omega
      rw [hv, hpn1] at hs
      dsimp only at hs
      linarith
    have heq := boundAchieving_step_eq hsum hba ⟨n - 2, by omega⟩
    have hv : (⟨n - 2, by omega⟩ : Fin n).val + 1 = n - 1 := by dsimp; omega
    rw [hv] at heq
    dsimp only at heq
    rw [hpn1, hpn2, abs_neg, abs_neg, abs_of_pos hnm1, abs_of_pos hnm2,
      abs_of_pos (by linarith)] at heq
    linarith

/-- **Lemma 3.4** (`lemma:2conspi0`, `main.tex:429-431`): if two consecutive elements `π(i)` and
`π(i+1)` in a bound-achieving solution of a nice instance share the same sign, then `P^π_i = 0`. -/
theorem lemma_two_consecutive_prefix_zero {n : ℕ} {S : Fin n → ℝ} (hS : IsNiceInstance S)
    {π : Equiv.Perm (Fin n)} (hba : IsBoundAchieving S π) (i : Fin n) (hi : i.val + 1 < n)
    (hsign : (0 < S (π i) ∧ 0 < S (π ⟨i.val + 1, hi⟩)) ∨
      (S (π i) < 0 ∧ S (π ⟨i.val + 1, hi⟩) < 0)) :
    prefixSum S π (i.val + 1) = 0 := by
  have hsum := hS.1
  have heq_i := boundAchieving_step_eq hsum hba i
  have heq_next := boundAchieving_step_eq hsum hba ⟨i.val + 1, hi⟩
  have hstep_i : prefixSum S π (i.val + 1) = prefixSum S π i.val + S (π i) :=
    prefixSum_succ S π i
  have hstep_next :
      prefixSum S π (i.val + 2) = prefixSum S π (i.val + 1) + S (π ⟨i.val + 1, hi⟩) :=
    prefixSum_succ S π ⟨i.val + 1, hi⟩
  dsimp only at heq_next
  rcases hsign with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hprev : prefixSum S π i.val < 0 := by linarith
      rw [abs_of_neg hneg, abs_of_neg hprev, abs_of_pos hp1] at heq_i
      linarith
    · have hnext : 0 < prefixSum S π (i.val + 2) := by linarith
      rw [abs_of_pos hnext, abs_of_pos hpos, abs_of_pos hp2] at heq_next
      linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnext : prefixSum S π (i.val + 2) < 0 := by linarith
      rw [abs_of_neg hnext, abs_of_neg hneg, abs_of_neg hn2] at heq_next
      linarith
    · have hprev : 0 < prefixSum S π i.val := by linarith
      rw [abs_of_pos hpos, abs_of_pos hprev, abs_of_neg hn1] at heq_i
      linarith

/-- **Corollary 3.5** (`lemma:threeconsecutive`, `main.tex:442-444`): a bound-achieving solution
of a nice instance has no three consecutive positive elements and no three consecutive negative
elements. -/
theorem corollary_no_three_consecutive {n : ℕ} {S : Fin n → ℝ} (hS : IsNiceInstance S)
    {π : Equiv.Perm (Fin n)} (hba : IsBoundAchieving S π) (i : Fin n) (hi : i.val + 2 < n) :
    ¬ (0 < S (π i) ∧ 0 < S (π ⟨i.val + 1, by omega⟩) ∧ 0 < S (π ⟨i.val + 2, hi⟩)) ∧
    ¬ (S (π i) < 0 ∧ S (π ⟨i.val + 1, by omega⟩) < 0 ∧ S (π ⟨i.val + 2, hi⟩) < 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hp1 := lemma_two_consecutive_prefix_zero hS hba i (by omega) (Or.inl ⟨h1, h2⟩)
    have hp2 := lemma_two_consecutive_prefix_zero hS hba ⟨i.val + 1, by omega⟩ hi (Or.inl ⟨h2, h3⟩)
    have hs := prefixSum_succ S π ⟨i.val + 1, by omega⟩
    dsimp only at hp2 hs
    linarith
  · rintro ⟨h1, h2, h3⟩
    have hp1 := lemma_two_consecutive_prefix_zero hS hba i (by omega) (Or.inr ⟨h1, h2⟩)
    have hp2 := lemma_two_consecutive_prefix_zero hS hba ⟨i.val + 1, by omega⟩ hi (Or.inr ⟨h2, h3⟩)
    have hs := prefixSum_succ S π ⟨i.val + 1, by omega⟩
    dsimp only at hp2 hs
    linarith

/-! ### Pigeonhole bound for boolean arrays with no three consecutive `true` entries -/

private lemma card_true_bounds_of_no_three {m : ℕ} (f : Fin m → Bool)
    (hno3 : ∀ j : Fin m, (hj : j.val + 2 < m) →
      ¬ (f j = true ∧ f ⟨j.val + 1, by omega⟩ = true ∧ f ⟨j.val + 2, hj⟩ = true)) :
    (Finset.univ.filter fun j : Fin m => f j = true).card ≤
      2 * (Finset.univ.filter fun j : Fin m => f j = false).card + 2 ∧
    (∀ (hm : 2 ≤ m), ¬ (f ⟨m - 2, by omega⟩ = true ∧ f ⟨m - 1, by omega⟩ = true) →
      (Finset.univ.filter fun j : Fin m => f j = true).card ≤
        2 * (Finset.univ.filter fun j : Fin m => f j = false).card + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsplit (d : ℕ) (hd : d ≤ m) :
        ∀ b : Bool,
          (Finset.univ.filter fun j : Fin m => f j = b).card =
            (Finset.univ.filter fun j : Fin d => f ⟨j.val, by omega⟩ = b).card +
            (Finset.univ.filter fun j : Fin (m - d) => f ⟨d + j.val, by omega⟩ = b).card := by
      intro b
      rw [← Finset.card_filter_add_card_filter_not (s :=
        Finset.univ.filter (fun j : Fin m => f j = b))
        (p := fun j : Fin m => j.val < d)]
      congr 1
      · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro j hj
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, j.isLt⟩, rfl⟩
      · refine Finset.card_bij (fun j hj => ⟨j.val - d, by
          have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
        · intro j hj
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have h2 : ¬ j.val < d := (Finset.mem_filter.mp hj).2
          have hv : (⟨d + (j.val - d), by omega⟩ : Fin m) = j := by ext; dsimp; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv] using h1⟩
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 : ¬ j₁.val < d := (Finset.mem_filter.mp hj₁).2
          have h2 : ¬ j₂.val < d := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.val - d = j₂.val - d := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          refine ⟨⟨d + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by dsimp; omega⟩,
            ?_⟩
          ext; dsimp; omega
    have hshift_no3 (d : ℕ) (hd : d ≤ m) :
        ∀ j : Fin (m - d), (hj : j.val + 2 < m - d) →
          ¬ (f ⟨d + j.val, by omega⟩ = true ∧
            f ⟨d + (j.val + 1), by omega⟩ = true ∧
            f ⟨d + (j.val + 2), by omega⟩ = true) := by
      intro j hj
      have h := hno3 ⟨d + j.val, by omega⟩ (by dsimp; omega)
      simpa only [add_assoc] using h
    by_cases hm0 : m = 0
    · subst hm0
      constructor
      · simp
      · intro h; omega
    by_cases hm1 : m = 1
    · subst hm1
      constructor
      · have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 1)) (fun j => f j = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      · intro h; omega
    by_cases hm2 : m = 2
    · subst hm2
      constructor
      · have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun j => f j = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      · intro _ hnotboth
        have hcomp :
            (Finset.univ.filter fun j : Fin 2 => f j = true).card +
            (Finset.univ.filter fun j : Fin 2 => f j = false).card = 2 := by
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2)))
            (p := fun j => f j = true)
          have hnegf : (Finset.univ.filter fun j : Fin 2 => ¬ f j = true) =
              (Finset.univ.filter fun j : Fin 2 => f j = false) := by
            ext j; cases f j <;> simp
          rw [hnegf, Finset.card_univ, Fintype.card_fin] at hsum
          exact hsum
        have hlt2 : (Finset.univ.filter fun j : Fin 2 => f j = true).card < 2 := by
          by_contra hge
          have heq : (Finset.univ.filter fun j : Fin 2 => f j = true).card = 2 := by omega
          have hall : (Finset.univ.filter fun j : Fin 2 => f j = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (heq.trans (Fintype.card_fin 2).symm)
          have h0m : (0 : Fin 2) ∈ Finset.univ.filter fun j : Fin 2 => f j = true := by
            rw [hall]; exact Finset.mem_univ _
          have h1m : (1 : Fin 2) ∈ Finset.univ.filter fun j : Fin 2 => f j = true := by
            rw [hall]; exact Finset.mem_univ _
          exact hnotboth ⟨(Finset.mem_filter.mp h0m).2, (Finset.mem_filter.mp h1m).2⟩
        omega
    -- Now `m ≥ 3`.
    have hm3 : 3 ≤ m := by omega
    cases hf0 : f ⟨0, by omega⟩
    · -- `f 0 = false`: peel off 1 element (`0` trues, `1` false).
      have hsub := ih (m - 1) (by omega) (fun j => f ⟨1 +
        j.val, by omega⟩) (hshift_no3 1 (by omega))
      have ht := hsplit 1 (by omega) true
      have hf := hsplit 1 (by omega) false
      have ht1 : (Finset.univ.filter fun j : Fin 1 => f ⟨j.val, by omega⟩ = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        simp [hf0]
      have hf1 : (Finset.univ.filter fun j : Fin 1 => f ⟨j.val, by omega⟩ = false).card = 1 := by
        have hsub1 : (Finset.univ.filter fun j : Fin 1 => f ⟨j.val, by omega⟩ = false) =
          Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          simp [hf0]
        rw [hsub1]; simp
      constructor
      · omega
      · intro _ _; omega
    · -- `f 0 = true`: inspect `f 1`.
      cases hf1 : f ⟨1, by omega⟩
      · -- `f 0 = true, f 1 = false`: peel off 2 elements (`1` true, `1` false).
        have hsub := ih (m - 2) (by omega) (fun j => f ⟨2 + j.val, by omega⟩)
          (hshift_no3 2 (by omega))
        have ht := hsplit 2 (by omega) true
        have hf := hsplit 2 (by omega) false
        have hcard2 :
            (Finset.univ.filter fun j : Fin 2 => f ⟨j.val, by omega⟩ = true).card = 1 ∧
            (Finset.univ.filter fun j : Fin 2 => f ⟨j.val, by omega⟩ = false).card = 1 := by
          constructor
          · have heq : (Finset.univ.filter fun j : Fin 2 => f ⟨j.val, by omega⟩ = true) = {0} := by
              ext j; fin_cases j <;> simp [hf0, hf1]
            rw [heq]; simp
          · have heq : (Finset.univ.filter fun j : Fin 2 => f ⟨j.val, by omega⟩ = false) = {1} := by
              ext j; fin_cases j <;> simp [hf0, hf1]
            rw [heq]; simp
        constructor
        · omega
        · intro _ hnotboth
          by_cases hm4 : 4 ≤ m
          · have hsub2 := hsub.2 (by omega) (by
              have e1 : (⟨2 + (m - 2 - 2), by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by
                ext; dsimp; omega
              have e2 : (⟨2 + (m - 2 - 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
                ext; dsimp; omega
              simpa only [e1, e2] using hnotboth)
            omega
          · have hle1 := Finset.card_filter_le (Finset.univ : Finset (Fin (m - 2)))
              (fun j => f ⟨2 + j.val, by omega⟩ = true)
            simp only [Finset.card_univ, Fintype.card_fin] at hle1
            omega
      · -- `f 0 = true, f 1 = true` ⇒ `f 2 = false`: peel off 3 elements (`2` trues, `1` false).
        have hf2 : f ⟨2, by omega⟩ = false := by
          cases h2 : f ⟨2, by omega⟩
          · rfl
          · exfalso; exact hno3 ⟨0, by omega⟩ (by dsimp; omega) ⟨hf0, hf1, h2⟩
        have hsub := ih (m - 3) (by omega) (fun j => f ⟨3 + j.val, by omega⟩)
          (hshift_no3 3 (by omega))
        have ht := hsplit 3 (by omega) true
        have hf := hsplit 3 (by omega) false
        have hcard3 :
            (Finset.univ.filter fun j : Fin 3 => f ⟨j.val, by omega⟩ = true).card = 2 ∧
            (Finset.univ.filter fun j : Fin 3 => f ⟨j.val, by omega⟩ = false).card = 1 := by
          constructor
          · have heq : (Finset.univ.filter fun j : Fin 3 => f ⟨j.val, by omega⟩ = true) =
                {0, 1} := by
              ext j; fin_cases j <;> simp [hf0, hf1, hf2]
            rw [heq]; simp
          · have heq : (Finset.univ.filter fun j : Fin 3 => f ⟨j.val, by omega⟩ = false) =
                {2} := by
              ext j; fin_cases j <;> simp [hf0, hf1, hf2]
            rw [heq]; simp
        constructor
        · omega
        · intro _ hnotboth
          by_cases hm5 : 5 ≤ m
          · have hsub2 := hsub.2 (by omega) (by
              have e1 : (⟨3 + (m - 3 - 2), by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := by
                ext; dsimp; omega
              have e2 : (⟨3 + (m - 3 - 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
                ext; dsimp; omega
              simpa only [e1, e2] using hnotboth)
            omega
          · have hle1 := Finset.card_filter_le (Finset.univ : Finset (Fin (m - 3)))
              (fun j => f ⟨3 + j.val, by omega⟩ = true)
            simp only [Finset.card_univ, Fintype.card_fin] at hle1
            omega

private lemma suffix_pos_neg_counts {n : ℕ} {S : Fin n → ℝ} (hS : IsNiceInstance S)
    (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter fun j : Fin r => 0 < S (π ⟨j.val, by omega⟩)).card +
      (Finset.univ.filter fun j : Fin (n - r) => 0 < S (π ⟨r + j.val, by omega⟩)).card =
        2 * (n / 3) ∧
    (Finset.univ.filter fun j : Fin r => S (π ⟨j.val, by omega⟩) < 0).card +
      (Finset.univ.filter fun j : Fin (n - r) => S (π ⟨r + j.val, by omega⟩) < 0).card =
        n / 3 := by
  have hsplit (P : ℝ → Prop) [DecidablePred P] :
      (Finset.univ.filter fun j : Fin n => P (S (π j))).card =
        (Finset.univ.filter fun j : Fin r => P (S (π ⟨j.val, by omega⟩))).card +
        (Finset.univ.filter fun j : Fin (n - r) => P (S (π ⟨r + j.val, by omega⟩))).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun j : Fin n => P (S (π j)))) (p := fun j : Fin n => j.val < r)]
    congr 1
    · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩, rfl⟩
    · refine Finset.card_bij (fun j hj => ⟨j.val - r, by
        have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
      · intro j hj
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have h2 : ¬ j.val < r := (Finset.mem_filter.mp hj).2
        have hv : (⟨r + (j.val - r), by omega⟩ : Fin n) = j := by ext; dsimp; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv] using h1⟩
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 : ¬ j₁.val < r := (Finset.mem_filter.mp hj₁).2
        have h2 : ¬ j₂.val < r := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.val - r = j₂.val - r := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        refine ⟨⟨r + j.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by dsimp; omega⟩,
          ?_⟩
        ext; dsimp; omega
  have hperm_pos : (Finset.univ.filter fun j : Fin n => 0 < S (π j)).card = 2 * (n / 3) := by
    rw [← hS.2.2.1]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro b hb
      refine ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply b⟩
      simpa using (Finset.mem_filter.mp hb).2
  have hperm_neg : (Finset.univ.filter fun j : Fin n => S (π j) < 0).card = n / 3 := by
    rw [← hS.2.2.2]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro b hb
      refine ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply b⟩
      simpa using (Finset.mem_filter.mp hb).2
  classical
  exact ⟨(hsplit (0 < ·)).symm.trans hperm_pos, (hsplit (· < 0)).symm.trans hperm_neg⟩

private lemma card_mod3_eq_two (m : ℕ) :
    (Finset.univ.filter fun j : Fin (3 * m) => (j.val + 1) % 3 = 2).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij (fun j _ => ⟨j.val / 3, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : (j₁.val + 1) % 3 = 2 := (Finset.mem_filter.mp hj₁).2
      have h2 : (j₂.val + 1) % 3 = 2 := (Finset.mem_filter.mp hj₂).2
      have hd : j₁.val / 3 = j₂.val / 3 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro q _
      refine ⟨⟨3 * q.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  · simp

/-- **Lemma 3.6** (`lemma:signproperties`, `main.tex:446-453`): in a bound-achieving solution `π`
of a nice instance `S`, the 1-indexed positions satisfy:
1. `π(i) > 0` iff `i ≡ 0` or `1 (mod 3)`,
2. `π(i) < 0` iff `i ≡ 2 (mod 3)`, and
3. `P^π_i = 0` whenever `i ≡ 0 (mod 3)`. -/
theorem lemma_sign_properties {n : ℕ} {S : Fin n → ℝ} (hS : IsNiceInstance S)
    {π : Equiv.Perm (Fin n)} (hba : IsBoundAchieving S π) (i : Fin n) :
    (0 < S (π i) ↔ (i.val + 1) % 3 = 0 ∨ (i.val + 1) % 3 = 1) ∧
    (S (π i) < 0 ↔ (i.val + 1) % 3 = 2) ∧
    ((i.val + 1) % 3 = 0 → prefixSum S π (i.val + 1) = 0) := by
  classical
  rcases hS.2.1 with ⟨k, hk⟩
  -- Prove the blockwise statement for all `m ≤ k` by induction on `m`.
  have hblock :
      ∀ m ≤ k,
        (∀ j : Fin n, j.val < 3 * m →
          ((j.val + 1) % 3 = 2 → S (π j) < 0) ∧
          ((j.val + 1) % 3 ≠ 2 → 0 < S (π j))) ∧
        prefixSum S π (3 * m) = 0 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun j hj => by omega, ?_⟩
      simp
    | succ m ih =>
      obtain ⟨hprev_sign, hprev_sum⟩ := ih (by omega)
      have hn0 : 0 < n := by omega
      have hnoboth := lemma_nobothpositive hn0 hS hba
      -- Count positives and negatives among the first `3 * m` positions.
      have hpref_counts :
          (Finset.univ.filter fun j : Fin (3 * m) => 0 < S (π ⟨j.val, by omega⟩)).card = 2 * m ∧
          (Finset.univ.filter fun j : Fin (3 * m) => S (π ⟨j.val, by omega⟩) < 0).card = m := by
        have hpos_eq :
            (Finset.univ.filter fun j : Fin (3 * m) => 0 < S (π ⟨j.val, by omega⟩)) =
              (Finset.univ.filter fun j : Fin (3 * m) => (j.val + 1) % 3 ≠ 2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hprev_sign ⟨j.val, by omega⟩ j.isLt
          constructor
          · intro hp hmod; linarith [h1.1 hmod]
          · exact h1.2
        have hneg_eq :
            (Finset.univ.filter fun j : Fin (3 * m) => S (π ⟨j.val, by omega⟩) < 0) =
              (Finset.univ.filter fun j : Fin (3 * m) => (j.val + 1) % 3 = 2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hprev_sign ⟨j.val, by omega⟩ j.isLt
          constructor
          · intro hlt; by_contra hne; linarith [h1.2 hne]
          · exact h1.1
        rw [hpos_eq, hneg_eq]
        have hneg_card := card_mod3_eq_two m
        have htot := Finset.card_filter_add_card_filter_not (s :=
          (Finset.univ : Finset (Fin (3 * m))))
          (p := fun j => (j.val + 1) % 3 = 2)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        have hne_eq : (Finset.univ.filter fun j : Fin (3 * m) => ¬ (j.val + 1) % 3 = 2) =
            (Finset.univ.filter fun j : Fin (3 * m) => (j.val + 1) % 3 ≠ 2) := rfl
        rw [hne_eq] at htot
        exact ⟨by omega, hneg_card⟩
      -- Helper: any suffix starting at `r ≤ n` with `r + 2 ≤ n` satisfies `pos ≤ 2 * neg + 1`.
      have hno_bad_suffix : ∀ (r : ℕ) (hr : r + 2 ≤ n),
          (Finset.univ.filter fun j : Fin (n - r) => 0 < S (π ⟨r + j.val, by omega⟩)).card ≤
            2 * (Finset.univ.filter fun j : Fin (n - r) => S (π ⟨r + j.val, by omega⟩) < 0).card +
              1 := by
        intro r hr
        let f : Fin (n - r) → Bool := fun j => decide (0 < S (π ⟨r + j.val, by omega⟩))
        have hno3 : ∀ j : Fin (n - r), (hj : j.val + 2 < n - r) →
            ¬ (f j = true ∧ f ⟨j.val + 1, by omega⟩ = true ∧ f ⟨j.val + 2, hj⟩ = true) := by
          intro j hj ⟨h1, h2, h3⟩
          have hc := (corollary_no_three_consecutive hS hba ⟨r +
            j.val, by omega⟩ (by dsimp; omega)).1
          simp only [f, decide_eq_true_eq] at h1 h2 h3
          have e1 : (⟨(⟨r + j.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
              ⟨r + (j.val + 1), by omega⟩ := by ext; dsimp; omega
          have e2 : (⟨(⟨r + j.val, by omega⟩ : Fin n).val + 2, by dsimp; omega⟩ : Fin n) =
              ⟨r + (j.val + 2), by omega⟩ := by ext; dsimp; omega
          exact hc ⟨h1, by rwa [e1], by rwa [e2]⟩
        have hnotend : ¬ (f ⟨n - r - 2, by omega⟩ = true ∧ f ⟨n - r - 1, by omega⟩ = true) := by
          rintro ⟨h1, h2⟩
          simp only [f, decide_eq_true_eq] at h1 h2
          have e1 : (⟨r + (n - r - 2), by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
            ext; dsimp; omega
          have e2 : (⟨r + (n - r - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; dsimp; omega
          rw [e1] at h1; rw [e2] at h2
          rcases hnoboth.2 with hlt | hlt <;> linarith
        have hbnd := (card_true_bounds_of_no_three f hno3).2 (by omega) hnotend
        have htf :
            (Finset.univ.filter fun j : Fin (n - r) => f j = true) =
              (Finset.univ.filter fun j : Fin (n - r) => 0 < S (π ⟨r + j.val, by omega⟩)) := by
          ext j; simp [f]
        have hff :
            (Finset.univ.filter fun j : Fin (n - r) => f j = false) =
              (Finset.univ.filter fun j : Fin (n - r) => S (π ⟨r + j.val, by omega⟩) < 0) := by
          ext j
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
            not_lt]
          exact ⟨fun hle => lt_of_le_of_ne hle (hS.ne_zero _), fun hlt => le_of_lt hlt⟩
        rw [htf, hff] at hbnd
        exact hbnd
      -- Helper to prove `0 < S (π (3 * r))` whenever the first `3 * r` positions have `2 * r` pos
      -- and `r` neg.
      have hpos_of_counts : ∀ (r : ℕ) (hr : 3 * r < n),
          (Finset.univ.filter fun j : Fin (3 * r) => 0 < S (π ⟨j.val, by omega⟩)).card = 2 * r →
          (Finset.univ.filter fun j : Fin (3 * r) => S (π ⟨j.val, by omega⟩) < 0).card = r →
          0 < S (π ⟨3 * r, hr⟩) := by
        intro r hr hp_cnt hn_cnt
        by_contra hle
        have hneg : S (π ⟨3 * r, hr⟩) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hS.ne_zero _)
        have hsc := suffix_pos_neg_counts hS π (3 * r + 1) (by omega)
        have hp1 : (Finset.univ.filter fun j : Fin (3 * r + 1) =>
            0 < S (π ⟨j.val, by omega⟩)).card = 2 * r := by
          rw [← Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun j : Fin (3 * r + 1) => 0 < S (π ⟨j.val, by omega⟩)))
            (p := fun j : Fin (3 * r + 1) => j.val < 3 * r)]
          have hlast :
              (Finset.univ.filter (fun j : Fin (3 * r + 1) => 0 < S (π ⟨j.val, by omega⟩)) |>.filter
                (fun j : Fin (3 * r + 1) => ¬ j.val < 3 * r)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hj hnot
            have hv : (⟨j.val, by omega⟩ : Fin n) = ⟨3 * r, hr⟩ := by ext; dsimp; omega
            have hlt := (Finset.mem_filter.mp hj).2
            rw [hv] at hlt; linarith
          have hleft :
              (Finset.univ.filter (fun j : Fin (3 * r + 1) => 0 < S (π ⟨j.val, by omega⟩)) |>.filter
                (fun j : Fin (3 * r + 1) => j.val < 3 * r)).card =
                (Finset.univ.filter fun j : Fin (3 * r) => 0 < S (π ⟨j.val, by omega⟩)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩,
                  rfl⟩
          rw [hlast, add_zero, hleft, hp_cnt]
        have hn1 : (Finset.univ.filter fun j : Fin (3 * r + 1) =>
            S (π ⟨j.val, by omega⟩) < 0).card = r + 1 := by
          rw [← Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun j : Fin (3 * r + 1) => S (π ⟨j.val, by omega⟩) < 0))
            (p := fun j : Fin (3 * r + 1) => j.val < 3 * r)]
          have hlast :
              (Finset.univ.filter (fun j : Fin (3 * r + 1) => S (π ⟨j.val, by omega⟩) < 0) |>.filter
                (fun j : Fin (3 * r + 1) => ¬ j.val < 3 * r)).card = 1 := by
            have heq :
                (Finset.univ.filter (fun j : Fin (3 * r +
                  1) => S (π ⟨j.val, by omega⟩) < 0) |>.filter
                  (fun j : Fin (3 * r + 1) => ¬ j.val < 3 * r)) = {⟨3 * r, by omega⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton,
                Fin.ext_iff]
              constructor
              · intro ⟨_, hge⟩; omega
              · intro hj
                have hv : (⟨j.val, by omega⟩ : Fin n) = ⟨3 * r, hr⟩ := Fin.ext hj
                exact ⟨by rwa [hv], by omega⟩
            rw [heq]; simp
          have hleft :
              (Finset.univ.filter (fun j : Fin (3 * r + 1) => S (π ⟨j.val, by omega⟩) < 0) |>.filter
                (fun j : Fin (3 * r + 1) => j.val < 3 * r)).card =
                (Finset.univ.filter fun j : Fin (3 * r) => S (π ⟨j.val, by omega⟩) < 0).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩,
                  rfl⟩
          rw [hlast, hleft, hn_cnt]
        have hbnd := hno_bad_suffix (3 * r + 1) (by omega)
        omega
      -- Step 1: `S (π (3 * m)) > 0`.
      have hs0 : 0 < S (π ⟨3 * m, by omega⟩) :=
        hpos_of_counts m (by omega) hpref_counts.1 hpref_counts.2
      -- Step 2: `S (π (3 * m + 1)) < 0`.
      have hs1 : S (π ⟨3 * m + 1, by omega⟩) < 0 := by
        by_contra hle
        have hp1 : 0 < S (π ⟨3 * m + 1, by omega⟩) :=
          lt_of_le_of_ne (not_lt.mp hle) (hS.ne_zero _).symm
        have hz := lemma_two_consecutive_prefix_zero hS hba ⟨3 * m, by omega⟩ (by dsimp; omega)
          (Or.inl ⟨hs0, hp1⟩)
        have hstep := prefixSum_succ S π ⟨3 * m, by omega⟩
        dsimp only at hz hstep
        linarith
      -- Step 3: `S (π (3 * m + 2)) > 0`.
      have hs2 : 0 < S (π ⟨3 * m + 2, by omega⟩) := by
        by_contra hle
        have hn2 : S (π ⟨3 * m + 2, by omega⟩) < 0 :=
          lt_of_le_of_ne (not_lt.mp hle) (hS.ne_zero _)
        have hsc := suffix_pos_neg_counts hS π (3 * m + 3) (by omega)
        have hfirst3 (P : ℝ → Prop) [DecidablePred P] :
            (Finset.univ.filter fun j : Fin (3 * m + 3) => P (S (π ⟨j.val, by omega⟩))).card =
              (Finset.univ.filter fun j : Fin (3 * m) => P (S (π ⟨j.val, by omega⟩))).card +
              (Finset.univ.filter fun j : Fin 3 => P (S (π ⟨3 * m + j.val, by omega⟩))).card := by
          rw [← Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun j : Fin (3 * m + 3) => P (S (π ⟨j.val, by omega⟩))))
            (p := fun j : Fin (3 * m + 3) => j.val < 3 * m)]
          congr 1
          · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, j.isLt⟩,
                  rfl⟩
          · refine Finset.card_bij (fun j hj => ⟨j.val - 3 * m, by
              have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
            · intro j hj
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
              have h2 : ¬ j.val < 3 * m := (Finset.mem_filter.mp hj).2
              have hv : (⟨3 * m + (j.val - 3 * m), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := by
                ext; dsimp; omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv] using h1⟩
            · intro j₁ hj₁ j₂ hj₂ h
              have h1 : ¬ j₁.val < 3 * m := (Finset.mem_filter.mp hj₁).2
              have h2 : ¬ j₂.val < 3 * m := (Finset.mem_filter.mp hj₂).2
              have hv : j₁.val - 3 * m = j₂.val - 3 * m := by simpa using congrArg Fin.val h
              exact Fin.ext (by omega)
            · intro j hj
              refine ⟨⟨3 * m + j.val, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                  by dsimp; omega⟩, ?_⟩
              ext; dsimp; omega
        have hp_blk : (Finset.univ.filter fun j : Fin 3 =>
            0 < S (π ⟨3 * m + j.val, by omega⟩)).card = 1 := by
          have heq : (Finset.univ.filter fun j : Fin 3 =>
              0 < S (π ⟨3 * m + j.val, by omega⟩)) = {0} := by
            ext j; fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.isValue]
            · exact iff_of_true (by simpa using hs0) rfl
            · exact iff_of_false (by linarith) (by decide)
            · exact iff_of_false (by linarith) (by decide)
          rw [heq]; simp
        have hn_blk : (Finset.univ.filter fun j : Fin 3 =>
            S (π ⟨3 * m + j.val, by omega⟩) < 0).card = 2 := by
          have heq : (Finset.univ.filter fun j : Fin 3 =>
              S (π ⟨3 * m + j.val, by omega⟩) < 0) = {1, 2} := by
            ext j; fin_cases j <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.isValue]
            · exact iff_of_false (by simpa using hs0.le) (by decide)
            · exact iff_of_true hs1 (by decide)
            · exact iff_of_true hn2 (by decide)
          rw [heq]; simp
        have hp3 := hfirst3 (0 < ·)
        have hn3 := hfirst3 (· < 0)
        rw [hpref_counts.1, hp_blk] at hp3
        rw [hpref_counts.2, hn_blk] at hn3
        by_cases hmk : m + 1 = k
        · omega
        · have hbnd := hno_bad_suffix (3 * m + 3) (by omega)
          omega
      -- Step 4: `prefixSum S π (3 * (m + 1)) = 0`.
      have hnew_sign :
          ∀ j : Fin n, j.val < 3 * (m + 1) →
            ((j.val + 1) % 3 = 2 → S (π j) < 0) ∧
            ((j.val + 1) % 3 ≠ 2 → 0 < S (π j)) := by
        intro j hj
        by_cases hlt : j.val < 3 * m
        · exact hprev_sign j hlt
        · have hcases : j.val = 3 * m ∨ j.val = 3 * m + 1 ∨ j.val = 3 * m + 2 := by omega
          rcases hcases with h | h | h
          · have hj' : j = ⟨3 * m, by omega⟩ := Fin.ext h
            rw [hj']; exact ⟨fun hm => by dsimp at hm; omega, fun _ => hs0⟩
          · have hj' : j = ⟨3 * m + 1, by omega⟩ := Fin.ext h
            rw [hj']; exact ⟨fun _ => hs1, fun hm => by dsimp at hm; omega⟩
          · have hj' : j = ⟨3 * m + 2, by omega⟩ := Fin.ext h
            rw [hj']; exact ⟨fun hm => by dsimp at hm; omega, fun _ => hs2⟩
      have hnew_sum : prefixSum S π (3 * (m + 1)) = 0 := by
        by_cases hmk : m + 1 = k
        · have h3n : 3 * (m + 1) = n := by omega
          rw [h3n, prefixSum_full, hS.1]
        · have hpos_eq :
              (Finset.univ.filter fun j : Fin (3 * (m + 1)) => 0 < S (π ⟨j.val, by omega⟩)) =
                (Finset.univ.filter fun j : Fin (3 * (m + 1)) => (j.val + 1) % 3 ≠ 2) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := hnew_sign ⟨j.val, by omega⟩ j.isLt
            constructor
            · intro hp hmod; linarith [h1.1 hmod]
            · exact h1.2
          have hneg_eq :
              (Finset.univ.filter fun j : Fin (3 * (m + 1)) => S (π ⟨j.val, by omega⟩) < 0) =
                (Finset.univ.filter fun j : Fin (3 * (m + 1)) => (j.val + 1) % 3 = 2) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := hnew_sign ⟨j.val, by omega⟩ j.isLt
            constructor
            · intro hlt; by_contra hne; linarith [h1.2 hne]
            · exact h1.1
          have hneg_card := card_mod3_eq_two (m + 1)
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (3 * (m + 1))))) (p := fun j => (j.val + 1) % 3 = 2)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          have hne_eq :
              (Finset.univ.filter fun j : Fin (3 * (m + 1)) => ¬ (j.val + 1) % 3 = 2) =
                (Finset.univ.filter fun j : Fin (3 * (m + 1)) => (j.val + 1) % 3 ≠ 2) := rfl
          rw [hne_eq] at htot
          have hs3 := hpos_of_counts (m + 1) (by omega) (by rw [hpos_eq]; omega)
            (by rw [hneg_eq]; exact hneg_card)
          have e3 : (⟨(⟨3 * m + 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
              ⟨3 * (m + 1), by omega⟩ := by ext; dsimp; omega
          have hz := lemma_two_consecutive_prefix_zero hS hba ⟨3 * m +
            2, by omega⟩ (by dsimp; omega)
            (Or.inl ⟨hs2, by rwa [e3]⟩)
          simpa [Nat.mul_add] using hz
      exact ⟨hnew_sign, hnew_sum⟩
  obtain ⟨hall, -⟩ := hblock k le_rfl
  have hi_sign := hall i (by omega)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hp
      have hne2 : (i.val + 1) % 3 ≠ 2 := fun h2 => by linarith [hi_sign.1 h2]
      omega
    · intro hmod
      exact hi_sign.2 (by omega)
  · constructor
    · intro hn
      by_contra hne2
      linarith [hi_sign.2 hne2]
    · exact hi_sign.1
  · intro h0
    have hq : 3 * ((i.val + 1) / 3) = i.val + 1 := by omega
    have hqm : (i.val + 1) / 3 ≤ k := by omega
    rw [← hq]
    exact (hblock ((i.val + 1) / 3) hqm).2

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3.1:
`S = (1, -3, 2, 4, -9, 5)` is a nonempty nice instance of size `n = 6` with bound-achieving
permutation `π = id`. -/
theorem niceInstance_boundAchieving_nonvacuity :
    ∃ (S : Fin 6 → ℝ) (π : Equiv.Perm (Fin 6)), IsNiceInstance S ∧ IsBoundAchieving S π := by
  let S : Fin 6 → ℝ := ![1, -3, 2, 4, -9, 5]
  refine ⟨S, Equiv.refl (Fin 6), ?_, ?_⟩
  · refine ⟨?_, ⟨2, rfl⟩, ?_, ?_⟩
    · simp only [Fin.sum_univ_six, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · have hpos : (Finset.univ.filter fun i : Fin 6 => 0 < S i) = {0, 2, 3, 5} := by
        ext i; fin_cases i <;>
          simp [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hpos]; decide
    · have hneg : (Finset.univ.filter fun i : Fin 6 => S i < 0) = {1, 4} := by
        ext i; fin_cases i <;>
          simp [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hneg]; decide
  · rw [IsBoundAchieving, minPrefixSumCost_eq_sum]
    have hp1 : prefixSum S (Equiv.refl (Fin 6)) 1 = 1 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (0 : Fin 6)
      simp only [Fin.val_zero, zero_add, prefixSum_zero, Equiv.refl_apply, S,
        Matrix.cons_val_zero] at h
      exact h
    have hp2 : prefixSum S (Equiv.refl (Fin 6)) 2 = -2 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (1 : Fin 6)
      simp only [Fin.val_one, Nat.reduceAdd, hp1, Equiv.refl_apply, S,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    have hp3 : prefixSum S (Equiv.refl (Fin 6)) 3 = 0 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (2 : Fin 6)
      simp only [Fin.val_two, Nat.reduceAdd, hp2, Equiv.refl_apply, S,
        Matrix.cons_val] at h
      linarith
    have hp4 : prefixSum S (Equiv.refl (Fin 6)) 4 = 4 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (3 : Fin 6)
      simp only [show ((3 : Fin 6) : ℕ) = 3 from rfl, Nat.reduceAdd, hp3, Equiv.refl_apply, S,
        Matrix.cons_val] at h
      linarith
    have hp5 : prefixSum S (Equiv.refl (Fin 6)) 5 = -5 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (4 : Fin 6)
      simp only [show ((4 : Fin 6) : ℕ) = 4 from rfl, Nat.reduceAdd, hp4, Equiv.refl_apply, S,
        Matrix.cons_val] at h
      linarith
    have hp6 : prefixSum S (Equiv.refl (Fin 6)) 6 = 0 := by
      have h := prefixSum_succ S (Equiv.refl (Fin 6)) (5 : Fin 6)
      simp only [show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.reduceAdd, hp5, Equiv.refl_apply, S,
        Matrix.cons_val] at h
      linarith
    simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.reduceAdd, hp1, hp2, hp3, hp4, hp5, hp6, S,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

end Papers.arxiv_2506_21175
