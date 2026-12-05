module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Emmerich, "Minimum Riesz s-Energy
   Subset Selection in Ordered Point Sets via Dynamic Programming", arXiv:2502.01163,
   https://arxiv.org/abs/2502.01163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01163.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2502_01163.Theory

/-!
# 2D Pareto Front Examples, Non-Nestedness (Greedy Failure), and DP Counterexample

This module formalizes Sections 3.5 and 3.6 (`main.tex:340-555`, Figures `fig:subset3`,
`fig:subset4`, and `fig:counterex`) of Michael Emmerich, *"Minimum Riesz s-Energy Subset Selection
in Ordered Point Sets via Dynamic Programming"* (`arXiv:2502.01163`).

## Main definitions

* `ex2D1Points`: the 6-point 2D Pareto front
  `{(1,15), (5,10), (8,4), (13,3), (15,2), (17,1)}` (`main.tex:344`).
* `ex2D2Points`: the 7-point 2D Pareto front
  `{(2,20), (4,18), (6,16), (9,12), (11,8), (14,5), (17,3)}` (`main.tex:468, 476`).

## Main results

* `ex2D1_k3_dp_and_optimal`, `ex2D1_k4_dp_and_optimal`: exact verification of 2D Example 1 for
  `k = 3` (selecting `{P₁, P₃, P₆}`, energy in `(0.229, 0.230)`) and `k = 4` (selecting
  `{P₁, P₂, P₃, P₆}`, energy in `(0.601, 0.602)`), confirming DP equals brute force.
* `ex2D2_k3_dp_and_optimal`, `ex2D2_k4_dp_and_optimal`: exact verification of 2D Example 2 for
  `k = 3` (selecting `{P₁, P₄, P₇}`, matching brute force) and `k = 4` (selecting
  `{P₁, P₃, P₅, P₇}`, matching brute force).
* `ex2D2_greedy_fails`: formal proof of the non-nestedness / greedy-failure property
  (`main.tex:44, 470`): the unique optimal 3-subset `{P₁, P₄, P₇}` is not contained in the unique
  optimal 4-subset `{P₁, P₃, P₅, P₇}`, so neither forward greedy insertion nor backward greedy
  deletion can produce optimal subsets.
* `ex2D2_k5_counterexample` and `dp2D_not_always_optimal`: formal proof of the flagship
  counterexample (`main.tex:473-555`, `fig:counterex`): on `ex2D2Points` with `k = 5, s = 1`,
  Algorithm 2 (`alg:dp2d`) outputs `[0, 2, 3, 4, 6]` with energy in `(1.181, 1.182)`, whereas
  brute force finds the unique global minimizer `[0, 2, 3, 5, 6]` with strictly smaller energy in
  `(1.175, 1.176)`, demonstrating that DP is not always globally optimal.
* `ex2D2_k4_subproblem_mechanism`: isolates the exact Bellman subproblem failure at `(i = 5, r = 4)`
  where `E({0, 2, 4, 5}) < E({0, 2, 3, 5})` yet `E({0, 2, 3, 5, 6}) < E({0, 2, 4, 5, 6})`.
-/

public section

namespace Papers.arxiv_2502_01163

/-! ### Rational interval certification machinery for exact Euclidean Riesz `1`-energy -/

section IntervalCertification

/-- Exact integer-scaled inverse square-root bounds: if `a^2 * m ≤ D^2 ≤ b^2 * m` with `0 < m`
and `0 < D`, then `(a : ℝ) / D ≤ 1 / √m ≤ (b : ℝ) / D`. -/
private lemma inv_sqrt_nat_bounds {m a b D : ℕ} (hm : 0 < m) (hD : 0 < D)
    (hlo : a ^ 2 * m ≤ D ^ 2) (hhi : D ^ 2 ≤ b ^ 2 * m) :
    (a : ℝ) / (D : ℝ) ≤ 1 / Real.sqrt (m : ℝ) ∧
      1 / Real.sqrt (m : ℝ) ≤ (b : ℝ) / (D : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hloR : ((a : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have hcast : (a : ℝ) ^ 2 * (m : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hlo
    rw [mul_pow, Real.sq_sqrt (le_of_lt hmR)]
    exact hcast
  have hhiR : (D : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
    have hcast : (D : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (m : ℝ) := by exact_mod_cast hhi
    rw [mul_pow, Real.sq_sqrt (le_of_lt hmR)]
    exact hcast
  have h1 : (a : ℝ) * Real.sqrt (m : ℝ) ≤ (D : ℝ) := by
    have hnn : 0 ≤ (a : ℝ) * Real.sqrt (m : ℝ) := by positivity
    nlinarith
  have h2 : (D : ℝ) ≤ (b : ℝ) * Real.sqrt (m : ℝ) := by
    have hnn : 0 ≤ (b : ℝ) * Real.sqrt (m : ℝ) := by positivity
    nlinarith
  constructor
  · rw [div_le_div_iff₀ hDR hsqPos]
    linarith
  · rw [div_le_div_iff₀ hsqPos hDR]
    linarith

/-- Sum of an upper-triangular integer weight table over all ordered pairs `p < q` in `S`. -/
private def sumPairNat {n : ℕ} (M : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), M p q

/-- Fast pure-list sum of an upper-triangular integer weight table over a strictly sorted list. -/
private def sumPairList {n : ℕ} (M : Fin n → Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | a :: as => (as.map (M a)).sum + sumPairList M as

/-- All length-`k` order-preserving sublists of `l`. -/
private def sublistsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (sublistsOfLen k as).map (a :: ·) ++ sublistsOfLen (k + 1) as

private lemma mem_sublistsOfLen_of_sublist {α : Type*} {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    l₁ ∈ sublistsOfLen l₁.length l₂ := by
  induction h with
  | slnil => simp [sublistsOfLen]
  | @cons l₁' l₂' a _ ih =>
      cases l₁' with
      | nil => simp [sublistsOfLen]
      | cons b bs =>
          simp only [List.length_cons, sublistsOfLen, List.mem_append]
          exact Or.inr ih
  | cons_cons a _ ih =>
      simp only [List.length_cons, sublistsOfLen, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih, rfl⟩

private lemma sublist_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → List.Sublist l₁ l₂
  | [], _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => nomatch hsub a (List.mem_cons_self ..)
  | a :: as, b :: bs, h1, h2, hsub => by
      have ha : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
      rw [List.mem_cons] at ha
      rcases ha with rfl | habs
      · refine List.Sublist.cons_cons a (sublist_of_pairwise_lt h1.of_cons h2.of_cons fun x hx ↦ ?_)
        have hax : a < x := (List.pairwise_cons.mp h1).1 x hx
        have hxin : x ∈ a :: bs := hsub x (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hxin with rfl | hxb
        · exact (lt_irrefl _ hax).elim
        · exact hxb
      · have hba : b < a := (List.pairwise_cons.mp h2).1 a habs
        refine List.Sublist.cons b (sublist_of_pairwise_lt h1 h2.of_cons fun x hx ↦ ?_)
        have hxin : x ∈ b :: bs := hsub x hx
        rcases List.mem_cons.mp hxin with rfl | hxb
        · exfalso
          rcases List.mem_cons.mp hx with hEq | hmem
          · exact lt_irrefl _ (hEq ▸ hba)
          · exact lt_asymm hba ((List.pairwise_cons.mp h1).1 _ hmem)
        · exact hxb

private lemma pairwise_lt_sort {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private lemma sumPairNat_toFinset_eq_sumPairList {n : ℕ} (M : Fin n → Fin n → ℕ) :
    ∀ {l : List (Fin n)}, l.Pairwise (· < ·) → sumPairNat M l.toFinset = sumPairList M l
  | [], _ => by simp [sumPairNat, sumPairList]
  | a :: as, hpa => by
      obtain ⟨ha_lt, has_pw⟩ := List.pairwise_cons.mp hpa
      have ha_notMem : a ∉ as.toFinset := by
        intro h
        exact lt_irrefl a (ha_lt a (List.mem_toFinset.mp h))
      have has_nodup : as.Nodup := has_pw.imp ne_of_lt
      have hfilter_a : (insert a as.toFinset).filter (fun q ↦ a < q) = as.toFinset := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨rfl | hq, haq⟩
          · exact (lt_irrefl _ haq).elim
          · exact hq
        · intro hq
          exact ⟨Or.inr hq, ha_lt q hq⟩
      have hfilter_p : ∀ p ∈ as.toFinset,
          (insert a as.toFinset).filter (fun q ↦ p < q) = as.toFinset.filter (fun q ↦ p < q) := by
        intro p hp
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hpq⟩
          · exact (lt_asymm (ha_lt p (List.mem_toFinset.mp hp)) hpq).elim
          · exact ⟨hq, hpq⟩
        · rintro ⟨hq, hpq⟩
          exact ⟨Or.inr hq, hpq⟩
      have hhead : ∑ q ∈ as.toFinset, M a q = (as.map (M a)).sum := by
        rw [List.sum_toFinset _ has_nodup]
      have htail :
          ∑ p ∈ as.toFinset, ∑ q ∈ (insert a as.toFinset).filter (fun q ↦ p < q), M p q =
            sumPairNat M as.toFinset := by
        unfold sumPairNat
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hfilter_p p hp]
      rw [List.toFinset_cons]
      change ∑ p ∈ insert a as.toFinset,
          ∑ q ∈ (insert a as.toFinset).filter (fun q ↦ p < q), M p q =
        (as.map (M a)).sum + sumPairList M as
      rw [Finset.sum_insert ha_notMem, hfilter_a, hhead, htail,
        sumPairNat_toFinset_eq_sumPairList M has_pw]

private lemma sumPairNat_eq_sumPairList_sort {n : ℕ} (M : Fin n → Fin n → ℕ)
    (S : Finset (Fin n)) :
    sumPairNat M S = sumPairList M (S.sort (· ≤ ·)) := by
  have h := sumPairNat_toFinset_eq_sumPairList M (pairwise_lt_sort S)
  simpa [Finset.sort_toFinset] using h

/-- Pairwise integer interval bounds lift to global two-sided bounds on `rieszEnergy P 1 S`. -/
private lemma rieszEnergy_one_nat_bounds {n D : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (lo hi : Fin n → Fin n → ℕ)
    (hpair : ∀ i j : Fin n, i < j →
      (lo i j : ℝ) / (D : ℝ) ≤ 1 / dist (P i) (P j) ∧
        1 / dist (P i) (P j) ≤ (hi i j : ℝ) / (D : ℝ))
    (S : Finset (Fin n)) :
    (sumPairNat lo S : ℝ) / (D : ℝ) ≤ rieszEnergy P 1 S ∧
      rieszEnergy P 1 S ≤ (sumPairNat hi S : ℝ) / (D : ℝ) := by
  have h := rieszEnergy_bounds P 1 S
    (fun i j ↦ (lo i j : ℝ) / (D : ℝ))
    (fun i j ↦ (hi i j : ℝ) / (D : ℝ))
    (fun p _ q _ hpq ↦ by simpa [Real.rpow_one] using hpair p q hpq)
  have hsum : ∀ M : Fin n → Fin n → ℕ,
      (∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), (M p q : ℝ) / (D : ℝ)) =
        (sumPairNat M S : ℝ) / (D : ℝ) := by
    intro M
    simp only [sumPairNat, Nat.cast_sum, Finset.sum_div]
  rw [hsum lo, hsum hi] at h
  exact h

/-- Certified brute-force unique optimality via fast pure-list enumeration over
`sublistsOfLen k (List.finRange n)`. -/
private lemma isUniqueOptimalSubset_of_listCert {n D k : ℕ} (hD : 0 < D)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (lo hi : Fin n → Fin n → ℕ)
    (hpair : ∀ i j : Fin n, i < j →
      (lo i j : ℝ) / (D : ℝ) ≤ 1 / dist (P i) (P j) ∧
        1 / dist (P i) (P j) ≤ (hi i j : ℝ) / (D : ℝ))
    (lS : List (Fin n)) (hlS_pw : lS.Pairwise (· < ·)) (hlS_len : lS.length = k)
    (hcert : ∀ l ∈ sublistsOfLen k (List.finRange n),
      l ≠ lS → sumPairList hi lS < sumPairList lo l) :
    IsUniqueOptimalSubset P 1 k lS.toFinset := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnodup : lS.Nodup := hlS_pw.imp ne_of_lt
  have hScard : lS.toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hnodup, hlS_len]
  rw [isUniqueOptimalSubset_iff]
  refine ⟨hScard, fun T hTcard hne ↦ ?_⟩
  set lT : List (Fin n) := T.sort (· ≤ ·)
  have hlT_pw : lT.Pairwise (· < ·) := pairwise_lt_sort T
  have hlT_sub : List.Sublist lT (List.finRange n) :=
    sublist_of_pairwise_lt hlT_pw (List.pairwise_lt_finRange n) (fun x _ ↦ List.mem_finRange x)
  have hlT_len : lT.length = k := by
    rw [Finset.length_sort, hTcard]
  have hlT_mem : lT ∈ sublistsOfLen k (List.finRange n) := by
    rw [← hlT_len]
    exact mem_sublistsOfLen_of_sublist hlT_sub
  have hlT_ne : lT ≠ lS := by
    intro heq
    apply hne
    have hto : lT.toFinset = lS.toFinset := congrArg List.toFinset heq
    simpa [lT, Finset.sort_toFinset] using hto
  have hS := (rieszEnergy_one_nat_bounds P lo hi hpair lS.toFinset).2
  have hT := (rieszEnergy_one_nat_bounds P lo hi hpair T).1
  rw [sumPairNat_toFinset_eq_sumPairList hi hlS_pw] at hS
  rw [sumPairNat_eq_sumPairList_sort lo T] at hT
  have hlt : sumPairList hi lS < sumPairList lo lT := hcert lT hlT_mem hlT_ne
  have hdiv : (sumPairList hi lS : ℝ) / (D : ℝ) < (sumPairList lo lT : ℝ) / (D : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hDR
  linarith

/-- Recursive subset table constructed from a certified DP predecessor matrix `pred m i`. -/
private def certSubset {n : ℕ} (pred : ℕ → Fin n → Fin n) : ℕ → Fin n → Finset (Fin n)
  | 0, i => {i}
  | m + 1, i => insert i (certSubset pred m (pred m i))

private lemma certSubset_le_of_pred {n : ℕ} (pred : ℕ → Fin n → Fin n) (K : ℕ)
    (hpred : ∀ m < K, ∀ i : Fin n, m + 1 ≤ i.1 → m ≤ (pred m i).1 ∧ (pred m i).1 < i.1) :
    ∀ m ≤ K, ∀ i : Fin n, m ≤ i.1 → ∀ j ∈ certSubset pred m i, j ≤ i := by
  intro m
  induction m with
  | zero =>
      intro _ i _ j hj
      simp only [certSubset, Finset.mem_singleton] at hj
      exact le_of_eq hj
  | succ m ih =>
      intro hmK i hi_le j hj
      simp only [certSubset, Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact le_rfl
      · have hp := hpred m (by omega) i hi_le
        have hle := ih (by omega) (pred m i) hp.1 j hj
        exact le_of_lt (lt_of_le_of_lt hle hp.2)

/-- Certified exact DP table evaluation across layers `m ≤ K` from strict integer interval
separation at every transition. -/
private lemma dpTable_eq_of_natCert {n D K : ℕ} (hD : 0 < D)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (lo hi : Fin n → Fin n → ℕ)
    (hpair : ∀ i j : Fin n, i < j →
      (lo i j : ℝ) / (D : ℝ) ≤ 1 / dist (P i) (P j) ∧
        1 / dist (P i) (P j) ≤ (hi i j : ℝ) / (D : ℝ))
    (pred : ℕ → Fin n → Fin n)
    (hpred : ∀ m < K, ∀ i : Fin n, m + 1 ≤ i.1 → m ≤ (pred m i).1 ∧ (pred m i).1 < i.1)
    (hstep : ∀ m < K, ∀ i : Fin n, m + 1 ≤ i.1 → ∀ p : Fin n, m ≤ p.1 → p.1 < i.1 →
      p ≠ pred m i →
        sumPairNat hi (insert i (certSubset pred m (pred m i))) <
          sumPairNat lo (insert i (certSubset pred m p))) :
    ∀ m ≤ K, ∀ i : Fin n, m ≤ i.1 →
      dpTable P 1 (m + 1) i =
        some ⟨rieszEnergy P 1 (certSubset pred m i), certSubset pred m i⟩ := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hmax := certSubset_le_of_pred pred K hpred
  intro m
  induction m with
  | zero =>
      intro _ i _
      simp [certSubset]
  | succ m ih =>
      intro hmK i hi_le
      let f : Fin n → DPEntry n :=
        fun p ↦ ⟨rieszEnergy P 1 (certSubset pred m p), certSubset pred m p⟩
      have hf : ∀ p ∈ dpPredIndices n m i, dpTable P 1 (m + 1) p = some (f p) := by
        intro p hp
        rw [mem_dpPredIndices_iff] at hp
        exact ih (by omega) p hp.1
      rw [dpTable_succ_succ, dpStep_eq_foldl_map P 1 m _ i f hf]
      have hcand_eq : ∀ p ∈ dpPredIndices n m i,
          (⟨(f p).energy + rieszDelta P 1 (f p).subset i, insert i (f p).subset⟩ : DPEntry n) =
            ⟨rieszEnergy P 1 (insert i (certSubset pred m p)),
              insert i (certSubset pred m p)⟩ := by
        intro p hp
        rw [mem_dpPredIndices_iff] at hp
        have hlt : ∀ j ∈ certSubset pred m p, j < i := fun j hj ↦
          lt_of_le_of_lt (hmax m (by omega) p hp.1 j hj) hp.2
        refine DPEntry.ext ?_ rfl
        exact (rieszEnergy_insert_of_lt P 1 hlt).symm
      set pStar := pred m i
      have hpStar_bounds := hpred m (by omega) i hi_le
      have hpStar_mem : pStar ∈ dpPredIndices n m i := mem_dpPredIndices_iff.mpr hpStar_bounds
      have he_mem :
          (⟨rieszEnergy P 1 (certSubset pred (m + 1) i), certSubset pred (m + 1) i⟩ : DPEntry n) ∈
            (dpPredIndices n m i).map (fun p ↦
              ⟨(f p).energy + rieszDelta P 1 (f p).subset i, insert i (f p).subset⟩) := by
        rw [List.mem_map]
        refine ⟨pStar, hpStar_mem, ?_⟩
        rw [hcand_eq pStar hpStar_mem]
        rfl
      refine foldl_updateBest_eq_of_strictMin he_mem ?_
      intro c hc hne
      rw [List.mem_map] at hc
      obtain ⟨p, hpmem, rfl⟩ := hc
      rw [hcand_eq p hpmem] at hne ⊢
      have hp_ne : p ≠ pStar := by
        intro heq
        apply hne
        rw [heq]
        rfl
      rw [mem_dpPredIndices_iff] at hpmem
      have hlt_nat : sumPairNat hi (certSubset pred (m + 1) i) <
          sumPairNat lo (insert i (certSubset pred m p)) :=
        hstep m (by omega) i hi_le p hpmem.1 hpmem.2 hp_ne
      have hhi := (rieszEnergy_one_nat_bounds P lo hi hpair (certSubset pred (m + 1) i)).2
      have hlo := (rieszEnergy_one_nat_bounds P lo hi hpair (insert i (certSubset pred m p))).1
      have hdiv :
          (sumPairNat hi (certSubset pred (m + 1) i) : ℝ) / (D : ℝ) <
            (sumPairNat lo (insert i (certSubset pred m p)) : ℝ) / (D : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt_nat) hDR
      linarith

/-- Certified final selection `dpSelect P 1 (kPrev + 1)` from a certified DP table. -/
private lemma dpSelect_eq_of_natCert {n D kPrev : ℕ} (hD : 0 < D)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (lo hi : Fin n → Fin n → ℕ)
    (hpair : ∀ i j : Fin n, i < j →
      (lo i j : ℝ) / (D : ℝ) ≤ 1 / dist (P i) (P j) ∧
        1 / dist (P i) (P j) ≤ (hi i j : ℝ) / (D : ℝ))
    (Srow : Fin n → Finset (Fin n))
    (hrow : ∀ i : Fin n, kPrev ≤ i.1 →
      dpTable P 1 (kPrev + 1) i = some ⟨rieszEnergy P 1 (Srow i), Srow i⟩)
    (iStar : Fin n) (hiStar : kPrev ≤ iStar.1)
    (hfinal : ∀ i : Fin n, kPrev ≤ i.1 → i ≠ iStar →
      sumPairNat hi (Srow iStar) < sumPairNat lo (Srow i)) :
    dpSelect P 1 (kPrev + 1) = some ⟨rieszEnergy P 1 (Srow iStar), Srow iStar⟩ := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let f : Fin n → DPEntry n := fun i ↦ ⟨rieszEnergy P 1 (Srow i), Srow i⟩
  have hf : ∀ i ∈ dpEndIndices n kPrev, dpTable P 1 (kPrev + 1) i = some (f i) := by
    intro i hi_mem
    rw [mem_dpEndIndices_iff] at hi_mem
    exact hrow i hi_mem
  rw [dpSelect_succ_eq_foldl_map P 1 kPrev f hf]
  have hiStar_mem : iStar ∈ dpEndIndices n kPrev := mem_dpEndIndices_iff.mpr hiStar
  have he_mem : f iStar ∈ (dpEndIndices n kPrev).map f := List.mem_map.mpr ⟨iStar, hiStar_mem, rfl⟩
  refine foldl_updateBest_eq_of_strictMin he_mem ?_
  intro c hc hne
  rw [List.mem_map] at hc
  obtain ⟨i, himem, rfl⟩ := hc
  have hi_ne : i ≠ iStar := fun heq ↦ hne (heq ▸ rfl)
  rw [mem_dpEndIndices_iff] at himem
  have hlt_nat := hfinal i himem hi_ne
  have hhi := (rieszEnergy_one_nat_bounds P lo hi hpair (Srow iStar)).2
  have hlo := (rieszEnergy_one_nat_bounds P lo hi hpair (Srow i)).1
  have hdiv :
      (sumPairNat hi (Srow iStar) : ℝ) / (D : ℝ) < (sumPairNat lo (Srow i) : ℝ) / (D : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt_nat) hDR
  linarith

end IntervalCertification

/-! ### 2D Example 1 (`main.tex:340-387, 420-440`) -/

section Example2D1

private def ex2D1Coords : Fin 6 → ℕ × ℕ :=
  ![(1, 15), (5, 10), (8, 4), (13, 3), (15, 2), (17, 1)]

/-- The 6-point 2D Pareto front `P₁=(1,15), P₂=(5,10), P₃=(8,4), P₄=(13,3), P₅=(15,2), P₆=(17,1)`
from Section 3.5 (`main.tex:344`). -/
noncomputable def ex2D1Points (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2D ((ex2D1Coords i).1 : ℝ) ((ex2D1Coords i).2 : ℝ)

/-- `ex2D1Points` is a strictly sorted 2D Pareto front. -/
theorem ex2D1Points_isStrictlySortedParetoFront : IsStrictlySortedParetoFront ex2D1Points := by
  rw [isStrictlySortedParetoFront_iff]
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex2D1Points, ex2D1Coords] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex2D1Points, ex2D1Coords] <;> norm_num

/-- `ex2D1Points` is mutually non-dominated (`main.tex:342`). -/
theorem ex2D1Points_isNonDominated : IsNonDominated ex2D1Points :=
  ex2D1Points_isStrictlySortedParetoFront.isNonDominated

private def ex2D1SqDist (i j : Fin 6) : ℕ :=
  let dx := (ex2D1Coords j).1 - (ex2D1Coords i).1
  let dy := (ex2D1Coords i).2 - (ex2D1Coords j).2
  dx ^ 2 + dy ^ 2

private def ex2D1Lo : Fin 6 → Fin 6 → ℕ
  | 0, 1 => 156173 | 0, 2 => 76696  | 0, 3 => 58925  | 0, 4 => 52342  | 0, 5 => 47036
  | 1, 2 => 149071 | 1, 3 => 94072  | 1, 4 => 78086  | 1, 5 => 66666
  | 2, 3 => 196116 | 2, 4 => 137360 | 2, 5 => 105409
  | 3, 4 => 447213 | 3, 5 => 223606
  | 4, 5 => 447213
  | _, _ => 0

private def ex2D1Hi : Fin 6 → Fin 6 → ℕ
  | 0, 1 => 156174 | 0, 2 => 76697  | 0, 3 => 58926  | 0, 4 => 52343  | 0, 5 => 47037
  | 1, 2 => 149072 | 1, 3 => 94073  | 1, 4 => 78087  | 1, 5 => 66667
  | 2, 3 => 196117 | 2, 4 => 137361 | 2, 5 => 105410
  | 3, 4 => 447214 | 3, 5 => 223607
  | 4, 5 => 447214
  | _, _ => 0

private lemma ex2D1_dist_eq_sqrt (i j : Fin 6) (hij : i < j) :
    dist (ex2D1Points i) (ex2D1Points j) = Real.sqrt (ex2D1SqDist i j : ℝ) := by
  have hx : (ex2D1Coords i).1 ≤ (ex2D1Coords j).1 := by
    fin_cases i <;> fin_cases j <;> simp_all [ex2D1Coords]
  have hy : (ex2D1Coords j).2 ≤ (ex2D1Coords i).2 := by
    fin_cases i <;> fin_cases j <;> simp_all [ex2D1Coords]
  rw [ex2D1Points, ex2D1Points, dist_mkPoint2D]
  congr 1
  simp only [ex2D1SqDist, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hx, Nat.cast_sub hy]
  ring

private lemma ex2D1_pair_bounds (i j : Fin 6) (hij : i < j) :
    (ex2D1Lo i j : ℝ) / (1000000 : ℕ) ≤ 1 / dist (ex2D1Points i) (ex2D1Points j) ∧
      1 / dist (ex2D1Points i) (ex2D1Points j) ≤ (ex2D1Hi i j : ℝ) / (1000000 : ℕ) := by
  rw [ex2D1_dist_eq_sqrt i j hij]
  have hcheck :
      ∀ a b : Fin 6, a < b →
        0 < ex2D1SqDist a b ∧
        ex2D1Lo a b ^ 2 * ex2D1SqDist a b ≤ 1000000 ^ 2 ∧
        1000000 ^ 2 ≤ ex2D1Hi a b ^ 2 * ex2D1SqDist a b := by
    decide
  obtain ⟨hm, hlo, hhi⟩ := hcheck i j hij
  exact inv_sqrt_nat_bounds hm (by norm_num) hlo hhi

private def ex2D1Pred : ℕ → Fin 6 → Fin 6
  | 0, _ => 0
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 2
  | 2, _ => 2
  | _, _ => 0

private lemma ex2D1_dpTable_cert :
    ∀ m ≤ 3, ∀ i : Fin 6, m ≤ i.1 →
      dpTable ex2D1Points 1 (m + 1) i =
        some ⟨rieszEnergy ex2D1Points 1 (certSubset ex2D1Pred m i), certSubset ex2D1Pred m i⟩ := by
  refine dpTable_eq_of_natCert (D := 1000000) (K := 3) (by norm_num) ex2D1Points ex2D1Lo ex2D1Hi
    ex2D1_pair_bounds ex2D1Pred ?_ ?_
  · decide
  · decide

/-- Verification of 2D Example 1 for `k = 3, s = 1` (`main.tex:346-357`, `fig:subset3` left):
Algorithm 2 (`alg:dp2d`) returns `{P₁, P₃, P₆}` (indices `{0, 2, 5}`), which is the unique global
minimizer, with Riesz `1`-energy in `(0.229, 0.230)`. -/
theorem ex2D1_k3_dp_and_optimal :
    dp2D ex2D1Points 1 3 = some ⟨rieszEnergy ex2D1Points 1 {0, 2, 5}, {0, 2, 5}⟩ ∧
    IsUniqueOptimalSubset ex2D1Points 1 3 ({0, 2, 5} : Finset (Fin 6)) ∧
    (229 : ℝ) / 1000 < rieszEnergy ex2D1Points 1 ({0, 2, 5} : Finset (Fin 6)) ∧
    rieszEnergy ex2D1Points 1 ({0, 2, 5} : Finset (Fin 6)) < 230 / 1000 := by
  have hcert_eq : certSubset ex2D1Pred 2 5 = ({0, 2, 5} : Finset (Fin 6)) := by decide
  have hdp : dp2D ex2D1Points 1 3 = some ⟨rieszEnergy ex2D1Points 1 {0, 2, 5}, {0, 2, 5}⟩ := by
    have h := dpSelect_eq_of_natCert (D := 1000000) (kPrev := 2) (by norm_num) ex2D1Points
      ex2D1Lo ex2D1Hi ex2D1_pair_bounds (certSubset ex2D1Pred 2) (ex2D1_dpTable_cert 2 (by omega))
      5 (by decide) (by decide)
    simpa [hcert_eq] using h
  have hbf : IsUniqueOptimalSubset ex2D1Points 1 3 ({0, 2, 5} : Finset (Fin 6)) := by
    have h := isUniqueOptimalSubset_of_listCert (D := 1000000) (k := 3) (by norm_num) ex2D1Points
      ex2D1Lo ex2D1Hi ex2D1_pair_bounds [0, 2, 5] (by decide) (by decide) (by decide)
    have hset : ([0, 2, 5] : List (Fin 6)).toFinset = ({0, 2, 5} : Finset (Fin 6)) := by decide
    rwa [hset] at h
  have hbounds := rieszEnergy_one_nat_bounds ex2D1Points ex2D1Lo ex2D1Hi ex2D1_pair_bounds {0, 2, 5}
  have hlo_gt : 229000 < sumPairNat ex2D1Lo ({0, 2, 5} : Finset (Fin 6)) := by decide
  have hhi_lt : sumPairNat ex2D1Hi ({0, 2, 5} : Finset (Fin 6)) < 230000 := by decide
  have hloR : (229000 : ℝ) < (sumPairNat ex2D1Lo ({0, 2, 5} : Finset (Fin 6)) : ℝ) :=
    Nat.cast_lt.mpr hlo_gt
  have hhiR : (sumPairNat ex2D1Hi ({0, 2, 5} : Finset (Fin 6)) : ℝ) < 230000 :=
    Nat.cast_lt.mpr hhi_lt
  refine ⟨hdp, hbf, ?_, ?_⟩ <;> linarith

/-- Verification of 2D Example 1 for `k = 4, s = 1` (`main.tex:420-440`, `fig:subset4` left):
Algorithm 2 (`alg:dp2d`) returns `{P₁, P₂, P₃, P₆}` (indices `{0, 1, 2, 5}`), which is the unique
global minimizer, with Riesz `1`-energy in `(0.601, 0.602)`. -/
theorem ex2D1_k4_dp_and_optimal :
    dp2D ex2D1Points 1 4 = some ⟨rieszEnergy ex2D1Points 1 {0, 1, 2, 5}, {0, 1, 2, 5}⟩ ∧
    IsUniqueOptimalSubset ex2D1Points 1 4 ({0, 1, 2, 5} : Finset (Fin 6)) ∧
    (601 : ℝ) / 1000 < rieszEnergy ex2D1Points 1 ({0, 1, 2, 5} : Finset (Fin 6)) ∧
    rieszEnergy ex2D1Points 1 ({0, 1, 2, 5} : Finset (Fin 6)) < 602 / 1000 := by
  have hcert_eq : certSubset ex2D1Pred 3 5 = ({0, 1, 2, 5} : Finset (Fin 6)) := by decide
  have hdp : dp2D ex2D1Points 1 4 =
      some ⟨rieszEnergy ex2D1Points 1 {0, 1, 2, 5}, {0, 1, 2, 5}⟩ := by
    have h := dpSelect_eq_of_natCert (D := 1000000) (kPrev := 3) (by norm_num) ex2D1Points
      ex2D1Lo ex2D1Hi ex2D1_pair_bounds (certSubset ex2D1Pred 3) (ex2D1_dpTable_cert 3 (by omega))
      5 (by decide) (by decide)
    simpa [hcert_eq] using h
  have hbf : IsUniqueOptimalSubset ex2D1Points 1 4 ({0, 1, 2, 5} : Finset (Fin 6)) := by
    have h := isUniqueOptimalSubset_of_listCert (D := 1000000) (k := 4) (by norm_num) ex2D1Points
      ex2D1Lo ex2D1Hi ex2D1_pair_bounds [0, 1, 2, 5] (by decide) (by decide) (by decide)
    have hset : ([0, 1, 2, 5] : List (Fin 6)).toFinset = ({0, 1, 2, 5} : Finset (Fin 6)) := by
      decide
    rwa [hset] at h
  have hbounds :=
    rieszEnergy_one_nat_bounds ex2D1Points ex2D1Lo ex2D1Hi ex2D1_pair_bounds {0, 1, 2, 5}
  have hlo_gt : 601000 < sumPairNat ex2D1Lo ({0, 1, 2, 5} : Finset (Fin 6)) := by decide
  have hhi_lt : sumPairNat ex2D1Hi ({0, 1, 2, 5} : Finset (Fin 6)) < 602000 := by decide
  have hloR : (601000 : ℝ) < (sumPairNat ex2D1Lo ({0, 1, 2, 5} : Finset (Fin 6)) : ℝ) :=
    Nat.cast_lt.mpr hlo_gt
  have hhiR : (sumPairNat ex2D1Hi ({0, 1, 2, 5} : Finset (Fin 6)) : ℝ) < 602000 :=
    Nat.cast_lt.mpr hhi_lt
  refine ⟨hdp, hbf, ?_, ?_⟩ <;> linarith

end Example2D1

/-! ### 2D Example 2 (`main.tex:391-555`): `k = 3, 4`, greedy failure & `k = 5` counterexample -/

section Example2D2

private def ex2D2Coords : Fin 7 → ℕ × ℕ :=
  ![(2, 20), (4, 18), (6, 16), (9, 12), (11, 8), (14, 5), (17, 3)]

/-- The 7-point 2D Pareto front
`P₁=(2,20), P₂=(4,18), P₃=(6,16), P₄=(9,12), P₅=(11,8), P₆=(14,5), P₇=(17,3)`
from Sections 3.5 and 3.6 (`main.tex:468, 476`). -/
noncomputable def ex2D2Points (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2D ((ex2D2Coords i).1 : ℝ) ((ex2D2Coords i).2 : ℝ)

/-- `ex2D2Points` is a strictly sorted 2D Pareto front. -/
theorem ex2D2Points_isStrictlySortedParetoFront : IsStrictlySortedParetoFront ex2D2Points := by
  rw [isStrictlySortedParetoFront_iff]
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex2D2Points, ex2D2Coords] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ex2D2Points, ex2D2Coords] <;> norm_num

/-- `ex2D2Points` is mutually non-dominated. -/
theorem ex2D2Points_isNonDominated : IsNonDominated ex2D2Points :=
  ex2D2Points_isStrictlySortedParetoFront.isNonDominated

private def ex2D2SqDist (i j : Fin 7) : ℕ :=
  let dx := (ex2D2Coords j).1 - (ex2D2Coords i).1
  let dy := (ex2D2Coords i).2 - (ex2D2Coords j).2
  dx ^ 2 + dy ^ 2

private def ex2D2Lo : Fin 7 → Fin 7 → ℕ
  | 0, 1 => 353553 | 0, 2 => 176776 | 0, 3 => 94072
  | 0, 4 => 66666  | 0, 5 => 52057  | 0, 6 => 44108
  | 1, 2 => 353553 | 1, 3 => 128036 | 1, 4 => 81923  | 1, 5 => 60971  | 1, 6 => 50379
  | 2, 3 => 200000 | 2, 4 => 105999 | 2, 5 => 73521  | 2, 6 => 58722
  | 3, 4 => 223606 | 3, 5 => 116247 | 3, 6 => 83045
  | 4, 5 => 235702 | 4, 6 => 128036
  | 5, 6 => 277350
  | _, _ => 0

private def ex2D2Hi : Fin 7 → Fin 7 → ℕ
  | 0, 1 => 353554 | 0, 2 => 176777 | 0, 3 => 94073
  | 0, 4 => 66667  | 0, 5 => 52058  | 0, 6 => 44109
  | 1, 2 => 353554 | 1, 3 => 128037 | 1, 4 => 81924  | 1, 5 => 60972  | 1, 6 => 50380
  | 2, 3 => 200000 | 2, 4 => 106000 | 2, 5 => 73522  | 2, 6 => 58723
  | 3, 4 => 223607 | 3, 5 => 116248 | 3, 6 => 83046
  | 4, 5 => 235703 | 4, 6 => 128037
  | 5, 6 => 277351
  | _, _ => 0

private lemma ex2D2_dist_eq_sqrt (i j : Fin 7) (hij : i < j) :
    dist (ex2D2Points i) (ex2D2Points j) = Real.sqrt (ex2D2SqDist i j : ℝ) := by
  have hx : (ex2D2Coords i).1 ≤ (ex2D2Coords j).1 := by
    fin_cases i <;> fin_cases j <;> simp_all [ex2D2Coords]
  have hy : (ex2D2Coords j).2 ≤ (ex2D2Coords i).2 := by
    fin_cases i <;> fin_cases j <;> simp_all [ex2D2Coords]
  rw [ex2D2Points, ex2D2Points, dist_mkPoint2D]
  congr 1
  simp only [ex2D2SqDist, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hx, Nat.cast_sub hy]
  ring

private lemma ex2D2_pair_bounds (i j : Fin 7) (hij : i < j) :
    (ex2D2Lo i j : ℝ) / (1000000 : ℕ) ≤ 1 / dist (ex2D2Points i) (ex2D2Points j) ∧
      1 / dist (ex2D2Points i) (ex2D2Points j) ≤ (ex2D2Hi i j : ℝ) / (1000000 : ℕ) := by
  rw [ex2D2_dist_eq_sqrt i j hij]
  have hcheck :
      ∀ a b : Fin 7, a < b →
        0 < ex2D2SqDist a b ∧
        ex2D2Lo a b ^ 2 * ex2D2SqDist a b ≤ 1000000 ^ 2 ∧
        1000000 ^ 2 ≤ ex2D2Hi a b ^ 2 * ex2D2SqDist a b := by
    decide
  obtain ⟨hm, hlo, hhi⟩ := hcheck i j hij
  exact inv_sqrt_nat_bounds hm (by norm_num) hlo hhi

private def ex2D2Pred : ℕ → Fin 7 → Fin 7
  | 0, _ => 0
  | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 2 | 1, 5 => 3 | 1, 6 => 3
  | 2, 3 => 2 | 2, 4 => 3 | 2, 5 => 4 | 2, 6 => 4
  | 3, 4 => 3 | 3, 5 => 4 | 3, 6 => 4
  | _, _ => 0

private lemma ex2D2_dpTable_cert :
    ∀ m ≤ 4, ∀ i : Fin 7, m ≤ i.1 →
      dpTable ex2D2Points 1 (m + 1) i =
        some ⟨rieszEnergy ex2D2Points 1 (certSubset ex2D2Pred m i), certSubset ex2D2Pred m i⟩ := by
  refine dpTable_eq_of_natCert (D := 1000000) (K := 4) (by norm_num) ex2D2Points ex2D2Lo ex2D2Hi
    ex2D2_pair_bounds ex2D2Pred ?_ ?_
  · decide
  · decide

/-- Verification of 2D Example 2 for `k = 3, s = 1` (`main.tex:391-417, 470`, `fig:subset3` right):
Algorithm 2 (`alg:dp2d`) returns `{P₁, P₄, P₇}` (indices `{0, 3, 6}`), which is the unique global
minimizer (confirming `main.tex:131, 470`), with Riesz `1`-energy in `(0.221, 0.222)`. -/
theorem ex2D2_k3_dp_and_optimal :
    dp2D ex2D2Points 1 3 = some ⟨rieszEnergy ex2D2Points 1 {0, 3, 6}, {0, 3, 6}⟩ ∧
    IsUniqueOptimalSubset ex2D2Points 1 3 ({0, 3, 6} : Finset (Fin 7)) ∧
    (221 : ℝ) / 1000 < rieszEnergy ex2D2Points 1 ({0, 3, 6} : Finset (Fin 7)) ∧
    rieszEnergy ex2D2Points 1 ({0, 3, 6} : Finset (Fin 7)) < 222 / 1000 := by
  have hcert_eq : certSubset ex2D2Pred 2 6 = ({0, 3, 6} : Finset (Fin 7)) := by decide
  have hdp : dp2D ex2D2Points 1 3 = some ⟨rieszEnergy ex2D2Points 1 {0, 3, 6}, {0, 3, 6}⟩ := by
    have h := dpSelect_eq_of_natCert (D := 1000000) (kPrev := 2) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds (certSubset ex2D2Pred 2) (ex2D2_dpTable_cert 2 (by omega))
      6 (by decide) (by decide)
    simpa [hcert_eq] using h
  have hbf : IsUniqueOptimalSubset ex2D2Points 1 3 ({0, 3, 6} : Finset (Fin 7)) := by
    have h := isUniqueOptimalSubset_of_listCert (D := 1000000) (k := 3) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds [0, 3, 6] (by decide) (by decide) (by decide)
    have hset : ([0, 3, 6] : List (Fin 7)).toFinset = ({0, 3, 6} : Finset (Fin 7)) := by decide
    rwa [hset] at h
  have hbounds := rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 3, 6}
  have hlo_gt : 221000 < sumPairNat ex2D2Lo ({0, 3, 6} : Finset (Fin 7)) := by decide
  have hhi_lt : sumPairNat ex2D2Hi ({0, 3, 6} : Finset (Fin 7)) < 222000 := by decide
  have hloR : (221000 : ℝ) < (sumPairNat ex2D2Lo ({0, 3, 6} : Finset (Fin 7)) : ℝ) :=
    Nat.cast_lt.mpr hlo_gt
  have hhiR : (sumPairNat ex2D2Hi ({0, 3, 6} : Finset (Fin 7)) : ℝ) < 222000 :=
    Nat.cast_lt.mpr hhi_lt
  refine ⟨hdp, hbf, ?_, ?_⟩ <;> linarith

/-- Verification of 2D Example 2 for `k = 4, s = 1` (`main.tex:444-470`, `fig:subset4` right):
Algorithm 2 (`alg:dp2d`) returns `{P₁, P₃, P₅, P₇}` (indices `{0, 2, 4, 6}`), which is the unique
global minimizer, with Riesz `1`-energy in `(0.580, 0.581)`. -/
theorem ex2D2_k4_dp_and_optimal :
    dp2D ex2D2Points 1 4 = some ⟨rieszEnergy ex2D2Points 1 {0, 2, 4, 6}, {0, 2, 4, 6}⟩ ∧
    IsUniqueOptimalSubset ex2D2Points 1 4 ({0, 2, 4, 6} : Finset (Fin 7)) ∧
    (580 : ℝ) / 1000 < rieszEnergy ex2D2Points 1 ({0, 2, 4, 6} : Finset (Fin 7)) ∧
    rieszEnergy ex2D2Points 1 ({0, 2, 4, 6} : Finset (Fin 7)) < 581 / 1000 := by
  have hcert_eq : certSubset ex2D2Pred 3 6 = ({0, 2, 4, 6} : Finset (Fin 7)) := by decide
  have hdp : dp2D ex2D2Points 1 4 =
      some ⟨rieszEnergy ex2D2Points 1 {0, 2, 4, 6}, {0, 2, 4, 6}⟩ := by
    have h := dpSelect_eq_of_natCert (D := 1000000) (kPrev := 3) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds (certSubset ex2D2Pred 3) (ex2D2_dpTable_cert 3 (by omega))
      6 (by decide) (by decide)
    simpa [hcert_eq] using h
  have hbf : IsUniqueOptimalSubset ex2D2Points 1 4 ({0, 2, 4, 6} : Finset (Fin 7)) := by
    have h := isUniqueOptimalSubset_of_listCert (D := 1000000) (k := 4) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds [0, 2, 4, 6] (by decide) (by decide) (by decide)
    have hset : ([0, 2, 4, 6] : List (Fin 7)).toFinset = ({0, 2, 4, 6} : Finset (Fin 7)) := by
      decide
    rwa [hset] at h
  have hbounds :=
    rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 4, 6}
  have hlo_gt : 580000 < sumPairNat ex2D2Lo ({0, 2, 4, 6} : Finset (Fin 7)) := by decide
  have hhi_lt : sumPairNat ex2D2Hi ({0, 2, 4, 6} : Finset (Fin 7)) < 581000 := by decide
  have hloR : (580000 : ℝ) < (sumPairNat ex2D2Lo ({0, 2, 4, 6} : Finset (Fin 7)) : ℝ) :=
    Nat.cast_lt.mpr hlo_gt
  have hhiR : (sumPairNat ex2D2Hi ({0, 2, 4, 6} : Finset (Fin 7)) : ℝ) < 581000 :=
    Nat.cast_lt.mpr hhi_lt
  refine ⟨hdp, hbf, ?_, ?_⟩ <;> linarith

/-- Non-nestedness and failure of greedy subset selection (`main.tex` Abstract line 44 and
Section 3.5 line 470): on `ex2D2Points`, the unique optimal 3-subset `{0, 3, 6}` is not a subset
of the unique optimal 4-subset `{0, 2, 4, 6}`. Hence no greedy one-point addition from the optimal
3-subset can achieve the optimal 4-subset energy, and no greedy one-point deletion from the optimal
4-subset can achieve the optimal 3-subset energy. -/
theorem ex2D2_greedy_fails :
    ¬ (({0, 3, 6} : Finset (Fin 7)) ⊆ ({0, 2, 4, 6} : Finset (Fin 7))) ∧
    (∀ x : Fin 7, x ∉ ({0, 3, 6} : Finset (Fin 7)) →
      rieszEnergy ex2D2Points 1 ({0, 2, 4, 6} : Finset (Fin 7)) <
        rieszEnergy ex2D2Points 1 (insert x ({0, 3, 6} : Finset (Fin 7)))) ∧
    (∀ x ∈ ({0, 2, 4, 6} : Finset (Fin 7)),
      rieszEnergy ex2D2Points 1 ({0, 3, 6} : Finset (Fin 7)) <
        rieszEnergy ex2D2Points 1 (({0, 2, 4, 6} : Finset (Fin 7)).erase x)) := by
  have hopt3 := ex2D2_k3_dp_and_optimal.2.1
  have hopt4 := ex2D2_k4_dp_and_optimal.2.1
  refine ⟨by decide, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcard : (insert x ({0, 3, 6} : Finset (Fin 7))).card = 4 := by
      rw [Finset.card_insert_of_notMem hx]; decide
    have hne : insert x ({0, 3, 6} : Finset (Fin 7)) ≠ {0, 2, 4, 6} := by
      intro heq
      have h3 : (3 : Fin 7) ∈ ({0, 2, 4, 6} : Finset (Fin 7)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (by decide)
      exact absurd h3 (by decide)
    exact ((isUniqueOptimalSubset_iff _ _ _ _).mp hopt4).2 _ hcard hne
  · have hcard : (({0, 2, 4, 6} : Finset (Fin 7)).erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hx]; decide
    have hne : ({0, 2, 4, 6} : Finset (Fin 7)).erase x ≠ {0, 3, 6} := by
      intro heq
      have h3 : (3 : Fin 7) ∈ ({0, 2, 4, 6} : Finset (Fin 7)) :=
        Finset.mem_of_mem_erase (by rw [heq]; decide)
      exact absurd h3 (by decide)
    exact ((isUniqueOptimalSubset_iff _ _ _ _).mp hopt3).2 _ hcard hne

/-- Subproblem mechanism behind the `k = 5` counterexample (`main.tex:473-496`):
at `(i = 5, r = 4)`, `{0, 2, 4, 5}` strictly beats `{0, 2, 3, 5}` (so DP discards `{0, 2, 3, 5}`),
yet after appending index `6`, `{0, 2, 3, 5, 6}` strictly beats `{0, 2, 4, 5, 6}`. -/
theorem ex2D2_k4_subproblem_mechanism :
    rieszEnergy ex2D2Points 1 ({0, 2, 4, 5} : Finset (Fin 7)) <
      rieszEnergy ex2D2Points 1 ({0, 2, 3, 5} : Finset (Fin 7)) ∧
    rieszEnergy ex2D2Points 1 ({0, 2, 3, 5, 6} : Finset (Fin 7)) <
      rieszEnergy ex2D2Points 1 ({0, 2, 4, 5, 6} : Finset (Fin 7)) := by
  have hb1 := rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 4, 5}
  have hb2 := rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 3, 5}
  have hb3 :=
    rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 3, 5, 6}
  have hb4 :=
    rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 4, 5, 6}
  have h12 : sumPairNat ex2D2Hi ({0, 2, 4, 5} : Finset (Fin 7)) <
      sumPairNat ex2D2Lo ({0, 2, 3, 5} : Finset (Fin 7)) := by decide
  have h34 : sumPairNat ex2D2Hi ({0, 2, 3, 5, 6} : Finset (Fin 7)) <
      sumPairNat ex2D2Lo ({0, 2, 4, 5, 6} : Finset (Fin 7)) := by decide
  have h12R : (sumPairNat ex2D2Hi ({0, 2, 4, 5} : Finset (Fin 7)) : ℝ) / (1000000 : ℕ) <
      (sumPairNat ex2D2Lo ({0, 2, 3, 5} : Finset (Fin 7)) : ℝ) / (1000000 : ℕ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h12) (by norm_num)
  have h34R : (sumPairNat ex2D2Hi ({0, 2, 3, 5, 6} : Finset (Fin 7)) : ℝ) / (1000000 : ℕ) <
      (sumPairNat ex2D2Lo ({0, 2, 4, 5, 6} : Finset (Fin 7)) : ℝ) / (1000000 : ℕ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h34) (by norm_num)
  exact ⟨by linarith [hb1.2, hb2.1], by linarith [hb3.2, hb4.1]⟩

/-- Flagship Counterexample (`main.tex` Section 3.6, lines 473--555, `fig:counterex`):
on `ex2D2Points` with `k = 5, s = 1`:
1. Algorithm 2 (`alg:dp2d`) outputs indices `{0, 2, 3, 4, 6}` with energy in `(1.181, 1.182)`.
2. Brute force uniquely finds `{0, 2, 3, 5, 6}` with energy in `(1.175, 1.176)`.
3. The brute-force solution has strictly lower Riesz `1`-energy than the DP solution. -/
theorem ex2D2_k5_counterexample :
    dp2D ex2D2Points 1 5 = some ⟨rieszEnergy ex2D2Points 1 {0, 2, 3, 4, 6}, {0, 2, 3, 4, 6}⟩ ∧
    IsUniqueOptimalSubset ex2D2Points 1 5 ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∧
    (1181 : ℝ) / 1000 < rieszEnergy ex2D2Points 1 ({0, 2, 3, 4, 6} : Finset (Fin 7)) ∧
    rieszEnergy ex2D2Points 1 ({0, 2, 3, 4, 6} : Finset (Fin 7)) < 1182 / 1000 ∧
    (1175 : ℝ) / 1000 < rieszEnergy ex2D2Points 1 ({0, 2, 3, 5, 6} : Finset (Fin 7)) ∧
    rieszEnergy ex2D2Points 1 ({0, 2, 3, 5, 6} : Finset (Fin 7)) < 1176 / 1000 ∧
    rieszEnergy ex2D2Points 1 ({0, 2, 3, 5, 6} : Finset (Fin 7)) <
      rieszEnergy ex2D2Points 1 ({0, 2, 3, 4, 6} : Finset (Fin 7)) := by
  have hcert_eq : certSubset ex2D2Pred 4 6 = ({0, 2, 3, 4, 6} : Finset (Fin 7)) := by decide
  have hdp : dp2D ex2D2Points 1 5 =
      some ⟨rieszEnergy ex2D2Points 1 {0, 2, 3, 4, 6}, {0, 2, 3, 4, 6}⟩ := by
    have h := dpSelect_eq_of_natCert (D := 1000000) (kPrev := 4) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds (certSubset ex2D2Pred 4) (ex2D2_dpTable_cert 4 (by omega))
      6 (by decide) (by decide)
    simpa [hcert_eq] using h
  have hbf : IsUniqueOptimalSubset ex2D2Points 1 5 ({0, 2, 3, 5, 6} : Finset (Fin 7)) := by
    have h := isUniqueOptimalSubset_of_listCert (D := 1000000) (k := 5) (by norm_num) ex2D2Points
      ex2D2Lo ex2D2Hi ex2D2_pair_bounds [0, 2, 3, 5, 6] (by decide) (by decide) (by decide)
    have hset : ([0, 2, 3, 5, 6] : List (Fin 7)).toFinset =
        ({0, 2, 3, 5, 6} : Finset (Fin 7)) := by
      decide
    rwa [hset] at h
  have hbd_dp :=
    rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 3, 4, 6}
  have hbd_bf :=
    rieszEnergy_one_nat_bounds ex2D2Points ex2D2Lo ex2D2Hi ex2D2_pair_bounds {0, 2, 3, 5, 6}
  have hdp_lo : 1181000 < sumPairNat ex2D2Lo ({0, 2, 3, 4, 6} : Finset (Fin 7)) := by decide
  have hdp_hi : sumPairNat ex2D2Hi ({0, 2, 3, 4, 6} : Finset (Fin 7)) < 1182000 := by decide
  have hbf_lo : 1175000 < sumPairNat ex2D2Lo ({0, 2, 3, 5, 6} : Finset (Fin 7)) := by decide
  have hbf_hi : sumPairNat ex2D2Hi ({0, 2, 3, 5, 6} : Finset (Fin 7)) < 1176000 := by decide
  have hdp_loR : (1181000 : ℝ) < (sumPairNat ex2D2Lo ({0, 2, 3, 4, 6} : Finset (Fin 7)) : ℝ) :=
    Nat.cast_lt.mpr hdp_lo
  have hdp_hiR : (sumPairNat ex2D2Hi ({0, 2, 3, 4, 6} : Finset (Fin 7)) : ℝ) < 1182000 :=
    Nat.cast_lt.mpr hdp_hi
  have hbf_loR : (1175000 : ℝ) < (sumPairNat ex2D2Lo ({0, 2, 3, 5, 6} : Finset (Fin 7)) : ℝ) :=
    Nat.cast_lt.mpr hbf_lo
  have hbf_hiR : (sumPairNat ex2D2Hi ({0, 2, 3, 5, 6} : Finset (Fin 7)) : ℝ) < 1176000 :=
    Nat.cast_lt.mpr hbf_hi
  refine ⟨hdp, hbf, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Main non-optimality theorem (`main.tex` Section 3.6, line 496): there exists a strictly sorted,
mutually non-dominated 2D Pareto front on which Algorithm 2 (`alg:dp2d`) fails to find the
globally minimum Riesz `1`-energy subset. -/
theorem dp2D_not_always_optimal :
    ∃ (n k : ℕ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) (e : DPEntry n),
      IsStrictlySortedParetoFront P ∧
      IsNonDominated P ∧
      1 ≤ k ∧ k < n ∧
      dp2D P 1 k = some e ∧
      ¬ IsOptimalSubset P 1 k e.subset := by
  obtain ⟨hdp, _, _, _, _, _, hlt⟩ := ex2D2_k5_counterexample
  refine ⟨7, 5, ex2D2Points, ⟨rieszEnergy ex2D2Points 1 {0, 2, 3, 4, 6}, {0, 2, 3, 4, 6}⟩,
    ex2D2Points_isStrictlySortedParetoFront, ex2D2Points_isNonDominated, by omega, by omega,
    hdp, ?_⟩
  intro hopt
  have hle :=
    ((isOptimalSubset_iff _ _ _ _).mp hopt).2 ({0, 2, 3, 5, 6} : Finset (Fin 7)) (by decide)
  linarith

end Example2D2

end Papers.arxiv_2502_01163

end
