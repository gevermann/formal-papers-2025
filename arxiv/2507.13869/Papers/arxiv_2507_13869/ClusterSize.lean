module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13869.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Thorup–Zwick Random Hierarchy and Expected Cluster Size (`arXiv:2507.13869`)

Formalizes the random vertex hierarchy `V = A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_k = ∅` from Section 2.3
(`sub-clusters`) and proves Lemma `L-cluster-size` (`main.tex:315-317`, originally due to
Thorup and Zwick, *Approximate Distance Oracles*, J. ACM 2005) unconditionally under standard
Lean axioms, with exact leading constant `1`:
`𝔼[∑ u, |CL_V(u)|] ≤ k * n ^ (1 + 1 / k)`.

## Main definitions

- `samplingProb`: retention probability `p = n ^ (-1 / k)` for an `n`-vertex graph.
- `levelWeight`: per-vertex truncated geometric distribution on `Fin k`.
- `assignProb`: product probability mass over vertex-level assignments `V → Fin k`.
- `hierarchyOfLevels`: nested `VertexHierarchy V k` induced by `f : V → Fin k`.
- `levelAssignPMF`, `hierarchyPMF`: genuine `PMF` distributions on assignments and hierarchies.
- `expectedClusterSizeSum`: expected value `𝔼[∑ u ∈ V, |CL_V(u)|]`.

## Main results

- `prob_subset_sets_succ`: exact independent per-vertex sampling property
  `Pr[S ⊆ A_{i+1}] = p ^ |S| * Pr[S ⊆ A_i]`.
- `expected_sum_clusterVertices_le`: Lemma `L-cluster-size` (`main.tex:315-317`).
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph

universe u

section LevelDistribution

/-- Retention probability `p = n ^ (-1 / k)` used when sampling `A_{i+1}` from `A_i`. -/
noncomputable def samplingProb (n k : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 : ℝ) / (k : ℝ))

/-- Truncated geometric weight on `Fin k`: `p^i (1 - p)` for `i < k - 1`, and `p^{k-1}` for
`i = k - 1`. -/
def levelWeight (p : ℝ) (k : ℕ) (i : Fin k) : ℝ :=
  if i.val + 1 < k then p ^ i.val * (1 - p) else p ^ i.val

/-- Product probability of a level assignment `f : V → Fin k`. -/
def assignProb {V : Type u} [Fintype V] (p : ℝ) (k : ℕ) (f : V → Fin k) : ℝ :=
  ∏ v : V, levelWeight p k (f v)

theorem samplingProb_pos {n k : ℕ} (hn : 0 < n) : 0 < samplingProb n k := by
  unfold samplingProb
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem samplingProb_le_one {n k : ℕ} (hn : 1 ≤ n) : samplingProb n k ≤ 1 := by
  unfold samplingProb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : -(1 : ℝ) / (k : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg k)
  exact Real.rpow_le_one_of_one_le_of_nonpos hn1 hexp

theorem one_div_samplingProb {n k : ℕ} (hn : 0 < n) :
    1 / samplingProb n k = (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  unfold samplingProb
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [one_div, ← Real.rpow_neg hn0.le, neg_div, neg_neg]

theorem levelWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (i : Fin k) :
    0 ≤ levelWeight p k i := by
  unfold levelWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg hp0 _) (sub_nonneg.mpr hp1)
  · exact pow_nonneg hp0 _

private lemma sum_levelWeight_ge_aux (p : ℝ) :
    ∀ (k j : ℕ), j < k →
      (∑ i : Fin k, if j ≤ i.val then levelWeight p k i else 0) = p ^ j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j, hj => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hjk : j = k
    · subst hjk
      have hleft :
          (∑ x : Fin j, if j ≤ x.val then levelWeight p (j + 1) x.castSucc else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [not_le.mpr x.isLt]
      rw [hleft, zero_add]
      simp [levelWeight]
    · have hjlt : j < k := by omega
      have hlast_le : j ≤ k := hjlt.le
      have hlw_last : (if j ≤ k then levelWeight p (k + 1) (Fin.last k) else 0) = p ^ k := by
        simp [hlast_le, levelWeight]
      rw [hlw_last]
      have ih := sum_levelWeight_ge_aux p k j hjlt
      have hsplit :
          (∑ x : Fin k, if j ≤ x.val then levelWeight p (k + 1) x.castSucc else 0) + p ^ k =
          (∑ x : Fin k, if j ≤ x.val then levelWeight p k x else 0) := by
        have hstep : ∀ x : Fin k,
            (if j ≤ x.val then levelWeight p (k + 1) x.castSucc else 0) =
            (if j ≤ x.val then levelWeight p k x else 0) -
              (if x.val + 1 = k then p ^ k else 0) := by
          intro x
          by_cases hjx : j ≤ x.val
          · have hxlt : x.val + 1 < k + 1 := Nat.succ_lt_succ x.isLt
            by_cases hxk : x.val + 1 < k
            · have hne : x.val + 1 ≠ k := by omega
              simp [hjx, levelWeight, hxlt, hxk, hne]
            · have heq : x.val + 1 = k := by omega
              simp only [hjx, ite_true, levelWeight, Fin.val_castSucc, hxlt, hxk, ite_false]
              rw [heq]
              simp only [ite_true]
              have hpow : p ^ x.val * p = p ^ k := by
                rw [← pow_succ, heq]
              linarith
          · have hne : x.val + 1 ≠ k := by omega
            simp [hjx, hne]
        simp_rw [hstep, Finset.sum_sub_distrib]
        have hsing : (∑ x : Fin k, if x.val + 1 = k then p ^ k else 0) = p ^ k := by
          have hkpos : 0 < k := by omega
          have hmem : (⟨k - 1, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
            Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
          · have h1 : (⟨k - 1, by omega⟩ : Fin k).val + 1 = k := by dsimp; omega
            simp [h1]
          · intro b _ hne
            have : b.val + 1 ≠ k := by
              intro heq
              apply hne
              ext
              dsimp
              omega
            simp [this]
          · intro h; exact absurd hmem h
        rw [hsing, sub_add_cancel]
      rw [hsplit, ih]

/-- Tail probability of `levelWeight`: `∑_{i ≥ j} levelWeight p k i = p ^ j`. -/
theorem sum_levelWeight_ge (p : ℝ) {k : ℕ} (j : Fin k) :
    (∑ i : Fin k, if j.val ≤ i.val then levelWeight p k i else 0) = p ^ j.val :=
  sum_levelWeight_ge_aux p k j.val j.isLt

/-- Total mass of `levelWeight` equals `1` for `k ≥ 1`. -/
theorem sum_levelWeight (p : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : Fin k, levelWeight p k i = 1 := by
  have h := sum_levelWeight_ge_aux p k 0 hk
  simpa using h

/-- Complementary prefix probability: `∑_{i ≤ j} levelWeight p k i = 1 - p ^ (j + 1)` when
`j + 1 < k`. -/
theorem sum_levelWeight_le (p : ℝ) {k : ℕ} {j : Fin k} (hj : j.val + 1 < k) :
    (∑ i : Fin k, if i.val ≤ j.val then levelWeight p k i else 0) = 1 - p ^ (j.val + 1) := by
  have htot := sum_levelWeight p (by omega : 1 ≤ k)
  have htail := sum_levelWeight_ge_aux p k (j.val + 1) hj
  have hadd : (∑ i : Fin k, if i.val ≤ j.val then levelWeight p k i else 0) +
      (∑ i : Fin k, if j.val + 1 ≤ i.val then levelWeight p k i else 0) =
      ∑ i : Fin k, levelWeight p k i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : i.val ≤ j.val
    · have hnot : ¬ j.val + 1 ≤ i.val := by omega
      simp [hle, hnot]
    · have hge : j.val + 1 ≤ i.val := by omega
      simp [hle, hge]
  linarith

theorem assignProb_nonneg {V : Type u} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (f : V → Fin k) : 0 ≤ assignProb p k f :=
  Finset.prod_nonneg fun v _ ↦ levelWeight_nonneg hp0 hp1 (f v)

/-- Product-event factorization for independent per-vertex level assignments. -/
theorem sum_assignProb_filter {V : Type u} [Fintype V] [DecidableEq V] (p : ℝ) {k : ℕ}
    (P : V → Fin k → Prop) [∀ v, DecidablePred (P v)] :
    (∑ f : V → Fin k, if ∀ v : V, P v (f v) then assignProb p k f else 0) =
      ∏ v : V, ∑ i : Fin k, if P v i then levelWeight p k i else 0 := by
  have hterm : ∀ f : V → Fin k,
      (if ∀ v : V, P v (f v) then assignProb p k f else 0) =
        ∏ v : V, (if P v (f v) then levelWeight p k (f v) else 0) := by
    intro f
    split_ifs with h
    · unfold assignProb
      refine Finset.prod_congr rfl fun v _ ↦ by simp [h v]
    · push Not at h
      obtain ⟨v, hv⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [hv]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun v i ↦ if P v i then levelWeight p k i else 0).symm

/-- Total probability over all level assignments `V → Fin k` equals `1`. -/
theorem sum_assignProb {V : Type u} [Fintype V] [DecidableEq V] (p : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ f : V → Fin k, assignProb p k f = 1 := by
  have h := sum_assignProb_filter (V := V) p (k := k) (fun _ _ ↦ True)
  simp only [implies_true, ite_true] at h
  rw [h]
  simp [sum_levelWeight p hk]

/-- Hierarchy `V = A_0 ⊇ A_1 ⊇ ⋯ ⊇ A_k = ∅` induced by level assignment `f : V → Fin k`, where
`v ∈ A_j ↔ j ≤ f v`. -/
def hierarchyOfLevels {V : Type u} [Fintype V] {k : ℕ} (hk : 1 ≤ k) (f : V → Fin k) :
    VertexHierarchy V k where
  hk := hk
  sets j := Finset.univ.filter fun v ↦ j.val ≤ (f v).val
  mem_sets_zero v := by simp
  sets_last := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.notMem_empty,
      iff_false, not_le]
    exact (f v).isLt
  antitone i := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      Fin.val_castSucc] at hv ⊢
    omega

theorem hierarchyOfLevels_level {V : Type u} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (f : V → Fin k) (u : V) : (hierarchyOfLevels hk f).level u = f u := by
  rw [VertexHierarchy.level_eq_iff]
  simp [hierarchyOfLevels]

/-- Exact independent sampling property of `hierarchyOfLevels`: for every subset `S ⊆ V` and
level `i < k - 1`, `Pr[S ⊆ A_{i+1}] = p ^ |S| * Pr[S ⊆ A_i]`. -/
theorem prob_subset_sets_succ {V : Type u} [Fintype V] [DecidableEq V] (p : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (S : Finset V) {i : Fin k} (hi : i.val + 1 < k) :
    (∑ f : V → Fin k, if S ⊆ (hierarchyOfLevels hk f).sets i.succ then assignProb p k f else 0) =
      p ^ S.card *
        (∑ f : V → Fin k,
          if S ⊆ (hierarchyOfLevels hk f).sets i.castSucc then assignProb p k f else 0) := by
  have hsucc : (∑ f : V → Fin k,
      if S ⊆ (hierarchyOfLevels hk f).sets i.succ then assignProb p k f else 0) =
      ∏ v : V, if v ∈ S then p ^ (i.val + 1) else 1 := by
    have h1 := sum_assignProb_filter (V := V) p (k := k) (fun v j ↦ v ∈ S → i.val + 1 ≤ j.val)
    have hcond : ∀ f : V → Fin k,
        (S ⊆ (hierarchyOfLevels hk f).sets i.succ) ↔ ∀ v : V, v ∈ S → i.val + 1 ≤ (f v).val := by
      intro f
      simp [Finset.subset_iff, hierarchyOfLevels]
    simp_rw [hcond]
    rw [h1]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S
    · simp only [hv, true_implies, ite_true]
      exact sum_levelWeight_ge_aux p k (i.val + 1) hi
    · simp only [hv, false_implies, ite_true, ite_false]
      exact sum_levelWeight p hk
  have hcurr : (∑ f : V → Fin k,
      if S ⊆ (hierarchyOfLevels hk f).sets i.castSucc then assignProb p k f else 0) =
      ∏ v : V, if v ∈ S then p ^ i.val else 1 := by
    have h1 := sum_assignProb_filter (V := V) p (k := k) (fun v j ↦ v ∈ S → i.val ≤ j.val)
    have hcond : ∀ f : V → Fin k,
        (S ⊆ (hierarchyOfLevels hk f).sets i.castSucc) ↔ ∀ v : V, v ∈ S → i.val ≤ (f v).val := by
      intro f
      simp [Finset.subset_iff, hierarchyOfLevels]
    simp_rw [hcond]
    rw [h1]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S
    · simp only [hv, true_implies, ite_true]
      exact sum_levelWeight_ge_aux p k i.val i.isLt
    · simp only [hv, false_implies, ite_true, ite_false]
      exact sum_levelWeight p hk
  rw [hsucc, hcurr]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const]
  rw [← mul_pow, mul_comm p, pow_succ]

/-- Genuine `PMF` over level assignments `V → Fin k` with retention probability `n ^ (-1 / k)`. -/
noncomputable def levelAssignPMF (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ) (hk : 1 ≤ k) : PMF (V → Fin k) :=
  PMF.ofFintype (fun f ↦ ENNReal.ofReal (assignProb (samplingProb (Fintype.card V) k) k f)) (by
    have hp0 : 0 ≤ samplingProb (Fintype.card V) k :=
      (samplingProb_pos Fintype.card_pos).le
    have hp1 : samplingProb (Fintype.card V) k ≤ 1 :=
      samplingProb_le_one Fintype.card_pos
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ ↦ assignProb_nonneg hp0 hp1 f),
      sum_assignProb _ hk, ENNReal.ofReal_one])

/-- Genuine `PMF` over Thorup–Zwick vertex hierarchies `VertexHierarchy V k`. -/
noncomputable def hierarchyPMF (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ) (hk : 1 ≤ k) : PMF (VertexHierarchy V k) :=
  (levelAssignPMF V k hk).map (hierarchyOfLevels hk)

end LevelDistribution

section ExpectedClusterSize

private lemma geom_sum_one_sub_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (n : ℕ) :
    (∑ m ∈ Finset.range n, (1 - q) ^ m) ≤ 1 / q := by
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hmul : q * (∑ m ∈ Finset.range n, (1 - q) ^ m) = 1 - (1 - q) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle : q * (∑ m ∈ Finset.range n, (1 - q) ^ m) ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg h1q_nn n]
  rw [le_div_iff₀ hq0]
  linarith

/-- Expected sum of cluster sizes `𝔼[∑ u ∈ V, |CL_V(u)|]` under the Thorup–Zwick sampling
distribution `levelAssignPMF`. -/
noncomputable def expectedClusterSizeSum {V : Type u} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  ∑ f : V → Fin k,
    assignProb (samplingProb (Fintype.card V) k) k f *
      (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))

/-- Definitional expansion of `expectedClusterSizeSum`. -/
theorem expectedClusterSizeSum_eq {V : Type u} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k) :
    expectedClusterSizeSum W k hk =
      ∑ f : V → Fin k,
        assignProb (samplingProb (Fintype.card V) k) k f *
          (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ)) := by rfl

/-- **Lemma `L-cluster-size`** (`main.tex:315-317`, Thorup–Zwick 2005):
Under independent per-level sampling with retention probability `n ^ (-1 / k)`,
`𝔼[∑ u ∈ V, |CL_V(u)|] ≤ k * n ^ (1 + 1 / k)`. -/
theorem expected_sum_clusterVertices_le {V : Type u} [Fintype V] [DecidableEq V]
    (W : WeightedGraph V) (k : ℕ) (hk : 1 ≤ k) :
    expectedClusterSizeSum W k hk ≤
      (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
  classical
  have : Nonempty V := W.connected.nonempty
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set p : ℝ := samplingProb n k
  have hp0 : 0 < p := samplingProb_pos hn_pos
  have hp1 : p ≤ 1 := samplingProb_le_one hn_pos
  have hrewrite : expectedClusterSizeSum W k hk =
      ∑ v : V, ∑ i : Fin k, ∑ u : V,
        ∑ f : V → Fin k,
          if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
          then assignProb p k f else 0 := by
    unfold expectedClusterSizeSum
    have h1 : ∀ f : V → Fin k,
        assignProb p k f *
          (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ)) =
        ∑ v : V, ∑ i : Fin k, ∑ u : V,
          if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
          then assignProb p k f else 0 := by
      intro f
      rw [Finset.mul_sum]
      calc (∑ u : V, assignProb p k f *
              ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))
          = (∑ u : V, ∑ v : V,
              if v ∈ clusterVertices W (hierarchyOfLevels hk f) u
              then assignProb p k f else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = (∑ v : V, ∑ u : V,
              if v ∈ clusterVertices W (hierarchyOfLevels hk f) u
              then assignProb p k f else 0) := Finset.sum_comm
        _ = (∑ v : V, ∑ i : Fin k, ∑ u : V,
              if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
              then assignProb p k f else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            symm
            rw [Finset.sum_eq_single (f u)]
            · simp
            · intro i _ hne
              split_ifs with h1
              · exact absurd h1.1.symm hne
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ f : V → Fin k, assignProb p k f *
        (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))) =
        ∑ f : V → Fin k, ∑ v : V, ∑ i : Fin k, ∑ u : V,
          if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
          then assignProb p k f else 0 :=
      Finset.sum_congr rfl fun f _ ↦ h1 f
    change (∑ f : V → Fin k, assignProb p k f *
        (∑ u : V, ((clusterVertices W (hierarchyOfLevels hk f) u).card : ℝ))) = _
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hrewrite]
  have hinner : ∀ (v : V) (i : Fin k),
      (∑ u : V, ∑ f : V → Fin k,
        if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
        then assignProb p k f else 0) ≤ (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro v i
    by_cases hlast : i.val + 1 < k
    · let eV : Fin n ≃ V := (Fintype.equivFin V).symm
      let distFn : Fin n → ℝ := fun idx ↦ vertexDist W.graph W.weight v (eV idx)
      let perm : Equiv.Perm (Fin n) := Tuple.sort distFn
      let σ : Fin n ≃ V := perm.trans eV
      have hσ_mono : Monotone fun m : Fin n ↦ vertexDist W.graph W.weight v (σ m) :=
        Tuple.monotone_sort distFn
      rw [← Equiv.sum_comp σ]
      have hterm_le : ∀ m : Fin n,
          (∑ f : V → Fin k,
            if f (σ m) = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) (σ m)
            then assignProb p k f else 0) ≤
          p ^ i.val * (1 - p) * (1 - p ^ (i.val + 1)) ^ m.val := by
        intro m
        let P : V → Fin k → Prop := fun x j ↦
          if x = σ m then j = i
          else if (σ.symm x).val < m.val then j.val ≤ i.val
          else True
        have himp : ∀ f : V → Fin k,
            (f (σ m) = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) (σ m)) →
            ∀ x : V, P x (f x) := by
          rintro f ⟨hfu, hv_cl⟩ x
          dsimp only [P]
          split_ifs with hx1 hx2
          · rw [hx1]; exact hfu
          · by_contra hgt
            push Not at hgt
            have hmem_succ : x ∈ (hierarchyOfLevels hk f).sets i.succ := by
              simp only [hierarchyOfLevels, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.val_succ]
              omega
            rw [mem_clusterVertices_iff, hierarchyOfLevels_level, hfu, lt_distToSet_iff] at hv_cl
            have hlt := hv_cl x hmem_succ
            have hmono := hσ_mono (show σ.symm x ≤ m from le_of_lt hx2)
            dsimp only at hmono
            rw [Equiv.apply_symm_apply] at hmono
            rw [vertexDist_comm] at hlt
            linarith
        have hle_sum :
            (∑ f : V → Fin k,
              if f (σ m) = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) (σ m)
              then assignProb p k f else 0) ≤
            (∑ f : V → Fin k, if ∀ x : V, P x (f x) then assignProb p k f else 0) := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          split_ifs with hA hP hP2
          · exact le_rfl
          · exact absurd (himp f hA) hP
          · exact assignProb_nonneg hp0.le hp1 f
          · exact le_rfl
        refine hle_sum.trans_eq ?_
        rw [sum_assignProb_filter p P]
        rw [← Equiv.prod_comp σ]
        have hfac : ∀ r : Fin n,
            (∑ j : Fin k, if P (σ r) j then levelWeight p k j else 0) =
              if r = m then p ^ i.val * (1 - p)
              else if r.val < m.val then 1 - p ^ (i.val + 1)
              else 1 := by
          intro r
          dsimp only [P]
          simp only [Equiv.symm_apply_apply]
          by_cases hrm : r = m
          · subst hrm
            simp only [ite_true]
            rw [Finset.sum_eq_single i]
            · simp [levelWeight, hlast]
            · intro b _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hneq : σ r ≠ σ m := fun h ↦ hrm (σ.injective h)
            simp only [hneq, hrm, ite_false]
            by_cases hlt : r.val < m.val
            · simp only [hlt, ite_true]
              exact sum_levelWeight_le p hlast
            · simp [hlt, sum_levelWeight p hk]
        simp_rw [hfac]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [ite_true]
        congr 1
        have hsub : ∀ r ∈ (Finset.univ.erase m : Finset (Fin n)),
            (if r = m then p ^ i.val * (1 - p)
             else if r.val < m.val then 1 - p ^ (i.val + 1)
             else 1) =
            if r.val < m.val then 1 - p ^ (i.val + 1) else 1 := by
          intro r hr
          have hne : r ≠ m := (Finset.mem_erase.mp hr).1
          simp [hne]
        rw [Finset.prod_congr rfl hsub]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have hfilt : Finset.filter (fun r : Fin n ↦ r.val < m.val) (Finset.univ.erase m) =
            Finset.filter (fun r : Fin n ↦ r.val < m.val) Finset.univ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true, true_and, and_iff_right_iff_imp]
          intro hlt heq
          subst heq
          exact lt_irrefl _ hlt
        rw [hfilt]
        have hbij : (Finset.filter (fun r : Fin n ↦ r.val < m.val) Finset.univ).card =
            (Finset.range m.val).card := by
          refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_range.mpr hr
          · intro r₁ _ r₂ _ h
            exact Fin.ext h
          · intro b hb
            rw [Finset.mem_range] at hb
            exact ⟨⟨b, lt_trans hb m.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        rw [hbij, Finset.card_range]
      calc (∑ m : Fin n,
              ∑ f : V → Fin k,
                if f (σ m) = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) (σ m)
                then assignProb p k f else 0)
          ≤ (∑ m : Fin n, p ^ i.val * (1 - p) * (1 - p ^ (i.val + 1)) ^ m.val) :=
            Finset.sum_le_sum fun m _ ↦ hterm_le m
        _ = p ^ i.val * (1 - p) * ∑ m : Fin n, (1 - p ^ (i.val + 1)) ^ m.val := by
            rw [Finset.mul_sum]
        _ = p ^ i.val * (1 - p) * ∑ m ∈ Finset.range n, (1 - p ^ (i.val + 1)) ^ m := by
            rw [Fin.sum_univ_eq_sum_range]
        _ ≤ p ^ i.val * (1 - p) * (1 / p ^ (i.val + 1)) := by
            refine mul_le_mul_of_nonneg_left
              (geom_sum_one_sub_le (pow_pos hp0 _) (pow_le_one₀ hp0.le hp1) n)
              (mul_nonneg (pow_nonneg hp0.le _) (sub_nonneg.mpr hp1))
        _ = (1 - p) / p := by
            rw [pow_succ]
            field_simp [hp0.ne']
        _ ≤ 1 / p := by
            gcongr
            linarith
        _ = (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := one_div_samplingProb hn_pos
    · have hi_eq : i.val + 1 = k := by omega
      have hterm_le : ∀ u : V,
          (∑ f : V → Fin k,
            if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
            then assignProb p k f else 0) ≤ p ^ i.val := by
        intro u
        have hle : (∑ f : V → Fin k,
            if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
            then assignProb p k f else 0) ≤
            ∑ f : V → Fin k, if ∀ x : V, x = u → f x = i then assignProb p k f else 0 := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          split_ifs with hA hP hP2
          · exact le_rfl
          · exact absurd (fun x hx ↦ hx ▸ hA.1) hP
          · exact assignProb_nonneg hp0.le hp1 f
          · exact le_rfl
        refine hle.trans_eq ?_
        rw [sum_assignProb_filter p (fun x j ↦ x = u → j = i)]
        rw [Finset.prod_eq_single u]
        · simp only [true_implies]
          rw [Finset.sum_eq_single i]
          · simp [levelWeight, hlast]
          · intro b _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hne
          simp [hne, sum_levelWeight p hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc (∑ u : V, ∑ f : V → Fin k,
              if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
              then assignProb p k f else 0)
          ≤ (∑ _u : V, p ^ i.val) := Finset.sum_le_sum fun u _ ↦ hterm_le u
        _ = (n : ℝ) * p ^ i.val := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
            have hkpos : (k : ℝ) ≠ 0 := by positivity
            have hpow : p ^ i.val = (n : ℝ) ^ (-(i.val : ℝ) / (k : ℝ)) := by
              dsimp only [p, samplingProb]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_rpos.le]
              congr 1
              ring
            rw [hpow]
            calc (n : ℝ) * (n : ℝ) ^ (-(i.val : ℝ) / (k : ℝ))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(i.val : ℝ) / (k : ℝ)) := by
                    rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + (-(i.val : ℝ) / (k : ℝ))) := (Real.rpow_add hn_rpos _ _).symm
              _ = (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
                    congr 1
                    have hi_cast : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hi_eq
                    field_simp [hkpos]
                    linarith
  calc (∑ v : V, ∑ i : Fin k, ∑ u : V, ∑ f : V → Fin k,
          if f u = i ∧ v ∈ clusterVertices W (hierarchyOfLevels hk f) u
          then assignProb p k f else 0)
      ≤ (∑ _v : V, ∑ _i : Fin k, (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun i _ ↦ hinner v i
    _ = (n : ℝ) * ((k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
    _ = (k : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
        rw [Real.rpow_add hn_rpos, Real.rpow_one]
        ring

end ExpectedClusterSize

end Papers.arxiv_2507_13869
