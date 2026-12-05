module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinhuan Wang, Chengying Huan, Zhibin Wang,
   Chen Tian, Yuede Ji, Hang Liu, "Bingo: Radix-based Bias Factorization for Random Walk on
   Dynamic Graphs", arXiv:2504.10233, https://arxiv.org/abs/2504.10233, DOI:
   https://doi.org/10.1145/3689031.3717456. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10233.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness Theorem and Monte Carlo Sampling Baselines for Bingo

This module formalizes Theorem 1 (Correctness) and the classical Monte Carlo sampling baselines
from Wang et al., *Bingo: Radix-based Bias Factorization for Random Walk on Dynamic Graphs*
(`arXiv:2504.10233`), Sections 2.3 and 4.1:

## Main definitions

* `Papers.arxiv_2504_10233.DynamicWeightedGraph.bingoMarkovChain`: per-snapshot Markov chain
  induced by Bingo's hierarchical sampling at every vertex of a dynamic graph.
* `Papers.arxiv_2504_10233.AliasTable`: Vose/Walker alias table (`main.tex:265`) with
  `AliasTable.samplePMF` and `AliasTable.Represents`.
* `Papers.arxiv_2504_10233.bingoAliasPMF`: end-to-end Bingo sampling combining an inter-group
  alias table with uniform intra-group sampling (`main.tex:365, 371`).
* `Papers.arxiv_2504_10233.itsPrefixSum`, `Papers.arxiv_2504_10233.itsLookup`:
  Inverse Transform Sampling prefix-sum array and interval lookup (`main.tex:267`).
* `Papers.arxiv_2504_10233.rejectionAcceptProb`, `Papers.arxiv_2504_10233.rejectionOutputPMF`:
  multi-round geometric rejection sampling (`main.tex:269-270`).

## Main results

* `Papers.arxiv_2504_10233.bingoPMF_eq_targetPMF`: **Theorem (Correctness)**
  (`main.tex:340-354`), proving `bingoPMF w K hbound hpos = targetPMF w hpos`.
* `Papers.arxiv_2504_10233.bingo_correctness_real`: exact real-valued Eq. (7)–(8) proof
  `∑ k, P(p_k) * P(v_i | p_k) = w_i / ∑_j w_j`.
* `Papers.arxiv_2504_10233.DynamicWeightedGraph.bingoMarkovChain_eq_randomWalk`:
  exact equivalence of the dynamic-graph Markov chains and all `L`-step walk laws.
* `Papers.arxiv_2504_10233.AliasTable.exists_of_weights`,
  `Papers.arxiv_2504_10233.AliasTable.samplePMF_eq_targetNNRealPMF`, and
  `Papers.arxiv_2504_10233.bingoAliasPMF_eq_targetPMF`: constructive existence and exactness
  of the alias table and of alias-backed Bingo sampling.
* `Papers.arxiv_2504_10233.its_sampling_eq_targetPMF`: exactness of Inverse Transform Sampling.
* `Papers.arxiv_2504_10233.weightedRejectionOutputPMF_eq_targetNNRealPMF` and
  `Papers.arxiv_2504_10233.weightedRejection_expectedTrials`: exactness and expected trial
  count `d · max(w) / ∑_i w_i` of weighted rejection sampling (`main.tex:270`).
* `Papers.arxiv_2504_10233.runningExample_bingo_witness`: concrete non-degenerate ground
  witness matching the paper's running example (`main.tex:364-368`).
-/

public section

namespace Papers.arxiv_2504_10233

open Finset
open scoped ENNReal NNReal

/-! ### Theorem (Correctness) (Section 4.1, `main.tex:340-354`) -/

/-- **Theorem (Correctness)** (`main.tex:340-354`): Bingo's two-stage radix-based hierarchical
sampling yields the exact same neighbor transition probability distribution as Eq. (2). -/
theorem bingoPMF_eq_targetPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) :
    bingoPMF w K hbound hpos = targetPMF w hpos := by
  ext i
  rw [bingoPMF_apply, targetPMF_apply]
  have hsumW : ∑ j : Fin K, groupWeight w j.val = ∑ j, w j :=
    sum_groupWeight_eq_sum w K hbound
  have hterm :
      ∀ k : Fin K,
        interGroupPMF w K hbound hpos k *
          (if hk : 0 < groupWeight w k.val then
            intraGroupPMF w k.val ((groupWeight_pos_iff w k.val).mp hk) i
          else 0) =
          ((w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) / ((∑ j, w j : ℕ) : ℝ≥0∞) := by
    intro k
    by_cases hk : 0 < groupWeight w k.val
    · rw [dite_eq_left hk, interGroupPMF_apply, intraGroupPMF_apply_eq_bitand_div, hsumW]
      have hne0 : (groupWeight w k.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
      have htop : (groupWeight w k.val : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc (groupWeight w k.val : ℝ≥0∞) * ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ *
            (((w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) * (groupWeight w k.val : ℝ≥0∞)⁻¹)
          = ((groupWeight w k.val : ℝ≥0∞) * (groupWeight w k.val : ℝ≥0∞)⁻¹) *
            (((w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) * ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹) := by ring
        _ = 1 * (((w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) * ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hne0 htop]
        _ = ((w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) * ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
    · have hk0 : groupWeight w k.val = 0 := Nat.eq_zero_of_not_pos hk
      have hwi0 : w i &&& 2 ^ k.val = 0 := by
        have hle : w i &&& 2 ^ k.val ≤ groupWeight w k.val := by
          rw [groupWeight_eq_sum]
          exact Finset.single_le_sum (f := fun j ↦ w j &&& 2 ^ k.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [dite_eq_right hk, mul_zero, hwi0, Nat.cast_zero, ENNReal.zero_div]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_fin_land_two_pow_eq (w i) K (hbound i)]

/-- Real-valued transition probability corollary of Theorem (Correctness):
`(bingoPMF w K hbound hpos i).toReal = w_i / ∑_j w_j`. -/
theorem bingoPMF_apply_toReal {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) (i : ι) :
    (bingoPMF w K hbound hpos i).toReal = (w i : ℝ) / ∑ j, (w j : ℝ) := by
  rw [bingoPMF_eq_targetPMF, targetPMF_apply_toReal]

/-- Real-valued algebraic statement of Theorem (Correctness) following Eqs. (5)–(8)
(`main.tex:345-353`): `∑_{k < K} P(p_k) · P(v_i | p_k) = w_i / ∑_j w_j`. -/
theorem bingo_correctness_real {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) (i : ι) :
    ∑ k : Fin K, groupProbReal w K k * intraGroupProbReal w k.val i =
      (w i : ℝ) / ∑ j, (w j : ℝ) := by
  have hsumW : (∑ j : Fin K, (groupWeight w j.val : ℝ)) = ∑ j, (w j : ℝ) := by
    exact_mod_cast sum_groupWeight_eq_sum w K hbound
  have hSpos : (0 : ℝ) < ∑ j, (w j : ℝ) := by exact_mod_cast hpos
  have hterm :
      ∀ k : Fin K,
        groupProbReal w K k * intraGroupProbReal w k.val i =
          ((w i &&& 2 ^ k.val : ℕ) : ℝ) / ∑ j, (w j : ℝ) := by
    intro k
    rw [groupProbReal_eq, intraGroupProbReal_eq, hsumW]
    by_cases hk : groupWeight w k.val = 0
    · have hwi0 : w i &&& 2 ^ k.val = 0 := by
        have hle : w i &&& 2 ^ k.val ≤ groupWeight w k.val := by
          rw [groupWeight_eq_sum]
          exact Finset.single_le_sum (f := fun j ↦ w j &&& 2 ^ k.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp [hk, hwi0]
    · have hkR : (groupWeight w k.val : ℝ) ≠ 0 := by exact_mod_cast hk
      have hSR : (∑ j, (w j : ℝ)) ≠ 0 := hSpos.ne'
      field_simp [hkR, hSR]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast sum_fin_land_two_pow_eq (w i) K (hbound i)

/-- The Markov chain on snapshot `t` of a weighted dynamic graph generated by Bingo's
hierarchical radix sampling at every active vertex. -/
noncomputable def DynamicWeightedGraph.bingoMarkovChain {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t K : ℕ) (hbound : ∀ u v, G.weight t u v < 2 ^ K) :
    Cslib.Probability.MarkovChain V where
  step u :=
    if h : 0 < ∑ v, G.weight t u v then
      bingoPMF (G.weight t u) K (hbound u) h
    else
      PMF.pure u

/-- At every timestamp `t`, Bingo's per-vertex hierarchical sampling produces the exact same
`Cslib.Probability.MarkovChain` as the weighted random walk on snapshot `t`. -/
theorem DynamicWeightedGraph.bingoMarkovChain_eq_randomWalk {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t K : ℕ) (hbound : ∀ u v, G.weight t u v < 2 ^ K) :
    G.bingoMarkovChain t K hbound = G.randomWalk t := by
  ext u v
  by_cases hu : 0 < ∑ x, G.weight t u x
  · change (if h : 0 < ∑ x, G.weight t u x then
      bingoPMF (G.weight t u) K (hbound u) h else PMF.pure u) v = G.randomWalk t u v
    rw [dite_eq_left hu, G.randomWalk_step_eq_targetPMF t hu, bingoPMF_eq_targetPMF]
  · have hu0 : ∑ x, G.weight t u x = 0 := Nat.eq_zero_of_not_pos hu
    change (if h : 0 < ∑ x, G.weight t u x then
      bingoPMF (G.weight t u) K (hbound u) h else PMF.pure u) v = G.randomWalk t u v
    rw [dite_eq_right hu, G.randomWalk_step_of_sum_eq_zero t hu0]

/-- Consequently, for every walk length `L`, `L`-step random walks simulated by Bingo have the
exact same transition law as the weighted random walk on snapshot `t`. -/
theorem DynamicWeightedGraph.bingoMarkovChain_pow_eq {V : Type*} [Fintype V]
    (G : DynamicWeightedGraph V ℕ) (t K L : ℕ) (hbound : ∀ u v, G.weight t u v < 2 ^ K) :
    (G.bingoMarkovChain t K hbound) ^ L = (G.randomWalk t) ^ L := by
  rw [G.bingoMarkovChain_eq_randomWalk t K hbound]

/-! ### Alias Method and Alias-Backed Bingo Sampling (Sections 2.3 and 4.1) -/

/-- A Vose/Walker alias table over `n` buckets (`main.tex:265`): bucket `b` holds candidate `b`
with normalized weight `prob b ∈ [0, 1]` and secondary candidate `aliasIdx b` with complementary
weight `1 - prob b`. -/
@[ext]
structure AliasTable (n : ℕ) where
  /-- Primary probability threshold `prob b ≤ 1` inside bucket `b`. -/
  prob : Fin n → ℝ≥0
  /-- Secondary (alias) candidate stored in bucket `b`. -/
  aliasIdx : Fin n → Fin n
  /-- Every bucket threshold lies in `[0, 1]`. -/
  prob_le_one : ∀ b, prob b ≤ 1

/-- Two-outcome Bernoulli distribution inside bucket `b`: returns `b` with probability `prob b`
and `aliasIdx b` with probability `1 - prob b`. -/
noncomputable def AliasTable.bucketPMF {n : ℕ} (T : AliasTable n) (b : Fin n) : PMF (Fin n) :=
  (PMF.ofFintype (fun c : Bool ↦ if c then (T.prob b : ℝ≥0∞) else ((1 - T.prob b : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le (T.prob_le_one b), ENNReal.coe_one])).map
    (fun c ↦ if c then b else T.aliasIdx b)

/-- Constant-time two-step sampling from an `AliasTable`: pick a bucket `b` uniformly at random,
then sample between `b` and `T.aliasIdx b` via `T.bucketPMF b` (`main.tex:265`). -/
noncomputable def AliasTable.samplePMF {n : ℕ} (hn : 0 < n) (T : AliasTable n) : PMF (Fin n) :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  (Cslib.Probability.PMF.uniformOfFintype (Fin n)).bind T.bucketPMF

/-- Specification that `AliasTable` `T` represents nonnegative weights `w : Fin n → ℝ≥0`:
the total normalized bucket mass assigned to each candidate `i` equals `n · w_i / ∑_j w_j`. -/
def AliasTable.Represents {n : ℕ} (T : AliasTable n) (w : Fin n → ℝ≥0) : Prop :=
  ∀ i : Fin n,
    (T.prob i : ℝ) + ∑ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i), (1 - (T.prob b : ℝ)) =
      (n : ℝ) * (w i : ℝ) / ∑ j, (w j : ℝ)

private theorem aliasTable_bucketPMF_apply {n : ℕ} (T : AliasTable n) (b i : Fin n) :
    T.bucketPMF b i =
      (if i = b then (T.prob b : ℝ≥0∞) else 0) +
        (if i = T.aliasIdx b then ((1 - T.prob b : ℝ≥0) : ℝ≥0∞) else 0) := by
  rw [AliasTable.bucketPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.ofFintype_apply]

/-- Sampling from an alias table representing weights `w` produces the exact target
distribution `targetNNRealPMF w hpos` (`main.tex:265`). -/
theorem AliasTable.samplePMF_eq_targetNNRealPMF {n : ℕ} (hn : 0 < n) (T : AliasTable n)
    (w : Fin n → ℝ≥0) (hpos : 0 < ∑ j, w j) (hrep : T.Represents w) :
    T.samplePMF hn = targetNNRealPMF w hpos := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ext i
  rw [AliasTable.samplePMF, PMF.bind_apply, tsum_fintype, targetNNRealPMF_apply]
  have hsum :
      ∑ b : Fin n,
          Cslib.Probability.PMF.uniformOfFintype (Fin n) b * T.bucketPMF b i =
        (n : ℝ≥0∞)⁻¹ *
          ((T.prob i : ℝ≥0∞) +
            ∑ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i),
              ((1 - T.prob b : ℝ≥0) : ℝ≥0∞)) := by
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      aliasTable_bucketPMF_apply]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [Finset.sum_ite_eq Finset.univ i (fun b ↦ (T.prob b : ℝ≥0∞)),
        ite_eq_left (Finset.mem_univ i)]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbi : T.aliasIdx b = i
      · simp [hbi]
      · have hne : i ≠ T.aliasIdx b := Ne.symm hbi
        simp [hbi, hne]
  rw [hsum]
  have hmass_real :
      (((T.prob i : ℝ≥0∞) +
        ∑ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i),
          ((1 - T.prob b : ℝ≥0) : ℝ≥0∞))).toReal =
        (n : ℝ) * (w i : ℝ) / ∑ j, (w j : ℝ) := by
    have hfin :
        (∑ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i),
          ((1 - T.prob b : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.sum_lt_top.mpr (fun _ _ ↦ ENNReal.coe_lt_top) |>.ne
    rw [ENNReal.toReal_add ENNReal.coe_ne_top hfin, ENNReal.coe_toReal,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]
    have hsub :
        ∀ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i),
          (((1 - T.prob b : ℝ≥0) : ℝ≥0∞)).toReal = 1 - (T.prob b : ℝ) := by
      intro b _
      rw [ENNReal.coe_toReal, NNReal.coe_sub (T.prob_le_one b), NNReal.coe_one]
    rw [Finset.sum_congr rfl hsub]
    exact hrep i
  have hfin_lhs :
      (n : ℝ≥0∞)⁻¹ *
        ((T.prob i : ℝ≥0∞) +
          ∑ b ∈ Finset.univ.filter (fun b ↦ T.aliasIdx b = i),
            ((1 - T.prob b : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne')
    · exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.coe_ne_top, (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top).ne⟩
  have hfin_rhs : (w i : ℝ≥0∞) / ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hpos.ne')
  rw [← ENNReal.toReal_eq_toReal_iff' hfin_lhs hfin_rhs]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hmass_real,
    ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hSR : (∑ j, (w j : ℝ)) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp [hnR, hSR]

private theorem exists_alias_on_finset {ι : Type*} [DecidableEq ι] :
    ∀ k : ℕ, 0 < k → ∀ (S : Finset ι), S.card = k → ∀ (q : ι → ℝ),
      (∀ i ∈ S, 0 ≤ q i) → (∑ i ∈ S, q i = S.card) →
      ∃ (prob : ι → ℝ≥0) (alt : ι → ι),
        (∀ b ∈ S, prob b ≤ 1) ∧
        (∀ b ∈ S, alt b ∈ S) ∧
        (∀ i ∈ S,
          (prob i : ℝ) + ∑ b ∈ S.filter (fun b ↦ alt b = i), (1 - (prob b : ℝ)) = q i) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ S hcard q hq_nonneg hq_sum
    by_cases hall : ∀ i ∈ S, q i = 1
    · refine ⟨fun _ ↦ 1, id, fun _ _ ↦ le_rfl, fun b hb ↦ hb, ?_⟩
      intro i hi
      simp [hall i hi]
    · push Not at hall
      have hex_lt : ∃ s ∈ S, q s < 1 := by
        by_contra hno
        push Not at hno
        have hsum_eq : ∑ i ∈ S, (1 : ℝ) = ∑ i ∈ S, q i := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hq_sum]
        have heq := (Finset.sum_eq_sum_iff_of_le (s := S) (fun i hi ↦ hno i hi)).mp hsum_eq
        obtain ⟨i, hi, hne⟩ := hall
        exact hne (heq i hi).symm
      have hex_gt : ∃ l ∈ S, 1 < q l := by
        by_contra hno
        push Not at hno
        have hsum_eq : ∑ i ∈ S, q i = ∑ i ∈ S, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hq_sum]
        have heq := (Finset.sum_eq_sum_iff_of_le (s := S) (fun i hi ↦ hno i hi)).mp hsum_eq
        obtain ⟨i, hi, hne⟩ := hall
        exact hne (heq i hi)
      obtain ⟨s, hs, hqs_lt⟩ := hex_lt
      obtain ⟨l, hl, hql_gt⟩ := hex_gt
      have hsl : s ≠ l := fun h ↦ by subst h; linarith
      have hm_pos : 0 < m := by
        have h2 : 2 ≤ S.card := by
          calc 2 = ({s, l} : Finset ι).card := by rw [Finset.card_pair hsl]
            _ ≤ S.card := Finset.card_le_card
              (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hl))
        omega
      let S' : Finset ι := S.erase s
      have hcard' : S'.card = m := by
        rw [Finset.card_erase_of_mem hs, hcard]; omega
      have hl' : l ∈ S' := Finset.mem_erase.mpr ⟨hsl.symm, hl⟩
      let q' : ι → ℝ := Function.update q l (q l + q s - 1)
      have hq'_nonneg : ∀ i ∈ S', 0 ≤ q' i := by
        intro i hi
        by_cases hil : i = l
        · subst hil
          simp only [q', Function.update_self]
          linarith [hq_nonneg s hs]
        · simp only [q', Function.update_of_ne hil]
          exact hq_nonneg i (Finset.mem_of_mem_erase hi)
      have hq'_sum : ∑ i ∈ S', q' i = S'.card := by
        have hsplit : ∑ i ∈ S', q' i = q' l + ∑ i ∈ S'.erase l, q' i :=
          (Finset.add_sum_erase S' q' hl').symm
        have hrest : ∑ i ∈ S'.erase l, q' i = ∑ i ∈ S'.erase l, q i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have hS_split : ∑ i ∈ S, q i = q s + (q l + ∑ i ∈ S'.erase l, q i) := by
          rw [← Finset.add_sum_erase S q hs, ← Finset.add_sum_erase S' q hl']
        rw [hsplit, hrest, hcard']
        simp only [q', Function.update_self]
        rw [hcard] at hq_sum
        push_cast at hq_sum ⊢
        linarith
      obtain ⟨prob', alt', hprob', halt', hmass'⟩ :=
        ih hm_pos S' hcard' q' hq'_nonneg hq'_sum
      let pS : ℝ≥0 := ⟨q s, hq_nonneg s hs⟩
      let prob : ι → ℝ≥0 := Function.update prob' s pS
      let alt : ι → ι := Function.update alt' s l
      refine ⟨prob, alt, ?_, ?_, ?_⟩
      · intro b hb
        by_cases hbs : b = s
        · subst hbs
          simp only [prob, Function.update_self]
          exact_mod_cast hqs_lt.le
        · simp only [prob, Function.update_of_ne hbs]
          exact hprob' b (Finset.mem_erase.mpr ⟨hbs, hb⟩)
      · intro b hb
        by_cases hbs : b = s
        · subst hbs
          simp only [alt, Function.update_self]
          exact hl
        · simp only [alt, Function.update_of_ne hbs]
          exact Finset.mem_of_mem_erase (halt' b (Finset.mem_erase.mpr ⟨hbs, hb⟩))
      · intro i hi
        have hfilter_eq :
            ∀ j, S.filter (fun b ↦ alt b = j) =
              (if l = j then insert s else id) (S'.filter (fun b ↦ alt' b = j)) := by
          intro j
          ext b
          by_cases hbs : b = s
          · subst hbs
            by_cases hlj : l = j
            · subst hlj
              simp [alt, hs]
            · simp [alt, hs, hlj, S']
          · by_cases hlj : l = j
            · subst hlj
              simp [alt, hbs, S']
            · simp [alt, hbs, hlj, S']
        have hs_not_mem : ∀ j, s ∉ S'.filter (fun b ↦ alt' b = j) := by
          intro j hmem
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
        have hsum_on_S' :
            ∀ j, ∑ b ∈ S'.filter (fun b ↦ alt' b = j), (1 - (prob b : ℝ)) =
              ∑ b ∈ S'.filter (fun b ↦ alt' b = j), (1 - (prob' b : ℝ)) := by
          intro j
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbs : b ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
          simp [prob, Function.update_of_ne hbs]
        by_cases his : i = s
        · rw [his]
          have hls : l ≠ s := hsl.symm
          rw [hfilter_eq s, ite_eq_right hls, id_eq]
          have hempty : S'.filter (fun b ↦ alt' b = s) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro b hb heq
            exact (Finset.mem_erase.mp (heq ▸ halt' b hb)).1 rfl
          rw [hempty, Finset.sum_empty, add_zero]
          have hps : prob s = pS := Function.update_self s pS prob'
          rw [hps]
          rfl
        · have hi' : i ∈ S' := Finset.mem_erase.mpr ⟨his, hi⟩
          have hpi : prob i = prob' i := Function.update_of_ne his _ _
          by_cases hil : i = l
          · rw [hil]
            rw [hfilter_eq l, ite_eq_left rfl, Finset.sum_insert (hs_not_mem l),
              hsum_on_S' l, ← hil, hpi, hil]
            have hps : prob s = pS := Function.update_self s pS prob'
            have hml := hmass' l hl'
            simp only [q', Function.update_self] at hml
            rw [hps]
            change (prob' l : ℝ) +
              ((1 - q s) + ∑ b ∈ S'.filter (fun b ↦ alt' b = l), (1 - (prob' b : ℝ))) = q l
            linarith
          · have hli : l ≠ i := Ne.symm hil
            rw [hfilter_eq i, ite_eq_right hli, id_eq, hsum_on_S' i, hpi]
            have hmi := hmass' i hi'
            simp only [q', Function.update_of_ne hil] at hmi
            exact hmi

/-- **Existence of an Alias Table** (`main.tex:265`): for every `n > 0` and every nonnegative
weight vector `w : Fin n → ℝ≥0` with positive total weight, there exists an `AliasTable n`
representing `w` and therefore sampling from `targetNNRealPMF w hpos`. -/
theorem AliasTable.exists_of_weights {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ≥0)
    (hpos : 0 < ∑ j, w j) :
    ∃ T : AliasTable n, T.Represents w ∧ T.samplePMF hn = targetNNRealPMF w hpos := by
  let q : Fin n → ℝ := fun i ↦ (n : ℝ) * (w i : ℝ) / ∑ j, (w j : ℝ)
  have hSpos : (0 : ℝ) < ∑ j, (w j : ℝ) := by exact_mod_cast hpos
  have hq_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q i := by
    intro i _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg (w i))) hSpos.le
  have hq_sum :
      ∑ i ∈ (Finset.univ : Finset (Fin n)), q i = (Finset.univ : Finset (Fin n)).card := by
    simp only [q, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hSpos.ne']
  obtain ⟨prob, alt, hprob, _, hmass⟩ :=
    exists_alias_on_finset n hn Finset.univ (by simp) q hq_nonneg hq_sum
  refine ⟨⟨prob, alt, fun b ↦ hprob b (Finset.mem_univ b)⟩, ?_, ?_⟩
  · intro i
    exact hmass i (Finset.mem_univ i)
  · exact AliasTable.samplePMF_eq_targetNNRealPMF hn _ w hpos (fun i ↦ hmass i (Finset.mem_univ i))

/-- End-to-end alias-backed Bingo sampling (`main.tex:365, 371`): Stage (i) samples a radix
group `k : Fin K` using an `AliasTable K` representing `groupWeight w`, and Stage (ii) draws
a neighbor uniformly from `radixGroup w k`. -/
noncomputable def bingoAliasPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ) (hK : 0 < K)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j)
    (T : AliasTable K) (hrep : T.Represents (fun k : Fin K ↦ (groupWeight w k.val : ℝ≥0))) :
    PMF ι :=
  (T.samplePMF hK).bindOnSupport fun k hk ↦
    intraGroupPMF w k.val (by
      have hWpos : 0 < ∑ j : Fin K, (groupWeight w j.val : ℝ≥0) := by
        exact_mod_cast (sum_groupWeight_eq_sum w K hbound).symm ▸ hpos
      rw [T.samplePMF_eq_targetNNRealPMF hK _ hWpos hrep,
        mem_support_targetNNRealPMF_iff] at hk
      exact (groupWeight_pos_iff w k.val).mp (Nat.pos_of_ne_zero (by exact_mod_cast hk)))

/-- **End-to-End Alias-Backed Bingo Correctness**: combining an inter-group alias table with
uniform intra-group sampling produces the exact target distribution `targetPMF w hpos`. -/
theorem bingoAliasPMF_eq_targetPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ) (hK : 0 < K)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j)
    (T : AliasTable K) (hrep : T.Represents (fun k : Fin K ↦ (groupWeight w k.val : ℝ≥0))) :
    bingoAliasPMF w K hK hbound hpos T hrep = targetPMF w hpos := by
  have hWpos : 0 < ∑ j : Fin K, (groupWeight w j.val : ℝ≥0) := by
    exact_mod_cast (sum_groupWeight_eq_sum w K hbound).symm ▸ hpos
  have hinter : T.samplePMF hK = interGroupPMF w K hbound hpos := by
    ext k
    rw [T.samplePMF_eq_targetNNRealPMF hK _ hWpos hrep, targetNNRealPMF_apply,
      interGroupPMF_apply, ENNReal.coe_natCast]
    congr 1
    push_cast
    rfl
  rw [← bingoPMF_eq_targetPMF w K hbound hpos]
  ext i
  rw [bingoAliasPMF, PMF.bindOnSupport_apply, tsum_fintype, bingoPMF_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hgw : 0 < groupWeight w k.val
  · have hsupp : k ∈ (interGroupPMF w K hbound hpos).support :=
      (mem_support_interGroupPMF_iff k).mpr hgw.ne'
    have hne0 : T.samplePMF hK k ≠ 0 := by
      rw [hinter]
      exact (PMF.mem_support_iff _ _).mp hsupp
    rw [dite_eq_right hne0, dite_eq_left hgw, hinter]
  · have hgw0 : groupWeight w k.val = 0 := Nat.eq_zero_of_not_pos hgw
    have h0' : interGroupPMF w K hbound hpos k = 0 := by
      rw [interGroupPMF_apply, hgw0, Nat.cast_zero, ENNReal.zero_div]
    have h0 : T.samplePMF hK k = 0 := hinter ▸ h0'
    rw [dite_eq_left h0, dite_eq_right hgw, mul_zero, mul_zero]

/-- Every valid integer-bias instance with `K > 0` admits an inter-group alias table whose
alias-backed Bingo sampler equals `targetPMF w hpos`. -/
theorem exists_bingo_aliasTable {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ) (hK : 0 < K)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) :
    ∃ (T : AliasTable K) (hrep : T.Represents (fun k : Fin K ↦ (groupWeight w k.val : ℝ≥0))),
      bingoAliasPMF w K hK hbound hpos T hrep = targetPMF w hpos := by
  have hWpos : 0 < ∑ j : Fin K, (groupWeight w j.val : ℝ≥0) := by
    exact_mod_cast (sum_groupWeight_eq_sum w K hbound).symm ▸ hpos
  obtain ⟨T, hrep, _⟩ :=
    AliasTable.exists_of_weights hK (fun k : Fin K ↦ (groupWeight w k.val : ℝ≥0)) hWpos
  exact ⟨T, hrep, bingoAliasPMF_eq_targetPMF w K hK hbound hpos T hrep⟩

/-! ### Inverse Transform Sampling (Section 2.3, `main.tex:267`) -/

/-- Exclusive prefix-sum CDF array `c_k = ∑_{j < k} w_j` for Inverse Transform Sampling
(`main.tex:267`). -/
def itsPrefixSum {d : ℕ} (w : Fin d → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin d, if j.val < k then w j else 0

/-- `itsPrefixSum w 0 = 0`. -/
@[simp]
theorem itsPrefixSum_zero {d : ℕ} (w : Fin d → ℕ) : itsPrefixSum w 0 = 0 := by
  simp [itsPrefixSum]

/-- `itsPrefixSum w d = ∑ j, w j`. -/
@[simp]
theorem itsPrefixSum_total {d : ℕ} (w : Fin d → ℕ) : itsPrefixSum w d = ∑ j, w j := by
  simp [itsPrefixSum, Fin.is_lt]

/-- Step recurrence `c_{i+1} = c_i + w_i`. -/
theorem itsPrefixSum_succ {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    itsPrefixSum w (i.val + 1) = itsPrefixSum w i.val + w i := by
  rw [itsPrefixSum, itsPrefixSum]
  have hsplit :
      ∀ j : Fin d,
        (if j.val < i.val + 1 then w j else 0) =
          (if j.val < i.val then w j else 0) + (if j = i then w j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [hji, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i w, ite_eq_left (Finset.mem_univ i)]

/-- `itsPrefixSum w` is monotone. -/
theorem itsPrefixSum_mono {d : ℕ} (w : Fin d → ℕ) {a b : ℕ} (hab : a ≤ b) :
    itsPrefixSum w a ≤ itsPrefixSum w b := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases ha : j.val < a
  · have hb : j.val < b := lt_of_lt_of_le ha hab
    simp [ha, hb]
  · simp [ha]

/-- Every `x < ∑ j, w j` falls into a unique interval `[c_i, c_{i+1})`. -/
theorem existsUnique_its_interval {d : ℕ} (w : Fin d → ℕ) {x : ℕ} (hx : x < ∑ j, w j) :
    ∃! i : Fin d, itsPrefixSum w i.val ≤ x ∧ x < itsPrefixSum w (i.val + 1) := by
  have hex : ∃ k : ℕ, x < itsPrefixSum w k := ⟨d, by simpa using hx⟩
  let m : ℕ := Nat.find hex
  have hm : x < itsPrefixSum w m := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro h0
    rw [h0, itsPrefixSum_zero] at hm
    omega
  have hm_le_d : m ≤ d := Nat.find_min' hex (by simpa using hx)
  let i : Fin d := ⟨m - 1, by omega⟩
  have hi_succ : i.val + 1 = m := by simp [i]; omega
  have hi_low : itsPrefixSum w i.val ≤ x := by
    have hlt : i.val < Nat.find hex := by dsimp only [i, m]; omega
    have hnot : ¬ (x < itsPrefixSum w i.val) := Nat.find_min hex hlt
    omega
  refine ⟨i, ⟨hi_low, hi_succ ▸ hm⟩, ?_⟩
  intro j ⟨hj_low, hj_high⟩
  by_contra hji
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
  · have hle : itsPrefixSum w (j.val + 1) ≤ itsPrefixSum w i.val :=
      itsPrefixSum_mono w (Nat.succ_le_of_lt hlt)
    omega
  · have hle : itsPrefixSum w (i.val + 1) ≤ itsPrefixSum w j.val :=
      itsPrefixSum_mono w (Nat.succ_le_of_lt hgt)
    rw [hi_succ] at hle
    omega

/-- Interval lookup function for Inverse Transform Sampling: maps `x ∈ {0, ..., c_d - 1}` to
the unique neighbor `i` satisfying `c_i ≤ x < c_{i+1}` (`main.tex:267`). -/
noncomputable def itsLookup {d : ℕ} (w : Fin d → ℕ) (x : Fin (∑ j, w j)) : Fin d :=
  Classical.choose (existsUnique_its_interval w x.isLt)

/-- `itsLookup w x = i` iff `c_i ≤ x < c_{i+1}`. -/
theorem itsLookup_eq_iff {d : ℕ} (w : Fin d → ℕ) (x : Fin (∑ j, w j)) (i : Fin d) :
    itsLookup w x = i ↔ itsPrefixSum w i.val ≤ x.val ∧ x.val < itsPrefixSum w (i.val + 1) := by
  have hspec := Classical.choose_spec (existsUnique_its_interval w x.isLt)
  constructor
  · intro h
    rw [← h]
    exact hspec.1
  · intro hi
    exact (hspec.2 i hi).symm

/-- **Exactness of Inverse Transform Sampling** (`main.tex:267`): drawing `x` uniformly from
`{0, ..., c_d - 1}` and applying `itsLookup w` produces `targetPMF w hpos`. -/
theorem its_sampling_eq_targetPMF {d : ℕ} (w : Fin d → ℕ) (hpos : 0 < ∑ j, w j) :
    let _ : Nonempty (Fin (∑ j, w j)) := Fin.pos_iff_nonempty.mp hpos
    (Cslib.Probability.PMF.uniformOfFintype (Fin (∑ j, w j))).map (itsLookup w) =
      targetPMF w hpos := by
  intro _
  ext i
  rw [PMF.map_apply, tsum_fintype, targetPMF_apply]
  have hsum :
      ∑ x : Fin (∑ j, w j),
          (if i = itsLookup w x then
            Cslib.Probability.PMF.uniformOfFintype (Fin (∑ j, w j)) x else 0) =
        ((Finset.univ.filter (fun x : Fin (∑ j, w j) ↦ itsLookup w x = i)).card : ℝ≥0∞) *
          ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hcomm :
        ∀ x : Fin (∑ j, w j),
          (if i = itsLookup w x then ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ else 0) =
            (if itsLookup w x = i then ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
      intro x
      by_cases h : itsLookup w x = i
      · simp [h]
      · have h' : i ≠ itsLookup w x := Ne.symm h
        simp [h, h']
    simp_rw [hcomm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  trans ((Finset.univ.filter (fun x : Fin (∑ j, w j) ↦ itsLookup w x = i)).card : ℝ≥0∞) *
      ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹
  · convert hsum
  · rw [div_eq_mul_inv]
    congr 1
    have hcard :
        (Finset.univ.filter (fun x : Fin (∑ j, w j) ↦ itsLookup w x = i)).card = w i := by
      have hbij :
          (Finset.univ.filter (fun x : Fin (∑ j, w j) ↦ itsLookup w x = i)).card =
            (Finset.Ico (itsPrefixSum w i.val) (itsPrefixSum w (i.val + 1))).card := by
        refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_Ico]
          exact (itsLookup_eq_iff w x i).mp hx.2
        · intro x _ y _ hxy
          exact Fin.ext hxy
        · intro m hm
          rw [Finset.mem_Ico] at hm
          have hlt : m < ∑ j, w j := by
            have hle : itsPrefixSum w (i.val + 1) ≤ itsPrefixSum w d :=
              itsPrefixSum_mono w (Nat.succ_le_of_lt i.isLt)
            rw [itsPrefixSum_total] at hle
            omega
          refine ⟨⟨m, hlt⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (itsLookup_eq_iff w ⟨m, hlt⟩ i).mpr hm⟩
      rw [hbij, Nat.card_Ico, itsPrefixSum_succ, Nat.add_sub_cancel_left]
    rw [hcard]

/-! ### Rejection Sampling and Expected Trial Count (Section 2.3, `main.tex:269-270`) -/

/-- Single-round acceptance probability `p_acc = ∑_a prop(a) · acc(a)` of rejection sampling. -/
noncomputable def rejectionAcceptProb {α : Type*} [Fintype α] (prop : PMF α)
    (acc : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ a, prop a * acc a

/-- Evaluation of `rejectionAcceptProb` as a finite sum over the proposal support. -/
theorem rejectionAcceptProb_eq {α : Type*} [Fintype α] (prop : PMF α) (acc : α → ℝ≥0∞) :
    rejectionAcceptProb prop acc = ∑ a, prop a * acc a := by rfl

/-- Total acceptance probability never exceeds `1` when every `acc a ≤ 1`. -/
theorem rejectionAcceptProb_le_one {α : Type*} [Fintype α] (prop : PMF α)
    (acc : α → ℝ≥0∞) (hle : ∀ a, acc a ≤ 1) :
    rejectionAcceptProb prop acc ≤ 1 := by
  calc rejectionAcceptProb prop acc
      = ∑ a, prop a * acc a := rfl
    _ ≤ ∑ a, prop a * 1 := Finset.sum_le_sum fun a _ ↦ mul_le_mul_right (hle a) (prop a)
    _ = ∑ a, prop a := by simp
    _ = 1 := by
        rw [← prop.tsum_coe,
          tsum_eq_sum (s := Finset.univ) (fun a ha ↦ absurd (Finset.mem_univ a) ha)]

/-- Exact multi-round rejection sampling output probability at `a`:
summing `(1 - p_acc)^t · prop(a) · acc(a)` over all rounds `t : ℕ` yields
`(prop(a) · acc(a)) / p_acc`. -/
theorem tsum_rejection_round_eq {α : Type*} [Fintype α] (prop : PMF α)
    (acc : α → ℝ≥0∞) (hle : ∀ a, acc a ≤ 1) (a : α) :
    ∑' t : ℕ, (1 - rejectionAcceptProb prop acc) ^ t * (prop a * acc a) =
      (prop a * acc a) / rejectionAcceptProb prop acc := by
  have hp_le : rejectionAcceptProb prop acc ≤ 1 := rejectionAcceptProb_le_one prop acc hle
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hp_le, ENNReal.div_eq_inv_mul]

/-- Output distribution `PMF` of multi-round rejection sampling (`main.tex:269-270`). -/
noncomputable def rejectionOutputPMF {α : Type*} [Fintype α] (prop : PMF α)
    (acc : α → ℝ≥0∞) (hle : ∀ a, acc a ≤ 1) (hacc : rejectionAcceptProb prop acc ≠ 0) :
    PMF α :=
  PMF.ofFintype (fun a ↦ ∑' t : ℕ, (1 - rejectionAcceptProb prop acc) ^ t * (prop a * acc a))
    (by
      have hp_le : rejectionAcceptProb prop acc ≤ 1 := rejectionAcceptProb_le_one prop acc hle
      have hp_top : rejectionAcceptProb prop acc ≠ ⊤ :=
        (lt_of_le_of_lt hp_le ENNReal.one_lt_top).ne
      simp_rw [tsum_rejection_round_eq prop acc hle, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact ENNReal.mul_inv_cancel hacc hp_top)

/-- Pointwise evaluation of `rejectionOutputPMF`. -/
theorem rejectionOutputPMF_apply {α : Type*} [Fintype α] (prop : PMF α)
    (acc : α → ℝ≥0∞) (hle : ∀ a, acc a ≤ 1) (hacc : rejectionAcceptProb prop acc ≠ 0) (a : α) :
    rejectionOutputPMF prop acc hle hacc a =
      (prop a * acc a) / rejectionAcceptProb prop acc := by
  rw [rejectionOutputPMF, PMF.ofFintype_apply, tsum_rejection_round_eq prop acc hle a]

/-- Expected number of trials of a geometric stopping time with per-round acceptance
probability `p ∈ (0, 1]` equals `1 / p` (`main.tex:270`). -/
theorem geometric_expected_trials {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p = 1 / p := by
  have hr_nonneg : 0 ≤ 1 - p := by linarith
  have hr_lt : 1 - p < 1 := by linarith
  have hnorm : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    exact hr_lt
  have h1 : HasSum (fun t : ℕ ↦ (t : ℝ) * (1 - p) ^ t) ((1 - p) / (1 - (1 - p)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun t : ℕ ↦ (1 - p) ^ t) (1 - (1 - p))⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt
  have h12 :
      HasSum (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t)
        ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) := by
    have hfun :
        (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t) =
          fun t : ℕ ↦ (t : ℝ) * (1 - p) ^ t + (1 - p) ^ t := by
      ext t; push_cast; ring
    rw [hfun]
    exact h1.add h2
  have hmul := h12.mul_right p
  rw [hmul.tsum_eq]
  have hpne : p ≠ 0 := hp0.ne'
  field_simp [hpne]
  ring

/-- Acceptance probability of weighted rejection sampling over `Fin d` with envelope `M`
(`∀ i, w i ≤ M`) equals `(∑_i w_i) / (d · M)` (`main.tex:269-270`). -/
theorem weightedRejection_acceptProb {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ≥0) (M : ℝ≥0) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rejectionAcceptProb (Cslib.Probability.PMF.uniformOfFintype (Fin d))
      (fun i ↦ (w i : ℝ≥0∞) / (M : ℝ≥0∞)) =
      ((∑ i, w i : ℝ≥0) : ℝ≥0∞) / ((d : ℝ≥0∞) * (M : ℝ≥0∞)) := by
  intro _
  rw [rejectionAcceptProb]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, div_eq_mul_inv]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum : ∑ i, (w i : ℝ≥0∞) = ((∑ i, w i : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  rw [hsum, ENNReal.mul_inv (Or.inl (by exact_mod_cast hd.ne'))
    (Or.inl (ENNReal.natCast_ne_top d))]
  ring

/-- **Exactness of Weighted Rejection Sampling** (`main.tex:269-270`): proposing uniformly over
`Fin d` and accepting with probability `w_i / M` yields `targetNNRealPMF w hpos`. -/
theorem weightedRejectionOutputPMF_eq_targetNNRealPMF {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ≥0)
    (hpos : 0 < ∑ j, w j) {M : ℝ≥0} (hM : 0 < M) (hbound : ∀ i, w i ≤ M) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hle : ∀ i, (w i : ℝ≥0∞) / (M : ℝ≥0∞) ≤ 1 := fun i ↦
      ENNReal.div_le_of_le_mul (by simpa using ENNReal.coe_le_coe.mpr (hbound i))
    have hacc :
        rejectionAcceptProb (Cslib.Probability.PMF.uniformOfFintype (Fin d))
          (fun i ↦ (w i : ℝ≥0∞) / (M : ℝ≥0∞)) ≠ 0 := by
      rw [weightedRejection_acceptProb hd w M]
      exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hpos.ne',
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.coe_ne_top⟩
    rejectionOutputPMF (Cslib.Probability.PMF.uniformOfFintype (Fin d))
      (fun i ↦ (w i : ℝ≥0∞) / (M : ℝ≥0∞)) hle hacc =
      targetNNRealPMF w hpos := by
  intro _ hle hacc
  ext i
  rw [rejectionOutputPMF_apply, weightedRejection_acceptProb hd w M,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, targetNNRealPMF_apply]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdtop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hS0 : ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have hStop : ((∑ j, w j : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hS0) (Or.inl hStop), inv_inv]
  calc (d : ℝ≥0∞)⁻¹ * ((w i : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) *
        (((∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * (M : ℝ≥0∞)))
      = ((d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)) *
        ((w i : ℝ≥0∞) * ((∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by ring
    _ = 1 * 1 * ((w i : ℝ≥0∞) * ((∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.inv_mul_cancel hd0 hdtop, ENNReal.inv_mul_cancel hM0 hMtop]
    _ = (w i : ℝ≥0∞) * ((∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ := by rw [one_mul, one_mul]

/-- **Expected Trial Complexity of Weighted Rejection Sampling** (`main.tex:270`):
the expected number of rounds equals `d · M / ∑_i w_i`. -/
theorem weightedRejection_expectedTrials {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ≥0)
    (hpos : 0 < ∑ j, w j) {M : ℝ≥0} (hM : 0 < M) (hbound : ∀ i, w i ≤ M) :
    let p : ℝ := (∑ i, (w i : ℝ)) / ((d : ℝ) * (M : ℝ))
    ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p =
      (d : ℝ) * (M : ℝ) / ∑ i, (w i : ℝ) := by
  intro p
  have hSpos : (0 : ℝ) < ∑ i, (w i : ℝ) := by exact_mod_cast hpos
  have hdMpos : (0 : ℝ) < (d : ℝ) * (M : ℝ) := mul_pos (by exact_mod_cast hd) (by exact_mod_cast hM)
  have hp0 : 0 < p := div_pos hSpos hdMpos
  have hp1 : p ≤ 1 := by
    rw [div_le_one hdMpos]
    calc ∑ i : Fin d, (w i : ℝ) ≤ ∑ _i : Fin d, (M : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hbound i
      _ = (d : ℝ) * (M : ℝ) := by simp
  rw [geometric_expected_trials hp0 hp1]
  simp only [p, one_div, inv_div]

/-! ### Non-Degenerate Running Example Witness (Section 4.1, `main.tex:364-368`) -/

/-- The paper's running example biases at vertex `2`: edges `(2, 1, 5)`, `(2, 4, 4)`, `(2, 5, 3)`
(`main.tex:365`). -/
def runningExampleBiases : Fin 3 → ℕ := ![5, 4, 3]

/-- Joint non-vacuity and concrete verification of Theorem (Correctness) on the paper's running
example (`main.tex:364-368`): `K = 3`, group weights `W(2^0) = 2`, `W(2^1) = 2`, `W(2^2) = 8`,
and exact transition probabilities `5/12`, `4/12`, `3/12`. -/
theorem runningExample_bingo_witness :
    (∀ i : Fin 3, runningExampleBiases i < 2 ^ 3) ∧
    0 < ∑ j : Fin 3, runningExampleBiases j ∧
    groupWeight runningExampleBiases 0 = 2 ∧
    groupWeight runningExampleBiases 1 = 2 ∧
    groupWeight runningExampleBiases 2 = 8 ∧
    (∀ hbound hpos,
      (bingoPMF runningExampleBiases 3 hbound hpos 0).toReal = 5 / 12 ∧
      (bingoPMF runningExampleBiases 3 hbound hpos 1).toReal = 4 / 12 ∧
      (bingoPMF runningExampleBiases 3 hbound hpos 2).toReal = 3 / 12) := by
  have hbound : ∀ i : Fin 3, runningExampleBiases i < 2 ^ 3 := by decide
  have hsum : ∑ j : Fin 3, runningExampleBiases j = 12 := by decide
  refine ⟨hbound, by omega, by rw [groupWeight_eq_sum]; decide,
    by rw [groupWeight_eq_sum]; decide, by rw [groupWeight_eq_sum]; decide, ?_⟩
  intro hb hp
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [bingoPMF_apply_toReal]
    have hsumR : ∑ j : Fin 3, (runningExampleBiases j : ℝ) = 12 := by exact_mod_cast hsum
    rw [hsumR]
    norm_num [runningExampleBiases]

end Papers.arxiv_2504_10233
