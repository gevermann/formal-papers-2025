module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.WeaklyDenseMain
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases

/-!
# Disjoint Cliques Example and Planted Clique All-or-Nothing (`arxiv-2503.15723`)

Formalizes `sec:examples_wek` (`non-sparse_iz.tex:327-353`): disjoint-cliques constructions &
cardinalities, onion decomposition & `φ_q`, MMSE plateaus & reciprocal gaps, logarithmic
fixed-`m` regime & planted-clique AoN, and the `r_m = 1` / `p_{-1} = 1` boundary erratum.

## Main declarations

- `Papers.«arxiv-2503.15723».blockStart`, `firstTCliquesGraph`, `disjointCliquesGraph`
- `Papers.«arxiv-2503.15723».firstTCliquesGraph_isMaximalRhoMaximizer`,
  `disjointCliquesGraph_onion`, `phiThresh_disjointCliquesGraph`
- `Papers.«arxiv-2503.15723».disjointCliquesThresh`, `disjointCliques_mmse_plateau`,
  `disjointCliques_gap_of_recip_gap`, `disjointCliques_recip_gap_of_sub_sqrt_log`
- `Papers.«arxiv-2503.15723».fixedMCliquesThresh`, `disjointCliques_fixedM_isWeaklyDense`,
  `disjointCliquesThresh_fixedM_tendsto`, `disjointCliques_fixedM_asymptotics`,
  `disjointCliques_plantedClique_aon`
- `Papers.«arxiv-2503.15723».erratum_disjointCliques_r_eq_one`

## Source correspondence

- `non-sparse_iz.tex:327-353` (`sec:examples_wek`).
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
private lemma cast_choose_two_eq {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two k
  push_cast [hk] at h; linarith
private lemma filter_lt_eq_univ {m t : ℕ} (ht : m ≤ t) :
    Finset.univ.filter (fun s : Fin m ↦ s.1 < t) = Finset.univ := by ext s; simp [s.2.trans_le ht]
private lemma filter_lt_succ_eq_insert {m t : ℕ} (ht : t < m) :
    Finset.univ.filter (fun s : Fin m ↦ s.1 < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun s : Fin m ↦ s.1 < t)) := by
  ext s; simp [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]; omega
private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx; have h2 := congrArg Real.log (Real.mul_self_sqrt hx.le)
  rw [Real.log_mul hs.ne' hs.ne'] at h2; linarith [Real.log_le_sub_one_of_pos hs]
private lemma log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))
private lemma tendsto_log_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop
    Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma tendsto_sqrt_log_nat : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))
    Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp tendsto_log_nat
private lemma ncard_biUnion_set {ι α : Type*} [Finite α] (S : Finset ι) (F : ι → Set α)
    (hdisj : (S : Set ι).PairwiseDisjoint F) : (⋃ s ∈ S, F s).ncard = ∑ s ∈ S, (F s).ncard := by
  classical
  rw [show (⋃ s ∈ S, F s) = ((S.biUnion fun s ↦ (Set.toFinite (F s)).toFinset : Finset α) :
      Set α) by ext x; simp, Set.ncard_coe_finset, Finset.card_biUnion fun _ hi _ hj h ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (hdisj hi hj h).le_bot
      ⟨(Set.Finite.mem_toFinset _).mp h1, (Set.Finite.mem_toFinset _).mp h2⟩]
  exact Finset.sum_congr rfl fun s _ ↦ (Set.ncard_eq_toFinset_card _ _).symm
private lemma ennreal_nat_div_le_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) ↔ a * d ≤ c * b := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb.ne') (ENNReal.natCast_ne_top _),
    ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]; norm_cast

/-! ### 1. Disjoint Cliques Construction and Cardinalities -/
section Constructions
/-- Starting index `∑_{i < s} r_i` of the `s`-th clique block. -/
def blockStart {m : ℕ} (r : Fin m → ℕ) (s : Fin m) : ℕ := ∑ i ∈ Finset.univ.filter (· < s), r i
lemma blockStart_def {m : ℕ} (r : Fin m → ℕ) (s : Fin m) :
    blockStart r s = ∑ i ∈ Finset.univ.filter (· < s), r i := by unfold blockStart; rfl
lemma blockStart_add_le_blockStart {m : ℕ} (r : Fin m → ℕ) {s₁ s₂ : Fin m} (h : s₁ < s₂) :
    blockStart r s₁ + r s₁ ≤ blockStart r s₂ := by
  rw [blockStart_def, blockStart_def, add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_insert.mp hi).elim (· ▸ h) fun h' ↦ (Finset.mem_filter.mp h').2.trans h⟩
lemma blockStart_add_le_sum {m : ℕ} (r : Fin m → ℕ) (s : Fin m) :
    blockStart r s + r s ≤ ∑ i : Fin m, r i := by
  rw [blockStart_def, add_comm, ← Finset.sum_insert (by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
lemma eq_of_mem_block {m : ℕ} {r : Fin m → ℕ} {s₁ s₂ : Fin m} {x : ℕ}
    (h₁ : blockStart r s₁ ≤ x ∧ x < blockStart r s₁ + r s₁)
    (h₂ : blockStart r s₂ ≤ x ∧ x < blockStart r s₂ + r s₂) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with h | rfl | h <;>
    [have := blockStart_add_le_blockStart r h; rfl; have := blockStart_add_le_blockStart r h] <;>
    omega
/-- Graph on `Fin n` consisting of the first `t` disjoint cliques `K_{r s}` (`s < t`). -/
def firstTCliquesGraph (n m : ℕ) (r : Fin m → ℕ) (_hsum : ∑ s, r s ≤ n) (t : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ s : Fin m, s.1 < t ∧ blockStart r s ≤ u.1 ∧
    u.1 < blockStart r s + r s ∧ blockStart r s ≤ v.1 ∧ v.1 < blockStart r s + r s
  symm := ⟨fun _ _ ⟨h, s, hs, u1, u2, v1, v2⟩ ↦ ⟨h.symm, s, hs, v1, v2, u1, u2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] lemma firstTCliquesGraph_adj (n m : ℕ) (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) (t : ℕ)
    (u v : Fin n) : (firstTCliquesGraph n m r hsum t).Adj u v ↔ u ≠ v ∧ ∃ s : Fin m, s.1 < t ∧
      blockStart r s ≤ u.1 ∧ u.1 < blockStart r s + r s ∧ blockStart r s ≤ v.1 ∧
      v.1 < blockStart r s + r s := by unfold firstTCliquesGraph; rfl
@[simp] lemma firstTCliquesGraph_zero (n m : ℕ) (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) :
    firstTCliquesGraph n m r hsum 0 = ⊥ := by ext u v; simp
lemma firstTCliquesGraph_mono {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : firstTCliquesGraph n m r hsum t₁ ≤ firstTCliquesGraph n m r hsum t₂ :=
  fun _ _ huv ↦ let ⟨hne, s, hs, hblk⟩ := (firstTCliquesGraph_adj ..).mp huv
  (firstTCliquesGraph_adj ..).mpr ⟨hne, s, lt_of_lt_of_le hs ht, hblk⟩
/-- Disjoint union `⋃_{s < m} K_{r s}` embedded on `Fin n`. -/
def disjointCliquesGraph (n m : ℕ) (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) :
    SimpleGraph (Fin n) := firstTCliquesGraph n m r hsum m
lemma disjointCliquesGraph_def (n m : ℕ) (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) :
    disjointCliquesGraph n m r hsum = firstTCliquesGraph n m r hsum m := by
  unfold disjointCliquesGraph; rfl
@[simp] lemma disjointCliquesGraph_adj (n m : ℕ) (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n)
    (u v : Fin n) : (disjointCliquesGraph n m r hsum).Adj u v ↔ u ≠ v ∧ ∃ s : Fin m,
      blockStart r s ≤ u.1 ∧ u.1 < blockStart r s + r s ∧
      blockStart r s ≤ v.1 ∧ v.1 < blockStart r s + r s := by
  rw [disjointCliquesGraph_def, firstTCliquesGraph_adj]
  exact ⟨fun ⟨h1, s, _, h2⟩ ↦ ⟨h1, s, h2⟩, fun ⟨h1, s, h2⟩ ↦ ⟨h1, s, s.2, h2⟩⟩
private def blockEmb {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) (s : Fin m) :
    Fin (r s) ↪ Fin n :=
  ⟨fun i ↦ ⟨blockStart r s + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 _)
    ((blockStart_add_le_sum r s).trans hsum)⟩,
   fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
private lemma mem_range_blockEmb_iff {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) (s : Fin m)
    (u : Fin n) :
    u ∈ Set.range (blockEmb r hsum s) ↔ blockStart r s ≤ u.1 ∧ u.1 < blockStart r s + r s :=
  ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 _⟩, fun ⟨h1, h2⟩ ↦
    ⟨⟨u.1 - blockStart r s, by omega⟩,
      Fin.ext (by change blockStart r s + (u.1 - blockStart r s) = u.1; omega)⟩⟩
private lemma ncard_range_blockEmb {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) (s : Fin m) :
    (Set.range (blockEmb r hsum s)).ncard = r s := by
  rw [Set.ncard_range_of_injective (blockEmb r hsum s).injective,
    Nat.card_eq_fintype_card, Fintype.card_fin]
private lemma pairwiseDisjoint_range_blockEmb {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun s ↦ Set.range (blockEmb r hsum s)) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (eq_of_mem_block
    ((mem_range_blockEmb_iff r hsum _ _).mp h1) ((mem_range_blockEmb_iff r hsum _ _).mp h2))
private lemma edgeSet_ncard_completeGraph_any {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical rw [← card_graphEdgeFinset, show graphEdgeFinset (⊤ : SimpleGraph V) = Finset.univ by
    ext ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    simpa [mem_graphEdgeFinset_iff] using he', Finset.card_univ, Sym2.card_subtype_not_diag]
lemma support_ncard_firstTCliquesGraph {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) (t : ℕ) : (firstTCliquesGraph n m r hsum t).support.ncard =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t), r s := by
  let S := Finset.univ.filter (fun s : Fin m ↦ s.1 < t)
  have hsupp : (firstTCliquesGraph n m r hsum t).support =
      ⋃ s ∈ S, Set.range (blockEmb r hsum s) := by
    ext u; simp only [SimpleGraph.mem_support, firstTCliquesGraph_adj, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_range_blockEmb_iff, S]
    refine ⟨fun ⟨_, _, s, hs, hu1, hu2, _⟩ ↦ ⟨s, hs, hu1, hu2⟩, fun ⟨s, hs, hu1, hu2⟩ ↦ ?_⟩
    have hrs := hr2 s
    let vN := if u.1 = blockStart r s then blockStart r s + 1 else blockStart r s
    have hvm : blockStart r s ≤ vN ∧ vN < blockStart r s + r s := by dsimp [vN]; split_ifs <;> omega
    exact ⟨⟨vN, lt_of_lt_of_le hvm.2 ((blockStart_add_le_sum r s).trans hsum)⟩, fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [vN] at hv; split_ifs at hv <;> omega,
      s, hs, hu1, hu2, hvm.1, hvm.2⟩
  rw [hsupp, ncard_biUnion_set S _ fun _ _ _ _ h ↦
    pairwiseDisjoint_range_blockEmb r hsum (Set.mem_univ _) (Set.mem_univ _) h]
  exact Finset.sum_congr rfl fun s _ ↦ ncard_range_blockEmb r hsum s
lemma edgeSet_ncard_firstTCliquesGraph {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n) (t : ℕ) :
    (firstTCliquesGraph n m r hsum t).edgeSet.ncard =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t), (r s).choose 2 := by
  let S := Finset.univ.filter (fun s : Fin m ↦ s.1 < t)
  let F : Fin m → Set (Sym2 (Fin n)) :=
    fun s ↦ (blockEmb r hsum s).sym2Map '' (⊤ : SimpleGraph (Fin (r s))).edgeSet
  have hedge : (firstTCliquesGraph n m r hsum t).edgeSet = ⋃ s ∈ S, F s := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, firstTCliquesGraph_adj, Set.mem_iUnion, S,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image, F]
    refine ⟨fun ⟨hne, s, hs, hu1, hu2, hv1, hv2⟩ ↦ ?_, fun ⟨s, hs, e', he', heq⟩ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (mem_range_blockEmb_iff r hsum s u).mpr ⟨hu1, hu2⟩
      obtain ⟨b, hb⟩ := (mem_range_blockEmb_iff r hsum s v).mpr ⟨hv1, hv2⟩
      exact ⟨s, hs, s(a, b), (SimpleGraph.top_adj a b).mpr fun hab ↦
        hne (ha ▸ hb ▸ congrArg (blockEmb r hsum s) hab), by simp [ha, hb]⟩
    · induction e' using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Function.Embedding.sym2Map_apply,
        Sym2.map_mk, Sym2.eq_iff] at he' heq
      have hx := (mem_range_blockEmb_iff r hsum s (blockEmb r hsum s a)).mp ⟨a, rfl⟩
      have hy := (mem_range_blockEmb_iff r hsum s (blockEmb r hsum s b)).mp ⟨b, rfl⟩
      have hne := (blockEmb r hsum s).injective.ne he'; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hne, s, hs, hx.1, hx.2, hy.1, hy.2⟩, ⟨hne.symm, s, hs, hy.1, hy.2, hx.1, hx.2⟩]
  rw [hedge, ncard_biUnion_set S F fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨e₁, _, h1⟩
    ⟨e₂, _, h2⟩ ↦ by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk] at h1 h2
      rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨h, _⟩ | ⟨h, _⟩
      · exact (pairwiseDisjoint_range_blockEmb r hsum (Set.mem_univ s₁)
          (Set.mem_univ s₂) hne).le_bot ⟨⟨a₁, rfl⟩, ⟨a₂, h.symm⟩⟩
      · exact (pairwiseDisjoint_range_blockEmb r hsum (Set.mem_univ s₁)
          (Set.mem_univ s₂) hne).le_bot ⟨⟨a₁, rfl⟩, ⟨b₂, h.symm⟩⟩]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Set.ncard_image_of_injective _ (blockEmb r hsum s).sym2Map.injective,
      edgeSet_ncard_completeGraph_any, Fintype.card_fin]
lemma disjointCliquesGraph_edgeSet_ncard {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n) :
    (disjointCliquesGraph n m r hsum).edgeSet.ncard = ∑ s : Fin m, (r s).choose 2 := by
  rw [disjointCliquesGraph_def, edgeSet_ncard_firstTCliquesGraph, filter_lt_eq_univ le_rfl]
lemma disjointCliquesGraph_support_ncard {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) :
    (disjointCliquesGraph n m r hsum).support.ncard = ∑ s : Fin m, r s := by
  rw [disjointCliquesGraph_def, support_ncard_firstTCliquesGraph hsum hr2, filter_lt_eq_univ le_rfl]
private lemma disjointCliquesGraph_edgeSet_pos {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    {t : ℕ} (ht : t < m) (hr : 2 ≤ r ⟨t, ht⟩) :
    0 < (disjointCliquesGraph n m r hsum).edgeSet.ncard := by
  rw [disjointCliquesGraph_edgeSet_ncard]; exact lt_of_lt_of_le (Nat.choose_pos hr) <|
    Finset.single_le_sum (f := fun s : Fin m ↦ (r s).choose 2) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨t, ht⟩ : Fin m))
private lemma two_mul_edgeSet_ncard_le_support {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * G.edgeSet.ncard ≤ G.support.ncard * (G.support.ncard - 1) := by
  classical
  let hfin := Set.toFinite G.support; let emb : hfin.toFinset ↪ Fin n := .subtype _
  have hsub : G.edgeSet ⊆ emb.sym2Map '' (⊤ : SimpleGraph hfin.toFinset).edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have huv := G.mem_edgeSet.mp he
    exact ⟨s(⟨u, (Set.Finite.mem_toFinset hfin).mpr ⟨v, huv⟩⟩,
      ⟨v, (Set.Finite.mem_toFinset hfin).mpr ⟨u, huv.symm⟩⟩),
      fun h ↦ huv.ne (congrArg Subtype.val h), rfl⟩
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    ((Set.ncard_image_of_injective _ emb.sym2Map.injective).trans
      (by rw [edgeSet_ncard_completeGraph_any, Fintype.card_coe]))
  rw [Set.ncard_eq_toFinset_card G.support hfin, ← two_mul_choose_two hfin.toFinset.card]; omega
end Constructions

/-! ### 2. Exact Onion Decomposition and `φ_q` Formula -/
section OnionFormula
private lemma firstTCliquesGraph_strict_lt {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) {t : ℕ} (ht : t < m) :
    firstTCliquesGraph n m r hsum t < firstTCliquesGraph n m r hsum (t + 1) := by
  refine lt_of_le_of_ne (firstTCliquesGraph_mono hsum (Nat.le_succ t)) fun heq ↦ ?_
  let s₀ : Fin m := ⟨t, ht⟩; have h2 := hr2 s₀
  let u := blockEmb r hsum s₀ ⟨0, by omega⟩; let v := blockEmb r hsum s₀ ⟨1, by omega⟩
  have hu := (mem_range_blockEmb_iff r hsum s₀ u).mp ⟨_, rfl⟩
  have hv := (mem_range_blockEmb_iff r hsum s₀ v).mp ⟨_, rfl⟩
  have hadj : (firstTCliquesGraph n m r hsum (t + 1)).Adj u v := (firstTCliquesGraph_adj ..).mpr
    ⟨(blockEmb r hsum s₀).injective.ne (by simp [Fin.ext_iff]), s₀, Nat.lt_succ_self t,
      hu.1, hu.2, hv.1, hv.2⟩
  rw [← heq, firstTCliquesGraph_adj] at hadj; rcases hadj with ⟨_, s, hs, hu1, hu2, _⟩
  rcases eq_of_mem_block ⟨hu1, hu2⟩ hu with rfl; exact lt_irrefl t hs
private lemma firstTCliquesGraph_step_counts {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) {t : ℕ} (ht : t < m) :
    ((firstTCliquesGraph n m r hsum (t + 1)) \
        (firstTCliquesGraph n m r hsum t)).edgeSet.ncard = (r ⟨t, ht⟩).choose 2 ∧
      ((firstTCliquesGraph n m r hsum (t + 1)).support \
        (firstTCliquesGraph n m r hsum t).support).ncard = r ⟨t, ht⟩ := by
  have hle := firstTCliquesGraph_mono hsum (Nat.le_succ t)
  exact ⟨by rw [edgeSet_sdiff_eq, Set.ncard_sdiff (SimpleGraph.edgeSet_mono hle) (Set.toFinite _),
      edgeSet_ncard_firstTCliquesGraph, edgeSet_ncard_firstTCliquesGraph,
      filter_lt_succ_eq_insert ht, Finset.sum_insert (by simp), Nat.add_sub_cancel],
    by rw [Set.ncard_sdiff (SimpleGraph.support_mono hle) (Set.toFinite _),
      support_ncard_firstTCliquesGraph hsum hr2, support_ncard_firstTCliquesGraph hsum hr2,
      filter_lt_succ_eq_insert ht, Finset.sum_insert (by simp), Nat.add_sub_cancel]⟩
private lemma rhoCut_firstTCliquesGraph_succ {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) {t : ℕ} (ht : t < m) :
    rhoCut (firstTCliquesGraph n m r hsum (t + 1)) (firstTCliquesGraph n m r hsum t) =
      ((r ⟨t, ht⟩ - 1 : ℕ) : ℝ≥0∞) / 2 := by
  obtain ⟨hedge, hsupp⟩ := firstTCliquesGraph_step_counts hsum hr2 ht; have hrs := hr2 ⟨t, ht⟩
  rw [rhoCut_def, hedge, hsupp, ← Nat.cast_two, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
    (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)]
  exact_mod_cast (by rw [two_mul_choose_two, mul_comm] : 2 * (r ⟨t, ht⟩).choose 2 = _)
/-- Adding clique block `t` (with `r` strictly decreasing and `≥ 2`) is the unique maximal
densest-cut augmentation above `firstTCliquesGraph n m r hsum t` (`non-sparse_iz.tex:339`). -/
theorem firstTCliquesGraph_isMaximalRhoMaximizer {n m : ℕ} {r : Fin m → ℕ}
    (hsum : ∑ s, r s ≤ n) (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) {t : ℕ} (ht : t < m) :
    IsMaximalRhoMaximizer (disjointCliquesGraph n m r hsum)
      (firstTCliquesGraph n m r hsum t) (firstTCliquesGraph n m r hsum (t + 1)) := by
  classical
  set H := disjointCliquesGraph n m r hsum; set A := firstTCliquesGraph n m r hsum t
  set J := firstTCliquesGraph n m r hsum (t + 1); set s₀ : Fin m := ⟨t, ht⟩
  have hAJ := firstTCliquesGraph_strict_lt hsum hr2 ht
  have hJH := firstTCliquesGraph_mono hsum (Nat.succ_le_of_lt ht)
  have hrhoJ := rhoCut_firstTCliquesGraph_succ hsum hr2 ht
  have hkey : ∀ K : SimpleGraph (Fin n), A < K → K ≤ H →
      2 * (K \ A).edgeSet.ncard ≤ (K.support \ A.support).ncard * (r s₀ - 1) ∧
      0 < (K.support \ A.support).ncard ∧
      (2 * (K \ A).edgeSet.ncard = (K.support \ A.support).ncard * (r s₀ - 1) → K ≤ J) := by
    intro K hAK hKH; let D := K \ A; let Tset := Finset.univ.filter (fun s : Fin m ↦ t ≤ s.1)
    let B : Fin m → Set (Fin n) := fun s ↦ Set.range (blockEmb r hsum s)
    let Ds : Fin m → SimpleGraph (Fin n) := fun s ↦
      { Adj := fun u v ↦ D.Adj u v ∧ u ∈ B s ∧ v ∈ B s
        symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ D.loopless.irrefl _ h⟩ }
    have hsupp_eq : K.support \ A.support = D.support := by
      ext u; simp only [Set.mem_sdiff, SimpleGraph.mem_support, SimpleGraph.sdiff_adj, D]
      refine ⟨fun ⟨⟨v, h⟩, huA⟩ ↦ ⟨v, h, fun hA ↦ huA ⟨v, hA⟩⟩, fun ⟨v, h, hnA⟩ ↦ ⟨⟨v, h⟩, ?_⟩⟩
      rintro ⟨w, hw⟩; obtain ⟨_, s', hs', u1, u2, _⟩ := (firstTCliquesGraph_adj ..).mp hw
      obtain ⟨hne, s, a1, a2, b1, b2⟩ := (disjointCliquesGraph_adj ..).mp (hKH h)
      rcases eq_of_mem_block ⟨a1, a2⟩ ⟨u1, u2⟩ with rfl
      exact hnA ((firstTCliquesGraph_adj ..).mpr ⟨hne, s, hs', a1, a2, b1, b2⟩)
    have hD_adj : ∀ {u v : Fin n}, D.Adj u v → ∃ s ∈ Tset, u ∈ B s ∧ v ∈ B s := fun h ↦ by
      obtain ⟨hne, s, u1, u2, v1, v2⟩ := (disjointCliquesGraph_adj ..).mp (hKH h.1)
      have hts : t ≤ s.1 := by_contra fun hlt ↦
        h.2 ((firstTCliquesGraph_adj ..).mpr ⟨hne, s, by omega, u1, u2, v1, v2⟩)
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts⟩,
        (mem_range_blockEmb_iff r hsum s _).mpr ⟨u1, u2⟩,
        (mem_range_blockEmb_iff r hsum s _).mpr ⟨v1, v2⟩⟩
    have hdisjB : (Tset : Set (Fin m)).PairwiseDisjoint B := fun s₁ _ s₂ _ h ↦
      pairwiseDisjoint_range_blockEmb r hsum (Set.mem_univ s₁) (Set.mem_univ s₂) h
    have hsupp_sum : (K.support \ A.support).ncard = ∑ s ∈ Tset, (D.support ∩ B s).ncard := by
      have hDs : D.support = ⋃ s ∈ Tset, (D.support ∩ B s) := by
        ext u; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨v, h⟩ ↦ let ⟨s, hs, hu, _⟩ := hD_adj h; ⟨s, hs, ⟨v, h⟩, hu⟩,
          fun ⟨_, _, h, _⟩ ↦ h⟩
      conv_lhs => rw [hsupp_eq, hDs]
      exact ncard_biUnion_set Tset (fun s ↦ D.support ∩ B s) fun _ h1 _ h2 h ↦
        Set.disjoint_left.mpr fun _ ha hb ↦ (hdisjB h1 h2 h).le_bot ⟨ha.2, hb.2⟩
    have hedge_sum : (K \ A).edgeSet.ncard = ∑ s ∈ Tset, (Ds s).edgeSet.ncard := by
      have hDe : D.edgeSet = ⋃ s ∈ Tset, (Ds s).edgeSet := by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion]; constructor
        · intro h; obtain ⟨s, hs, hu, hv⟩ := hD_adj h; exact ⟨s, hs, h, hu, hv⟩
        · rintro ⟨_, _, h⟩; exact h.1
      change D.edgeSet.ncard = _; rw [hDe]
      exact ncard_biUnion_set Tset (fun s ↦ (Ds s).edgeSet) fun _ h1 _ h2 h ↦
        Set.disjoint_left.mpr (Sym2.ind fun _ _ ha hb ↦ (hdisjB h1 h2 h).le_bot ⟨ha.2.1, hb.2.1⟩)
    have hterm : ∀ s ∈ Tset, 2 * (Ds s).edgeSet.ncard ≤ (D.support ∩ B s).ncard * (r s₀ - 1) ∧
        (t < s.1 → 0 < (Ds s).edgeSet.ncard →
          2 * (Ds s).edgeSet.ncard < (D.support ∩ B s).ncard * (r s₀ - 1)) := fun s hs ↦ by
      have hDv : (Ds s).support.ncard ≤ (D.support ∩ B s).ncard :=
        Set.ncard_le_ncard (fun u ⟨v, h, hu, _⟩ ↦ ⟨⟨v, h⟩, hu⟩) (Set.toFinite _)
      have hvr : (D.support ∩ B s).ncard ≤ r s :=
        (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
          (ncard_range_blockEmb r hsum s)
      have hrs_le := hanti.antitone (show s₀ ≤ s from (Finset.mem_filter.mp hs).2)
      have hdeg := two_mul_edgeSet_ncard_le_support (Ds s)
      refine ⟨hdeg.trans (Nat.mul_le_mul hDv (by omega)), fun hts _ ↦ ?_⟩
      have hrs_lt := hanti (show s₀ < s from hts)
      have hDs2 : 2 ≤ (Ds s).support.ncard := by
        by_contra hlt
        rw [show (Ds s).support.ncard - 1 = 0 by omega, Nat.mul_zero] at hdeg
        omega
      exact lt_of_le_of_lt hdeg (lt_of_le_of_lt (Nat.mul_le_mul_right _ hDv)
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
    have he_pos : 0 < D.edgeSet.ncard := edgeSet_sdiff_pos_of_lt hAK
    have hdegD := two_mul_edgeSet_ncard_le_support D
    have hv_pos : 0 < (K.support \ A.support).ncard := by
      rw [hsupp_eq]; by_contra h0; have hz : D.support.ncard = 0 := by omega
      rw [hz, Nat.zero_mul] at hdegD; omega
    refine ⟨?_, hv_pos, fun heq u v huv ↦ ?_⟩
    · rw [hedge_sum, hsupp_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun s hs ↦ (hterm s hs).1
    · by_cases huA : A.Adj u v
      · exact firstTCliquesGraph_mono hsum (Nat.le_succ t) huA
      · obtain ⟨s, hs, huB, hvB⟩ := hD_adj ⟨huv, huA⟩
        have hs_eq : s.1 = t := by
          have hts := (Finset.mem_filter.mp hs).2; by_contra hne
          have hlt := Finset.sum_lt_sum (fun i hi ↦ (hterm i hi).1)
            ⟨s, hs, (hterm s hs).2 (lt_of_le_of_ne hts (Ne.symm hne))
              ((Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u, v), ⟨⟨huv, huA⟩, huB, hvB⟩⟩)⟩
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← hedge_sum, ← hsupp_sum] at hlt; omega
        have hu' := (mem_range_blockEmb_iff r hsum s u).mp huB
        have hv' := (mem_range_blockEmb_iff r hsum s v).mp hvB
        exact (firstTCliquesGraph_adj ..).mpr ⟨huv.ne, s, by omega, hu'.1, hu'.2, hv'.1, hv'.2⟩
  refine ⟨⟨hAJ, hJH, fun K hAK hKH ↦ ?_⟩, fun K hK ↦ ?_⟩
  · obtain ⟨hmul, hv_pos, _⟩ := hkey K hAK hKH
    rw [hrhoJ, rhoCut_def, ← Nat.cast_two, ennreal_nat_div_le_iff hv_pos two_pos]; linarith
  · have heq_rho : rhoCut J A ≤ rhoCut K A := hK.2.2 J hAJ hJH
    obtain ⟨hmul, hv_pos, himp⟩ := hkey K hK.1 hK.2.1
    rw [hrhoJ, rhoCut_def, ← Nat.cast_two, ennreal_nat_div_le_iff two_pos hv_pos] at heq_rho
    dsimp only [s₀] at hmul himp; rw [mul_comm] at heq_rho; exact himp (by omega)
/-- Exact onion decomposition of `disjointCliquesGraph`: length `m` and `t`-th layer equal to
`firstTCliquesGraph n m r hsum t` (`non-sparse_iz.tex:339`). -/
theorem disjointCliquesGraph_onion {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) :
    onionLength (disjointCliquesGraph n m r hsum) = m ∧
      ∀ t ≤ m, onionLayer (disjointCliquesGraph n m r hsum) t =
        firstTCliquesGraph n m r hsum t :=
  let hu := onionLayer_unique (H := disjointCliquesGraph n m r hsum)
    (J := firstTCliquesGraph n m r hsum) (M := m) (firstTCliquesGraph_zero n m r hsum)
    (disjointCliquesGraph_def n m r hsum).symm
    fun _ ht ↦ firstTCliquesGraph_isMaximalRhoMaximizer hsum hr2 hanti ht
  ⟨hu.1.symm, fun t ht ↦ (hu.2 t ht).symm⟩
/-- Exact formula `φ_q(H) = n^{-2/(r_t - 1)}` on the `t`-th clique interval
(`non-sparse_iz.tex:340`). -/
theorem phiThresh_disjointCliquesGraph {n m : ℕ} {r : Fin m → ℕ} (hsum : ∑ s, r s ≤ n)
    (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) {t : ℕ} (ht : t < m) {q : ℝ}
    (hq : q ∈ Set.Ico
      (((∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t), (r s).choose 2 : ℕ) : ℝ) /
        ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ))
      (((∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t + 1), (r s).choose 2 : ℕ) : ℝ) /
        ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ))) :
    phiThresh n (disjointCliquesGraph n m r hsum) q =
      (n : ℝ) ^ (-(2 : ℝ) / ((r ⟨t, ht⟩ : ℝ) - 1)) := by
  obtain ⟨hlen, hlay⟩ := disjointCliquesGraph_onion hsum hr2 hanti
  have hHpos := disjointCliquesGraph_edgeSet_pos hsum ht (hr2 ⟨t, ht⟩)
  have hk_pos : (0 : ℝ) < (disjointCliquesGraph n m r hsum).edgeSet.ncard :=
    Nat.cast_pos.mpr hHpos
  have hleH := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (firstTCliquesGraph_mono hsum
    (Nat.succ_le_of_lt ht))) (Set.toFinite _)
  have hq1 : q < 1 := lt_of_lt_of_le hq.2 ((div_le_one hk_pos).mpr <| by
    rw [edgeSet_ncard_firstTCliquesGraph] at hleH; exact_mod_cast hleH)
  have hphi := (phiThresh_eq_onionLayer hHpos hq1 (lt_of_lt_of_eq ht hlen.symm)
    (by rw [hlay t ht.le, edgeSet_ncard_firstTCliquesGraph]; exact (div_le_iff₀ hk_pos).mp hq.1)
    (by rw [hlay (t + 1) (Nat.succ_le_of_lt ht), edgeSet_ncard_firstTCliquesGraph]
        exact (lt_div_iff₀ hk_pos).mp hq.2)).2
  obtain ⟨he_diff, hv_diff⟩ := firstTCliquesGraph_step_counts hsum hr2 ht
  rw [hlay (t + 1) (Nat.succ_le_of_lt ht), hlay t ht.le] at hphi
  rw [hphi, hv_diff, he_diff, cast_choose_two_eq (by have := hr2 ⟨t, ht⟩; omega)]
  have hr2_R : (2 : ℝ) ≤ r ⟨t, ht⟩ := by exact_mod_cast hr2 ⟨t, ht⟩
  congr 1; field_simp [show (r ⟨t, ht⟩ : ℝ) - 1 ≠ 0 by linarith,
    show (r ⟨t, ht⟩ : ℝ) ≠ 0 by linarith]
private noncomputable def cliqueEdgeFrac {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n)
    (k : ℕ) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < k), ((r s).choose 2 : ℝ)) /
    ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ)
private lemma cliqueEdgeFrac_def {n m : ℕ} (r : Fin m → ℕ) (hsum : ∑ s, r s ≤ n) (k : ℕ) :
    cliqueEdgeFrac r hsum k = (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < k),
      ((r s).choose 2 : ℝ)) / ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ) := by
  unfold cliqueEdgeFrac; rfl
private lemma phiThresh_disjointCliquesGraph_const {n m : ℕ} {r : Fin m → ℕ}
    (hsum : ∑ s, r s ≤ n) (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) {t : ℕ} (ht : t < m)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Ico (cliqueEdgeFrac r hsum t) (cliqueEdgeFrac r hsum (t + 1)))
    (hq₂ : q₂ ∈ Set.Ico (cliqueEdgeFrac r hsum t) (cliqueEdgeFrac r hsum (t + 1))) :
    phiThresh n (disjointCliquesGraph n m r hsum) q₁ =
      phiThresh n (disjointCliquesGraph n m r hsum) q₂ := by
  obtain ⟨hlen, hlay⟩ := disjointCliquesGraph_onion hsum hr2 hanti
  have hE := disjointCliquesGraph_edgeSet_pos hsum ht (hr2 ⟨t, ht⟩)
  have hI : ∀ x ∈ Set.Ico (cliqueEdgeFrac r hsum t) (cliqueEdgeFrac r hsum (t + 1)),
      x ∈ Set.Ico (((onionLayer (disjointCliquesGraph n m r hsum) t).edgeSet.ncard : ℝ) /
          ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ))
        (((onionLayer (disjointCliquesGraph n m r hsum) (t + 1)).edgeSet.ncard : ℝ) /
          ((disjointCliquesGraph n m r hsum).edgeSet.ncard : ℝ)) := fun x hx ↦ by
    rwa [cliqueEdgeFrac_def, cliqueEdgeFrac_def, ← Nat.cast_sum, ← Nat.cast_sum,
      ← edgeSet_ncard_firstTCliquesGraph hsum t, ← edgeSet_ncard_firstTCliquesGraph hsum (t + 1),
      ← hlay t ht.le, ← hlay (t + 1) (Nat.succ_le_of_lt ht)] at hx
  exact (phiThresh_const_on_onionInterval hE (lt_of_lt_of_eq ht hlen.symm) (hI q₁ hq₁)).trans
    (phiThresh_const_on_onionInterval hE (lt_of_lt_of_eq ht hlen.symm) (hI q₂ hq₂)).symm
end OnionFormula

/-! ### 3. MMSE Plateaus and Reciprocal-Gap Sufficiency -/
section PlateausAndGaps
/-- Plateau threshold `p_{t-1}` (`1` at `0`, `n^{-2/(r_{t-1}-1)}` for `1 ≤ t ≤ m`, `0` else). -/
noncomputable def disjointCliquesThresh (n m : ℕ) (r : Fin m → ℕ) (t : ℕ) : ℝ :=
  if h0 : t = 0 then 1
  else if ht : t ≤ m then (n : ℝ) ^ (-(2 : ℝ) / ((r ⟨t - 1, by omega⟩ : ℝ) - 1)) else 0
lemma disjointCliquesThresh_def (n m : ℕ) (r : Fin m → ℕ) (t : ℕ) :
    disjointCliquesThresh n m r t = if h0 : t = 0 then 1 else if ht : t ≤ m then
      (n : ℝ) ^ (-(2 : ℝ) / ((r ⟨t - 1, by omega⟩ : ℝ) - 1)) else 0 := by
  unfold disjointCliquesThresh; rfl
@[simp] lemma disjointCliquesThresh_zero (n m : ℕ) (r : Fin m → ℕ) :
    disjointCliquesThresh n m r 0 = 1 := by simp [disjointCliquesThresh_def]
@[simp] lemma disjointCliquesThresh_succ (n m : ℕ) (r : Fin m → ℕ) {t : ℕ} (ht : t < m) :
    disjointCliquesThresh n m r (t + 1) = (n : ℝ) ^ (-(2 : ℝ) / ((r ⟨t, ht⟩ : ℝ) - 1)) := by
  simp [disjointCliquesThresh_def, Nat.succ_le_of_lt ht]
@[simp] lemma disjointCliquesThresh_of_gt (n m : ℕ) (r : Fin m → ℕ) {t : ℕ} (ht : m < t) :
    disjointCliquesThresh n m r t = 0 := by
  simp [disjointCliquesThresh_def, show t ≠ 0 by omega, show ¬t ≤ m by omega]
lemma disjointCliquesThresh_nonneg (n m : ℕ) (r : Fin m → ℕ) (t : ℕ) :
    0 ≤ disjointCliquesThresh n m r t := by
  rw [disjointCliquesThresh_def]; split_ifs
  exacts [zero_le_one, Real.rpow_nonneg (Nat.cast_nonneg n) _, le_rfl]
private lemma phiThresh_disjointCliquesGraph_point {n m : ℕ} {r : Fin m → ℕ}
    (hsum : ∑ s, r s ≤ n) (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) {t : ℕ} (ht : t < m) :
    phiThresh n (disjointCliquesGraph n m r hsum) (cliqueEdgeFrac r hsum t) =
      disjointCliquesThresh n m r (t + 1) := by
  rw [disjointCliquesThresh_succ n m r ht, cliqueEdgeFrac_def, ← Nat.cast_sum]
  refine phiThresh_disjointCliquesGraph hsum hr2 hanti ht ⟨le_rfl, div_lt_div_of_pos_right ?_
    (Nat.cast_pos.mpr (disjointCliquesGraph_edgeSet_pos hsum ht (hr2 ⟨t, ht⟩)))⟩
  rw [filter_lt_succ_eq_insert ht, Finset.sum_insert (by simp)]
  exact_mod_cast Nat.lt_add_of_pos_left (Nat.choose_pos (hr2 ⟨t, ht⟩))
private noncomputable def smallCliqueSize (n : ℕ) : ℕ :=
  min n (max 2 (Nat.floor (Real.sqrt (Real.log (n : ℝ)))))
private lemma smallCliqueSize_le (n : ℕ) : ∑ _ : Fin 1, smallCliqueSize n ≤ n := by
  change smallCliqueSize n ≤ n; exact min_le_left _ _
private noncomputable def smallCliqueGraph (n : ℕ) : SimpleGraph (Fin n) :=
  disjointCliquesGraph n 1 (fun _ ↦ smallCliqueSize n) (smallCliqueSize_le n)
private lemma smallCliqueGraph_def (n : ℕ) : smallCliqueGraph n =
    disjointCliquesGraph n 1 (fun _ ↦ smallCliqueSize n) (smallCliqueSize_le n) := by
  unfold smallCliqueGraph; rfl
private lemma smallCliqueSize_tendsto : Filter.Tendsto smallCliqueSize Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦
    let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_sqrt_log_nat (B + 1 : ℝ)
    ⟨max N B, fun n hn ↦ le_min ((le_max_right N B).trans hn)
      ((Nat.le_floor (by linarith [hN n ((le_max_left N B).trans hn)])).trans (le_max_right _ _))⟩
private lemma smallCliqueGraph_isWeaklyDense : IsWeaklyDense smallCliqueGraph := by
  rw [isWeaklyDense_def]
  have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) / 8) Filter.atTop Filter.atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by simp [Real.sqrt_eq_rpow]).atTop_div_const (by norm_num)
  refine ((Filter.tendsto_atTop_mono' Filter.atTop (by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hs := Real.sqrt_pos.mpr hm_pos; have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    calc Real.sqrt (m : ℝ) / 8 = ((m : ℝ) / 2) / (4 * Real.sqrt (m : ℝ)) := by
          field_simp [hs.ne']; nlinarith [Real.mul_self_sqrt hm_pos.le]
      _ ≤ ((m : ℝ) - 1) / (2 * Real.log (m : ℝ)) := div_le_div₀ (by linarith) (by linarith)
          (mul_pos two_pos (Real.log_pos (by linarith))) (by linarith [log_le_two_mul_sqrt hm_pos]))
    hsqrt).comp smallCliqueSize_tendsto).congr' ?_
  filter_upwards [smallCliqueSize_tendsto.eventually_ge_atTop 2] with n hm2
  have hm0 : (smallCliqueSize n : ℝ) ≠ 0 := by exact_mod_cast (by omega : smallCliqueSize n ≠ 0)
  simp only [Function.comp_apply, smallCliqueGraph_def, disjointCliquesGraph_edgeSet_ncard,
    disjointCliquesGraph_support_ncard _ fun _ ↦ hm2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, one_mul, cast_choose_two_eq (by omega : 1 ≤ smallCliqueSize n)]
  field_simp [hm0]
private lemma phiThresh_smallCliqueGraph_zero_tendsto :
    Filter.Tendsto (fun n ↦ phiThresh n (smallCliqueGraph n) 0) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_sqrt_log_nat))
    (Filter.Eventually.of_forall fun n ↦ phiThresh_nonneg n _ 0) ?_
  filter_upwards [tendsto_sqrt_log_nat.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hs2 hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    nlinarith [Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))]
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
    nlinarith [Real.log_le_sub_one_of_pos hn_pos, (by exact_mod_cast hn : (1 : ℝ) ≤ n)]⟩
  have hm_eq : smallCliqueSize n = Nat.floor (Real.sqrt (Real.log (n : ℝ))) := by
    dsimp [smallCliqueSize]
    rw [max_eq_right (Nat.le_floor hs2), min_eq_right (Nat.floor_le_of_le hsqrt_le)]
  have hm2 : 2 ≤ smallCliqueSize n := hm_eq ▸ Nat.le_floor hs2
  have hm1_pos : (0 : ℝ) < (smallCliqueSize n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ smallCliqueSize n := by exact_mod_cast hm2
    linarith
  have hm1_le : (smallCliqueSize n : ℝ) - 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [hm_eq]; linarith [Nat.floor_le (Real.sqrt_nonneg (Real.log (n : ℝ)))]
  have hphi : phiThresh n (smallCliqueGraph n) 0 =
      (n : ℝ) ^ (-(2 : ℝ) / ((smallCliqueSize n : ℝ) - 1)) := by
    simpa [smallCliqueGraph_def, cliqueEdgeFrac_def] using phiThresh_disjointCliquesGraph_point
      (smallCliqueSize_le n) (fun _ ↦ hm2) (fun a b h ↦ absurd h (Subsingleton.elim a b ▸
        lt_irrefl _)) Nat.zero_lt_one
  rw [hphi, Real.rpow_def_of_pos hn_pos]; refine Real.exp_le_exp.mpr ?_
  have hdiv := div_le_div_of_nonneg_left hlog_pos.le hm1_pos hm1_le
  have hsq : Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
    (eq_div_iff (Real.sqrt_pos.mpr hlog_pos).ne').mpr (Real.mul_self_sqrt hlog_pos.le)
  change Real.log (n : ℝ) * (-(2 : ℝ) / ((smallCliqueSize n : ℝ) - 1)) ≤
    -Real.sqrt (Real.log (n : ℝ))
  rw [show Real.log (n : ℝ) * (-(2 : ℝ) / ((smallCliqueSize n : ℝ) - 1)) =
    -(2 * (Real.log (n : ℝ) / ((smallCliqueSize n : ℝ) - 1))) by ring]; linarith
private lemma isWeaklyDense_if_splice {H₁ H₂ : (n : ℕ) → SimpleGraph (Fin n)}
    (h1 : IsWeaklyDense H₁) (h2 : IsWeaklyDense H₂) (P : ℕ → Prop) [DecidablePred P] :
    IsWeaklyDense (fun n ↦ if P n then H₁ n else H₂ n) := by
  rw [isWeaklyDense_def, Filter.tendsto_atTop] at h1 h2 ⊢
  intro C; filter_upwards [h1 C, h2 C] with n hn1 hn2; split_ifs <;> assumption
/-- MMSE plateau asymptotic (`non-sparse_iz.tex:343-346`): for `(1+δ) p_t ≤ p_n ≤ (1-δ) p_{t-1}`,
`MMSE_n(p_n)` converges to the uncovered edge fraction `1 - ∑_{s < t} binom(r_s, 2) / |H|`. -/
theorem disjointCliques_mmse_plateau {m : ℕ → ℕ} {r : ∀ n, Fin (m n) → ℕ}
    (hsum : ∀ n, ∑ s, r n s ≤ n) (hm : ∀ᶠ n in Filter.atTop, 1 ≤ m n)
    (hr2 : ∀ᶠ n in Filter.atTop, ∀ s, 2 ≤ r n s)
    (hanti : ∀ᶠ n in Filter.atTop, StrictAnti (r n))
    (hH : IsWeaklyDense (fun n ↦ disjointCliquesGraph n (m n) (r n) (hsum n)))
    {t : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, t n ≤ m n) {p : ℕ → unitInterval} {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ᶠ n in Filter.atTop,
      (1 + δ) * disjointCliquesThresh n (m n) (r n) (t n + 1) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (1 - δ) * disjointCliquesThresh n (m n) (r n) (t n)) :
    Filter.Tendsto
      (fun n ↦ plantedSubgraphMMSE n (disjointCliquesGraph n (m n) (r n) (hsum n)) (p n) -
        (1 - (∑ s ∈ Finset.univ.filter (fun s : Fin (m n) ↦ s.1 < t n),
          ((r n s).choose 2 : ℝ)) /
          ((disjointCliquesGraph n (m n) (r n) (hsum n)).edgeSet.ncard : ℝ)))
      Filter.atTop (nhds 0) := by
  classical
  let H := fun n ↦ disjointCliquesGraph n (m n) (r n) (hsum n)
  let qf := fun n k ↦ cliqueEdgeFrac (r n) (hsum n) k
  by_cases hδ1 : 1 ≤ δ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm, hr2, hH.eventually_edgeSet_ncard_pos, ht, hp] with n hmn hr2n hE htn hpn
    have htm : t n = m n := by
      by_contra hne; have hlt := lt_of_le_of_ne htn hne
      have hn_pos : (0 : ℝ) < n := by
        have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, hmn⟩ : Fin (m n)))).trans (hsum n)
        have := hr2n ⟨0, hmn⟩; exact_mod_cast (by omega : 0 < n)
      have hthr : 0 < disjointCliquesThresh n (m n) (r n) (t n + 1) := by
        rw [disjointCliquesThresh_succ n (m n) (r n) hlt]; exact Real.rpow_pos_of_pos hn_pos _
      linarith [mul_pos (by linarith : 0 < 1 + δ) hthr, hpn.1, hpn.2,
        mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - δ ≤ 0)
          (disjointCliquesThresh_nonneg n (m n) (r n) (t n))]
    have hp0 : p n = 0 := Subtype.ext (le_antisymm (hpn.2.trans (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (disjointCliquesThresh_nonneg _ _ _ _))) (p n).2.1)
    have hE_eq : (∑ s : Fin (m n), ((r n s).choose 2 : ℝ)) = ((H n).edgeSet.ncard : ℝ) := by
      dsimp only [H]; rw [disjointCliquesGraph_edgeSet_ncard, Nat.cast_sum]
    rw [hp0, plantedSubgraphMMSE_zero_prob, htm, filter_lt_eq_univ le_rfl, hE_eq,
      div_self (Nat.cast_ne_zero.mpr hE.ne'), sub_self, sub_self]
  · push Not at hδ1
    let H₀ := fun n ↦ if t n = 0 then H n else smallCliqueGraph n
    let p₀ := fun n ↦ if t n = 0 then p n else 1
    have hp₀ : ∀ᶠ n in Filter.atTop, (1 + δ) * phiThresh n (H₀ n) 0 ≤ (p₀ n : ℝ) := by
      have hsm := (phiThresh_smallCliqueGraph_zero_tendsto.eventually_le_const
        (by positivity : (0 : ℝ) < (1 + δ)⁻¹)).mono fun n hn ↦
          (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (mul_inv_cancel₀ (by linarith))
      filter_upwards [hm, hr2, hanti, hp, hsm] with n hmn hr2n hantin hpn hs
      dsimp only [H₀, p₀]; split_ifs with ht0
      · have hpt := phiThresh_disjointCliquesGraph_point (hsum n) hr2n hantin hmn
        rw [show cliqueEdgeFrac (r n) (hsum n) 0 = 0 by simp [cliqueEdgeFrac_def]] at hpt
        change (1 + δ) * phiThresh n (H n) 0 ≤ (p n : ℝ); rw [hpt]; simpa [ht0] using hpn.1
      · exact hs
    have hzero_lim := rem_MMSE_above_zero
      (isWeaklyDense_if_splice hH smallCliqueGraph_isWeaklyDense _) hδ hp₀
    let H₁ := fun n ↦ if 1 ≤ t n ∧ t n ≤ m n then H n else (⊤ : SimpleGraph (Fin n))
    let p₁ := fun n ↦ if 1 ≤ t n ∧ t n ≤ m n then p n else 0
    let q_lo := fun n ↦ if 1 ≤ t n ∧ t n ≤ m n then qf n (t n - 1) else 0
    let q_hi := fun n ↦ if 1 ≤ t n ∧ t n ≤ m n then qf n (t n) else 1
    have hq_lo : ∀ᶠ n in Filter.atTop, 0 ≤ q_lo n := Filter.Eventually.of_forall fun n ↦ by
      dsimp [q_lo, qf]; rw [cliqueEdgeFrac_def, ← Nat.cast_sum]; split_ifs <;> positivity
    have hq_lt : ∀ᶠ n in Filter.atTop, q_lo n < q_hi n := by
      filter_upwards [hr2, hH.eventually_edgeSet_ncard_pos] with n hr2n hE
      dsimp only [q_lo, q_hi, qf]; split_ifs with hcond
      · have htm : t n - 1 < m n := by omega
        have hlt_s := filter_lt_succ_eq_insert htm; rw [Nat.sub_add_cancel hcond.1] at hlt_s
        rw [cliqueEdgeFrac_def, cliqueEdgeFrac_def, ← Nat.cast_sum, ← Nat.cast_sum]
        refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hE)
        rw [hlt_s, Finset.sum_insert (by simp)]
        exact_mod_cast Nat.lt_add_of_pos_left (Nat.choose_pos (hr2n ⟨t n - 1, htm⟩))
      · exact zero_lt_one
    have hq_hi : ∀ᶠ n in Filter.atTop, q_hi n ≤ 1 := by
      filter_upwards [hH.eventually_edgeSet_ncard_pos] with n hE
      dsimp only [q_hi, qf]; split_ifs with hcond
      · rw [cliqueEdgeFrac_def, ← Nat.cast_sum]; refine (div_le_one (Nat.cast_pos.mpr hE)).mpr ?_
        change ((∑ s ∈ Finset.univ.filter (fun s : Fin (m n) ↦ s.1 < t n),
          (r n s).choose 2 : ℕ) : ℝ) ≤ ((H n).edgeSet.ncard : ℝ)
        dsimp only [H]; rw [disjointCliquesGraph_edgeSet_ncard]
        exact_mod_cast Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      · exact le_rfl
    have hconst : ∀ᶠ n in Filter.atTop, ∀ q ∈ Set.Ico (q_lo n) (q_hi n),
        phiThresh n (H₁ n) q = phiThresh n (H₁ n) (q_lo n) := by
      filter_upwards [hr2, hanti, Filter.eventually_ge_atTop (2 : ℕ), hq_lt]
        with n hr2n hantin hn2 hlt q hq
      dsimp only [H₁, q_lo, q_hi, qf, H] at q hq hlt ⊢; split_ifs at hq hlt ⊢ with hcond
      · have hq' := hq; have hlt' := hlt; rw [← Nat.sub_add_cancel hcond.1] at hq' hlt'
        exact phiThresh_disjointCliquesGraph_const (hsum n) hr2n hantin (by omega)
          hq' ⟨le_rfl, hlt'⟩
      · rw [phiThresh_completeGraph_eq hn2 hq,
          phiThresh_completeGraph_eq hn2 ⟨le_rfl, zero_lt_one⟩]
    have hp₁ : ∀ᶠ n in Filter.atTop, (1 + δ) * phiThresh n (H₁ n) (q_hi n) ≤ (p₁ n : ℝ) ∧
        (p₁ n : ℝ) ≤ (1 - δ) * phiThresh n (H₁ n) (q_lo n) := by
      filter_upwards [hr2, hanti, hH.eventually_edgeSet_ncard_pos, hp] with n hr2n hantin hE hpn
      dsimp only [H₁, p₁, q_lo, q_hi, qf]; split_ifs with hcond
      · have hlo := phiThresh_disjointCliquesGraph_point (hsum n) hr2n hantin
          (by omega : t n - 1 < m n)
        rw [Nat.sub_add_cancel hcond.1] at hlo
        have hhi : phiThresh n (H n) (cliqueEdgeFrac (r n) (hsum n) (t n)) =
            disjointCliquesThresh n (m n) (r n) (t n + 1) := by
          by_cases htm_lt : t n < m n
          · exact phiThresh_disjointCliquesGraph_point (hsum n) hr2n hantin htm_lt
          · have htm_eq : t n = m n := le_antisymm hcond.2 (le_of_not_gt htm_lt)
            rw [cliqueEdgeFrac_def, ← Nat.cast_sum, htm_eq, filter_lt_eq_univ le_rfl,
              ← disjointCliquesGraph_edgeSet_ncard (hsum n),
              div_self (Nat.cast_ne_zero.mpr hE.ne'), phiThresh_one,
              disjointCliquesThresh_of_gt n (m n) (r n) (by omega)]
        rw [hlo, hhi]; exact hpn
      · simp only [phiThresh_one, mul_zero, Set.Icc.coe_zero]
        exact ⟨le_rfl, mul_nonneg (sub_nonneg.mpr hδ1.le) (phiThresh_nonneg n _ 0)⟩
    have hpos_lim := rem_MMSE_interval
      (isWeaklyDense_if_splice hH isWeaklyDense_completeGraph _) hq_lo hq_lt hq_hi hconst hδ hp₁
    refine squeeze_zero_norm' ?_ (by simpa using
      ((hzero_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.add hpos_lim.norm))
    filter_upwards [ht] with n htn
    change ‖plantedSubgraphMMSE n (H n) (p n) - (1 - qf n (t n))‖ ≤ _
    by_cases ht0 : t n = 0
    · have h0 : H₀ n = H n ∧ p₀ n = p n ∧ qf n (t n) = 0 := by
        simp [H₀, p₀, ht0, qf, cliqueEdgeFrac_def]
      rw [h0.2.2, sub_zero, ← h0.1, ← h0.2.1, Real.norm_eq_abs]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · have hcond : 1 ≤ t n ∧ t n ≤ m n := ⟨Nat.pos_of_ne_zero ht0, htn⟩
      have h1 : H₁ n = H n ∧ p₁ n = p n ∧ q_hi n = qf n (t n) := by simp [H₁, p₁, q_hi, hcond]
      rw [← h1.1, ← h1.2.1, ← h1.2.2, Real.norm_eq_abs]; exact le_add_of_nonneg_left (abs_nonneg _)
/-- A `δ' / log n` gap in `1 / r_{t+1} - 1 / r_t` separates `disjointCliquesThresh` by
`exp(-2 δ')`, ensuring a nonempty `(1 ± δ)` plateau interval (`non-sparse_iz.tex:331`). -/
theorem disjointCliques_gap_of_recip_gap {n m t : ℕ} (hn : 2 ≤ n) (ht : t + 1 < m)
    {r : Fin m → ℕ} (hr2 : ∀ s, 2 ≤ r s) (hanti : StrictAnti r) {δ' : ℝ} (hδ' : 0 < δ')
    (hgap : δ' / Real.log (n : ℝ) ≤
      1 / (r ⟨t + 1, ht⟩ : ℝ) - 1 / (r ⟨t, Nat.lt_of_succ_lt ht⟩ : ℝ)) :
    2 * δ' / Real.log (n : ℝ) ≤
      2 / ((r ⟨t + 1, ht⟩ : ℝ) - 1) - 2 / ((r ⟨t, Nat.lt_of_succ_lt ht⟩ : ℝ) - 1) ∧
    disjointCliquesThresh n m r (t + 2) ≤
      Real.exp (-2 * δ') * disjointCliquesThresh n m r (t + 1) ∧
    (∀ δ : ℝ, 0 < δ → (1 + δ) * Real.exp (-2 * δ') ≤ 1 - δ →
      (1 + δ) * disjointCliquesThresh n m r (t + 2) ≤
        (1 - δ) * disjointCliquesThresh n m r (t + 1)) ∧
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ) * disjointCliquesThresh n m r (t + 2) ≤
      (1 - δ) * disjointCliquesThresh n m r (t + 1) := by
  let s₁ : Fin m := ⟨t, Nat.lt_of_succ_lt ht⟩; let s₂ : Fin m := ⟨t + 1, ht⟩
  have hb2 : (2 : ℝ) ≤ r s₂ := by exact_mod_cast hr2 s₂
  have ha2 : (2 : ℝ) ≤ r s₁ := by exact_mod_cast hr2 s₁
  have hba : (r s₂ : ℝ) < r s₁ := by exact_mod_cast hanti (show s₁ < s₂ from Nat.lt_succ_self t)
  have hrec : 1 / (r s₂ : ℝ) - 1 / (r s₁ : ℝ) ≤ 1 / ((r s₂ : ℝ) - 1) - 1 / ((r s₁ : ℝ) - 1) := by
    rw [show 1 / (r s₂ : ℝ) - 1 / (r s₁ : ℝ) = ((r s₁ : ℝ) - r s₂) / ((r s₂ : ℝ) * r s₁) by
        field_simp,
      show 1 / ((r s₂ : ℝ) - 1) - 1 / ((r s₁ : ℝ) - 1) = ((r s₁ : ℝ) - r s₂) /
        (((r s₂ : ℝ) - 1) * ((r s₁ : ℝ) - 1)) by
        field_simp [show (r s₂ : ℝ) - 1 ≠ 0 by linarith, show (r s₁ : ℝ) - 1 ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith))
      (by nlinarith)
  have h2gap : 2 * δ' / Real.log (n : ℝ) ≤ 2 / ((r s₂ : ℝ) - 1) - 2 / ((r s₁ : ℝ) - 1) := by
    convert mul_le_mul_of_nonneg_left (hgap.trans hrec) (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := log_nat_pos hn
  have hexp_le : disjointCliquesThresh n m r (t + 2) ≤
      Real.exp (-2 * δ') * disjointCliquesThresh n m r (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 from rfl, disjointCliquesThresh_succ n m r ht,
      disjointCliquesThresh_succ n m r (Nat.lt_of_succ_lt ht), Real.rpow_def_of_pos hn_pos,
      Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := (div_le_iff₀ hlog).mp h2gap
    nlinarith [show Real.log (n : ℝ) * (-(2 : ℝ) / ((r s₂ : ℝ) - 1)) =
      -(Real.log (n : ℝ) * (2 / ((r s₂ : ℝ) - 1))) by ring,
      show Real.log (n : ℝ) * (-(2 : ℝ) / ((r s₁ : ℝ) - 1)) =
      -(Real.log (n : ℝ) * (2 / ((r s₁ : ℝ) - 1))) by ring]
  have hstep : ∀ δ : ℝ, 0 < δ → (1 + δ) * Real.exp (-2 * δ') ≤ 1 - δ →
      (1 + δ) * disjointCliquesThresh n m r (t + 2) ≤
        (1 - δ) * disjointCliquesThresh n m r (t + 1) := fun δ _ hδ_exp ↦
    (mul_le_mul_of_nonneg_left hexp_le (by linarith)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ_exp (disjointCliquesThresh_nonneg _ _ _ _))
  have he1 : Real.exp (-2 * δ') < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he0 : 0 < Real.exp (-2 * δ') := Real.exp_pos _
  let δ₀ : ℝ := (1 - Real.exp (-2 * δ')) / (1 + Real.exp (-2 * δ'))
  have hδ₀ : 0 < δ₀ := div_pos (by linarith) (by linarith)
  exact ⟨h2gap, hexp_le, hstep, δ₀, hδ₀, hstep δ₀ hδ₀ (le_of_eq (by
    dsimp [δ₀]; field_simp [show 1 + Real.exp (-2 * δ') ≠ 0 by linarith]; ring))⟩
lemma recip_gap_of_strictAnti {m t : ℕ} (ht : t + 1 < m) {r : Fin m → ℕ}
    (hpos : ∀ s, 1 ≤ r s) (hanti : StrictAnti r) :
    1 / (r ⟨0, Nat.zero_lt_of_lt ht⟩ : ℝ) ^ 2 ≤
      1 / (r ⟨t + 1, ht⟩ : ℝ) - 1 / (r ⟨t, Nat.lt_of_succ_lt ht⟩ : ℝ) := by
  let s₀ : Fin m := ⟨0, Nat.zero_lt_of_lt ht⟩
  let s₁ : Fin m := ⟨t, Nat.lt_of_succ_lt ht⟩; let s₂ : Fin m := ⟨t + 1, ht⟩
  have h1 : (r s₂ : ℝ) + 1 ≤ r s₁ := by exact_mod_cast hanti (show s₁ < s₂ from Nat.lt_succ_self t)
  have h2 : (r s₁ : ℝ) ≤ r s₀ := by exact_mod_cast hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h3 : (r s₂ : ℝ) ≤ r s₀ := by exact_mod_cast hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hp1 : (0 : ℝ) < r s₁ := by exact_mod_cast hpos s₁
  have hp2 : (0 : ℝ) < r s₂ := by exact_mod_cast hpos s₂
  have hp0 : (0 : ℝ) < r s₀ := by exact_mod_cast hpos s₀
  rw [show 1 / (r s₂ : ℝ) - 1 / (r s₁ : ℝ) = ((r s₁ : ℝ) - r s₂) / ((r s₂ : ℝ) * r s₁) by
    field_simp [hp1.ne', hp2.ne']]
  exact div_le_div₀ (by linarith) (by linarith) (mul_pos hp2 hp1)
    (by rw [sq]; exact mul_le_mul h3 h2 hp1.le hp0.le)
/-- Sub-`√(log n)` largest clique `r_0 = o(√(log n))` implies a uniform `δ' / log n`
reciprocal-size gap (`non-sparse_iz.tex:331`). -/
theorem disjointCliques_recip_gap_of_sub_sqrt_log {m : ℕ → ℕ} {r : ∀ n, Fin (m n) → ℕ}
    (hpos : ∀ᶠ n in Filter.atTop, ∀ s, 1 ≤ r n s)
    (hanti : ∀ᶠ n in Filter.atTop, StrictAnti (r n))
    (ho : Filter.Tendsto
      (fun n ↦ (if h : 0 < m n then (r n ⟨0, h⟩ : ℝ) else 0) / Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop (nhds 0)) :
    ∀ δ' > 0, ∀ᶠ n in Filter.atTop, ∀ (t : ℕ) (ht : t + 1 < m n),
      δ' / Real.log (n : ℝ) ≤
        1 / (r n ⟨t + 1, ht⟩ : ℝ) - 1 / (r n ⟨t, Nat.lt_of_succ_lt ht⟩ : ℝ) := by
  intro δ' hδ'
  have hsq : Filter.Tendsto (fun n ↦ ((if h : 0 < m n then (r n ⟨0, h⟩ : ℝ) else 0) /
      Real.sqrt (Real.log (n : ℝ))) ^ 2) Filter.atTop (nhds 0) := by simpa using ho.pow 2
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hpos, hanti,
    hsq.eventually_le_const (inv_pos.mpr hδ')] with n hn hposn hantin hle t ht
  have hm0 := Nat.zero_lt_of_lt ht; have hlog := log_nat_pos hn
  have hr0_pos : (0 : ℝ) < r n ⟨0, hm0⟩ := by exact_mod_cast hposn ⟨0, hm0⟩
  have hle' : (r n ⟨0, hm0⟩ : ℝ) ^ 2 / Real.log (n : ℝ) ≤ δ'⁻¹ := by
    simpa [hm0, div_pow, Real.sq_sqrt hlog.le] using hle
  have hinv : δ' / Real.log (n : ℝ) ≤ 1 / (r n ⟨0, hm0⟩ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hlog (sq_pos_of_pos hr0_pos), one_mul]
    calc δ' * (r n ⟨0, hm0⟩ : ℝ) ^ 2 ≤ δ' * (δ'⁻¹ * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog).mp hle') hδ'.le
      _ = Real.log (n : ℝ) := by field_simp [hδ'.ne']
  exact hinv.trans (recip_gap_of_strictAnti ht hposn hantin)
end PlateausAndGaps

/-! ### 4. Logarithmic Fixed-`m` Regime and Planted-Clique AoN -/
section FixedMLogarithmic

/-- Limiting threshold `e^{-2 / C_{t-1}}` (`1` at `0`, `exp(-2 / C_{t-1})` for `1 ≤ t ≤ m`,
`0` for `t > m`). -/
noncomputable def fixedMCliquesThresh (m : ℕ) (C : Fin m → ℝ) (t : ℕ) : ℝ :=
  if h0 : t = 0 then 1
  else if ht : t ≤ m then Real.exp (-(2 : ℝ) / C ⟨t - 1, by omega⟩) else 0
lemma fixedMCliquesThresh_def (m : ℕ) (C : Fin m → ℝ) (t : ℕ) :
    fixedMCliquesThresh m C t = if h0 : t = 0 then 1 else if ht : t ≤ m then
      Real.exp (-(2 : ℝ) / C ⟨t - 1, by omega⟩) else 0 := by unfold fixedMCliquesThresh; rfl
@[simp] lemma fixedMCliquesThresh_zero (m : ℕ) (C : Fin m → ℝ) :
    fixedMCliquesThresh m C 0 = 1 := by simp [fixedMCliquesThresh_def]
@[simp] lemma fixedMCliquesThresh_succ (m : ℕ) (C : Fin m → ℝ) {t : ℕ} (ht : t < m) :
    fixedMCliquesThresh m C (t + 1) = Real.exp (-(2 : ℝ) / C ⟨t, ht⟩) := by
  simp [fixedMCliquesThresh_def, Nat.succ_le_of_lt ht]
@[simp] lemma fixedMCliquesThresh_of_gt (m : ℕ) (C : Fin m → ℝ) {t : ℕ} (ht : m < t) :
    fixedMCliquesThresh m C t = 0 := by
  simp [fixedMCliquesThresh_def, show t ≠ 0 by omega, show ¬t ≤ m by omega]
private lemma eventually_two_le_of_tendsto_div_log {m : ℕ} {C : Fin m → ℝ}
    (hCpos : ∀ s, 0 < C s) {r : ℕ → Fin m → ℕ}
    (hr : ∀ s, Filter.Tendsto (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ)) Filter.atTop
      (nhds (C s))) : ∀ᶠ n in Filter.atTop, ∀ s : Fin m, 2 ≤ r n s :=
  Filter.eventually_all.mpr fun s ↦ ((Filter.Tendsto.pos_mul_atTop (hCpos s) (hr s)
    tendsto_log_nat).congr' (by filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
                                field_simp [(log_nat_pos hn).ne'])).eventually_ge_atTop 2 |>.mono
    fun _ hn ↦ by exact_mod_cast hn
private lemma tendsto_choose_two_div_log_sq {m : ℕ} {C : Fin m → ℝ} (hCpos : ∀ s, 0 < C s)
    {r : ℕ → Fin m → ℕ} (hr : ∀ s, Filter.Tendsto (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds (C s))) (S : Finset (Fin m)) :
    Filter.Tendsto (fun n ↦ (∑ s ∈ S, ((r n s).choose 2 : ℝ)) / (Real.log (n : ℝ)) ^ 2)
      Filter.atTop (nhds ((∑ s ∈ S, (C s) ^ 2) / 2)) := by
  have hsum : Filter.Tendsto
      (fun n ↦ ∑ s ∈ S, ((r n s).choose 2 : ℝ) / (Real.log (n : ℝ)) ^ 2)
      Filter.atTop (nhds (∑ s ∈ S, C s * ((C s - 0) / 2))) :=
    tendsto_finsetSum S fun s _ ↦ ((hr s).mul (((hr s).sub ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop tendsto_log_nat)).div_const 2)).congr' (by
        filter_upwards [eventually_two_le_of_tendsto_div_log hCpos hr,
          Filter.eventually_ge_atTop (2 : ℕ)] with n hr2n hn
        rw [cast_choose_two_eq (by have := hr2n s; omega)]; field_simp [(log_nat_pos hn).ne'])
  rw [show (∑ s ∈ S, C s * ((C s - 0) / 2)) = (∑ s ∈ S, (C s) ^ 2) / 2 by
    simp [Finset.sum_div, sq, mul_div_assoc]] at hsum
  exact hsum.congr fun _ ↦ (Finset.sum_div S _ _).symm
private lemma tendsto_edgeSet_div_log_sq {m : ℕ} {C : Fin m → ℝ} (hCpos : ∀ s, 0 < C s)
    {r : ℕ → Fin m → ℕ} (hr : ∀ s, Filter.Tendsto (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds (C s))) (hsum : ∀ n, ∑ s, r n s ≤ n) :
    Filter.Tendsto (fun n ↦ ((disjointCliquesGraph n m (r n) (hsum n)).edgeSet.ncard : ℝ) /
      (Real.log (n : ℝ)) ^ 2) Filter.atTop (nhds ((∑ s : Fin m, (C s) ^ 2) / 2)) :=
  (tendsto_choose_two_div_log_sq hCpos hr Finset.univ).congr fun n ↦ by
    rw [disjointCliquesGraph_edgeSet_ncard (hsum n), Nat.cast_sum]
/-- A fixed-`m` union of `m ≥ 1` cliques of sizes `r_{n,s} ~ C_s log n` (`C_s > 0`) is weakly
dense (`non-sparse_iz.tex:348`). -/
theorem disjointCliques_fixedM_isWeaklyDense {m : ℕ} (hm : 1 ≤ m) {C : Fin m → ℝ}
    (hCpos : ∀ s, 0 < C s) {r : ℕ → Fin m → ℕ} (hr : ∀ s, Filter.Tendsto
      (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds (C s)))
    (hsum : ∀ n, ∑ s, r n s ≤ n) :
    IsWeaklyDense (fun n ↦ disjointCliquesGraph n m (r n) (hsum n)) := by
  rw [isWeaklyDense_def]; let H := fun n ↦ disjointCliquesGraph n m (r n) (hsum n)
  let B : ℝ := (∑ s : Fin m, C s) + 1
  have hCsum_pos := Finset.sum_pos (fun s _ ↦ hCpos s) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hCsq_pos := half_pos (Finset.sum_pos (fun s _ ↦ sq_pos_of_pos (hCpos s))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  have hv_lim : Filter.Tendsto (fun n ↦ ((H n).support.ncard : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds (∑ s, C s)) := (tendsto_finsetSum Finset.univ fun s _ ↦ hr s).congr' (by
    filter_upwards [eventually_two_le_of_tendsto_div_log hCpos hr] with n hr2n
    change _ = ((disjointCliquesGraph n m (r n) (hsum n)).support.ncard : ℝ) / Real.log (n : ℝ)
    rw [disjointCliquesGraph_support_ncard (hsum n) hr2n, Nat.cast_sum, Finset.sum_div])
  have hsqrt_top := tendsto_sqrt_log_nat.atTop_div_const
    (mul_pos two_pos (Real.sqrt_pos.mpr hB_pos))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.Tendsto.pos_mul_atTop
    (div_pos hCsq_pos hCsum_pos)
    ((tendsto_edgeSet_div_log_sq hCpos hr hsum).div hv_lim hCsum_pos.ne') hsqrt_top)
  filter_upwards [eventually_two_le_of_tendsto_div_log hCpos hr,
    Filter.eventually_ge_atTop (2 : ℕ), hv_lim.eventually_lt_const (show (∑ s, C s) < B by
      dsimp [B]; linarith)] with n hr2n hn hvB
  have hsupp_ge2 : 2 ≤ (H n).support.ncard := by
    change 2 ≤ (disjointCliquesGraph n m (r n) (hsum n)).support.ncard
    rw [disjointCliquesGraph_support_ncard (hsum n) hr2n]; exact (hr2n ⟨0, hm⟩).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have hsupp_pos : (0 : ℝ) < (H n).support.ncard := by exact_mod_cast (by omega : 0 < _)
  have hlog_n := log_nat_pos hn
  have hlog_v : 0 < Real.log ((H n).support.ncard : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (H n).support.ncard) : (1 : ℝ) < _)
  have hlog_v_le : Real.log ((H n).support.ncard : ℝ) ≤
      2 * Real.sqrt B * Real.sqrt (Real.log (n : ℝ)) := by
    have h2 := Real.sqrt_le_sqrt ((div_le_iff₀ hlog_n).mp hvB.le)
    rw [Real.sqrt_mul hB_pos.le] at h2; linarith [log_le_two_mul_sqrt hsupp_pos]
  calc (((fun n ↦ ((H n).edgeSet.ncard : ℝ) / (Real.log (n : ℝ)) ^ 2) /
          fun n ↦ ((H n).support.ncard : ℝ) / Real.log (n : ℝ)) n *
        (Real.sqrt (Real.log (n : ℝ)) / (2 * Real.sqrt B)))
      = ((H n).edgeSet.ncard : ℝ) /
          (((H n).support.ncard : ℝ) * (2 * Real.sqrt B * Real.sqrt (Real.log (n : ℝ)))) := by
        dsimp only [Pi.div_apply]
        field_simp [hsupp_pos.ne', hlog_n.ne', (Real.sqrt_pos.mpr hlog_n).ne',
          (Real.sqrt_pos.mpr hB_pos).ne']; nlinarith [Real.sq_sqrt hlog_n.le]
    _ ≤ ((H n).edgeSet.ncard : ℝ) /
          (((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (mul_pos hsupp_pos hlog_v) (mul_le_mul_of_nonneg_left hlog_v_le hsupp_pos.le)
/-- Threshold convergence `p_t → exp(-2 / C_t)` in the `r_{n,s} ~ C_s log n` regime
(`non-sparse_iz.tex:348`). -/
theorem disjointCliquesThresh_fixedM_tendsto {m : ℕ} {C : Fin m → ℝ}
    (hCpos : ∀ s, 0 < C s) {r : ℕ → Fin m → ℕ} (hr : ∀ s, Filter.Tendsto
      (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds (C s))) {t : ℕ} (ht : t < m) :
    Filter.Tendsto (fun n ↦ disjointCliquesThresh n m (r n) (t + 1)) Filter.atTop
      (nhds (Real.exp (-2 / C ⟨t, ht⟩))) := by
  have hden : Filter.Tendsto (fun n ↦ (r n ⟨t, ht⟩ : ℝ) / Real.log (n : ℝ) - 1 / Real.log (n : ℝ))
      Filter.atTop (nhds (C ⟨t, ht⟩)) := by
    simpa only [sub_zero] using (hr ⟨t, ht⟩).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat)
  refine ((Real.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := (-2 : ℝ))).div hden (hCpos ⟨t, ht⟩).ne')).congr' ?_
  filter_upwards [eventually_two_le_of_tendsto_div_log hCpos hr,
    Filter.eventually_ge_atTop (2 : ℕ)] with n hr2n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1_ne : (r n ⟨t, ht⟩ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r n ⟨t, ht⟩ := by exact_mod_cast hr2n ⟨t, ht⟩
    linarith
  rw [disjointCliquesThresh_succ n m (r n) ht, Real.rpow_def_of_pos hn_pos]
  dsimp only [Function.comp_apply, Pi.div_apply]; congr 1
  field_simp [(log_nat_pos hn).ne', hm1_ne]
/-- Fixed-`m` logarithmic MMSE asymptotics (`non-sparse_iz.tex:348-349`): for `r_{n,s} ~ C_s log n`
(`C` strictly decreasing) and `(1+δ) e^{-2/C_t} ≤ p_n ≤ (1-δ) e^{-2/C_{t-1}}`,
`MMSE_n(p_n) → 1 - ∑_{s < t} C_s^2 / ∑_s C_s^2`. -/
theorem disjointCliques_fixedM_asymptotics {m : ℕ} (hm : 1 ≤ m) {C : Fin m → ℝ}
    (hCpos : ∀ s, 0 < C s) (hCanti : StrictAnti C) {r : ℕ → Fin m → ℕ}
    (hr : ∀ s, Filter.Tendsto (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ)) Filter.atTop
      (nhds (C s))) (hsum : ∀ n, ∑ s, r n s ≤ n) {t : ℕ} (ht : t ≤ m)
    {p : ℕ → unitInterval} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ᶠ n in Filter.atTop,
      (1 + δ) * fixedMCliquesThresh m C (t + 1) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (1 - δ) * fixedMCliquesThresh m C t) :
    Filter.Tendsto
      (fun n ↦ plantedSubgraphMMSE n (disjointCliquesGraph n m (r n) (hsum n)) (p n))
      Filter.atTop (nhds (1 - (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t), (C s) ^ 2) /
        (∑ s : Fin m, (C s) ^ 2))) := by
  have hanti_r : ∀ᶠ n in Filter.atTop, StrictAnti (r n) :=
    Filter.eventually_all.mpr fun s₁ ↦ Filter.eventually_all.mpr fun s₂ ↦
      if hlt : s₁ < s₂ then by
        filter_upwards [(hr s₂).eventually_lt (hr s₁) (hCanti hlt),
          Filter.eventually_ge_atTop (2 : ℕ)] with n hln hn _
        exact_mod_cast (div_lt_div_iff_of_pos_right (log_nat_pos hn)).mp hln
      else Filter.Eventually.of_forall fun _ h ↦ absurd h hlt
  have hthresh_lim : ∀ k : ℕ, Filter.Tendsto (fun n ↦ disjointCliquesThresh n m (r n) k)
      Filter.atTop (nhds (fixedMCliquesThresh m C k)) := fun k ↦ by
    rcases k with _ | k
    · simp
    · by_cases hk : k < m
      · rw [fixedMCliquesThresh_succ m C hk]
        exact disjointCliquesThresh_fixedM_tendsto hCpos hr hk
      · rw [fixedMCliquesThresh_of_gt m C (by omega)]
        exact tendsto_const_nhds.congr
          fun n ↦ (disjointCliquesThresh_of_gt n m (r n) (by omega)).symm
  let δ' : ℝ := min (δ / 2) (1 / 2); have hδ' : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hlo : ∀ᶠ n in Filter.atTop, (1 + δ') * disjointCliquesThresh n m (r n) (t + 1) ≤ p n := by
    by_cases htm : t < m
    · have hbd := ((hthresh_lim (t + 1)).const_mul (1 + δ')).eventually_le_const
        (show (1 + δ') * fixedMCliquesThresh m C (t + 1) <
            (1 + δ) * fixedMCliquesThresh m C (t + 1) from
          mul_lt_mul_of_pos_right (by linarith [min_le_left (δ / 2) (1 / 2)])
            (by rw [fixedMCliquesThresh_succ m C htm]; exact Real.exp_pos _))
      filter_upwards [hp, hbd] with n hpn hn; exact hn.trans hpn.1
    · exact Filter.Eventually.of_forall fun n ↦ by
        rw [disjointCliquesThresh_of_gt n m (r n) (by omega), mul_zero]; exact (p n).2.1
  have hhi : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - δ') * disjointCliquesThresh n m (r n) t := by
    by_cases ht0 : t = 0
    · subst ht0; filter_upwards [hp] with n hpn
      rw [fixedMCliquesThresh_zero] at hpn; rw [disjointCliquesThresh_zero]
      exact hpn.2.trans (by linarith [min_le_left (δ / 2) (1 / 2)])
    · have hfp : 0 < fixedMCliquesThresh m C t := by
        rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0), fixedMCliquesThresh_succ m C (by omega)]
        exact Real.exp_pos _
      by_cases hδ1 : 1 ≤ δ
      · filter_upwards [hp] with n hpn
        exact (hpn.2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hfp.le)).trans
          (mul_nonneg (by linarith [min_le_right (δ / 2) (1 / 2)])
            (disjointCliquesThresh_nonneg _ _ _ _))
      · have hbd := ((hthresh_lim t).const_mul (1 - δ')).eventually_const_le
          (show (1 - δ) * fixedMCliquesThresh m C t < (1 - δ') * fixedMCliquesThresh m C t from
            mul_lt_mul_of_pos_right (by linarith [min_le_left (δ / 2) (1 / 2)]) hfp)
        filter_upwards [hp, hbd] with n hpn hn; exact hpn.2.trans hn
  have hplat := disjointCliques_mmse_plateau hsum (Filter.Eventually.of_forall fun _ ↦ hm)
    (eventually_two_le_of_tendsto_div_log hCpos hr) hanti_r
    (disjointCliques_fixedM_isWeaklyDense hm hCpos hr hsum)
    (Filter.Eventually.of_forall fun _ ↦ ht) hδ' (hlo.and hhi)
  have hden_pos := half_pos (Finset.sum_pos (fun s _ ↦ sq_pos_of_pos (hCpos s))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  have hq_lim : Filter.Tendsto (fun n ↦ cliqueEdgeFrac (r n) (hsum n) t) Filter.atTop
      (nhds ((∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ s.1 < t), (C s) ^ 2) /
        (∑ s : Fin m, (C s) ^ 2))) := by
    have hdiv := (tendsto_choose_two_div_log_sq hCpos hr
      (Finset.univ.filter (fun s : Fin m ↦ s.1 < t))).div
      (tendsto_edgeSet_div_log_sq hCpos hr hsum) hden_pos.ne'
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at hdiv
    refine hdiv.congr' ?_; filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    rw [cliqueEdgeFrac_def]; dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (log_nat_pos hn).ne') _ _
  have hres := hplat.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim)
  rw [zero_add] at hres
  exact hres.congr fun n ↦ by rw [cliqueEdgeFrac_def]; exact sub_add_cancel _ _
/-- Planted-clique All-or-Nothing at `p = 1 / 2` for `k_n ~ 2 log₂ n` (`non-sparse_iz.tex:351`):
`MMSE_n(p_n) → 0` for `p_n ≤ (1 - δ) / 2` and `MMSE_n(p_n) → 1` for `p_n ≥ (1 + δ) / 2`. -/
theorem disjointCliques_plantedClique_aon {k : ℕ → ℕ} (hk_le : ∀ n, k n ≤ n)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 2)) :
    let r : ℕ → Fin 1 → ℕ := fun n _ ↦ k n
    have hsum : ∀ n, ∑ s, r n s ≤ n := fun n ↦ by simpa [r] using hk_le n
    let H : (n : ℕ) → SimpleGraph (Fin n) := fun n ↦ disjointCliquesGraph n 1 (r n) (hsum n)
    IsWeaklyDense H ∧
    (∀ {p : ℕ → unitInterval} {δ : ℝ}, 0 < δ →
      (∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ (1 - δ) * (1 / 2)) →
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 0)) ∧
    (∀ {p : ℕ → unitInterval} {δ : ℝ}, 0 < δ →
      (∀ᶠ n in Filter.atTop, (1 + δ) * (1 / 2) ≤ (p n : ℝ)) →
      Filter.Tendsto (fun n ↦ plantedSubgraphMMSE n (H n) (p n)) Filter.atTop (nhds 1)) := by
  intro r hsum H; let C : Fin 1 → ℝ := fun _ ↦ 2 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCpos : ∀ s, 0 < C s := fun _ ↦ div_pos two_pos hlog2
  have hCanti : StrictAnti C := fun a b h ↦ absurd h (Subsingleton.elim a b ▸ lt_irrefl _)
  have hr : ∀ s : Fin 1,
      Filter.Tendsto (fun n ↦ (r n s : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds (C s)) :=
    fun _ ↦ (hk.div_const (Real.log 2)).congr' (by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
      dsimp only [r]; rw [← Real.log_div_log]; field_simp [(log_nat_pos hn).ne', hlog2.ne'])
  have hH := disjointCliques_fixedM_isWeaklyDense le_rfl hCpos hr hsum
  have hexp_half : Real.exp (-(2 : ℝ) / C 0) = 1 / 2 := by
    dsimp [C]; rw [show -(2 : ℝ) / (2 / Real.log 2) = -Real.log 2 by field_simp [hlog2.ne'],
      Real.exp_neg, Real.exp_log two_pos, one_div]
  refine ⟨hH, ?_, ?_⟩
  · intro p δ hδ hp
    simpa [H, filter_lt_eq_univ le_rfl, div_self (sq_pos_of_pos (hCpos 0)).ne'] using
      disjointCliques_fixedM_asymptotics le_rfl hCpos hCanti hr hsum (t := 1) le_rfl hδ
        (hp.mono fun n hn ↦ ⟨by
          rw [fixedMCliquesThresh_of_gt 1 C (by omega), mul_zero]; exact (p n).2.1,
          by simpa [hexp_half] using hn⟩)
  · intro p δ hδ hp
    have hphi_lim : Filter.Tendsto (fun n ↦ phiThresh n (H n) 0) Filter.atTop (nhds (1 / 2)) := by
      refine (hexp_half ▸ disjointCliquesThresh_fixedM_tendsto hCpos hr Nat.zero_lt_one).congr' ?_
      filter_upwards [eventually_two_le_of_tendsto_div_log hCpos hr] with n hr2n
      simpa [cliqueEdgeFrac_def] using (phiThresh_disjointCliquesGraph_point (hsum n) hr2n
        (fun a b h ↦ absurd h (Subsingleton.elim a b ▸ lt_irrefl _)) Nat.zero_lt_one).symm
    have hbd := ((hphi_lim.const_mul (1 + δ / 2)).eventually_le_const
      (by linarith : (1 + δ / 2) * (1 / 2) < (1 + δ) * (1 / 2)))
    refine rem_MMSE_above_zero hH (half_pos hδ) ?_
    filter_upwards [hp, hbd] with n hpn hn; exact hn.trans hpn
end FixedMLogarithmic

/-! ### 5. Confirmed Boundary Erratum on `r_m = 1` (`non-sparse_iz.tex:331, 334`) -/
section BoundaryErratum
/-- Confirmed Erratum #5 (`non-sparse_iz.tex:331, 334`): allowing `r_m = 1` on `![3, 1]` yields an
edgeless `K_1` component, so `onionLength = 1 ≠ 2` and `φ_q = 1 / 4` instead of `n^{-2/(1-1)}`. -/
theorem erratum_disjointCliques_r_eq_one :
    let r : Fin 2 → ℕ := ![3, 1]
    ∀ hsum : ∑ s, r s ≤ 4,
      (∀ s, 1 ≤ r s) ∧ StrictAnti r ∧
      onionLength (disjointCliquesGraph 4 2 r hsum) = 1 ∧
      onionLength (disjointCliquesGraph 4 2 r hsum) ≠ 2 ∧
      ∀ q ∈ Set.Ico (0 : ℝ) 1, phiThresh 4 (disjointCliquesGraph 4 2 r hsum) q = 1 / 4 := by
  intro r hsum; have hr1 : ∀ s, 1 ≤ r s := by intro s; fin_cases s <;> decide
  have hanti : StrictAnti r := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [r]
  let r' : Fin 1 → ℕ := fun _ ↦ 3; have hsum' : ∑ s, r' s ≤ 4 := by decide
  have hgraph_eq : disjointCliquesGraph 4 2 r hsum = disjointCliquesGraph 4 1 r' hsum' := by
    ext u v; rw [disjointCliquesGraph_adj, disjointCliquesGraph_adj]
    refine ⟨fun ⟨hne, s, hu1, hu2, hv1, hv2⟩ ↦ ?_, fun ⟨hne, s, hu1, hu2, hv1, hv2⟩ ↦ ?_⟩
    · fin_cases s; · exact ⟨hne, 0, hu1, hu2, hv1, hv2⟩
      · have hst : blockStart r 1 = 3 := by rw [blockStart_def]; decide
        have hr1_eq : r 1 = 1 := rfl
        change blockStart r 1 ≤ u.1 at hu1; change u.1 < blockStart r 1 + r 1 at hu2
        change blockStart r 1 ≤ v.1 at hv1; change v.1 < blockStart r 1 + r 1 at hv2
        exact absurd (Fin.ext (by omega)) hne
    · fin_cases s; exact ⟨hne, 0, hu1, hu2, hv1, hv2⟩
  have hhr2' : ∀ s, 2 ≤ r' s := fun _ ↦ by decide
  have hanti' : StrictAnti r' := fun a b h ↦ absurd h (Subsingleton.elim a b ▸ lt_irrefl _)
  have honion := (disjointCliquesGraph_onion hsum' hhr2' hanti').1
  refine ⟨hr1, hanti, hgraph_eq ▸ honion, by rw [hgraph_eq, honion]; decide, fun q hq ↦ ?_⟩
  rw [hgraph_eq, phiThresh_disjointCliquesGraph hsum' hhr2' hanti' (t := 0) Nat.zero_lt_one (by
    rw [filter_lt_eq_univ le_rfl, disjointCliquesGraph_edgeSet_ncard]; simpa [r'] using hq)]
  norm_num [r']
end BoundaryErratum
end Papers.arxiv_2503_15723
