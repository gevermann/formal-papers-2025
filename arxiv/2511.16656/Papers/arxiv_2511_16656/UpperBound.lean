module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.MulticolorSizeRamsey
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Krivelevich's Multicolour Path Size-Ramsey Upper Bound

This module proves Krivelevich's `O(r^2 (log r) k)` upper bound on the `r`-colour size Ramsey
number of the path graph `pathGraph k` for `r ≥ 2` and `k ≥ 100 log r`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2511_16656.exists_pathGraph_of_expansion`: DFS path-finding lemma from vertex
  expansion on small subsets.
* `Papers.arxiv_2511_16656.exists_induce_min_degree`: minimum-degree peeling lemma.
* `Papers.arxiv_2511_16656.exists_sparse_dense_graph`: existence of a finite `G(n, p)` graph
  with controlled total edge count and small-set sparsity.
* `Papers.arxiv_2511_16656.sizeRamseyNumber_pathGraph_upper`: explicit upper bound
  `sizeRamseyNumber (fun _ : Fin r ↦ pathGraph k) ≤ C * r^2 * log r * k`.
-/

namespace Papers.arxiv_2511_16656

public section

open SimpleGraph

/-! ### 1. DFS Path Finder from Vertex Expansion -/

private def DfsInv {V : Type*} [Fintype V] [DecidableEq V] (H' : SimpleGraph V)
    (S U : Finset V) (stack : List V) : Prop :=
  Disjoint S stack.toFinset ∧ Disjoint S U ∧ Disjoint stack.toFinset U ∧
    S ∪ stack.toFinset ∪ U = Finset.univ ∧
    stack.Nodup ∧ stack.IsChain H'.Adj ∧
    ∀ s ∈ S, ∀ u ∈ U, ¬ H'.Adj s u

private lemma dfs_reach_card {V : Type*} [Fintype V] [DecidableEq V]
    (H' : SimpleGraph V) (m : ℕ) :
    ∀ n : ℕ, ∀ S U : Finset V, ∀ stack : List V,
      2 * U.card + stack.length = n → DfsInv H' S U stack → S.card ≤ m →
      (∃ S' U' stack', DfsInv H' S' U' stack' ∧ S'.card = m) ∨ Fintype.card V < m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S U stack hn hinv hSm
    rcases eq_or_lt_of_le hSm with hEq | hSlt
    · exact Or.inl ⟨S, U, stack, hinv, hEq⟩
    · rcases stack with _ | ⟨v, rest⟩
      · rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · have hS_univ : S = Finset.univ := by simpa using hinv.2.2.2.1
          right; simpa [hS_univ] using hSlt
        · have hmeas : 2 * (U.erase u).card + ([u] : List V).length < n := by
            have := Finset.card_erase_add_one hu; simp only [List.length_singleton]; omega
          have huniv : S ∪ ([u] : List V).toFinset ∪ U.erase u = Finset.univ := by
            have h1 : ([u] : List V).toFinset ∪ U.erase u = U := by
              simpa [List.toFinset_cons, List.toFinset_nil] using Finset.insert_erase hu
            rw [Finset.union_assoc, h1]; simpa using hinv.2.2.2.1
          refine ih _ hmeas S (U.erase u) [u] rfl ⟨?_, ?_, ?_, huniv, List.nodup_singleton u,
              List.isChain_singleton _, fun s hs x hx ↦
                hinv.2.2.2.2.2.2 s hs x (Finset.mem_of_mem_erase hx)⟩ hSm
          · simpa using Finset.disjoint_right.mp hinv.2.1 hu
          · exact hinv.2.1.mono_right (Finset.erase_subset u U)
          · simp
      · by_cases hex : ∃ u ∈ U, H'.Adj v u
        · obtain ⟨u, hu, hadj⟩ := hex
          have hmeas : 2 * (U.erase u).card + (u :: v :: rest).length < n := by
            have := Finset.card_erase_add_one hu; simp only [List.length_cons] at hn ⊢; omega
          have hul : u ∉ v :: rest := by simpa using Finset.disjoint_right.mp hinv.2.2.1 hu
          have huniv : S ∪ (u :: v :: rest).toFinset ∪ U.erase u = Finset.univ := by
            ext x; have h0 := Finset.eq_univ_iff_forall.mp hinv.2.2.2.1 x
            simp only [Finset.mem_union, Finset.mem_univ, List.toFinset_cons,
              Finset.mem_insert, Finset.mem_erase, iff_true] at h0 ⊢
            by_cases hxu : x = u <;> [exact Or.inl (Or.inr (Or.inl hxu)); tauto]
          refine ih _ hmeas S (U.erase u) (u :: v :: rest) rfl ⟨?_, ?_, ?_, huniv,
              List.nodup_cons.mpr ⟨hul, hinv.2.2.2.2.1⟩,
              List.isChain_cons_cons.mpr ⟨hadj.symm, hinv.2.2.2.2.2.1⟩,
              fun s hs x hx ↦ hinv.2.2.2.2.2.2 s hs x (Finset.mem_of_mem_erase hx)⟩ hSm
          · rw [List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨Finset.disjoint_right.mp hinv.2.1 hu, hinv.1⟩
          · exact hinv.2.1.mono_right (Finset.erase_subset u U)
          · rw [List.toFinset_cons, Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase u U, hinv.2.2.1.mono_right (Finset.erase_subset u U)⟩
        · push Not at hex
          have hmeas : 2 * U.card + rest.length < n := by simp only [List.length_cons] at hn; omega
          have hv_mem : v ∈ (v :: rest).toFinset := by simp
          have hvS : v ∉ S := Finset.disjoint_right.mp hinv.1 hv_mem
          have hv_nodup : v ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hinv.2.2.2.2.1
          have huniv : insert v S ∪ rest.toFinset ∪ U = Finset.univ := by
            have h0 := hinv.2.2.2.1; rw [List.toFinset_cons] at h0
            simpa [Finset.insert_union, Finset.union_insert] using h0
          have hinv' : DfsInv H' (insert v S) U rest := by
            refine ⟨?_, ?_, ?_, huniv, hv_nodup.2, hinv.2.2.2.2.2.1.tail, fun s hs u hu ↦ ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨by simpa using hv_nodup.1, hinv.1.mono_right (fun x hx ↦ by simp [hx])⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.disjoint_left.mp hinv.2.2.1 hv_mem, hinv.2.1⟩
            · exact hinv.2.2.1.mono_left (fun x hx ↦ by simp [hx])
            · rcases Finset.mem_insert.mp hs with rfl | hsS
              · exact hex u hu
              · exact hinv.2.2.2.2.2.2 s hsS u hu
          have hScard : (insert v S).card ≤ m := by rw [Finset.card_insert_of_notMem hvS]; omega
          exact ih _ hmeas (insert v S) U rest rfl hinv' hScard

/-- Any finite nonempty graph `H'` in which every nonempty subset `U` of size at most
`(k + 1) / 2` has external neighborhood at least `2 * U.card` contains `pathGraph k`. -/
theorem exists_pathGraph_of_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (H' : SimpleGraph V) [DecidableRel H'.Adj] {k : ℕ} (hk : 1 ≤ k) (hne : Nonempty V)
    (hexp : ∀ U : Finset V, U.Nonempty → U.card ≤ (k + 1) / 2 →
      2 * U.card ≤ ((U.biUnion fun v ↦ H'.neighborFinset v) \ U).card) :
    IsContained (pathGraph k) H' := by
  let m : ℕ := (k + 1) / 2
  have hinit : DfsInv H' ∅ Finset.univ [] :=
    ⟨by simp, by simp, by simp, by simp, List.nodup_nil, List.IsChain.nil, fun _ h ↦ by simp at h⟩
  rcases dfs_reach_card H' m (2 * Fintype.card V) ∅ Finset.univ [] (by simp) hinit
      (by simp) with ⟨S, U, stack, hinv, hScard⟩ | hlt
  · have hSne : S.Nonempty := Finset.card_pos.mp (by simp only [m] at hScard; omega)
    have hexpS := hexp S hSne hScard.le
    have hsub : (S.biUnion fun v ↦ H'.neighborFinset v) \ S ⊆ stack.toFinset := fun x hx ↦ by
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hx; rcases hx with ⟨⟨s, hs, hxs⟩, hxS⟩
      rw [SimpleGraph.mem_neighborFinset] at hxs
      have hxU : x ∉ U := fun hxU ↦ hinv.2.2.2.2.2.2 s hs x hxU hxs
      have hmem : x ∈ S ∪ stack.toFinset ∪ U := by simp [hinv.2.2.2.1]
      simp only [Finset.mem_union] at hmem; tauto
    have hlen : k ≤ stack.length := by
      have := Finset.card_le_card hsub; have := List.toFinset_card_le stack; omega
    have hchain := List.isChain_iff_getElem.mp hinv.2.2.2.2.2.1
    refine ⟨⟨⟨fun i : Fin k ↦ stack[i.val]'(lt_of_lt_of_le i.isLt hlen), ?_⟩, ?_⟩⟩
    · intro a b hab; rw [SimpleGraph.pathGraph_adj] at hab
      rcases hab with hab | hba
      · simpa [hab] using hchain a.val (lt_of_lt_of_le (hab ▸ b.isLt) hlen)
      · exact (by simpa [hba] using hchain b.val (lt_of_lt_of_le (hba ▸ a.isLt) hlen) :
          H'.Adj stack[b.val] stack[a.val]).symm
    · intro i j hij; ext; exact (hinv.2.2.2.2.1.getElem_inj_iff).mp hij
  · exfalso; have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    have hexp_univ := hexp Finset.univ Finset.univ_nonempty (by simpa using hlt.le)
    have hempty : ((Finset.univ : Finset V).biUnion fun v ↦ H'.neighborFinset v) \
        Finset.univ = ∅ := by ext x; simp
    rw [hempty, Finset.card_empty, Finset.card_univ] at hexp_univ; omega

/-! ### 2. Minimum-Degree Peeling -/

private lemma card_edgeFinset_induce_le_add_degree {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    (H.induce (S : Set V)).edgeFinset.card ≤
      (H.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card +
        (H.induce (S : Set V)).degree ⟨v, hv⟩ := by
  let f : Sym2 {x : V // x ∈ S.erase v} ↪ Sym2 {x : V // x ∈ S} :=
    ⟨Sym2.map fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      Sym2.map.injective fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Ekeep := (H.induce ((S.erase v : Finset V) : Set V)).edgeFinset.map f
  let Einc := (H.induce (S : Set V)).incidenceFinset ⟨v, hv⟩
  have hsub : (H.induce (S : Set V)).edgeFinset ⊆ Ekeep ∪ Einc := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      by_cases hxv : x.1 = v
      · have hxeq : x = ⟨v, hv⟩ := Subtype.ext hxv
        apply Finset.mem_union_right; rw [SimpleGraph.mem_incidenceFinset, hxeq]
        exact ⟨by simpa [SimpleGraph.induce_adj, hxeq] using he, Sym2.mem_mk_left _ _⟩
      · by_cases hyv : y.1 = v
        · have hyeq : y = ⟨v, hv⟩ := Subtype.ext hyv
          apply Finset.mem_union_right; rw [SimpleGraph.mem_incidenceFinset, hyeq]
          exact ⟨by simpa [SimpleGraph.induce_adj, hyeq] using he, Sym2.mem_mk_right _ _⟩
        · apply Finset.mem_union_left; rw [Finset.mem_map]
          refine ⟨s(⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩,
            ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩), ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]; exact he
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le Ekeep Einc).trans_eq (by
    rw [Finset.card_map, SimpleGraph.card_incidenceFinset_eq_degree]))

private lemma peel_step {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) :
    ∀ m : ℕ, ∀ S : Finset V, S.card = m →
      S.card * d < (H.induce (S : Set V)).edgeFinset.card →
      ∃ T : Finset V, T.Nonempty ∧ ∀ v : T, d ≤ (H.induce (T : Set V)).degree v := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hm hlt
    by_cases hdeg : ∀ v : S, d ≤ (H.induce (S : Set V)).degree v
    · have hSne : S.Nonempty := by
        by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp; subst hEmp
        have hempty : (H.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.inductionOn with
          | hf x _ => exact fun _ ↦ Finset.notMem_empty x.1 x.2
        rw [hempty, Finset.card_empty] at hlt; simp at hlt
      exact ⟨S, hSne, hdeg⟩
    · push Not at hdeg; obtain ⟨⟨v, hv⟩, hdv⟩ := hdeg
      have hcard_erase : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
      have hedge := card_edgeFinset_induce_le_add_degree H hv
      have hmul : S.card * d = (S.erase v).card * d + d := by
        rw [← hcard_erase, Nat.add_mul, Nat.one_mul]
      exact ih (S.erase v).card (by omega) (S.erase v) rfl (by omega)

/-- Minimum-degree peeling: any finite simple graph `H` with strictly more than
`Fintype.card V * d` edges contains a nonempty induced subgraph of minimum degree at least `d`. -/
theorem exists_induce_min_degree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hd : Fintype.card V * d < H.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v : S, d ≤ (H.induce (S : Set V)).degree v := by
  let e : (H.induce ((Finset.univ : Finset V) : Set V)) ≃g H :=
    ⟨⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have huniv_card : H.edgeFinset.card =
      (H.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact (Fintype.card_congr e.mapEdgeSet).symm
  rw [huniv_card, ← Finset.card_univ] at hd
  exact peel_step H d (Finset.univ : Finset V).card Finset.univ rfl hd

/-! ### 3. Finite `G(n, p)` Existence Theorem -/

private lemma params_bounds {r k : ℕ} (hr : 2 ≤ r) (hk : 100 * Real.log r ≤ (k : ℝ)) :
    (0.69 : ℝ) < Real.log r ∧ 70 ≤ k ∧ 10 ≤ 5000 * r * k := by
  have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hlogr : (0.69 : ℝ) < Real.log r :=
    lt_of_lt_of_le (lt_trans (by norm_num) Real.log_two_gt_d9) (Real.log_le_log (by norm_num) hr2)
  have hk_ge : 70 ≤ k := by
    by_contra hlt; have : (k : ℝ) ≤ 69 := Nat.cast_le.mpr (show k ≤ 69 by omega); linarith
  exact ⟨hlogr, hk_ge, le_trans (by norm_num) (show 5000 * 2 * 70 ≤ 5000 * r * k by gcongr)⟩

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h2 : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h2; linarith

private lemma sq_mul_le_choose_two {n : ℕ} (hn : 10 ≤ n) :
    9 / 20 * (n : ℝ) ^ 2 ≤ (n.choose 2 : ℝ) := by
  have hch_nat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hch_nat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
  have hn_real : (10 : ℝ) ≤ n := Nat.cast_le.mpr hn; nlinarith

private abbrev EdgeIdx (n : ℕ) := ↥((⊤ : SimpleGraph (Fin n)).edgeFinset)
private abbrev Omega (n : ℕ) := EdgeIdx n → Bool

private lemma card_edgeIdx (n : ℕ) : Fintype.card (EdgeIdx n) = n.choose 2 := by
  rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private def weight {n : ℕ} (p : ℝ) (ω : Omega n) : ℝ :=
  ∏ e : EdgeIdx n, if ω e then p else 1 - p

private lemma weight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Omega n) :
    0 ≤ weight p ω := Finset.prod_nonneg fun e _ ↦ by split_ifs <;> linarith

private lemma sum_weight_eq_one {n : ℕ} (p : ℝ) : ∑ ω : Omega n, weight p ω = 1 := by
  simp only [weight]
  rw [← Fintype.prod_sum (fun (_ : EdgeIdx n) (b : Bool) ↦ if b then p else 1 - p)]; simp

private lemma sum_weight_filter_eq_pow {n : ℕ} (p : ℝ) (F : Finset (EdgeIdx n)) :
    ∑ ω : Omega n with (∀ e ∈ F, ω e = true), weight p ω = p ^ F.card := by
  let f : EdgeIdx n → Bool → ℝ :=
    fun e b ↦ if e ∈ F then (if b then p else 0) else (if b then p else 1 - p)
  have hterm : ∀ ω : Omega n,
      (if ∀ e ∈ F, ω e = true then weight p ω else 0) = ∏ e : EdgeIdx n, f e (ω e) := by
    intro ω; by_cases h : ∀ e ∈ F, ω e = true
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      exact Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ F <;> simp [f, he, h]
    · rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]
      push Not at h; obtain ⟨e, he, hne⟩ := h
      have hfalse : ω e = false := by cases hω : ω e <;> simp_all
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, he, hfalse])).symm
  rw [Finset.sum_filter]; simp_rw [hterm]; rw [← Fintype.prod_sum f]
  have hsum : ∀ e : EdgeIdx n, ∑ b : Bool, f e b = if e ∈ F then p else 1 := fun e ↦ by
    by_cases he : e ∈ F <;> simp [f, he]
  simp_rw [hsum]; rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private def randGraph {n : ℕ} (ω : Omega n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, ω ⟨e, he⟩ = true}

private noncomputable def randEdgeCount {n : ℕ} (ω : Omega n) : ℝ :=
  ∑ e : EdgeIdx n, if ω e then (1 : ℝ) else 0

private lemma card_edgeFinset_randGraph_eq_randEdgeCount {n : ℕ} (ω : Omega n)
    [DecidableRel (randGraph ω).Adj] :
    ((randGraph ω).edgeFinset.card : ℝ) = randEdgeCount ω := by
  have heq : (randGraph ω).edgeFinset = (Finset.univ.filter fun e : EdgeIdx n ↦
      ω e = true).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    apply Finset.ext; intro e
    induction e using Sym2.ind with | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, randGraph,
        SimpleGraph.fromEdgeSet_adj, Finset.mem_map]
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      refine ⟨fun ⟨⟨he, hω⟩, _⟩ ↦ ⟨s(u, v), he, hω, rfl⟩, ?_⟩
      rintro ⟨x, hx, hω, hxu⟩; subst hxu
      have hxe : s(u, v) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := hx
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hx
      exact ⟨⟨hxe, hω⟩, hx⟩
  rw [heq, Finset.card_map, Finset.card_filter, randEdgeCount]; push_cast; simp

private lemma sum_weight_mul_randEdgeCount {n : ℕ} (p : ℝ) :
    ∑ ω : Omega n, weight p ω * randEdgeCount ω = (n.choose 2 : ℝ) * p := by
  simp_rw [randEdgeCount, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ e : EdgeIdx n,
      ∑ ω : Omega n, weight p ω * (if ω e then (1 : ℝ) else 0) = p := fun e ↦ by
    have heq : (∑ ω : Omega n, weight p ω * (if ω e then (1 : ℝ) else 0)) =
        ∑ ω : Omega n with (∀ x ∈ ({e} : Finset (EdgeIdx n)), ω x = true), weight p ω := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ω _ ↦ by simp
    rw [heq, sum_weight_filter_eq_pow, Finset.card_singleton, pow_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_edgeIdx, nsmul_eq_mul]

private lemma sum_weight_mul_randEdgeCount_sq {n : ℕ} (p : ℝ) :
    ∑ ω : Omega n, weight p ω * (randEdgeCount ω) ^ 2 =
      ((n.choose 2 : ℝ) * p) ^ 2 + (n.choose 2 : ℝ) * p * (1 - p) := by
  have hsq : ∀ ω : Omega n, weight p ω * (randEdgeCount ω) ^ 2 =
      ∑ e₁ : EdgeIdx n, ∑ e₂ : EdgeIdx n,
        if ∀ x ∈ ({e₁, e₂} : Finset (EdgeIdx n)), ω x = true then weight p ω else 0 := fun ω ↦ by
    rw [sq, randEdgeCount, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h1 : ω e₁ = true <;> by_cases h2 : ω e₂ = true <;> simp [h1, h2]
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hcomm2 : (∑ e₁ : EdgeIdx n, ∑ ω : Omega n, ∑ e₂ : EdgeIdx n,
      if ∀ x ∈ ({e₁, e₂} : Finset (EdgeIdx n)), ω x = true then weight p ω else 0) =
      ∑ e₁ : EdgeIdx n, ∑ e₂ : EdgeIdx n, (p ^ 2 + if e₁ = e₂ then p * (1 - p) else 0) := by
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [← Finset.sum_filter, sum_weight_filter_eq_pow]
    by_cases h12 : e₁ = e₂
    · subst h12; simp only [Finset.insert_eq_of_mem, Finset.mem_singleton, Finset.card_singleton,
        pow_one, ite_true]; ring
    · rw [Finset.card_pair h12, ite_eq_right_iff.mpr (fun h ↦ (h12 h).elim)]; ring
  rw [hcomm2]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edgeIdx]
  have hdiag : ∀ e₁ : EdgeIdx n,
      (∑ e₂ : EdgeIdx n, if e₁ = e₂ then p * (1 - p) else 0) = p * (1 - p) := fun _ ↦ by simp
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_edgeIdx]; ring

private lemma sum_weight_mul_randEdgeCount_sub_sq {n : ℕ} (p : ℝ) :
    let μ : ℝ := (n.choose 2 : ℝ) * p
    ∑ ω : Omega n, weight p ω * (randEdgeCount ω - μ) ^ 2 = μ * (1 - p) := by
  intro μ
  have hexp : ∀ ω : Omega n, weight p ω * (randEdgeCount ω - μ) ^ 2 = weight p ω *
      (randEdgeCount ω) ^ 2 - 2 * μ * (weight p ω * randEdgeCount ω) + μ ^ 2 * weight p ω :=
    fun ω ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_weight_mul_randEdgeCount_sq, sum_weight_mul_randEdgeCount, sum_weight_eq_one]
  dsimp only [μ]; ring

private def edgeSub {n : ℕ} (S : Finset (Fin n)) : Finset (EdgeIdx n) :=
  (⊤ : SimpleGraph S).edgeFinset.attach.map
    ⟨fun e ↦ ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e', he⟩; revert he
      induction e' using Sym2.ind with | h a b =>
        intro he
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        change s(a.1, b.1) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        exact fun h ↦ he (Subtype.ext h)⟩,
    fun a b h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.mk.inj h))⟩

private lemma card_edgeSub {n : ℕ} (S : Finset (Fin n)) : (edgeSub S).card = S.card.choose 2 := by
  rw [edgeSub, Finset.card_map, Finset.card_attach,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma card_induce_randGraph_le {n : ℕ} (ω : Omega n) (S : Finset (Fin n))
    [DecidableRel ((randGraph ω).induce (S : Set (Fin n))).Adj] :
    ((randGraph ω).induce (S : Set (Fin n))).edgeFinset.card ≤
      ((edgeSub S).filter fun e ↦ ω e = true).card := by
  let f : Sym2 S ↪ Sym2 (Fin n) := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let g : EdgeIdx n ↪ Sym2 (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ((randGraph ω).induce (S : Set (Fin n))).edgeFinset.map f ⊆
      ((edgeSub S).filter fun e ↦ ω e = true).map g := by
    intro e he; rw [Finset.mem_map] at he; rcases he with ⟨e', he', rfl⟩; revert he'
    induction e' using Sym2.ind with | h a b =>
      intro he'
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        randGraph, SimpleGraph.fromEdgeSet_adj] at he'
      rcases he' with ⟨⟨he_top, hω⟩, hab⟩
      rw [Finset.mem_map]
      refine ⟨⟨s(a.1, b.1), he_top⟩, Finset.mem_filter.mpr ⟨?_, hω⟩, rfl⟩
      rw [edgeSub, Finset.mem_map]; refine ⟨⟨s(a, b), ?_⟩, Finset.mem_attach _ _, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ hab (congrArg Subtype.val h)
  rw [← Finset.card_map f, ← Finset.card_map g]; exact Finset.card_le_card hsub

private lemma sum_union_le {α : Type*} [DecidableEq α] (A B : Finset α) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) : ∑ x ∈ A ∪ B, w x ≤ ∑ x ∈ A, w x + ∑ x ∈ B, w x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have : 0 ≤ ∑ x ∈ A ∩ B, w x := Finset.sum_nonneg fun x _ ↦ hw x; linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq α] (s : Finset β)
    (t : β → Finset α) (B : Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hB : B ⊆ s.biUnion t) : ∑ x ∈ B, w x ≤ ∑ i ∈ s, ∑ x ∈ t i, w x := by
  classical
  calc ∑ x ∈ B, w x
      = ∑ x ∈ B, if x ∈ s.biUnion t then w x else 0 :=
          Finset.sum_congr rfl fun x hx ↦ (ite_eq_left_iff.mpr fun hn ↦ (hn (hB hx)).elim).symm
    _ ≤ ∑ x ∈ B, ∑ i ∈ s, if x ∈ t i then w x else 0 := Finset.sum_le_sum fun x hx ↦ by
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hB hx)).elim)]
          obtain ⟨i, hi, hxt⟩ := Finset.mem_biUnion.mp (hB hx)
          exact le_trans (by simp [hxt]) (Finset.single_le_sum
            (fun j _ ↦ by split_ifs <;> [exact hw x; rfl]) hi)
    _ ≤ ∑ x ∈ s.biUnion t, ∑ i ∈ s, if x ∈ t i then w x else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hB fun x _ _ ↦
            Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw x; rfl]
    _ = ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then w x else 0 := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ t i, w x := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
          exact fun hx ↦ ⟨i, hi, hx⟩

private lemma choose_le_exp_div_pow (a b : ℕ) (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hfac_pos : (0 : ℝ) < b.factorial := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hdesc : (a.choose b : ℝ) * (b.factorial : ℝ) ≤ (a : ℝ) ^ b := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose a b ▸ Nat.descFactorial_le_pow a b
    simpa [mul_comm] using (Nat.cast_le.mpr h1 : ((b.factorial * a.choose b : ℕ) : ℝ) ≤ _)
  have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ (Real.exp 1) ^ b :=
    (Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b).trans_eq (by
      rw [← Real.exp_nat_mul]; ring_nf)
  have hinv_fac : (1 : ℝ) / (b.factorial : ℝ) ≤ (Real.exp 1 / (b : ℝ)) ^ b := by
    rw [div_pow, le_div_iff₀ (pow_pos hb_pos b)]; simpa [one_div, inv_mul_eq_div] using hexp
  calc (a.choose b : ℝ) = ((a.choose b : ℝ) * (b.factorial : ℝ)) * (1 / (b.factorial : ℝ)) := by
        field_simp
    _ ≤ (a : ℝ) ^ b * (Real.exp 1 / (b : ℝ)) ^ b := by gcongr
    _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by rw [← mul_pow]; ring_nf

private lemma sparse_term_bound {r k s : ℕ} (hr : 2 ≤ r) (hk : 100 * Real.log r ≤ (k : ℝ))
    (hs1 : 1 ≤ s) (hsk : s ≤ 3 * k) :
    let n := 5000 * r * k
    let t := Nat.ceil (100 * (s : ℝ) * Real.log r)
    let p := Real.log r / (k : ℝ)
    (n.choose s : ℝ) * ((s.choose 2).choose t : ℝ) * p ^ t ≤ (1 / 100 : ℝ) ^ s := by
  intro n t p
  obtain ⟨hlogr, -, -⟩ := params_bounds hr hk
  have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hlogr_pos : 0 < Real.log r := lt_trans (by norm_num) hlogr
  have hk_pos : (0 : ℝ) < k := by linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hp_nonneg : 0 ≤ p := div_nonneg hlogr_pos.le hk_pos.le
  have ht_ge_real : 100 * (s : ℝ) * Real.log r ≤ (t : ℝ) := Nat.le_ceil _
  have hprod_ge : 69 * (s : ℝ) ≤ 100 * (s : ℝ) * Real.log r := by
    have := mul_le_mul_of_nonneg_right hlogr.le hs_pos.le; linarith
  have hs_le_t : s ≤ t := by
    by_contra hlt; have : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ s)
    linarith
  have ht1 : 1 ≤ t := hs1.trans hs_le_t
  have h50 : 50 * (s : ℝ) * Real.log r ≤ ((t - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_le_t]; nlinarith
  have hchoose2 := choose_two_le_sq_div_two s
  have hB : Real.exp 1 * ((s.choose 2 : ℕ) : ℝ) / (t : ℝ) * p ≤
      Real.exp 1 * (s : ℝ) / (200 * (k : ℝ)) := calc
    Real.exp 1 * ((s.choose 2 : ℕ) : ℝ) / (t : ℝ) * p
        ≤ Real.exp 1 * ((s : ℝ) ^ 2 / 2) / (100 * (s : ℝ) * Real.log r) * p := by gcongr
    _ = Real.exp 1 * (s : ℝ) / (200 * (k : ℝ)) := by dsimp only [p]; field_simp; ring
  have ht_bound : ((s.choose 2).choose t : ℝ) * p ^ t ≤
      (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ t := calc
    ((s.choose 2).choose t : ℝ) * p ^ t
        ≤ (Real.exp 1 * ((s.choose 2 : ℕ) : ℝ) / (t : ℝ)) ^ t * p ^ t := by
            gcongr; exact choose_le_exp_div_pow _ t ht1
    _ = (Real.exp 1 * ((s.choose 2 : ℕ) : ℝ) / (t : ℝ) * p) ^ t := (mul_pow _ _ _).symm
    _ ≤ (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ t := pow_le_pow_left₀ (by positivity) hB t
  have hsplit : (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ t =
      (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ s *
        (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ (t - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs_le_t]
  have hpair : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
      (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ s = (25 * (Real.exp 1) ^ 2 * (r : ℝ)) ^ s := by
    rw [← mul_pow]; congr 1; dsimp only [n]; push_cast; field_simp; ring
  have hbase_le_exp : Real.exp 1 * (s : ℝ) / (200 * (k : ℝ)) ≤ Real.exp (-1) := by
    have hs_real : (s : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hsk
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h1 : Real.exp 1 * (s : ℝ) / (200 * (k : ℝ)) ≤ 3 * Real.exp 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.exp_pos 1]
    refine h1.trans ?_
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    nlinarith [Real.exp_pos 1]
  have htail : (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ (t - s) ≤ (1 / (r : ℝ) ^ 50) ^ s := calc
    (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ (t - s)
        ≤ (Real.exp (-1)) ^ (t - s) := pow_le_pow_left₀ (by positivity) hbase_le_exp _
    _ = Real.exp (((t - s : ℕ) : ℝ) * (-1)) := (Real.exp_nat_mul (-1) (t - s)).symm
    _ ≤ Real.exp ((s : ℝ) * (((50 : ℕ) : ℝ) * (-Real.log r))) := by
          rw [Real.exp_le_exp]; norm_num; linarith
    _ = ((Real.exp (-Real.log r)) ^ 50) ^ s := by rw [Real.exp_nat_mul, Real.exp_nat_mul]
    _ = (1 / (r : ℝ) ^ 50) ^ s := by rw [Real.exp_neg, Real.exp_log (by linarith), inv_pow, one_div]
  have hfinal_base : 25 * (Real.exp 1) ^ 2 * (r : ℝ) * (1 / (r : ℝ) ^ 50) ≤ 1 / 100 := by
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hr_pow : (2 : ℝ) ^ 49 ≤ (r : ℝ) ^ 49 := pow_le_pow_left₀ (by norm_num) hr2 49
    rw [show 25 * (Real.exp 1) ^ 2 * (r : ℝ) * (1 / (r : ℝ) ^ 50) =
        25 * (Real.exp 1) ^ 2 / (r : ℝ) ^ 49 by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (Real.exp 1 - 3), Real.exp_pos 1]
  calc (n.choose s : ℝ) * ((s.choose 2).choose t : ℝ) * p ^ t
      = (n.choose s : ℝ) * (((s.choose 2).choose t : ℝ) * p ^ t) := mul_assoc _ _ _
    _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ t := by
          gcongr; exact choose_le_exp_div_pow n s hs1
    _ = ((Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ s) *
          (Real.exp 1 * (s : ℝ) / (200 * (k : ℝ))) ^ (t - s) := by rw [hsplit, mul_assoc]
    _ ≤ (25 * (Real.exp 1) ^ 2 * (r : ℝ)) ^ s * (1 / (r : ℝ) ^ 50) ^ s := by rw [hpair]; gcongr
    _ = (25 * (Real.exp 1) ^ 2 * (r : ℝ) * (1 / (r : ℝ) ^ 50)) ^ s := (mul_pow _ _ _).symm
    _ ≤ (1 / 100 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hfinal_base s

/-- Existence of a `G(n, p)` graph on `n = 5000 * r * k` vertices (`p = log r / k`) with edge
count in `(μ / 2, 3 * μ)` and strictly fewer than `100 * S.card * log r` edges inside every
nonempty subset `S` of size at most `3 * k`. -/
theorem exists_sparse_dense_graph {r k : ℕ} (hr : 2 ≤ r)
    (hk : 100 * Real.log r ≤ (k : ℝ)) :
    ∃ G : SimpleGraph (Fin (5000 * r * k)), ∀ [DecidableRel G.Adj],
      let μ : ℝ := ((5000 * r * k).choose 2 : ℝ) * (Real.log r / (k : ℝ))
      μ / 2 < (G.edgeFinset.card : ℝ) ∧ (G.edgeFinset.card : ℝ) < 3 * μ ∧
        ∀ S : Finset (Fin (5000 * r * k)), 1 ≤ S.card → S.card ≤ 3 * k →
          ((G.induce (S : Set (Fin (5000 * r * k)))).edgeFinset.card : ℝ) <
            100 * (S.card : ℝ) * Real.log r := by
  classical
  let n : ℕ := 5000 * r * k; let p : ℝ := Real.log r / (k : ℝ); let μ : ℝ := (n.choose 2 : ℝ) * p
  obtain ⟨hlogr, hk_ge, hn_ge⟩ := params_bounds hr hk
  have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hlogr_pos : 0 < Real.log r := lt_trans (by norm_num) hlogr
  have hk_pos : (0 : ℝ) < k := by positivity
  have hp0 : 0 ≤ p := div_nonneg hlogr_pos.le hk_pos.le
  have hp1 : p ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
  have hμ_gt_40 : 40 < μ := by
    have hμ_lb := sq_mul_le_choose_two hn_ge
    have hn_cast : (n : ℝ) = 5000 * (r : ℝ) * k := by dsimp only [n]; push_cast; ring
    have h1 : 9 / 20 * 5000 ^ 2 * (r : ℝ) ^ 2 * k * Real.log r ≤ μ := by
      rw [show 9 / 20 * 5000 ^ 2 * (r : ℝ) ^ 2 * k * Real.log r =
          9 / 20 * (5000 * (r : ℝ) * k) ^ 2 * (Real.log r / k) by field_simp, ← hn_cast]
      exact mul_le_mul_of_nonneg_right hμ_lb hp0
    have : (2 : ℝ) ^ 2 * 70 * 0.69 ≤ (r : ℝ) ^ 2 * k * Real.log r := by
      gcongr; exact Nat.cast_le.mpr hk_ge
    linarith
  let B₁ : Finset (Omega n) := Finset.univ.filter fun ω ↦ 3 * μ ≤ randEdgeCount ω
  let B₂ : Finset (Omega n) := Finset.univ.filter fun ω ↦ randEdgeCount ω ≤ μ / 2
  let t : ℕ → ℕ := fun s ↦ Nat.ceil (100 * (s : ℝ) * Real.log r)
  let B₃ : Finset (Omega n) := Finset.univ.filter fun ω ↦
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ 3 * k ∧
      t S.card ≤ ((edgeSub S).filter fun e ↦ ω e = true).card
  have hB₁ : ∑ ω ∈ B₁, weight p ω ≤ 1 / 3 := by
    have h1 : (3 * μ) * ∑ ω ∈ B₁, weight p ω ≤ ∑ ω ∈ B₁, weight p ω * randEdgeCount ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω hω ↦ ?_
      rw [Finset.mem_filter] at hω; nlinarith [weight_nonneg hp0 hp1 ω]
    have h2 : ∑ ω ∈ B₁, weight p ω * randEdgeCount ω ≤
        ∑ ω : Omega n, weight p ω * randEdgeCount ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ ↦
        mul_nonneg (weight_nonneg hp0 hp1 ω) (Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num)
    have h3 : (3 * μ) * ∑ ω ∈ B₁, weight p ω ≤ μ :=
      (h1.trans h2).trans_eq (sum_weight_mul_randEdgeCount p)
    nlinarith
  have hB₂ : ∑ ω ∈ B₂, weight p ω < 1 / 10 := by
    have h1 : (∑ ω ∈ B₂, weight p ω) * (μ ^ 2 / 4) ≤
        ∑ ω ∈ B₂, weight p ω * (randEdgeCount ω - μ) ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ω hω ↦ ?_
      rw [Finset.mem_filter] at hω
      exact mul_le_mul_of_nonneg_left (by nlinarith [hω.2]) (weight_nonneg hp0 hp1 ω)
    have h2 : ∑ ω ∈ B₂, weight p ω * (randEdgeCount ω - μ) ^ 2 ≤
        ∑ ω : Omega n, weight p ω * (randEdgeCount ω - μ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ ↦
        mul_nonneg (weight_nonneg hp0 hp1 ω) (sq_nonneg _)
    have h4 : (∑ ω ∈ B₂, weight p ω) * (μ ^ 2 / 4) ≤ μ :=
      (h1.trans h2).trans ((sum_weight_mul_randEdgeCount_sub_sq p).trans_le (by nlinarith))
    nlinarith
  have hB₃ : ∑ ω ∈ B₃, weight p ω < 1 / 10 := by
    let cyl : Finset (EdgeIdx n) → Finset (Omega n) :=
      fun F ↦ Finset.univ.filter fun ω ↦ ∀ e ∈ F, ω e = true
    let badS : Finset (Fin n) → Finset (Omega n) :=
      fun S ↦ ((edgeSub S).powersetCard (t S.card)).biUnion cyl
    let bads : ℕ → Finset (Omega n) :=
      fun s ↦ ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badS
    have hB₃_sub : B₃ ⊆ (Finset.Icc 1 (3 * k)).biUnion bads := fun ω hω ↦ by
      rw [Finset.mem_filter] at hω; rcases hω.2 with ⟨S, hS1, hSk, hle⟩
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hle
      rw [Finset.mem_biUnion]
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSk⟩, Finset.mem_biUnion.mpr ⟨S,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨F,
          Finset.mem_powersetCard.mpr ⟨hFsub.trans (Finset.filter_subset _ _), hFcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun e he ↦ (Finset.mem_filter.mp (hFsub he)).2⟩⟩⟩⟩
    have hstep1 := sum_biUnion_le_sum (Finset.Icc 1 (3 * k)) bads B₃ (weight p)
      (weight_nonneg hp0 hp1) hB₃_sub
    have hstep2 : ∀ s ∈ Finset.Icc 1 (3 * k), ∑ ω ∈ bads s, weight p ω ≤ (1 / 100 : ℝ) ^ s := by
      intro s hs; rw [Finset.mem_Icc] at hs
      have hs_badS := sum_biUnion_le_sum _ badS (bads s) (weight p)
        (weight_nonneg hp0 hp1) Finset.Subset.rfl
      have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ ω ∈ badS S, weight p ω ≤ ((s.choose 2).choose (t s) : ℝ) * p ^ (t s) := by
        intro S hS; rw [Finset.mem_powersetCard] at hS
        have hS1 := sum_biUnion_le_sum _ cyl (badS S) (weight p)
          (weight_nonneg hp0 hp1) Finset.Subset.rfl
        have hF_term : ∀ F ∈ (edgeSub S).powersetCard (t S.card),
            ∑ ω ∈ cyl F, weight p ω = p ^ (t s) := fun F hF ↦ by
          rw [Finset.mem_powersetCard] at hF; rw [sum_weight_filter_eq_pow, hF.2, hS.2]
        exact hS1.trans_eq ((Finset.sum_congr rfl hF_term).trans (by
          rw [Finset.sum_const, Finset.card_powersetCard, card_edgeSub, hS.2, nsmul_eq_mul]))
      calc ∑ ω ∈ bads s, weight p ω
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ((s.choose 2).choose (t s) : ℝ) * p ^ (t s) :=
            hs_badS.trans (Finset.sum_le_sum hS_term)
        _ = (n.choose s : ℝ) * ((s.choose 2).choose (t s) : ℝ) * p ^ (t s) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
        _ ≤ (1 / 100 : ℝ) ^ s := sparse_term_bound hr hk hs.1 hs.2
    have hgeom : ∑ s ∈ Finset.Icc 1 (3 * k), (1 / 100 : ℝ) ^ s < 1 / 10 := by
      have hIcc : Finset.Icc 1 (3 * k) =
          (Finset.range (3 * k)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by subst h; omega⟩
      rw [hIcc, Finset.sum_map]; simp_rw [Function.Embedding.coeFn_mk, pow_succ']
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num),
        show (1 / 100 : ℝ) * (((1 / 100 : ℝ) ^ (3 * k) - 1) / (1 / 100 - 1)) =
          (1 - (1 / 100 : ℝ) ^ (3 * k)) / 99 by ring]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) (3 * k)]
    exact (hstep1.trans (Finset.sum_le_sum hstep2)).trans_lt hgeom
  have hunion : ∑ ω ∈ B₁ ∪ B₂ ∪ B₃, weight p ω < 1 := by
    have := (sum_union_le (B₁ ∪ B₂) B₃ (weight p) (weight_nonneg hp0 hp1)).trans
      (add_le_add_left (sum_union_le B₁ B₂ (weight p) (weight_nonneg hp0 hp1)) _)
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω : Omega n, ω ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra hnone; push Not at hnone
    rw [Finset.eq_univ_iff_forall.mpr hnone, sum_weight_eq_one] at hunion
    exact lt_irrefl (1 : ℝ) hunion
  simp only [Finset.mem_union, not_or] at hω; rcases hω with ⟨⟨hω1, hω2⟩, hω3⟩
  have hω1' : randEdgeCount ω < 3 * μ :=
    not_le.mp fun h ↦ hω1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hω2' : μ / 2 < randEdgeCount ω :=
    not_le.mp fun h ↦ hω2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine ⟨randGraph ω, fun {inst} ↦ ⟨?_, ?_, fun S hS1 hSk ↦ ?_⟩⟩
  · simpa [card_edgeFinset_randGraph_eq_randEdgeCount] using hω2'
  · simpa [card_edgeFinset_randGraph_eq_randEdgeCount] using hω1'
  · have hnot : ¬ t S.card ≤ ((edgeSub S).filter fun e ↦ ω e = true).card := fun hle ↦
      hω3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S, hS1, hSk, hle⟩⟩)
    exact Nat.lt_ceil.mp (lt_of_le_of_lt (card_induce_randGraph_le ω S) (lt_of_not_ge hnot))

/-! ### 4. Assembly of Krivelevich's Upper Bound -/

private lemma sum_card_edgeFinset_labelGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (C : G.EdgeLabeling (Fin r))
    [∀ c : Fin r, DecidableRel (C.labelGraph c).Adj] :
    ∑ c : Fin r, (C.labelGraph c).edgeFinset.card = G.edgeFinset.card := by
  classical
  have hpart : ∀ c : Fin r, (C.labelGraph c).edgeFinset.card =
      Fintype.card {e : G.edgeSet // C e = c} := fun c ↦ by
    rw [SimpleGraph.edgeFinset_card]; refine (Fintype.card_congr ?_).symm
    exact
      { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, by
          rcases e with ⟨e', he'⟩; revert he he'
          induction e' using Sym2.ind with | h u v =>
            intro he he'; rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj]
            exact ⟨he, he'⟩⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e, (SimpleGraph.edgeSet_mono C.labelGraph_le) he⟩, by
          revert he; induction e using Sym2.ind with | h u v =>
            intro he; rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at he
            exact he.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  simp_rw [hpart, ← Fintype.card_sigma]; rw [SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr ⟨fun p ↦ p.2.1, fun e ↦ ⟨C e, ⟨e, rfl⟩⟩,
    fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩

private lemma sum_degree_le_twice_induce {V : Type*} [LinearOrder V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) {S : Finset V} (U : Finset S) (T : Finset V) (hUT : ∀ u ∈ U, u.1 ∈ T)
    (hNT : ∀ u ∈ U, ∀ v ∈ (H.induce (S : Set V)).neighborFinset u, v.1 ∈ T) :
    ∑ u ∈ U, (H.induce (S : Set V)).degree u ≤ 2 * (G.induce (T : Set V)).edgeFinset.card := by
  let dom := Σ u : U, (H.induce (S : Set V)).neighborFinset u
  let cod := (G.induce (T : Set V)).edgeFinset × Bool
  let φ : dom → cod := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
    (⟨s(⟨u.1, hUT u hu⟩, ⟨v.1, hNT u hu v hv⟩), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hv; exact hle hv⟩,
      decide (u.1 < v.1))
  have hφ : Function.Injective φ := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ hEq
    have h1 : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
      simpa [φ] using congrArg (fun p ↦ Sym2.map Subtype.val p.1.1) hEq
    have h2 : decide (u₁.1 < v₁.1) = decide (u₂.1 < v₂.1) := congrArg Prod.snd hEq
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hv₁
    have hne : u₁.1 ≠ v₁.1 := H.ne_of_adj hv₁
    rcases Sym2.eq_iff.mp h1 with ⟨huEq, hvEq⟩ | ⟨huv, hvu⟩
    · have hu_eq : u₁ = u₂ := Subtype.ext huEq; have hv_eq : v₁ = v₂ := Subtype.ext hvEq
      subst hu_eq hv_eq; rfl
    · exfalso; rw [huv, hvu] at h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : v₂.1 < u₂.1 := by simpa [huv, hvu] using hlt
        simp [hlt', hlt'.asymm] at h2
      · have hgt' : u₂.1 < v₂.1 := by simpa [huv, hvu] using hgt
        simp [hgt', hgt'.asymm] at h2
  have hcard := Fintype.card_le_of_injective φ hφ
  have hdom : Fintype.card dom = ∑ u ∈ U, (H.induce (S : Set V)).degree u := by
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_coe]
    exact Finset.sum_coe_sort U fun u ↦ (H.induce (S : Set V)).degree u
  have hcod : Fintype.card cod = 2 * (G.induce (T : Set V)).edgeFinset.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  omega

/-- Krivelevich's upper bound on the multicolour size Ramsey number of a path: for all
`r ≥ 2` and `k ≥ 100 log r`, `r̂(P_k, ..., P_k) ≤ (3 / 2 * 5000^2) * r^2 * log r * k`. -/
theorem sizeRamseyNumber_pathGraph_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, 100 * Real.log r ≤ (k : ℝ) →
      (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ SimpleGraph.pathGraph k) : ℝ) ≤
        C * (r : ℝ) ^ 2 * Real.log r * (k : ℝ) := by
  refine ⟨3 / 2 * (5000 : ℝ) ^ 2, by norm_num, fun r hr k hk ↦ ?_⟩
  classical
  obtain ⟨G, hG⟩ := exists_sparse_dense_graph hr hk
  have ⟨hG_lo, hG_hi, hG_sparse⟩ := @hG (Classical.decRel G.Adj)
  let n : ℕ := 5000 * r * k
  have hn_cast : (n : ℝ) = 5000 * (r : ℝ) * k := by dsimp only [n]; push_cast; ring
  obtain ⟨hlogr, hk_ge, hn_ge⟩ := params_bounds hr hk
  have hlogr_pos : 0 < Real.log r := lt_trans (by norm_num) hlogr
  have hk_pos : 1 ≤ k := by omega
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hramsey : G.IsEdgeRamsey (fun _ : Fin r ↦ pathGraph k) := by
    rw [isEdgeRamsey_iff]; intro Ccol
    let d : ℕ := Nat.ceil (625 * Real.log r)
    have hd_real : 625 * Real.log r ≤ (d : ℝ) := Nat.le_ceil _
    have hrnd_lt : r * (n * d) < G.edgeFinset.card := by
      have hμ_lb := sq_mul_le_choose_two hn_ge
      have hp_pos : 0 < Real.log r / (k : ℝ) := div_pos hlogr_pos hk_r
      have hμ2 : 5000 * (r : ℝ) ^ 2 * (k : ℝ) * (1125 * Real.log r) ≤
          ((n.choose 2 : ℝ) * (Real.log r / (k : ℝ))) / 2 := by
        rw [show 5000 * (r : ℝ) ^ 2 * (k : ℝ) * (1125 * Real.log r) =
            (9 / 20 * (5000 * (r : ℝ) * k) ^ 2 * (Real.log r / (k : ℝ))) / 2 by field_simp; ring,
          ← hn_cast]
        nlinarith [mul_le_mul_of_nonneg_right hμ_lb hp_pos.le]
      have hd_lt : (d : ℝ) < 1125 * Real.log r := by
        have : (d : ℝ) < 625 * Real.log r + 1 := Nat.ceil_lt_add_one (by positivity); linarith
      have hprod_lt : ((r * (n * d) : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
        rw [show ((r * (n * d) : ℕ) : ℝ) = 5000 * (r : ℝ) ^ 2 * (k : ℝ) * (d : ℝ) by
          push_cast; rw [hn_cast]; ring]
        exact (mul_lt_mul_of_pos_left hd_lt (by positivity)).trans (hμ2.trans_lt hG_lo)
      exact Nat.cast_lt.mp hprod_lt
    have hex_col : ∃ c : Fin r, n * d < (Ccol.labelGraph c).edgeFinset.card := by
      by_contra hno; push Not at hno
      have hle : G.edgeFinset.card ≤ r * (n * d) := calc
        G.edgeFinset.card = ∑ c : Fin r, (Ccol.labelGraph c).edgeFinset.card :=
            (sum_card_edgeFinset_labelGraph Ccol).symm
        _ ≤ ∑ _c : Fin r, n * d := Finset.sum_le_sum fun c _ ↦ hno c
        _ = r * (n * d) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, hc⟩ := hex_col
    obtain ⟨S, hSne, hSdeg⟩ := exists_induce_min_degree (Ccol.labelGraph c)
      (by simpa [Fintype.card_fin] using hc)
    let H' := (Ccol.labelGraph c).induce (S : Set (Fin n))
    have hne : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    have hexp : ∀ U : Finset S, U.Nonempty → U.card ≤ (k + 1) / 2 →
        2 * U.card ≤ ((U.biUnion fun v ↦ H'.neighborFinset v) \ U).card := by
      intro U hUne hUle; by_contra hlt; push Not at hlt
      let W : Finset S := U ∪ ((U.biUnion fun v ↦ H'.neighborFinset v) \ U)
      have hW_lt : W.card < 3 * U.card := (Finset.card_union_le _ _).trans_lt (by omega)
      let T : Finset (Fin n) := W.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT_card : T.card = W.card := Finset.card_map _
      have hW_ge1 : 1 ≤ W.card :=
        Finset.card_pos.mpr ⟨hUne.choose, Finset.mem_union_left _ hUne.choose_spec⟩
      have hsp := hG_sparse T (by omega) (by omega)
      have hUT : ∀ u ∈ U, u.1 ∈ T := fun u hu ↦
        Finset.mem_map.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩
      have hNT : ∀ u ∈ U, ∀ v ∈ H'.neighborFinset u, v.1 ∈ T := fun u hu v hv ↦ by
        rw [Finset.mem_map]; refine ⟨v, ?_, rfl⟩
        by_cases hvU : v ∈ U
        · exact Finset.mem_union_left _ hvU
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, hv⟩, hvU⟩)
      have hdeg_le : U.card * d ≤ 2 * (G.induce (T : Set (Fin n))).edgeFinset.card :=
        (calc U.card * d = ∑ _u ∈ U, d := by simp [Finset.sum_const]
          _ ≤ ∑ u ∈ U, H'.degree u := Finset.sum_le_sum fun u _ ↦ hSdeg u).trans
          (sum_degree_le_twice_induce Ccol.labelGraph_le U T hUT hNT)
      have hdeg_real : (U.card : ℝ) * (d : ℝ) ≤
          2 * ((G.induce (T : Set (Fin n))).edgeFinset.card : ℝ) := by exact_mod_cast hdeg_le
      have hU_real : (1 : ℝ) ≤ U.card := Nat.one_le_cast.mpr (Finset.card_pos.mpr hUne)
      have hT_real : (T.card : ℝ) ≤ 3 * (U.card : ℝ) := by
        exact_mod_cast (show T.card ≤ 3 * U.card by omega)
      nlinarith
    have hpath : pathGraph k ⊑ H' := exists_pathGraph_of_expansion H' hk_pos hne hexp
    exact ⟨c, hpath.trans ⟨⟨⟨Subtype.val, fun hadj ↦ hadj⟩, Subtype.val_injective⟩⟩⟩
  have hle_real : (SimpleGraph.sizeRamseyNumber (fun _ : Fin r ↦ pathGraph k) : ℝ) ≤
      (G.edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr (SimpleGraph.sizeRamseyNumber_le_card_edgeFinset hramsey)
  exact hle_real.trans (hG_hi.le.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (choose_two_le_sq_div_two n) (div_nonneg hlogr_pos.le hk_r.le))
    (by norm_num)).trans_eq (by rw [hn_cast]; field_simp)))

end

end Papers.arxiv_2511_16656
