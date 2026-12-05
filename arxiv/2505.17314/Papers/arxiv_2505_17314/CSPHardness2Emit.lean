module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.AdjTable
public import Papers.arxiv_2505_17314.CSPHardness2Comb

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-2 CSP Set-Instance Construction and `O(N^2)` Word-RAM Emitter

Constructs the duplicate-free `CSPSetInstance F` (`deg2CSPSetInstance`) and deterministic `O(N^2)`
`Cslib.WordRAM` emitter (`deg2EmitCode`, `exec_deg2EmitCode`) for **Theorem 4.2 (Part 1)**
(`article.tex:467–468, 484–489`, `d = 2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev fin_ne := @reg_fin_ne
private abbrev exec_load' := @reg_exec_load
private abbrev exec_bin' := @reg_exec_bin
private abbrev exec_copy' := @reg_exec_copy
private abbrev exec_store' := @reg_exec_store

/-! ### 1. Regular Graph Pair Lists and Exact `k`-Clique Equivalence -/

/-- Decoded vertex pair `((c / N) % N, c % N)` in `Fin N × Fin N` for `0 < N`. -/
@[expose] def deg2PairOfCode {N : ℕ} (hN : 0 < N) (c : ℕ) : Fin N × Fin N :=
  (⟨(c / N) % N, Nat.mod_lt _ hN⟩, ⟨c % N, Nat.mod_lt _ hN⟩)

/-- Boolean filter predicate selecting codes `c < N ^ 2` corresponding to strictly ordered pairs of
edges (`posAlpha = true`) or non-edges (`posAlpha = false`) of `H`. -/
@[expose] def deg2ValidCode (posAlpha : Bool) {N : ℕ} (hN : 0 < N)
    (H : TauCeti.UniformHypergraph 2 (Fin N)) (c : ℕ) : Bool :=
  decide ((c / N) % N < c % N) &&
    (decide (({(deg2PairOfCode hN c).1, (deg2PairOfCode hN c).2} : Finset (Fin N)) ∈ H.edges) ==
      posAlpha)

/-- Strictly ordered pair list `(u, v)` (`u < v`) of edges (`posAlpha = true`) or ordinary
non-edges (`posAlpha = false`) of `H : TauCeti.UniformHypergraph 2 (Fin N)`. -/
@[expose] def deg2GraphPairs (posAlpha : Bool) {N : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin N)) : List (Fin N × Fin N) :=
  if hN : 0 < N then
    ((List.range (N ^ 2)).filter (deg2ValidCode posAlpha hN H)).map (deg2PairOfCode hN)
  else []

/-- `deg2GraphPairs posAlpha H` contains no duplicate pairs. -/
theorem nodup_deg2GraphPairs (posAlpha : Bool) {N : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin N)) :
    (deg2GraphPairs posAlpha H).Nodup := by
  dsimp only [deg2GraphPairs]
  split_ifs with hN
  · refine List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_)
      (List.nodup_range.filter (deg2ValidCode posAlpha hN H))
    have h1 : c₁ < N * N := by
      have := (List.mem_filter.mp hc₁).1; rw [List.mem_range, sq] at this; exact this
    have h2 : c₂ < N * N := by
      have := (List.mem_filter.mp hc₂).1; rw [List.mem_range, sq] at this; exact this
    have hd1 : c₁ / N < N := Nat.div_lt_of_lt_mul h1
    have hd2 : c₂ / N < N := Nat.div_lt_of_lt_mul h2
    have hfst := congrArg (fun p : Fin N × Fin N ↦ p.1.val) hEq
    have hsnd := congrArg (fun p : Fin N × Fin N ↦ p.2.val) hEq
    dsimp only [deg2PairOfCode] at hfst hsnd
    rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hfst
    calc c₁ = N * (c₁ / N) + c₁ % N := (Nat.div_add_mod c₁ N).symm
      _ = N * (c₂ / N) + c₂ % N := by rw [hfst, hsnd]
      _ = c₂ := Nat.div_add_mod c₂ N
  · exact List.nodup_nil

/-- Every pair in `deg2GraphPairs posAlpha H` satisfies `p.1.val < p.2.val`. -/
theorem ord_deg2GraphPairs (posAlpha : Bool) {N : ℕ}
    (H : TauCeti.UniformHypergraph 2 (Fin N)) :
    ∀ p ∈ deg2GraphPairs posAlpha H, p.1.val < p.2.val := by
  intro p hp
  dsimp only [deg2GraphPairs] at hp
  split_ifs at hp with hN
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hv := (List.mem_filter.mp hc).2
    simp only [deg2ValidCode, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1
  · simp at hp

private lemma mem_deg2GraphPairs_toFinset (posAlpha : Bool) {N : ℕ} (hN : 0 < N)
    (H : TauCeti.UniformHypergraph 2 (Fin N)) (p : Fin N × Fin N) :
    p ∈ (deg2GraphPairs posAlpha H).toFinset ↔
      p.1.val < p.2.val ∧
        (({p.1, p.2} : Finset (Fin N)) ∈ H.edges ↔ posAlpha = true) := by
  rw [List.mem_toFinset]
  dsimp only [deg2GraphPairs]
  rw [dite_eq_left hN, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hv := (List.mem_filter.mp hc).2
    simp only [deg2ValidCode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    refine ⟨hv.1, ?_⟩
    cases posAlpha
    · simp only [Bool.false_eq_true, iff_false]
      exact of_decide_eq_false hv.2
    · simp only [iff_true]
      exact of_decide_eq_true hv.2
  · rintro ⟨hlt, hiff⟩
    let c := p.1.val * N + p.2.val
    have hc_lt : c < N ^ 2 := by
      rw [sq]
      calc p.1.val * N + p.2.val < p.1.val * N + N := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt p.1.isLt)
    have hdiv : c / N = p.1.val := by
      dsimp only [c]; rw [Nat.mul_comm p.1.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.2.isLt,
        Nat.add_zero]
    have hmod : c % N = p.2.val := by
      dsimp only [c]; rw [Nat.mul_comm p.1.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    have hpair : deg2PairOfCode hN c = p := by
      ext <;> dsimp only [deg2PairOfCode]
      · rw [hdiv, Nat.mod_eq_of_lt p.1.isLt]
      · exact hmod
    refine ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc_lt, ?_⟩, hpair⟩
    simp only [deg2ValidCode, hpair, hdiv, Nat.mod_eq_of_lt p.1.isLt, hmod, Bool.and_eq_true,
      decide_eq_true_eq, hlt, true_and]
    cases posAlpha
    · simp at hiff; simp [hiff]
    · simp at hiff; simp [hiff]

/-- Every vertex of `toFinUniform x.graph` has degree `x.lam`, satisfying `2 * |E| = N * x.lam`. -/
theorem deg_toFinUniform_regular {k : ℕ} (hk : 2 < k)
    (x : RegularPartiteHypercliqueInstance 2 k) (hn : 1 ≤ x.n) :
    let N := k * x.n
    let H := toFinUniform x.graph
    (∀ w : Fin N,
      #((Finset.univ.erase w).filter fun v ↦ ({w, v} : Finset (Fin N)) ∈ H.edges) = x.lam) ∧
    x.lam ≤ N - 1 ∧
    2 * H.edges.card = N * x.lam := by
  have _ := hk
  extract_lets N H
  have hN : 0 < N := Nat.mul_pos (by omega) hn
  have hdeg_w : ∀ w : Fin N,
      #((Finset.univ.erase w).filter fun v ↦ ({w, v} : Finset (Fin N)) ∈ H.edges) = x.lam :=
    fun w ↦ by
      let ev := partiteVertexEquiv k x.n
      let p₀ := ev.symm w
      have hreg1 : x.graph.IsPartiteRegular 1 x.lam := x.isRegular
      have hcodeg : #(x.graph.edges.filter ({p₀} ⊆ ·)) = x.lam := by
        rw [← TauCeti.UniformHypergraph.codegree_def]
        exact hreg1 {p₀} (Finset.card_singleton p₀) (fun _ hu _ hv _ ↦ by simp_all)
      rw [← hcodeg]
      refine Finset.card_bij (fun v _ ↦ ({p₀, ev.symm v} : Finset (Fin k × Fin x.n))) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvw, hvH⟩ := Finset.mem_filter.mp hv
        obtain ⟨e, heG, he_eq⟩ := Finset.mem_image.mp hvH
        have he_sub : e = {p₀, ev.symm v} := by
          ext q
          have hm : ev q ∈ e.map ev.toEmbedding ↔ q ∈ e := by simp
          dsimp only [ev] at hm
          rw [← hm, he_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (ev.eq_symm_apply.mpr h1))
            (fun h2 ↦ Or.inr (ev.eq_symm_apply.mpr h2)),
            by rintro (rfl | rfl) <;> simp [p₀, ev]⟩
        exact Finset.mem_filter.mpr ⟨he_sub ▸ heG, by simp⟩
      · intro v₁ hv₁ v₂ _ hEq
        have hne₁ : ev.symm v₁ ≠ p₀ :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hv₁).1).1 (ev.symm.injective h)
        have hm : ev.symm v₁ ∈ ({p₀, ev.symm v₂} : Finset _) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact absurd h1 hne₁
        · exact ev.symm.injective (Finset.mem_singleton.mp h2)
      · intro e he
        obtain ⟨heG, hp₀_sub⟩ := Finset.mem_filter.mp he
        have hp₀_in : p₀ ∈ e := hp₀_sub (Finset.mem_singleton_self p₀)
        have hcard1 : (e.erase p₀).card = 1 := by
          rw [Finset.card_erase_of_mem hp₀_in, x.graph.edge_card e heG]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
        have hq_mem : q ∈ e.erase p₀ := hq_eq ▸ Finset.mem_singleton_self q
        have hq_ne : q ≠ p₀ := (Finset.mem_erase.mp hq_mem).1
        have he_pair : e = {p₀, q} := by
          rw [← Finset.insert_erase hp₀_in, hq_eq]
        let v := ev q
        have hvw : v ≠ w := fun h ↦ hq_ne (by
          dsimp only [v, p₀] at h ⊢; rw [← h, Equiv.symm_apply_apply])
        have hwv_H : ({w, v} : Finset (Fin N)) ∈ H.edges := by
          refine Finset.mem_image.mpr ⟨e, heG, ?_⟩
          rw [he_pair, Finset.map_insert, Finset.map_singleton]
          simp [p₀, v, ev]
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩, hwv_H⟩,
          ?_⟩
        simp [v, he_pair]
  have hlam_le : x.lam ≤ N - 1 := by
    let w0 : Fin N := ⟨0, hN⟩
    rw [← hdeg_w w0]
    exact (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w0), Finset.card_univ, Fintype.card_fin])
  have hhandshake : 2 * H.edges.card = N * x.lam := by
    have hw_inc : ∀ w : Fin N,
        #(H.edges.filter (w ∈ ·)) =
          #((Finset.univ.erase w).filter fun v ↦ ({w, v} : Finset (Fin N)) ∈ H.edges) :=
      fun w ↦ by
        symm
        refine Finset.card_bij (fun v _ ↦ ({w, v} : Finset (Fin N))) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_insert_self w _⟩
        · intro v₁ hv₁ v₂ _ hEq
          have hne₁ : v₁ ≠ w := (Finset.mem_erase.mp (Finset.mem_filter.mp hv₁).1).1
          have hm : v₁ ∈ ({w, v₂} : Finset (Fin N)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          rcases Finset.mem_insert.mp hm with rfl | h2
          · exact absurd rfl hne₁
          · exact Finset.mem_singleton.mp h2
        · intro e he
          obtain ⟨heH, hwe⟩ := Finset.mem_filter.mp he
          have hc1 : (e.erase w).card = 1 := by
            rw [Finset.card_erase_of_mem hwe, H.edge_card e heH]
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
          have hv_mem : v ∈ e.erase w := hv_eq ▸ Finset.mem_singleton_self v
          have hvw : v ≠ w := (Finset.mem_erase.mp hv_mem).1
          have he_eq : e = {w, v} := by rw [← Finset.insert_erase hwe, hv_eq]
          exact ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩, he_eq ▸ heH⟩, he_eq.symm⟩
    have hsum1 : (∑ w : Fin N, #(H.edges.filter (w ∈ ·))) = N * x.lam := by
      simp_rw [hw_inc, hdeg_w]
      simp
    have hsum2 : (∑ w : Fin N, #(H.edges.filter (w ∈ ·))) = 2 * H.edges.card := by
      conv_lhs => simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      have he2 : ∀ e ∈ H.edges, (∑ w : Fin N, if w ∈ e then 1 else 0) = 2 := fun e he ↦ by
        rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones]
        exact H.edge_card e he
      rw [Finset.sum_congr rfl he2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  exact ⟨hdeg_w, hlam_le, hhandshake⟩

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬p x)).card = s.card := by
  classical
  have hd : Disjoint (s.filter p) (s.filter (fun x ↦ ¬p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Vertex degree and list length of `deg2GraphPairs posAlpha (toFinUniform x.graph)`. -/
theorem regular_and_length_deg2GraphPairs (posAlpha : Bool) {k : ℕ} (hk : 2 < k)
    (x : RegularPartiteHypercliqueInstance 2 k) (hn : 1 ≤ x.n) :
    let N := k * x.n
    let H := toFinUniform x.graph
    let pairs := deg2GraphPairs posAlpha H
    (∀ w : Fin N,
      #(pairs.toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) =
        if posAlpha then x.lam else (N - 1) - x.lam) ∧
    pairs.length = if posAlpha then H.edges.card else (N * (N - 1)) / 2 - H.edges.card := by
  extract_lets N H pairs
  have hN : 0 < N := Nat.mul_pos (by omega) hn
  obtain ⟨hdeg_w, hlam_le, _⟩ := deg_toFinUniform_regular hk x hn
  refine ⟨fun w ↦ ?_, ?_⟩
  · have hbij : #(pairs.toFinset.filter fun p ↦ p.1 = w ∨ p.2 = w) =
        #((Finset.univ.erase w).filter fun v ↦
          (({w, v} : Finset (Fin N)) ∈ H.edges ↔ posAlpha = true)) := by
      refine Finset.card_bij (fun p _ ↦ if p.1 = w then p.2 else p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_in, h12⟩ := Finset.mem_filter.mp hp
        obtain ⟨hlt, hiff⟩ := (mem_deg2GraphPairs_toFinset posAlpha hN H p).mp hp_in
        have hne12 : p.1 ≠ p.2 := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        rcases h12 with h1 | h2
        · simp only [h1, ↓reduceIte]
          rw [h1] at hne12 hiff
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩, hiff⟩
        · have h1_ne : p.1 ≠ w := fun h1 ↦ hne12 (h1.trans h2.symm)
          simp only [h1_ne, ↓reduceIte]
          rw [h2, Finset.pair_comm] at hiff
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1_ne, Finset.mem_univ _⟩, hiff⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hp₁_in, h12₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp₂_in, h12₂⟩ := Finset.mem_filter.mp hp₂
        have _ := ((mem_deg2GraphPairs_toFinset posAlpha hN H p₁).mp hp₁_in).1
        have _ := ((mem_deg2GraphPairs_toFinset posAlpha hN H p₂).mp hp₂_in).1
        by_cases h1₁ : p₁.1 = w <;> by_cases h1₂ : p₂.1 = w
        · simp only [h1₁, h1₂, ↓reduceIte] at hEq
          exact Prod.ext (h1₁.trans h1₂.symm) hEq
        · have h2₂ : p₂.2 = w := h12₂.resolve_left h1₂
          simp only [h1₁, h1₂, ↓reduceIte] at hEq
          have v1 := congrArg Fin.val h1₁
          have v2 := congrArg Fin.val h2₂
          have ve := congrArg Fin.val hEq
          omega
        · have h2₁ : p₁.2 = w := h12₁.resolve_left h1₁
          simp only [h1₁, h1₂, ↓reduceIte] at hEq
          have v1 := congrArg Fin.val h2₁
          have v2 := congrArg Fin.val h1₂
          have ve := congrArg Fin.val hEq
          omega
        · have h2₁ : p₁.2 = w := h12₁.resolve_left h1₁
          have h2₂ : p₂.2 = w := h12₂.resolve_left h1₂
          simp only [h1₁, h1₂, ↓reduceIte] at hEq
          exact Prod.ext hEq (h2₁.trans h2₂.symm)
      · intro v hv
        obtain ⟨hvw, hv_iff⟩ := Finset.mem_filter.mp hv
        have hne : v ≠ w := (Finset.mem_erase.mp hvw).1
        rcases lt_trichotomy v.val w.val with hlt | hveq | hgt
        · refine ⟨(v, w), Finset.mem_filter.mpr ⟨(mem_deg2GraphPairs_toFinset posAlpha hN H _).mpr
            ⟨hlt, by rwa [Finset.pair_comm]⟩, Or.inr rfl⟩, ?_⟩
          simp [hne]
        · exact absurd (Fin.ext hveq) hne
        · refine ⟨(w, v), Finset.mem_filter.mpr ⟨(mem_deg2GraphPairs_toFinset posAlpha hN H _).mpr
            ⟨hgt, hv_iff⟩, Or.inl rfl⟩, ?_⟩
          simp
    rw [hbij]
    cases posAlpha
    · simp only [Bool.false_eq_true, iff_false]
      have hcard_er : (Finset.univ.erase w).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
      have hadd := card_filter_add_not (Finset.univ.erase w)
        (fun v ↦ ({w, v} : Finset (Fin N)) ∈ H.edges)
      rw [hdeg_w w, hcard_er] at hadd
      simp; omega
    · simp only [iff_true, ↓reduceIte]
      exact hdeg_w w
  · rw [← List.toFinset_card_of_nodup (nodup_deg2GraphPairs posAlpha H)]
    let ordAll := ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ).filter
      fun p : Fin N × Fin N ↦ p.1.val < p.2.val
    have hordAll_card : ordAll.card = N * (N - 1) / 2 := by
      have hbij2 : ordAll.card = ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
        refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          have hlt₁ := (Finset.mem_filter.mp hp₁).2
          have _ := (Finset.mem_filter.mp hp₂).2
          have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self _ _
          have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hm₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp hm₂ with h2 | h2
          · exact absurd (h1.trans h2.symm) fun h ↦ Nat.ne_of_lt hlt₁ (congrArg Fin.val h)
          · exact Prod.ext h1 (Finset.mem_singleton.mp h2)
          · have := congrArg Fin.val (Finset.mem_singleton.mp h1)
            have := congrArg Fin.val h2; omega
          · have := congrArg Fin.val (Finset.mem_singleton.mp h1)
            have := congrArg Fin.val (Finset.mem_singleton.mp h2); omega
        · intro e he
          obtain ⟨_, he2⟩ := Finset.mem_powersetCard.mp he
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
          rcases lt_trichotomy u.val v.val with hlt | hveq | hgt
          · exact ⟨(u, v), Finset.mem_filter.mpr ⟨by simp, hlt⟩, rfl⟩
          · exact absurd (Fin.ext hveq) huv
          · exact ⟨(v, u), Finset.mem_filter.mpr ⟨by simp, hgt⟩, Finset.pair_comm v u⟩
      rw [hbij2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_two_right]
    have hpos_card : #(ordAll.filter fun p ↦ ({p.1, p.2} : Finset (Fin N)) ∈ H.edges) =
        H.edges.card := by
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hlt₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have _ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self _ _
        have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hm₁ with h1 | h1 <;>
          rcases Finset.mem_insert.mp hm₂ with h2 | h2
        · exact absurd (h1.trans h2.symm) fun h ↦ Nat.ne_of_lt hlt₁ (congrArg Fin.val h)
        · exact Prod.ext h1 (Finset.mem_singleton.mp h2)
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1)
          have := congrArg Fin.val h2; omega
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1)
          have := congrArg Fin.val (Finset.mem_singleton.mp h2); omega
      · intro e he
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
        rcases lt_trichotomy u.val v.val with hlt | hveq | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp, hlt⟩, he⟩, rfl⟩
        · exact absurd (Fin.ext hveq) huv
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp, hgt⟩,
            by rwa [Finset.pair_comm]⟩, Finset.pair_comm v u⟩
    cases posAlpha
    · have hEq_set : pairs.toFinset =
          ordAll.filter (fun p ↦ ({p.1, p.2} : Finset (Fin N)) ∉ H.edges) := by
        ext p
        rw [mem_deg2GraphPairs_toFinset false hN H p]
        simp [ordAll]
      rw [hEq_set]
      have hadd := card_filter_add_not ordAll
        (fun p : Fin N × Fin N ↦ ({p.1, p.2} : Finset (Fin N)) ∈ H.edges)
      rw [hpos_card, hordAll_card] at hadd
      simp; omega
    · have hEq_set : pairs.toFinset =
          ordAll.filter (fun p ↦ ({p.1, p.2} : Finset (Fin N)) ∈ H.edges) := by
        ext p
        rw [mem_deg2GraphPairs_toFinset true hN H p]
        simp [ordAll]
      rw [hEq_set, hpos_card]; simp

/-- Bundled duplicate-free `CSPSetInstance F` associated to `x : RegularPartiteHypercliqueInstance 2
k`. -/
@[expose, simps inst] def deg2CSPSetInstance {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2)
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {k : ℕ} (x : RegularPartiteHypercliqueInstance 2 k) : CSPSetInstance F :=
  let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
  let posAlpha : Bool := decide (0 < symAlpha2 ψ)
  let pairs := deg2GraphPairs posAlpha (toFinUniform x.graph)
  { inst := { n := k * x.n, constraints := binSymConstraints idx₀ σ pairs }
    nodup := nodup_binSymConstraints hdeg (nodup_deg2GraphPairs posAlpha _)
      (ord_deg2GraphPairs posAlpha _) }

/-- Exact `k`-clique threshold characterization for `maxCSPVal k (deg2CSPSetInstance ...)`. -/
theorem maxCSPVal_deg2CSPSetInstance_iff {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2)
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {k : ℕ} (hk : 2 < k) (x : RegularPartiteHypercliqueInstance 2 k) (hn : 1 ≤ x.n) :
    let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
    let posAlpha : Bool := decide (0 < symAlpha2 ψ)
    let N := k * x.n
    let H := toFinUniform x.graph
    let r_deg := if posAlpha then x.lam else (N - 1) - x.lam
    let m_pairs := if posAlpha then H.edges.card else (N * (N - 1)) / 2 - H.edges.card
    let τ : ℤ := (if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
      symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) + symGamma2 ψ * (m_pairs : ℤ)
    (τ ≤ (maxCSPVal k (deg2CSPSetInstance idx₀ σ hdeg x).inst : ℤ) ↔
      x.graph.HasPartiteClique) := by
  extract_lets ψ posAlpha N H r_deg m_pairs τ
  have hN : 0 < N := Nat.mul_pos (by omega) hn
  have hkN : k ≤ N := Nat.le_mul_of_pos_right k hn
  obtain ⟨hreg, hlen⟩ := regular_and_length_deg2GraphPairs posAlpha hk x hn
  let pairs := deg2GraphPairs posAlpha H
  have hiff := maxCSPVal_binSymPairs_iff idx₀ σ hdeg (r_deg := r_deg) hkN
    (nodup_deg2GraphPairs posAlpha H) (ord_deg2GraphPairs posAlpha H) hreg
  have hτ_eq : ((if 0 < symAlpha2 ψ then (k.choose 2 : ℤ) * symAlpha2 ψ else 0) +
      symBeta2 ψ * (k : ℤ) * (r_deg : ℤ) + symGamma2 ψ * (pairs.length : ℤ)) = τ := by
    dsimp only [pairs] at hlen ⊢
    rw [hlen]
  change _ ∧ (_ ≤ (maxCSPVal k (deg2CSPSetInstance idx₀ σ hdeg x).inst : ℤ) ↔ _) at hiff
  rw [hτ_eq] at hiff
  rw [hiff.2]
  have hclq_equiv :
      (∃ S : Finset (Fin N), S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, u.val < v.val → ({u, v} : Finset (Fin N)) ∈ H.edges) ↔
      x.graph.HasPartiteClique := by
    rw [← x.graph.hasClique_iff_hasPartiteClique (by decide) (by omega),
      ← UniformHypergraph.cliqueCount_pos_iff_hasClique, ← cliqueCount_toFinUniform x.graph k,
      UniformHypergraph.cliqueCount_pos_iff_hasClique]
    constructor
    · rintro ⟨S, hScard, hS⟩
      refine ⟨S, hScard, fun e heS he2 ↦ ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      rcases lt_trichotomy u.val v.val with hlt | hveq | hgt
      · exact hS u (heS (by simp)) v (heS (by simp)) hlt
      · exact absurd (Fin.ext hveq) huv
      · rw [Finset.pair_comm]; exact hS v (heS (by simp)) u (heS (by simp)) hgt
    · rintro ⟨S, hScard, hS⟩
      refine ⟨S, hScard, fun u hu v hv huv ↦ hS {u, v} ?_
        (Finset.card_pair fun h ↦ Nat.ne_of_lt huv (congrArg Fin.val h))⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu
      · rw [Finset.mem_singleton.mp hz']; exact hv
  rw [← hclq_equiv]
  by_cases hpos : 0 < symAlpha2 ψ
  · have hpa : posAlpha = true := decide_eq_true hpos
    rw [ite_eq_left hpos]
    refine ⟨fun ⟨S, hScard, hS⟩ ↦ ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩,
      fun ⟨S, hScard, hS⟩ ↦ ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩⟩
    · have hm := (mem_deg2GraphPairs_toFinset posAlpha hN H (u, v)).mp (hS u hu v hv huv)
      rw [hpa] at hm; exact hm.2.mpr rfl
    · refine (mem_deg2GraphPairs_toFinset posAlpha hN H (u, v)).mpr ⟨huv, ?_⟩
      rw [hpa]; simp [hS u hu v hv huv]
  · have hpa : posAlpha = false := decide_eq_false hpos
    rw [ite_eq_right hpos]
    refine ⟨fun ⟨S, hScard, hS⟩ ↦ ⟨S, hScard, fun u hu v hv huv ↦ ?_⟩,
      fun ⟨S, hScard, hS⟩ ↦ ⟨S, hScard, fun u hu v hv huv hmem ↦ ?_⟩⟩
    · by_contra hnotH
      refine hS u hu v hv huv ((mem_deg2GraphPairs_toFinset posAlpha hN H (u, v)).mpr ⟨huv, ?_⟩)
      rw [hpa]; simp [hnotH]
    · have hm := (mem_deg2GraphPairs_toFinset posAlpha hN H (u, v)).mp hmem
      rw [hpa] at hm
      simp only [Bool.false_eq_true, iff_false] at hm
      exact hm.2 (hS u hu v hv huv)

/-! ### 2. `O(N^2)` Word-RAM Emitter for `deg2CSPSetInstance` -/

private def deg2SrcReg {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) (i : ℕ) : Fin 24 :=
  if _hi0 : i = 0 then 15
  else if h1 : i < (F[idx₀]).arity + 1 then
    if (σ ⟨i - 1, by omega⟩).val = 0 then 22 else 23
  else if _hi_mid : i = (F[idx₀]).arity + 1 then 15
  else if h2 : i < 2 * ((F[idx₀]).arity + 1) then
    if (σ ⟨i - ((F[idx₀]).arity + 2), by omega⟩).val = 0 then 23 else 22
  else 15

private def deg2PairWords {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N : ℕ} (p : Fin N × Fin N) : List ℕ :=
  let encC (c : CSPConstraint F N) : List ℕ :=
    c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx]).arity ↦ (c.vars j).val)
  encC (mkBinConstraint idx₀ σ p.1 p.2) ++ encC (mkBinConstraint idx₀ σ p.2 p.1)

private lemma ofFn_deg2SrcReg_eq {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) {N : ℕ} (p : Fin N × Fin N) (s : Data 24)
    (h15 : s.regs 15 = idx₀.val)
    (h22 : s.regs 22 = p.1.val)
    (h23 : s.regs 23 = p.2.val) :
    (List.ofFn fun i : Fin (2 * ((F[idx₀]).arity + 1)) ↦ s.regs (deg2SrcReg idx₀ σ i.val)) =
      deg2PairWords idx₀ σ p := by
  have hlen : (deg2PairWords idx₀ σ p).length = 2 * ((F[idx₀]).arity + 1) := by
    dsimp only [deg2PairWords]
    simp [List.length_ofFn]; omega
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi1 hi_pw ↦ ?_
  rw [List.getElem_ofFn]
  have hi2 : i < 2 * ((F[idx₀]).arity + 1) := by rw [List.length_ofFn] at hi1; exact hi1
  let L1 : List ℕ := idx₀.val :: List.ofFn (fun j : Fin (F[idx₀]).arity ↦
    ((![p.1, p.2] : Fin 2 → Fin N) (σ j)).val)
  let L2 : List ℕ := idx₀.val :: List.ofFn (fun j : Fin (F[idx₀]).arity ↦
    ((![p.2, p.1] : Fin 2 → Fin N) (σ j)).val)
  have hpw_eq : deg2PairWords idx₀ σ p = L1 ++ L2 := rfl
  have hleft_len : L1.length = (F[idx₀]).arity + 1 := by simp [L1]
  have hi_app : i < (L1 ++ L2).length := hpw_eq ▸ hi_pw
  have hrhs : (deg2PairWords idx₀ σ p)[i]'hi_pw = (L1 ++ L2)[i]'hi_app := rfl
  rw [hrhs]
  dsimp only [deg2SrcReg]
  by_cases hi0 : i = 0
  · subst hi0; simp [L1, h15]
  · by_cases h1 : i < (F[idx₀]).arity + 1
    · rw [dite_eq_right hi0, dite_eq_left h1,
        List.getElem_append_left (by rw [hleft_len]; exact h1)]
      rcases i with _ | j
      · exact absurd rfl hi0
      · simp only [L1, Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_ofFn]
        cases hσ : σ ⟨j, by omega⟩ with | mk v hv =>
        rcases v with _ | _ | v
        · simp [h22]
        · simp [h23]
        · omega
    · rw [dite_eq_right hi0, dite_eq_right h1,
        List.getElem_append_right (by rw [hleft_len]; omega)]
      by_cases hi_mid : i = (F[idx₀]).arity + 1
      · simp [hi_mid, hleft_len, L2, h15]
      · rw [dite_eq_right hi_mid, dite_eq_left hi2]
        have hsub : i - ((F[idx₀]).arity + 1) = (i - ((F[idx₀]).arity + 2)) + 1 := by omega
        simp only [hleft_len, hsub, L2, List.getElem_cons_succ, List.getElem_ofFn]
        cases hσ : σ ⟨i - ((F[idx₀]).arity + 2), by omega⟩ with | mk v hv =>
        rcases v with _ | _ | v
        · simp [h23]
        · simp [h22]
        · omega

/-- Deterministic `O(N^2)` `Code .standard 24` routine transforming `encodePartiteHypergraph x.n
x.graph` (`1 ≤ x.n`) into `encodeCSPInstance (deg2CSPSetInstance idx₀ σ hdeg x).inst` at `r6`,
with clean memory bound in `r19`. -/
noncomputable def deg2EmitCode {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) (posAlpha : Bool) : Code .standard 24 :=
  let r₀ := (F[idx₀]).arity
  let W := 2 * (r₀ + 1)
  let setup : Code .standard 24 :=
    .seq (.op (.const 14 (if posAlpha then 1 else 0))) <|
    .seq (.op (.const 15 idx₀.val)) <|
    .seq (.op (.bin .add 17 6 10)) <|
    .seq (.op (.store 17 0)) <|
    .seq (.op (.const 17 3)) <|
    .seq (.op (.bin .add 7 6 17)) <|
    .seq (.op (.const 8 0)) <|
    .op (.const 9 0)
  let body : Code .standard 24 :=
    .seq (.op (.bin .div 22 9 0)) <|
    .seq (.op (.bin .mod 23 9 0)) <|
    .seq (.branch (.lt 22 23)
      (.seq (adjTableQueryCode 2) <|
       .branch (.eq 16 14)
         (.seq (storeTupleCode 7 10 (deg2SrcReg idx₀ σ) W)
           (.op (.bin .add 8 8 10)))
         (.op (.copy 0 0)))
      (.op (.copy 0 0))) <|
    .op (.bin .add 9 9 10)
  let finish : Code .standard 24 :=
    .seq (.op (.const 17 2)) <|
    .seq (.op (.bin .mul 13 17 8)) <|
    .seq (.op (.bin .add 18 6 17)) <|
    .seq (.op (.store 18 13)) <|
    .seq (.op (.const 17 W)) <|
    .seq (.op (.bin .mul 17 17 8)) <|
    .seq (.op (.const 18 2)) <|
    .seq (.op (.bin .add 17 18 17)) <|
    .seq (.op (.store 6 17)) <|
    .op (.bin .add 19 7 18)
  .seq (adjTableLoadCode 2) (.seq setup (.seq (.loop (.lt 9 3) body) finish))

private lemma exec_deg2EmitStep {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2) (posAlpha : Bool)
    {N w : ℕ} (hN : 0 < N) (H : TauCeti.UniformHypergraph 2 (Fin N))
    (q0 : Data 24)
    (hq0_adj : ∀ u : Fin 2 → Fin N,
      q0.mem (6 + 2 * H.edges.card + listBaseCode N (List.ofFn fun r : Fin 2 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ H.edges then 1 else 0)
    (hfit : Fits w (6 + 2 * H.edges.card + N ^ 2 + 9 +
      2 * ((F[idx₀]).arity + 1) * N ^ 2 + idx₀.val)) :
    let r₀ := (F[idx₀]).arity
    let W := 2 * (r₀ + 1)
    let baseTbl := 6 + 2 * H.edges.card
    let outBase := baseTbl + N ^ 2 + 4
    let prefCodes (c : ℕ) : List ℕ := (List.range c).filter (deg2ValidCode posAlpha hN H)
    let prefWords (c : ℕ) : List ℕ :=
      ((prefCodes c).map (deg2PairOfCode hN)).flatMap (deg2PairWords idx₀ σ)
    let P (c : ℕ) (y : Data 24) : Prop :=
      c ≤ N ^ 2 ∧
      y.regs 0 = N ∧ y.regs 2 = baseTbl ∧
      y.regs 3 = N ^ 2 ∧ y.regs 6 = outBase ∧
      y.regs 7 = outBase + 3 + (prefWords c).length ∧
      y.regs 8 = (prefCodes c).length ∧
      y.regs 9 = c ∧ y.regs 10 = 1 ∧
      y.regs 14 = (if posAlpha then 1 else 0) ∧
      y.regs 15 = idx₀.val ∧
      (∀ a < outBase, y.mem a = q0.mem a) ∧
      y.mem (outBase + 1) = N ∧
      (∀ (idx : ℕ) (hidx : idx < (prefWords c).length),
        y.mem (outBase + 3 + idx) = (prefWords c)[idx]'hidx) ∧
      ∀ a ≥ outBase + 3 + (prefWords c).length, y.mem a = 0
    let T_body := 20 + 2 * W
    ∀ y : Data 24, P (y.regs 9) y → y.regs 9 < N ^ 2 →
      ∃ z : Data 24,
        ExecWithin w
          (.seq (.op (.bin .div 22 9 0)) <|
           .seq (.op (.bin .mod 23 9 0)) <|
           .seq (.branch (.lt 22 23)
             (.seq (adjTableQueryCode 2) <|
              .branch (.eq 16 14)
                (.seq (storeTupleCode 7 10 (deg2SrcReg idx₀ σ) W)
                  (.op (.bin .add 8 8 10)))
                (.op (.copy 0 0)))
             (.op (.copy 0 0))) <|
           .op (.bin .add 9 9 10)) y z T_body ∧
        P (y.regs 9 + 1) z ∧ z.regs 9 = y.regs 9 + 1 := by
  extract_lets r₀ W baseTbl outBase prefCodes prefWords P T_body
  have hbd : ∀ v ≤ 6 + 2 * H.edges.card + N ^ 2 + 9 + W * N ^ 2 + idx₀.val, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  have hpw_len : ∀ c, (prefWords c).length = W * (prefCodes c).length := fun c ↦ by
    dsimp only [prefWords]
    rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ W) (fun p _ ↦ by
      dsimp only [deg2PairWords, W, r₀]; simp [List.length_ofFn]; omega),
      List.map_const', List.sum_replicate, List.length_map, smul_eq_mul, Nat.mul_comm]
  intro y hy hc_lt
  set c := y.regs 9
  obtain ⟨_, hy0, hy2, hy3, hy6, hy7, hy8, _, hy10, hy14, hy15, hymem_pre, hymem_1,
    hymem_words, hymem_zero⟩ := hy
  have hpc_le : (prefCodes c).length < N ^ 2 :=
    lt_of_le_of_lt ((List.length_filter_le _ _).trans (by simp)) hc_lt
  have hdiv_lt : c / N < N := Nat.div_lt_of_lt_mul (by rwa [← sq])
  have hmod_lt : c % N < N := Nat.mod_lt c hN
  let uFin : Fin N := ⟨c / N, hdiv_lt⟩
  let vFin : Fin N := ⟨c % N, hmod_lt⟩
  have hpair_c : deg2PairOfCode hN c = (uFin, vFin) :=
    Prod.ext (Fin.ext (Nat.mod_eq_of_lt hdiv_lt)) rfl
  let y1 := y.set 22 uFin.val
  let y2 := y1.set 23 vFin.val
  have ey1 : ExecWithin w (.op (.bin .div 22 9 0)) y y1 1 :=
    exec_bin' .div 22 9 0 y uFin.val (by rw [BinOp.eval, hy0])
      (hbd uFin.val (by have := uFin.isLt; have := Nat.le_self_pow (by decide : 2 ≠ 0) N; omega))
  have ey2 : ExecWithin w (.op (.bin .mod 23 9 0)) y1 y2 1 :=
    exec_bin' .mod 23 9 0 y1 vFin.val
      (by simp only [y1, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 24) ≠ 22),
        Function.update_of_ne (by decide : (0 : Fin 24) ≠ 22), BinOp.eval, hy0, c, vFin])
      (hbd vFin.val (by have := vFin.isLt; have := Nat.le_self_pow (by decide : 2 ≠ 0) N; omega))
  have hy2_low : ∀ r : Fin 24, r.val < 22 → y2.regs r = y.regs r := fun r hr ↦ by
    have h23 : r ≠ 23 := fun e ↦ by subst e; simp at hr
    have h22 : r ≠ 22 := fun e ↦ by subst e; simp at hr
    simp [y2, y1, Function.update_of_ne h23, Function.update_of_ne h22]
  by_cases hlt_uv : uFin.val < vFin.val
  · have hc_uv : Cond.Holds (.lt 22 23) y2 := by
      simp [Cond.holds_lt, y2, y1, hlt_uv]
    let uTuple : Fin 2 → Fin N := ![uFin, vFin]
    have himg_uv : Finset.univ.image uTuple = ({uFin, vFin} : Finset (Fin N)) := by
      ext z; simp [uTuple, Fin.exists_fin_two, eq_comm]
    obtain ⟨y3, ey3, hy3_mem, hy3_16, hy3_f⟩ :=
      exec_adjTableQueryCode (h := 2) (w := w) (baseTbl := baseTbl) hN H uTuple y2
        ((hy2_low 0 (by decide)).trans hy0)
        ((hy2_low 2 (by decide)).trans hy2)
        (fun r ↦ by fin_cases r <;> simp [y2, y1, uTuple])
        (fun v ↦ by
          have hv_lt : listBaseCode N (List.ofFn fun r : Fin 2 ↦ (v r).val) < N ^ 2 := by
            have hl : (List.ofFn fun r : Fin 2 ↦ (v r).val).length = 2 := List.length_ofFn
            conv => rhs; rw [← hl]
            refine listBaseCode_lt_pow hN fun d hd ↦ ?_
            obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hd; exact (v r).isLt
          simp only [y2, y1, Data.set_mem]
          rw [hymem_pre _ (by dsimp only [outBase]; omega)]
          exact hq0_adj v)
        (hbd (baseTbl + N ^ 2) (by dsimp only [baseTbl]; omega))
    rw [himg_uv] at hy3_16
    have hy3_keep : ∀ (r : Fin 24), r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 22 → r ≠ 23 →
        y3.regs r = y.regs r := fun r h12 h16 h17 h22 h23 ↦ by
      rw [hy3_f r h12 h16 h17]
      simp [y2, y1, Function.update_of_ne h23, Function.update_of_ne h22]
    have hy3_14 : y3.regs 14 = (if posAlpha then 1 else 0) :=
      (hy3_keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy14
    by_cases hmatch : (({uFin, vFin} : Finset (Fin N)) ∈ H.edges ↔ posAlpha = true)
    · have hvalid_c : deg2ValidCode posAlpha hN H c = true := by
        simp only [deg2ValidCode, hpair_c, Nat.mod_eq_of_lt hdiv_lt, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨hlt_uv, ?_⟩
        rcases posAlpha with _ | _
        · simp only [beq_false, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          exact mt hmatch.mp (by decide)
        · simp only [beq_true, decide_eq_true_eq]
          exact hmatch.mpr rfl
      have hc_eq16 : Cond.Holds (.eq 16 14) y3 := by
        have hm16 : y3.regs 16 = if ({uFin, vFin} : Finset (Fin N)) ∈ H.edges then 1 else 0 :=
          hy3_16
        rw [Cond.holds_eq, hm16, hy3_14]
        rcases posAlpha with _ | _
        · have hnot : ({uFin, vFin} : Finset (Fin N)) ∉ H.edges := mt hmatch.mp (by decide)
          simp [hnot]
        · have hin : ({uFin, vFin} : Finset (Fin N)) ∈ H.edges := hmatch.mpr rfl
          simp [hin]
      have hy3_7 : y3.regs 7 = outBase + 3 + (prefWords c).length :=
        (hy3_keep 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy7
      have hy3_10 : y3.regs 10 = 1 :=
        (hy3_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy10
      have hsrc_ne7 : ∀ i < W, (7 : Fin 24) ≠ deg2SrcReg idx₀ σ i := fun i _ ↦ by
        dsimp only [deg2SrcReg]
        split_ifs <;> decide
      obtain ⟨y4, ey4, hy4_7, hy4_in, hy4_out, hy4_f⟩ :=
        exec_storeTupleCode (w := w) 7 10 (deg2SrcReg idx₀ σ) W y3
          (by decide) hsrc_ne7 hy3_10
          (by rw [hy3_7, hpw_len]
              have : W * ((prefCodes c).length + 1) ≤ W * N ^ 2 :=
                Nat.mul_le_mul_left W (Nat.succ_le_of_lt hpc_le)
              rw [Nat.mul_add, Nat.mul_one] at this
              exact hbd _ (by dsimp only [outBase, baseTbl]; omega))
      have hy4_8 : y4.regs 8 = (prefCodes c).length :=
        (hy4_f 8 (by decide)).trans
          ((hy3_keep 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy8)
      have hy4_10 : y4.regs 10 = 1 :=
        (hy4_f 10 (by decide)).trans hy3_10
      let y5 := y4.set 8 ((prefCodes c).length + 1)
      have ey5 : ExecWithin w (.op (.bin .add 8 8 10)) y4 y5 1 :=
        exec_bin' .add 8 8 10 y4 ((prefCodes c).length + 1) (by simp [BinOp.eval, hy4_8, hy4_10])
          (hbd _ (by omega))
      let z := y5.set 9 (c + 1)
      have hy5_9 : y5.regs 9 = c := by
        simp only [y5, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 24) ≠ 8)]
        exact (hy4_f 9 (by decide)).trans
          (hy3_keep 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      have ez : ExecWithin w (.op (.bin .add 9 9 10)) y5 z 1 :=
        exec_bin' .add 9 9 10 y5 (c + 1) (by rw [BinOp.eval, hy5_9]; simp [y5, hy4_10])
          (hbd (c + 1) (by omega))
      obtain ⟨nSt, hnSt, eSt⟩ := ey4.seq ey5
      obtain ⟨nQ, hnQ, eQ⟩ := ey3.seq ⟨nSt + 1, le_rfl, .branch_pos hc_eq16 eSt⟩
      have hpc_next : prefCodes (c + 1) = prefCodes c ++ [c] := by
        dsimp only [prefCodes]
        rw [List.range_succ, List.filter_append, List.filter_cons, ite_eq_left hvalid_c,
          List.filter_nil]
      have hpw_next : prefWords (c + 1) = prefWords c ++ deg2PairWords idx₀ σ (uFin, vFin) := by
        dsimp only [prefWords]
        rw [hpc_next, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, hpair_c]
      have hchunk_eq : (List.ofFn fun i : Fin W ↦ y3.regs (deg2SrcReg idx₀ σ i.val)) =
          deg2PairWords idx₀ σ (uFin, vFin) :=
        ofFn_deg2SrcReg_eq idx₀ σ (uFin, vFin) y3
          ((hy3_keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy15)
          ((hy3_f 22 (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)).trans
            (by simp [y2, y1]))
          ((hy3_f 23 (fun e ↦ by cases e) (fun e ↦ by cases e) (fun e ↦ by cases e)).trans
            (by simp [y2]))
      have hchunk_len : (deg2PairWords idx₀ σ (uFin, vFin)).length = W := by
        rw [← hchunk_eq, List.length_ofFn]
      have hz_keep : ∀ r : Fin 24, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 → r ≠ 16 → r ≠ 17 →
          r ≠ 22 → r ≠ 23 → z.regs r = y.regs r := fun r h7 h8 h9 h12 h16 h17 h22 h23 ↦ by
        simp only [z, y5, Data.set_regs, Function.update_of_ne h9, Function.update_of_ne h8]
        rw [hy4_f r h7]
        exact hy3_keep r h12 h16 h17 h22 h23
      have hy3_mem_y : y3.mem = y.mem := by simp [hy3_mem, y2, y1]
      refine ⟨z,
        ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2
            (ExecWithin.seq ⟨nQ + 1, le_rfl, .branch_pos hc_uv eQ⟩ ez)))
          (by dsimp only [T_body]; omega),
        ⟨Nat.succ_le_of_lt hc_lt,
          (hz_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy0,
          (hz_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy2,
          (hz_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy3,
          (hz_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy6,
          by
            simp only [z, y5, Data.set_regs, Function.update_of_ne (by decide : (7 : Fin 24) ≠ 9),
              Function.update_of_ne (by decide : (7 : Fin 24) ≠ 8)]
            rw [hy4_7, hy3_7, hpw_next, List.length_append, hchunk_len, Nat.add_assoc],
          by simp [z, y5, hpc_next],
          by simp [z],
          (hz_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy10,
          (hz_keep 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy14,
          (hz_keep 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy15,
          fun a ha ↦ by
            simp only [z, y5, Data.set_mem]
            rw [hy4_out a (by rw [hy3_7]; omega), hy3_mem_y]; exact hymem_pre a ha,
          by simp only [z, y5, Data.set_mem]
             rw [hy4_out _ (by rw [hy3_7]; omega), hy3_mem_y]; exact hymem_1,
          fun idx hidx ↦ ?_,
          fun a ha ↦ ?_⟩,
        by simp [z]⟩
      · simp only [z, y5, Data.set_mem]
        simp only [hpw_next, List.length_append, hchunk_len] at hidx
        by_cases hlt_old : idx < (prefWords c).length
        · rw [hy4_out _ (by rw [hy3_7]; omega), hy3_mem_y, hymem_words idx hlt_old]
          simp [hpw_next, List.getElem_append_left hlt_old]
        · have hj_lt : idx - (prefWords c).length < W := by omega
          have haddr : outBase + 3 + idx = y3.regs 7 + (idx - (prefWords c).length) :=
            by rw [hy3_7]; omega
          rw [haddr, hy4_in _ hj_lt]
          have hget_chunk := congrArg (fun L : List ℕ ↦ L[idx - (prefWords c).length]?) hchunk_eq
          rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj_lt),
            List.getElem?_eq_getElem (by rw [hchunk_len]; exact hj_lt), List.getElem_ofFn]
            at hget_chunk
          simp only [hpw_next, List.getElem_append_right (Nat.le_of_not_lt hlt_old)]
          exact Option.some.inj hget_chunk
      · simp only [z, y5, Data.set_mem]
        simp only [hpw_next, List.length_append, hchunk_len] at ha
        rw [hy4_out a (by rw [hy3_7]; omega), hy3_mem_y]
        exact hymem_zero a (by omega)
    · have hvalid_c : deg2ValidCode posAlpha hN H c = false := by
        simp only [deg2ValidCode, hpair_c, Nat.mod_eq_of_lt hdiv_lt]
        cases posAlpha <;> simp at hmatch ⊢ <;> simp [hmatch]
      have hc_eq16 : ¬Cond.Holds (.eq 16 14) y3 := by
        have hm16 : y3.regs 16 = if ({uFin, vFin} : Finset (Fin N)) ∈ H.edges then 1 else 0 :=
          hy3_16
        rw [Cond.holds_eq, hm16, hy3_14]
        cases posAlpha <;> simp at hmatch ⊢ <;> simp [hmatch]
      let y5 := y3.set 0 (y3.regs 0)
      obtain ⟨nQ, hnQ, eQ⟩ := ey3.seq ⟨1 + 2, le_rfl, .branch_neg hc_eq16 Exec.copy⟩
      let z := y5.set 9 (c + 1)
      have hy5_9 : y5.regs 9 = c := by
        simp only [y5, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 24) ≠ 0)]
        exact hy3_keep 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hy5_10 : y5.regs 10 = 1 := by
        simp only [y5, Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 24) ≠ 0)]
        exact (hy3_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hy10
      have ez : ExecWithin w (.op (.bin .add 9 9 10)) y5 z 1 :=
        exec_bin' .add 9 9 10 y5 (c + 1) (by rw [BinOp.eval, hy5_9, hy5_10])
          (hbd (c + 1) (by omega))
      have hpc_next : prefCodes (c + 1) = prefCodes c := by
        dsimp only [prefCodes]
        rw [List.range_succ, List.filter_append, List.filter_cons, hvalid_c]
        simp
      have hpw_next : prefWords (c + 1) = prefWords c := by dsimp only [prefWords]; rw [hpc_next]
      have hz_keep : ∀ r : Fin 24, r ≠ 9 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 22 →
          r ≠ 23 → z.regs r = y.regs r := fun r h9 h12 h16 h17 h22 h23 ↦ by
        simp only [z, Data.set_regs, Function.update_of_ne h9, y5]
        by_cases hr0 : r = 0
        · subst hr0; simp [hy3_keep 0 h12 h16 h17 h22 h23]
        · simp [Function.update_of_ne hr0, hy3_keep r h12 h16 h17 h22 h23]
      have hz_mem : z.mem = y.mem := by simp [z, y5, hy3_mem, y2, y1]
      refine ⟨z,
        ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2
            (ExecWithin.seq ⟨nQ + 1, le_rfl, .branch_pos hc_uv eQ⟩ ez)))
          (by dsimp only [T_body]; omega),
        ⟨Nat.succ_le_of_lt hc_lt,
          (hz_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy0,
          (hz_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy2,
          (hz_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy3,
          (hz_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy6,
          by rw [hpw_next]; exact (hz_keep 7 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy7,
          by rw [hpc_next]; exact (hz_keep 8 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hy8,
          by simp [z],
          (hz_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy10,
          (hz_keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy14,
          (hz_keep 15 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hy15,
          fun a ha ↦ by rw [hz_mem]; exact hymem_pre a ha,
          by rw [hz_mem]; exact hymem_1,
          fun idx hidx ↦ by rw [hz_mem]; simp only [hpw_next] at hidx ⊢; exact hymem_words idx hidx,
          fun a ha ↦ by rw [hz_mem]; simp only [hpw_next] at ha; exact hymem_zero a ha⟩,
        by simp [z]⟩
  · have hc_uv : ¬Cond.Holds (.lt 22 23) y2 := by
      simp [Cond.holds_lt, y2, y1, hlt_uv]
    have hvalid_c : deg2ValidCode posAlpha hN H c = false := by
      simp only [deg2ValidCode, Nat.mod_eq_of_lt hdiv_lt]
      have hf : decide (c / N < c % N) = false := decide_eq_false hlt_uv
      simp [hf]
    let y5 := y2.set 0 (y2.regs 0)
    let z := y5.set 9 (c + 1)
    have hy5_9 : y5.regs 9 = c := by
      simp only [y5, Data.set_regs, Function.update_of_ne (by decide : (9 : Fin 24) ≠ 0)]
      exact hy2_low 9 (by decide)
    have hy5_10 : y5.regs 10 = 1 := by
      simp only [y5, Data.set_regs, Function.update_of_ne (by decide : (10 : Fin 24) ≠ 0)]
      exact (hy2_low 10 (by decide)).trans hy10
    have ez : ExecWithin w (.op (.bin .add 9 9 10)) y5 z 1 :=
      exec_bin' .add 9 9 10 y5 (c + 1) (by rw [BinOp.eval, hy5_9, hy5_10])
        (hbd (c + 1) (by omega))
    have hpc_next : prefCodes (c + 1) = prefCodes c := by
      dsimp only [prefCodes]
      rw [List.range_succ, List.filter_append, List.filter_cons, hvalid_c]
      simp
    have hpw_next : prefWords (c + 1) = prefWords c := by dsimp only [prefWords]; rw [hpc_next]
    have hz_low : ∀ r : Fin 24, r.val < 22 → r ≠ 9 → z.regs r = y.regs r := fun r hr h9 ↦ by
      simp only [z, Data.set_regs, Function.update_of_ne h9, y5]
      by_cases hr0 : r = 0
      · subst hr0; simp [hy2_low 0 (by decide)]
      · rw [Function.update_of_ne hr0]
        exact hy2_low r hr
    have hz_mem : z.mem = y.mem := by simp [z, y5, y2, y1]
    refine ⟨z,
      ExecWithin.mono
        (ExecWithin.seq ey1 (ExecWithin.seq ey2
          (ExecWithin.seq ⟨1 + 2, le_rfl, .branch_neg hc_uv Exec.copy⟩ ez)))
        (by dsimp only [T_body]; omega),
      ⟨Nat.succ_le_of_lt hc_lt,
        (hz_low 0 (by decide) (by decide)).trans hy0,
        (hz_low 2 (by decide) (by decide)).trans hy2,
        (hz_low 3 (by decide) (by decide)).trans hy3,
        (hz_low 6 (by decide) (by decide)).trans hy6,
        by rw [hpw_next]; exact (hz_low 7 (by decide) (by decide)).trans hy7,
        by rw [hpc_next]; exact (hz_low 8 (by decide) (by decide)).trans hy8,
        by simp [z],
        (hz_low 10 (by decide) (by decide)).trans hy10,
        (hz_low 14 (by decide) (by decide)).trans hy14,
        (hz_low 15 (by decide) (by decide)).trans hy15,
        fun a ha ↦ by rw [hz_mem]; exact hymem_pre a ha,
        by rw [hz_mem]; exact hymem_1,
        fun idx hidx ↦ by rw [hz_mem]; simp only [hpw_next] at hidx ⊢; exact hymem_words idx hidx,
        fun a ha ↦ by rw [hz_mem]; simp only [hpw_next] at ha; exact hymem_zero a ha⟩,
      by simp [z]⟩

private lemma exec_deg2EmitFinish {w W outBase p_cnt : ℕ}
    (prefW : List ℕ) (rF : Data 24)
    (hW_ge2 : 2 ≤ W)
    (hpw_eq : prefW.length = W * p_cnt)
    (hrF_6 : rF.regs 6 = outBase)
    (hrF_7 : rF.regs 7 = outBase + 3 + prefW.length)
    (hrF_8 : rF.regs 8 = p_cnt)
    (hfit : Fits w (outBase + 5 + W * p_cnt + W)) :
    ∃ y : Data 24,
      ExecWithin w
        (.seq (.op (.const 17 2)) <|
         .seq (.op (.bin .mul 13 17 8)) <|
         .seq (.op (.bin .add 18 6 17)) <|
         .seq (.op (.store 18 13)) <|
         .seq (.op (.const 17 W)) <|
         .seq (.op (.bin .mul 17 17 8)) <|
         .seq (.op (.const 18 2)) <|
         .seq (.op (.bin .add 17 18 17)) <|
         .seq (.op (.store 6 17)) <|
         .op (.bin .add 19 7 18)) rF y 10 ∧
      y.regs 6 = outBase ∧
      y.regs 19 = outBase + 3 + prefW.length + 2 ∧
      y.mem outBase = 2 + W * p_cnt ∧
      y.mem (outBase + 2) = 2 * p_cnt ∧
      ∀ a, a ≠ outBase → a ≠ outBase + 2 → y.mem a = rF.mem a := by
  have hbd : ∀ v ≤ outBase + 5 + W * p_cnt + W, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have h2p_le : 2 * p_cnt ≤ W * p_cnt := Nat.mul_le_mul_right p_cnt hW_ge2
  let f1 := rF.set 17 2
  let f2 := f1.set 13 (2 * p_cnt)
  let f3 := f2.set 18 (outBase + 2)
  let f4 := f3.write (outBase + 2) (2 * p_cnt)
  let f5 := f4.set 17 W
  let f6 := f5.set 17 (W * p_cnt)
  let f7 := f6.set 18 2
  let f8 := f7.set 17 (2 + W * p_cnt)
  let f9 := f8.write outBase (2 + W * p_cnt)
  let y := f9.set 19 (outBase + 3 + prefW.length + 2)
  have ef1 : ExecWithin (B := .standard) w (.op (.const 17 2)) rF f1 1 :=
    ExecWithin.const hf2
  have ef2 : ExecWithin w (.op (.bin .mul 13 17 8)) f1 f2 1 :=
    exec_bin' .mul 13 17 8 f1 (2 * p_cnt) (by simp [f1, BinOp.eval, hrF_8])
      (hbd (2 * p_cnt) (by omega))
  have ef3 : ExecWithin w (.op (.bin .add 18 6 17)) f2 f3 1 :=
    exec_bin' .add 18 6 17 f2 (outBase + 2) (by simp [f2, f1, BinOp.eval, hrF_6])
      (hbd (outBase + 2) (by omega))
  have ef4 : ExecWithin (B := .standard) w (.op (.store 18 13)) f3 f4 1 :=
    exec_store' 18 13 f3 (outBase + 2) (2 * p_cnt) (by simp [f3]) (by simp [f3, f2])
  have ef5 : ExecWithin (B := .standard) w (.op (.const 17 W)) f4 f5 1 :=
    ExecWithin.const (hbd W (by omega))
  have ef6 : ExecWithin w (.op (.bin .mul 17 17 8)) f5 f6 1 :=
    exec_bin' .mul 17 17 8 f5 (W * p_cnt) (by simp [f5, f4, f3, f2, f1, BinOp.eval, hrF_8])
      (hbd (W * p_cnt) (by omega))
  have ef7 : ExecWithin (B := .standard) w (.op (.const 18 2)) f6 f7 1 :=
    ExecWithin.const hf2
  have ef8 : ExecWithin w (.op (.bin .add 17 18 17)) f7 f8 1 :=
    exec_bin' .add 17 18 17 f7 (2 + W * p_cnt) (by simp [f7, f6, BinOp.eval])
      (hbd (2 + W * p_cnt) (by omega))
  have ef9 : ExecWithin (B := .standard) w (.op (.store 6 17)) f8 f9 1 :=
    exec_store' 6 17 f8 outBase (2 + W * p_cnt)
      (by simp [f8, f7, f6, f5, f4, f3, f2, f1, hrF_6]) (by simp [f8])
  have ef10 : ExecWithin w (.op (.bin .add 19 7 18)) f9 y 1 :=
    exec_bin' .add 19 7 18 f9 (outBase + 3 + prefW.length + 2)
      (by simp [f9, f8, f7, f6, f5, f4, f3, f2, f1, BinOp.eval, hrF_7])
      (hbd _ (by rw [hpw_eq]; omega))
  have hef := ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq (ef6.seq (ef7.seq (ef8.seq
    (ef9.seq ef10))))))))
  refine ⟨y, hef.mono (by omega),
    by simp [y, f9, f8, f7, f6, f5, f4, f3, f2, f1, hrF_6],
    by simp [y],
    by simp [y, f9],
    by simp only [y, f9, f8, f7, f6, f5, f4, Data.set_mem, Data.write_mem]
       rw [Function.update_of_ne (by omega), Function.update_self],
    fun a ha0 ha2 ↦ by
      simp only [y, f9, f8, f7, f6, f5, f4, f3, f2, f1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne ha0, Function.update_of_ne ha2]⟩

private lemma exec_deg2EmitSetup {w N baseTbl outBase idxVal : ℕ} (posAlpha : Bool) (q0 : Data 24)
    (hq0_0 : q0.regs 0 = N) (hq0_2 : q0.regs 2 = baseTbl) (hq0_3 : q0.regs 3 = N ^ 2)
    (hq0_6 : q0.regs 6 = outBase) (hq0_10 : q0.regs 10 = 1)
    (hbase_lt : baseTbl ≤ outBase)
    (hq0_zero : ∀ a ≥ outBase, q0.mem a = 0)
    (hfit : Fits w (outBase + 3 + idxVal)) :
    ∃ q8 : Data 24,
      ExecWithin w
        (.seq (.op (.const 14 (if posAlpha then 1 else 0))) <|
         .seq (.op (.const 15 idxVal)) <|
         .seq (.op (.bin .add 17 6 10)) <|
         .seq (.op (.store 17 0)) <|
         .seq (.op (.const 17 3)) <|
         .seq (.op (.bin .add 7 6 17)) <|
         .seq (.op (.const 8 0)) <|
         .op (.const 9 0)) q0 q8 8 ∧
      q8.regs 0 = N ∧ q8.regs 2 = baseTbl ∧ q8.regs 3 = N ^ 2 ∧
      q8.regs 6 = outBase ∧ q8.regs 7 = outBase + 3 ∧
      q8.regs 8 = 0 ∧ q8.regs 9 = 0 ∧ q8.regs 10 = 1 ∧
      q8.regs 14 = (if posAlpha then 1 else 0) ∧ q8.regs 15 = idxVal ∧
      (∀ a < outBase, q8.mem a = q0.mem a) ∧
      q8.mem (outBase + 1) = N ∧
      ∀ a ≥ outBase + 3, q8.mem a = 0 := by
  have hbd : ∀ v ≤ outBase + 3 + idxVal, Fits w v := fun _ hv ↦ hfit.of_le hv
  let q1 := q0.set 14 (if posAlpha then 1 else 0)
  let q2 := q1.set 15 idxVal
  let q3 := q2.set 17 (outBase + 1)
  let q4 := q3.write (outBase + 1) N
  let q5 := q4.set 17 3
  let q6 := q5.set 7 (outBase + 3)
  let q7 := q6.set 8 0
  let q8 := q7.set 9 0
  have eq1 : ExecWithin (B := .standard) w (.op (.const 14 (if posAlpha then 1 else 0))) q0 q1 1 :=
    ExecWithin.const (by split_ifs <;> [exact hbd 1 (by omega); exact fits_zero w])
  have eq2 : ExecWithin (B := .standard) w (.op (.const 15 idxVal)) q1 q2 1 :=
    ExecWithin.const (hbd idxVal (by omega))
  have eq3 : ExecWithin w (.op (.bin .add 17 6 10)) q2 q3 1 :=
    exec_bin' .add 17 6 10 q2 (outBase + 1) (by simp [q2, q1, BinOp.eval, hq0_6, hq0_10])
      (hbd (outBase + 1) (by omega))
  have eq4 : ExecWithin (B := .standard) w (.op (.store 17 0)) q3 q4 1 :=
    exec_store' 17 0 q3 (outBase + 1) N (by simp [q3]) (by simp [q3, q2, q1, hq0_0])
  have eq5 : ExecWithin (B := .standard) w (.op (.const 17 3)) q4 q5 1 :=
    ExecWithin.const (hbd 3 (by omega))
  have eq6 : ExecWithin w (.op (.bin .add 7 6 17)) q5 q6 1 :=
    exec_bin' .add 7 6 17 q5 (outBase + 3)
      (by simp [q5, q4, q3, q2, q1, BinOp.eval, hq0_6]) (hbd (outBase + 3) (by omega))
  have eq7 : ExecWithin (B := .standard) w (.op (.const 8 0)) q6 q7 1 :=
    ExecWithin.const (fits_zero w)
  have eq8 : ExecWithin (B := .standard) w (.op (.const 9 0)) q7 q8 1 :=
    ExecWithin.const (fits_zero w)
  have eSetup := eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq eq8))))))
  refine ⟨q8, eSetup.mono (by decide),
    by simp [q8, q7, q6, q5, q4, q3, q2, q1, hq0_0],
    by simp [q8, q7, q6, q5, q4, q3, q2, q1, hq0_2],
    by simp [q8, q7, q6, q5, q4, q3, q2, q1, hq0_3],
    by simp [q8, q7, q6, q5, q4, q3, q2, q1, hq0_6],
    by simp [q8, q7, q6],
    by simp [q8, q7],
    by simp [q8],
    by simp [q8, q7, q6, q5, q4, q3, q2, q1, hq0_10],
    by simp [q8, q7, q6, q5, q4, q3, q2, q1],
    by simp [q8, q7, q6, q5, q4, q3, q2],
    fun a ha ↦ by
      simp only [q8, q7, q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)],
    by simp [q8, q7, q6, q5, q4],
    fun a ha ↦ by
      have _ := hbase_lt
      simp only [q8, q7, q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hq0_zero a (by omega)⟩

private lemma finish_emit2_outputList (y rF : Data 24)
    (outBase hdr1 hdr2 : ℕ) (words out : List ℕ)
    (hout_eq : out = hdr1 :: hdr2 :: words)
    (hy_6 : y.regs 6 = outBase)
    (hy_19 : y.regs 19 = outBase + 3 + words.length + 2)
    (hy_m0 : y.mem outBase = 2 + words.length)
    (hy_m2 : y.mem (outBase + 2) = hdr2)
    (hy_other : ∀ a, a ≠ outBase → a ≠ outBase + 2 → y.mem a = rF.mem a)
    (hrF_m1 : rF.mem (outBase + 1) = hdr1)
    (hrF_words : ∀ (idx : ℕ) (hidx : idx < words.length),
      rF.mem (outBase + 3 + idx) = words[idx]'hidx)
    (hrF_zero : ∀ a ≥ outBase + 3 + words.length, rF.mem a = 0) :
    outputList y.mem (y.regs 6) = out ∧
    y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
    ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  refine ⟨?_, ?_, fun a ha ↦ ?_⟩
  · rw [hy_6, hout_eq]
    refine outputList_eq_iff.mpr ⟨?_, fun idx ↦ ?_⟩
    · rw [hy_m0, List.length_cons, List.length_cons]; omega
    · change y.mem (outBase + 1 + idx.val) = (hdr1 :: hdr2 :: words)[idx.val]
      rcases idx with ⟨i, hi⟩
      simp only [List.length_cons] at hi
      cases i with
      | zero =>
        rw [Nat.add_zero, List.getElem_cons_zero,
          hy_other (outBase + 1) (by omega) (by omega)]
        exact hrF_m1
      | succ i =>
        cases i with
        | zero =>
          rw [show outBase + 1 + 1 = outBase + 2 from by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact hy_m2
        | succ t =>
          have ht : t < words.length := by omega
          rw [show outBase + 1 + (t + 2) = outBase + 3 + t from by omega,
            List.getElem_cons_succ, List.getElem_cons_succ,
            hy_other (outBase + 3 + t) (by omega) (by omega)]
          exact hrF_words t ht
  · rw [hy_6, hy_19, hout_eq]; simp; omega
  · rw [hy_19] at ha
    rw [hy_other a (by omega) (by omega)]
    exact hrF_zero a (by omega)

/-- Execution certificate for `deg2EmitCode`. -/
theorem exec_deg2EmitCode {F : ConstraintFamily} (idx₀ : Fin F.length)
    (σ : Fin (F[idx₀]).arity → Fin 2)
    (hdeg : charDeg (fun y : Fin 2 → Bool ↦ (F[idx₀]).pred (y ∘ σ)) = 2)
    {k w : ℕ} (hk : 2 < k) (x : RegularPartiteHypercliqueInstance 2 k) (hn : 1 ≤ x.n)
    (hfit : Fits w ((20 * ((F[idx₀]).arity + 4) + idx₀.val) * (k * x.n + 3) ^ 2)) :
    let ψ : (Fin 2 → Bool) → Bool := fun y ↦ (F[idx₀]).pred (y ∘ σ)
    let posAlpha : Bool := decide (0 < symAlpha2 ψ)
    let out := encodeCSPInstance (deg2CSPSetInstance idx₀ σ hdeg x).inst
    let W := 2 * ((F[idx₀]).arity + 1)
    ∃ y : Data 24,
      ExecWithin w (deg2EmitCode idx₀ σ posAlpha) (.init (encodePartiteHypergraph x.n x.graph)) y
        ((60 + 2 * W) * ((k * x.n) ^ 2 + 1)) ∧
      outputList y.mem (y.regs 6) = out ∧
      y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
      y.regs 19 ≤ (4 + W) * ((k * x.n) ^ 2 + 15) ∧
      y.regs 19 ≤ (20 * ((F[idx₀]).arity + 4) + idx₀.val) * (k * x.n + 3) ^ 2 ∧
      ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  have _ := hk
  intro ψ posAlpha out_let W
  generalize hout_def : out_let = out
  dsimp only [out_let] at hout_def
  clear out_let
  let N := k * x.n
  have hN : 0 < N := Nat.mul_pos (by omega) hn
  let H := toFinUniform x.graph
  let m_in := H.edges.card
  have hm_in_le : m_in ≤ N ^ 2 := card_edges_le_pow H
  let baseTbl := 6 + 2 * m_in
  let outBase := baseTbl + N ^ 2 + 4
  have hN3 : 3 ≤ N := by dsimp only [N]; nlinarith
  have hmax_le : 6 + 2 * m_in + N ^ 2 + 15 + W * N ^ 2 + W + idx₀.val ≤
      (20 * ((F[idx₀]).arity + 4) + idx₀.val) * (N + 3) ^ 2 := by
    dsimp only [W]
    nlinarith
  have h19_le_lin : ∀ pc ≤ N ^ 2,
      6 + 2 * m_in + N ^ 2 + 4 + 3 + W * pc + 2 ≤ (4 + W) * (N ^ 2 + 15) := by
    intro pc hpc
    have hWpc : W * pc ≤ W * N ^ 2 := Nat.mul_le_mul_left W hpc
    have hexp : (4 + W) * (N ^ 2 + 15) = 4 * N ^ 2 + 60 + W * N ^ 2 + 15 * W := by ring
    rw [hexp]
    omega
  have h19_le_quad : ∀ pc ≤ N ^ 2,
      outBase + 3 + W * pc + 2 ≤
        (20 * ((F[idx₀]).arity + 4) + idx₀.val) * (N + 3) ^ 2 := by
    intro pc hpc
    have hWpc : W * pc ≤ W * N ^ 2 := Nat.mul_le_mul_left W hpc
    refine le_trans ?_ hmax_le
    dsimp only [outBase, baseTbl]
    omega
  have htime_arith : ((12 + 3 * 2 + (2 * 2 + 4) * 2) * (m_in + 1) + 2 + 20) +
      (8 + ((N ^ 2 * (20 + 2 * W + 2) + 2) + 10)) ≤
      (60 + 2 * W) * (N ^ 2 + 1) := by
    have hN2 : 9 ≤ N ^ 2 := by nlinarith
    have hexp1 : N ^ 2 * (20 + 2 * W + 2) = 22 * N ^ 2 + 2 * (W * N ^ 2) := by ring
    have hexp2 : (60 + 2 * W) * (N ^ 2 + 1) = 60 * N ^ 2 + 60 + 2 * (W * N ^ 2) + 2 * W := by ring
    rw [hexp1, hexp2]
    omega
  have hbd : ∀ v ≤ 6 + 2 * m_in + N ^ 2 + 15 + W * N ^ 2 + W + idx₀.val, Fits w v :=
    fun _ hv ↦ hfit.of_le (hv.trans hmax_le)
  obtain ⟨q0, eq0, hq0_0, _, hq0_2, hq0_3, hq0_6, hq0_10, _, hq0_zero, hq0_adj⟩ :=
    exec_adjTableLoadCode (h := 2) (w := w) (by decide) hN H
      (hbd (6 + 2 + 2 * m_in + N ^ 2 + 4) (by dsimp only [W]; omega))
  obtain ⟨q8, eSetup, hq8_0, hq8_2, hq8_3, hq8_6, hq8_7, hq8_8, hq8_9, hq8_10, hq8_14, hq8_15,
    hq8_pre, hq8_m1, hq8_zero⟩ :=
    exec_deg2EmitSetup posAlpha q0 hq0_0 hq0_2 hq0_3 hq0_6 hq0_10
      (by omega) (fun a ha ↦ hq0_zero a (by omega))
      (hbd (outBase + 3 + idx₀.val) (by dsimp only [outBase, baseTbl]; omega))
  let prefCodes (c : ℕ) : List ℕ := (List.range c).filter (deg2ValidCode posAlpha hN H)
  let prefWords (c : ℕ) : List ℕ :=
    ((prefCodes c).map (deg2PairOfCode hN)).flatMap (deg2PairWords idx₀ σ)
  have hpw_len : ∀ c, (prefWords c).length = W * (prefCodes c).length := fun c ↦ by
    dsimp only [prefWords]
    rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ W) (fun p _ ↦ by
      dsimp only [deg2PairWords, W]; simp [List.length_ofFn]; omega),
      List.map_const', List.sum_replicate, List.length_map, smul_eq_mul, Nat.mul_comm]
  let P (c : ℕ) (y : Data 24) : Prop :=
    c ≤ N ^ 2 ∧
    y.regs 0 = N ∧ y.regs 2 = baseTbl ∧
    y.regs 3 = N ^ 2 ∧ y.regs 6 = outBase ∧
    y.regs 7 = outBase + 3 + (prefWords c).length ∧
    y.regs 8 = (prefCodes c).length ∧
    y.regs 9 = c ∧ y.regs 10 = 1 ∧
    y.regs 14 = (if posAlpha then 1 else 0) ∧
    y.regs 15 = idx₀.val ∧
    (∀ a < outBase, y.mem a = q0.mem a) ∧
    y.mem (outBase + 1) = N ∧
    (∀ (idx : ℕ) (hidx : idx < (prefWords c).length),
      y.mem (outBase + 3 + idx) = (prefWords c)[idx]'hidx) ∧
    ∀ a ≥ outBase + 3 + (prefWords c).length, y.mem a = 0
  have hP_init : P 0 q8 := by
    have hp0_c : prefCodes 0 = [] := rfl
    have hp0_w : prefWords 0 = [] := rfl
    exact ⟨Nat.zero_le _, hq8_0, hq8_2, hq8_3, hq8_6,
      by simpa [hp0_w] using hq8_7,
      by simpa [hp0_c] using hq8_8,
      hq8_9, hq8_10, hq8_14, hq8_15, hq8_pre, hq8_m1,
      fun _ hi ↦ by simp [hp0_w] at hi,
      fun a ha ↦ hq8_zero a (by simpa [hp0_w] using ha)⟩
  have hfit_step : Fits w (6 + 2 * H.edges.card + N ^ 2 + 12 + W * N ^ 2 + W + idx₀.val) :=
    hbd _ (by dsimp only [W, m_in]; omega)
  obtain ⟨rF, erF, hrF_P, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ hy.2.2.2.1)
    (exec_deg2EmitStep idx₀ σ posAlpha hN H q0 hq0_adj
      (hfit_step.of_le (by dsimp only [W]; omega)))
    (by rw [hq8_9]; exact Nat.zero_le _) (hq8_9.symm ▸ hP_init)
  rw [hq8_9, Nat.sub_zero] at erF
  obtain ⟨_, _, _, _, hrF_6, hrF_7, hrF_8, _, _, _, _, _, hrF_m1, hrF_words, hrF_zero⟩ := hrF_P
  clear P hP_init hq8_0 hq8_2 hq8_3 hq8_6 hq8_7 hq8_8 hq8_9 hq8_10 hq8_14 hq8_15
    hq8_pre hq8_m1 hq8_zero hq0_0 hq0_2 hq0_3 hq0_6 hq0_10 hq0_zero hq0_adj
  let p_cnt := (prefCodes (N ^ 2)).length
  have hp_cnt_le : p_cnt ≤ N ^ 2 := (List.length_filter_le _ _).trans (by simp)
  have hWp_le : W * p_cnt ≤ W * N ^ 2 := Nat.mul_le_mul_left W hp_cnt_le
  have hfit_fin : Fits w (outBase + 5 + W * p_cnt + W) :=
    hbd _ (by dsimp only [outBase, baseTbl]; omega)
  obtain ⟨y, eFin, hy_6, hy_19, hy_m0, hy_m2, hy_mem_other⟩ :=
    exec_deg2EmitFinish (prefWords (N ^ 2)) rF (by dsimp only [W]; omega) (hpw_len (N ^ 2))
      hrF_6 hrF_7 hrF_8 hfit_fin
  have eAll : ExecWithin w (deg2EmitCode idx₀ σ posAlpha)
      (.init (encodePartiteHypergraph x.n x.graph)) y ((60 + 2 * W) * (N ^ 2 + 1)) :=
    (eq0.seq (eSetup.seq (erF.seq eFin))).mono htime_arith
  clear eq0 eSetup erF eFin
  have hout_eq : out = N :: (2 * p_cnt) :: prefWords (N ^ 2) := by
    rw [← hout_def]
    dsimp only [deg2CSPSetInstance]; rw [encodeCSPInstance_eq]; simp only [binSymConstraints_eq]
    have hpairs_eq : deg2GraphPairs posAlpha H = (prefCodes (N ^ 2)).map (deg2PairOfCode hN) :=
      dite_eq_left hN
    change ([N, ((deg2GraphPairs posAlpha H).flatMap _).length] ++
      ((deg2GraphPairs posAlpha H).flatMap _).flatMap _) = _
    rw [hpairs_eq]
    have hlen_c : (((prefCodes (N ^ 2)).map (deg2PairOfCode hN)).flatMap fun p ↦
        [mkBinConstraint idx₀ σ p.1 p.2, mkBinConstraint idx₀ σ p.2 p.1]).length = 2 * p_cnt := by
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.map_const',
        List.sum_replicate, List.length_map, smul_eq_mul, p_cnt, Nat.mul_comm]
    have hfm_comp : ∀ (L : List (Fin N × Fin N))
        (f : Fin N × Fin N → List (CSPConstraint F N))
        (g : CSPConstraint F N → List ℕ),
        (L.flatMap f).flatMap g = L.flatMap (fun p ↦ (f p).flatMap g) := by
      intro L f g
      induction L with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    rw [hlen_c, hfm_comp]
    simp only [List.cons_append, List.nil_append]
    congr 2
    refine List.flatMap_congr fun p _ ↦ ?_
    simp [deg2PairWords, List.flatMap_cons, List.flatMap_nil]
  have hfin_out := finish_emit2_outputList y rF outBase N (2 * p_cnt) (prefWords (N ^ 2)) out
    hout_eq hy_6 hy_19 (by rwa [hpw_len]) hy_m2 hy_mem_other hrF_m1 hrF_words hrF_zero
  refine ⟨y, eAll, hfin_out.1, hfin_out.2.1, ?_, ?_, hfin_out.2.2⟩
  · rw [hy_19, hpw_len]
    exact h19_le_lin p_cnt hp_cnt_le
  · rw [hy_19, hpw_len]
    exact h19_le_quad p_cnt hp_cnt_le

end Papers.arxiv_2505_17314

end
