module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
public import Papers.arxiv_2505_08020.TwoConnectedNonIdentical
public import Papers.arxiv_2505_08020.Cycles

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Endblock Structural Lemmas and Claim `clm1B`

Provides endblock connectivity, degree, and cycle-recognition lemmas together with Claim `clm1B`
and the distance-at-least-3 case of Claim `clm2B` from Section 4.2 of `arXiv:2505.08020`, proved
under standard Lean axioms only.

## Main declarations

- `exists_adj_crossing`: boundary edge crossing along a walk between a predicate and its negation.
- `connected_induce_compl_singleton_of_not_isCutVertex`, `degree_induce_endblock_eq`,
  `card_ge_four_of_isBlock_not_clique`, `two_le_degree_of_isBlock_card_ge_three`,
  `endblock_deg_two_iso_cycle`: endblock connectivity, degree preservation, minimum size/degree,
  and degree-2 cycle recognition.
- `endblock_clm1B`: Claim `clm1B` — either `a` recolours to `b` in at most
  `3 * |V|^2 + 2 * |V| + 30` steps, or all non-cut-vertices of the endblock share the same list
  contained in `L v` and have equal degree.
- `endblock_clm2B_case_dist3`: the distance-at-least-3 case of Claim `clm2B`.
- `isVertexUnfrozen_of_common_color`, `recolor_step_to_target`, `lift_seq_twin_vertex`:
  unfrozenness from identically coloured neighbours, single-vertex target recolouring, and
  lifting a recolouring sequence across non-adjacent twins.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{sec4.2}`, lines 1245-1274):
- Claim `\label{clm1B}` (lines 1245-1258): `endblock_clm1B`.
- Distance-3 case of Claim `\label{clm2B}` (lines 1265-1274): `endblock_clm2B_case_dist3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section EndblockUtils

variable {V α : Type*}

private def liftWalkInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (∀ x ∈ p.support, x ∈ S) → (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := w) hadj rest, hu, hv, hmem =>
    have hw : w ∈ S := hmem w (by simp [Walk.start_mem_support])
    .cons (show (G.induce S).Adj ⟨_, hu⟩ ⟨w, hw⟩ from hadj)
      (liftWalkInduce rest hw hv fun x hx ↦ hmem x (by simp [hx]))

/-- Any walk from a vertex satisfying `P` to one failing `P` crosses an edge from `P` to `¬ P`. -/
theorem exists_adj_crossing {G : SimpleGraph V} (P : V → Prop) {u v : V}
    (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : V, a ∈ p.support ∧ b ∈ p.support ∧ G.Adj a b ∧ P a ∧ ¬ P b := by
  classical
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab rest ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hxy, hPx, hPy⟩ := ih hb hv
      exact ⟨x, y, by simp [hx], by simp [hy], hxy, hPx, hPy⟩
    · exact ⟨a, b, by simp, by simp [Walk.start_mem_support], hab, hu, hb⟩

/-- Removing a non-cut-vertex from a connected graph on at least `2` vertices leaves a connected
induced subgraph. -/
theorem connected_induce_compl_singleton_of_not_isCutVertex [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {x : V} (hx : ¬ G.IsCutVertex x) (hcard : 2 ≤ Fintype.card V) :
    (G.induce ({x}ᶜ : Set V)).Connected := by
  have : Nonempty ({x}ᶜ : Set V) := by
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
    exact ⟨⟨y, hy⟩⟩
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p, hp⟩ := (hconn u.1 v.1).exists_walk_notMem_support_of_not_isCutVertex hx u.2 v.2
  exact ⟨liftWalkInduce p u.2 v.2 fun w hw hwx ↦ hp (hwx ▸ hw)⟩

/-- Every non-cut-vertex of an endblock has the same degree in the endblock as in the whole graph.
-/
theorem degree_induce_endblock_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (hB : G.IsBlock B) {v : V} (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    {x : V} (hx : x ∈ B) (hxv : x ≠ v) :
    (G.induce B).degree ⟨x, hx⟩ = G.degree x := by
  have hx_nc : ¬ G.IsCutVertex x := fun h ↦ hxv (huniq x hx h)
  rw [← (G.induce B).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let emb : B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map emb]; congr 1; ext y
  simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset, Subtype.exists]
  exact ⟨fun ⟨_, _, hxu, huy⟩ ↦ huy ▸ hxu, fun hxy ↦
    ⟨y, forall_adj_mem_isBlock_of_not_isCutVertex hB hx hx_nc hxy, hxy, rfl⟩⟩

/-- Any block containing two distinct non-adjacent vertices has at least `4` vertices. -/
theorem card_ge_four_of_isBlock_not_clique {G : SimpleGraph V} {B : Set V} [Fintype B]
    (hB : G.IsBlock B) (hnot_clique : ∃ u₁ ∈ B, ∃ u₂ ∈ B, u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂) :
    4 ≤ Fintype.card B := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hnadj⟩ := hnot_clique
  by_contra hlt4
  obtain ⟨p⟩ := hB.connected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ u₃ _ h13 rest =>
    cases rest with
    | nil => exact hnadj h13
    | @cons _ _ _ _ _ =>
      have h12 : (⟨u₁, hu₁⟩ : B) ≠ ⟨u₂, hu₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      have h23 : (⟨u₂, hu₂⟩ : B) ≠ u₃ := fun h ↦ hnadj (by
        have h' : u₂ = u₃.1 := congrArg Subtype.val h
        rw [h']; exact h13)
      let T : Finset B := {⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, u₃}
      have hfin3 : T.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13.ne⟩
      have hle := Finset.card_le_univ T
      have huniv : T = Finset.univ := Finset.eq_univ_of_card _ (by omega)
      apply hB.not_isCutVertex u₃
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      refine ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, h13.ne, h23, hB.connected _ _, fun q ↦ ?_⟩
      cases q with
      | nil => exact absurd rfl h12
      | @cons _ t _ ht _ =>
        have ht_mem : t ∈ T := by rw [huniv]; simp
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht_mem
        rcases ht_mem with rfl | rfl | rfl
        · exact ((G.induce B).loopless.irrefl _ ht).elim
        · exact (hnadj ht).elim
        · simp [Walk.start_mem_support]

/-- Every vertex in a block on at least `3` vertices has degree at least `2` in the block. -/
theorem two_le_degree_of_isBlock_card_ge_three {G : SimpleGraph V} {B : Set V} [Fintype B]
    [DecidableRel (G.induce B).Adj] (hB : G.IsBlock B) (hcard : 3 ≤ Fintype.card B) (x : B) :
    2 ≤ (G.induce B).degree x := by
  classical
  let H : SimpleGraph B := G.induce B
  change 2 ≤ H.degree x
  by_contra hlt
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  obtain ⟨p⟩ := hB.connected x y
  obtain ⟨v, hxv⟩ : ∃ v : B, H.Adj x v := by
    cases p with
    | nil => exact absurd rfl hy.symm
    | @cons _ v _ hadj _ => exact ⟨v, hadj⟩
  have hxv_mem : v ∈ H.neighborFinset x := (H.mem_neighborFinset x v).mpr hxv
  have heq_s : H.neighborFinset x = {v} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxv_mem)
      (by rw [H.card_neighborFinset_eq_degree, Finset.card_singleton]; omega)).symm
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset B) {x, v}
    have h2 : (Finset.univ ∩ ({x, v} : Finset B)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ] at h1; omega : 0 < ((Finset.univ : Finset B) \ {x, v}).card)
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  apply hB.not_isCutVertex v
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨x, t, hxv.ne, ht.2.2, hB.connected _ _, fun q ↦ ?_⟩
  cases q with
  | nil => exact absurd rfl ht.2.1
  | @cons _ s _ hs _ =>
    have hs_eq : s = v := Finset.mem_singleton.mp (heq_s ▸ (H.mem_neighborFinset x s).mpr hs)
    rw [← hs_eq]; simp [Walk.start_mem_support]

private lemma cycleGraph_adj_iff_val {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    (cycleGraph k).Adj i j ↔
      j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 ∨
        (i.1 = 0 ∧ j.1 = k - 1) ∨ (j.1 = 0 ∧ i.1 = k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  rw [cycleGraph_adj]
  have hsub_eq : ∀ a b : Fin (r + 2),
      a - b = 1 ↔ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 = r + 1) := by
    intro a b
    constructor
    · intro h
      have hv := congrArg Fin.val h
      by_cases hlt : a.1 < b.1
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt), Fin.val_one' (r + 2),
          Nat.mod_eq_of_lt (by omega)] at hv; right; omega
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by omega)), Fin.val_one' (r + 2),
          Nat.mod_eq_of_lt (by omega)] at hv; left; omega
    · rintro (h | ⟨ha, hb⟩) <;> apply Fin.ext
      · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by omega)), Fin.val_one' (r + 2),
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), Fin.val_one' (r + 2),
          Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub_eq i j, hsub_eq j i]; omega

/-- A block on at least `3` vertices in which every vertex other than `v` has degree `2` is
isomorphic to a cycle graph `cycleGraph m` (`3 ≤ m`). -/
theorem endblock_deg_two_iso_cycle {G : SimpleGraph V}
    {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (hB : G.IsBlock B) (hcard : 3 ≤ Fintype.card B) {v : V} (hvB : v ∈ B)
    (hdeg : ∀ x : B, x.1 ≠ v → (G.induce B).degree x = 2) :
    ∃ m : ℕ, 3 ≤ m ∧ Nonempty (G.induce B ≃g cycleGraph m) := by
  classical
  let H : SimpleGraph B := G.induce B
  let v₀ : B := ⟨v, hvB⟩
  have hHconn : H.Connected := hB.connected
  have hHnc : ∀ x : B, ¬ H.IsCutVertex x := hB.not_isCutVertex
  have hex_u₁ : ∃ u₁ : B, H.Adj v₀ u₁ := by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    obtain ⟨p⟩ := hHconn v₀ w
    cases p with
    | nil => exact absurd rfl hw.symm
    | @cons _ u₁ _ hadj _ => exact ⟨u₁, hadj⟩
  obtain ⟨u₁, hu₁⟩ := hex_u₁
  have hnext : ∀ p c : B, c ≠ v₀ → H.Adj p c → ∃ q : B, H.Adj c q ∧ q ≠ p := by
    intro p c hcv hpc
    have hcdeg : (H.neighborFinset c).card = 2 := by
      rw [H.card_neighborFinset_eq_degree]; exact hdeg c fun h ↦ hcv (Subtype.ext h)
    have hp_mem : p ∈ H.neighborFinset c := (H.mem_neighborFinset c p).mpr hpc.symm
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hp_mem, hcdeg]; omega :
      0 < ((H.neighborFinset c).erase p).card)
    rw [Finset.mem_erase, H.mem_neighborFinset] at hq
    exact ⟨q, hq.2, hq.1⟩
  let step : B × B → B × B := fun ⟨p, c⟩ ↦
    if h : c ≠ v₀ ∧ H.Adj p c then (c, (hnext p c h.1 h.2).choose) else (c, v₀)
  let f : ℕ → B := fun n ↦ (step^[n] (v₀, u₁)).1
  have hf0 : f 0 = v₀ := rfl
  have hf_snd : ∀ n, (step^[n] (v₀, u₁)).2 = f (n + 1) := fun n ↦ by
    simp only [f, Function.iterate_succ_apply']
    cases step^[n] (v₀, u₁) with | mk p c => simp only [step]; split_ifs <;> rfl
  have hf1 : f 1 = u₁ := (hf_snd 0).symm
  have hf_step : ∀ n, f (n + 1) ≠ v₀ → H.Adj (f n) (f (n + 1)) →
      H.Adj (f (n + 1)) (f (n + 2)) ∧ f (n + 2) ≠ f n := by
    intro n hne hadj
    have hpair : step^[n] (v₀, u₁) = (f n, f (n + 1)) := Prod.ext rfl (hf_snd n)
    have h2 : f (n + 2) = (hnext (f n) (f (n + 1)) hne hadj).choose := by
      rw [← hf_snd (n + 1), Function.iterate_succ_apply', hpair]
      simp only [step]
      split_ifs with hcond
      · rfl
      · exact (hcond ⟨hne, hadj⟩).elim
    rw [h2]; exact (hnext (f n) (f (n + 1)) hne hadj).choose_spec
  have hex_rep : ∃ k : ℕ, ∃ j < k, f j = f k := by
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card B + 1) ↦ f i.1) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact ⟨b.1, a.1, hlt, heq⟩
    · exact ⟨a.1, b.1, hlt, heq.symm⟩
  set k : ℕ := Nat.find hex_rep
  obtain ⟨j, hjk, hfj⟩ := Nat.find_spec hex_rep
  have hmin : ∀ a b, a < b → b < k → f a ≠ f b := fun a b hab hbk hEq ↦
    Nat.find_min hex_rep hbk ⟨a, hab, hEq⟩
  have hne_v0 : ∀ i, 1 ≤ i → i < k → f i ≠ v₀ := fun i hi1 hik hEq ↦
    hmin 0 i (by omega) hik (hf0.trans hEq.symm)
  have hadj_all : ∀ n < k, H.Adj (f n) (f (n + 1)) := by
    intro n; induction n with
    | zero => intro _; rw [hf0, hf1]; exact hu₁
    | succ m ih => intro hmk; exact (hf_step m (hne_v0 (m + 1) (by omega) hmk) (ih (by omega))).1
  have hne_prev : ∀ n, 1 ≤ n → n < k → f (n + 1) ≠ f (n - 1) := by
    intro n hn1 hnk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (hf_step m (hne_v0 (m + 1) (by omega) hnk) (hadj_all m (by omega))).2
  have hk3 : 3 ≤ k := by
    by_contra hklt
    have h10 : f 1 ≠ f 0 := by rw [hf0, hf1]; exact hu₁.ne.symm
    have hk_ge2 : 2 ≤ k := by
      by_contra h1
      have hk1 : k = 1 := by omega
      have hj0' : j = 0 := by omega
      exact h10 (by rw [← hk1, ← hfj, hj0'])
    have hk2 : k = 2 := by omega
    have h21 : f 2 ≠ f 1 := (hadj_all 1 (by omega)).ne.symm
    have h20 : f 2 ≠ f 0 := hne_prev 1 (by omega) (by omega)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h20 (by rw [← hk2]; exact hfj.symm)
    · exact h21 (by rw [← hk2]; exact hfj.symm)
  have hj0 : j = 0 := by
    by_contra hjpos
    have h1 : f j ≠ v₀ := hne_v0 j (by omega) hjk
    have hj_lt1 : j < k - 1 := by
      by_contra hge
      have hadj := hadj_all (k - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), ← hfj, show k - 1 = j by omega] at hadj
      exact H.loopless.irrefl _ hadj
    have hj_lt2 : j + 1 < k - 1 := by
      by_contra hge
      have hne := hne_prev (k - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hne
      exact hne (by rw [← hfj, show k - 1 - 1 = j by omega])
    have hsub : ({f (j - 1), f (j + 1), f (k - 1)} : Finset B) ⊆ H.neighborFinset (f j) := by
      intro x hx; rw [H.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have h := (hadj_all (j - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel (by omega)] at h
      · exact hadj_all j hjk
      · have h := (hadj_all (k - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel (by omega), ← hfj] at h
    have hcard3 : ({f (j - 1), f (j + 1), f (k - 1)} : Finset B).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact hmin (j + 1) (k - 1) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hmin (j - 1) (j + 1) (by omega) (by omega),
          hmin (j - 1) (k - 1) (by omega) (by omega)⟩
    have hle := Finset.card_le_card hsub
    rw [hcard3, H.card_neighborFinset_eq_degree, hdeg (f j) (fun h ↦ h1 (Subtype.ext h))] at hle
    omega
  have hfk : f k = v₀ := by rw [← hfj, hj0, hf0]
  have hnbr_in : ∀ i, 1 ≤ i → i < k → ∀ w : B, H.Adj (f i) w →
      w = f (i - 1) ∨ w = f ((i + 1) % k) := by
    intro i hi1 hik w hw
    have hne : f i ≠ v₀ := hne_v0 i hi1 hik
    have hmod : f ((i + 1) % k) = f (i + 1) := by
      by_cases hlt : i + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show i + 1 = k by omega, Nat.mod_self, hf0, hfk]
    have hadj1 : H.Adj (f i) (f (i - 1)) := by
      have h := (hadj_all (i - 1) (by omega)).symm; rwa [Nat.sub_add_cancel (by omega)] at h
    have hadj2 : H.Adj (f i) (f ((i + 1) % k)) := by rw [hmod]; exact hadj_all i hik
    have hpair_ne : f (i - 1) ≠ f ((i + 1) % k) := by
      rw [hmod]
      by_cases hlt : i + 1 < k
      · exact hmin (i - 1) (i + 1) (by omega) hlt
      · rw [show i + 1 = k by omega, hfk, ← hf0]
        exact (hmin 0 (i - 1) (by omega) (by omega)).symm
    have hsub : ({f (i - 1), f ((i + 1) % k)} : Finset B) ⊆ H.neighborFinset (f i) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [H.mem_neighborFinset]; rcases hx with rfl | rfl <;> assumption
    have heq_set : ({f (i - 1), f ((i + 1) % k)} : Finset B) = H.neighborFinset (f i) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hpair_ne, H.card_neighborFinset_eq_degree,
          hdeg (f i) (fun h ↦ hne (Subtype.ext h))])
    have hw' : w ∈ ({f (i - 1), f ((i + 1) % k)} : Finset B) := by
      rw [heq_set, H.mem_neighborFinset]; exact hw
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hsurj : Function.Surjective (fun i : Fin k ↦ f i.1) := by
    intro w
    by_cases hwv : w = v₀
    · exact ⟨⟨0, by omega⟩, by simp [hf0, hwv]⟩
    · by_contra hnot
      have hconn_v := connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc v₀)
        (by omega)
      have hf1_ne : f 1 ≠ v₀ := hne_v0 1 (by omega) (by omega)
      obtain ⟨p⟩ := hconn_v ⟨f 1, hf1_ne⟩ ⟨w, hwv⟩
      let P : ({v₀}ᶜ : Set B) → Prop := fun x ↦ ∃ i : Fin k, f i.1 = x.1
      obtain ⟨a, b, _, _, hab, ⟨ia, hia⟩, hPb⟩ :=
        exists_adj_crossing P p ⟨⟨1, by omega⟩, rfl⟩ (fun ⟨i, hi⟩ ↦ hnot ⟨i, hi⟩)
      have hia0 : ia.1 ≠ 0 := fun h0 ↦ a.2 (by rw [← hia, h0, hf0]; rfl)
      rcases hnbr_in ia.1 (by omega) ia.2 b.1 (hia ▸ hab) with hb1 | hb2
      · exact hPb ⟨⟨ia.1 - 1, by omega⟩, hb1.symm⟩
      · exact hPb ⟨⟨(ia.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, hb2.symm⟩
  have hinj : Function.Injective (fun i : Fin k ↦ f i.1) := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hmin a.1 b.1 hlt b.2 hab
    · exact hmin b.1 a.1 hlt a.2 hab.symm
  let e : Fin k ≃ B := Equiv.ofBijective (fun i : Fin k ↦ f i.1) ⟨hinj, hsurj⟩
  have hadj_iff : ∀ i j : Fin k, H.Adj (e i) (e j) ↔ (cycleGraph k).Adj i j := by
    intro i j; rw [cycleGraph_adj_iff_val hk3]; constructor
    · intro hij
      have hinej : i ≠ j := fun h ↦ H.loopless.irrefl _ (h ▸ hij)
      by_cases hi0 : i.1 = 0
      · have hj0' : j.1 ≠ 0 := fun h ↦ hinej (Fin.ext (hi0.trans h.symm))
        rcases hnbr_in j.1 (by omega) j.2 (f i.1) hij.symm with h1 | h2
        · have hv := congrArg Fin.val (@hinj i ⟨j.1 - 1, by omega⟩ h1)
          dsimp at hv; left; omega
        · have hv := congrArg Fin.val
            (@hinj i ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ h2)
          dsimp at hv
          by_cases hjlt : j.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hjlt] at hv; omega
          · right; right; left; omega
      · rcases hnbr_in i.1 (by omega) i.2 (f j.1) hij with h1 | h2
        · have hv := congrArg Fin.val (@hinj j ⟨i.1 - 1, by omega⟩ h1)
          dsimp at hv; right; left; omega
        · have hv := congrArg Fin.val
            (@hinj j ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ h2)
          dsimp at hv
          by_cases hilt : i.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hilt] at hv; left; omega
          · rw [show i.1 + 1 = k by omega, Nat.mod_self] at hv; right; right; right; omega
    · rintro (h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩)
      · change H.Adj (f i.1) (f j.1); rw [h]; exact hadj_all i.1 i.2
      · change H.Adj (f i.1) (f j.1); rw [h]; exact (hadj_all j.1 j.2).symm
      · change H.Adj (f i.1) (f j.1); rw [hi, hf0, ← hfk]
        have h := (hadj_all (k - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel (by omega), ← hj] at h
      · change H.Adj (f i.1) (f j.1); rw [hj, hf0, ← hfk]
        have h := hadj_all (k - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega), ← hi] at h
  refine ⟨k, hk3, ⟨⟨e.symm, ?_⟩⟩⟩
  intro a b
  have h := (hadj_iff (e.symm a) (e.symm b)).symm
  simpa [H] using h

end EndblockUtils

section Claim1B

variable {V α : Type*}

/-- Claim `clm1B`: for an endblock `B` with unique cut-vertex `v` and neighbour `w ∈ B` of `v`,
either `a` recolours to `b` in at most `3 * |V|^2 + 2 * |V| + 30` steps, or `L w ⊆ L v` and all
vertices `x ∈ B \ {v}` satisfy `L x = L w`, `|(L x)| = deg(x) + 1`, and `deg(x) = deg(w)`. -/
theorem endblock_clm1B [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} (hB : G.IsBlock B) {v : V} (hvB : v ∈ B)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    {w : V} (hwB : w ∈ B) (hvw : G.Adj v w)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    (∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ 3 * Fintype.card V ^ 2 + 2 * Fintype.card V + 30) ∨
    (L w ⊆ L v ∧
      (∀ x ∈ B, x ≠ v → L x = L w) ∧
      (∀ x ∈ B, x ≠ v → (L x).card = G.degree x + 1) ∧
      (∀ x ∈ B, x ≠ v → G.degree x = G.degree w)) := by
  classical
  have hcard2 : 2 ≤ Fintype.card V :=
    (Finset.card_pair hvw.ne) ▸ Finset.card_le_univ ({v, w} : Finset V)
  by_cases h2 : ∃ u : V, IsPlusListAt G L 2 u
  · obtain ⟨seq, hseq, hlen⟩ := keyLemma_exists_seq hconn hplus h2 ha hb
    left; refine ⟨seq, hseq, hlen.trans ?_⟩
    set n := Fintype.card V
    have : 3 * n ^ 2 + 5 * n ≤ 2 * (3 * n ^ 2 + 2 * n + 30) := by nlinarith
    omega
  · push Not at h2
    have hcard_eq : ∀ u : V, (L u).card = G.degree u + 1 := fun u ↦ by
      have h1 : G.degree u + 1 ≤ (L u).card := hplus u
      have h2u : ¬ (G.degree u + 2 ≤ (L u).card) := h2 u; omega
    by_cases hsub : L w ⊆ L v
    · by_cases hall : ∀ x ∈ B, x ≠ v → L x = L w
      · right
        refine ⟨hsub, hall, fun x _ _ ↦ hcard_eq x, fun x hx hxv ↦ ?_⟩
        have h1 := hcard_eq x; have h2w := hcard_eq w; rw [hall x hx hxv] at h1; omega
      · push Not at hall
        obtain ⟨x₀, hx₀B, hx₀v, hLx₀⟩ := hall
        have hne_vwB : (⟨v, hvB⟩ : B) ≠ ⟨w, hwB⟩ := fun h ↦ hvw.ne (congrArg Subtype.val h)
        have hcardB : 2 ≤ Fintype.card B :=
          (Finset.card_pair hne_vwB) ▸ Finset.card_le_univ ({⟨v, hvB⟩, ⟨w, hwB⟩} : Finset B)
        have hHv_conn := connected_induce_compl_singleton_of_not_isCutVertex hB.connected
          (hB.not_isCutVertex ⟨v, hvB⟩) hcardB
        obtain ⟨p⟩ := hHv_conn ⟨⟨x₀, hx₀B⟩, fun h ↦ hx₀v (congrArg Subtype.val h)⟩
          ⟨⟨w, hwB⟩, fun h ↦ hvw.ne.symm (congrArg Subtype.val h)⟩
        obtain ⟨x₁, x₂, _, _, hadj, hPx₁, hPx₂⟩ :=
          exists_adj_crossing (fun u : ({⟨v, hvB⟩}ᶜ : Set B) ↦ L u.1.1 = L x₀) p rfl
            (fun h ↦ hLx₀ h.symm)
        have hnot_sub : ¬ L x₁.1.1 ⊆ L x₂.1.1 ∨ ¬ L x₂.1.1 ⊆ L x₁.1.1 := by
          by_contra h; push Not at h
          exact hPx₂ ((Finset.Subset.antisymm h.1 h.2).symm.trans hPx₁)
        left
        rcases hnot_sub with h12 | h21
        · have hnc : ¬ G.IsCutVertex x₁.1.1 := fun hc ↦ x₁.2 (Subtype.ext (huniq _ x₁.1.2 hc))
          exact twoConnected_nonId_exists_seq hconn hplus hadj h12
            (connected_induce_compl_singleton_of_not_isCutVertex hconn hnc hcard2) ha hb hua hub
        · have hnc : ¬ G.IsCutVertex x₂.1.1 := fun hc ↦ x₂.2 (Subtype.ext (huniq _ x₂.1.2 hc))
          exact twoConnected_nonId_exists_seq hconn hplus hadj.symm h21
            (connected_induce_compl_singleton_of_not_isCutVertex hconn hnc hcard2) ha hb hua hub
    · left
      have hw_nc : ¬ G.IsCutVertex w := fun hc ↦ hvw.ne.symm (huniq w hwB hc)
      exact twoConnected_nonId_exists_seq hconn hplus hvw.symm hsub
        (connected_induce_compl_singleton_of_not_isCutVertex hconn hw_nc hcard2) ha hb hua hub

end Claim1B

section DistThreeAndUnfrozen

variable {V α : Type*}

private lemma path_avoids_gated_set {G : SimpleGraph V} {S : Set V} {c : V}
    (hcS : c ∉ S) (hgate : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ∈ S ∨ b = c)
    {u w : V} (hu : u ∉ S) (hw : w ∉ S) {p : G.Walk u w} (hp : p.IsPath) :
    ∀ x ∈ p.support, x ∉ S := by
  classical
  intro x hx hxS
  let p₁ := p.takeUntil x hx
  let p₂ := p.dropUntil x hx
  have hcat : p₁.append p₂ = p := Walk.take_spec p hx
  obtain ⟨a₁, b₁, ha₁, _, hab₁, ha₁S, hb₁S⟩ :=
    exists_adj_crossing (· ∉ S) p₁ hu (not_not.mpr hxS)
  have hc1 : c ∈ p₁.support :=
    ((hgate b₁ (not_not.mp hb₁S) a₁ hab₁.symm).resolve_left ha₁S) ▸ ha₁
  obtain ⟨a₂, b₂, _, hb₂, hab₂, ha₂S, hb₂S⟩ := exists_adj_crossing (· ∈ S) p₂ hxS hw
  have hc2 : c ∈ p₂.support := ((hgate a₂ ha₂S b₂ hab₂).resolve_left hb₂S) ▸ hb₂
  have hc2_tail : c ∈ p₂.support.tail := by
    have hcons : x :: p₂.support.tail = p₂.support := by
      have h := List.cons_head_tail p₂.support_ne_nil
      rwa [Walk.head_support] at h
    rw [← hcons] at hc2
    exact (List.mem_cons.mp hc2).resolve_left (fun h ↦ hcS (h ▸ hxS))
  have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← Walk.support_append, hcat]; exact hp.support_nodup
  exact List.disjoint_of_nodup_append hnodup hc1 hc2_tail

/-- Distance-at-least-3 case of Claim `clm2B`: in a 2-connected graph `H` where every vertex other
than `v₀` has degree `d ≥ 3`, if some vertex `z` lies at distance at least `3` from `v₀`, then
there exist non-adjacent `x, y ≠ v₀` with a common neighbour whose removal leaves `H` connected. -/
theorem endblock_clm2B_case_dist3 {B : Type*} [Fintype B] {H : SimpleGraph B}
    [DecidableRel H.Adj] (hHconn : H.Connected) (hHnc : ∀ u : B, ¬ H.IsCutVertex u)
    {v₀ z : B} {d : ℕ} (hd : 3 ≤ d) (hdeg : ∀ x : B, x ≠ v₀ → H.degree x = d)
    (hdist : 3 ≤ H.dist v₀ z) :
    ∃ x y : B, x ≠ v₀ ∧ y ≠ v₀ ∧ x ≠ y ∧ ¬ H.Adj x y ∧
      (∃ w : B, H.Adj x w ∧ H.Adj w y) ∧ (H.induce ({x, y}ᶜ : Set B)).Connected := by
  classical
  have hz_ne : z ≠ v₀ := fun h ↦ by subst h; simp at hdist
  have hzv_nadj : ¬ H.Adj v₀ z := fun h ↦ by
    have := H.dist_le (Walk.cons h Walk.nil); simp at this; omega
  have hcardB : 4 ≤ Fintype.card B := by
    have hlt : (H.neighborFinset z).card < Fintype.card B :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
        H.loopless.irrefl z ((H.mem_neighborFinset z z).mp (h ▸ Finset.mem_univ z)))
    rw [H.card_neighborFinset_eq_degree, hdeg z hz_ne] at hlt; omega
  have hex_xy : ∃ x y : B, H.Adj z x ∧ H.Adj z y ∧ x ≠ y ∧ ¬ H.Adj x y := by
    by_contra hcl; push Not at hcl
    let S : Set B := {u | u = z ∨ H.Adj z u}
    obtain ⟨p⟩ := hHconn z v₀
    obtain ⟨a, b, _, _, hab, haS, hbS⟩ := exists_adj_crossing (· ∈ S) p (Or.inl rfl)
      (fun h ↦ h.elim (fun h' ↦ hz_ne h'.symm) (fun h' ↦ hzv_nadj h'.symm))
    rcases haS with rfl | hza
    · exact hbS (Or.inr hab)
    · have ha_ne : a ≠ v₀ := fun h ↦ hzv_nadj (h ▸ hza.symm)
      have hsub : insert z ((H.neighborFinset z).erase a) ⊆ H.neighborFinset a := by
        intro u hu; rw [H.mem_neighborFinset]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hza.symm
        · rw [Finset.mem_erase, H.mem_neighborFinset] at hu'
          exact hcl a u hza hu'.2 hu'.1.symm
      have ha_mem : a ∈ H.neighborFinset z := (H.mem_neighborFinset z a).mpr hza
      have hz_nmem : z ∉ (H.neighborFinset z).erase a := fun h ↦
        H.loopless.irrefl z ((H.mem_neighborFinset z z).mp (Finset.mem_of_mem_erase h))
      have heq : insert z ((H.neighborFinset z).erase a) = H.neighborFinset a :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_insert_of_notMem hz_nmem, Finset.card_erase_of_mem ha_mem,
            H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree, hdeg z hz_ne,
            hdeg a ha_ne]; omega)
      rcases Finset.mem_insert.mp (heq ▸ (H.mem_neighborFinset a b).mpr hab) with rfl | hb'
      · exact hbS (Or.inl rfl)
      · exact hbS (Or.inr ((H.mem_neighborFinset z b).mp (Finset.mem_of_mem_erase hb')))
  obtain ⟨x, y, hzx, hzy, hxy, hnadj⟩ := hex_xy
  have hxv : x ≠ v₀ := fun h ↦ hzv_nadj (h ▸ hzx.symm)
  have hyv : y ≠ v₀ := fun h ↦ hzv_nadj (h ▸ hzy.symm)
  have hxv_nadj : ¬ H.Adj x v₀ := fun h ↦ by
    have := H.dist_le (Walk.cons h.symm (Walk.cons hzx.symm Walk.nil)); simp at this; omega
  by_cases hconn_xy : (H.induce ({x, y}ᶜ : Set B)).Connected
  · exact ⟨x, y, hxv, hyv, hxy, hnadj, ⟨z, hzx.symm, hzy⟩, hconn_xy⟩
  · let Hx := H.induce ({x}ᶜ : Set B)
    have hHx_conn := connected_induce_compl_singleton_of_not_isCutVertex hHconn (hHnc x) (by omega)
    have hcard_Hx : 3 ≤ Fintype.card ({x}ᶜ : Set B) := by
      have h1 : Fintype.card ({x}ᶜ : Set B) = Fintype.card B - 1 := by
        rw [show Fintype.card ({x}ᶜ : Set B) = Fintype.card {u : B // ¬ u = x} from rfl,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    let y' : ({x}ᶜ : Set B) := ⟨y, hxy.symm⟩
    have hy'_cut : Hx.IsCutVertex y' := by
      by_contra hnc
      have hconn' := connected_induce_compl_singleton_of_not_isCutVertex hHx_conn hnc (by omega)
      apply hconn_xy
      let e : Hx.induce ({y'}ᶜ : Set ({x}ᶜ : Set B)) ≃g H.induce ({x, y}ᶜ : Set B) :=
        { toFun := fun u ↦ ⟨u.1.1, fun h ↦ h.elim u.1.2 (fun h' ↦ u.2 (Subtype.ext h'))⟩
          invFun := fun u ↦ ⟨⟨u.1, fun h ↦ u.2 (Or.inl h)⟩,
            fun h ↦ u.2 (Or.inr (congrArg Subtype.val h))⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp hconn'
    obtain ⟨B₁, B₂, hB12, hB₁, hB₂, ⟨c₁, ⟨hc₁B, hc₁cut⟩, hc₁uniq⟩,
        ⟨c₂, ⟨hc₂B, hc₂cut⟩, hc₂uniq⟩⟩ :=
      exists_two_endblocks_of_exists_isCutVertex hHx_conn ⟨y', hy'_cut⟩
    have hex_nbr : ∀ (C : Set ({x}ᶜ : Set B)) (c : ({x}ᶜ : Set B)),
        Hx.IsBlock C → c ∈ C → Hx.IsCutVertex c → (∀ u ∈ C, Hx.IsCutVertex u → u = c) →
        ∃ t ∈ C, t ≠ c ∧ H.Adj x t.1 := by
      intro C c hC hcC hccut hcu
      obtain ⟨u, huC, huc⟩ : ∃ u ∈ C, u ≠ c := by
        obtain ⟨a, ha, b, hb, hab⟩ := hC.nontrivial_of_not_isIsolated hcC hccut.not_isIsolated
        by_cases hac : a = c
        · exact ⟨b, hb, fun h ↦ hab (hac.trans h.symm)⟩
        · exact ⟨a, ha, hac⟩
      by_contra hno; push Not at hno; apply hHnc c.1
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      refine ⟨u.1, x, fun h ↦ huc (Subtype.ext h), Ne.symm c.2, hHconn u.1 x, fun p ↦ ?_⟩
      let Q : B → Prop := fun w ↦ ∃ w' : ({x}ᶜ : Set B), w'.1 = w ∧ w' ∈ C ∧ w' ≠ c
      obtain ⟨a, b, _, hb, hab, ⟨a', rfl, ha'C, ha'c⟩, hQb⟩ :=
        exists_adj_crossing Q p ⟨u, rfl, huC, huc⟩ (fun ⟨w', hw', _, _⟩ ↦ w'.2 hw')
      have hb_ne_x : b ≠ x := fun hbx ↦ hno a' ha'C ha'c (hbx ▸ hab.symm)
      have hb'C : (⟨b, hb_ne_x⟩ : ({x}ᶜ : Set B)) ∈ C :=
        forall_adj_mem_isBlock_of_not_isCutVertex hC ha'C (fun h ↦ ha'c (hcu a' ha'C h)) hab
      have hbc : (⟨b, hb_ne_x⟩ : ({x}ᶜ : Set B)) = c := by
        by_contra hne; exact hQb ⟨⟨b, hb_ne_x⟩, rfl, hb'C, hne⟩
      exact (congrArg Subtype.val hbc) ▸ hb
    obtain ⟨x₁, hx₁B, hx₁c, hxx₁⟩ :=
      hex_nbr B₁ c₁ hB₁ hc₁B hc₁cut (fun u hu hcut ↦ hc₁uniq u ⟨hu, hcut⟩)
    obtain ⟨x₂, hx₂B, hx₂c, hxx₂⟩ :=
      hex_nbr B₂ c₂ hB₂ hc₂B hc₂cut (fun u hu hcut ↦ hc₂uniq u ⟨hu, hcut⟩)
    have hx₁_nc : ¬ Hx.IsCutVertex x₁ := fun h ↦ hx₁c (hc₁uniq x₁ ⟨hx₁B, h⟩)
    have hx₂_nc : ¬ Hx.IsCutVertex x₂ := fun h ↦ hx₂c (hc₂uniq x₂ ⟨hx₂B, h⟩)
    have hx₁_nB₂ : x₁ ∉ B₂ := fun h ↦ hx₁_nc (hB₁.isCutVertex_of_ne hB₂ hB12 hx₁B h)
    have hx₂_nB₁ : x₂ ∉ B₁ := fun h ↦ hx₂_nc (hB₁.isCutVertex_of_ne hB₂ hB12 h hx₂B)
    have hx₁₂_ne : x₁ ≠ x₂ := fun h ↦ hx₂_nB₁ (h ▸ hx₁B)
    have hx₁₂_nadj : ¬ H.Adj x₁.1 x₂.1 := fun hadj ↦
      hx₂_nB₁ (forall_adj_mem_isBlock_of_not_isCutVertex hB₁ hx₁B hx₁_nc hadj)
    refine ⟨x₁.1, x₂.1, fun h ↦ hxv_nadj (h ▸ hxx₁), fun h ↦ hxv_nadj (h ▸ hxx₂),
      fun h ↦ hx₁₂_ne (Subtype.ext h), hx₁₂_nadj, ⟨x, hxx₁.symm, hxx₂⟩, ?_⟩
    let S₁ : Set ({x}ᶜ : Set B) := B₁ \ {c₁}
    let S₂ : Set ({x}ᶜ : Set B) := B₂ \ {c₂}
    have hgate1 : ∀ a ∈ S₁, ∀ b, Hx.Adj a b → b ∈ S₁ ∨ b = c₁ := fun a ha b hab ↦ by
      have hbB := forall_adj_mem_isBlock_of_not_isCutVertex hB₁ ha.1
        (fun h ↦ ha.2 (hc₁uniq a ⟨ha.1, h⟩)) hab
      exact if hbc : b = c₁ then Or.inr hbc else Or.inl ⟨hbB, hbc⟩
    have hgate2 : ∀ a ∈ S₂, ∀ b, Hx.Adj a b → b ∈ S₂ ∨ b = c₂ := fun a ha b hab ↦ by
      have hbB := forall_adj_mem_isBlock_of_not_isCutVertex hB₂ ha.1
        (fun h ↦ ha.2 (hc₂uniq a ⟨ha.1, h⟩)) hab
      exact if hbc : b = c₂ then Or.inr hbc else Or.inl ⟨hbB, hbc⟩
    have hc₁_nS₂ : c₁ ∉ S₂ := fun h ↦ h.2 (hc₂uniq c₁ ⟨h.1, hc₁cut⟩)
    have hc₂_nS₁ : c₂ ∉ S₁ := fun h ↦ h.2 (hc₁uniq c₂ ⟨h.1, hc₂cut⟩)
    let U : Set B := ({x₁.1, x₂.1}ᶜ : Set B)
    have hc₁U : c₁.1 ∈ U := by
      rintro (h | h)
      · exact hx₁c (Subtype.ext h.symm)
      · have h' : x₂ = c₁ := Subtype.ext h.symm
        exact hx₂c (h'.trans (hc₂uniq c₁ ⟨h' ▸ hx₂B, hc₁cut⟩))
    have hreach_U : ∀ (u : ({x}ᶜ : Set B)) (hu1 : u ≠ x₁) (hu2 : u ≠ x₂) (huU : u.1 ∈ U),
        (H.induce U).Reachable ⟨u.1, huU⟩ ⟨c₁.1, hc₁U⟩ := by
      have hreach_R : ∀ w : ({x}ᶜ : Set B), w ∉ S₁ → w ∉ S₂ →
          ∀ (hwU : w.1 ∈ U), (H.induce U).Reachable ⟨w.1, hwU⟩ ⟨c₁.1, hc₁U⟩ := by
        intro w hw1 hw2 hwU
        obtain ⟨p⟩ := hHx_conn w c₁
        let q := p.toPath
        have hq1 := path_avoids_gated_set (S := S₁) (fun h ↦ h.2 rfl) hgate1 hw1
          (fun h ↦ h.2 rfl) q.2
        have hq2 := path_avoids_gated_set (S := S₂) (fun h ↦ h.2 rfl) hgate2 hw2 hc₁_nS₂ q.2
        have hsupp : ∀ a ∈ (q.1.map (Embedding.induce ({x}ᶜ : Set B)).toHom).support, a ∈ U := by
          intro a ha; rw [Walk.support_map, List.mem_map] at ha
          obtain ⟨a', ha', rfl⟩ := ha
          rintro (h | h)
          · have heq : a' = x₁ := Subtype.ext h; exact hq1 a' ha' ⟨heq ▸ hx₁B, heq ▸ hx₁c⟩
          · have heq : a' = x₂ := Subtype.ext h; exact hq2 a' ha' ⟨heq ▸ hx₂B, heq ▸ hx₂c⟩
        exact ⟨liftWalkInduce (q.1.map (Embedding.induce ({x}ᶜ : Set B)).toHom) hwU hc₁U hsupp⟩
      have hreach_B : ∀ (C : Set ({x}ᶜ : Set B)) (c x' : ({x}ᶜ : Set B)),
          Hx.IsBlock C → c ∈ C → x' ∈ C → x' ≠ c → (∀ u ∈ C, u ≠ x' → u.1 ∈ U) →
          ∀ u ∈ C, ∀ (_ : u ≠ x') (huU : u.1 ∈ U) (hcU : c.1 ∈ U),
            (H.induce U).Reachable ⟨u.1, huU⟩ ⟨c.1, hcU⟩ := by
        intro C c x' hC hcC hx'C hx'c hCU u huC hux' huU hcU
        obtain ⟨p, hp⟩ :=
          (hC.connected ⟨u, huC⟩ ⟨c, hcC⟩).exists_walk_notMem_support_of_not_isCutVertex
            (hC.not_isCutVertex ⟨x', hx'C⟩) (fun h ↦ hux' (congrArg Subtype.val h))
            (fun h ↦ hx'c (congrArg Subtype.val h).symm)
        let fC : (Hx.induce C) →g H :=
          (Embedding.induce ({x}ᶜ : Set B)).toHom.comp (Embedding.induce C).toHom
        have hsupp : ∀ a ∈ (p.map fC).support, a ∈ U := by
          intro a ha; rw [Walk.support_map, List.mem_map] at ha
          obtain ⟨a', ha', rfl⟩ := ha
          exact hCU a'.1 a'.2 fun h ↦ hp ((Subtype.ext h : a' = ⟨x', hx'C⟩) ▸ ha')
        exact ⟨liftWalkInduce (p.map fC) huU hcU hsupp⟩
      intro u hu1 hu2 huU
      by_cases huS1 : u ∈ S₁
      · exact hreach_B B₁ c₁ x₁ hB₁ hc₁B hx₁B hx₁c (fun w hwB hwx1 ↦ by
          rintro (h | h)
          · exact hwx1 (Subtype.ext h)
          · exact hx₂_nB₁ ((Subtype.ext h : w = x₂) ▸ hwB)) u huS1.1 hu1 huU hc₁U
      · by_cases huS2 : u ∈ S₂
        · have hc₂U : c₂.1 ∈ U := by
            rintro (h | h)
            · have h' : x₁ = c₂ := Subtype.ext h.symm
              exact hx₁c (h'.trans (hc₁uniq c₂ ⟨h' ▸ hx₁B, hc₂cut⟩))
            · exact hx₂c (Subtype.ext h.symm)
          exact (hreach_B B₂ c₂ x₂ hB₂ hc₂B hx₂B hx₂c (fun w hwB hwx2 ↦ by
            rintro (h | h)
            · exact hx₁_nB₂ ((Subtype.ext h : w = x₁) ▸ hwB)
            · exact hwx2 (Subtype.ext h)) u huS2.1 hu2 huU hc₂U).trans
            (hreach_R c₂ hc₂_nS₁ (fun h ↦ h.2 rfl) hc₂U)
        · exact hreach_R u huS1 huS2 huU
    have hxU : x ∈ U := fun h ↦ h.elim (fun h' ↦ x₁.2 h'.symm) (fun h' ↦ x₂.2 h'.symm)
    have hreach_x : (H.induce U).Reachable ⟨x, hxU⟩ ⟨c₁.1, hc₁U⟩ := by
      have hcard_x : (H.neighborFinset x).card ≥ 3 := by
        rw [H.card_neighborFinset_eq_degree, hdeg x hxv]; exact hd
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        have hle := Finset.card_sdiff_add_card_inter (H.neighborFinset x) {x₁.1, x₂.1}
        have hint : (H.neighborFinset x ∩ {x₁.1, x₂.1}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega : 0 < ((H.neighborFinset x) \ {x₁.1, x₂.1}).card)
      rw [Finset.mem_sdiff, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hw
      have hwU : w ∈ U := fun h ↦ h.elim hw.2.1 hw.2.2
      exact (Adj.reachable (show (H.induce U).Adj ⟨x, hxU⟩ ⟨w, hwU⟩ from hw.1)).trans
        (hreach_U ⟨w, hw.1.ne.symm⟩ (fun h ↦ hw.2.1 (congrArg Subtype.val h))
          (fun h ↦ hw.2.2 (congrArg Subtype.val h)) hwU)
    have : Nonempty U := ⟨⟨c₁.1, hc₁U⟩⟩
    have hto : ∀ a : U, (H.induce U).Reachable a ⟨c₁.1, hc₁U⟩ := fun a ↦ by
      by_cases hax : a.1 = x
      · exact (Subtype.ext hax : a = ⟨x, hxU⟩) ▸ hreach_x
      · exact hreach_U ⟨a.1, hax⟩ (fun h ↦ a.2 (Or.inl (congrArg Subtype.val h)))
          (fun h ↦ a.2 (Or.inr (congrArg Subtype.val h))) a.2
    exact Connected.mk fun a b ↦ (hto a).trans (hto b).symm

/-- A vertex `z` with `|(L z)| ≥ deg(z) + 1` that has two distinct neighbours receiving the same
colour is unfrozen. -/
theorem isVertexUnfrozen_of_common_color [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {c : G.Coloring α}
    {z x y : V} (hz1 : IsPlusListAt G L 1 z) (hxy : x ≠ y)
    (hzx : G.Adj z x) (hzy : G.Adj z y) (heq : c x = c y) :
    IsVertexUnfrozen G L c z := by
  classical
  let used := insert (c z) (((G.neighborFinset z).erase y).image c)
  have hy_mem : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hzy
  have hdeg_pos : 1 ≤ G.degree z := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hused_le : used.card ≤ G.degree z :=
    (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le 1).trans
      (by rw [Finset.card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree,
        Nat.sub_add_cancel hdeg_pos]))
  have hlt : (L z ∩ used).card < (L z).card := by
    have h1 : (L z ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : G.degree z + 1 ≤ (L z).card := hz1; omega
  obtain ⟨col, hcolL, hcolu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h ↦ by
      rw [h] at hlt; exact lt_irrefl _ hlt))
  have hcol_nused : col ∉ used := fun h ↦ hcolu (Finset.mem_inter.mpr ⟨hcolL, h⟩)
  refine ⟨col, hcolL, fun h ↦ hcol_nused (h ▸ Finset.mem_insert_self _ _), fun u hzu hcu ↦ ?_⟩
  by_cases huy : u = y
  · subst huy
    exact hcol_nused (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x, Finset.mem_erase.mpr ⟨hxy, (G.mem_neighborFinset z x).mpr hzx⟩, heq.trans hcu⟩))
  · exact hcol_nused (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨u, Finset.mem_erase.mpr ⟨huy, (G.mem_neighborFinset z u).mpr hzu⟩, hcu⟩))

/-- Recolour a single vertex `u` to an available colour `col ∈ L u` in at most `1` step, leaving
all other vertices unchanged. -/
theorem recolor_step_to_target {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧ (∀ z : V, z ≠ u → c z = a z) ∧ seq.length - 1 ≤ 1 := by
  classical
  by_cases hau : a u = col
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  · let c := a.recolorVertex u col hnbr
    exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
      by simp [c], fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private def dupColoring [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (hN_eq : ∀ z : V, G.Adj z x ↔ G.Adj z y)
    (c : (G.induce ({y}ᶜ : Set V)).Coloring α) : G.Coloring α :=
  Coloring.mk (fun z ↦ if hz : z = y then c ⟨x, hxy⟩ else c ⟨z, hz⟩) fun {u₁ u₂} hadj ↦ by
    by_cases h1 : u₁ = y <;> by_cases h2 : u₂ = y
    · rw [h1, h2] at hadj; exact (G.loopless.irrefl y hadj).elim
    · simp only [h1, h2, ↓reduceDIte]
      exact c.valid ((hN_eq u₂).mpr (h1 ▸ hadj.symm)).symm
    · simp only [h1, h2, ↓reduceDIte]
      exact c.valid ((hN_eq u₁).mpr (h2 ▸ hadj))
    · simp only [h1, h2, ↓reduceDIte]; exact c.valid hadj

/-- Lifting an `L`-recolouring sequence on `G - y` to `G` when `x ≠ y` are non-adjacent twins
(`N_G(x) = N_G(y)`) with `L x = L y` and `a y = a x`, `b y = b x`, at most doubling the number
of steps. -/
theorem lift_seq_twin_vertex {G : SimpleGraph V} {L : V → Finset α}
    {x y : V} (hxy : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hN_eq : ∀ z : V, G.Adj z x ↔ G.Adj z y) (hL_eq : L x = L y)
    {a b : G.Coloring α} (hay : a y = a x) (hby : b y = b x)
    (seq' : List ((G.induce ({y}ᶜ : Set V)).Coloring α))
    (hseq' : IsListRecoloringSeqFrom (fun u ↦ L u.1)
      (a.induce ({y}ᶜ : Set V)) (b.induce ({y}ᶜ : Set V)) seq') :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 2 * (seq'.length - 1) := by
  classical
  let ext := dupColoring (α := α) hxy hN_eq
  have hext_eq : ∀ (c : (G.induce ({y}ᶜ : Set V)).Coloring α) (z : V),
      ext c z = if hz : z = y then c ⟨x, hxy⟩ else c ⟨z, hz⟩ := fun _ _ ↦ rfl
  have hext_L : ∀ c : (G.induce ({y}ᶜ : Set V)).Coloring α,
      c.RespectsList (fun u ↦ L u.1) → (ext c).RespectsList L := fun c hc z ↦ by
    rw [hext_eq]; split_ifs with hz
    · rw [hz, ← hL_eq]; exact hc ⟨x, hxy⟩
    · exact hc ⟨z, hz⟩
  have hext_step : ∀ {c₁ c₂ : (G.induce ({y}ᶜ : Set V)).Coloring α},
      c₁.RespectsList (fun u ↦ L u.1) → c₂.RespectsList (fun u ↦ L u.1) →
      (∃ u : ({y}ᶜ : Set V), ∀ w : ({y}ᶜ : Set V), w ≠ u → c₁ w = c₂ w) →
      ∃ seq : List (G.Coloring α),
        IsListRecoloringSeqFrom L (ext c₁) (ext c₂) seq ∧ seq.length - 1 ≤ 2 := by
    intro c₁ c₂ hc₁ hc₂ ⟨u, hu⟩
    by_cases hux : u.1 = x
    · have hnbr_x : ∀ z : V, G.Adj x z → ext c₁ z ≠ c₂ ⟨x, hxy⟩ := by
        intro z hxz
        have hzy : z ≠ y := fun h ↦ hxy_nadj (h ▸ hxz)
        rw [hext_eq]; simp only [hzy, ↓reduceDIte]
        rw [hu ⟨z, hzy⟩ (fun h ↦ hxz.ne.symm ((congrArg Subtype.val h).trans hux))]
        exact c₂.valid hxz.symm
      let cmid := (ext c₁).recolorVertex x (c₂ ⟨x, hxy⟩) hnbr_x
      have h1 : IsListRecoloringSeqFrom L (ext c₁) cmid [ext c₁, cmid] :=
        IsListRecoloringSeqFrom.of_recolorVertex (hext_L c₁ hc₁) x (c₂ ⟨x, hxy⟩) hnbr_x
          (hc₂ ⟨x, hxy⟩)
      have h2_eq : ∀ z : V, z ≠ y → cmid z = ext c₂ z := by
        intro z hzy
        by_cases hzx : z = x
        · subst hzx; rw [Coloring.recolorVertex_self, hext_eq]; simp only [hxy, ↓reduceDIte]
        · rw [Coloring.recolorVertex_of_ne _ _ _ _ hzx, hext_eq, hext_eq]
          simp only [hzy, ↓reduceDIte]
          exact hu ⟨z, hzy⟩ (fun h ↦ hzx ((congrArg Subtype.val h).trans hux))
      have h2 : IsListRecoloringSeqFrom L cmid (ext c₂) [cmid, ext c₂] := by
        refine ⟨⟨?_, rfl, rfl⟩, fun d hd ↦ ?_⟩
        · rw [isRecoloringSeq_iff]
          exact List.IsChain.cons_cons ⟨y, h2_eq⟩ (List.IsChain.singleton _)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact h1.2 _ (by simp)
          · rw [List.mem_singleton.mp hd']; exact hext_L c₂ hc₂
      exact ⟨[ext c₁, cmid] ++ [cmid, ext c₂].tail, h1.append h2, by simp⟩
    · have h1_eq : ∀ z : V, z ≠ u.1 → ext c₁ z = ext c₂ z := fun z hzu ↦ by
        rw [hext_eq, hext_eq]; split_ifs with hzy
        · exact hu ⟨x, hxy⟩ (fun h ↦ hux (congrArg Subtype.val h).symm)
        · exact hu ⟨z, hzy⟩ (fun h ↦ hzu (congrArg Subtype.val h))
      refine ⟨[ext c₁, ext c₂], ⟨⟨?_, rfl, rfl⟩, fun d hd ↦ ?_⟩, by simp⟩
      · rw [isRecoloringSeq_iff]
        exact List.IsChain.cons_cons ⟨u.1, h1_eq⟩ (List.IsChain.singleton _)
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact hext_L c₁ hc₁
        · rw [List.mem_singleton.mp hd']; exact hext_L c₂ hc₂
  have hl_gen : ∀ (s : List ((G.induce ({y}ᶜ : Set V)).Coloring α))
      (a' b' : (G.induce ({y}ᶜ : Set V)).Coloring α),
      IsListRecoloringSeqFrom (fun u ↦ L u.1) a' b' s →
      ∃ seq : List (G.Coloring α),
        IsListRecoloringSeqFrom L (ext a') (ext b') seq ∧ seq.length - 1 ≤ 2 * (s.length - 1) := by
    intro s
    induction s with
    | nil =>
      intro a' b' hs
      rw [isListRecoloringSeqFrom_iff] at hs
      exact (hs.1.ne_nil rfl).elim
    | cons c₁ rest ih =>
      intro a' b' hs
      cases rest with
      | nil =>
        have ha' : c₁ = a' := by simpa using hs.1.2.1
        have hb' : c₁ = b' := by simpa using hs.1.2.2
        subst ha' hb'
        exact ⟨[ext c₁], IsListRecoloringSeqFrom.refl (hext_L c₁ (hs.2 c₁ (by simp))), by simp⟩
      | cons c₂ tl =>
        have ha' : c₁ = a' := by simpa using hs.1.2.1
        subst ha'
        obtain ⟨hstep, htail⟩ := isRecoloringSeq_cons_cons.mp hs.1.1
        have hrest : IsListRecoloringSeqFrom (fun u ↦ L u.1) c₂ b' (c₂ :: tl) :=
          ⟨⟨htail, rfl, by simpa using hs.1.2.2⟩,
            fun d hd ↦ hs.2 d (List.mem_cons_of_mem _ hd)⟩
        obtain ⟨s₁, hs₁, hl₁⟩ := hext_step (hs.2 c₁ (by simp)) (hs.2 c₂ (by simp)) hstep
        obtain ⟨s₂, hs₂, hl₂⟩ := ih c₂ b' hrest
        refine ⟨s₁ ++ s₂.tail, hs₁.append hs₂, ?_⟩
        have hne1 : 1 ≤ s₁.length := List.length_pos_of_ne_nil hs₁.1.ne_nil
        have hne2 : 1 ≤ s₂.length := List.length_pos_of_ne_nil hs₂.1.ne_nil
        simp only [List.length_append, List.length_tail, List.length_cons] at hl₂ ⊢
        omega
  obtain ⟨seq, hseq, hlen⟩ := hl_gen seq' (a.induce ({y}ᶜ : Set V)) (b.induce ({y}ᶜ : Set V)) hseq'
  have hext_a : ext (a.induce ({y}ᶜ : Set V)) = a := by
    ext t; rw [hext_eq]; split_ifs with ht
    · exact ht ▸ hay.symm
    · rfl
  have hext_b : ext (b.induce ({y}ᶜ : Set V)) = b := by
    ext t; rw [hext_eq]; split_ifs with ht
    · exact ht ▸ hby.symm
    · rfl
  rw [hext_a, hext_b] at hseq
  exact ⟨seq, hseq, hlen⟩

end DistThreeAndUnfrozen

end Papers.arxiv_2505_08020
