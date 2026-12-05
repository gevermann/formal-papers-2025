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
public import Papers.arxiv_2505_17314.CSPCases2
public import Papers.arxiv_2505_17314.CSPWrap

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-3 CSP Padding, Unified Case 1/2/3 Target Instance, and Word-Sequence Identities

Constructs the in-place isolated-vertex padding routine (`padHypergraph`, `padInPlaceCode`),
unified Case 1/2/3 target CSP instance (`deg3TargetInstance`, `deg3Threshold`), and encoding word
identities (`mem_targetGraph_codes_iff`, `intraPartSymConstraints_words_eq`) for **Theorem 4.2
(Part 2)** (`article.tex:469–471`, `d ≥ 3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev exec_load' := @reg_exec_load
private abbrev exec_bin' := @reg_exec_bin
private abbrev exec_store' := @reg_exec_store

/-! ### 1. Isolated-Vertex Padding and In-Place Word-RAM Header Update -/

/-- Pad a `3`-uniform hypergraph `H` on `Fin N` with `N_cap` isolated vertices in
`Fin (N + N_cap)`. -/
@[expose] def padHypergraph {N : ℕ} (N_cap : ℕ)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    TauCeti.UniformHypergraph 3 (Fin (N + N_cap)) where
  edges := H.edges.image fun e ↦ e.map (Fin.castLEEmb (Nat.le_add_right N N_cap))
  edge_card _ he' := by
    obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp he'
    rw [Finset.card_map]
    exact H.edge_card e heH

/-- `padHypergraph N_cap H` has the exact same number of hyperedges as `H`. -/
@[simp] theorem card_edges_padHypergraph {N : ℕ} (N_cap : ℕ)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    (padHypergraph N_cap H).edges.card = H.edges.card := by
  let emb := Fin.castLEEmb (Nat.le_add_right N N_cap)
  refine Finset.card_image_of_injective _ fun e₁ e₂ hEq ↦ ?_
  ext v
  simpa [emb] using congrArg (emb v ∈ ·) hEq

/-- For `3 < k`, adding `N_cap` isolated vertices preserves `k`-clique existence. -/
theorem hasClique_padHypergraph_iff {N k : ℕ} (N_cap : ℕ) (hk : 3 < k)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    UniformHypergraph.HasClique (padHypergraph N_cap H) k ↔ UniformHypergraph.HasClique H k := by
  let emb := Fin.castLEEmb (Nat.le_add_right N N_cap)
  constructor
  · rintro ⟨S', hScard', hSclq'⟩
    have hv_lt : ∀ w ∈ S', w.val < N := fun w hw ↦ by
      have her_card : 2 ≤ (S'.erase w).card := by
        rw [Finset.card_erase_of_mem hw, hScard']; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq her_card
      have hw_notT : w ∉ T := fun hm ↦ (Finset.mem_erase.mp (hTsub hm)).1 rfl
      have hins_sub : insert w T ⊆ S' := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hw
        · exact Finset.erase_subset w S' (hTsub hz')
      have hins_card : (insert w T).card = 3 := by
        rw [Finset.card_insert_of_notMem hw_notT, hTcard]
      have he_mem := hSclq' (insert w T) hins_sub hins_card
      obtain ⟨e, _, heEq⟩ := Finset.mem_image.mp he_mem
      have hw_map : w ∈ e.map emb := heEq ▸ Finset.mem_insert_self w T
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw_map
      exact v.isLt
    let S : Finset (Fin N) := Finset.univ.filter fun v ↦ emb v ∈ S'
    have hmap_S : S.map emb = S' := by
      ext w
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hv, fun hw ↦ ?_⟩
      exact ⟨⟨w.val, hv_lt w hw⟩, by simpa [emb] using hw, Fin.ext rfl⟩
    refine ⟨S, by rw [← Finset.card_map emb, hmap_S]; exact hScard', fun e heS he3 ↦ ?_⟩
    have hsub' : e.map emb ⊆ S' := by rw [← hmap_S]; exact Finset.map_subset_map.mpr heS
    have he'_mem := hSclq' (e.map emb) hsub' (by rw [Finset.card_map]; exact he3)
    obtain ⟨e₀, he₀H, hEq⟩ := Finset.mem_image.mp he'_mem
    have he_eq : e₀ = e := by
      ext v
      simpa [emb] using congrArg (emb v ∈ ·) hEq
    exact he_eq ▸ he₀H
  · rintro ⟨S, hScard, hSclq⟩
    refine ⟨S.map emb, by rw [Finset.card_map]; exact hScard, fun e' he'S he'3 ↦ ?_⟩
    let e : Finset (Fin N) := S.filter fun v ↦ emb v ∈ e'
    have hmap_e : e.map emb = e' := by
      ext w
      simp only [e, Finset.mem_map, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨_, hve⟩, hEq⟩ ↦ hEq ▸ hve, fun hw ↦ ?_⟩
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp (he'S hw)
      exact ⟨v, ⟨hvS, hw⟩, rfl⟩
    have he_card : e.card = 3 := by rw [← Finset.card_map emb, hmap_e]; exact he'3
    exact Finset.mem_image.mpr ⟨e, hSclq e (Finset.filter_subset _ S) he_card, hmap_e⟩

private def revLexLt : List ℕ → List ℕ → Prop
  | [], [] => False
  | x :: xs, y :: ys => revLexLt xs ys ∨ (xs = ys ∧ x < y)
  | _, _ => False

private lemma listBaseCode_lt_iff_revLexLt {B : ℕ} (hB : 0 < B) :
    ∀ {xs ys : List ℕ}, xs.length = ys.length →
      (∀ x ∈ xs, x < B) → (∀ y ∈ ys, y < B) →
      (listBaseCode B xs < listBaseCode B ys ↔ revLexLt xs ys)
  | [], [], _, _, _ => by simp [listBaseCode, revLexLt]
  | x :: xs, y :: ys, hlen, hxs, hys => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have hx : x < B := hxs x List.mem_cons_self
    have hy : y < B := hys y List.mem_cons_self
    have hxs' : ∀ a ∈ xs, a < B := fun a ha ↦ hxs a (List.mem_cons_of_mem x ha)
    have hys' : ∀ b ∈ ys, b < B := fun b hb ↦ hys b (List.mem_cons_of_mem y hb)
    have ih := listBaseCode_lt_iff_revLexLt hB hlen' hxs' hys'
    have heq_iff : listBaseCode B xs = listBaseCode B ys ↔ xs = ys :=
      ⟨listBaseCode_inj hB hlen' hxs' hys', congrArg (listBaseCode B)⟩
    simp only [listBaseCode_cons, revLexLt, ← ih, ← heq_iff]
    rcases lt_trichotomy (listBaseCode B xs) (listBaseCode B ys) with hlt | heq | hgt
    · have h1 : x + B * listBaseCode B xs < y + B * listBaseCode B ys := by
        calc x + B * listBaseCode B xs < B + B * listBaseCode B xs := Nat.add_lt_add_right hx _
          _ = B * (listBaseCode B xs + 1) := by ring
          _ ≤ B * listBaseCode B ys := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hlt)
          _ ≤ y + B * listBaseCode B ys := Nat.le_add_left _ _
      simp [h1, hlt]
    · simp [heq]
    · have h1 : y + B * listBaseCode B ys < x + B * listBaseCode B xs := by
        calc y + B * listBaseCode B ys < B + B * listBaseCode B ys := Nat.add_lt_add_right hy _
          _ = B * (listBaseCode B ys + 1) := by ring
          _ ≤ B * listBaseCode B xs := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hgt)
          _ ≤ x + B * listBaseCode B xs := Nat.le_add_left _ _
      have hnl1 : ¬(x + B * listBaseCode B xs < y + B * listBaseCode B ys) := by omega
      have hnl2 : ¬(listBaseCode B xs < listBaseCode B ys) := by omega
      have hne : listBaseCode B xs ≠ listBaseCode B ys := by omega
      simp [hnl1, hnl2, hne]

private lemma list_eq_of_pairwise_lt_and_mem :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: l₁, b :: l₂, hp₁, hp₂, hmem => by
    obtain ⟨ha_lt, hp₁'⟩ := List.pairwise_cons.mp hp₁
    obtain ⟨hb_lt, hp₂'⟩ := List.pairwise_cons.mp hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha₂
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb₁
        · rfl
        · exact absurd (lt_trans (ha_lt b hb₁) (hb_lt a ha₂)) (Nat.lt_irrefl a)
    rw [← hab] at hb_lt hmem ⊢
    congr 1
    refine list_eq_of_pairwise_lt_and_mem hp₁' hp₂' fun x ↦ ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx₁)) with hxa | hx₂
      · subst x; exact absurd (ha_lt a hx₁) (Nat.lt_irrefl a)
      · exact hx₂
    · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx₂)) with hxa | hx₁
      · subst x; exact absurd (hb_lt a hx₂) (Nat.lt_irrefl a)
      · exact hx₁

private lemma pairwise_lt_finset_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hnd := Finset.sort_nodup S (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun hEq ↦
      Nat.ne_of_lt hij (congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq))

/-- `encodeUniformHypergraph` of `padHypergraph N_cap H` shares the exact same edge-word tail as
`encodeUniformHypergraph N H`, differing only at header word `0` (`N + N_cap` vs `N`). -/
theorem encodeUniformHypergraph_padHypergraph {N : ℕ} (N_cap : ℕ)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    ∃ tail : List ℕ,
      encodeUniformHypergraph N H = N :: H.edges.card :: tail ∧
      encodeUniformHypergraph (N + N_cap) (padHypergraph N_cap H) =
        (N + N_cap) :: H.edges.card :: tail := by
  by_cases hN0 : N = 0
  · subst hN0
    have hemp1 : H.edges = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      have hc := H.edge_card e he
      have h0 : e = ∅ := Finset.eq_empty_of_forall_notMem fun v _ ↦ Fin.elim0 v
      rw [h0, Finset.card_empty] at hc; omega
    have hemp2 : (padHypergraph N_cap H).edges = ∅ := by simp [padHypergraph, hemp1]
    exact ⟨[], by rw [encodeUniformHypergraph_empty _ _ hemp1]; simp [hemp1],
      by rw [encodeUniformHypergraph_empty _ _ hemp2]; simp [hemp1]⟩
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    let N' := N + N_cap
    have hN' : 0 < N' := by omega
    let emb := Fin.castLEEmb (Nat.le_add_right N N_cap)
    have hedge_list_eq : ∀ e : Finset (Fin N), edgeSortedList (e.map emb) = edgeSortedList e :=
      fun e ↦ by
        rw [edgeSortedList_eq_sort, edgeSortedList_eq_sort]; congr 1; ext x; simp [emb]
    let S₁ : Finset ℕ := H.edges.image fun e ↦ listBaseCode N (edgeSortedList e)
    let S₂ : Finset ℕ :=
      (padHypergraph N_cap H).edges.image fun e' ↦ listBaseCode N' (edgeSortedList e')
    let f (c : ℕ) : ℕ := listBaseCode N' (decodeBaseList N 3 c)
    have hdec_S₁ : ∀ c ∈ S₁, ∃ e ∈ H.edges,
        decodeBaseList N 3 c = edgeSortedList e ∧ f c = listBaseCode N' (edgeSortedList e) :=
      fun c hc ↦ by
        obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp hc
        have hlen3 : (edgeSortedList e).length = 3 :=
          (length_edgeSortedList e).trans (H.edge_card e heH)
        have hdec : decodeBaseList N 3 (listBaseCode N (edgeSortedList e)) = edgeSortedList e := by
          conv_lhs => rw [← hlen3]
          exact decodeBaseList_listBaseCode hN fun x hx ↦ mem_edgeSortedList_lt e hx
        exact ⟨e, heH, hdec, by dsimp only [f]; rw [hdec]⟩
    have hsort_eq : S₂.sort (· ≤ ·) = (S₁.sort (· ≤ ·)).map f := by
      refine list_eq_of_pairwise_lt_and_mem (pairwise_lt_finset_sort S₂) ?_ fun x ↦ ?_
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hlt ↦ ?_) (pairwise_lt_finset_sort S₁)
        rw [Finset.mem_sort] at hc₁ hc₂
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hc₂
        have hlen_eq : (edgeSortedList e₁).length = (edgeSortedList e₂).length := by
          rw [length_edgeSortedList, length_edgeSortedList, H.edge_card e₁ he₁, H.edge_card e₂ he₂]
        rw [listBaseCode_lt_iff_revLexLt hN hlen_eq (fun _ hv ↦ mem_edgeSortedList_lt e₁ hv)
          (fun _ hv ↦ mem_edgeSortedList_lt e₂ hv)] at hlt
        have hd₁ : decodeBaseList N 3 (listBaseCode N (edgeSortedList e₁)) = edgeSortedList e₁ := by
          conv_lhs => rw [← (length_edgeSortedList e₁).trans (H.edge_card e₁ he₁)]
          exact decodeBaseList_listBaseCode hN fun x hx ↦ mem_edgeSortedList_lt e₁ hx
        have hd₂ : decodeBaseList N 3 (listBaseCode N (edgeSortedList e₂)) = edgeSortedList e₂ := by
          conv_lhs => rw [← (length_edgeSortedList e₂).trans (H.edge_card e₂ he₂)]
          exact decodeBaseList_listBaseCode hN fun x hx ↦ mem_edgeSortedList_lt e₂ hx
        dsimp only [f]
        rw [hd₁, hd₂, listBaseCode_lt_iff_revLexLt hN' hlen_eq
          (fun _ hv ↦ (mem_edgeSortedList_lt e₁ hv).trans_le (Nat.le_add_right N N_cap))
          (fun _ hv ↦ (mem_edgeSortedList_lt e₂ hv).trans_le (Nat.le_add_right N N_cap))]
        exact hlt
      · rw [Finset.mem_sort, List.mem_map]
        simp only [Finset.mem_sort, S₂, padHypergraph, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨e, heH, rfl⟩, rfl⟩
          rw [hedge_list_eq e]
          refine ⟨listBaseCode N (edgeSortedList e), Finset.mem_image.mpr ⟨e, heH, rfl⟩, ?_⟩
          obtain ⟨_, _, hd₀, hf₀⟩ :=
            hdec_S₁ (listBaseCode N (edgeSortedList e)) (Finset.mem_image.mpr ⟨e, heH, rfl⟩)
          have hlen3 : (edgeSortedList e).length = 3 :=
            (length_edgeSortedList e).trans (H.edge_card e heH)
          have hdec_e : decodeBaseList N 3 (listBaseCode N (edgeSortedList e)) =
              edgeSortedList e := by
            conv_lhs => rw [← hlen3]
            exact decodeBaseList_listBaseCode hN fun v hv ↦ mem_edgeSortedList_lt e hv
          rw [hf₀, ← hd₀, hdec_e]
        · rintro ⟨c, hc₁, rfl⟩
          obtain ⟨e, heH, _, hfc⟩ := hdec_S₁ c hc₁
          exact ⟨e.map emb, ⟨e, heH, rfl⟩, by rw [hedge_list_eq e, hfc]⟩
    refine ⟨(S₁.sort (· ≤ ·)).flatMap (decodeBaseList N 3), rfl, ?_⟩
    rw [encodeUniformHypergraph_eq, card_edges_padHypergraph]
    change (N + N_cap) :: H.edges.card :: (S₂.sort (· ≤ ·)).flatMap (decodeBaseList N' 3) = _
    rw [hsort_eq, List.flatMap_map]
    congr 2
    refine List.flatMap_congr fun c hc ↦ ?_
    rw [Finset.mem_sort] at hc
    obtain ⟨e, heH, hd, hfc⟩ := hdec_S₁ c hc
    rw [hfc, hd]
    have hlen3 : (edgeSortedList e).length = 3 :=
      (length_edgeSortedList e).trans (H.edge_card e heH)
    conv_lhs => rw [← hlen3]
    exact decodeBaseList_listBaseCode hN' fun v hv ↦
      (mem_edgeSortedList_lt e hv).trans_le (Nat.le_add_right N N_cap)

/-- `8`-instruction `Code .standard 26` routine incrementing `mem[1]` by `N_cap` in place and
resetting all temporary registers to `0`. -/
def padInPlaceCode (N_cap : ℕ) : Code .standard 26 :=
  let r0 : Fin 26 := ⟨0, by decide⟩
  let r1 : Fin 26 := ⟨1, by decide⟩
  let r2 : Fin 26 := ⟨2, by decide⟩
  .seq (.op (.const r0 1)) <|
  .seq (.op (.load r1 r0)) <|
  .seq (.op (.const r2 N_cap)) <|
  .seq (.op (.bin .add r1 r1 r2)) <|
  .seq (.op (.store r0 r1)) <|
  .seq (.op (.const r0 0)) <|
  .seq (.op (.const r1 0)) <|
  .op (.const r2 0)

/-- Execution certificate for `padInPlaceCode N_cap`: transforms
`Data.init (encodeUniformHypergraph N H)` directly into
`Data.init (encodeUniformHypergraph (N + N_cap) (padHypergraph N_cap H))` in `8` steps. -/
theorem exec_padInPlaceCode {N w : ℕ} (N_cap : ℕ)
    (H : TauCeti.UniformHypergraph 3 (Fin N))
    (hfit : Fits w (N + N_cap + 1)) :
    ExecWithin w (padInPlaceCode N_cap) (.init (encodeUniformHypergraph N H))
      (.init (encodeUniformHypergraph (N + N_cap) (padHypergraph N_cap H))) 8 := by
  obtain ⟨tail, henc1, henc2⟩ := encodeUniformHypergraph_padHypergraph N_cap H
  let x0 : Data 26 := .init (encodeUniformHypergraph N H)
  let x1 := x0.set ⟨0, by decide⟩ 1
  let x2 := x1.set ⟨1, by decide⟩ N
  let x3 := x2.set ⟨2, by decide⟩ N_cap
  let x4 := x3.set ⟨1, by decide⟩ (N + N_cap)
  let x5 := x4.write 1 (N + N_cap)
  let x6 := x5.set ⟨0, by decide⟩ 0
  let x7 := x6.set ⟨1, by decide⟩ 0
  let x8 := x7.set ⟨2, by decide⟩ 0
  have e1 : ExecWithin (B := .standard) w (.op (.const ⟨0, by decide⟩ 1)) x0 x1 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  have e2 : ExecWithin (B := .standard) w (.op (.load ⟨1, by decide⟩ ⟨0, by decide⟩)) x1 x2 1 :=
    exec_load' _ _ x1 N (by simp [x1, x0, henc1])
  have e3 : ExecWithin (B := .standard) w (.op (.const ⟨2, by decide⟩ N_cap)) x2 x3 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  have e4 : ExecWithin w (.op (.bin .add ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)) x3 x4 1 :=
    exec_bin' .add _ _ _ x3 (N + N_cap) (by simp [x3, x2, BinOp.eval]) (hfit.of_le (by omega))
  have e5 : ExecWithin (B := .standard) w (.op (.store ⟨0, by decide⟩ ⟨1, by decide⟩)) x4 x5 1 :=
    exec_store' _ _ x4 1 (N + N_cap) (by simp [x4, x3, x2, x1]) (by simp [x4])
  have e6 : ExecWithin (B := .standard) w (.op (.const ⟨0, by decide⟩ 0)) x5 x6 1 :=
    ExecWithin.const (fits_zero w)
  have e7 : ExecWithin (B := .standard) w (.op (.const ⟨1, by decide⟩ 0)) x6 x7 1 :=
    ExecWithin.const (fits_zero w)
  have e8 : ExecWithin (B := .standard) w (.op (.const ⟨2, by decide⟩ 0)) x7 x8 1 :=
    ExecWithin.const (fits_zero w)
  have hx8_eq : x8 = .init (encodeUniformHypergraph (N + N_cap) (padHypergraph N_cap H)) := by
    ext r
    · by_cases h0 : r = ⟨0, by decide⟩
      · subst h0; simp [x8, x7, x6, Data.init]
      · by_cases h1 : r = ⟨1, by decide⟩
        · subst h1; simp [x8, x7, Data.init]
        · by_cases h2 : r = ⟨2, by decide⟩
          · subst h2; simp [x8, Data.init]
          · dsimp only [x8, x7, x6, x5, x4, x3, x2, x1, x0, Data.set_regs, Data.write_regs]
            rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0,
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1,
              Function.update_of_ne h0]
            rfl
    · simp only [x8, x7, x6, x5, x4, x3, x2, x1, Data.set_mem, Data.write_mem]
      cases r with
      | zero =>
        rw [Function.update_of_ne (by decide)]
        simp [x0, Data.init_mem_zero, henc1, henc2]
      | succ idx =>
        cases idx with
        | zero =>
          rw [Function.update_self]
          simp [henc2]
        | succ t =>
          rw [Function.update_of_ne (by omega)]
          simp [x0, henc1, henc2, Data.init_mem_succ]
  rw [← hx8_eq]
  exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))).mono (by decide)

/-! ### 2. Unified Degree-3 Target CSP Instance, Handshaking, and Threshold Equivalence -/

/-- Whether the degree-3 reduction includes `intraPartSymConstraints φ k n` (`β < 0`, or `β = 0` and
`α ≤ 0`). -/
@[expose] def deg3NeedIntra (φ : (Fin 3 → Bool) → Bool) : Bool :=
  decide (¬(0 < symBeta φ) ∧ (symBeta φ < 0 ∨ ¬(0 < symAlpha φ)))

/-- Boolean characterization of `deg3NeedIntra φ`. -/
theorem deg3NeedIntra_eq (φ : (Fin 3 → Bool) → Bool) :
    deg3NeedIntra φ = decide (¬(0 < symBeta φ) ∧ (symBeta φ < 0 ∨ ¬(0 < symAlpha φ))) := rfl

/-- Unified target `CSPInstance [ConstraintPred.mk 3 φ]` across Case 1 (`0 < β`), Case 2 (`β < 0`),
and Case 3 (`β = 0`). -/
@[expose, simps] def deg3TargetInstance (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) : CSPInstance [ConstraintPred.mk 3 φ] where
  n := k * n
  constraints :=
    if 0 < symBeta φ then (construction1Instance φ G).constraints
    else if symBeta φ < 0 then (construction2Instance φ G).constraints
    else (construction3Instance φ G).constraints

/-- Unified integer threshold `τ` across Case 1 (`0 < β`), Case 2 (`β < 0`), and Case 3 (`β = 0`).
-/
@[expose] def deg3Threshold (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) : ℤ :=
  if 0 < symBeta φ then case1Threshold φ μ G
  else if symBeta φ < 0 then case2Threshold φ μ G
  else case3Threshold φ μ G

/-- Case-split expansion of `deg3Threshold`. -/
theorem deg3Threshold_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) :
    deg3Threshold φ μ G =
      if 0 < symBeta φ then case1Threshold φ μ G
      else if symBeta φ < 0 then case2Threshold φ μ G
      else case3Threshold φ μ G := rfl

/-- Uniform structural decomposition of `(deg3TargetInstance φ G).constraints`. -/
theorem constraints_deg3TargetInstance_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) :
    (deg3TargetInstance φ G).n = k * n ∧
    (deg3TargetInstance φ G).constraints =
      hypergraphSymConstraints φ (targetGraph φ G) ++
        (if deg3NeedIntra φ then intraPartSymConstraints φ k n else []) := by
  refine ⟨rfl, ?_⟩
  dsimp only [deg3TargetInstance, deg3NeedIntra]
  by_cases hb_pos : 0 < symBeta φ
  · simp [hb_pos]
  · by_cases hb_neg : symBeta φ < 0
    · simp [hb_pos, hb_neg]
    · by_cases ha_pos : 0 < symAlpha φ
      · simp [hb_pos, hb_neg, ha_pos]
      · simp [hb_pos, hb_neg, ha_pos]

/-- Exact edge count of `targetGraph φ G` for any `(2, μ)`-regular `k`-partite `3`-uniform
hypergraph `G` (`3 < k`, `symAlpha φ ≠ 0`). -/
theorem card_edges_targetGraph_eq (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    (targetGraph φ G).edges.card = targetLambda φ k n μ * k.choose 2 * n ^ 2 / 3 := by
  have hreg2 : (targetGraph φ G).IsPartiteRegular 2 (targetLambda φ k n μ) :=
    (obs_regularity_targetGraph φ hk hα hG).1
  have hreg0 := (hreg2.mono_le (s' := 0) (by decide) (by decide) (by omega)).2
  have h0 := hreg0 ∅ Finset.card_empty (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [TauCeti.UniformHypergraph.codegree_def] at h0
  have hfilt : (targetGraph φ G).edges.filter (∅ ⊆ ·) = (targetGraph φ G).edges :=
    Finset.filter_eq_self.mpr fun _ _ ↦ Finset.empty_subset _
  simpa [hfilt] using h0

/-- Padding constant `N_cap(φ, k)` guaranteeing all Case 1/2/3 regularity thresholds simultaneously.
-/
@[expose] def deg3PadCap (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : ℕ :=
  (k.choose 3 + k + 4) * ((symAlpha φ).natAbs + 4)

/-- Formula for `deg3PadCap φ k`. -/
theorem deg3PadCap_eq (φ : (Fin 3 → Bool) → Bool) (k : ℕ) :
    deg3PadCap φ k = (k.choose 3 + k + 4) * ((symAlpha φ).natAbs + 4) := rfl

/-- Unified `maxCSPVal` `k`-clique equivalence after isolated-vertex padding by `deg3PadCap φ k` and
`regularizeHypergraph`. -/
theorem maxCSPVal_deg3TargetInstance_padded_iff (φ : (Fin 3 → Bool) → Bool) {k N : ℕ}
    (hk : 3 < k) (hdeg : charDeg φ = 3)
    (H : TauCeti.UniformHypergraph 3 (Fin N)) :
    let N_cap := deg3PadCap φ k
    let N_pad := N + N_cap
    let H_pad := padHypergraph N_cap H
    let G := regularizeHypergraph (k := k) (by decide : 2 ≤ 3) H_pad
    let μ := (k - 2) * N_pad
    (deg3Threshold φ μ G ≤ (maxCSPVal k (deg3TargetInstance φ G) : ℤ) ↔
      UniformHypergraph.HasClique H k) := by
  extract_lets N_cap N_pad H_pad G μ
  let B := templateSize 3 k
  have hα : symAlpha φ ≠ 0 := (symAlpha_ne_zero_iff φ).mpr hdeg
  have hB_ge3 : 3 ≤ B := by
    dsimp only [B]; rw [templateSize_eq]
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (k.choose 3) := Nat.pow_le_pow_right (by decide) (Nat.choose_pos (by omega))
  have hNcap_pos : 16 ≤ N_cap := by
    dsimp only [N_cap, deg3PadCap]
    exact Nat.mul_le_mul (by omega : 4 ≤ k.choose 3 + k + 4)
      (by omega : 4 ≤ (symAlpha φ).natAbs + 4)
  have hNpad_ge : N_cap ≤ N_pad := Nat.le_add_left N_cap N
  let n := N_pad * B
  have hn_ge : 3 * N_pad ≤ n := by dsimp only [n]; nlinarith
  have hn2 : 2 ≤ n := by omega
  have hk2 : 2 ≤ k - 2 := by omega
  have hG_reg : G.IsRegular μ := by
    have h1 := (regularizeHypergraph_properties (k := k) (by decide : 2 ≤ 3) hk H_pad).1
    have hsub : k - 3 + 1 = k - 2 := by omega
    simpa only [μ, hsub] using h1
  have hlam_ge : 2 * N_cap ≤ targetLambda φ k n μ := by
    rw [targetLambda_eq]
    split_ifs with hpos
    · dsimp only [μ]
      calc 2 * N_cap ≤ 2 * N_pad := Nat.mul_le_mul_left 2 hNpad_ge
        _ ≤ (k - 2) * N_pad := Nat.mul_le_mul_right N_pad hk2
    · have hsub : (k - 2) * n - μ = (k - 2) * N_pad * (B - 1) := by
        dsimp only [n, μ]
        calc (k - 2) * (N_pad * B) - (k - 2) * N_pad
            = (k - 2) * N_pad * B - (k - 2) * N_pad * 1 := by ring_nf
          _ = (k - 2) * N_pad * (B - 1) := (Nat.mul_sub_left_distrib _ B 1).symm
      rw [hsub]
      have hB1 : 1 ≤ B - 1 := by omega
      calc 2 * N_cap ≤ 2 * N_pad := Nat.mul_le_mul_left 2 hNpad_ge
        _ ≤ (k - 2) * N_pad := Nat.mul_le_mul_right N_pad hk2
        _ = (k - 2) * N_pad * 1 := (Nat.mul_one _).symm
        _ ≤ (k - 2) * N_pad * (B - 1) := Nat.mul_le_mul_left _ hB1
  have hkn : k ≤ (deg3TargetInstance φ G).n := by
    rw [(constraints_deg3TargetInstance_eq φ G).1]
    exact Nat.le_mul_of_pos_right k (Nat.mul_pos (by omega) (by omega))
  have hmax_iff : ∀ τ : ℤ,
      τ ≤ (maxCSPVal k (deg3TargetInstance φ G) : ℤ) ↔
        ∃ a : Fin (deg3TargetInstance φ G).n → Bool,
          IsWeightK k a ∧ τ ≤ ((deg3TargetInstance φ G).eval a : ℤ) := fun τ ↦ by
    constructor
    · intro hle
      obtain ⟨⟨a, ha_wt, ha_eq⟩, _⟩ :=
        exists_attains_maxCSPVal_and_minCSPVal (deg3TargetInstance φ G) hkn
      exact ⟨a, ha_wt, by rwa [ha_eq]⟩
    · rintro ⟨a, ha_wt, ha_le⟩
      exact ha_le.trans (by exact_mod_cast
        (minCSPVal_le_eval_and_eval_le_maxCSPVal (deg3TargetInstance φ G) ha_wt).2)
  rw [hmax_iff]
  have hclq_bridge : UniformHypergraph.HasClique G.toUniformHypergraph k ↔
      UniformHypergraph.HasClique H k := by
    rw [G.hasClique_iff_hasPartiteClique (by decide) (by omega),
      (regularizeHypergraph_properties (k := k) (by decide : 2 ≤ 3) hk H_pad).2.2.1,
      hasClique_padHypergraph_iff N_cap hk H]
  rw [← hclq_bridge]
  have hnatAbs : |symAlpha φ| = ((symAlpha φ).natAbs : ℤ) := Int.abs_eq_natAbs (symAlpha φ)
  have hmk_eq : ∀ {Φ : CSPInstance [ConstraintPred.mk 3 φ]} (hn : Φ.n = k * n)
      (cs : List (CSPConstraint [ConstraintPred.mk 3 φ] (k * n))),
      cs = hn ▸ Φ.constraints → (⟨k * n, cs⟩ : CSPInstance _) = Φ := by
    intro Φ hn cs hcs; cases Φ; cases hn; subst hcs; rfl
  by_cases hb_pos : 0 < symBeta φ
  · have hT : deg3Threshold φ μ G = case1Threshold φ μ G := by
      dsimp only [deg3Threshold]; simp [hb_pos]
    have hI : deg3TargetInstance φ G = construction1Instance φ G :=
      hmk_eq (construction1Instance_n φ G) _ (by simp [hb_pos])
    rw [hT, hI]
    refine case1_main_lemma φ hk (le_trans (by decide : 1 ≤ 2) hn2) hα hb_pos hG_reg ?_
    rw [hnatAbs]
    have h1 : k.choose 3 * (symAlpha φ).natAbs < 2 * N_cap := by
      dsimp only [N_cap, deg3PadCap]
      calc k.choose 3 * (symAlpha φ).natAbs
          < (k.choose 3 + k + 4) * ((symAlpha φ).natAbs + 4) :=
            Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        _ ≤ 2 * ((k.choose 3 + k + 4) * ((symAlpha φ).natAbs + 4)) := by omega
    have h2 : (2 * N_cap : ℤ) ≤ (targetLambda φ k n μ : ℤ) * symBeta φ := by
      have hb1 : (1 : ℤ) ≤ symBeta φ := hb_pos
      have hl : ((2 * N_cap : ℕ) : ℤ) ≤ (targetLambda φ k n μ : ℤ) := by exact_mod_cast hlam_ge
      push_cast at hl
      nlinarith
    have h1z : (k.choose 3 : ℤ) * ((symAlpha φ).natAbs : ℤ) < (2 * N_cap : ℤ) := by
      exact_mod_cast h1
    linarith
  · by_cases hb_neg : symBeta φ < 0
    · have hT : deg3Threshold φ μ G = case2Threshold φ μ G := by
        dsimp only [deg3Threshold]; simp [hb_pos, hb_neg]
      have hI : deg3TargetInstance φ G = construction2Instance φ G :=
        hmk_eq (construction2Instance_n φ G) _ (by simp [hb_pos, hb_neg])
      rw [hT, hI]
      refine case2_main_lemma φ hk hα hb_neg hG_reg ?_
      rw [hnatAbs]
      have h1 : 4 + (k - 2 + k.choose 3) * (symAlpha φ).natAbs < 2 * n := by
        have hlt_cap : 4 + (k - 2 + k.choose 3) * (symAlpha φ).natAbs < N_cap := by
          dsimp only [N_cap, deg3PadCap]
          have hsub : k - 2 ≤ k := Nat.sub_le k 2
          calc 4 + (k - 2 + k.choose 3) * (symAlpha φ).natAbs
              ≤ 4 + (k + k.choose 3) * (symAlpha φ).natAbs :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 4
            _ < (k.choose 3 + k + 4) * ((symAlpha φ).natAbs + 4) := by ring_nf; omega
        omega
      exact_mod_cast h1
    · have hT : deg3Threshold φ μ G = case3Threshold φ μ G := by
        dsimp only [deg3Threshold]; simp [hb_pos, hb_neg]
      have hI : deg3TargetInstance φ G = construction3Instance φ G :=
        hmk_eq (construction3Instance_n φ G) _ (by simp [hb_pos, hb_neg])
      rw [hT, hI]
      have hb0 : symBeta φ = 0 := by omega
      exact case3_main_lemma φ hk hn2 hα hb0 hG_reg

/-! ### 3. Word-Sequence Identities for Phase A and Phase B Emission -/

/-- Source-register selector mapping `0 .. 23` to the `24` encoded words of `symTripleConstraints φ`
when `r11 = 0`, `r23 = u₀`, `r24 = u₁`, `r25 = u₂`. -/
@[expose] def deg3SrcReg : ℕ → Fin 26
  | 0 => ⟨11, by decide⟩ | 1 => ⟨23, by decide⟩ | 2 => ⟨24, by decide⟩ | 3 => ⟨25, by decide⟩
  | 4 => ⟨11, by decide⟩ | 5 => ⟨23, by decide⟩ | 6 => ⟨25, by decide⟩ | 7 => ⟨24, by decide⟩
  | 8 => ⟨11, by decide⟩ | 9 => ⟨24, by decide⟩ | 10 => ⟨23, by decide⟩ | 11 => ⟨25, by decide⟩
  | 12 => ⟨11, by decide⟩ | 13 => ⟨24, by decide⟩ | 14 => ⟨25, by decide⟩ | 15 => ⟨23, by decide⟩
  | 16 => ⟨11, by decide⟩ | 17 => ⟨25, by decide⟩ | 18 => ⟨23, by decide⟩ | 19 => ⟨24, by decide⟩
  | 20 => ⟨11, by decide⟩ | 21 => ⟨25, by decide⟩ | 22 => ⟨24, by decide⟩ | 23 => ⟨23, by decide⟩
  | _ => ⟨11, by decide⟩

/-- `24`-word flat encoding of `symTripleConstraints φ u₀ u₁ u₂`. -/
@[expose] def deg3TripleWords (φ : (Fin 3 → Bool) → Bool) {M_v : ℕ}
    (u₀ u₁ u₂ : Fin M_v) : List ℕ :=
  (symTripleConstraints φ u₀ u₁ u₂).flatMap fun c ↦
    c.predIdx.val :: List.ofFn (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
      (c.vars j).val)

/-- `deg3TripleWords φ u₀ u₁ u₂` always has length `24`. -/
theorem length_deg3TripleWords (φ : (Fin 3 → Bool) → Bool) {M_v : ℕ}
    (u₀ u₁ u₂ : Fin M_v) : (deg3TripleWords φ u₀ u₁ u₂).length = 24 := rfl

/-- Reading `deg3SrcReg 0 .. 23` from `s : Data 26` yields `deg3TripleWords φ u₀ u₁ u₂`. -/
theorem ofFn_deg3SrcReg_eq (φ : (Fin 3 → Bool) → Bool) {M_v : ℕ}
    (u₀ u₁ u₂ : Fin M_v) (s : Data 26)
    (h11 : s.regs ⟨11, by decide⟩ = 0)
    (h23 : s.regs ⟨23, by decide⟩ = u₀.val)
    (h24 : s.regs ⟨24, by decide⟩ = u₁.val)
    (h25 : s.regs ⟨25, by decide⟩ = u₂.val) :
    (List.ofFn fun i : Fin 24 ↦ s.regs (deg3SrcReg i.val)) =
      deg3TripleWords φ u₀ u₁ u₂ := by
  have hexp : deg3TripleWords φ u₀ u₁ u₂ =
      [0, u₀.val, u₁.val, u₂.val, 0, u₀.val, u₂.val, u₁.val,
       0, u₁.val, u₀.val, u₂.val, 0, u₁.val, u₂.val, u₀.val,
       0, u₂.val, u₀.val, u₁.val, 0, u₂.val, u₁.val, u₀.val] := by
    simp [deg3TripleWords, symTripleConstraints_eq, permsFin3_eq, List.ofFn_succ]
  rw [hexp]
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [List.getElem_ofFn]
  have hi24 : i < 24 := by simpa using hi1
  interval_cases i <;> first | exact h11 | exact h23 | exact h24 | exact h25

/-- Phase A filter predicate on `c < (k * n) ^ 3`. -/
@[expose] def deg3PhaseAValid (posAlpha : Bool) {k n : ℕ} (hMv : 0 < k * n)
    (H : TauCeti.UniformHypergraph 3 (Fin (k * n))) (c : ℕ) : Bool :=
  let M_v := k * n
  let u₀ : Fin M_v := ⟨c % M_v, Nat.mod_lt _ hMv⟩
  let u₁ : Fin M_v := ⟨(c / M_v) % M_v, Nat.mod_lt _ hMv⟩
  let u₂ : Fin M_v := ⟨(c / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
  decide (u₀.val / n < u₁.val / n) &&
  decide (u₁.val / n < u₂.val / n) &&
  (decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges) == posAlpha)

/-- Boolean formula for `deg3PhaseAValid`. -/
theorem deg3PhaseAValid_eq (posAlpha : Bool) {k n : ℕ} (hMv : 0 < k * n)
    (H : TauCeti.UniformHypergraph 3 (Fin (k * n))) (c : ℕ) :
    let M_v := k * n
    let u₀ : Fin M_v := ⟨c % M_v, Nat.mod_lt _ hMv⟩
    let u₁ : Fin M_v := ⟨(c / M_v) % M_v, Nat.mod_lt _ hMv⟩
    let u₂ : Fin M_v := ⟨(c / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
    deg3PhaseAValid posAlpha hMv H c =
      (decide (u₀.val / n < u₁.val / n) &&
       decide (u₁.val / n < u₂.val / n) &&
       (decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ H.edges) == posAlpha)) := rfl

/-- Exact characterization of `c ∈ (toFinUniform (targetGraph φ G)).edges.image ...` via
`deg3PhaseAValid`. -/
theorem mem_targetGraph_codes_iff (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (hn : 1 ≤ n) (_hk : 3 < k) (G : PartiteHypergraph 3 k (Fin n))
    {c : ℕ} (hc : c < (k * n) ^ 3) :
    let M_v := k * n
    have hMv : 0 < M_v := Nat.mul_pos (by omega) hn
    c ∈ (toFinUniform (targetGraph φ G)).edges.image
          (fun e ↦ listBaseCode M_v (edgeSortedList e)) ↔
      deg3PhaseAValid (decide (0 < symAlpha φ)) hMv (toFinUniform G) c = true := by
  extract_lets M_v hMv
  let u₀ : Fin M_v := ⟨c % M_v, Nat.mod_lt _ hMv⟩
  let u₁ : Fin M_v := ⟨(c / M_v) % M_v, Nat.mod_lt _ hMv⟩
  let u₂ : Fin M_v := ⟨(c / (M_v * M_v)) % M_v, Nat.mod_lt _ hMv⟩
  have hu₂_eq : c / (M_v * M_v) < M_v := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hMv hMv)]
    calc c < (k * n) ^ 3 := hc
      _ = M_v * (M_v * M_v) := by dsimp [M_v]; ring
  have hdec_c : decodeBaseList M_v 3 c = [u₀.val, u₁.val, u₂.val] := by
    simp only [decodeBaseList_succ, decodeBaseList_zero, u₀, u₁, u₂, Nat.div_div_eq_div_mul,
      Nat.mod_eq_of_lt hu₂_eq]
  have hpart_iff : (u₀.val / n < u₁.val / n ∧ u₁.val / n < u₂.val / n) ↔
      (u₀.val < u₁.val ∧ u₁.val < u₂.val ∧
        IsPartiteSubset ({(partiteVertexEquiv k n).symm u₀,
          (partiteVertexEquiv k n).symm u₁, (partiteVertexEquiv k n).symm u₂} :
            Finset (Fin k × Fin n))) := by
    have hp_fst : ∀ u : Fin M_v, ((partiteVertexEquiv k n).symm u).1.val = u.val / n :=
      fun _ ↦ rfl
    constructor
    · rintro ⟨hp01, hp12⟩
      have hu01 : u₀.val < u₁.val := by
        by_contra hge; have := Nat.div_le_div_right (Nat.le_of_not_lt hge) (c := n); omega
      have hu12 : u₁.val < u₂.val := by
        by_contra hge; have := Nat.div_le_div_right (Nat.le_of_not_lt hge) (c := n); omega
      refine ⟨hu01, hu12, fun a ha b hb h1 ↦ ?_⟩
      have h1v := congrArg Fin.val h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp only [hp_fst] at h1v <;> first | rfl | omega
    · rintro ⟨hu01, hu12, hpart⟩
      have hne01 : u₀ ≠ u₁ := fun h ↦ Nat.ne_of_lt hu01 (congrArg Fin.val h)
      have hne12 : u₁ ≠ u₂ := fun h ↦ Nat.ne_of_lt hu12 (congrArg Fin.val h)
      have hp01_ne : u₀.val / n ≠ u₁.val / n := fun hEq ↦ hne01
        ((partiteVertexEquiv k n).symm.injective (hpart _ (by simp) _ (by simp) (Fin.ext hEq)))
      have hp12_ne : u₁.val / n ≠ u₂.val / n := fun hEq ↦ hne12
        ((partiteVertexEquiv k n).symm.injective (hpart _ (by simp) _ (by simp) (Fin.ext hEq)))
      exact ⟨lt_of_le_of_ne (Nat.div_le_div_right hu01.le) hp01_ne,
        lt_of_le_of_ne (Nat.div_le_div_right hu12.le) hp12_ne⟩
  have hinH_iff : ∀ H : PartiteHypergraph 3 k (Fin n),
      ({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ (toFinUniform H).edges ↔
        ({(partiteVertexEquiv k n).symm u₀, (partiteVertexEquiv k n).symm u₁,
          (partiteVertexEquiv k n).symm u₂} : Finset (Fin k × Fin n)) ∈ H.edges := fun H ↦ by
    let ev := partiteVertexEquiv k n
    constructor
    · intro hmem
      obtain ⟨e, heH, hEq⟩ := Finset.mem_image.mp hmem
      have he_eq : e = {ev.symm u₀, ev.symm u₁, ev.symm u₂} := by
        ext p
        have hm := Iff.of_eq (congrArg (ev p ∈ ·) hEq)
        simp only [Finset.mem_map_equiv, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        simpa only [ev, Equiv.symm_apply_apply, Equiv.eq_symm_apply] using hm
      exact he_eq ▸ heH
    · intro heH
      refine Finset.mem_image.mpr ⟨_, heH, ?_⟩
      simp
  constructor
  · intro hmem
    obtain ⟨e', he', hc_eq⟩ := Finset.mem_image.mp hmem
    have hlen3 : (edgeSortedList e').length = 3 :=
      (length_edgeSortedList e').trans ((toFinUniform (targetGraph φ G)).edge_card e' he')
    have hdec_e' : decodeBaseList M_v 3 c = edgeSortedList e' := by
      rw [← hc_eq]; conv_lhs => rw [← hlen3]
      exact decodeBaseList_listBaseCode hMv fun v hv ↦ mem_edgeSortedList_lt e' hv
    have hsort_eq : edgeSortedList e' = [u₀.val, u₁.val, u₂.val] := hdec_e'.symm.trans hdec_c
    have hpw := pairwise_lt_edgeSortedList e'
    rw [hsort_eq] at hpw
    have hu01 : u₀.val < u₁.val := (List.pairwise_cons.mp hpw).1 u₁.val List.mem_cons_self
    have hu12 : u₁.val < u₂.val :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 u₂.val List.mem_cons_self
    have he'_eq : e' = {u₀, u₁, u₂} := by
      apply edgeSortedList_inj
      rw [hsort_eq]
      symm
      refine list_eq_of_pairwise_lt_and_mem (pairwise_lt_edgeSortedList _) hpw fun x ↦ ?_
      simp [edgeSortedList_eq_sort, Finset.mem_sort]
    rw [he'_eq] at he'
    have he_tgt := (hinH_iff (targetGraph φ G)).mp he'
    have hpart_e : IsPartiteSubset ({(partiteVertexEquiv k n).symm u₀,
        (partiteVertexEquiv k n).symm u₁, (partiteVertexEquiv k n).symm u₂} :
          Finset (Fin k × Fin n)) := (targetGraph φ G).partite _ he_tgt
    obtain ⟨hp01, hp12⟩ := hpart_iff.mpr ⟨hu01, hu12, hpart_e⟩
    change (decide (u₀.val / n < u₁.val / n) &&
      decide (u₁.val / n < u₂.val / n) &&
      (decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ (toFinUniform G).edges) ==
        decide (0 < symAlpha φ))) = true
    rw [decide_eq_true hp01, decide_eq_true hp12, Bool.true_and, Bool.true_and, beq_iff_eq]
    rw [targetGraph_eq] at he_tgt
    by_cases hpos : 0 < symAlpha φ
    · rw [ite_eq_left hpos] at he_tgt
      rw [decide_eq_true hpos, decide_eq_true ((hinH_iff G).mpr he_tgt)]
    · rw [ite_eq_right hpos, PartiteHypergraph.mem_compl_edges_iff] at he_tgt
      rw [decide_eq_false hpos, decide_eq_false (mt (hinH_iff G).mp he_tgt.2.2)]
  · intro hv
    simp only [deg3PhaseAValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨hp01, hp12⟩, hmatch⟩ := hv
    change u₀.val / n < u₁.val / n at hp01
    change u₁.val / n < u₂.val / n at hp12
    obtain ⟨hu01, hu12, hpart⟩ := hpart_iff.mp ⟨hp01, hp12⟩
    have hsort_u : edgeSortedList ({u₀, u₁, u₂} : Finset (Fin M_v)) =
        [u₀.val, u₁.val, u₂.val] := by
      have hpw : ([u₀.val, u₁.val, u₂.val] : List ℕ).Pairwise (· < ·) := by
        simp [hu01, hu12, lt_trans hu01 hu12]
      refine list_eq_of_pairwise_lt_and_mem (pairwise_lt_edgeSortedList _) hpw fun x ↦ ?_
      simp [edgeSortedList_eq_sort, Finset.mem_sort]
    have hc_code : listBaseCode M_v (edgeSortedList ({u₀, u₁, u₂} : Finset (Fin M_v))) = c := by
      rw [hsort_u, ← hdec_c]
      exact listBaseCode_decodeBaseList hMv hc
    refine Finset.mem_image.mpr ⟨{u₀, u₁, u₂}, (hinH_iff (targetGraph φ G)).mpr ?_, hc_code⟩
    rw [targetGraph_eq]
    by_cases hpos : 0 < symAlpha φ
    · rw [ite_eq_left hpos]
      have hm : decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ (toFinUniform G).edges) = true := by
        simpa [hpos] using hmatch
      exact (hinH_iff G).mp (of_decide_eq_true hm)
    · rw [ite_eq_right hpos, PartiteHypergraph.mem_compl_edges_iff]
      have hm : decide (({u₀, u₁, u₂} : Finset (Fin M_v)) ∈ (toFinUniform G).edges) = false := by
        simpa [hpos] using hmatch
      have hnotG : ({(partiteVertexEquiv k n).symm u₀, (partiteVertexEquiv k n).symm u₁,
          (partiteVertexEquiv k n).symm u₂} : Finset (Fin k × Fin n)) ∉ G.edges :=
        fun hG ↦ Bool.false_ne_true (hm.symm.trans (decide_eq_true ((hinH_iff G).mpr hG)))
      have hcard3 : ({(partiteVertexEquiv k n).symm u₀, (partiteVertexEquiv k n).symm u₁,
          (partiteVertexEquiv k n).symm u₂} : Finset (Fin k × Fin n)).card = 3 := by
        have hne01 : (partiteVertexEquiv k n).symm u₀ ≠ (partiteVertexEquiv k n).symm u₁ :=
          fun h ↦ Nat.ne_of_lt hu01 (congrArg Fin.val ((partiteVertexEquiv k n).symm.injective h))
        have hne02 : (partiteVertexEquiv k n).symm u₀ ≠ (partiteVertexEquiv k n).symm u₂ :=
          fun h ↦ Nat.ne_of_lt (lt_trans hu01 hu12)
            (congrArg Fin.val ((partiteVertexEquiv k n).symm.injective h))
        have hne12 : (partiteVertexEquiv k n).symm u₁ ≠ (partiteVertexEquiv k n).symm u₂ :=
          fun h ↦ Nat.ne_of_lt hu12 (congrArg Fin.val ((partiteVertexEquiv k n).symm.injective h))
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
      exact ⟨hcard3, hpart, hnotG⟩

/-- Phase B filter predicate on `q < (k * n) * n * (k * n)`. -/
@[expose] def deg3PhaseBValid {k n : ℕ} (hn : 0 < n) (hMv : 0 < k * n) (q : ℕ) : Bool :=
  let M_v := k * n
  let u₃ := q % M_v
  let t₁ := q / M_v
  let v₂ := t₁ % n
  let u₁ := (t₁ / n) % M_v
  let v₁ := u₁ % n
  let u₂ := ((u₁ - v₁) + v₂) % M_v
  let _ := hMv; let _ := hn
  decide (v₁ < v₂) && decide (u₃ ≠ u₁) && decide (u₃ ≠ u₂)

/-- Boolean formula for `deg3PhaseBValid`. -/
theorem deg3PhaseBValid_eq {k n : ℕ} (hn : 0 < n) (hMv : 0 < k * n) (q : ℕ) :
    let M_v := k * n
    let u₃ := q % M_v
    let t₁ := q / M_v
    let v₂ := t₁ % n
    let u₁ := (t₁ / n) % M_v
    let v₁ := u₁ % n
    let u₂ := ((u₁ - v₁) + v₂) % M_v
    deg3PhaseBValid hn hMv q = (decide (v₁ < v₂) && decide (u₃ ≠ u₁) && decide (u₃ ≠ u₂)) := rfl

/-- Phase B decoded vertex triple `(u₁, u₂, u₃)` for `q < (k * n) * n * (k * n)`. -/
@[expose] def deg3PhaseBTriple {k n : ℕ} (hn : 0 < n) (hMv : 0 < k * n) (q : ℕ) :
    Fin (k * n) × Fin (k * n) × Fin (k * n) :=
  let M_v := k * n
  let u₃ : Fin M_v := ⟨q % M_v, Nat.mod_lt _ hMv⟩
  let t₁ := q / M_v
  let v₂ := t₁ % n
  let u₁ : Fin M_v := ⟨(t₁ / n) % M_v, Nat.mod_lt _ hMv⟩
  let v₁ := u₁.val % n
  let u₂ : Fin M_v := ⟨((u₁.val - v₁) + v₂) % M_v, Nat.mod_lt _ hMv⟩
  let _ := hn
  (u₁, u₂, u₃)

/-- Coordinate formula for `deg3PhaseBTriple`. -/
theorem deg3PhaseBTriple_eq {k n : ℕ} (hn : 0 < n) (hMv : 0 < k * n) (q : ℕ) :
    let M_v := k * n
    let u₃ : Fin M_v := ⟨q % M_v, Nat.mod_lt _ hMv⟩
    let t₁ := q / M_v
    let v₂ := t₁ % n
    let u₁ : Fin M_v := ⟨(t₁ / n) % M_v, Nat.mod_lt _ hMv⟩
    let v₁ := u₁.val % n
    let u₂ : Fin M_v := ⟨((u₁.val - v₁) + v₂) % M_v, Nat.mod_lt _ hMv⟩
    deg3PhaseBTriple hn hMv q = (u₁, u₂, u₃) := rfl

private lemma list_flatMap_comp {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x ↦ (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma list_flatMap_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap (fun x ↦ if p x then f x else []) := by
  induction l with
  | nil => rfl
  | cons a as ih => by_cases h : p a <;> simp [h, ih]

private lemma range_mul_eq_flatMap :
    ∀ (A B : ℕ), List.range (A * B) =
      (List.range A).flatMap (fun a ↦ (List.range B).map (fun b ↦ a * B + b))
  | 0, _ => by simp
  | A + 1, B => by
    rw [Nat.add_mul, Nat.one_mul, List.range_add, range_mul_eq_flatMap A B, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Exact word-sequence identity between `intraPartSymConstraints φ k n` and `deg3PhaseBValid` /
`deg3PhaseBTriple` over `List.range ((k * n) * n * (k * n))`. -/
theorem intraPartSymConstraints_words_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (hn : 0 < n) (hMv : 0 < k * n) :
    let M_v := k * n
    ((intraPartSymConstraints φ k n).flatMap fun c ↦
      c.predIdx.val :: List.ofFn (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
        (c.vars j).val)) =
    (((List.range (M_v * n * M_v)).filter (deg3PhaseBValid hn hMv)).map
      (deg3PhaseBTriple hn hMv)).flatMap (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2) := by
  intro M_v
  have hfinRange_map : ∀ (m : ℕ) {α : Type} (g : ℕ → α),
      (List.finRange m).map (fun x : Fin m ↦ g x.val) = (List.range m).map g := fun m _ g ↦
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hfinRange_flatMap : ∀ (m : ℕ) {α : Type} (g : ℕ → List α),
      (List.finRange m).flatMap (fun x : Fin m ↦ g x.val) = (List.range m).flatMap g :=
    fun m _ g ↦ by rw [List.flatMap_def, List.flatMap_def, hfinRange_map m g]
  have hr4 : List.range (M_v * n * M_v) =
      (List.range k).flatMap fun i ↦
        (List.range n).flatMap fun v₁ ↦
          (List.range n).flatMap fun v₂ ↦
            (List.range M_v).map fun u₃ ↦ (((i * n + v₁) * n + v₂) * M_v + u₃) := by
    calc List.range (M_v * n * M_v)
        = (List.range (M_v * n)).flatMap
            (fun t₁ ↦ (List.range M_v).map (fun u₃ ↦ t₁ * M_v + u₃)) :=
            range_mul_eq_flatMap (M_v * n) M_v
      _ = ((List.range M_v).flatMap (fun u₁ ↦ (List.range n).map (fun v₂ ↦ u₁ * n + v₂))).flatMap
            (fun t₁ ↦ (List.range M_v).map (fun u₃ ↦ t₁ * M_v + u₃)) := by
            rw [← range_mul_eq_flatMap M_v n]
      _ = (((List.range k).flatMap (fun i ↦ (List.range n).map (fun v₁ ↦ i * n + v₁))).flatMap
            (fun u₁ ↦ (List.range n).map (fun v₂ ↦ u₁ * n + v₂))).flatMap
            (fun t₁ ↦ (List.range M_v).map (fun u₃ ↦ t₁ * M_v + u₃)) := by
            dsimp only [M_v]; rw [← range_mul_eq_flatMap k n]
      _ = _ := by simp [list_flatMap_comp, List.flatMap_map]
  rw [hr4]
  rw [intraPartSymConstraints_eq]
  have h1 : ∀ (i : ℕ) (hi : i < k) (v₁ : ℕ) (hv₁ : v₁ < n) (v₂ : ℕ) (hv₂ : v₂ < n)
      (u₃ : ℕ) (hu₃ : u₃ < M_v),
      let q := ((i * n + v₁) * n + v₂) * M_v + u₃
      have hu₁_lt : i * n + v₁ < M_v := by
        calc i * n + v₁ < i * n + n := Nat.add_lt_add_left hv₁ _
          _ = (i + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
      have hu₂_lt : i * n + v₂ < M_v := by
        calc i * n + v₂ < i * n + n := Nat.add_lt_add_left hv₂ _
          _ = (i + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
      deg3PhaseBValid hn hMv q =
        (decide (v₁ < v₂) && decide (u₃ ≠ i * n + v₁ ∧ u₃ ≠ i * n + v₂)) ∧
      deg3PhaseBTriple hn hMv q =
        (⟨i * n + v₁, hu₁_lt⟩, ⟨i * n + v₂, hu₂_lt⟩, ⟨u₃, hu₃⟩) := by
    intro i hi v₁ hv₁ v₂ hv₂ u₃ hu₃ q hu₁_lt hu₂_lt
    have hq_mod : q % M_v = u₃ := by
      dsimp only [q]; rw [Nat.mul_comm _ M_v, Nat.mul_add_mod, Nat.mod_eq_of_lt hu₃]
    have hq_div : q / M_v = (i * n + v₁) * n + v₂ := by
      dsimp only [q]; rw [Nat.mul_comm _ M_v, Nat.mul_add_div hMv, Nat.div_eq_of_lt hu₃,
        Nat.add_zero]
    have ht1_mod : ((i * n + v₁) * n + v₂) % n = v₂ := by
      rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₂]
    have ht1_div : ((i * n + v₁) * n + v₂) / n = i * n + v₁ := by
      rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv₂, Nat.add_zero]
    have hu1_mod : (i * n + v₁) % n = v₁ := by
      rw [Nat.mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₁]
    have hu2_sub : (i * n + v₁) - v₁ + v₂ = i * n + v₂ := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [deg3PhaseBValid]
      rw [hq_mod, hq_div, ht1_mod, ht1_div, Nat.mod_eq_of_lt hu₁_lt, hu1_mod, hu2_sub,
        Nat.mod_eq_of_lt hu₂_lt]
      by_cases hv : v₁ < v₂ <;> by_cases hne1 : u₃ ≠ i * n + v₁ <;>
        by_cases hne2 : u₃ ≠ i * n + v₂ <;> simp [hv, hne1, hne2]
    · dsimp only [deg3PhaseBTriple]
      ext <;> dsimp only
      · rw [hq_div, ht1_div, Nat.mod_eq_of_lt hu₁_lt]
      · rw [hq_div, ht1_mod, ht1_div, Nat.mod_eq_of_lt hu₁_lt, hu1_mod, hu2_sub,
          Nat.mod_eq_of_lt hu₂_lt]
      · exact hq_mod
  rw [list_flatMap_comp, List.filter_flatMap, List.map_flatMap, list_flatMap_comp]
  have hlhs_i : ∀ (i : Fin k),
      (((List.finRange n).flatMap fun v₁ ↦
        ((List.finRange n).filter fun v₂ ↦ decide (v₁.val < v₂.val)).flatMap fun v₂ ↦
          let u₁ := partiteVertexEquiv k n (i, v₁)
          let u₂ := partiteVertexEquiv k n (i, v₂)
          ((List.finRange M_v).filter fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
            symTripleConstraints φ u₁ u₂ u₃).flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
            (c.vars j).val)) =
      (((List.range n).flatMap fun v₁ ↦
        (List.range n).flatMap fun v₂ ↦
          (List.range M_v).map fun u₃ ↦ ((i.val * n + v₁) * n + v₂) * M_v + u₃).filter
          (deg3PhaseBValid hn hMv) |>.map (deg3PhaseBTriple hn hMv)).flatMap
        (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2) := fun i ↦ by
    simp only [list_flatMap_comp, List.filter_flatMap, List.map_flatMap]
    rw [← hfinRange_flatMap n]
    refine List.flatMap_congr fun v₁ _ ↦ ?_
    rw [list_flatMap_filter, ← hfinRange_flatMap n]
    refine List.flatMap_congr fun v₂ _ ↦ ?_
    by_cases hv : v₁.val < v₂.val
    · simp only [decide_eq_true hv, ↓reduceIte]
      have hmap_r : (List.range M_v).map
          (fun u₃ ↦ ((i.val * n + v₁.val) * n + v₂.val) * M_v + u₃) =
          (List.finRange M_v).map
            (fun u₃ ↦ ((i.val * n + v₁.val) * n + v₂.val) * M_v + u₃.val) :=
        (hfinRange_map M_v _).symm
      rw [hmap_r, List.filter_map, List.map_map, List.flatMap_map, list_flatMap_filter,
        list_flatMap_filter]
      refine List.flatMap_congr fun u₃ _ ↦ ?_
      obtain ⟨hval, htr⟩ := h1 i.val i.isLt v₁.val v₁.isLt v₂.val v₂.isLt u₃.val u₃.isLt
      let q_u := ((i.val * n + v₁.val) * n + v₂.val) * M_v + u₃.val
      let tr := deg3PhaseBTriple hn hMv q_u
      change (if decide (u₃ ≠ partiteVertexEquiv k n (i, v₁) ∧
            u₃ ≠ partiteVertexEquiv k n (i, v₂)) = true then
          (symTripleConstraints φ (partiteVertexEquiv k n (i, v₁))
            (partiteVertexEquiv k n (i, v₂)) u₃).flatMap
            (fun c ↦ c.predIdx.val :: List.ofFn fun j ↦ (c.vars j).val)
        else []) =
        (if deg3PhaseBValid hn hMv q_u = true then deg3TripleWords φ tr.1 tr.2.1 tr.2.2 else [])
      have htr' : tr = (partiteVertexEquiv k n (i, v₁), partiteVertexEquiv k n (i, v₂), u₃) :=
        htr.trans (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
      rw [hval, htr', decide_eq_true hv, Bool.true_and]
      have hne_iff : (u₃ ≠ partiteVertexEquiv k n (i, v₁) ∧ u₃ ≠ partiteVertexEquiv k n (i, v₂)) ↔
          (u₃.val ≠ i.val * n + v₁.val ∧ u₃.val ≠ i.val * n + v₂.val) := by
        simp [Fin.ext_iff]
      by_cases hne : u₃.val ≠ i.val * n + v₁.val ∧ u₃.val ≠ i.val * n + v₂.val
      · rw [decide_eq_true (hne_iff.mpr hne), decide_eq_true hne]; rfl
      · rw [decide_eq_false (fun h ↦ hne (hne_iff.mp h)), decide_eq_false hne]; rfl
    · simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      have hfilt_nil : (List.filter (deg3PhaseBValid hn hMv)
          (List.map (fun u₃ ↦ ((i.val * n + v₁.val) * n + v₂.val) * M_v + u₃)
            (List.range M_v))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        obtain ⟨u₃, hu₃_mem, rfl⟩ := List.mem_map.mp hq
        have hu₃_lt : u₃ < M_v := List.mem_range.mp hu₃_mem
        rw [(h1 i.val i.isLt v₁.val v₁.isLt v₂.val v₂.isLt u₃ hu₃_lt).1, decide_eq_false hv]
        simp
      rw [hfilt_nil]; rfl
  let g_i (i : ℕ) : List ℕ :=
    ((((List.range n).flatMap fun v₁ ↦
      (List.range n).flatMap fun v₂ ↦
        (List.range M_v).map fun u₃ ↦ ((i * n + v₁) * n + v₂) * M_v + u₃).filter
        (deg3PhaseBValid hn hMv)).map (deg3PhaseBTriple hn hMv)).flatMap
      (fun t ↦ deg3TripleWords φ t.1 t.2.1 t.2.2)
  trans ((List.finRange k).flatMap fun i : Fin k ↦ g_i i.val)
  · exact List.flatMap_congr fun i _ ↦ hlhs_i i
  · exact hfinRange_flatMap k g_i

end Papers.arxiv_2505_17314

end
