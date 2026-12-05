module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.IPForward

/-!
# Backward Direction Step 1 & Path Classification for Interesting Paths (Section 2)

Formalizes Step 1 and the path-shape classification lemmas used in the backward direction of
Theorem 1 / Claim (`\label{thm:ip}`, `main.tex:345-403`) of
De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`):

1. **Path-level rank progression and arc partition**: `ipPath_rank_eq`,
   `ipPath_arcs_length_le_six`, `ipPath_arcs_adj`, `pathScore_mapIPPath_eq`, and
   `paths_flatMap_arcs_perm`.
2. **Step 1 (`bwd_step1_all_typeT_at_pos5`)**: every type-$\mathrm{T}$ arc $(u_{i,r}, t_i)$
   occupies position `5` (0-indexed) of a `6`-edge path in any high-scoring path partition.
3. **Path-shape classification (`ipChain_len6_eq`, `ipChain_len4_eq`)**, cyclic orbit
   transitivity (`nextOcc_iterate_surj`), and list filtering helpers (`sum_map_ite_zero`,
   `nodup_of_nodup_flatMap_ne_nil`).

## Main declarations

- `Papers.arxiv_2503_13398.bwd_step1_all_typeT_at_pos5`
- `Papers.arxiv_2503_13398.ipChain_len6_eq`
- `Papers.arxiv_2503_13398.ipChain_len4_eq`
- `Papers.arxiv_2503_13398.sum_map_ite_zero`
- `Papers.arxiv_2503_13398.nodup_of_nodup_flatMap_ne_nil`

## Source correspondence

- `main.tex` (`\label{thm:ip}`, lines 345–403):
  `bwd_step1_all_typeT_at_pos5`, `ipChain_len6_eq`, `ipChain_len4_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 1: Path-Level Rank Progression, Arc Permutation, and Score Decomposition -/

lemma length_filter_add_not {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x ↦ !p x).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

lemma sum_map_ite_const {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (a b : ℝ) :
    (L.map fun x ↦ if p x then a else b).sum =
      ((L.filter fun x ↦ decide (p x)).length : ℝ) * a +
      ((L.filter fun x ↦ !decide (p x)).length : ℝ) * b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases hx : p x <;> simp [hx] <;> ring

lemma sum_map_ite_zero {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (a : ℝ) :
    (L.map fun x ↦ if p x then a else 0).sum =
      ((L.filter fun x ↦ decide (p x)).length : ℝ) * a := by
  rw [sum_map_ite_const]; ring

lemma ipPath_rank_eq {Φ : ThreeSATInstance} :
    ∀ {P : List (IPVert Φ)}, P.IsChain (ipAdj Φ) →
      ∀ (v₀ : IPVert Φ), P.head? = some v₀ →
      ∀ {k : ℕ} (hk : k < (Digraph.listArcs P).length),
        ipRank (Digraph.listArcs P)[k].1 = ipRank v₀ + k ∧
        ipRank (Digraph.listArcs P)[k].2 = ipRank v₀ + k + 1
  | [], _, _, _, _, hk => by simp at hk
  | [_], _, _, _, _, hk => by simp at hk
  | a :: b :: tail, hch, v₀, hv₀, k, hk => by
    simp only [List.head?_cons, Option.some.injEq] at hv₀
    subst hv₀
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    cases k with
    | zero =>
      simp only [Digraph.listArcs_cons_cons, List.getElem_cons_zero, Nat.add_zero]
      exact ⟨trivial, ipRank_succ_of_ipAdj hab⟩
    | succ k' =>
      simp only [Digraph.listArcs_cons_cons, List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp only [Digraph.listArcs_cons_cons, List.getElem_cons_succ]
      have hih := ipPath_rank_eq htail b rfl hk
      have hrb := ipRank_succ_of_ipAdj hab
      omega

lemma ipPath_arcs_length_le_six {Φ : ThreeSATInstance} {P : List (IPVert Φ)}
    (hch : P.IsChain (ipAdj Φ)) :
    (Digraph.listArcs P).length ≤ 6 := by
  by_contra hgt
  push Not at hgt
  cases P with
  | nil => simp at hgt
  | cons v₀ rest =>
    have hr := (ipPath_rank_eq hch v₀ rfl hgt).2
    have hle := ipRank_le_six (Digraph.listArcs (v₀ :: rest))[6].2
    omega

lemma ipPath_arcs_adj {Φ : ThreeSATInstance} :
    ∀ {P : List (IPVert Φ)}, P.IsChain (ipAdj Φ) →
      ∀ {e : IPVert Φ × IPVert Φ}, e ∈ Digraph.listArcs P → ipAdj Φ e.1 e.2
  | [], _, _, he => by simp at he
  | [_], _, _, he => by simp at he
  | _ :: _ :: _, hch, _, he => by
    rw [Digraph.listArcs_cons_cons, List.mem_cons] at he
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    rcases he with rfl | hrest
    · exact hab
    · exact ipPath_arcs_adj htail hrest

lemma pathScore_mapIPPath_eq (Φ : ThreeSATInstance) (P : List (IPVert Φ)) :
    pathScore (ipReductionGraph Φ) (mapIPPath Φ P) =
      ∑ k : Fin (Digraph.listArcs P).length,
        (ipWeight Φ (Digraph.listArcs P)[k].1 (Digraph.listArcs P)[k].2 : ℝ) *
          Real.logb 2 ((k.1 : ℝ) + 2) := by
  rw [pathScore_def, mapIPPath_def, listArcs_map, List.length_map, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [List.getElem?_map, List.getElem?_eq_getElem k.2, Fin.getElem_fin, Prod.map_fst,
    Prod.map_snd, Option.map_some, Option.getD_some, ipReductionGraph_weight_vert]

lemma ipReductionGraph_adj_vert {Φ : ThreeSATInstance} (a b : IPVert Φ) :
    (ipReductionGraph Φ).digraph.Adj (ipVertEquivVert Φ a) (ipVertEquivVert Φ b) ↔
      ipAdj Φ a b :=
  ipReductionGraph_adj_iff a b

lemma paths_flatMap_arcs_perm {Φ : ThreeSATInstance}
    {pathsV : List (List (Fin (ipReductionGraph Φ).numVerts))}
    (hpart : IsPathPartition (ipReductionGraph Φ) pathsV) :
    ((pathsV.map (List.map (ipVertEquivVert Φ).symm)).flatMap Digraph.listArcs).Perm
      (ipAllArcs Φ) := by
  classical
  let paths := pathsV.map (List.map (ipVertEquivVert Φ).symm)
  let L := paths.flatMap Digraph.listArcs
  let f : IPVert Φ × IPVert Φ →
      Fin (ipReductionGraph Φ).numVerts × Fin (ipReductionGraph Φ).numVerts :=
    Prod.map (ipVertEquivVert Φ) (ipVertEquivVert Φ)
  have hfinj : Function.Injective f := fun a b h ↦
    Prod.ext ((ipVertEquivVert Φ).injective (Prod.mk.inj h).1)
      ((ipVertEquivVert Φ).injective (Prod.mk.inj h).2)
  have hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ) := by
    intro P hP
    obtain ⟨PV, hPV, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]
    exact (hpart.1 PV hPV).1.2.2.imp fun u v hadj ↦ hadj
  have hflat : pathsV.flatMap Digraph.listArcs = L.map f := by
    dsimp only [L, paths]
    rw [List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun PV _ ↦ ?_
    have hPV_eq : PV = (PV.map (ipVertEquivVert Φ).symm).map (ipVertEquivVert Φ) := by
      rw [List.map_map]; simp
    conv_lhs => rw [hPV_eq]
    rw [listArcs_map]
  have hcount : ∀ e : IPVert Φ × IPVert Φ, L.count e = if ipAdj Φ e.1 e.2 then 1 else 0 := by
    intro e
    split_ifs with hadj
    · have hfe := (ipReductionGraph_adj_vert e.1 e.2).mpr hadj
      have hc := hpart.2 _ _ hfe
      rw [hflat] at hc
      change List.count (f e) (List.map f L) = 1 at hc
      rw [List.count_map_of_injective (f := f) (x := e) L hfinj] at hc
      exact hc
    · refine List.count_eq_zero_of_not_mem fun he ↦ hadj ?_
      obtain ⟨P, hP, heP⟩ := List.mem_flatMap.mp he
      exact ipPath_arcs_adj (hch_all P hP) heP
  have hL_nd : L.Nodup := List.nodup_iff_count_le_one.mpr fun e ↦ by
    rw [hcount e]; split_ifs <;> omega
  refine (List.perm_ext_iff_of_nodup hL_nd (ipAllArcs_nodup Φ)).mpr fun e ↦ ?_
  rw [← List.count_pos_iff, hcount e, mem_ipAllArcs_iff]
  split_ifs with hadj <;> simp [hadj]

/-! ### Section 2: Step 1 — All `3m` Type-$\mathrm{T}$ Arcs Occupy Position `5` -/

private lemma step1_aux_logb_le (m : ℕ) :
    (6 * (m : ℝ)) * Real.logb 2 2 + (9 * (m : ℝ)) * Real.logb 2 3 +
        (4 * (m : ℝ)) * Real.logb 2 4 + (4 * (m : ℝ)) * Real.logb 2 5 +
        (3 * (m : ℝ)) * Real.logb 2 6 ≤
      (m : ℝ) * Real.logb 2 ((2 ^ 14 * 3 ^ 15 * 5 ^ 4 : ℕ) : ℝ) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hnat : 2 ^ 6 * 3 ^ 9 * 4 ^ 4 * 5 ^ 4 * 6 ^ 3 ≤ 2 ^ 14 * 3 ^ 15 * 5 ^ 4 := by norm_num
  have hlog :
      6 * Real.logb 2 2 + 9 * Real.logb 2 3 + 4 * Real.logb 2 4 +
        4 * Real.logb 2 5 + 3 * Real.logb 2 6 ≤
        Real.logb 2 ((2 ^ 14 * 3 ^ 15 * 5 ^ 4 : ℕ) : ℝ) := by
    have hlhs :
        6 * Real.logb 2 2 + 9 * Real.logb 2 3 + 4 * Real.logb 2 4 +
          4 * Real.logb 2 5 + 3 * Real.logb 2 6 =
          Real.logb 2 ((2 ^ 6 * 3 ^ 9 * 4 ^ 4 * 5 ^ 4 * 6 ^ 3 : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow]
      norm_num
    rw [hlhs]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr (by positivity)) (Nat.cast_pos.mpr (by positivity))).mpr
      (Nat.cast_le.mpr hnat)
  have hmul := mul_le_mul_of_nonneg_left hlog hm_nonneg
  linarith

private lemma length_filter_eq_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ {x : α}, x ∈ L →
      (L.filter fun y ↦ decide (y = x)).length = 1
  | [], _, _, hx => by simp at hx
  | a :: as, hnd, x, hx => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · have hnil : (as.filter fun y ↦ decide (y = x)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          rw [decide_eq_true_eq]; exact ne_of_mem_of_not_mem hy hnd.1
      simp [hnil]
    · have hne : a ≠ x := (ne_of_mem_of_not_mem hx hnd.1).symm
      simp [hne, length_filter_eq_of_nodup hnd.2 hx]

private lemma sum_map_add_five_sub {α : Type*} (L : List α) (f₁ f₂ f₃ f₄ f₅ g : α → ℝ) :
    (L.map fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x - g x).sum =
      (L.map f₁).sum + (L.map f₂).sum + (L.map f₃).sum +
        (L.map f₄).sum + (L.map f₅).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma sum_flatMap_eq {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma sum_map_congr {α : Type*} (L : List α) {f g : α → ℝ}
    (h : ∀ x ∈ L, f x = g x) : (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private lemma map_mapIPPath_symm (Φ : ThreeSATInstance) :
    ∀ (pathsV : List (List (Fin (ipReductionGraph Φ).numVerts))),
      (pathsV.map (List.map (ipVertEquivVert Φ).symm)).map (mapIPPath Φ) = pathsV
  | [] => rfl
  | PV :: rest => by
    have h1 : mapIPPath Φ (PV.map (ipVertEquivVert Φ).symm) = PV := by
      rw [mapIPPath_def, List.map_map]; simp
    simp [h1, map_mapIPPath_symm Φ rest]

private lemma length_filter_and_add_not {α : Type*} (L : List α) (p q : α → Bool) :
    (L.filter fun x ↦ p x && q x).length +
      (L.filter fun x ↦ p x && !q x).length =
      (L.filter p).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private lemma step1_term_le {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))} (hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ))
    {P₀ : List (IPVert Φ)} {e₀ : IPVert Φ × IPVert Φ}
    {k₀ : ℕ} {hk₀_lt : k₀ < (Digraph.listArcs P₀).length}
    (hk₀_eq : (Digraph.listArcs P₀)[k₀] = e₀) (hrank₀ : 5 ≤ ipRank e₀.1)
    (hk₀_le4 : k₀ ≤ 4)
    {P : List (IPVert Φ)} (hP : P ∈ paths) (k : Fin (Digraph.listArcs P).length) :
    let pk : (P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length := ⟨P, k⟩
    let m := Φ.clauses.length
    (ipWeight Φ (Digraph.listArcs pk.1)[pk.2].1 (Digraph.listArcs pk.1)[pk.2].2 : ℝ) *
        Real.logb 2 ((pk.2.1 : ℝ) + 2) ≤
      (if ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 then Real.logb 2 2
        else (29 * (m : ℝ)) * Real.logb 2 7) +
      (if ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 1 ≤ pk.2.1 then
        Real.logb 2 3 - Real.logb 2 2 else 0) +
      (if ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 2 ≤ pk.2.1 then
        Real.logb 2 4 - Real.logb 2 3 else 0) +
      (if ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 3 ≤ pk.2.1 then
        Real.logb 2 5 - Real.logb 2 4 else 0) +
      (if ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ pk.2.1 = 4 then
        Real.logb 2 6 - Real.logb 2 5 else 0) -
      (if pk = ⟨P₀, ⟨k₀, hk₀_lt⟩⟩ then
        (29 * (m : ℝ)) * (Real.logb 2 7 - Real.logb 2 6) else 0) := by
  dsimp only
  have hch := hch_all P hP
  have hadj := ipPath_arcs_adj hch (List.getElem_mem k.2)
  cases P with
  | nil => exact absurd k.2 (by simp)
  | cons v₀ rest =>
    have hr := (ipPath_rank_eq hch v₀ rfl k.2).1
    have hlen_v := ipPath_arcs_length_le_six hch
    have hk_lt := k.2
    simp only [Fin.getElem_fin] at *
    by_cases hlt : ipRank (Digraph.listArcs (v₀ :: rest))[k.1].1 < 5
    · have hw := ipWeight_eq_one_of_ipRank_lt_five (a := (Digraph.listArcs (v₀ :: rest))[k.1].1)
        (b := (Digraph.listArcs (v₀ :: rest))[k.1].2) hlt
      have hne :
          (⟨v₀ :: rest, k⟩ : (P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length) ≠
            ⟨P₀, ⟨k₀, hk₀_lt⟩⟩ := by
        intro heq; cases heq; rw [hk₀_eq] at hlt; omega
      have hk_le4 : k.1 ≤ 4 := by omega
      simp only [hlt, true_and, ↓reduceIte, hw, Nat.cast_one, one_mul, hne, sub_zero]
      have hk01234 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 := by omega
      rcases hk01234 with hk0 | hk0 | hk0 | hk0 | hk0
      · simp [hk0]
      · simp [hk0]; norm_num
      · simp [hk0]; norm_num
      · simp [hk0]; norm_num
      · simp [hk0]; norm_num
    · have hr5 : ipRank (Digraph.listArcs (v₀ :: rest))[k.1].1 = 5 := by
        have := ipRank_succ_of_ipAdj hadj
        have := ipRank_le_six (Digraph.listArcs (v₀ :: rest))[k.1].2
        omega
      have hw5 : ipWeight Φ (Digraph.listArcs (v₀ :: rest))[k.1].1
          (Digraph.listArcs (v₀ :: rest))[k.1].2 = 29 * Φ.clauses.length := by
        rcases e_eq : (Digraph.listArcs (v₀ :: rest))[k.1] with ⟨a, b⟩
        rw [e_eq] at hr5 hadj
        cases a <;> simp at hr5
        cases b <;> simp [ipAdj_apply] at hadj
        rfl
      simp only [hlt, false_and, ↓reduceIte, add_zero, hw5, Nat.cast_mul, Nat.cast_ofNat]
      by_cases hpk0 :
          (⟨v₀ :: rest, k⟩ : (P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length) =
            ⟨P₀, ⟨k₀, hk₀_lt⟩⟩
      · simp only [hpk0, ↓reduceIte]
        have hk_eq : k.1 = k₀ := congrArg (fun x ↦ x.2.1) hpk0
        have hle6 : Real.logb 2 ((k.1 : ℝ) + 2) ≤ Real.logb 2 6 := by
          refine (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr ?_
          have : (k.1 : ℝ) ≤ 4 := Nat.cast_le.mpr (hk_eq ▸ hk₀_le4)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hle6
          (by positivity : (0 : ℝ) ≤ 29 * (Φ.clauses.length : ℝ))
        linarith
      · simp only [hpk0, ↓reduceIte, sub_zero]
        have hk_le5 : k.1 ≤ 5 := by omega
        refine mul_le_mul_of_nonneg_left
          ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr ?_)
          (by positivity)
        have : (k.1 : ℝ) ≤ 5 := Nat.cast_le.mpr hk_le5
        linarith

private def pathArcPairs {Φ : ThreeSATInstance} (paths : List (List (IPVert Φ))) :
    List ((P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length) :=
  paths.flatMap fun P ↦
    (List.finRange (Digraph.listArcs P).length).map fun k ↦ ⟨P, k⟩

private lemma mem_pathArcPairs_iff {Φ : ThreeSATInstance} {paths : List (List (IPVert Φ))}
    {pk : (P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length} :
    pk ∈ pathArcPairs paths ↔ pk.1 ∈ paths := by
  dsimp only [pathArcPairs]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨P, hP, hmem⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
    exact hP
  · intro hP
    exact ⟨pk.1, hP, List.mem_map.mpr ⟨pk.2, List.mem_finRange _, rfl⟩⟩

private lemma pathArcPairs_map_getElem {Φ : ThreeSATInstance}
    (paths : List (List (IPVert Φ))) :
    (pathArcPairs paths).map (fun pk ↦ (Digraph.listArcs pk.1)[pk.2]) =
      paths.flatMap Digraph.listArcs := by
  dsimp only [pathArcPairs]
  rw [List.map_flatMap]
  refine List.flatMap_congr fun P _ ↦ ?_
  rw [List.map_map]; dsimp only [Function.comp_def]; exact List.map_getElem_finRange _

private lemma pathArcPairs_map_nodup {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))}
    (hperm : (paths.flatMap Digraph.listArcs).Perm (ipAllArcs Φ)) :
    ((pathArcPairs paths).map fun pk ↦ (Digraph.listArcs pk.1)[pk.2]).Nodup := by
  rw [pathArcPairs_map_getElem]
  exact hperm.nodup_iff.mpr (ipAllArcs_nodup Φ)

private lemma pathArcPairs_nodup {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))}
    (hperm : (paths.flatMap Digraph.listArcs).Perm (ipAllArcs Φ)) :
    (pathArcPairs paths).Nodup :=
  List.Nodup.of_map _ (pathArcPairs_map_nodup hperm)

private lemma pathArcPairs_filter_lt5_length {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))}
    (hperm : (paths.flatMap Digraph.listArcs).Perm (ipAllArcs Φ)) :
    ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5)).length =
      26 * Φ.clauses.length := by
  have hf : ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5)).map
        (fun pk ↦ (Digraph.listArcs pk.1)[pk.2]) =
      (paths.flatMap Digraph.listArcs).filter fun e ↦ decide (ipRank e.1 < 5) := by
    rw [← pathArcPairs_map_getElem, List.filter_map]; rfl
  rw [← List.length_map (f := fun pk ↦ (Digraph.listArcs pk.1)[pk.2]), hf,
    (hperm.filter _).length_eq, (ipAllArcs_filter_counts Φ).1]

private lemma step1_pos_count_le {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))} (hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ))
    (hperm : (paths.flatMap Digraph.listArcs).Perm (ipAllArcs Φ))
    (c rmax bound : ℕ)
    (hfilter : ((ipAllArcs Φ).filter fun e ↦ decide (ipRank e.1 ≤ rmax)).length = bound)
    (hrmax : rmax = 4 - c) :
    ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ c ≤ pk.2.1)).length ≤ bound := by
  have hpairs_nd := pathArcPairs_nodup hperm
  let F := (pathArcPairs paths).filter fun pk ↦
    decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ c ≤ pk.2.1)
  let g : ((P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length) → IPVert Φ × IPVert Φ :=
    fun pk ↦ (Digraph.listArcs pk.1)[pk.2.1 - c]'(by have := pk.2.2; omega)
  have hginj : ∀ x ∈ F, ∀ y ∈ F, g x = g y → x = y := by
    intro ⟨Px, kx⟩ hx ⟨Py, ky⟩ hy hgeq
    simp only [F, List.mem_filter, mem_pathArcPairs_iff, decide_eq_true_eq] at hx hy
    have hqx :
        (⟨Px, ⟨kx.1 - c, by have := kx.2; omega⟩⟩ :
          (P : List (IPVert Φ)) × _) ∈ pathArcPairs paths :=
      mem_pathArcPairs_iff.mpr hx.1
    have hqy :
        (⟨Py, ⟨ky.1 - c, by have := ky.2; omega⟩⟩ :
          (P : List (IPVert Φ)) × _) ∈ pathArcPairs paths :=
      mem_pathArcPairs_iff.mpr hy.1
    have hnd_map := (List.nodup_map_iff_inj_on hpairs_nd).mp (pathArcPairs_map_nodup hperm)
    have hq_eq := hnd_map _ hqx _ hqy hgeq
    have hP_eq : Px = Py := congrArg Sigma.fst hq_eq
    subst hP_eq
    have hsub_eq : kx.1 - c = ky.1 - c := by
      have h2 := eq_of_heq (Sigma.mk.inj hq_eq).2
      exact congrArg Fin.val h2
    have hk_eq : kx.1 = ky.1 := by
      have hcx := hx.2.2; have hcy := hy.2.2
      omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
  have hF_nd : (F.map g).Nodup := (hpairs_nd.filter _).map_on hginj
  have hF_sub : F.map g ⊆ (paths.flatMap Digraph.listArcs).filter fun e ↦
      decide (ipRank e.1 ≤ rmax) := by
    intro e he
    obtain ⟨⟨P, k⟩, hpk, rfl⟩ := List.mem_map.mp he
    simp only [F, List.mem_filter, mem_pathArcPairs_iff, decide_eq_true_eq] at hpk
    have hsub_lt : k.1 - c < (Digraph.listArcs P).length := by have := k.2; omega
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨P, hpk.1, List.getElem_mem hsub_lt⟩, ?_⟩
    cases P with
    | nil => exact absurd hsub_lt (by simp)
    | cons v₀ rest =>
      have hrsub := (ipPath_rank_eq (hch_all _ hpk.1) v₀ rfl hsub_lt).1
      have hrk := (ipPath_rank_eq (hch_all _ hpk.1) v₀ rfl k.2).1
      have hlt := hpk.2.1; have hge := hpk.2.2
      simp only [Fin.getElem_fin] at hrk hlt hge
      dsimp only [g]
      simp only [decide_eq_true_eq]
      rw [hrsub]; omega
  have hcard := Finset.card_le_card (fun x hx ↦
    List.mem_toFinset.mpr (hF_sub (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hF_nd, List.length_map] at hcard
  have hcard_rhs : ((paths.flatMap Digraph.listArcs).filter fun e ↦
      decide (ipRank e.1 ≤ rmax)).toFinset.card ≤ bound :=
    (List.toFinset_card_le _).trans (by rw [(hperm.filter _).length_eq, hfilter])
  exact hcard.trans hcard_rhs

private lemma step1_k1_count_le {Φ : ThreeSATInstance}
    {paths : List (List (IPVert Φ))} (hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ))
    (hperm : (paths.flatMap Digraph.listArcs).Perm (ipAllArcs Φ)) :
    ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 1 ≤ pk.2.1)).length ≤
      20 * Φ.clauses.length := by
  let m := Φ.clauses.length
  have hcnt_lt5 : ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5)).length = 26 * m :=
    pathArcPairs_filter_lt5_length hperm
  let F0 := (pathArcPairs paths).filter fun pk ↦
    decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ pk.2.1 = 0)
  let E34 := (paths.flatMap Digraph.listArcs).filter fun e ↦
    decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4)
  have hE34_len : E34.length = 15 * m := by
    rw [(hperm.filter _).length_eq, (ipAllArcs_filter_rank_counts Φ).2.2]
  let arcsOfF0 : List (IPVert Φ × IPVert Φ) := F0.flatMap fun pk ↦
    ((Digraph.listArcs pk.1).filter fun e ↦ decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4))
  have hsub34 : E34 ⊆ arcsOfF0 := by
    intro e he
    simp only [E34, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨P, hP, heP⟩ := List.mem_flatMap.mp he.1
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp heP
    have hkpos : 0 < (Digraph.listArcs P).length := by omega
    refine List.mem_flatMap.mpr ⟨⟨P, ⟨0, hkpos⟩⟩, ?_, ?_⟩
    · simp only [F0, List.mem_filter, mem_pathArcPairs_iff, decide_eq_true_eq]
      refine ⟨hP, ?_, trivial⟩
      cases P with
      | nil => exact absurd hkpos (by simp)
      | cons v₀ rest =>
        have hr0 := (ipPath_rank_eq (hch_all _ hP) v₀ rfl (k := 0) hkpos).1
        have hrk := (ipPath_rank_eq (hch_all _ hP) v₀ rfl hk_lt).1
        simp only [Fin.getElem_fin]; omega
    · exact List.mem_filter.mpr ⟨List.getElem_mem hk_lt, decide_eq_true_eq.mpr he.2⟩
  have harcs_len : arcsOfF0.length ≤ 2 * F0.length := by
    dsimp only [arcsOfF0]
    rw [List.length_flatMap]
    have hle2 : ∀ pk ∈ F0,
        ((Digraph.listArcs pk.1).filter
          fun e ↦ decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4)).length ≤ 2 := by
      intro ⟨P', k'⟩ hpk
      simp only [F0, List.mem_filter, mem_pathArcPairs_iff, decide_eq_true_eq] at hpk
      dsimp only
      cases P' with
      | nil => exact absurd k'.2 (by simp)
      | cons v₀ rest =>
        let sub := ((Digraph.listArcs (v₀ :: rest)).filter fun e ↦
          decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4)).map (fun e ↦ ipRank e.1)
        have hsub_nd : sub.Nodup := by
          have hnd_a : (Digraph.listArcs (v₀ :: rest)).Nodup :=
            (List.nodup_flatMap.mp (hperm.nodup_iff.mpr (ipAllArcs_nodup Φ))).1 _ hpk.1
          refine (hnd_a.filter _).map_on fun e₁ he₁ e₂ he₂ hreq ↦ ?_
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he₁).1
          obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he₂).1
          have hr1 := (ipPath_rank_eq (hch_all _ hpk.1) v₀ rfl hk₁).1
          have hr2 := (ipPath_rank_eq (hch_all _ hpk.1) v₀ rfl hk₂).1
          have : k₁ = k₂ := by omega
          subst this; rfl
        have hsub_sub : sub ⊆ [3, 4] := by
          intro r hr
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          simp only [List.mem_filter, decide_eq_true_eq] at he
          rcases he.2 with h3 | h4
          · simp [h3]
          · simp [h4]
        have hc := Finset.card_le_card (t := ([3, 4] : List ℕ).toFinset) (fun x hx ↦
          List.mem_toFinset.mpr (hsub_sub (List.mem_toFinset.mp hx)))
        rw [List.toFinset_card_of_nodup hsub_nd, List.length_map] at hc
        exact hc.trans (by decide : ([3, 4] : List ℕ).toFinset.card ≤ 2)
    calc (F0.map fun pk ↦ ((Digraph.listArcs pk.1).filter
            fun e ↦ decide (ipRank e.1 = 3 ∨ ipRank e.1 = 4)).length).sum
        ≤ (F0.map fun _ ↦ 2).sum := List.sum_le_sum hle2
      _ = 2 * F0.length := by simp [mul_comm]
  have hc34 := Finset.card_le_card (fun x hx ↦
    List.mem_toFinset.mpr (hsub34 (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup (hperm.nodup_iff.mpr (ipAllArcs_nodup Φ) |>.filter _),
    hE34_len] at hc34
  have hF0_ge : 15 * m ≤ 2 * F0.length := hc34.trans ((List.toFinset_card_le _).trans harcs_len)
  have hsplit_01 := length_filter_and_add_not (pathArcPairs paths)
    (fun pk ↦ decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5))
    (fun pk ↦ decide (1 ≤ pk.2.1))
  have h1_eq : ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 1 ≤ pk.2.1)).length =
      ((pathArcPairs paths).filter fun pk ↦
        decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5) && decide (1 ≤ pk.2.1)).length := rfl
  have h0_eq : F0.length =
      ((pathArcPairs paths).filter fun pk ↦
        decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5) && !decide (1 ≤ pk.2.1)).length := by
    dsimp only [F0]; congr 1; refine List.filter_congr fun pk _ ↦ Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [← h1_eq, ← h0_eq, hcnt_lt5] at hsplit_01
  dsimp only [m] at hF0_ge hsplit_01
  omega

private lemma step1_sum_upper {α : Type*} [DecidableEq α]
    (L : List α) (w : α → ℝ) (p0 p1 p2 p3 p4 : α → Prop)
    [DecidablePred p0] [DecidablePred p1] [DecidablePred p2] [DecidablePred p3] [DecidablePred p4]
    (x₀ : α) (m : ℕ)
    (hterm : ∀ x ∈ L, w x ≤
      (if p0 x then Real.logb 2 2 else (29 * (m : ℝ)) * Real.logb 2 7) +
      (if p1 x then Real.logb 2 3 - Real.logb 2 2 else 0) +
      (if p2 x then Real.logb 2 4 - Real.logb 2 3 else 0) +
      (if p3 x then Real.logb 2 5 - Real.logb 2 4 else 0) +
      (if p4 x then Real.logb 2 6 - Real.logb 2 5 else 0) -
      (if x = x₀ then (29 * (m : ℝ)) * (Real.logb 2 7 - Real.logb 2 6) else 0))
    (hc0 : (L.filter fun x ↦ decide (p0 x)).length = 26 * m)
    (hcn0 : (L.filter fun x ↦ !decide (p0 x)).length = 3 * m)
    (hc1 : (L.filter fun x ↦ decide (p1 x)).length ≤ 20 * m)
    (hc2 : (L.filter fun x ↦ decide (p2 x)).length ≤ 11 * m)
    (hc3 : (L.filter fun x ↦ decide (p3 x)).length ≤ 7 * m)
    (hc4 : (L.filter fun x ↦ decide (p4 x)).length ≤ 3 * m)
    (hbad : (L.filter fun x ↦ decide (x = x₀)).length = 1) :
    (L.map w).sum ≤
      (3 * (m : ℝ) - 1) * (29 * (m : ℝ)) * Real.logb 2 7 +
        (29 * (m : ℝ)) * Real.logb 2 6 +
        ((6 * (m : ℝ)) * Real.logb 2 2 + (9 * (m : ℝ)) * Real.logb 2 3 +
          (4 * (m : ℝ)) * Real.logb 2 4 + (4 * (m : ℝ)) * Real.logb 2 5 +
          (3 * (m : ℝ)) * Real.logb 2 6) := by
  have hs1 := List.sum_le_sum hterm
  rw [sum_map_add_five_sub, sum_map_ite_const, sum_map_ite_zero, sum_map_ite_zero,
    sum_map_ite_zero, sum_map_ite_zero, sum_map_ite_zero, hc0, hcn0, hbad] at hs1
  have h32 : (0 : ℝ) ≤ Real.logb 2 3 - Real.logb 2 2 :=
    sub_nonneg.mpr ((Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num))
  have h43 : (0 : ℝ) ≤ Real.logb 2 4 - Real.logb 2 3 :=
    sub_nonneg.mpr ((Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num))
  have h54 : (0 : ℝ) ≤ Real.logb 2 5 - Real.logb 2 4 :=
    sub_nonneg.mpr ((Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num))
  have h65 : (0 : ℝ) ≤ Real.logb 2 6 - Real.logb 2 5 :=
    sub_nonneg.mpr ((Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num))
  have hk1_r : ((L.filter fun x ↦ decide (p1 x)).length : ℝ) ≤ 20 * (m : ℝ) := by exact_mod_cast hc1
  have hk2_r : ((L.filter fun x ↦ decide (p2 x)).length : ℝ) ≤ 11 * (m : ℝ) := by exact_mod_cast hc2
  have hk3_r : ((L.filter fun x ↦ decide (p3 x)).length : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast hc3
  have hk4_r : ((L.filter fun x ↦ decide (p4 x)).length : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hc4
  have hm1 := mul_le_mul_of_nonneg_right hk1_r h32
  have hm2 := mul_le_mul_of_nonneg_right hk2_r h43
  have hm3 := mul_le_mul_of_nonneg_right hk3_r h54
  have hm4 := mul_le_mul_of_nonneg_right hk4_r h65
  push_cast at hs1
  linarith

/-- Step 1 of the backward proof (`main.tex:345-363`): every path in `paths` either has length `6`
(placing its unique type-$\mathrm{T}$ arc at position `5`) or uses only arcs of tail rank `< 5`. -/
lemma bwd_step1_all_typeT_at_pos5 {Φ : ThreeSATInstance} (hΦ : IsIPReadyThreeSAT Φ)
    {pathsV : List (List (Fin (ipReductionGraph Φ).numVerts))}
    (hpart : IsPathPartition (ipReductionGraph Φ) pathsV)
    (hscore : Real.logb 2 (ipReductionTarget Φ : ℝ) ≤ collectionScore (ipReductionGraph Φ) pathsV) :
    ∀ P ∈ pathsV.map (List.map (ipVertEquivVert Φ).symm),
      (Digraph.listArcs P).length = 6 ∨ ∀ e ∈ Digraph.listArcs P, ipRank e.1 < 5 := by
  let paths := pathsV.map (List.map (ipVertEquivVert Φ).symm)
  have hperm := paths_flatMap_arcs_perm hpart
  have hch_all : ∀ P ∈ paths, P.IsChain (ipAdj Φ) := by
    intro P hP; obtain ⟨PV, hPV, rfl⟩ := List.mem_map.mp hP
    rw [List.isChain_map]; exact (hpart.1 PV hPV).1.2.2.imp fun u v hadj ↦ hadj
  by_contra hnot
  push Not at hnot
  obtain ⟨P₀, hP₀, hlen₀, e₀, he₀, hrank₀⟩ := hnot
  obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp he₀
  have hlen_le := ipPath_arcs_length_le_six (hch_all P₀ hP₀)
  have hk₀_le4 : k₀ ≤ 4 := by omega
  let m := Φ.clauses.length
  have hm : 1 ≤ m := hΦ.one_le_numClauses
  have hpairs_nd := pathArcPairs_nodup hperm
  have hpairs_k₀ :
      (⟨P₀, ⟨k₀, hk₀_lt⟩⟩ :
        (P : List (IPVert Φ)) × Fin (Digraph.listArcs P).length) ∈ pathArcPairs paths :=
    mem_pathArcPairs_iff.mpr hP₀
  have hscore_eq : collectionScore (ipReductionGraph Φ) pathsV =
      ((pathArcPairs paths).map fun pk ↦
        (ipWeight Φ (Digraph.listArcs pk.1)[pk.2].1 (Digraph.listArcs pk.1)[pk.2].2 : ℝ) *
          Real.logb 2 ((pk.2.1 : ℝ) + 2)).sum := by
    conv_lhs => rw [← map_mapIPPath_symm Φ pathsV, collectionScore_def, List.map_map]
    dsimp only [pathArcPairs]
    rw [List.map_flatMap, sum_flatMap_eq]
    refine sum_map_congr paths fun P _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [pathScore_mapIPPath_eq, List.map_map]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hcnt_ge5 : ((pathArcPairs paths).filter fun pk ↦
      !decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5)).length = 3 * m := by
    have htot := length_filter_add_not (pathArcPairs paths)
      (fun pk ↦ decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5))
    have hcnt_lt5 := pathArcPairs_filter_lt5_length hperm
    have hlen_pairs : (pathArcPairs paths).length = 29 * m := by
      rw [← List.length_map (f := fun pk ↦ (Digraph.listArcs pk.1)[pk.2]),
        pathArcPairs_map_getElem, hperm.length_eq, ipAllArcs_length]
    rw [hcnt_lt5, hlen_pairs] at htot
    dsimp only [m] at htot ⊢
    omega
  have hcnt_k4 : ((pathArcPairs paths).filter fun pk ↦
      decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ pk.2.1 = 4)).length ≤ 3 * m := by
    have h4 := step1_pos_count_le hch_all hperm 4 0 (3 * m)
      (by simpa [Nat.le_zero] using (ipAllArcs_filter_counts Φ).2.2) rfl
    have heq : ((pathArcPairs paths).filter fun pk ↦
        decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ pk.2.1 = 4)) =
        ((pathArcPairs paths).filter fun pk ↦
          decide (ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 4 ≤ pk.2.1)) := by
      refine List.filter_congr fun ⟨P, k⟩ hpk ↦ ?_
      have hP := mem_pathArcPairs_iff.mp hpk
      cases P with
      | nil => exact absurd k.2 (by simp)
      | cons v₀ rest =>
        have hrk := (ipPath_rank_eq (hch_all _ hP) v₀ rfl k.2).1
        simp only [Fin.getElem_fin, decide_eq_decide] at hrk ⊢
        omega
    rw [heq]; exact h4
  have hsum_le : collectionScore (ipReductionGraph Φ) pathsV ≤
      (3 * (m : ℝ) - 1) * (29 * (m : ℝ)) * Real.logb 2 7 +
        (29 * (m : ℝ)) * Real.logb 2 6 +
        ((6 * (m : ℝ)) * Real.logb 2 2 + (9 * (m : ℝ)) * Real.logb 2 3 +
          (4 * (m : ℝ)) * Real.logb 2 4 + (4 * (m : ℝ)) * Real.logb 2 5 +
          (3 * (m : ℝ)) * Real.logb 2 6) := by
    rw [hscore_eq]
    exact step1_sum_upper (pathArcPairs paths)
      (fun pk ↦ (ipWeight Φ (Digraph.listArcs pk.1)[pk.2].1 (Digraph.listArcs pk.1)[pk.2].2 : ℝ) *
        Real.logb 2 ((pk.2.1 : ℝ) + 2))
      (fun pk ↦ ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5)
      (fun pk ↦ ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 1 ≤ pk.2.1)
      (fun pk ↦ ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 2 ≤ pk.2.1)
      (fun pk ↦ ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ 3 ≤ pk.2.1)
      (fun pk ↦ ipRank (Digraph.listArcs pk.1)[pk.2].1 < 5 ∧ pk.2.1 = 4)
      ⟨P₀, ⟨k₀, hk₀_lt⟩⟩ m
      (fun ⟨P, k⟩ hpk ↦ step1_term_le hch_all hk₀_eq hrank₀ hk₀_le4
        (mem_pathArcPairs_iff.mp hpk) k)
      (pathArcPairs_filter_lt5_length hperm) hcnt_ge5
      (step1_k1_count_le hch_all hperm)
      (step1_pos_count_le hch_all hperm 2 2 (11 * m) (ipAllArcs_filter_rank_counts Φ).2.1 rfl)
      (step1_pos_count_le hch_all hperm 3 1 (7 * m) (ipAllArcs_filter_rank_counts Φ).1 rfl)
      hcnt_k4
      (length_filter_eq_of_nodup hpairs_nd hpairs_k₀)
  rw [logb_ipReductionTarget] at hscore
  have haux := step1_aux_logb_le m
  have hst1 := step1_logb_ineq hm
  dsimp only [m] at hsum_le haux hst1
  linarith

/-! ### Section 3: Path-Shape Classification and List Nodup Helpers -/

lemma list_eq_seven_of_arcs_six {α : Type*} :
    ∀ (P : List α), (Digraph.listArcs P).length = 6 →
      ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆, P = [v₀, v₁, v₂, v₃, v₄, v₅, v₆]
  | [v₀, v₁, v₂, v₃, v₄, v₅, v₆], _ => ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

lemma ipChain_len6_eq {Φ : ThreeSATInstance} {P : List (IPVert Φ)}
    (hch : P.IsChain (ipAdj Φ)) (hlen : (Digraph.listArcs P).length = 6) :
    ∃ (i : Fin Φ.numVars) (r : Fin (ipVarOccCount Φ i)),
      P = [.s i, .t1 i r, .t2 i r, .v i r, .y i r, .u i r, .t i] ∨
      P = [.s i, .t1 i r, .t2 i r, .v i r, .ybar i r, .u i (nextOcc r), .t i] := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆, rfl⟩ := list_eq_seven_of_arcs_six P hlen
  have hr5 := (ipPath_rank_eq hch v₀ rfl (k := 5) (by simp)).2
  have hv₆_le := ipRank_le_six v₆
  have hv₀_rank : ipRank v₀ = 0 := by simp at hr5; omega
  have hi : ∃ i, v₀ = .s i := by
    cases v₀ <;> simp at hv₀_rank
    exact ⟨_, rfl⟩
  obtain ⟨i, rfl⟩ := hi
  obtain ⟨h01, hch1⟩ := List.isChain_cons_cons.mp hch
  obtain ⟨h12, hch2⟩ := List.isChain_cons_cons.mp hch1
  obtain ⟨h23, hch3⟩ := List.isChain_cons_cons.mp hch2
  obtain ⟨h34, hch4⟩ := List.isChain_cons_cons.mp hch3
  obtain ⟨h45, hch5⟩ := List.isChain_cons_cons.mp hch4
  have h56 := (List.isChain_cons_cons.mp hch5).1
  cases v₁ <;> simp only [ipAdj_apply] at h01
  subst h01
  rename_i r
  cases v₂ <;> simp only [ipAdj_apply] at h12
  rcases h12 with ⟨rfl, hr12⟩; have hreq := Fin.ext hr12; subst hreq
  cases v₃ <;> simp only [ipAdj_apply] at h23
  rcases h23 with ⟨rfl, hr23⟩; have hreq := Fin.ext hr23; subst hreq
  cases v₄ <;> simp only [ipAdj_apply] at h34
  · rcases h34 with ⟨rfl, hr34⟩; have hreq := Fin.ext hr34; subst hreq
    cases v₅ <;> simp only [ipAdj_apply] at h45
    rcases h45 with ⟨rfl, hr45⟩; have hreq := Fin.ext hr45; subst hreq
    cases v₆ <;> simp only [ipAdj_apply] at h56
    subst h56
    exact ⟨i, r, Or.inl rfl⟩
  · rcases h34 with ⟨rfl, hr34⟩; have hreq : r = _ := Fin.ext hr34; subst hreq
    cases v₅ <;> simp only [ipAdj_apply] at h45
    rcases h45 with ⟨rfl, hr45⟩; have hreq : _ = nextOcc r := Fin.ext hr45; subst hreq
    cases v₆ <;> simp only [ipAdj_apply] at h56
    subst h56
    exact ⟨i, r, Or.inr rfl⟩

lemma nextOcc_iterate_surj {Φ : ThreeSATInstance} (i : Fin Φ.numVars)
    (r₁ r₂ : Fin (ipVarOccCount Φ i)) :
    ∃ k : ℕ, (nextOcc (Φ := Φ) (i := i))^[k] r₁ = r₂ := by
  let ℓ := ipVarOccCount Φ i
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (Fin.pos r₁).ne'
  have hiter : ∀ k : ℕ, ((nextOcc (Φ := Φ) (i := i))^[k] r₁).1 = (r₁.1 + k) % ℓ := by
    intro k
    induction k with
    | zero => exact (Nat.mod_eq_of_lt r₁.2).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', nextOcc_def, ih]
      dsimp only [ℓ]
      rw [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨(r₂.1 + ℓ - r₁.1) % ℓ, Fin.ext ?_⟩
  rw [hiter]
  have hmod : (r₁.1 + (r₂.1 + ℓ - r₁.1) % ℓ) % ℓ = (r₁.1 + (r₂.1 + ℓ - r₁.1)) % ℓ := by
    simp [Nat.add_mod]
  rw [hmod]
  have hsum : r₁.1 + (r₂.1 + ℓ - r₁.1) = r₂.1 + ℓ := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r₂.2]

lemma nodup_of_nodup_flatMap_ne_nil {α β : Type*} (f : α → List β) :
    ∀ {L : List α}, (L.flatMap f).Nodup → (∀ a ∈ L, f a ≠ []) → L.Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hne => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, nodup_of_nodup_flatMap_ne_nil f hnd.2.1
      fun x hx ↦ hne x (List.mem_cons_of_mem a hx)⟩
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne a List.mem_cons_self)
    exact hnd.2.2 _ hb _ (List.mem_flatMap.mpr ⟨a, ha, hb⟩) rfl

lemma eq_of_mem_listArcs_of_nodup {α β : Type*} (f : α → List β) :
    ∀ {L : List α}, (L.flatMap f).Nodup →
      ∀ {a₁ a₂ : α}, a₁ ∈ L → a₂ ∈ L → ∀ {b : β}, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂
  | [], _, _, _, ha₁, _, _, _, _ => by simp at ha₁
  | x :: xs, hnd, a₁, a₂, ha₁, ha₂, b, hb₁, hb₂ => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    simp only [List.mem_cons] at ha₁ ha₂
    rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
    · rfl
    · exact absurd rfl (hnd.2.2 _ hb₁ _ (List.mem_flatMap.mpr ⟨a₂, ha₂, hb₂⟩))
    · exact absurd rfl (hnd.2.2 _ hb₂ _ (List.mem_flatMap.mpr ⟨a₁, ha₁, hb₁⟩))
    · exact eq_of_mem_listArcs_of_nodup f hnd.2.1 ha₁ ha₂ hb₁ hb₂

lemma list_eq_five_of_arcs_four {α : Type*} :
    ∀ (P : List α), (Digraph.listArcs P).length = 4 →
      ∃ v₀ v₁ v₂ v₃ v₄, P = [v₀, v₁, v₂, v₃, v₄]
  | [v₀, v₁, v₂, v₃, v₄], _ => ⟨v₀, v₁, v₂, v₃, v₄, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

lemma ipChain_len4_eq {Φ : ThreeSATInstance} {P : List (IPVert Φ)}
    (hch : P.IsChain (ipAdj Φ)) (hlen : (Digraph.listArcs P).length = 4)
    (hlt5 : ∀ e ∈ Digraph.listArcs P, ipRank e.1 < 5)
    (hnot_t1 : ∀ i r, (IPVert.t1 i r, IPVert.t2 i r) ∉ Digraph.listArcs P) :
    ∃ (j : Fin Φ.clauses.length) (p : Fin 3),
      let occ := ipSlotOcc Φ j p
      P = [.z0 j, .z1 j, .z2 j,
        if (slotLit Φ (j, p)).2 then .y occ.1 occ.2 else .ybar occ.1 occ.2,
        if (slotLit Φ (j, p)).2 then .u occ.1 occ.2 else .u occ.1 (nextOcc occ.2)] := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, rfl⟩ := list_eq_five_of_arcs_four P hlen
  have hr3 := (ipPath_rank_eq hch v₀ rfl (k := 3) (by simp)).1
  have hv₃_lt := hlt5 (Digraph.listArcs [v₀, v₁, v₂, v₃, v₄])[3] (List.getElem_mem _)
  obtain ⟨h01, hch1⟩ := List.isChain_cons_cons.mp hch
  obtain ⟨h12, hch2⟩ := List.isChain_cons_cons.mp hch1
  obtain ⟨h23, hch3⟩ := List.isChain_cons_cons.mp hch2
  have h34 := (List.isChain_cons_cons.mp hch3).1
  cases v₀ <;> simp at hr3 hv₃_lt <;> try omega
  · rename_i i
    cases v₁ <;> simp only [ipAdj_apply] at h01; subst h01
    rename_i r
    cases v₂ <;> simp only [ipAdj_apply] at h12
    rcases h12 with ⟨hi12, hr12⟩
    subst hi12
    have hreq : r = _ := Fin.ext hr12
    subst hreq
    exact absurd (by simp) (hnot_t1 i r)
  · rename_i i r
    cases v₁ <;> simp only [ipAdj_apply] at h01
    rcases h01 with ⟨rfl, hr01⟩
    have hreq : r = _ := Fin.ext hr01
    subst hreq
    exact absurd (by simp) (hnot_t1 i r)
  · rename_i j
    cases v₁ <;> simp only [ipAdj_apply] at h01; subst h01
    cases v₂ <;> simp only [ipAdj_apply] at h12; subst h12
    cases v₃ <;> simp only [ipAdj_apply] at h23
    · rcases h23 with ⟨rfl, hb⟩
      rename_i i r
      cases v₄ <;> simp only [ipAdj_apply] at h34
      rcases h34 with ⟨rfl, hr34⟩; have hreq := Fin.ext hr34; subst hreq
      let p := (ipOccSlot Φ i r).2
      have hocc : ipSlotOcc Φ (ipOccSlot Φ i r).1 p = ⟨i, r⟩ :=
        ipSlotOcc_ipOccSlot Φ i r
      refine ⟨(ipOccSlot Φ i r).1, p, ?_⟩
      dsimp only
      rw [hocc, hb]
      simp
    · rcases h23 with ⟨rfl, hb⟩
      rename_i i r
      cases v₄ <;> simp only [ipAdj_apply] at h34
      rcases h34 with ⟨rfl, hr34⟩; have hreq : _ = nextOcc r := Fin.ext hr34; subst hreq
      let p := (ipOccSlot Φ i r).2
      have hocc : ipSlotOcc Φ (ipOccSlot Φ i r).1 p = ⟨i, r⟩ :=
        ipSlotOcc_ipOccSlot Φ i r
      refine ⟨(ipOccSlot Φ i r).1, p, ?_⟩
      dsimp only
      rw [hocc, hb]
      simp

end Papers.arxiv_2503_13398
