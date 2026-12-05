module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2510_00149.Defs

/-!
# Tighter Upper Bounds for Stars and Complete Graphs

This module formalizes under standard Lean axioms the `3n` upper bounds on the color
reversal number of star graphs and complete graphs (`arXiv:2510.00149v1`, Section 4), together
with exact small-graph evaluations and strict improvement benchmarks over the general `4n - 4` /
`4n - 3` upper bounds:

* **Star graphs**: explicit word construction `w_n = u ++ [r]` of length `3n` globally reversing
  all colors on `SimpleGraph.starGraph r` for `n ≥ 2`, yielding
  `colorReversalNumber (SimpleGraph.starGraph r) ≤ 3 * n`.
* **Complete graphs**: star-complete duality under local complementation at a vertex `r`,
  explicit word `r :: u` of length `3n` globally reversing all colors on
  `SimpleGraph.completeGraph V` for `n ≥ 2`, and `colorReversalNumber (SimpleGraph.completeGraph V)
  ≤ 3 * n`.
* **Non-vacuity and sharpness benchmarks**: exact values `colorReversalNumber = 2` on `K₂` and
  `S₂`, and strict witnesses showing `3n < 4n - 4` (`n = 6`) and `3n < 4n - 3` (`n = 5`).

## Main declarations

* `Papers.arxiv_2510_00149.exists_localInversionSeq_starGraph_prefix`
* `Papers.arxiv_2510_00149.colorReversalNumber_starGraph_le`
* `Papers.arxiv_2510_00149.localComplement_completeGraph`
* `Papers.arxiv_2510_00149.localComplement_starGraph_center`
* `Papers.arxiv_2510_00149.exists_localInversionSeq_completeGraph`
* `Papers.arxiv_2510_00149.colorReversalNumber_completeGraph_le`
* `Papers.arxiv_2510_00149.colorReversalNumber_completeGraph_fin2`
* `Papers.arxiv_2510_00149.colorReversalNumber_starGraph_fin2`
* `Papers.arxiv_2510_00149.colorReversalNumber_starGraph_fin6_lt_general`
* `Papers.arxiv_2510_00149.colorReversalNumber_completeGraph_fin6_lt_general`
* `Papers.arxiv_2510_00149.colorReversalNumber_starGraph_fin5_lt_general`
* `Papers.arxiv_2510_00149.colorReversalNumber_completeGraph_fin5_lt_general`

## Source correspondence

* `arXiv:2510.00149v1`, Section 4 (`\label{Section_4}`, lines 711–780) and Section 5 remarks
  (lines 781–792).
* `\label{star}`: `exists_localInversionSeq_starGraph_prefix`,
  `colorReversalNumber_starGraph_le`.
* `\label{complete}`: `localComplement_completeGraph`, `localComplement_starGraph_center`,
  `exists_localInversionSeq_completeGraph`, `colorReversalNumber_completeGraph_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00149

/-! ### 1. Star Graph Color Reversal -/

section StarGraph

variable {V : Type*}

private lemma localComplement_starGraph_of_ne (r x : V) (hx : x ≠ r) :
    localComplement (SimpleGraph.starGraph r) x = SimpleGraph.starGraph r := by
  ext u v
  rw [localComplement_adj, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    have hnot : ¬ ((SimpleGraph.starGraph r).Adj x u ∧ (SimpleGraph.starGraph r).Adj x v) := by
      rintro ⟨hxu, hxv⟩
      rw [SimpleGraph.starGraph_adj] at hxu hxv
      have hur : u = r := hxu.2.resolve_left hx
      have hvr : v = r := hxv.2.resolve_left hx
      exact huv (hur.trans hvr.symm)
    simp only [SimpleGraph.starGraph_adj] at hnot
    simp [hnot]

private lemma bicolorationStep_starGraph_of_ne (r x : V) (hx : x ≠ r) (β : Bicoloration V) :
    bicolorationStep (SimpleGraph.starGraph r) β x = colorFlipMap {r} β := by
  ext v
  by_cases hvr : v = r
  · rw [hvr]
    have hadj : (SimpleGraph.starGraph r).Adj x r := SimpleGraph.starGraph_center_adj' hx.symm
    rw [bicolorationStep_of_adj β hadj, colorFlipMap_of_mem β (Set.mem_singleton r)]
  · have hnadj : ¬ (SimpleGraph.starGraph r).Adj x v := by
      rw [SimpleGraph.starGraph_adj]
      rintro ⟨_, h | h⟩
      · exact hx h
      · exact hvr h
    rw [bicolorationStep_of_not_adj β hnadj, colorFlipMap_of_not_mem β hvr]

private lemma localInversion_starGraph_leaf (r x : V) (hx : x ≠ r) (β : Bicoloration V) :
    (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversion x =
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlipVertex r := by
  rw [localInversion_def, colorFlipVertex_def, colorFlip_def]
  exact BicoloredGraph.ext (localComplement_starGraph_of_ne r x hx)
    (bicolorationStep_starGraph_of_ne r x hx β)

private lemma localInversionSeq_starGraph_step (r : V) (β : Bicoloration V)
    (u : List V) (S : Set V)
    (hu : ∀ γ : Bicoloration V,
      (BicoloredGraph.mk (SimpleGraph.starGraph r) γ).localInversionSeq (u ++ [r]) =
        (BicoloredGraph.mk (SimpleGraph.starGraph r) γ).colorFlip (insert r S))
    {x : V} (hx : x ≠ r) (hxS : x ∉ S) :
    (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
        (u ++ [x, r, x] ++ [r]) =
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip (insert x (insert r S)) := by
  have h1 :
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
          (u ++ [x, r, x] ++ [r]) =
        (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
          ((u ++ [r]) ++ [r, x, r, x, r, x] ++ [x]) := by
    have hdup1 :
        (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
            ((u ++ [r]) ++ [r, x, r, x, r, x] ++ [x]) =
          (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
            (u ++ ([r, r] ++ [x, r, x, r, x, x])) := by
      simp [List.append_assoc]
    have hdup2 :
        (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
            (u ++ ([r, r] ++ [x, r, x, r, x, x])) =
          (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
            (u ++ [x, r, x, r] ++ [x, x]) := by
      rw [← List.append_assoc u [r, r], ← List.append_nil u, localInversionSeq_cancel_dup]
      simp [List.append_assoc]
    rw [hdup1, hdup2]
    have hdup3 := localInversionSeq_cancel_dup
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β) (u ++ [x, r, x, r]) [] x
    rw [List.append_nil] at hdup3
    rw [hdup3]
    simp [List.append_assoc]
  rw [h1, localInversionSeq_append, localInversionSeq_append, hu β]
  have hadj : (SimpleGraph.starGraph r).Adj r x := SimpleGraph.starGraph_center_adj hx.symm
  have hedge := localInversionSeq_edge_reversal
    ((BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip (insert r S)) hadj
  rw [hedge, colorFlip_colorFlip]
  simp only [localInversionSeq_cons, localInversionSeq_nil]
  rw [localInversion_colorFlip, localInversion_starGraph_leaf r x hx, colorFlipVertex_def,
    colorFlip_colorFlip]
  congr 1
  ext v
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hvr : v = r
  · subst hvr; simp [hx.symm]
  · by_cases hvx : v = x
    · subst hvx; simp [hx, hxS]
    · simp [hvr, hvx]

private lemma localInversionSeq_starGraph_leaves (r : V) (c₁ : V) (hc₁ : c₁ ≠ r)
    (rest : List V) (hrest : ∀ x ∈ rest, x ≠ r) (hnd : (c₁ :: rest).Nodup)
    (β : Bicoloration V) :
    (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
        ([c₁, r, c₁, r, c₁] ++ rest.flatMap (fun x ↦ [x, r, x]) ++ [r]) =
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip
        ({r, c₁} ∪ {x : V | x ∈ rest}) := by
  induction rest using List.reverseRecOn generalizing β with
  | nil =>
    have hadj : (SimpleGraph.starGraph r).Adj c₁ r := SimpleGraph.starGraph_center_adj' hc₁.symm
    have hedge := localInversionSeq_edge_reversal
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β) hadj
    change (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq
        [c₁, r, c₁, r, c₁, r] =
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip
        ({r, c₁} ∪ {x : V | x ∈ ([] : List V)})
    rw [hedge]
    congr 1
    ext v
    simp [or_comm]
  | append_singleton rest a ih =>
    have ha_ne : a ≠ r := hrest a (by simp)
    have hrest' : ∀ x ∈ rest, x ≠ r := fun x hx ↦ hrest x (by simp [hx])
    have hnd_list : (c₁ :: (rest ++ [a])).Nodup := hnd
    have ha_notin : a ∉ ({c₁} ∪ {x : V | x ∈ rest} : Set V) := by
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
      rw [List.nodup_cons, List.mem_append, List.mem_singleton] at hnd_list
      have hnd_tail := List.nodup_append.mp hnd_list.2
      exact ⟨fun h ↦ hnd_list.1 (by simp [h]), fun h ↦ hnd_tail.2.2 a h a (by simp) rfl⟩
    have hnd' : (c₁ :: rest).Nodup := by
      rw [List.nodup_cons] at hnd_list ⊢
      have hmem : c₁ ∉ rest := fun h ↦ hnd_list.1 (by simp [h])
      exact ⟨hmem, (List.nodup_append.mp hnd_list.2).1⟩
    have hstep := localInversionSeq_starGraph_step r β
      ([c₁, r, c₁, r, c₁] ++ rest.flatMap (fun x ↦ [x, r, x]))
      ({c₁} ∪ {x : V | x ∈ rest})
      (fun γ ↦ by
        rw [ih hrest' hnd' γ]
        congr 1
        ext v
        simp [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          or_assoc])
      ha_ne ha_notin
    have hword :
        [c₁, r, c₁, r, c₁] ++ (rest ++ [a]).flatMap (fun x ↦ [x, r, x]) ++ [r] =
          ([c₁, r, c₁, r, c₁] ++ rest.flatMap (fun x ↦ [x, r, x])) ++ [a, r, a] ++ [r] := by
      simp [List.flatMap_append, List.append_assoc]
    rw [hword, hstep]
    congr 1
    ext v
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      List.mem_append, List.mem_singleton]
    tauto

/-- For any star graph `SimpleGraph.starGraph r` on `n ≥ 2` vertices, there exists a uniform
prefix word `u` of length `3 * n - 1` such that `u ++ [r]` (of length `3 * n`) globally flips all
vertex colors while preserving the star graph. -/
theorem exists_localInversionSeq_starGraph_prefix {V : Type*} [Fintype V] (r : V)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ u : List V, u.length = 3 * Fintype.card V - 1 ∧
      ∀ β : Bicoloration V,
        (BicoloredGraph.mk (SimpleGraph.starGraph r) β).localInversionSeq (u ++ [r]) =
          (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip Set.univ := by
  classical
  let leaves : Finset V := Finset.univ.erase r
  have hleaves_card : leaves.card = Fintype.card V - 1 := by
    simp [leaves, Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hleaves_ne : leaves.toList ≠ [] := by
    intro hnil
    have h0 : leaves.toList.length = 0 := by simp [hnil]
    rw [Finset.length_toList, hleaves_card] at h0
    omega
  cases hL : leaves.toList with
  | nil => exact False.elim (hleaves_ne hL)
  | cons c₁ rest =>
    have hlen : rest.length + 1 = Fintype.card V - 1 := by
      have hl : (c₁ :: rest).length = leaves.toList.length := by rw [hL]
      simpa [Finset.length_toList, hleaves_card] using hl
    have hnodup : (c₁ :: rest).Nodup := by
      rw [← hL]
      exact Finset.nodup_toList leaves
    have hmem_iff : ∀ x : V, x ∈ c₁ :: rest ↔ x ≠ r := by
      intro x
      rw [← hL, Finset.mem_toList]
      simp [leaves]
    have hc₁ : c₁ ≠ r := (hmem_iff c₁).mp (by simp)
    have hrest : ∀ x ∈ rest, x ≠ r := fun x hx ↦ (hmem_iff x).mp (by simp [hx])
    let u : List V := [c₁, r, c₁, r, c₁] ++ rest.flatMap (fun x ↦ [x, r, x])
    refine ⟨u, ?_, fun β ↦ ?_⟩
    · have hflat : (rest.flatMap (fun x ↦ [x, r, x])).length = 3 * rest.length := by
        simp [List.length_flatMap, Nat.mul_comm]
      simp only [u, List.length_append, List.length_cons, List.length_nil, hflat]
      omega
    · have huniv : ({r, c₁} ∪ {x : V | x ∈ rest} : Set V) = Set.univ := by
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]
        by_cases hvr : v = r
        · left; left; exact hvr
        · have hv := (hmem_iff v).mpr hvr
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hv
          · left; right; rfl
          · right; exact hv
      have hres := localInversionSeq_starGraph_leaves r c₁ hc₁ rest hrest hnodup β
      simpa [u, huniv] using hres

/-- Every star graph on `n ≥ 2` vertices has color reversal number at most `3n`. -/
theorem colorReversalNumber_starGraph_le {V : Type*} [Fintype V] (r : V)
    (hcard : 2 ≤ Fintype.card V) :
    colorReversalNumber (SimpleGraph.starGraph r) ≤ (3 * Fintype.card V : ℕ) := by
  rcases exists_localInversionSeq_starGraph_prefix r hcard with ⟨u, hu, hseq⟩
  rw [colorReversalNumber_le_iff_exists_uniform]
  refine ⟨u ++ [r], ?_, hseq⟩
  simp only [List.length_append, List.length_singleton, hu]
  omega

end StarGraph

/-! ### 2. Complete Graph Color Reversal -/

section CompleteGraph

variable {V : Type*}

/-- Local complementation of the complete graph `K_n` at any vertex `r` yields the star graph
centered at `r`. -/
theorem localComplement_completeGraph (r : V) :
    localComplement (SimpleGraph.completeGraph V) r = SimpleGraph.starGraph r := by
  ext x y
  rw [localComplement_adj, SimpleGraph.starGraph_adj, SimpleGraph.top_adj]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ne_eq, not_false_eq_true, true_and]
    by_cases hxr : x = r
    · subst hxr; simp [hxy]
    · by_cases hyr : y = r
      · subst hyr; simp [hxy]
      · simp [hxr, hyr, Ne.symm hxr, Ne.symm hyr]

/-- Local complementation of the star graph centered at `r` at its center `r` yields the complete
graph `K_n`. -/
theorem localComplement_starGraph_center (r : V) :
    localComplement (SimpleGraph.starGraph r) r = SimpleGraph.completeGraph V := by
  rw [← localComplement_completeGraph r, localComplement_localComplement]

private lemma localInversion_completeGraph (r : V) (β : Bicoloration V) :
    (BicoloredGraph.mk (SimpleGraph.completeGraph V) β).localInversion r =
      (BicoloredGraph.mk (SimpleGraph.starGraph r) β).colorFlip ({r}ᶜ) := by
  refine BicoloredGraph.ext (localComplement_completeGraph r) (funext fun x ↦ ?_)
  rw [localInversion_coloring, colorFlip_coloring]
  by_cases hxr : x = r
  · subst hxr
    rw [bicolorationStep_self, colorFlipMap_of_not_mem _ (by simp)]
  · have hadj : (SimpleGraph.completeGraph V).Adj r x := by simp [Ne.symm hxr]
    rw [bicolorationStep_of_adj _ hadj, colorFlipMap_of_mem _ (by simp [hxr])]

/-- For the complete graph on `n ≥ 2` vertices, there exists a uniform word `w` of length `3n`
globally flipping all vertex colors while preserving `SimpleGraph.completeGraph V`. -/
theorem exists_localInversionSeq_completeGraph {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    ∃ w : List V, w.length = 3 * Fintype.card V ∧
      ∀ β : Bicoloration V,
        (BicoloredGraph.mk (SimpleGraph.completeGraph V) β).localInversionSeq w =
          (BicoloredGraph.mk (SimpleGraph.completeGraph V) β).colorFlip Set.univ := by
  have hpos : 0 < Fintype.card V := by omega
  rcases Fintype.card_pos_iff.mp hpos with ⟨r⟩
  rcases exists_localInversionSeq_starGraph_prefix r hcard with ⟨u, hu, hstar⟩
  refine ⟨r :: u, ?_, fun β ↦ ?_⟩
  · simp [hu]; omega
  · have hdup :
        (BicoloredGraph.mk (SimpleGraph.completeGraph V) β).localInversionSeq (r :: u) =
          (BicoloredGraph.mk (SimpleGraph.completeGraph V) β).localInversionSeq
            ([r] ++ (u ++ [r]) ++ [r]) := by
      have hcancel := localInversionSeq_cancel_dup
        (BicoloredGraph.mk (SimpleGraph.completeGraph V) β) (r :: u) [] r
      rw [List.append_nil, List.append_nil] at hcancel
      rw [← hcancel]
      simp [List.append_assoc]
    rw [hdup, localInversionSeq_append, localInversionSeq_append]
    simp only [localInversionSeq_cons, localInversionSeq_nil]
    rw [localInversion_completeGraph r β, localInversionSeq_colorFlip, hstar β,
      colorFlip_colorFlip]
    have hsym : symmDiff ({r}ᶜ : Set V) Set.univ = ({r} : Set V) := by
      ext v
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ]
      by_cases hvr : v = r <;> simp [hvr]
    rw [symmDiff_comm, hsym, localInversion_colorFlip, localInversion_def, colorFlip_def,
      colorFlip_def]
    refine BicoloredGraph.ext (localComplement_starGraph_center r) (funext fun x ↦ ?_)
    dsimp only
    by_cases hxr : x = r
    · rw [hxr, colorFlipMap_of_mem _ (Set.mem_singleton r), bicolorationStep_self,
        colorFlipMap_of_mem _ (Set.mem_univ r)]
    · have hadj : (SimpleGraph.starGraph r).Adj r x :=
        SimpleGraph.starGraph_center_adj (Ne.symm hxr)
      rw [colorFlipMap_of_not_mem _ (by simp [hxr]), bicolorationStep_of_adj _ hadj,
        colorFlipMap_of_mem _ (Set.mem_univ x)]

/-- Every complete graph `K_n` on `n ≥ 2` vertices has color reversal number at most `3n`. -/
theorem colorReversalNumber_completeGraph_le {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    colorReversalNumber (SimpleGraph.completeGraph V) ≤ (3 * Fintype.card V : ℕ) := by
  rcases exists_localInversionSeq_completeGraph hcard with ⟨w, hw, hseq⟩
  rw [colorReversalNumber_le_iff_exists_uniform]
  exact ⟨w, hw.le, hseq⟩

end CompleteGraph

/-! ### 3. Concrete Intended-Domain Non-Vacuity and Sharpness Benchmarks -/

section ConcreteBenchmarks

private lemma colorReversalNumber_ge_two_of_nontrivial {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) : (2 : ℕ∞) ≤ colorReversalNumber G := by
  by_contra hlt
  rw [not_le] at hlt
  have hle1 : colorReversalNumber G ≤ ((1 : ℕ) : ℕ∞) := by
    cases hcr : colorReversalNumber G with
    | top => rw [hcr] at hlt; exact False.elim (not_top_lt hlt)
    | coe m =>
      rw [hcr] at hlt
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
  rw [colorReversalNumber_le_iff_exists_uniform] at hle1
  rcases hle1 with ⟨w, hw, hseq⟩
  let β : Bicoloration V := fun _ ↦ 1
  have hβ := hseq β
  rcases exists_pair_ne V with ⟨a, b, hab⟩
  match w with
  | [] =>
    have h0 := congrArg (fun B : BicoloredGraph V ↦ B.coloring a) hβ
    simp [β, colorFlipMap_univ] at h0
  | [x] =>
    have hcol := congrArg (fun B : BicoloredGraph V ↦ B.coloring x) hβ
    simp only [localInversionSeq_cons, localInversionSeq_nil, localInversion_coloring,
      bicolorationStep_self, colorFlip_coloring, colorFlipMap_univ] at hcol
    have hneq : (1 : ℤˣ) ≠ -1 := by decide
    exact hneq hcol
  | _ :: _ :: _ =>
    simp at hw

/-- Exact evaluation on `K₂`: `cr(K₂) = 2`. -/
theorem colorReversalNumber_completeGraph_fin2 :
    colorReversalNumber (SimpleGraph.completeGraph (Fin 2)) = 2 := by
  apply le_antisymm
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, colorReversalNumber_le_iff_exists_uniform]
    refine ⟨[0, 1], le_rfl, fun β ↦ ?_⟩
    exact localInversionSeq_completeGraph_two (Fintype.card_fin 2)
      (BicoloredGraph.mk (SimpleGraph.completeGraph (Fin 2)) β) (by simp)
  · exact colorReversalNumber_ge_two_of_nontrivial (SimpleGraph.completeGraph (Fin 2))

/-- Exact evaluation on `S₂`: `cr(S₂) = 2`. -/
theorem colorReversalNumber_starGraph_fin2 :
    colorReversalNumber (SimpleGraph.starGraph (0 : Fin 2)) = 2 := by
  apply le_antisymm
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, colorReversalNumber_le_iff_exists_uniform]
    refine ⟨[0, 1], le_rfl, fun β ↦ ?_⟩
    exact localInversionSeq_completeGraph_two (Fintype.card_fin 2)
      (BicoloredGraph.mk (SimpleGraph.starGraph (0 : Fin 2)) β) (by simp)
  · exact colorReversalNumber_ge_two_of_nontrivial (SimpleGraph.starGraph (0 : Fin 2))

/-- Strict improvement over the general even-order bound `4n - 4 = 20` on `S₆` (`n = 6`):
`cr(S₆) ≤ 18 < 20`. -/
theorem colorReversalNumber_starGraph_fin6_lt_general :
    colorReversalNumber (SimpleGraph.starGraph (0 : Fin 6)) ≤ (18 : ℕ) ∧
      (18 : ℕ) < 4 * 6 - 4 := by
  refine ⟨?_, by decide⟩
  simpa using colorReversalNumber_starGraph_le (0 : Fin 6) (by decide)

/-- Strict improvement over the general even-order bound `4n - 4 = 20` on `K₆` (`n = 6`):
`cr(K₆) ≤ 18 < 20`. -/
theorem colorReversalNumber_completeGraph_fin6_lt_general :
    colorReversalNumber (SimpleGraph.completeGraph (Fin 6)) ≤ (18 : ℕ) ∧
      (18 : ℕ) < 4 * 6 - 4 := by
  refine ⟨?_, by decide⟩
  simpa using colorReversalNumber_completeGraph_le (V := Fin 6) (by decide)

/-- Strict improvement over the general odd-order bound `4n - 3 = 17` on `S₅` (`n = 5`):
`cr(S₅) ≤ 15 < 17`. -/
theorem colorReversalNumber_starGraph_fin5_lt_general :
    colorReversalNumber (SimpleGraph.starGraph (0 : Fin 5)) ≤ (15 : ℕ) ∧
      (15 : ℕ) < 4 * 5 - 3 := by
  refine ⟨?_, by decide⟩
  simpa using colorReversalNumber_starGraph_le (0 : Fin 5) (by decide)

/-- Strict improvement over the general odd-order bound `4n - 3 = 17` on `K₅` (`n = 5`):
`cr(K₅) ≤ 15 < 17`. -/
theorem colorReversalNumber_completeGraph_fin5_lt_general :
    colorReversalNumber (SimpleGraph.completeGraph (Fin 5)) ≤ (15 : ℕ) ∧
      (15 : ℕ) < 4 * 5 - 3 := by
  refine ⟨?_, by decide⟩
  simpa using colorReversalNumber_completeGraph_le (V := Fin 5) (by decide)

end ConcreteBenchmarks

end Papers.arxiv_2510_00149
