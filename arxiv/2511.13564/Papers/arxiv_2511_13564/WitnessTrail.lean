module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Alternating Trail Flipping and Witness Trail Existence

Trail reversal, polarity duality, degree equations under `flipTrail`, witness trail existence
between realizations of $D_0$ and $D_0 + 1^{+p}_{+q}$, and `[Nontrivial]` witnesses on `Fin 4`.

## Main declarations

* `Papers.arxiv_2511_13564.IsAltTrail.reverse`, `IsWitnessTrail.reverse`: trail reversal API.
* `Papers.arxiv_2511_13564.IsAltTrail.flipTrail`,
  `Papers.arxiv_2511_13564.ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail`,
  `Papers.arxiv_2511_13564.flipTrail_mem_realizations_of_isWitnessTrail`:
  polarity duality and degree equations under `flipTrail`.
* `Papers.arxiv_2511_13564.exists_symmDiff_isWitnessTrail_of_realizations`,
  `Papers.arxiv_2511_13564.exists_isWitnessTrail_of_realizations`: witness trail existence.
* `Papers.arxiv_2511_13564.realizations_fin4_two_eq`, `partialPP_fin4_two_eq`,
  `isWitnessTrail_fin4_witness`, `isPreWitnessTrail_fin4_witness`: `Fin 4` witnesses.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Trail flipping (`\label{df:spec-trails}`, lines 300–304, 339–344): `IsAltTrail.flipTrail`,
  `flipTrail_mem_realizations_of_isWitnessTrail`.
* Proposition 2.2 (`\label{pr:find_trail}`, lines 309–327):
  `exists_symmDiff_isWitnessTrail_of_realizations`, `exists_isWitnessTrail_of_realizations`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Trail reversal, polarity duality, and degree equations -/

section TrailFlipping

private lemma zip_tail_reverse {V : Type*} (vs : List V) :
    vs.reverse.zip vs.reverse.tail = ((vs.zip vs.tail).map Prod.swap).reverse := by
  have h1 : (vs.reverse.zip vs.reverse.tail).length = vs.length - 1 := by simp [List.length_zip]
  have h2 : (vs.zip vs.tail).length = vs.length - 1 := by simp [List.length_zip]
  refine List.ext_getElem (by simp [List.length_zip]) fun k hk1 _ ↦ ?_
  simp only [List.getElem_zip, List.getElem_tail, List.getElem_reverse, List.length_map,
    h2, List.getElem_map]
  ext <;> simp only [Prod.fst_swap, Prod.snd_swap] <;> congr 1 <;> omega

/-- Reversing an alternating trail preserves `startsWithEdge` iff `vs.length - 1` is odd. -/
theorem IsAltTrail.reverse {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) :
    IsAltTrail G (if (vs.length - 1) % 2 = 1 then b else !b) vs.reverse := by
  rw [isAltTrail_iff]; refine ⟨by simpa using h.length_ge, fun k p hk ↦ ?_, ?_⟩
  · rw [zip_tail_reverse] at hk
    have hlen_zip : (vs.zip vs.tail).length = vs.length - 1 := by simp [List.length_zip]
    have hlen_rev : (((vs.zip vs.tail).map Prod.swap).reverse).length = vs.length - 1 := by simp
    have hk_lt : k < vs.length - 1 := by
      by_contra hk_ge; rw [List.getElem?_eq_none (by rw [hlen_rev]; omega)] at hk; cases hk
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hk
    have hp : Prod.swap ((vs.zip vs.tail)[vs.length - 1 - 1 - k]'(by omega)) = p := by
      simpa [List.getElem_reverse, List.getElem_map, hlen_zip] using hk
    have hstep := h.step (List.getElem?_eq_getElem (by omega : vs.length - 1 - 1 - k < _))
    rw [← hp]; refine ⟨hstep.1.symm, ?_⟩; rw [Prod.fst_swap, Prod.snd_swap, G.adj_comm, hstep.2]
    split_ifs with hodd
    · rw [show (vs.length - 1 - 1 - k) % 2 = k % 2 by omega]
    · by_cases hk0 : k % 2 = 0
      · cases b <;> simp [hk0, show (vs.length - 1 - 1 - k) % 2 = 1 by omega]
      · cases b <;> simp [beq_false_of_ne hk0, show (vs.length - 1 - 1 - k) % 2 = 0 by omega]
  · rw [zip_tail_reverse, List.map_reverse, List.nodup_reverse, List.map_map,
      show ((fun p : V × V ↦ s(p.1, p.2)) ∘ Prod.swap) = fun p ↦ s(p.1, p.2) from
        funext fun _ ↦ Sym2.eq_swap]
    exact h.nodup_edges

/-- Reversing an alternating trail of odd step-length preserves `startsWithEdge`. -/
theorem IsAltTrail.reverse_of_odd {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) (hodd : Odd (vs.length - 1)) : IsAltTrail G b vs.reverse := by
  simpa [Nat.odd_iff.mp hodd] using h.reverse

/-- Reversing an edge-deficient trail between `p` and `q` gives one between `q` and `p`. -/
theorem IsEdgeDeficientTrail.reverse {V : Type*} {G : SimpleGraph V} {p q : V} {vs : List V}
    (h : IsEdgeDeficientTrail G p q vs) : IsEdgeDeficientTrail G q p vs.reverse := by
  rw [isEdgeDeficientTrail_iff] at h ⊢; rcases h with ⟨halt, hhead, hlast, hodd⟩
  exact ⟨halt.reverse_of_odd hodd, by simpa [List.head?_reverse] using hlast,
    by simpa [List.getLast?_reverse] using hhead, by simpa using hodd⟩

/-- Reversing an edge-abundant trail between `p` and `q` gives one between `q` and `p`. -/
theorem IsEdgeAbundantTrail.reverse {V : Type*} {G : SimpleGraph V} {p q : V} {vs : List V}
    (h : IsEdgeAbundantTrail G p q vs) : IsEdgeAbundantTrail G q p vs.reverse := by
  rw [isEdgeAbundantTrail_iff] at h ⊢; rcases h with ⟨halt, hhead, hlast, hodd⟩
  exact ⟨halt.reverse_of_odd hodd, by simpa [List.head?_reverse] using hlast,
    by simpa [List.getLast?_reverse] using hhead, by simpa using hodd⟩

/-- Reversing a `k`-witness trail between `p` and `q` gives one between `q` and `p`. -/
theorem IsWitnessTrail.reverse {V : Type*} {G : SimpleGraph V} {k : ℕ} {p q : V} {vs : List V}
    (h : IsWitnessTrail G k p q vs) : IsWitnessTrail G k q p vs.reverse := by
  rw [isWitnessTrail_iff_isEdgeAbundantTrail] at h ⊢; exact ⟨h.1.reverse, by simpa using h.2⟩

/-- Reversing a pre-witness trail between `p` and `q` gives one between `q` and `p`. -/
theorem IsPreWitnessTrail.reverse {V : Type*} {G : SimpleGraph V} {p q : V} {vs : List V}
    (h : IsPreWitnessTrail G p q vs) : IsPreWitnessTrail G q p vs.reverse := by
  rw [isPreWitnessTrail_iff_isEdgeDeficientTrail] at h ⊢; exact ⟨h.1.reverse, by simpa using h.2⟩

/-- Reversing a trail list preserves its edge set. -/
@[simp] theorem trailEdgeSet_reverse {V : Type*} (vs : List V) :
    trailEdgeSet vs.reverse = trailEdgeSet vs := by
  ext e; simp only [mem_trailEdgeSet, zip_tail_reverse, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, he⟩ ↦ ⟨q, hq, Sym2.eq_swap.trans he⟩,
    fun ⟨q, hq, he⟩ ↦ ⟨Prod.swap q, ⟨q, hq, rfl⟩, Sym2.eq_swap.trans he⟩⟩

/-- Flipping along `vs.reverse` equals flipping along `vs`. -/
@[simp, grind =] theorem flipTrail_reverse {V : Type*} (G : SimpleGraph V) (vs : List V) :
    flipTrail G vs.reverse = flipTrail G vs := by ext u v; simp

/-- Complementing the ambient graph negates the starting polarity of an alternating trail. -/
theorem isAltTrail_compl_iff {V : Type*} (G : SimpleGraph V) (b : Bool) (vs : List V) :
    IsAltTrail Gᶜ b vs ↔ IsAltTrail G (!b) vs := by
  simp only [isAltTrail_iff, compl_adj]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun k p ↦ imp_congr_right
    fun _ ↦ and_congr_right fun hne ↦ ?_
  rw [and_iff_right hne]; cases b <;> by_cases hk : k % 2 = 0 <;> simp [hk, beq_false_of_ne]

/-- Flipping along an alternating trail reverses its starting edge/non-edge polarity. -/
theorem IsAltTrail.flipTrail {V : Type*} {G : SimpleGraph V} {b : Bool} {vs : List V}
    (h : IsAltTrail G b vs) : IsAltTrail (flipTrail G vs) (!b) vs := by
  rw [isAltTrail_iff]; refine ⟨h.length_ge, fun k p hk ↦ ?_, h.nodup_edges⟩
  have hstep := h.step hk; have hmem := mem_trailEdgeSet.mpr ⟨p, List.mem_of_getElem? hk, rfl⟩
  refine ⟨hstep.1, ?_⟩; rw [flipTrail_adj_of_mem G hstep.1 hmem, hstep.2]; cases b <;> simp

/-- Flipping along an edge-deficient trail produces an edge-abundant trail in the flipped graph. -/
theorem IsEdgeDeficientTrail.flipTrail {V : Type*} {G : SimpleGraph V} {p q : V} {vs : List V}
    (h : IsEdgeDeficientTrail G p q vs) :
    IsEdgeAbundantTrail (Papers.arxiv_2511_13564.flipTrail G vs) p q vs := by
  rw [isEdgeDeficientTrail_iff] at h
  exact (isEdgeAbundantTrail_iff _ _ _ _).mpr ⟨h.1.flipTrail, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Flipping along an edge-abundant trail produces an edge-deficient trail in the flipped graph. -/
theorem IsEdgeAbundantTrail.flipTrail {V : Type*} {G : SimpleGraph V} {p q : V} {vs : List V}
    (h : IsEdgeAbundantTrail G p q vs) :
    IsEdgeDeficientTrail (Papers.arxiv_2511_13564.flipTrail G vs) p q vs := by
  rw [isEdgeAbundantTrail_iff] at h
  exact (isEdgeDeficientTrail_iff _ _ _ _).mpr ⟨h.1.flipTrail, h.2.1, h.2.2.1, h.2.2.2⟩

private lemma mem_trailEdgeSet_iff_fin {V : Type*} {vs : List V} (hlen : 2 ≤ vs.length)
    (e : Sym2 V) : e ∈ trailEdgeSet vs ↔
      ∃ j : Fin (vs.length - 1), s(vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) = e := by
  have hzip_len : (vs.zip vs.tail).length = vs.length - 1 := by simp [List.length_zip]
  rw [mem_trailEdgeSet]; refine ⟨fun ⟨pr, hpr, h⟩ ↦ ?_, fun ⟨j, h⟩ ↦ ?_⟩
  · subst h; obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hpr
    simp only [List.getElem_zip, List.getElem_tail, Prod.ext_iff] at hidx_eq
    exact ⟨⟨idx, by omega⟩, by simp [hidx_eq.1, hidx_eq.2]⟩
  · subst h; refine ⟨(vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)), ?_, rfl⟩
    rw [show (vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) = (vs.zip vs.tail)[j.1]'(by omega) by
      simp [List.getElem_zip]]
    exact List.getElem_mem _

private def trailPartSet {V : Type*} [DecidableEq V] (vs : List V) (hlen : 2 ≤ vs.length)
    (v : V) (par : ℕ) : Finset V :=
  (Finset.univ.filter fun j : Fin (vs.length - 1) ↦
    (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = par).image
    (fun j ↦ if vs[j.1]'(by omega) = v then vs[j.1 + 1]'(by omega) else vs[j.1]'(by omega))

private lemma card_trailPartSet {V : Type*} [DecidableEq V] {vs : List V} (hlen : 2 ≤ vs.length)
    (hnodup : ((vs.zip vs.tail).map (fun e ↦ s(e.1, e.2))).Nodup) (v : V) (par : ℕ) :
    (trailPartSet vs hlen v par).card = (Finset.univ.filter fun j : Fin (vs.length - 1) ↦
      (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = par).card := by
  have hlen_map : ((vs.zip vs.tail).map (fun e : V × V ↦ s(e.1, e.2))).length = vs.length - 1 := by
    simp [List.length_zip]
  refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
  have hsym : ∀ j : Fin (vs.length - 1), vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v →
      s(v, if vs[j.1]'(by omega) = v then vs[j.1 + 1]'(by omega) else vs[j.1]'(by omega)) =
        s(vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) := fun j hj ↦ by
    split_ifs with hv <;> [rw [hv]; rw [hj.resolve_left hv, Sym2.eq_swap]]
  have hs_eq : s(vs[j₁.1]'(by omega), vs[j₁.1 + 1]'(by omega)) =
      s(vs[j₂.1]'(by omega), vs[j₂.1 + 1]'(by omega)) := by
    rw [← hsym j₁ hj₁.1, ← hsym j₂ hj₂.1, heq]
  have hinj := hnodup.getElem_inj_iff (hi := (by omega : j₁.1 < _)) (hj := (by omega : j₂.1 < _))
  exact Fin.ext (hinj.mp (by simpa [List.getElem_map, List.getElem_zip] using hs_eq))

private lemma mem_trailPartSet_iff {V : Type*} [DecidableEq V] {vs : List V} (hlen : 2 ≤ vs.length)
    (hstep_ne : ∀ j : ℕ, (hj : j < vs.length - 1) → vs[j]'(by omega) ≠ vs[j + 1]'(by omega))
    (v : V) (par : ℕ) (z : V) :
    z ∈ trailPartSet vs hlen v par ↔ z ≠ v ∧ ∃ j : Fin (vs.length - 1), j.1 % 2 = par ∧
      s(vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) = s(v, z) := by
  simp only [trailPartSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, ⟨hj_inc, hj_par⟩, h⟩ ↦ ?_, fun ⟨hzv, j, hj_par, hs⟩ ↦ ?_⟩
  · subst h; split_ifs with hv
    · exact ⟨hv ▸ (hstep_ne j.1 j.2).symm, j, hj_par, by rw [hv]⟩
    · exact ⟨hv, j, hj_par, by rw [hj_inc.resolve_left hv, Sym2.eq_swap]⟩
  · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨j, ⟨Or.inl h1, hj_par⟩, by simp [h1, h2]⟩
    · exact ⟨j, ⟨Or.inr h2, hj_par⟩, by simp [h1, hzv]⟩

private lemma isEdgeAbundant_ncard_rem_add {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {vs : List V} (h : IsAltTrail G true vs) (v : V) :
    ((flipTrail G vs).neighborSet v).ncard + (trailPartSet vs h.length_ge v 0).card =
      (G.neighborSet v).ncard + (trailPartSet vs h.length_ge v 1).card := by
  have hlen := h.length_ge
  have hstep : ∀ j : Fin (vs.length - 1), vs[j.1]'(by omega) ≠ vs[j.1 + 1]'(by omega) ∧
      (G.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) ↔ j.1 % 2 = 0) := fun j ↦ by
    simpa using h.step (p := (vs[j.1]'(by omega), vs[j.1 + 1]'(by omega))) (by
      rw [List.getElem?_eq_getElem (by simp [List.length_zip])]; simp [List.getElem_zip])
  have hstep_ne : ∀ j : ℕ, (hj : j < vs.length - 1) → vs[j]'(by omega) ≠ vs[j + 1]'(by omega) :=
    fun j hj ↦ (hstep ⟨j, hj⟩).1
  set E₀ := trailPartSet vs hlen v 0; set E₁ := trailPartSet vs hlen v 1
  have hsub : (E₀ : Set V) ⊆ G.neighborSet v := fun w hw ↦ by
    obtain ⟨_, j, hj0, hs⟩ := (mem_trailPartSet_iff hlen hstep_ne v 0 w).mp hw
    have hadj := (hstep j).2.mpr hj0
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h1 ▸ h2 ▸ hadj; exact (h1 ▸ h2 ▸ hadj).symm]
  have hdisj : Disjoint (E₁ : Set V) (G.neighborSet v) := Set.disjoint_left.mpr fun w hw hGw ↦ by
    obtain ⟨_, j, hj1, hs⟩ := (mem_trailPartSet_iff hlen hstep_ne v 1 w).mp hw
    have hnadj : ¬ G.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) := by rw [(hstep j).2]; omega
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact hnadj (h1.symm ▸ h2.symm ▸ hGw); exact hnadj (h1.symm ▸ h2.symm ▸ hGw.symm)]
  have hset_eq : (flipTrail G vs).neighborSet v = (G.neighborSet v \ E₀) ∪ E₁ := by
    ext w; simp only [mem_neighborSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, flipTrail_adj]
    by_cases hvw : v = w
    · subst hvw
      simp [show v ∉ E₀ from fun hv ↦ ((mem_trailPartSet_iff hlen hstep_ne v 0 v).mp hv).1 rfl,
        show v ∉ E₁ from fun hv ↦ ((mem_trailPartSet_iff hlen hstep_ne v 1 v).mp hv).1 rfl]
    · by_cases hmem : s(v, w) ∈ trailEdgeSet vs
      · obtain ⟨j, hj_eq⟩ := (mem_trailEdgeSet_iff_fin hlen s(v, w)).mp hmem
        by_cases hpar : j.1 % 2 = 0
        · have hw0 : w ∈ E₀ :=
            (mem_trailPartSet_iff hlen hstep_ne v 0 w).mpr ⟨Ne.symm hvw, j, hpar, hj_eq⟩
          have hGvw : G.Adj v w := hsub (Finset.mem_coe.mpr hw0)
          simp [hvw, hmem, hGvw, hw0,
            show w ∉ E₁ from fun h' ↦ Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr h') hGvw]
        · have hw1 : w ∈ E₁ :=
            (mem_trailPartSet_iff hlen hstep_ne v 1 w).mpr ⟨Ne.symm hvw, j, by omega, hj_eq⟩
          have hnG : ¬ G.Adj v w := Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr hw1)
          simp [hvw, hmem, hnG, hw1]
      · simp [hvw, hmem,
          show w ∉ E₀ from fun hw0 ↦ hmem (let ⟨_, j, _, hs⟩ :=
            (mem_trailPartSet_iff hlen hstep_ne v 0 w).mp hw0
            (mem_trailEdgeSet_iff_fin hlen _).mpr ⟨j, hs⟩),
          show w ∉ E₁ from fun hw1 ↦ hmem (let ⟨_, j, _, hs⟩ :=
            (mem_trailPartSet_iff hlen hstep_ne v 1 w).mp hw1
            (mem_trailEdgeSet_iff_fin hlen _).mpr ⟨j, hs⟩)]
  have hncard_u : ((flipTrail G vs).neighborSet v).ncard =
      (G.neighborSet v \ (E₀ : Set V)).ncard + (E₁ : Set V).ncard := by
    rw [hset_eq]; exact Set.ncard_union_eq (hdisj.symm.mono_left Set.sdiff_subset)
      (Set.toFinite _) (Set.toFinite _)
  have hncard_d := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hncard_u hncard_d; omega

private lemma trail_idx_card_sub {V : Type*} [DecidableEq V] {p q : V} {vs : List V}
    (hlen : 2 ≤ vs.length) (hhead_opt : vs.head? = some p) (hlast_opt : vs.getLast? = some q)
    (hstep_ne : ∀ j : ℕ, (hj : j < vs.length - 1) → vs[j]'(by omega) ≠ vs[j + 1]'(by omega))
    (v : V) :
    ((Finset.univ.filter fun j : Fin (vs.length - 1) ↦
      (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 0).card : ℤ) -
    ((Finset.univ.filter fun j : Fin (vs.length - 1) ↦
      (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 1).card : ℤ) =
      (if v = p then 1 else 0) -
        (if v = q then (if (vs.length - 1) % 2 = 0 then 1 else -1) else 0) := by
  have hhead : vs[0]? = some p := by
    rcases List.head?_eq_some_iff.mp hhead_opt with ⟨t, hvs⟩; simp [hvs]
  have hlast : vs[vs.length - 1]? = some q := List.getLast?_eq_getElem? ▸ hlast_opt
  let a : ℕ → ℤ := fun t ↦ if vs[t]? = some v then (if t % 2 = 0 then 1 else -1) else 0
  have ha0 : a 0 = if v = p then (1 : ℤ) else 0 := by
    simp only [a, hhead, Option.some.injEq, Nat.zero_mod, ↓reduceIte]
    by_cases hvp : v = p <;> [subst hvp; skip] <;> simp [*, Ne.symm]
  have ham : a (vs.length - 1) =
      if v = q then (if (vs.length - 1) % 2 = 0 then (1 : ℤ) else -1) else 0 := by
    simp only [a, hlast, Option.some.injEq]
    by_cases hvq : v = q <;> [subst hvq; skip] <;> simp [*, Ne.symm]
  let b : Fin (vs.length - 1) → ℤ := fun j ↦
    (if (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 0 then (1 : ℤ) else 0) -
    (if (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 1 then (1 : ℤ) else 0)
  have hstep_fin : ∀ j : Fin (vs.length - 1), a j.1 - a (j.1 + 1) = b j := fun j ↦ by
    have hne := hstep_ne j.1 j.2
    simp only [a, b, List.getElem?_eq_getElem (by omega : j.1 < vs.length),
      List.getElem?_eq_getElem (by omega : j.1 + 1 < vs.length), Option.some.injEq]
    by_cases hv1 : vs[j.1]'(by omega) = v <;> by_cases hv2 : vs[j.1 + 1]'(by omega) = v
    · exact False.elim (hne (hv1.trans hv2.symm))
    · by_cases hpar : j.1 % 2 = 0 <;> [simp [hv1, hv2, hpar];
        simp [hv1, hv2, show j.1 % 2 = 1 by omega]]
    · by_cases hpar : j.1 % 2 = 0 <;> [simp [hv1, hv2, hpar, show (j.1 + 1) % 2 ≠ 0 by omega];
        simp [hv1, hv2, show j.1 % 2 = 1 by omega, show (j.1 + 1) % 2 = 0 by omega]]
    · simp [hv1, hv2]
  have hsum_fin : ∑ j : Fin (vs.length - 1), b j =
      ((Finset.univ.filter fun j : Fin (vs.length - 1) ↦
        (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 0).card : ℤ) -
      ((Finset.univ.filter fun j : Fin (vs.length - 1) ↦
        (vs[j.1]'(by omega) = v ∨ vs[j.1 + 1]'(by omega) = v) ∧ j.1 % 2 = 1).card : ℤ) := by
    simp only [b, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [← hsum_fin, ← Finset.sum_congr rfl (fun j _ ↦ hstep_fin j),
    Fin.sum_univ_eq_sum_range (fun j ↦ a j - a (j + 1)),
    Finset.sum_range_sub' a (vs.length - 1), ha0, ham]

/-- Degree-depression identity for flipping along an edge-abundant trail. -/
theorem ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail_add {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {p q : V} {vs : List V} (h : IsEdgeAbundantTrail G p q vs)
    (v : V) : ((flipTrail G vs).neighborSet v).ncard +
      (if v = p then 1 else 0) + (if v = q then 1 else 0) = (G.neighborSet v).ncard := by
  rw [isEdgeAbundantTrail_iff] at h; rcases h with ⟨halt, hhead, hlast, hodd⟩
  have h1 := isEdgeAbundant_ncard_rem_add halt v; have hlen := halt.length_ge
  have hstep_ne : ∀ j : ℕ, (hj : j < vs.length - 1) → vs[j]'(by omega) ≠ vs[j + 1]'(by omega) :=
    fun j hj ↦ (halt.step (p := (vs[j]'(by omega), vs[j + 1]'(by omega))) (by
      rw [List.getElem?_eq_getElem (by simp [List.length_zip]; omega)]; simp [List.getElem_zip])).1
  have h2 := trail_idx_card_sub hlen hhead hlast hstep_ne v
  rw [← card_trailPartSet hlen halt.nodup_edges v 0,
    ← card_trailPartSet hlen halt.nodup_edges v 1] at h2
  have hm_odd := Nat.odd_iff.mp hodd; have hnot0 : ¬ (vs.length - 1) % 2 = 0 := by omega
  simp only [hnot0, ↓reduceIte] at h2; split_ifs at h2 ⊢ <;> omega

/-- Flipping along an edge-abundant trail reduces degree at `p` and `q` by `1` each. -/
theorem ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {p q : V} {vs : List V} (h : IsEdgeAbundantTrail G p q vs) (v : V) :
    ((flipTrail G vs).neighborSet v).ncard =
      (G.neighborSet v).ncard - (if v = p then 1 else 0) - (if v = q then 1 else 0) := by
  have := ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail_add h v; omega

/-- Degree-depression identity for flipping along a `k`-witness trail. -/
theorem ncard_neighborSet_flipTrail_of_isWitnessTrail_add {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {p q : V} {vs : List V} (h : IsWitnessTrail G k p q vs) (v : V) :
    ((flipTrail G vs).neighborSet v).ncard + (if v = p then 1 else 0) + (if v = q then 1 else 0) =
      (G.neighborSet v).ncard :=
  ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail_add
    ((isWitnessTrail_iff_isEdgeAbundantTrail G k p q vs).mp h).1 v

/-- Flipping along a witness trail reduces degree at `p` and `q` by `1` each. -/
theorem ncard_neighborSet_flipTrail_of_isWitnessTrail {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {p q : V} {vs : List V} (h : IsWitnessTrail G k p q vs) (v : V) :
    ((flipTrail G vs).neighborSet v).ncard =
      (G.neighborSet v).ncard - (if v = p then 1 else 0) - (if v = q then 1 else 0) :=
  ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail
    ((isWitnessTrail_iff_isEdgeAbundantTrail G k p q vs).mp h).1 v

/-- Flipping along an edge-abundant trail in `realizations D` realizes `depressSeq D p q`. -/
theorem flipTrail_mem_realizations_depressSeq_of_isEdgeAbundantTrail {n : ℕ} {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {p q : Fin n} {vs : List (Fin n)} (hG : G ∈ realizations D)
    (hvs : IsEdgeAbundantTrail G p q vs) : flipTrail G vs ∈ realizations (depressSeq D p q) := by
  rw [mem_realizations_iff] at hG ⊢; intro v
  rw [ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail hvs v, hG v, depressSeq_apply]

/-- Flipping along an edge-abundant trail in `realizations (perturbSeq D p q)` realizes `D`. -/
theorem flipTrail_mem_realizations_of_isEdgeAbundantTrail {n : ℕ} {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {p q : Fin n} {vs : List (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q)) (hvs : IsEdgeAbundantTrail G p q vs) :
    flipTrail G vs ∈ realizations D := by
  simpa using flipTrail_mem_realizations_depressSeq_of_isEdgeAbundantTrail hG hvs

/-- Flipping along a witness trail in `realizations D` realizes `depressSeq D p q`. -/
theorem flipTrail_mem_realizations_depressSeq {n k : ℕ} {D : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    {p q : Fin n} {vs : List (Fin n)} (hG : G ∈ realizations D) (hvs : IsWitnessTrail G k p q vs) :
    flipTrail G vs ∈ realizations (depressSeq D p q) :=
  flipTrail_mem_realizations_depressSeq_of_isEdgeAbundantTrail hG
    ((isWitnessTrail_iff_isEdgeAbundantTrail G k p q vs).mp hvs).1

/-- Flipping along a witness trail in `realizations (perturbSeq D p q)` realizes `D`. -/
theorem flipTrail_mem_realizations_of_isWitnessTrail {n k : ℕ} {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {p q : Fin n} {vs : List (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q)) (hvs : IsWitnessTrail G k p q vs) :
    flipTrail G vs ∈ realizations D :=
  flipTrail_mem_realizations_of_isEdgeAbundantTrail hG
    ((isWitnessTrail_iff_isEdgeAbundantTrail G k p q vs).mp hvs).1

/-- Flipping along an edge-deficient trail increases degree at `p` and `q` by `1` each. -/
theorem ncard_neighborSet_flipTrail_of_isEdgeDeficientTrail {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {p q : V} {vs : List V} (h : IsEdgeDeficientTrail G p q vs) (v : V) :
    ((flipTrail G vs).neighborSet v).ncard =
      (G.neighborSet v).ncard + (if v = p then 1 else 0) + (if v = q then 1 else 0) :=
  (flipTrail_flipTrail G vs ▸
    ncard_neighborSet_flipTrail_of_isEdgeAbundantTrail_add h.flipTrail v).symm

/-- Flipping along an edge-deficient trail in `realizations D` realizes `perturbSeq D p q`. -/
theorem flipTrail_mem_realizations_perturbSeq_of_isEdgeDeficientTrail {n : ℕ} {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {p q : Fin n} {vs : List (Fin n)} (hG : G ∈ realizations D)
    (hvs : IsEdgeDeficientTrail G p q vs) : flipTrail G vs ∈ realizations (perturbSeq D p q) := by
  rw [mem_realizations_iff] at hG ⊢; intro v
  rw [ncard_neighborSet_flipTrail_of_isEdgeDeficientTrail hvs v, hG v, perturbSeq_apply]

/-- Flipping along a pre-witness trail in `realizations D` realizes `perturbSeq D p q`. -/
theorem flipTrail_mem_realizations_perturbSeq_of_isPreWitnessTrail {n : ℕ} {D : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {p q : Fin n} {vs : List (Fin n)} (hG : G ∈ realizations D)
    (hvs : IsPreWitnessTrail G p q vs) : flipTrail G vs ∈ realizations (perturbSeq D p q) :=
  flipTrail_mem_realizations_perturbSeq_of_isEdgeDeficientTrail hG
    ((isPreWitnessTrail_iff_isEdgeDeficientTrail G p q vs).mp hvs).1

end TrailFlipping

/-! ### Witness trail existence between $D_0$ and $D_0 + 1^{+p}_{+q}$ -/

section FindTrail

private lemma zip_tail_append_singleton {V : Type*} :
    ∀ {vs : List V} {w : V}, vs.getLast? = some w → ∀ z : V,
      (vs ++ [z]).zip (vs ++ [z]).tail = (vs.zip vs.tail) ++ [(w, z)]
  | [], _, hw, _ => by simp at hw
  | [_], w, hw, _ => by simp only [List.getLast?_singleton, Option.some.injEq] at hw; subst hw; rfl
  | _ :: b :: rest, w, hw, z => by
    simpa using zip_tail_append_singleton (by simpa using hw : (b :: rest).getLast? = some w) z

private lemma exists_max_length_of_le {α : Type*} {P : List α → Prop} {B : ℕ}
    (hbound : ∀ l, P l → l.length ≤ B) :
    ∀ k ≤ B, (∃ l, P l ∧ k ≤ l.length) → ∃ l, P l ∧ ∀ l', P l' → l'.length ≤ l.length := by
  intro k hk ⟨l₀, hl₀, hk₀⟩
  induction hk_sub : B - k generalizing k l₀ with
  | zero => exact ⟨l₀, hl₀, fun l' hl' ↦ (hbound l' hl').trans (by omega)⟩
  | succ _ ih =>
    by_cases hex : ∃ l', P l' ∧ k + 1 ≤ l'.length
    · rcases hex with ⟨l₁, hl₁, hk₁⟩; exact ih (k + 1) (by omega) l₁ hl₁ hk₁ (by omega)
    · push Not at hex
      exact ⟨l₀, hl₀, fun l' hl' ↦ Nat.le_trans (Nat.le_of_lt_succ (hex l' hl')) hk₀⟩

/-- Given realizations `H₀` of `D₀` and `H₁` of `perturbSeq D₀ p q` on `Fin n`, there exists an
`(n * n)`-witness trail between `p` and `q` in `H₁` alternating between `E(H₁) \ E(H₀)` and
`E(H₀) \ E(H₁)`. -/
theorem exists_symmDiff_isWitnessTrail_of_realizations {n : ℕ} {D₀ : Fin n → ℕ} {p q : Fin n}
    {H₀ H₁ : SimpleGraph (Fin n)} (hH₀ : H₀ ∈ realizations D₀)
    (hH₁ : H₁ ∈ realizations (perturbSeq D₀ p q)) :
    ∃ vs : List (Fin n), IsWitnessTrail H₁ (n * n) p q vs ∧
      ∀ (k : ℕ) (e : Fin n × Fin n), (vs.zip vs.tail)[k]? = some e →
        if k % 2 = 0 then H₁.Adj e.1 e.2 ∧ ¬ H₀.Adj e.1 e.2
        else H₀.Adj e.1 e.2 ∧ ¬ H₁.Adj e.1 e.2 := by
  classical
  rw [mem_realizations_iff] at hH₀ hH₁
  let N₀ : Fin n → Finset (Fin n) := fun v ↦ Finset.univ.filter (H₀.Adj v ·)
  let N₁ : Fin n → Finset (Fin n) := fun v ↦ Finset.univ.filter (H₁.Adj v ·)
  have hcard₀ : ∀ v, (N₀ v).card = D₀ v := fun v ↦ by
    rw [← Set.ncard_coe_finset, show (N₀ v : Set _) = H₀.neighborSet v by ext; simp [N₀], hH₀ v]
  have hcard₁ : ∀ v, (N₁ v).card =
      D₀ v + (if v = p then 1 else 0) + (if v = q then 1 else 0) := fun v ↦ by
    rw [← Set.ncard_coe_finset, show (N₁ v : Set _) = H₁.neighborSet v by ext; simp [N₁], hH₁ v,
      perturbSeq_apply]
  have hsdiff_eq : ∀ v, (N₁ v \ N₀ v).card =
      (N₀ v \ N₁ v).card + (if v = p then 1 else 0) + (if v = q then 1 else 0) := fun v ↦ by
    have h0 := Finset.card_inter_add_card_sdiff (N₀ v) (N₁ v)
    have h1 := Finset.card_inter_add_card_sdiff (N₁ v) (N₀ v)
    rw [Finset.inter_comm (N₁ v) (N₀ v)] at h1; rw [hcard₀ v] at h0; rw [hcard₁ v] at h1; omega
  let IsBRTrail : List (Fin n) → Prop := fun vs ↦ 2 ≤ vs.length ∧ vs.head? = some p ∧
    (∀ (k : ℕ) (e : Fin n × Fin n), (vs.zip vs.tail)[k]? = some e →
      if k % 2 = 0 then H₁.Adj e.1 e.2 ∧ ¬ H₀.Adj e.1 e.2
      else H₀.Adj e.1 e.2 ∧ ¬ H₁.Adj e.1 e.2) ∧
    ((vs.zip vs.tail).map (fun e ↦ s(e.1, e.2))).Nodup
  have hbound : ∀ vs, IsBRTrail vs → vs.length ≤ n * n + 1 := fun vs hvs ↦ by
    have hle := (hvs.2.2.2.of_map _).length_le_card
    simp only [List.length_zip, List.length_tail, Fintype.card_prod, Fintype.card_fin] at hle
    have hge := hvs.1; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp
    (show 0 < (N₁ p \ N₀ p).card by have := hsdiff_eq p; simp at this; omega)
  have hu₀_mem : H₁.Adj p u₀ ∧ ¬ H₀.Adj p u₀ := by
    simpa [N₀, N₁, Finset.mem_sdiff, Finset.mem_filter] using hu₀
  have hinit : IsBRTrail [p, u₀] := ⟨by simp, rfl, fun k e hk ↦ by
    rcases k with _ | k
    · obtain rfl : (p, u₀) = e := Option.some.inj hk; simpa using hu₀_mem
    · simp at hk, by simp⟩
  obtain ⟨vs, ⟨hlen, hhead, hstep, hnodup⟩, hmax⟩ :=
    exists_max_length_of_le hbound 2 (hbound [p, u₀] hinit) ⟨[p, u₀], hinit, le_rfl⟩
  set m : ℕ := vs.length - 1
  have hzip_len : (vs.zip vs.tail).length = m := by simp [List.length_zip, m]
  have hstep_fin : ∀ j : Fin m, if j.1 % 2 = 0 then
      H₁.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) ∧
        ¬ H₀.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega))
    else H₀.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) ∧
        ¬ H₁.Adj (vs[j.1]'(by omega)) (vs[j.1 + 1]'(by omega)) := fun j ↦
    hstep j.1 (vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) (by
      rw [List.getElem?_eq_getElem (by omega)]; simp [List.getElem_zip])
  have hstep_ne : ∀ j : ℕ, (hj : j < vs.length - 1) → vs[j]'(by omega) ≠ vs[j + 1]'(by omega) :=
    fun j hj ↦ by have hs := hstep_fin ⟨j, hj⟩; split_ifs at hs <;> exact hs.1.ne
  set w : Fin n := vs[m]'(by omega)
  have hlast_w : vs.getLast? = some w :=
    List.getLast?_eq_getElem?.trans (List.getElem?_eq_getElem (by omega))
  have hB_sub : trailPartSet vs hlen w 0 ⊆ N₁ w \ N₀ w := fun z hz ↦ by
    obtain ⟨_, j, hj0, hs_eq⟩ := (mem_trailPartSet_iff hlen hstep_ne w 0 z).mp hz
    have hs := hstep_fin j; simp only [hj0, ↓reduceIte] at hs
    simp only [N₀, N₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h1 ▸ h2 ▸ hs; exact ⟨(h1 ▸ h2 ▸ hs.1).symm, fun h0 ↦ (h1 ▸ h2 ▸ hs.2) h0.symm⟩]
  have hR_sub : trailPartSet vs hlen w 1 ⊆ N₀ w \ N₁ w := fun z hz ↦ by
    obtain ⟨_, j, hj1, hs_eq⟩ := (mem_trailPartSet_iff hlen hstep_ne w 1 z).mp hz
    have hs := hstep_fin j; simp only [show ¬ j.1 % 2 = 0 by omega, ↓reduceIte] at hs
    simp only [N₀, N₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h1 ▸ h2 ▸ hs; exact ⟨(h1 ▸ h2 ▸ hs.1).symm, fun h1' ↦ (h1 ▸ h2 ▸ hs.2) h1'.symm⟩]
  have hextend_contra : ∀ z : Fin n,
      (if m % 2 = 0 then H₁.Adj w z ∧ ¬ H₀.Adj w z else H₀.Adj w z ∧ ¬ H₁.Adj w z) →
      s(w, z) ∉ trailEdgeSet vs → False := fun z hz_adj hz_notMem ↦ by
    have hbr' : IsBRTrail (vs ++ [z]) := by
      refine ⟨by simp; omega, ?_, fun k e hk ↦ ?_, ?_⟩
      · rcases List.head?_eq_some_iff.mp hhead with ⟨tl, hvs_eq⟩; simp [hvs_eq]
      · rw [zip_tail_append_singleton hlast_w z] at hk
        by_cases hk_lt : k < m
        · rw [List.getElem?_append_left (by omega)] at hk; exact hstep k e hk
        · by_cases hk_eq : k = m
          · subst hk_eq; rw [List.getElem?_append_right (by omega)] at hk
            exact (Option.some.inj (by simpa [hzip_len] using hk)) ▸ hz_adj
          · rw [List.getElem?_eq_none (by simp [hzip_len]; omega)] at hk; cases hk
      · rw [zip_tail_append_singleton hlast_w z, List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        simp only [List.mem_singleton] at hy; subst hy; subst hxy
        rcases List.mem_map.mp hx with ⟨pr, hpr, hpr_eq⟩
        exact hz_notMem (mem_trailEdgeSet.mpr ⟨pr, hpr, hpr_eq⟩)
    have hle := hmax (vs ++ [z]) hbr'
    simp only [List.length_append, List.length_singleton] at hle; omega
  have htele_w := trail_idx_card_sub hlen hhead hlast_w hstep_ne w
  rw [← card_trailPartSet hlen hnodup w 0, ← card_trailPartSet hlen hnodup w 1] at htele_w
  have hB_le := Finset.card_le_card hB_sub; have hR_le := Finset.card_le_card hR_sub
  have hm_odd_mod : m % 2 = 1 := by
    by_contra hm_not_odd; have hm_even : m % 2 = 0 := by omega
    have hlt : (trailPartSet vs hlen w 0).card < (N₁ w \ N₀ w).card := by
      have hsdiff_w := hsdiff_eq w; have hmod0 : (vs.length - 1) % 2 = 0 := hm_even
      split_ifs at hsdiff_w htele_w <;> omega
    obtain ⟨z, hz_mem, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hz_adj : H₁.Adj w z ∧ ¬ H₀.Adj w z := by
      simpa [N₀, N₁, Finset.mem_sdiff, Finset.mem_filter] using hz_mem
    refine hextend_contra z (by simp [hm_even, hz_adj]) fun hmem ↦ ?_
    obtain ⟨j, hs_eq⟩ := (mem_trailEdgeSet_iff_fin hlen s(w, z)).mp hmem
    by_cases hpar : j.1 % 2 = 0
    · exact hz_not ((mem_trailPartSet_iff hlen hstep_ne w 0 z).mpr
        ⟨hz_adj.1.ne.symm, j, hpar, hs_eq⟩)
    · have hzR := hR_sub ((mem_trailPartSet_iff hlen hstep_ne w 1 z).mpr
        ⟨hz_adj.1.ne.symm, j, by omega, hs_eq⟩)
      simp only [N₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hzR
      exact hz_adj.2 hzR.1
  have hw_eq_q : w = q := by
    by_contra hw_ne_q; have hm_not_even : ¬ m % 2 = 0 := by omega
    have hlt : (trailPartSet vs hlen w 1).card < (N₀ w \ N₁ w).card := by
      have hsdiff_w := hsdiff_eq w; have hmod1 : (vs.length - 1) % 2 = 1 := hm_odd_mod
      split_ifs at hsdiff_w htele_w <;> omega
    obtain ⟨z, hz_mem, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hz_adj : H₀.Adj w z ∧ ¬ H₁.Adj w z := by
      simpa [N₀, N₁, Finset.mem_sdiff, Finset.mem_filter] using hz_mem
    refine hextend_contra z (by simp [hm_not_even, hz_adj]) fun hmem ↦ ?_
    obtain ⟨j, hs_eq⟩ := (mem_trailEdgeSet_iff_fin hlen s(w, z)).mp hmem
    by_cases hpar : j.1 % 2 = 0
    · have hzB := hB_sub ((mem_trailPartSet_iff hlen hstep_ne w 0 z).mpr
        ⟨hz_adj.1.ne.symm, j, hpar, hs_eq⟩)
      simp only [N₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hzB
      exact hz_adj.2 hzB.1
    · exact hz_not ((mem_trailPartSet_iff hlen hstep_ne w 1 z).mpr
        ⟨hz_adj.1.ne.symm, j, by omega, hs_eq⟩)
  have halt : IsAltTrail H₁ true vs := by
    rw [isAltTrail_iff]; refine ⟨hlen, fun k e hk ↦ ?_, hnodup⟩
    have hs := hstep k e hk; by_cases hk0 : k % 2 = 0 <;> simp only [hk0, ↓reduceIte] at hs
    · exact ⟨hs.1.ne, by simp [hk0, hs.1]⟩
    · exact ⟨hs.1.ne, by simp [beq_false_of_ne hk0, hs.2]⟩
  exact ⟨vs, (isWitnessTrail_iff H₁ (n * n) p q vs).mpr
    ⟨halt, hhead, hw_eq_q ▸ hlast_w, Nat.odd_iff.mpr hm_odd_mod,
      by have := hbound vs ⟨hlen, hhead, hstep, hnodup⟩; omega⟩, hstep⟩

/-- Existence of an `(n * n)`-witness trail between `p` and `q` in `H₁`. -/
theorem exists_isWitnessTrail_of_realizations {n : ℕ} {D₀ : Fin n → ℕ} {p q : Fin n}
    {H₀ H₁ : SimpleGraph (Fin n)} (hH₀ : H₀ ∈ realizations D₀)
    (hH₁ : H₁ ∈ realizations (perturbSeq D₀ p q)) :
    ∃ vs : List (Fin n), IsWitnessTrail H₁ (n * n) p q vs :=
  let ⟨vs, hvs, _⟩ := exists_symmDiff_isWitnessTrail_of_realizations hH₀ hH₁; ⟨vs, hvs⟩

/-- Existence of an edge-abundant trail between `p` and `q` in `H₁`. -/
theorem exists_isEdgeAbundantTrail_of_realizations {n : ℕ} {D₀ : Fin n → ℕ} {p q : Fin n}
    {H₀ H₁ : SimpleGraph (Fin n)} (hH₀ : H₀ ∈ realizations D₀)
    (hH₁ : H₁ ∈ realizations (perturbSeq D₀ p q)) :
    ∃ vs : List (Fin n), IsEdgeAbundantTrail H₁ p q vs :=
  let ⟨vs, hvs⟩ := exists_isWitnessTrail_of_realizations hH₀ hH₁
  ⟨vs, ((isWitnessTrail_iff_isEdgeAbundantTrail H₁ (n * n) p q vs).mp hvs).1⟩

end FindTrail

/-! ### Concrete `[Nontrivial]` witnesses on `Fin 4` -/

section Witnesses

private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (hr : ∀ v w, G.Adj v w ↔ r v w) (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter (r v)).card := by
  rw [show G.neighborSet v = ↑(Finset.univ.filter (r v)) by ext; simp [mem_neighborSet, hr],
    Set.ncard_coe_finset]

private def cycle4Of (a b c : Fin 4) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j : Fin 4 ↦ (i = 0 ∨ i = a) ∧ (j = b ∨ j = c)
private lemma cycle4Of_adj {a b c u v : Fin 4} :
    (cycle4Of a b c).Adj u v ↔ u ≠ v ∧ (((u = 0 ∨ u = a) ∧ (v = b ∨ v = c)) ∨
      ((v = 0 ∨ v = a) ∧ (u = b ∨ u = c))) := SimpleGraph.fromRel_adj _ u v
private lemma adj_of_not_adj_fin4 {G : SimpleGraph (Fin 4)}
    (hG : ∀ v, (G.neighborSet v).ncard = 2) {x y : Fin 4} (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (w : Fin 4) (hwx : w ≠ x) (hwy : w ≠ y) : G.Adj x w := by
  have hsub : G.neighborSet x ⊆ (({x, y} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := fun u hu ↦ by
    rw [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> [exact G.loopless.irrefl u hu; exact hn hu]
  rw [← mem_neighborSet, Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_coe_finset, hG x, Finset.card_compl, Finset.card_pair hxy, Fintype.card_fin])
    (Set.toFinite _)]; simp [hwx, hwy]
private lemma adj_cycle4_of_not_adj {G : SimpleGraph (Fin 4)}
    (hG : ∀ v, (G.neighborSet v).ncard = 2) {a b c : Fin 4} (h0a : a ≠ 0) (h0b : b ≠ 0)
    (h0c : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn0a : ¬ G.Adj 0 a) :
    G = cycle4Of a b c := by
  have hfin4 : ∀ w : Fin 4, w = 0 ∨ w = a ∨ w = b ∨ w = c := fun w ↦ by
    fin_cases w <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hadj0b := adj_of_not_adj_fin4 hG h0a.symm hn0a b h0b hab.symm
  have hadj0c := adj_of_not_adj_fin4 hG h0a.symm hn0a c h0c hac.symm
  have hadjab := adj_of_not_adj_fin4 hG h0a (fun h ↦ hn0a h.symm) b hab.symm h0b
  have hadjac := adj_of_not_adj_fin4 hG h0a (fun h ↦ hn0a h.symm) c hac.symm h0c
  have hn_bc : ¬ G.Adj b c := fun hbc_adj ↦ by
    have hsub : (({0, a, c} : Finset (Fin 4)) : Set (Fin 4)) ⊆ G.neighborSet b := fun w hw ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> [exact hadj0b.symm; exact hadjab.symm; exact hbc_adj]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hG b, Finset.card_insert_of_notMem (by simp [h0a.symm, h0c.symm]),
      Finset.card_pair hac] at hle; omega
  ext u v; rw [cycle4Of_adj]; have hu := hfin4 u; have hv := hfin4 v
  have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h ↦ h.symm
  have hi : ∀ x, ¬ G.Adj x x := fun x ↦ G.loopless.irrefl x; grind
private lemma eq_three_cycle4_of_mem {G : SimpleGraph (Fin 4)}
    (hG : G ∈ realizations (fun _ : Fin 4 ↦ 2)) :
    G = cycle4Of 1 2 3 ∨ G = cycle4Of 2 1 3 ∨ G = cycle4Of 3 1 2 := by
  rw [mem_realizations_iff] at hG; by_cases a01 : G.Adj 0 1
  · by_cases a02 : G.Adj 0 2
    · refine Or.inr (Or.inr (adj_cycle4_of_not_adj hG (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) fun a03 ↦ ?_))
      have hsub : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊆ G.neighborSet 0 := fun w hw ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hc : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
      rw [Set.ncard_coe_finset, hG 0] at hle; omega
    · exact Or.inr (Or.inl (adj_cycle4_of_not_adj hG (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) a02))
  · exact Or.inl (adj_cycle4_of_not_adj hG (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) a01)

/-- Exact 3-element description of `realizations (fun _ : Fin 4 ↦ 2)` on `Fin 4`. -/
theorem realizations_fin4_two_eq :
    Nontrivial (Fin 4) ∧ IsDegreeSeq (fun _ : Fin 4 ↦ 2) ∧
      ∃ G₁ G₂ G₃ : SimpleGraph (Fin 4), G₁ ≠ G₂ ∧ G₁ ≠ G₃ ∧ G₂ ≠ G₃ ∧
        ∀ G, G ∈ realizations (fun _ : Fin 4 ↦ 2) ↔ G = G₁ ∨ G = G₂ ∨ G = G₃ := by
  have hne : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4} (v : Fin 4),
      ((cycle4Of a₁ b₁ c₁).Adj 0 v ↔ ¬ (cycle4Of a₂ b₂ c₂).Adj 0 v) →
      cycle4Of a₁ b₁ c₁ ≠ cycle4Of a₂ b₂ c₂ := fun v h e ↦ not_iff_self (e ▸ h).symm
  refine ⟨inferInstance, (isDegreeSeq_iff _).mpr ⟨fun _ ↦ by decide, ⟨4, by decide⟩⟩,
    cycle4Of 1 2 3, cycle4Of 2 1 3, cycle4Of 3 1 2,
    hne 1 (by simp only [cycle4Of_adj]; decide), hne 1 (by simp only [cycle4Of_adj]; decide),
    hne 2 (by simp only [cycle4Of_adj]; decide), fun G ↦ ⟨eq_three_cycle4_of_mem, ?_⟩⟩
  rintro (rfl | rfl | rfl) <;>
    (rw [mem_realizations_iff]; intro v;
      rw [ncard_neighborSet_eq_card_filter _ _ fun _ _ ↦ cycle4Of_adj]; fin_cases v <;> decide)

/-- Exact realization count `(realizations (fun _ : Fin 4 ↦ 2)).card = 3`. -/
theorem card_realizations_fin4_two :
    Nontrivial (Fin 4) ∧ (realizations (fun _ : Fin 4 ↦ 2)).card = 3 := by
  classical
  obtain ⟨_, _, G₁, G₂, G₃, h12, h13, h23, hmem⟩ := realizations_fin4_two_eq
  rw [show realizations (fun _ : Fin 4 ↦ 2) = {G₁, G₂, G₃} by
    ext G; simpa [Finset.mem_insert, Finset.mem_singleton] using hmem G]
  exact ⟨inferInstance, by rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]⟩

private lemma card_realizations_perturb_fin4_two_lt {p q : Fin 4} (hpq : p < q) :
    (realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q)).card = 1 := by
  classical
  let G₀ : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j ↦ (i = p ∨ i = q) ∧ i ≠ j
  have hG₀ : G₀ ∈ realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q) := by
    rw [mem_realizations_iff]; intro v; rw [perturbSeq_apply,
      ncard_neighborSet_eq_card_filter G₀ _ fun a b ↦ SimpleGraph.fromRel_adj _ a b]
    fin_cases p <;> fin_cases q <;> fin_cases v <;> revert hpq <;> decide
  have huniq : ∀ G ∈ realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q), G = G₀ := fun G hG ↦ by
    rw [mem_realizations_iff] at hG
    have hadj3 : ∀ a b : Fin 4, (G.neighborSet a).ncard = 3 → a ≠ b → G.Adj a b :=
      fun a b ha hne ↦ by
        have hsub : G.neighborSet a ⊆ (Finset.univ.erase a : Set (Fin 4)) := fun w hw ↦
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩
        rw [← mem_neighborSet, Set.eq_of_subset_of_ncard_le hsub (by
          rw [Set.ncard_coe_finset, ha, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin]) (Set.toFinite _)]
        exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    have hp_adj := fun b ↦ hadj3 p b (by rw [hG p, perturbSeq_apply_left _ hpq.ne])
    have hq_adj := fun b ↦ hadj3 q b (by rw [hG q, perturbSeq_apply_right _ hpq.ne])
    have hno : ∀ u v, u ≠ p → u ≠ q → v ≠ p → v ≠ q → ¬ G.Adj u v := fun u v hup huq hvp hvq ha ↦ by
      have hsub : (({p, q, v} : Finset (Fin 4)) : Set (Fin 4)) ⊆ G.neighborSet u := fun w hw ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw; rcases hw with hw | hw | hw <;> rw [hw]
        · exact (hp_adj u (Ne.symm hup)).symm
        · exact (hq_adj u (Ne.symm huq)).symm
        · exact ha
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hG u, perturbSeq_apply_of_ne _ hup huq,
        Finset.card_insert_of_notMem (by simp [hpq.ne, Ne.symm hvp]),
        Finset.card_pair (Ne.symm hvq)] at hle; omega
    ext u v; rw [SimpleGraph.fromRel_adj]
    have hs : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h ↦ h.symm
    have hi : ∀ x, ¬ G.Adj x x := fun x ↦ G.loopless.irrefl x; grind
  rw [show realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q) = {G₀} by
    ext G; simp only [Finset.mem_singleton]; exact ⟨huniq G, fun h ↦ h ▸ hG₀⟩,
    Finset.card_singleton]

/-- Exact perturbation quotient witness on `Fin 4`: `partialPP (fun _ : Fin 4 ↦ 2) = 2`. -/
theorem partialPP_fin4_two_eq :
    Nontrivial (Fin 4) ∧ partialPP (fun _ : Fin 4 ↦ 2) = 2 := by
  refine ⟨inferInstance, ?_⟩; rw [partialPP_eq_add_diag]
  have hdiag : ∑ p : Fin 4, ((realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p p)).card : ℝ) /
      ((realizations (fun _ : Fin 4 ↦ 2)).card : ℝ) = 0 := Finset.sum_eq_zero fun p _ ↦ by
    rw [card_realizations_eq_zero_of_not_isGraphical (d := perturbSeq (fun _ : Fin 4 ↦ 2) p p)
      (fun hgr ↦ by have := hgr.lt_card p; simp at this), Nat.cast_zero, zero_div]
  rw [hdiag, add_zero, partialPPStrict_def, card_realizations_fin4_two.2]
  have hterms : ∀ p : Fin 4, (∑ q ∈ Finset.univ.filter (p < ·),
      ((realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q)).card : ℝ) / ((3 : ℕ) : ℝ)) =
      ((Finset.univ.filter (p < ·)).card : ℝ) * (3 : ℝ)⁻¹ := fun p ↦ by
    have hc : ∑ q ∈ Finset.univ.filter (p < ·),
        ((realizations (perturbSeq (fun _ : Fin 4 ↦ 2) p q)).card : ℝ) / ((3 : ℕ) : ℝ) =
        ∑ _q ∈ Finset.univ.filter (p < ·), (3 : ℝ)⁻¹ := Finset.sum_congr rfl fun q hq ↦ by
      rw [card_realizations_perturb_fin4_two_lt (Finset.mem_filter.mp hq).2]; norm_num
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun p _ ↦ hterms p, ← Finset.sum_mul,
    show ∑ p : Fin 4, ((Finset.univ.filter (p < ·)).card : ℝ) = 6 from
      by exact_mod_cast (by decide : ∑ p : Fin 4, (Finset.univ.filter (p < ·)).card = 6)]
  norm_num

/-- Positive perturbation quotient witness on the nontrivial type `Fin 4`. -/
theorem partialPP_fin4_two_pos : Nontrivial (Fin 4) ∧ 0 < partialPP (fun _ : Fin 4 ↦ 2) :=
  ⟨inferInstance, by rw [partialPP_fin4_two_eq.2]; exact zero_lt_two⟩

private lemma sym2_ne_fin4 {a b c d : Fin 4} (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (s(a, b) : Sym2 (Fin 4)) ≠ s(c, d) := by rwa [ne_eq, Sym2.eq_iff]

private lemma isAltTrail_four_fin4 {G : SimpleGraph (Fin 4)} {b : Bool} {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃)
    (ha0 : G.Adj v₀ v₁ ↔ b = true) (ha1 : G.Adj v₁ v₂ ↔ b = false) (ha2 : G.Adj v₂ v₃ ↔ b = true)
    (hne01 : (s(v₀, v₁) : Sym2 (Fin 4)) ≠ s(v₁, v₂))
    (hne02 : (s(v₀, v₁) : Sym2 (Fin 4)) ≠ s(v₂, v₃))
    (hne12 : (s(v₁, v₂) : Sym2 (Fin 4)) ≠ s(v₂, v₃)) : IsAltTrail G b [v₀, v₁, v₂, v₃] := by
  rw [isAltTrail_iff]; refine ⟨by simp, fun k p hk ↦ ?_, by simp [hne01, hne02, hne12]⟩
  rcases k with _ | _ | _ | k
  · obtain rfl : (v₀, v₁) = p := Option.some.inj hk; exact ⟨h01, by simpa using ha0⟩
  · obtain rfl : (v₁, v₂) = p := Option.some.inj hk; exact ⟨h12, by simpa using ha1⟩
  · obtain rfl : (v₂, v₃) = p := Option.some.inj hk; exact ⟨h23, by simpa using ha2⟩
  · simp at hk

/-- Concrete `3`-witness trail `[0, 2, 3, 1]` in a 4-cycle on `Fin 4` and its flipped degrees. -/
theorem isWitnessTrail_fin4_witness :
    Nontrivial (Fin 4) ∧ ∃ G : SimpleGraph (Fin 4), (∀ v, (G.neighborSet v).ncard = 2) ∧
      IsWitnessTrail G 3 0 1 [0, 2, 3, 1] ∧ ∀ v, ((flipTrail G [0, 2, 3, 1]).neighborSet v).ncard =
        depressSeq (fun _ : Fin 4 ↦ 2) 0 1 v := by
  have halt : IsAltTrail (cycle4Of 1 2 3) true [0, 2, 3, 1] :=
    isAltTrail_four_fin4 (by decide) (by decide) (by decide)
      (by rw [cycle4Of_adj]; decide) (by rw [cycle4Of_adj]; decide) (by rw [cycle4Of_adj]; decide)
      (sym2_ne_fin4 (by decide)) (sym2_ne_fin4 (by decide)) (sym2_ne_fin4 (by decide))
  have hw := (isWitnessTrail_iff (cycle4Of 1 2 3) 3 0 1 [0, 2, 3, 1]).mpr
    ⟨halt, rfl, rfl, ⟨1, rfl⟩, by decide⟩
  have hmem : ∀ v, ((cycle4Of 1 2 3).neighborSet v).ncard = 2 := fun v ↦ by
    rw [ncard_neighborSet_eq_card_filter _ _ fun _ _ ↦ cycle4Of_adj]; fin_cases v <;> decide
  exact ⟨inferInstance, cycle4Of 1 2 3, hmem, hw, fun v ↦ by
    rw [ncard_neighborSet_flipTrail_of_isWitnessTrail hw v, hmem v, depressSeq_apply]⟩

/-- Concrete pre-witness trail `[0, 1, 2, 3]` between `0` and `3` in a 4-cycle on `Fin 4`. -/
theorem isPreWitnessTrail_fin4_witness :
    Nontrivial (Fin 4) ∧ ∃ G : SimpleGraph (Fin 4), IsPreWitnessTrail G 0 3 [0, 1, 2, 3] := by
  have halt : IsAltTrail (cycle4Of 1 2 3) false [0, 1, 2, 3] :=
    isAltTrail_four_fin4 (by decide) (by decide) (by decide)
      (by rw [cycle4Of_adj]; decide) (by rw [cycle4Of_adj]; decide) (by rw [cycle4Of_adj]; decide)
      (sym2_ne_fin4 (by decide)) (sym2_ne_fin4 (by decide)) (sym2_ne_fin4 (by decide))
  exact ⟨inferInstance, cycle4Of 1 2 3,
    (isPreWitnessTrail_iff _ _ _ _).mpr ⟨halt, rfl, rfl, ⟨1, rfl⟩, by decide⟩⟩

end Witnesses

end Papers.arxiv_2511_13564
