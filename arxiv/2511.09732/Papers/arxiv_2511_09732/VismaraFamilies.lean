module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleSpaceBasis

import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith

/-!
# Vismara Cycle Families and Modified V'-Families

This module formalizes Section 2.2.1 (original Vismara cycle families) and Section 4.1.1
(modified V'-families, largest-chord structure, shorter-cycle exchange, relevance invariance,
and coverage of `RelevantCycles G`) of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `OddVFamily`, `EvenVFamily`, `oddVFamily_length_eq`, `evenVFamily_length_eq`,
  `oddVFamily_diff_shorter`, `evenVFamily_diff_shorter`,
  `oddVFamily_mem_relevantCycles_iff`, `evenVFamily_mem_relevantCycles_iff`,
  `mem_relevantCycles_exists_vFamily`: original Vismara V-families (`def:vis_fam`),
  equal-length and $\le 2$-shorter-cycle exchange (`eq:Ce_Path_Merge`–`eq:Ce_Ex_Len`),
  relevance invariance within a family, and coverage of `RelevantCycles G`.
* `edgeDist`, `chordU`, `chordV`, `IsForbiddenChord`, `OddVpFamily`, `EvenVpFamily`,
  `oddVpFamily_length_eq`, `evenVpFamily_length_eq`, `oddVpFamily_diff_shorter`,
  `evenVpFamily_diff_shorter`, `oddVpFamily_mem_relevantCycles_iff`,
  `evenVpFamily_mem_relevantCycles_iff`, `oddVpFamily_largest_chord`,
  `evenVpFamily_largest_chord`, `mem_relevantCycles_exists_vpFamily`:
  edge distance (`L2235`), modified V'-families (`def:mod_vis_fams`), equal-length and
  shorter-cycle exchange, relevance invariance, and coverage of `RelevantCycles G`.

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{def:vis_fam}` (L905–920), `\label{eq:Ce_Path_Merge}`–`\label{eq:Ce_Ex_Len}` (L967–1066):
  `OddVFamily`, `EvenVFamily`, and their exchange and coverage theorems.
* `\label{sub:Vis_Fam}`, `\label{def:mod_vis_fams}` (L2006–2070, L2233–2236):
  `edgeDist`, `OddVpFamily`, `EvenVpFamily`, `mem_relevantCycles_exists_vpFamily`.

## Formalization Notes

None in Sections 2.2.1 and 4.1.1 (`arXiv:2511.09732v1`).
-/

@[expose] public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section WalkAndCycleHelpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private lemma zmod2_add_self' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h
  exact h.symm

private noncomputable def edgeModTwoVec {u v : V} (h : G.Adj u v) : G.edgeFinset → ZMod 2 :=
  Pi.single ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ 1

private lemma edgeModTwoVec_symm {u v : V} (h : G.Adj u v) :
    edgeModTwoVec h.symm = edgeModTwoVec h := by
  simp only [edgeModTwoVec, Sym2.eq_swap]

private lemma modTwoBoundary_edgeModTwoVec {u v : V} (h : G.Adj u v) :
    G.modTwoBoundary (edgeModTwoVec h) = Pi.single u (1 : ZMod 2) + Pi.single v 1 := by
  ext x
  simp only [edgeModTwoVec, modTwoBoundary_apply, Pi.add_apply, Pi.single_apply]
  have hs : (∑ e : G.edgeFinset,
      if x ∈ e.1 then (if e = ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ then (1 : ZMod 2) else 0)
      else 0) = if x ∈ s(u, v) then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨s(u, v), G.mem_edgeFinset.mpr h⟩]
    · simp
    · intro e _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hs]
  by_cases hxu : x = u <;> by_cases hxv : x = v
  · exact absurd (hxu.symm.trans hxv) h.ne
  · simp [hxu, h.ne, Sym2.mem_iff]
  · simp [hxv, h.ne.symm, Sym2.mem_iff]
  · simp [hxu, hxv, Sym2.mem_iff]

private noncomputable def walkModTwoVec :
    ∀ {a b : V}, G.Walk a b → (G.edgeFinset → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons h q => edgeModTwoVec h + walkModTwoVec q

private lemma walkModTwoVec_nil (a : V) :
    walkModTwoVec (Walk.nil : G.Walk a a) = 0 := rfl

private lemma walkModTwoVec_cons {a b c : V} (h : G.Adj a b) (q : G.Walk b c) :
    walkModTwoVec (Walk.cons h q) = edgeModTwoVec h + walkModTwoVec q := rfl

private lemma walkModTwoVec_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkModTwoVec (p.append q) = walkModTwoVec p + walkModTwoVec q := by
  induction p with
  | nil => simp [walkModTwoVec]
  | cons h _ ih => simp [walkModTwoVec, ih, add_assoc]

private lemma walkModTwoVec_reverse {a b : V} (p : G.Walk a b) :
    walkModTwoVec p.reverse = walkModTwoVec p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    rw [Walk.reverse_cons, walkModTwoVec_append, ih, walkModTwoVec_cons, walkModTwoVec_cons,
      walkModTwoVec_nil, add_zero, edgeModTwoVec_symm, add_comm]

private lemma modTwoBoundary_walkModTwoVec {a b : V} (p : G.Walk a b) :
    G.modTwoBoundary (walkModTwoVec p) = Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  induction p with
  | nil =>
    ext v
    simp only [walkModTwoVec, map_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  | @cons x y z h q ih =>
    rw [walkModTwoVec_cons, map_add, modTwoBoundary_edgeModTwoVec h, ih]
    ext v
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hvy : v = y
    · subst hvy
      simp only [↓reduceIte]
      rw [add_assoc (if v = x then (1 : ZMod 2) else 0) 1 _,
        ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
    · simp [hvy]

private lemma walkModTwoVec_eq_zero_of_notMem {a b : V} {p : G.Walk a b} {e : G.edgeFinset}
    (he : e.1 ∉ p.edges) : walkModTwoVec p e = 0 := by
  induction p with
  | nil => rfl
  | @cons x y z h q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    rw [walkModTwoVec_cons, Pi.add_apply, ih he.2, add_zero, edgeModTwoVec, Pi.single_apply]
    have hne : e ≠ ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ := fun h' ↦ he.1 (congrArg Subtype.val h')
    simp [hne]

private lemma edgeModTwoVec_eq_zero_of_ne {u v : V} (h : G.Adj u v) {e : G.edgeFinset}
    (hne : e.1 ≠ s(u, v)) : edgeModTwoVec h e = 0 := by
  have h' : e ≠ ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
  simp [edgeModTwoVec, h']

private lemma walkModTwoVec_apply_of_isTrail {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    (e : G.edgeFinset) :
    walkModTwoVec p e = if e.1 ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp [walkModTwoVec]
  | @cons x y z h q ih =>
    rcases (Walk.isTrail_cons h q).mp hp with ⟨hq, hnot⟩
    rw [walkModTwoVec_cons, Pi.add_apply, ih hq, edgeModTwoVec, Pi.single_apply]
    simp only [Walk.edges_cons, List.mem_cons]
    by_cases he : e = ⟨s(x, y), G.mem_edgeFinset.mpr h⟩
    · subst he; simp [hnot]
    · have hne : e.1 ≠ s(x, y) := fun hval ↦ he (Subtype.ext hval)
      simp [he, hne]

private lemma toCycleSpace_ofWalk_coe {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ((SimpleCycle.ofWalk c hc).toCycleSpace : G.edgeFinset → ZMod 2) = walkModTwoVec c := by
  ext e
  simp only [SimpleCycle.toCycleSpace_apply, SimpleCycle.mem_edges_ofWalk_iff,
    walkModTwoVec_apply_of_isTrail hc.isTrail]

private noncomputable def walkPairCycle {u v : V} (p₁ p₂ : G.Walk u v) : G.cycleSpace :=
  ⟨walkModTwoVec p₁ + walkModTwoVec p₂, by
    rw [mem_cycleSpace_iff_modTwoBoundary, map_add,
      modTwoBoundary_walkModTwoVec p₁, modTwoBoundary_walkModTwoVec p₂]
    exact zmod2_add_self' _⟩

private lemma walkPairCycle_coe {u v : V} (p₁ p₂ : G.Walk u v) :
    (walkPairCycle p₁ p₂ : G.edgeFinset → ZMod 2) = walkModTwoVec p₁ + walkModTwoVec p₂ := rfl

private lemma cycleLength_walkPairCycle_le {u v : V} (p₁ p₂ : G.Walk u v) :
    cycleLength (walkPairCycle p₁ p₂) ≤ p₁.length + p₂.length := by
  have hsub : cycleEdges (walkPairCycle p₁ p₂) ⊆ p₁.edges.toFinset ∪ p₂.edges.toFinset := by
    intro e he
    obtain ⟨heG, h1⟩ := mem_cycleEdges_iff.mp he
    change walkModTwoVec p₁ ⟨e, heG⟩ + walkModTwoVec p₂ ⟨e, heG⟩ = 1 at h1
    simp only [Finset.mem_union, List.mem_toFinset]
    by_contra hnone
    rw [not_or] at hnone
    rw [walkModTwoVec_eq_zero_of_notMem hnone.1, walkModTwoVec_eq_zero_of_notMem hnone.2,
      zero_add] at h1
    exact zero_ne_one h1
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le p₁.edges.toFinset p₂.edges.toFinset
  have hp1 : p₁.edges.toFinset.card ≤ p₁.length := by
    simpa [Walk.length_edges] using List.toFinset_card_le p₁.edges
  have hp2 : p₂.edges.toFinset.card ≤ p₂.length := by
    simpa [Walk.length_edges] using List.toFinset_card_le p₂.edges
  rw [cycleLength_def]
  omega

private lemma exists_pair_shorter_of_decomp {u₁ v₁ u₂ v₂ : V}
    {C₁ C₂ : G.cycleSpace} {d : ℕ}
    {P₁ P₁' : G.Walk u₁ v₁} {P₂ P₂' : G.Walk u₂ v₂} {rest : G.edgeFinset → ZMod 2}
    (hC1 : (C₁ : G.edgeFinset → ZMod 2) = walkModTwoVec P₁ + walkModTwoVec P₂ + rest)
    (hC2 : (C₂ : G.edgeFinset → ZMod 2) = walkModTwoVec P₁' + walkModTwoVec P₂' + rest)
    (hP1 : P₁.length = d) (hP1' : P₁'.length = d)
    (hP2 : P₂.length = d) (hP2' : P₂'.length = d)
    (hlt : 2 * d < cycleLength C₁) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ x ∈ S, cycleLength x < cycleLength C₁) ∧ C₁ = C₂ + ∑ x ∈ S, x := by
  let ce₁ := walkPairCycle P₁ P₁'
  let ce₂ := walkPairCycle P₂ P₂'
  let S₀ : Finset G.cycleSpace := symmDiff ({ce₁} : Finset G.cycleSpace) {ce₂}
  refine ⟨S₀, ?_, ?_, ?_⟩
  · have hsub : S₀ ⊆ ({ce₁, ce₂} : Finset G.cycleSpace) := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩ <;> simp_all
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · intro x hx
    have hx' : x = ce₁ ∨ x = ce₂ := by
      rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Finset.mem_singleton.mp h1)
      · exact Or.inr (Finset.mem_singleton.mp h2)
    rcases hx' with rfl | rfl
    · have hle := cycleLength_walkPairCycle_le P₁ P₁'
      rw [hP1, hP1'] at hle
      change cycleLength (walkPairCycle P₁ P₁') < cycleLength C₁
      omega
    · have hle := cycleLength_walkPairCycle_le P₂ P₂'
      rw [hP2, hP2'] at hle
      change cycleLength (walkPairCycle P₂ P₂') < cycleLength C₁
      omega
  · rw [sum_symmDiff_zmod2, Finset.sum_singleton, Finset.sum_singleton]
    apply Subtype.ext
    ext e
    dsimp only [ce₁, ce₂]
    simp only [Submodule.coe_add, Pi.add_apply, hC1, hC2, walkPairCycle_coe]
    symm
    calc walkModTwoVec P₁' e + walkModTwoVec P₂' e + rest e +
          (walkModTwoVec P₁ e + walkModTwoVec P₁' e +
            (walkModTwoVec P₂ e + walkModTwoVec P₂' e))
        = walkModTwoVec P₁ e + walkModTwoVec P₂ e + rest e +
            (walkModTwoVec P₁' e + walkModTwoVec P₁' e) +
            (walkModTwoVec P₂' e + walkModTwoVec P₂' e) := by abel
      _ = walkModTwoVec P₁ e + walkModTwoVec P₂ e + rest e := by
          simp [CharTwo.add_self_eq_zero]

end WalkAndCycleHelpers

section PureWalkHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma isPath_of_isSubwalk {a b c d : V} {p₁ : G.Walk a b} {p₂ : G.Walk c d}
    (hp₂ : p₂.IsPath) (hsub : p₁.IsSubwalk p₂) : p₁.IsPath := by
  rcases hsub with ⟨ru, rv, rfl⟩
  rw [Walk.isPath_def] at hp₂ ⊢
  rw [Walk.support_append, Walk.support_append_eq_support_dropLast_append] at hp₂
  exact (List.nodup_append.mp (List.nodup_append.mp hp₂).1).2.1

private lemma ofWalk_eq_of_walk_eq {u : V} {w₁ w₂ : G.Walk u u} (h : w₁ = w₂)
    (hc₁ : w₁.IsCycle) (hc₂ : w₂.IsCycle) :
    SimpleCycle.ofWalk w₁ hc₁ = SimpleCycle.ofWalk w₂ hc₂ := by
  subst h; rfl

private lemma isCycle_support_dropLast_nodup {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.dropLast.Nodup := by
  have hrev : c.reverse.support.tail.Nodup := hc.reverse.support_nodup
  have hdrop : c.support.dropLast = c.reverse.support.tail.reverse := by
    rw [Walk.support_reverse, List.tail_reverse, List.reverse_reverse]
  rw [hdrop, List.nodup_reverse]
  exact hrev

private lemma isCycle_isPath_take {u : V} {c : G.Walk u u} (hc : c.IsCycle) {k : ℕ}
    (hk : k < c.length) : (c.take k).IsPath := by
  rw [Walk.isPath_def, Walk.support_take]
  have hnodup := isCycle_support_dropLast_nodup hc
  have hpre : (c.support.take (k + 1)) <+: c.support.dropLast := by
    have hdrop : c.support.dropLast = c.support.take c.length := by
      rw [List.dropLast_eq_take, c.length_support, Nat.add_sub_cancel]
    rw [hdrop]
    exact List.take_prefix_take_left (by omega)
  exact hnodup.sublist hpre.sublist

private lemma isCycle_isPath_drop {u : V} {c : G.Walk u u} (hc : c.IsCycle) {k : ℕ}
    (hk : 1 ≤ k) : (c.drop k).IsPath := by
  rw [Walk.isPath_def, Walk.drop_support_eq_support_drop_min]
  have hnodup := hc.support_nodup
  have h3 := hc.three_le_length
  have hm : 1 ≤ min k c.length := Nat.le_min.mpr ⟨hk, by omega⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm
  rw [hd, Nat.add_comm d 1, ← List.drop_drop, List.drop_one]
  exact hnodup.sublist (List.drop_suffix _ _).sublist

private lemma drop_eq_cons_aux {a b u₀ : V} (w : G.Walk a b) {k : ℕ} (hk : k < w.length)
    (w' : G.Walk u₀ b) (hu₀ : u₀ = w.getVert k) (hw' : w' = (w.drop k).copy hu₀.symm rfl) :
    ∃ (h : G.Adj u₀ (w.getVert (k + 1))) (rest : G.Walk (w.getVert (k + 1)) b),
      w' = Walk.cons h rest ∧ rest.length + 1 = w.length - k := by
  rcases w' with _ | @⟨_, y, _, hadj, rest⟩
  · have h0 := congrArg Walk.length hw'
    rw [Walk.length_nil, Walk.length_copy, Walk.drop_length] at h0
    omega
  · have hy : y = w.getVert (k + 1) := by
      have hs := congrArg Walk.snd hw'
      rw [Walk.snd_cons, Walk.snd, Walk.getVert_copy, Walk.drop_getVert] at hs
      exact hs
    subst hy
    have hrlen : rest.length + 1 = w.length - k := by
      have h0 := congrArg Walk.length hw'
      rw [Walk.length_cons, Walk.length_copy, Walk.drop_length] at h0
      exact h0
    exact ⟨hadj, rest, rfl, hrlen⟩

private lemma drop_eq_cons_of_lt_length {a b : V} (w : G.Walk a b) {k : ℕ} (hk : k < w.length) :
    ∃ (h : G.Adj (w.getVert k) (w.getVert (k + 1)))
      (rest : G.Walk (w.getVert (k + 1)) b),
      w.drop k = Walk.cons h rest ∧ rest.length + 1 = w.length - k :=
  drop_eq_cons_aux w hk (w.drop k) rfl rfl

private lemma exists_isCycle_snd_eq_of_mem_edges {u v : V} (γ : SimpleCycle G)
    (huv : s(u, v) ∈ γ.edges) :
    ∃ (hvu : G.Adj v u) (p₀ : G.Walk u v) (hc : (Walk.cons hvu p₀).IsCycle),
      SimpleCycle.ofWalk (Walk.cons hvu p₀) hc = γ := by
  classical
  obtain ⟨a, w, hw, hγ⟩ := γ.exists_ofWalk_eq
  have huv_w : s(v, u) ∈ w.edges := by
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff] at huv
    rwa [Sym2.eq_swap]
  have hv_w : v ∈ w.support := w.fst_mem_support_of_mem_edges huv_w
  let w₁ := w.rotate v hv_w
  have hw₁ : w₁.IsCycle := hw.rotate hv_w
  have hγ₁ : SimpleCycle.ofWalk w₁ hw₁ = γ := by rw [SimpleCycle.ofWalk_rotate w hw hv_w, hγ]
  have hsplit : ∀ {x : V} (c : G.Walk x x) (hc : c.IsCycle) {y : V}, s(x, y) ∈ c.edges →
      c.snd = y ∨ c.reverse.snd = y := by
    intro x c hc y hxy
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ z _ hxz q =>
      rw [Walk.edges_cons, List.mem_cons] at hxy
      rcases hxy with heq | hq
      · left
        rcases Sym2.eq_iff.mp heq with ⟨_, hzy⟩ | ⟨hxy', _⟩
        · rw [Walk.snd_cons]; exact hzy.symm
        · exact absurd hxy' hxz.ne
      · right
        rcases (Walk.cons_isCycle_iff q hxz).mp hc with ⟨hq_path, _⟩
        have hq_in_rev : s(x, y) ∈ q.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
        have hy_eq : y = q.reverse.snd := hq_path.reverse.eq_snd_of_mem_edges hq_in_rev
        have hrev_snd : (Walk.cons hxz q).reverse.snd = q.reverse.snd := by
          rw [Walk.reverse_cons]
          cases hqr : q.reverse with
          | nil =>
            exfalso
            have hqnil : q.Nil := by
              rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hqr]; rfl
            have h3 := hc.three_le_length
            rw [Walk.length_cons, hqnil.length_eq_zero] at h3
            omega
          | cons _ _ => simp
        rw [hrev_snd, ← hy_eq]
  have huv₁ : s(v, u) ∈ w₁.edges := by
    rw [Sym2.eq_swap, ← SimpleCycle.mem_edges_ofWalk_iff w₁ hw₁, hγ₁]; exact huv
  rcases hsplit w₁ hw₁ huv₁ with hsnd | hrev_snd
  · cases hcases : w₁ with
    | nil => exact absurd hcases hw₁.ne_nil
    | @cons _ z _ hvz p₀ =>
      have hz : z = u := by simpa [hcases] using hsnd
      subst hz
      have hc_cons : (Walk.cons hvz p₀).IsCycle := hcases ▸ hw₁
      have hγ_cons : SimpleCycle.ofWalk (Walk.cons hvz p₀) hc_cons = γ := by
        calc SimpleCycle.ofWalk (Walk.cons hvz p₀) hc_cons
            = SimpleCycle.ofWalk w₁ hw₁ := by congr 1; exact hcases.symm
          _ = γ := hγ₁
      exact ⟨hvz, p₀, hc_cons, hγ_cons⟩
  · cases hcases : w₁.reverse with
    | nil => exact absurd hcases hw₁.reverse.ne_nil
    | @cons _ z _ hvz p₀ =>
      have hz : z = u := by simpa [hcases] using hrev_snd
      subst hz
      have hrev_cyc : (Walk.cons hvz p₀).IsCycle := hcases ▸ hw₁.reverse
      have hrev_γ : SimpleCycle.ofWalk (Walk.cons hvz p₀) hrev_cyc = γ := by
        calc SimpleCycle.ofWalk (Walk.cons hvz p₀) hrev_cyc
            = SimpleCycle.ofWalk w₁.reverse hw₁.reverse := by congr 1; exact hcases.symm
          _ = SimpleCycle.ofWalk w₁ hw₁ := SimpleCycle.ofWalk_reverse w₁ hw₁
          _ = γ := hγ₁
      exact ⟨hvz, p₀, hrev_cyc, hrev_γ⟩

private lemma isPath_append_last_edge {a b c : V} {p : G.Walk a b} (hp : p.IsPath)
    (hbc : G.Adj b c) (hc_not : c ∉ p.support) :
    (p.append (Walk.cons hbc Walk.nil)).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
    List.nodup_append]
  refine ⟨hp.support_nodup, List.nodup_singleton c, fun x hx y hy heq ↦ ?_⟩
  rw [List.mem_singleton] at hy
  subst hy; subst heq
  exact hc_not hx

private lemma isCycle_append_last_edge {u v : V} {hej : G.Adj v u} {p₀ : G.Walk u v}
    (hc : (Walk.cons hej p₀).IsCycle) :
    (p₀.append (Walk.cons hej Walk.nil)).IsCycle := by
  rcases (Walk.cons_isCycle_iff p₀ hej).mp hc with ⟨hp0_path, hnot⟩
  have hrev_cyc : (Walk.cons hej.symm p₀.reverse).IsCycle := by
    refine (Walk.cons_isCycle_iff p₀.reverse hej.symm).mpr ⟨hp0_path.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact hnot
  have heq : (Walk.cons hej.symm p₀.reverse).reverse = p₀.append (Walk.cons hej Walk.nil) := by
    rw [Walk.reverse_cons, Walk.reverse_reverse]
  exact heq ▸ hrev_cyc.reverse

end PureWalkHelpers

section OriginalVFamilies

variable {V : Type*} [LinearOrder V]

/-- **Odd original Vismara V-family** (`def:vis_fam`, L909): cycles with largest vertex `r`
formed by shortest paths in `G` from `r` to `p` and `q` (with `G.dist r p = G.dist r q`) joined
by the opposing edge `s(p, q)`. -/
def OddVFamily (G : SimpleGraph V) [Fintype G.edgeSet] (r p q : V) : Set G.cycleSpace :=
  { C | ∃ (hpq : G.Adj p q), G.dist r p = G.dist r q ∧
    ∃ (P₁ : G.Walk r p) (P₂ : G.Walk r q)
      (hc : (P₁.append (Walk.cons hpq P₂.reverse)).IsCycle),
      P₁.length = G.dist r p ∧ P₂.length = G.dist r q ∧
      (∀ v ∈ (P₁.append (Walk.cons hpq P₂.reverse)).support, v ≤ r) ∧
      (SimpleCycle.ofWalk (P₁.append (Walk.cons hpq P₂.reverse)) hc).toCycleSpace = C }

/-- **Even original Vismara V-family** (`def:vis_fam`, L911): cycles with largest vertex `r`
formed by shortest paths in `G` from `r` to `p` and `q` (with `G.dist r p = G.dist r q`) joined
by the opposing 2-edge path `(p, x, q)`. -/
def EvenVFamily (G : SimpleGraph V) [Fintype G.edgeSet] (r p x q : V) : Set G.cycleSpace :=
  { C | ∃ (hpx : G.Adj p x) (hxq : G.Adj x q), G.dist r p = G.dist r q ∧
    ∃ (P₁ : G.Walk r p) (P₂ : G.Walk r q)
      (hc : (P₁.append (Walk.cons hpx (Walk.cons hxq P₂.reverse))).IsCycle),
      P₁.length = G.dist r p ∧ P₂.length = G.dist r q ∧
      (∀ v ∈ (P₁.append (Walk.cons hpx (Walk.cons hxq P₂.reverse))).support, v ≤ r) ∧
      (SimpleCycle.ofWalk (P₁.append (Walk.cons hpx (Walk.cons hxq P₂.reverse))) hc).toCycleSpace =
        C }

variable {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Every cycle in `OddVFamily G r p q` has exact length `2 * G.dist r p + 1`. -/
theorem oddVFamily_length_eq {r p q : V} {C : G.cycleSpace} (hC : C ∈ OddVFamily G r p q) :
    cycleLength C = 2 * G.dist r p + 1 := by
  rcases hC with ⟨hpq, hdist, P₁, P₂, hc, hP1, hP2, _, rfl⟩
  rw [cycleLength_simpleCycle, SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_cons,
    Walk.length_reverse, hP1, hP2, ← hdist]
  omega

/-- Every cycle in `EvenVFamily G r p x q` has exact length `2 * G.dist r p + 2`. -/
theorem evenVFamily_length_eq {r p x q : V} {C : G.cycleSpace} (hC : C ∈ EvenVFamily G r p x q) :
    cycleLength C = 2 * G.dist r p + 2 := by
  rcases hC with ⟨hpx, hxq, hdist, P₁, P₂, hc, hP1, hP2, _, rfl⟩
  rw [cycleLength_simpleCycle, SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_cons,
    Walk.length_cons, Walk.length_reverse, hP1, hP2, ← hdist]
  omega

/-- Any two cycles in `OddVFamily G r p q` have equal length. -/
theorem oddVFamily_eq_length {r p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVFamily G r p q) (h2 : C₂ ∈ OddVFamily G r p q) :
    cycleLength C₁ = cycleLength C₂ :=
  (oddVFamily_length_eq h1).trans (oddVFamily_length_eq h2).symm

/-- Any two cycles in `EvenVFamily G r p x q` have equal length. -/
theorem evenVFamily_eq_length {r p x q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVFamily G r p x q) (h2 : C₂ ∈ EvenVFamily G r p x q) :
    cycleLength C₁ = cycleLength C₂ :=
  (evenVFamily_length_eq h1).trans (evenVFamily_length_eq h2).symm

/-- Any two cycles in the same odd V-family differ by at most `2` strictly shorter cycles
(`eq:Ce_Path_Merge`, `eq:Ce_Ex_Vis`, `eq:Ce_Ex_Len`). -/
theorem oddVFamily_diff_shorter {r p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVFamily G r p q) (h2 : C₂ ∈ OddVFamily G r p q) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ y ∈ S, cycleLength y < cycleLength C₁) ∧ C₁ = C₂ + ∑ y ∈ S, y := by
  have hlen1 := oddVFamily_length_eq h1
  rcases h1 with ⟨hpq1, hdist, P₁, P₂, hc1, hP1, hP2, _, rfl⟩
  rcases h2 with ⟨hpq2, _, P₁', P₂', hc2, hP1', hP2', _, rfl⟩
  have heq1 : ((SimpleCycle.ofWalk (P₁.append (Walk.cons hpq1 P₂.reverse)) hc1).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁ + walkModTwoVec P₂ + edgeModTwoVec hpq1 := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_reverse]
    ext e; simp only [Pi.add_apply]; ring
  have heq2 : ((SimpleCycle.ofWalk (P₁'.append (Walk.cons hpq2 P₂'.reverse)) hc2).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁' + walkModTwoVec P₂' + edgeModTwoVec hpq1 := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_reverse]
    ext e; simp only [Pi.add_apply]; ring
  exact exists_pair_shorter_of_decomp heq1 heq2 hP1 hP1' (hP2.trans hdist.symm)
    (hP2'.trans hdist.symm) (by omega)

/-- Any two cycles in the same even V-family differ by at most `2` strictly shorter cycles. -/
theorem evenVFamily_diff_shorter {r p x q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVFamily G r p x q) (h2 : C₂ ∈ EvenVFamily G r p x q) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ y ∈ S, cycleLength y < cycleLength C₁) ∧ C₁ = C₂ + ∑ y ∈ S, y := by
  have hlen1 := evenVFamily_length_eq h1
  rcases h1 with ⟨hpx1, hxq1, hdist, P₁, P₂, hc1, hP1, hP2, _, rfl⟩
  rcases h2 with ⟨hpx2, hxq2, _, P₁', P₂', hc2, hP1', hP2', _, rfl⟩
  have heq1 : ((SimpleCycle.ofWalk (P₁.append (Walk.cons hpx1 (Walk.cons hxq1 P₂.reverse)))
      hc1).toCycleSpace : G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁ + walkModTwoVec P₂ + (edgeModTwoVec hpx1 + edgeModTwoVec hxq1) := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_cons,
      walkModTwoVec_reverse]
    ext e; simp only [Pi.add_apply]; ring
  have heq2 : ((SimpleCycle.ofWalk (P₁'.append (Walk.cons hpx2 (Walk.cons hxq2 P₂'.reverse)))
      hc2).toCycleSpace : G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁' + walkModTwoVec P₂' + (edgeModTwoVec hpx1 + edgeModTwoVec hxq1) := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_cons,
      walkModTwoVec_reverse]
    ext e; simp only [Pi.add_apply]; ring
  exact exists_pair_shorter_of_decomp heq1 heq2 hP1 hP1' (hP2.trans hdist.symm)
    (hP2'.trans hdist.symm) (by omega)

/-- Relevance is invariant across any odd V-family (`L1037`). -/
theorem oddVFamily_mem_relevantCycles_iff [Finite V] {r p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVFamily G r p q) (h2 : C₂ ∈ OddVFamily G r p q) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  obtain ⟨S, _, hSlt, hEq⟩ := oddVFamily_diff_shorter h1 h2
  exact mem_relevantCycles_iff_of_add_shorter (oddVFamily_eq_length h1 h2) S hSlt hEq

/-- Relevance is invariant across any even V-family (`L1037`). -/
theorem evenVFamily_mem_relevantCycles_iff [Finite V] {r p x q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVFamily G r p x q) (h2 : C₂ ∈ EvenVFamily G r p x q) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  obtain ⟨S, _, hSlt, hEq⟩ := evenVFamily_diff_shorter h1 h2
  exact mem_relevantCycles_iff_of_add_shorter (evenVFamily_eq_length h1 h2) S hSlt hEq

/-- Every relevant cycle belongs to an odd or even original Vismara V-family. -/
theorem mem_relevantCycles_exists_vFamily [Finite V] {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) :
    (∃ r p q, C ∈ OddVFamily G r p q) ∨ (∃ r p x q, C ∈ EvenVFamily G r p x q) := by
  obtain ⟨γ, rfl⟩ := RelevantCycles.exists_simpleCycle hC
  obtain ⟨a, w, hw, hγ⟩ := γ.exists_ofWalk_eq
  have hne : w.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  let r := w.support.toFinset.max' hne
  have hr_mem : r ∈ w.support := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  let c := w.rotate r hr_mem
  have hc : c.IsCycle := hw.rotate hr_mem
  have hγc : SimpleCycle.ofWalk c hc = γ := by rw [SimpleCycle.ofWalk_rotate w hw hr_mem, hγ]
  have hsupp_le : ∀ v ∈ c.support, v ≤ r := fun v hv ↦ by
    rw [Walk.mem_support_rotate_iff] at hv
    exact Finset.le_max' _ _ (List.mem_toFinset.mpr hv)
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hγ_len : c.length = γ.length := by rw [← hγc, SimpleCycle.length_ofWalk]
  rcases Nat.even_or_odd c.length with ⟨m, hm⟩ | ⟨k, hk⟩
  · right
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hclen : c.length = 2 * k + 2 := by omega
    let P₁ := c.take k
    have hP1_len : P₁.length = k := by simp [P₁, hclen]; omega
    obtain ⟨hpx, drop1, hdrop1, hdr1⟩ := drop_eq_cons_of_lt_length c (by omega : k < c.length)
    generalize hv1 : c.getVert (k + 1) = v₁ at hpx drop1
    rcases drop1 with _ | @⟨_, q, _, hxq, rest⟩
    · rw [Walk.length_nil] at hdr1; omega
    · rw [Walk.length_cons] at hdr1
      have hrest_len : rest.length = k := by omega
      have hP1_edges : ∀ e ∈ P₁.edges, e ∈ γ.edges := fun e he ↦ by
        rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
        exact (Walk.isSubwalk_take c k).edges_subset he
      have hrest_sub : rest.IsSubwalk (c.drop k) := by
        rw [hdrop1]
        exact (Walk.isSubwalk_cons _ _).trans (Walk.isSubwalk_cons _ _)
      have hP2_edges : ∀ e ∈ rest.reverse.edges, e ∈ γ.edges := fun e he ↦ by
        rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
        rw [Walk.edges_reverse, List.mem_reverse] at he
        exact (hrest_sub.trans (Walk.isSubwalk_drop c k)).edges_subset he
      have hP1_dist : P₁.length = G.dist r (c.getVert k) :=
        shortest_path_of_le_half_length hC P₁ (isCycle_isPath_take hc (by omega)) hP1_edges
          (by rw [← hγ_len, hP1_len]; omega)
      have hP2_dist : rest.reverse.length = G.dist r q := by
        have hP2_path : rest.reverse.IsPath := Walk.IsPath.reverse <|
          isPath_of_isSubwalk (isCycle_isPath_drop hc (by omega : 1 ≤ k)) hrest_sub
        exact shortest_path_of_le_half_length hC rest.reverse hP2_path hP2_edges
          (by rw [Walk.length_reverse, ← hγ_len]; omega)
      have hc_eq : P₁.append (Walk.cons hpx (Walk.cons hxq rest.reverse.reverse)) = c := by
        rw [Walk.reverse_reverse, ← hdrop1]
        exact Walk.append_take_drop_eq c k
      have hc' : (P₁.append (Walk.cons hpx (Walk.cons hxq rest.reverse.reverse))).IsCycle :=
        hc_eq.symm ▸ hc
      refine ⟨r, c.getVert k, v₁, q, hpx, hxq,
        hP1_dist.symm.trans (hP1_len.trans (by rw [Walk.length_reverse] at hP2_dist; omega)),
        P₁, rest.reverse, hc', hP1_dist, hP2_dist, fun v hv ↦ hsupp_le v (hc_eq ▸ hv), ?_⟩
      rw [ofWalk_eq_of_walk_eq hc_eq hc' hc, hγc]
  · left
    have hclen : c.length = 2 * k + 1 := by omega
    let P₁ := c.take k
    have hP1_len : P₁.length = k := by simp [P₁, hclen]; omega
    obtain ⟨hpq, rest, hdrop1, hrest_len⟩ := drop_eq_cons_of_lt_length c (by omega : k < c.length)
    have hP1_edges : ∀ e ∈ P₁.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      exact (Walk.isSubwalk_take c k).edges_subset he
    have hP2_edges : ∀ e ∈ rest.reverse.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact ((hdrop1 ▸ Walk.isSubwalk_cons _ _).trans (Walk.isSubwalk_drop c k)).edges_subset he
    have hP1_dist : P₁.length = G.dist r (c.getVert k) :=
      shortest_path_of_le_half_length hC P₁ (isCycle_isPath_take hc (by omega)) hP1_edges
        (by rw [← hγ_len, hP1_len]; omega)
    have hP2_dist : rest.reverse.length = G.dist r (c.getVert (k + 1)) := by
      have hP2_path : rest.reverse.IsPath := Walk.IsPath.reverse <|
        isPath_of_isSubwalk (isCycle_isPath_drop hc (by omega : 1 ≤ k))
          (hdrop1 ▸ Walk.isSubwalk_cons _ _)
      exact shortest_path_of_le_half_length hC rest.reverse hP2_path hP2_edges
        (by rw [Walk.length_reverse, ← hγ_len]; omega)
    have hc_eq : P₁.append (Walk.cons hpq rest.reverse.reverse) = c := by
      rw [Walk.reverse_reverse, ← hdrop1]
      exact Walk.append_take_drop_eq c k
    have hc' : (P₁.append (Walk.cons hpq rest.reverse.reverse)).IsCycle := hc_eq.symm ▸ hc
    refine ⟨r, c.getVert k, c.getVert (k + 1), hpq,
      hP1_dist.symm.trans (hP1_len.trans (by rw [Walk.length_reverse] at hP2_dist; omega)),
      P₁, rest.reverse, hc', hP1_dist, hP2_dist, fun v hv ↦ hsupp_le v (hc_eq ▸ hv), ?_⟩
    rw [ofWalk_eq_of_walk_eq hc_eq hc' hc, hγc]

end OriginalVFamilies

section ModifiedVpFamilies

variable {V : Type*}

/-- Distance from a vertex `x` to an edge `(u, v)` (`L2235`): `min (G.dist x u) (G.dist x v)`. -/
noncomputable def edgeDist (G : SimpleGraph V) (u v x : V) : ℕ :=
  min (G.dist x u) (G.dist x v)

lemma edgeDist_def (G : SimpleGraph V) (u v x : V) :
    edgeDist G u v x = min (G.dist x u) (G.dist x v) := rfl

lemma edgeDist_le_left (G : SimpleGraph V) (u v x : V) : edgeDist G u v x ≤ G.dist x u :=
  min_le_left _ _

lemma edgeDist_le_right (G : SimpleGraph V) (u v x : V) : edgeDist G u v x ≤ G.dist x v :=
  min_le_right _ _

@[simp]
lemma edgeDist_self_left (G : SimpleGraph V) (u v : V) : edgeDist G u v u = 0 := by
  simp [edgeDist_def]

@[simp]
lemma edgeDist_self_right (G : SimpleGraph V) (u v : V) : edgeDist G u v v = 0 := by
  simp [edgeDist_def]

lemma edgeDist_adj_le (G : SimpleGraph V) {u v x y : V} (hxy : G.Adj x y)
    (_hx : G.Reachable u x) :
    edgeDist G u v y ≤ edgeDist G u v x + 1 := by
  have h1 : G.dist y u ≤ G.dist x u + 1 := by
    have htri := hxy.symm.reachable.dist_triangle_left u
    rw [SimpleGraph.dist_comm (G := G) (u := y) (v := x),
      dist_eq_one_iff_adj.mpr hxy] at htri
    omega
  have h2 : G.dist y v ≤ G.dist x v + 1 := by
    have htri := hxy.symm.reachable.dist_triangle_left v
    rw [SimpleGraph.dist_comm (G := G) (u := y) (v := x),
      dist_eq_one_iff_adj.mpr hxy] at htri
    omega
  simp only [edgeDist_def]; omega

lemma edgeDist_triangle (G : SimpleGraph V) {u v z p : V} (hzp : G.Reachable z p) :
    edgeDist G u v p ≤ edgeDist G u v z + G.dist z p := by
  have h1 : G.dist p u ≤ G.dist z u + G.dist z p := by
    have htri := hzp.symm.dist_triangle_left u
    rw [SimpleGraph.dist_comm (G := G) (u := p) (v := z)] at htri
    omega
  have h2 : G.dist p v ≤ G.dist z v + G.dist z p := by
    have htri := hzp.symm.dist_triangle_left v
    rw [SimpleGraph.dist_comm (G := G) (u := p) (v := z)] at htri
    omega
  simp only [edgeDist_def]; omega

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}

/-- Canonical first endpoint `u_j` of the `j`-th chord `(ι j).1`. -/
noncomputable def chordU (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : V :=
  (ι j).1.out.1

/-- Canonical second endpoint `v_j` of the `j`-th chord `(ι j).1`. -/
noncomputable def chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : V :=
  (ι j).1.out.2

lemma mk_chordU_chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) :
    s(chordU ι j, chordV ι j) = (ι j).1 :=
  Sym2.mk_fst_out_snd_out (ι j).1

lemma chordU_adj_chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) :
    G.Adj (chordU ι j) (chordV ι j) := by
  rw [← G.mem_edgeSet, mk_chordU_chordV]
  exact G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (ι j).2).1

lemma chordU_ne_chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) :
    chordU ι j ≠ chordV ι j :=
  (chordU_adj_chordV ι j).ne

/-- Predicate asserting that `e` is a chord with index strictly greater than `j`. -/
def IsForbiddenChord (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) (e : Sym2 V) : Prop :=
  ∃ k : Fin G.cyclomaticNumber, j < k ∧ (ι k).1 = e

end ModifiedVpFamilies

section ModifiedVpFamilyDefs

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Sym2 V)}

/-- **Odd modified V'-family** (`def:mod_vis_fams`, L2026): cycles whose largest-indexed chord
is `e_j = s(u_j, v_j)`, composed of `e_j` and shortest paths in `G` (using no chord `e_k`,
`k > j`) from `u_j` and `v_j` to an equidistant node `p` (`G.dist p u_j = G.dist p v_j`). -/
def OddVpFamily (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) (p : V) : Set G.cycleSpace :=
  { C | G.dist p (chordU ι j) = G.dist p (chordV ι j) ∧
    ∃ (P₁ : G.Walk (chordU ι j) p) (P₂ : G.Walk (chordV ι j) p)
      (hc : (P₁.append (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))).IsCycle),
      P₁.length = G.dist p (chordU ι j) ∧ P₂.length = G.dist p (chordV ι j) ∧
      (∀ e ∈ P₁.edges, ¬ IsForbiddenChord ι j e) ∧
      (∀ e ∈ P₂.edges, ¬ IsForbiddenChord ι j e) ∧
      (SimpleCycle.ofWalk (P₁.append (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))) hc).toCycleSpace = C }

/-- **Even modified V'-family** (`def:mod_vis_fams`, L2027): cycles whose largest-indexed chord
is `e_j = s(u_j, v_j)`, composed of `e_j`, an opposing edge `s(p, q)` not in `{e_k | k > j}`,
and shortest paths in `G` (using no chord `e_k`, `k > j`) from `u_j` to `p` and `v_j` to `q`,
with `p` strictly closer to `u_j`, `q` strictly closer to `v_j`, and
`G.dist p u_j = G.dist q v_j`. -/
def EvenVpFamily (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) (p q : V) : Set G.cycleSpace :=
  { C | G.dist p (chordU ι j) < G.dist p (chordV ι j) ∧
    G.dist q (chordV ι j) < G.dist q (chordU ι j) ∧
    G.dist p (chordU ι j) = G.dist q (chordV ι j) ∧
    ∃ (hpq : G.Adj p q), ¬ IsForbiddenChord ι j s(p, q) ∧
    ∃ (P₁ : G.Walk (chordU ι j) p) (P₂ : G.Walk (chordV ι j) q)
      (hc : (P₁.append (Walk.cons hpq (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)))).IsCycle),
      P₁.length = G.dist p (chordU ι j) ∧ P₂.length = G.dist q (chordV ι j) ∧
      (∀ e ∈ P₁.edges, ¬ IsForbiddenChord ι j e) ∧
      (∀ e ∈ P₂.edges, ¬ IsForbiddenChord ι j e) ∧
      (SimpleCycle.ofWalk (P₁.append (Walk.cons hpq (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)))) hc).toCycleSpace = C }

variable {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Every cycle in `OddVpFamily G ι j p` has exact length `2 * G.dist p (chordU ι j) + 1`. -/
theorem oddVpFamily_length_eq {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C : G.cycleSpace}
    (hC : C ∈ OddVpFamily G ι j p) :
    cycleLength C = 2 * G.dist p (chordU ι j) + 1 := by
  rcases hC with ⟨hdist, P₁, P₂, hc, hP1, hP2, _, _, rfl⟩
  rw [cycleLength_simpleCycle, SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_append,
    Walk.length_reverse, Walk.length_cons, Walk.length_nil, hP1, hP2, ← hdist]
  omega

/-- Every cycle in `EvenVpFamily G ι j p q` has exact length `2 * G.dist p (chordU ι j) + 2`. -/
theorem evenVpFamily_length_eq {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p q : V} {C : G.cycleSpace}
    (hC : C ∈ EvenVpFamily G ι j p q) :
    cycleLength C = 2 * G.dist p (chordU ι j) + 2 := by
  rcases hC with ⟨_, _, hdist, hpq, _, P₁, P₂, hc, hP1, hP2, _, _, rfl⟩
  rw [cycleLength_simpleCycle, SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_cons,
    Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil, hP1, hP2, ← hdist]
  omega

/-- Any two cycles in `OddVpFamily G ι j p` have equal length. -/
theorem oddVpFamily_eq_length {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVpFamily G ι j p) (h2 : C₂ ∈ OddVpFamily G ι j p) :
    cycleLength C₁ = cycleLength C₂ :=
  (oddVpFamily_length_eq h1).trans (oddVpFamily_length_eq h2).symm

/-- Any two cycles in `EvenVpFamily G ι j p q` have equal length. -/
theorem evenVpFamily_eq_length {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVpFamily G ι j p q) (h2 : C₂ ∈ EvenVpFamily G ι j p q) :
    cycleLength C₁ = cycleLength C₂ :=
  (evenVpFamily_length_eq h1).trans (evenVpFamily_length_eq h2).symm

/-- Any two cycles in `OddVpFamily G ι j p` differ by at most `2` strictly shorter cycles. -/
theorem oddVpFamily_diff_shorter {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVpFamily G ι j p) (h2 : C₂ ∈ OddVpFamily G ι j p) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ y ∈ S, cycleLength y < cycleLength C₁) ∧ C₁ = C₂ + ∑ y ∈ S, y := by
  have hlen1 := oddVpFamily_length_eq h1
  rcases h1 with ⟨hdist, P₁, P₂, hc1, hP1, hP2, _, _, rfl⟩
  rcases h2 with ⟨_, P₁', P₂', hc2, hP1', hP2', _, _, rfl⟩
  have heq1 : ((SimpleCycle.ofWalk (P₁.append (P₂.reverse.append
      (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))) hc1).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁ + walkModTwoVec P₂ + edgeModTwoVec (chordU_adj_chordV ι j).symm := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_append, walkModTwoVec_reverse,
      walkModTwoVec_cons, walkModTwoVec_nil, add_zero]
    ext e; simp only [Pi.add_apply]; ring
  have heq2 : ((SimpleCycle.ofWalk (P₁'.append (P₂'.reverse.append
      (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))) hc2).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁' + walkModTwoVec P₂' + edgeModTwoVec (chordU_adj_chordV ι j).symm := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_append, walkModTwoVec_reverse,
      walkModTwoVec_cons, walkModTwoVec_nil, add_zero]
    ext e; simp only [Pi.add_apply]; ring
  exact exists_pair_shorter_of_decomp heq1 heq2 hP1 hP1' (hP2.trans hdist.symm)
    (hP2'.trans hdist.symm) (by omega)

/-- Any two cycles in `EvenVpFamily G ι j p q` differ by at most `2` strictly shorter cycles. -/
theorem evenVpFamily_diff_shorter {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVpFamily G ι j p q) (h2 : C₂ ∈ EvenVpFamily G ι j p q) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ y ∈ S, cycleLength y < cycleLength C₁) ∧ C₁ = C₂ + ∑ y ∈ S, y := by
  have hlen1 := evenVpFamily_length_eq h1
  rcases h1 with ⟨_, _, hdist, hpq1, _, P₁, P₂, hc1, hP1, hP2, _, _, rfl⟩
  rcases h2 with ⟨_, _, _, hpq2, _, P₁', P₂', hc2, hP1', hP2', _, _, rfl⟩
  have heq1 : ((SimpleCycle.ofWalk (P₁.append (Walk.cons hpq1 (P₂.reverse.append
      (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)))) hc1).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁ + walkModTwoVec P₂ +
        (edgeModTwoVec hpq1 + edgeModTwoVec (chordU_adj_chordV ι j).symm) := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_append,
      walkModTwoVec_reverse, walkModTwoVec_cons, walkModTwoVec_nil, add_zero]
    ext e; simp only [Pi.add_apply]; ring
  have heq2 : ((SimpleCycle.ofWalk (P₁'.append (Walk.cons hpq2 (P₂'.reverse.append
      (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)))) hc2).toCycleSpace :
      G.edgeFinset → ZMod 2) =
      walkModTwoVec P₁' + walkModTwoVec P₂' +
        (edgeModTwoVec hpq1 + edgeModTwoVec (chordU_adj_chordV ι j).symm) := by
    rw [toCycleSpace_ofWalk_coe, walkModTwoVec_append, walkModTwoVec_cons, walkModTwoVec_append,
      walkModTwoVec_reverse, walkModTwoVec_cons, walkModTwoVec_nil, add_zero]
    ext e; simp only [Pi.add_apply]; ring
  exact exists_pair_shorter_of_decomp heq1 heq2 hP1 hP1' (hP2.trans hdist.symm)
    (hP2'.trans hdist.symm) (by omega)

/-- Relevance is invariant across any odd V'-family. -/
theorem oddVpFamily_mem_relevantCycles_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ OddVpFamily G ι j p) (h2 : C₂ ∈ OddVpFamily G ι j p) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  obtain ⟨S, _, hSlt, hEq⟩ := oddVpFamily_diff_shorter h1 h2
  exact mem_relevantCycles_iff_of_add_shorter (oddVpFamily_eq_length h1 h2) S hSlt hEq

/-- Relevance is invariant across any even V'-family. -/
theorem evenVpFamily_mem_relevantCycles_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p q : V} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ EvenVpFamily G ι j p q) (h2 : C₂ ∈ EvenVpFamily G ι j p q) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  obtain ⟨S, _, hSlt, hEq⟩ := evenVpFamily_diff_shorter h1 h2
  exact mem_relevantCycles_iff_of_add_shorter (evenVpFamily_eq_length h1 h2) S hSlt hEq

/-- Every cycle in `OddVpFamily G ι j p` has `(ι j).1` as its largest-indexed chord. -/
theorem oddVpFamily_largest_chord {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C : G.cycleSpace}
    (hC : C ∈ OddVpFamily G ι j p) :
    (ι j).1 ∈ cycleEdges C ∧ ∀ k : Fin G.cyclomaticNumber, (ι k).1 ∈ cycleEdges C → k ≤ j := by
  rcases hC with ⟨_, P₁, P₂, hc, _, _, hP1_forb, hP2_forb, rfl⟩
  rw [cycleEdges_simpleCycle, SimpleCycle.mem_edges_ofWalk_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Walk.edges_append, Walk.edges_append, Walk.edges_cons]
    simp [mk_chordU_chordV, Sym2.eq_swap]
  · by_contra hgt
    have hjk : j < k := lt_of_not_ge hgt
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, Walk.edges_append, Walk.edges_cons,
      Walk.edges_nil, Walk.edges_reverse] at hk
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.mem_nil_iff,
      or_false] at hk
    rcases hk with h1 | h2 | h3
    · exact hP1_forb (ι k).1 h1 ⟨k, hjk, rfl⟩
    · exact hP2_forb (ι k).1 h2 ⟨k, hjk, rfl⟩
    · have heq : (ι k).1 = (ι j).1 := by rw [h3, Sym2.eq_swap, mk_chordU_chordV]
      have hkj : k = j := ι.injective (Subtype.ext heq)
      omega

/-- Every cycle in `EvenVpFamily G ι j p q` has `(ι j).1` as its largest-indexed chord. -/
theorem evenVpFamily_largest_chord {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p q : V} {C : G.cycleSpace}
    (hC : C ∈ EvenVpFamily G ι j p q) :
    (ι j).1 ∈ cycleEdges C ∧ ∀ k : Fin G.cyclomaticNumber, (ι k).1 ∈ cycleEdges C → k ≤ j := by
  rcases hC with ⟨_, _, _, hpq, hforb_pq, P₁, P₂, hc, _, _, hP1_forb, hP2_forb, rfl⟩
  rw [cycleEdges_simpleCycle, SimpleCycle.mem_edges_ofWalk_iff]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Walk.edges_append, Walk.edges_cons, Walk.edges_append, Walk.edges_cons]
    simp [mk_chordU_chordV, Sym2.eq_swap]
  · by_contra hgt
    have hjk : j < k := lt_of_not_ge hgt
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, Walk.edges_cons, Walk.edges_append,
      Walk.edges_reverse, Walk.edges_cons, Walk.edges_nil] at hk
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.mem_nil_iff,
      or_false] at hk
    rcases hk with h1 | h2 | h3 | h4
    · exact hP1_forb (ι k).1 h1 ⟨k, hjk, rfl⟩
    · exact hforb_pq ⟨k, hjk, h2⟩
    · exact hP2_forb (ι k).1 h3 ⟨k, hjk, rfl⟩
    · have heq : (ι k).1 = (ι j).1 := by rw [h4, Sym2.eq_swap, mk_chordU_chordV]
      have hkj : k = j := ι.injective (Subtype.ext heq)
      omega

/-- **V'-family coverage theorem (`L2068`)**: every relevant cycle belongs to an odd or even
modified V'-family. -/
theorem mem_relevantCycles_exists_vpFamily (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) :
    (∃ j p, C ∈ OddVpFamily G ι j p) ∨ (∃ j p q, C ∈ EvenVpFamily G ι j p q) := by
  obtain ⟨γ, rfl⟩ := RelevantCycles.exists_simpleCycle hC
  have hex_chord : ∃ e ∈ γ.edges, e ∈ G.edgeFinset \ T := by
    by_contra hnone
    push Not at hnone
    obtain ⟨a, c, hc, hγ⟩ := γ.exists_ofWalk_eq
    have hcT : ∀ e ∈ c.edges, e ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSet := fun e he ↦ by
      rw [edgeSet_fromEdgeSet]
      have heγ : e ∈ γ.edges := by rwa [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
      have heG : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet heγ)
      have heT : e ∈ T := by
        by_contra hnotT
        exact hnone e heγ (Finset.mem_sdiff.mpr ⟨heG, hnotT⟩)
      exact ⟨heT, γ.not_isDiag_of_mem_edges heγ⟩
    exact hT.2.1 (c.transfer _ hcT) (hc.transfer hcT)
  have hidx_ne :
      (Finset.univ.filter fun k : Fin G.cyclomaticNumber ↦ (ι k).1 ∈ γ.edges).Nonempty := by
    obtain ⟨e, heγ, hediff⟩ := hex_chord
    exact ⟨ι.symm ⟨e, hediff⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heγ⟩⟩
  let j := (Finset.univ.filter fun k : Fin G.cyclomaticNumber ↦ (ι k).1 ∈ γ.edges).max' hidx_ne
  have hj_max : ∀ k : Fin G.cyclomaticNumber, j < k → (ι k).1 ∉ γ.edges := fun k hk hmem ↦
    absurd hk (not_lt_of_ge (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)))
  have hej_mem : s(chordU ι j, chordV ι j) ∈ γ.edges := by
    rw [mk_chordU_chordV]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hidx_ne)).2
  obtain ⟨hej, p₀, hc, hγc⟩ := exists_isCycle_snd_eq_of_mem_edges γ hej_mem
  let c := Walk.cons hej p₀
  have hc_len : c.length = γ.length := by rw [← hγc, SimpleCycle.length_ofWalk]
  have hp0_path : p₀.IsPath := ((Walk.cons_isCycle_iff p₀ hej).mp hc).1
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hp0_len : p₀.length + 1 = c.length := by simp [c]
  have hp0_cyc : (p₀.append (Walk.cons hej Walk.nil)).IsCycle := isCycle_append_last_edge hc
  rcases Nat.even_or_odd c.length with ⟨m, hm⟩ | ⟨k, hk⟩
  · right
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hclen : c.length = 2 * k + 2 := by omega
    have hp0_len' : p₀.length = 2 * k + 1 := by omega
    let p := p₀.getVert k
    let q := p₀.getVert (k + 1)
    let P₁ := p₀.take k
    have hP1_len : P₁.length = k := by simp [P₁, hp0_len']; omega
    obtain ⟨hpq, P₂, hdrop, hP2_len⟩ := drop_eq_cons_of_lt_length p₀ (by omega : k < p₀.length)
    have hP2_len' : P₂.length = k := by omega
    have hP1_path : P₁.IsPath := isPath_of_isSubwalk hp0_path (Walk.isSubwalk_take p₀ k)
    have hP2_path : P₂.IsPath :=
      isPath_of_isSubwalk hp0_path
        ((hdrop ▸ Walk.isSubwalk_cons _ _).trans (Walk.isSubwalk_drop p₀ k))
    have hP1_edges : ∀ e ∈ P₁.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _ ((Walk.isSubwalk_take p₀ k).edges_subset he)
    have hP2_edges : ∀ e ∈ P₂.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      have hsub : P₂.IsSubwalk p₀ :=
        (hdrop ▸ Walk.isSubwalk_cons _ _).trans (Walk.isSubwalk_drop p₀ k)
      exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _ (hsub.edges_subset he)
    have hpq_edge : s(p, q) ∈ γ.edges := by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      have hsub : (Walk.cons hpq P₂).IsSubwalk p₀ := hdrop ▸ Walk.isSubwalk_drop p₀ k
      exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _
        (hsub.edges_subset (by simp [Walk.edges_cons, p, q]))
    have hP1_dist : P₁.length = G.dist (chordU ι j) p :=
      shortest_path_of_le_half_length hC P₁ hP1_path hP1_edges
        (by rw [← hc_len, hP1_len]; omega)
    have hP2_dist : P₂.length = G.dist q (chordV ι j) :=
      shortest_path_of_le_half_length hC P₂ hP2_path hP2_edges
        (by rw [← hc_len, hP2_len']; omega)
    have hvp_path : (Walk.cons hej P₁).IsPath := by
      have hsub : Walk.cons hej P₁ = c.take (k + 1) := by
        simp [c, P₁, Walk.take_cons_eq _ _ _ (Nat.succ_ne_zero k)]
      rw [hsub]; exact isCycle_isPath_take hc (by change k + 1 < c.length; omega)
    have hvp_edges : ∀ e ∈ (Walk.cons hej P₁).edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · simp
      · exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _
          ((Walk.isSubwalk_take p₀ k).edges_subset he')
    have hvp_dist : (Walk.cons hej P₁).length = G.dist (chordV ι j) p :=
      shortest_path_of_le_half_length hC (Walk.cons hej P₁) hvp_path hvp_edges
        (by rw [Walk.length_cons, hP1_len, ← hc_len]; omega)
    have hqu_not : chordU ι j ∉ P₂.support := by
      intro hmem
      have hp0_eq := Walk.append_take_drop_eq p₀ k
      rw [hdrop] at hp0_eq
      have hnodup := hp0_path.support_nodup
      rw [← hp0_eq, Walk.support_append, Walk.support_cons, List.tail_cons] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 _ P₁.start_mem_support _ hmem rfl
    have hqu_edges : ∀ e ∈ (P₂.append (Walk.cons hej Walk.nil)).edges, e ∈ γ.edges :=
      fun e he ↦ by
        simp only [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons,
          Walk.edges_nil, List.not_mem_nil, or_false] at he
        rcases he with he' | rfl
        · exact hP2_edges e he'
        · rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]; simp
    have hqu_dist : (P₂.append (Walk.cons hej Walk.nil)).length = G.dist q (chordU ι j) :=
      shortest_path_of_le_half_length hC (P₂.append (Walk.cons hej Walk.nil))
        (isPath_append_last_edge hP2_path hej hqu_not) hqu_edges
        (by rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hP2_len', ← hc_len]; omega)
    have hp_lt : G.dist p (chordU ι j) < G.dist p (chordV ι j) := by
      rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordU ι j),
        SimpleGraph.dist_comm (G := G) (u := p) (v := chordV ι j),
        ← hP1_dist, ← hvp_dist, Walk.length_cons]
      omega
    have hq_lt : G.dist q (chordV ι j) < G.dist q (chordU ι j) := by
      rw [← hP2_dist, ← hqu_dist, Walk.length_append, Walk.length_cons, Walk.length_nil]; omega
    have hdist_eq : G.dist p (chordU ι j) = G.dist q (chordV ι j) := by
      rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordU ι j),
        ← hP1_dist, ← hP2_dist, hP1_len, hP2_len']
    have heq_walk : P₁.append (Walk.cons hpq (P₂.reverse.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))) =
        p₀.append (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil) := by
      have hrev : P₂.reverse.reverse = P₂ := Walk.reverse_reverse P₂
      rw [hrev, ← Walk.cons_append, Walk.append_assoc, ← hdrop,
        Walk.append_take_drop_eq p₀ k]
    have hcyc' : (P₁.append (Walk.cons hpq (P₂.reverse.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)))).IsCycle :=
      heq_walk.symm ▸ hp0_cyc
    refine ⟨j, p, q, hp_lt, hq_lt, hdist_eq, hpq,
      fun ⟨m, hm, hmeq⟩ ↦ hj_max m hm (hmeq ▸ hpq_edge), P₁, P₂.reverse, hcyc',
      by rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordU ι j), ← hP1_dist],
      by rw [Walk.length_reverse, ← hP2_dist],
      fun e he ⟨m, hm, hmeq⟩ ↦ hj_max m hm (hmeq ▸ hP1_edges e he),
      fun e he ⟨m, hm, hmeq⟩ ↦ hj_max m hm
        (hmeq ▸ hP2_edges e (by rwa [Walk.edges_reverse, List.mem_reverse] at he)), ?_⟩
    congr 2; ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, heq_walk, Walk.edges_append, List.mem_append,
      Walk.edges_cons, Walk.edges_nil, List.mem_singleton, ← hγc, SimpleCycle.mem_edges_ofWalk_iff,
      Walk.edges_cons, List.mem_cons]
    simp [or_comm]
  · left
    have hclen : c.length = 2 * k + 1 := by omega
    have hp0_len' : p₀.length = 2 * k := by omega
    let p := p₀.getVert k
    let P₁ := p₀.take k
    let P₂ := (p₀.drop k).reverse
    have hP1_len : P₁.length = k := by simp [P₁, hp0_len']; omega
    have hP2_len : P₂.length = k := by simp [P₂, hp0_len']; omega
    have hP1_edges : ∀ e ∈ P₁.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _ ((Walk.isSubwalk_take p₀ k).edges_subset he)
    have hP2_edges : ∀ e ∈ P₂.edges, e ∈ γ.edges := fun e he ↦ by
      rw [← hγc, SimpleCycle.mem_edges_ofWalk_iff]
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact Walk.edges_cons .. ▸ List.mem_cons_of_mem _ ((Walk.isSubwalk_drop p₀ k).edges_subset he)
    have hP1_dist : P₁.length = G.dist (chordU ι j) p :=
      shortest_path_of_le_half_length hC P₁
        (isPath_of_isSubwalk hp0_path (Walk.isSubwalk_take p₀ k))
        hP1_edges (by rw [← hc_len, hP1_len]; omega)
    have hP2_dist : P₂.length = G.dist (chordV ι j) p :=
      shortest_path_of_le_half_length hC P₂
        (isPath_of_isSubwalk hp0_path (Walk.isSubwalk_drop p₀ k)).reverse
        hP2_edges (by rw [← hc_len, hP2_len]; omega)
    have hdist_eq : G.dist p (chordU ι j) = G.dist p (chordV ι j) := by
      rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordU ι j),
        SimpleGraph.dist_comm (G := G) (u := p) (v := chordV ι j),
        ← hP1_dist, ← hP2_dist, hP1_len, hP2_len]
    have heq_walk : P₁.append (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil)) =
        p₀.append (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil) := by
      have hrev : P₂.reverse = p₀.drop k := Walk.reverse_reverse _
      rw [hrev, Walk.append_assoc, Walk.append_take_drop_eq p₀ k]
    have hcyc' : (P₁.append (P₂.reverse.append
        (Walk.cons (chordU_adj_chordV ι j).symm Walk.nil))).IsCycle :=
      heq_walk.symm ▸ hp0_cyc
    refine ⟨j, p, hdist_eq, P₁, P₂, hcyc',
      by rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordU ι j), ← hP1_dist],
      by rw [SimpleGraph.dist_comm (G := G) (u := p) (v := chordV ι j), ← hP2_dist],
      fun e he ⟨m, hm, hmeq⟩ ↦ hj_max m hm (hmeq ▸ hP1_edges e he),
      fun e he ⟨m, hm, hmeq⟩ ↦ hj_max m hm (hmeq ▸ hP2_edges e he), ?_⟩
    congr 2; ext e
    rw [SimpleCycle.mem_edges_ofWalk_iff, heq_walk, Walk.edges_append, List.mem_append,
      Walk.edges_cons, Walk.edges_nil, List.mem_singleton, ← hγc, SimpleCycle.mem_edges_ofWalk_iff,
      Walk.edges_cons, List.mem_cons]
    simp [or_comm]

end ModifiedVpFamilyDefs

end Papers.arxiv_2511_09732
