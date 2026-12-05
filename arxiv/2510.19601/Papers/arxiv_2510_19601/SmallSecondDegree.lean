module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martín Matamala, "A characterization of
   graphs of diameter two with fewer lines than vertices", arXiv:2510.19601 (v1),
   https://arxiv.org/abs/2510.19601v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19601.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Classification of Graphs with Maximum Second Degree Equal to One (arXiv:2510.19601)

Formalizes the case `d_2(x) = 1` in the proof of `\ref{t:main}`: if a finite graph `G` of
diameter `2` satisfies `|L(G)| < |V|` and has maximum second degree `d_2(x) = 1`, then `G` is
isomorphic to one of the five complete multipartite graphs `K_{1,2}`, `K_{2,2}`, `K_{1,2,2}`,
`K_6'`, or `K_8'`, and hence belongs to `\mathcal{F}`.

## Main declarations

* `claim_two_smallSecondDegree`: classification of diameter-two graphs with fewer lines than
  vertices and maximum second degree `1` into `K_{1,2}`, `K_{2,2}`, `K_{1,2,2}`, `K_6'`, or `K_8'`.
* `inExceptionFamily_of_secondDegree_eq_one`: membership in `InExceptionFamily` under the same
  hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2510.19601v1`):
  - Claim 2 (lines 111–129): `claim_two_smallSecondDegree`,
    `inExceptionFamily_of_secondDegree_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

section ModelGraph

/-- Canonical complete multipartite graph with `q` singleton parts and `p` parts of size `2`. -/
private def modelGraph (q p : ℕ) : SimpleGraph (Fin q ⊕ (Fin p × Fin 2)) where
  Adj a b := match a, b with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr (l, _), .inr (k, _) => l ≠ k
  symm := ⟨fun a b ↦ by
    rcases a with i | ⟨l, α⟩ <;> rcases b with j | ⟨k, β⟩ <;> simp [ne_comm]⟩
  loopless := ⟨fun a ↦ by rcases a with i | ⟨l, α⟩ <;> simp⟩

private lemma modelGraph_adj_inl_inl {q p : ℕ} {i j : Fin q} :
    (modelGraph q p).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

private lemma modelGraph_adj_inl_inr {q p : ℕ} {i : Fin q} {y : Fin p × Fin 2} :
    (modelGraph q p).Adj (.inl i) (.inr y) := trivial

private lemma modelGraph_adj_inr_inl {q p : ℕ} {x : Fin p × Fin 2} {j : Fin q} :
    (modelGraph q p).Adj (.inr x) (.inl j) := trivial

private lemma modelGraph_adj_inr_inr {q p : ℕ} {x y : Fin p × Fin 2} :
    (modelGraph q p).Adj (.inr x) (.inr y) ↔ x.1 ≠ y.1 := Iff.rfl

end ModelGraph

section StructuralDecomposition

private lemma adj_of_secondDegree_eq_zero {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (hu : secondDegree G u = 0) (hne : u ≠ v) : G.Adj u v := by
  by_contra hnadj
  have hv : v ∈ secondNeighbors G u := mem_secondNeighbors_iff.mpr ⟨hne.symm, hnadj⟩
  have hpos : 0 < (secondNeighbors G u).ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hv⟩
  rw [← secondDegree_def, hu] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma existsUnique_nonAdj_of_secondDegree_eq_one {V : Type*}
    {G : SimpleGraph V} {v : V} (hv : secondDegree G v = 1) :
    ∃! w : V, w ≠ v ∧ ¬ G.Adj v w := by
  rw [secondDegree_def, Set.ncard_eq_one] at hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ secondNeighbors G v := by rw [hw]; exact Set.mem_singleton w
    exact mem_secondNeighbors_iff.mp hmem
  · intro z hz
    have hmem : z ∈ secondNeighbors G v := mem_secondNeighbors_iff.mpr hz
    rw [hw, Set.mem_singleton_iff] at hmem
    exact hmem

private lemma secondDegree_partner_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hmax : ∀ y : V, secondDegree G y ≤ 1) {v w : V} (hne : w ≠ v) (hnadj : ¬ G.Adj v w) :
    secondDegree G w = 1 := by
  have hv : v ∈ secondNeighbors G w := mem_secondNeighbors_iff.mpr ⟨hne.symm, fun h ↦ hnadj h.symm⟩
  have hpos : 1 ≤ secondDegree G w := by
    rw [secondDegree_def]
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hv⟩
  exact le_antisymm (hmax w) hpos

private lemma pair_decomp_aux {V : Type*} {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ s : Finset V, s.card = n →
      (∀ v ∈ s, secondDegree G v = 1) →
      (∀ v w : V, v ∈ s → w ≠ v → ¬ G.Adj v w → w ∈ s) →
      ∃ (p : ℕ) (e : {v // v ∈ s} ≃ Fin p × Fin 2),
        ∀ a b : {v // v ∈ s}, G.Adj a.1 b.1 ↔ (e a).1 ≠ (e b).1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hdeg hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine ⟨0, Equiv.equivOfIsEmpty _ _, ?_⟩
      rintro ⟨a, ha⟩
      exact False.elim (Finset.notMem_empty a ha)
    · obtain ⟨w, ⟨hwne, hwnadj⟩, hwuniq⟩ := existsUnique_nonAdj_of_secondDegree_eq_one (hdeg v hv)
      have hw_mem : w ∈ s := hclosed v w hv hwne hwnadj
      obtain ⟨u, ⟨hune, hunadj⟩, huuniq⟩ :=
        existsUnique_nonAdj_of_secondDegree_eq_one (hdeg w hw_mem)
      have hv_eq_u : v = u := huuniq v ⟨hwne.symm, fun h ↦ hwnadj h.symm⟩
      subst u
      let s' : Finset V := (s.erase w).erase v
      have hcard' : s'.card < n := by
        have h1 : v ∈ s.erase w := Finset.mem_erase.mpr ⟨hwne.symm, hv⟩
        have h2 : s'.card + 1 = (s.erase w).card := Finset.card_erase_add_one h1
        have h3 : (s.erase w).card + 1 = s.card := Finset.card_erase_add_one hw_mem
        omega
      have hs'_sub : s' ⊆ s := (Finset.erase_subset v _).trans (Finset.erase_subset w s)
      have hdeg' : ∀ y ∈ s', secondDegree G y = 1 := fun y hy ↦ hdeg y (hs'_sub hy)
      have hclosed' : ∀ y z : V, y ∈ s' → z ≠ y → ¬ G.Adj y z → z ∈ s' := by
        intro y z hy hzy hnadj
        have hy_s : y ∈ s := hs'_sub hy
        have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
        have hyw : y ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hz_s : z ∈ s := hclosed y z hy_s hzy hnadj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hz_s⟩⟩
        · rintro rfl
          exact hyw (hwuniq y ⟨hyv, fun h ↦ hnadj h.symm⟩)
        · rintro rfl
          exact hyv (huuniq y ⟨hyw, fun h ↦ hnadj h.symm⟩)
      obtain ⟨p', e', he'⟩ := ih s'.card hcard' s' rfl hdeg' hclosed'
      have mem_s'_of : ∀ {y : V}, y ∈ s → y ≠ v → y ≠ w → y ∈ s' := fun hy hyv hyw ↦
        Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyw, hy⟩⟩
      let toFun : {y // y ∈ s} → Fin (p' + 1) × Fin 2 := fun ⟨y, hy⟩ ↦
        if hyv : y = v then (Fin.last p', 0)
        else if hyw : y = w then (Fin.last p', 1)
        else ((e' ⟨y, mem_s'_of hy hyv hyw⟩).1.castSucc, (e' ⟨y, mem_s'_of hy hyv hyw⟩).2)
      let invFun : Fin (p' + 1) × Fin 2 → {y // y ∈ s} := fun ⟨k, α⟩ ↦
        Fin.lastCases
          (match α.1 with | 0 => ⟨v, hv⟩ | _ => ⟨w, hw_mem⟩)
          (fun k' ↦ let res := e'.symm ⟨k', α⟩; ⟨res.1, hs'_sub res.2⟩)
          k
      have hleft : Function.LeftInverse invFun toFun := by
        rintro ⟨y, hy⟩
        dsimp only [toFun, invFun]
        by_cases hyv : y = v
        · subst hyv; simp
        · by_cases hyw : y = w
          · subst hyw; simp [hyv]
          · simp only [hyv, hyw, ↓reduceDIte, Fin.lastCases_castSucc]
            have hinv : e'.symm ((e' ⟨y, mem_s'_of hy hyv hyw⟩).1,
                (e' ⟨y, mem_s'_of hy hyv hyw⟩).2) = ⟨y, mem_s'_of hy hyv hyw⟩ := by
              rw [Prod.mk.eta, e'.symm_apply_apply]
            exact Subtype.ext (congrArg (Subtype.val : {y // y ∈ s'} → V) hinv)
      have hright : Function.RightInverse invFun toFun := by
        rintro ⟨k, α⟩
        dsimp only [toFun, invFun]
        refine Fin.lastCases ?_ ?_ k
        · fin_cases α
          · simp
          · simp [hwne]
        · intro k'
          simp only [Fin.lastCases_castSucc]
          have hmem' := (e'.symm ⟨k', α⟩).2
          have hyv : (e'.symm ⟨k', α⟩).1 ≠ v := (Finset.mem_erase.mp hmem').1
          have hyw : (e'.symm ⟨k', α⟩).1 ≠ w :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hmem').2).1
          simp only [hyv, hyw, ↓reduceDIte]
          have hsub : (⟨(e'.symm ⟨k', α⟩).1, mem_s'_of (hs'_sub hmem') hyv hyw⟩ :
                {y // y ∈ s'}) = e'.symm ⟨k', α⟩ := Subtype.ext rfl
          rw [hsub, e'.apply_symm_apply]
      let e : {y // y ∈ s} ≃ Fin (p' + 1) × Fin 2 := ⟨toFun, invFun, hleft, hright⟩
      refine ⟨p' + 1, e, ?_⟩
      have hto_v : (toFun ⟨v, hv⟩).1 = Fin.last p' := by simp [toFun]
      have hto_w : (toFun ⟨w, hw_mem⟩).1 = Fin.last p' := by simp [toFun, hwne]
      have hto_other : ∀ {y : V} (hy : y ∈ s) (hyv : y ≠ v) (hyw : y ≠ w),
          (toFun ⟨y, hy⟩).1 = (e' ⟨y, mem_s'_of hy hyv hyw⟩).1.castSucc := by
        intro y hy hyv hyw
        simp [toFun, hyv, hyw]
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      change G.Adj a b ↔ (toFun ⟨a, ha⟩).1 ≠ (toFun ⟨b, hb⟩).1
      by_cases hav : a = v
      · rw [show (⟨a, ha⟩ : {y // y ∈ s}) = ⟨v, hv⟩ from Subtype.ext hav, hto_v]
        by_cases hbv : b = v
        · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨v, hv⟩ from Subtype.ext hbv, hto_v, hav, hbv]
          simp
        · by_cases hbw : b = w
          · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨w, hw_mem⟩ from Subtype.ext hbw, hto_w,
              hav, hbw]
            simp [hwnadj]
          · rw [hto_other hb hbv hbw]
            have hadj : G.Adj a b := by
              by_contra hn
              exact hbw (hwuniq b ⟨hbv, hav ▸ hn⟩)
            simp [hadj, (Fin.castSucc_lt_last _).ne.symm]
      · by_cases haw : a = w
        · rw [show (⟨a, ha⟩ : {y // y ∈ s}) = ⟨w, hw_mem⟩ from Subtype.ext haw, hto_w]
          by_cases hbv : b = v
          · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨v, hv⟩ from Subtype.ext hbv, hto_v,
              haw, hbv]
            have hnwv : ¬ G.Adj w v := fun h ↦ hwnadj h.symm
            simp [hnwv]
          · by_cases hbw : b = w
            · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨w, hw_mem⟩ from Subtype.ext hbw, hto_w,
                haw, hbw]
              simp
            · rw [hto_other hb hbv hbw]
              have hadj : G.Adj a b := by
                by_contra hn
                exact hbv (huuniq b ⟨hbw, haw ▸ hn⟩)
              simp [hadj, (Fin.castSucc_lt_last _).ne.symm]
        · rw [hto_other ha hav haw]
          by_cases hbv : b = v
          · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨v, hv⟩ from Subtype.ext hbv, hto_v]
            have hadj : G.Adj a b := by
              by_contra hn
              exact haw (hwuniq a ⟨hav, fun h ↦ hn (hbv ▸ h.symm)⟩)
            simp [hadj, (Fin.castSucc_lt_last _).ne]
          · by_cases hbw : b = w
            · rw [show (⟨b, hb⟩ : {y // y ∈ s}) = ⟨w, hw_mem⟩ from Subtype.ext hbw, hto_w]
              have hadj : G.Adj a b := by
                by_contra hn
                exact hav (huuniq a ⟨haw, fun h ↦ hn (hbw ▸ h.symm)⟩)
              simp [hadj, (Fin.castSucc_lt_last _).ne]
            · rw [hto_other hb hbv hbw]
              simp only [ne_eq, Fin.castSucc_inj]
              exact he' ⟨a, mem_s'_of ha hav haw⟩ ⟨b, mem_s'_of hb hbv hbw⟩

private lemma exists_iso_modelGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hmax : ∀ y : V, secondDegree G y ≤ 1) {x : V} (hx1 : secondDegree G x = 1) :
    ∃ (q p : ℕ), 1 ≤ p ∧ Nonempty (G ≃g modelGraph q p) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let uFin : Finset V := Finset.univ.filter (fun u ↦ secondDegree G u = 0)
  let wFin : Finset V := Finset.univ.filter (fun v ↦ secondDegree G v = 1)
  have hw_deg : ∀ v ∈ wFin, secondDegree G v = 1 := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hw_closed : ∀ v w : V, v ∈ wFin → w ≠ v → ¬ G.Adj v w → w ∈ wFin := fun v w _ hne hn ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, secondDegree_partner_eq_one hmax hne hn⟩
  obtain ⟨p, eW, heW⟩ := pair_decomp_aux wFin.card wFin rfl hw_deg hw_closed
  have hp_pos : 1 ≤ p := by
    have hx_mem : x ∈ wFin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
    have hcard_pos : 0 < Fintype.card {v // v ∈ wFin} :=
      Fintype.card_pos_iff.mpr ⟨⟨x, hx_mem⟩⟩
    rw [Fintype.card_congr eW, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_pos
    omega
  let q := uFin.card
  let eU : {u // u ∈ uFin} ≃ Fin q := Fintype.equivFinOfCardEq (Fintype.card_coe uFin)
  have hu_mem : ∀ {y : V}, secondDegree G y = 0 → y ∈ uFin := fun {y} hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  have hw_mem : ∀ {y : V}, secondDegree G y ≠ 0 → y ∈ wFin := fun {y} hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, by have := hmax y; omega⟩
  let toFun : V → Fin q ⊕ (Fin p × Fin 2) := fun y ↦
    if hy : secondDegree G y = 0 then .inl (eU ⟨y, hu_mem hy⟩)
    else .inr (eW ⟨y, hw_mem hy⟩)
  let invFun : Fin q ⊕ (Fin p × Fin 2) → V := fun
    | .inl i => (eU.symm i).1
    | .inr z => (eW.symm z).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    dsimp only [toFun, invFun]
    split_ifs with hy
    · exact congrArg Subtype.val (eU.symm_apply_apply ⟨y, hu_mem hy⟩)
    · exact congrArg Subtype.val (eW.symm_apply_apply ⟨y, hw_mem hy⟩)
  have hright : Function.RightInverse invFun toFun := by
    rintro (i | z)
    · dsimp only [toFun, invFun]
      have hi0 : secondDegree G (eU.symm i).1 = 0 :=
        (Finset.mem_filter.mp (eU.symm i).2).2
      simp only [hi0, ↓reduceDIte]
      have hsub : (⟨(eU.symm i).1, hu_mem hi0⟩ : {u // u ∈ uFin}) = eU.symm i := Subtype.ext rfl
      rw [hsub, eU.apply_symm_apply]
    · dsimp only [toFun, invFun]
      have hz1 : secondDegree G (eW.symm z).1 = 1 :=
        (Finset.mem_filter.mp (eW.symm z).2).2
      have hzne : secondDegree G (eW.symm z).1 ≠ 0 := by omega
      simp only [hzne, ↓reduceDIte]
      have hsub : (⟨(eW.symm z).1, hw_mem hzne⟩ : {v // v ∈ wFin}) = eW.symm z := Subtype.ext rfl
      rw [hsub, eW.apply_symm_apply]
  refine ⟨q, p, hp_pos, ⟨⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩⟩⟩
  intro a b
  change (modelGraph q p).Adj (toFun a) (toFun b) ↔ G.Adj a b
  dsimp only [toFun]
  by_cases ha : secondDegree G a = 0 <;> by_cases hb : secondDegree G b = 0
  · simp only [ha, hb, ↓reduceDIte, modelGraph_adj_inl_inl]
    constructor
    · intro hne
      apply adj_of_secondDegree_eq_zero ha
      rintro rfl
      exact hne rfl
    · intro hadj heq
      have hsub : (⟨a, hu_mem ha⟩ : {u // u ∈ uFin}) = ⟨b, hu_mem hb⟩ := eU.injective heq
      exact G.ne_of_adj hadj (congrArg Subtype.val hsub)
  · simp only [ha, hb, ↓reduceDIte]
    change True ↔ G.Adj a b
    rw [true_iff]
    apply adj_of_secondDegree_eq_zero ha
    rintro rfl
    exact hb ha
  · simp only [ha, hb, ↓reduceDIte]
    change True ↔ G.Adj a b
    rw [true_iff]
    exact (adj_of_secondDegree_eq_zero hb (fun (h : b = a) ↦ ha (h ▸ hb))).symm
  · simp only [ha, hb, ↓reduceDIte, modelGraph_adj_inr_inr]
    exact (heW ⟨a, hw_mem ha⟩ ⟨b, hw_mem hb⟩).symm

end StructuralDecomposition

section SmallModelCases

private lemma modelGraph_zero_one_not_connected : ¬ (modelGraph 0 1).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn (.inr (0, 0)) (.inr (0, 1))
  cases p with
  | @cons _ v _ hadj _ =>
    rcases v with i | ⟨l, _⟩
    · exact Fin.elim0 i
    · have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      exact (modelGraph_adj_inr_inr.mp hadj) rfl

private lemma modelGraph_one_one_iso : Nonempty (modelGraph 1 1 ≃g k12Graph) := by
  let e : Fin 1 ⊕ (Fin 1 × Fin 2) ≃ Fin 1 ⊕ Fin 2 :=
    { toFun := fun
        | .inl i => .inl i
        | .inr (_, j) => .inr j
      invFun := fun
        | .inl i => .inl i
        | .inr j => .inr (0, j)
      left_inv := by
        rintro (i | ⟨l, j⟩)
        · rfl
        · have hl : l = 0 := Subsingleton.elim l 0
          subst hl; rfl
      right_inv := by rintro (i | j) <;> rfl }
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rcases a with i | ⟨l, α⟩ <;> rcases b with j | ⟨k, β⟩
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [e, completeBipartiteGraph]
  · simp [e, completeBipartiteGraph, modelGraph_adj_inl_inr]
  · simp [e, completeBipartiteGraph, modelGraph_adj_inr_inl]
  · have hl : l = 0 := Subsingleton.elim l 0
    have hk : k = 0 := Subsingleton.elim k 0
    subst hl; subst hk
    simp [e, completeBipartiteGraph, modelGraph_adj_inr_inr]

private lemma modelGraph_zero_two_iso : Nonempty (modelGraph 0 2 ≃g k22Graph) := by
  let e : Fin 0 ⊕ (Fin 2 × Fin 2) ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun
        | .inl i => Fin.elim0 i
        | .inr (0, j) => .inl j
        | .inr (1, j) => .inr j
      invFun := fun
        | .inl j => .inr (0, j)
        | .inr j => .inr (1, j)
      left_inv := by
        rintro (i | ⟨l, j⟩)
        · exact Fin.elim0 i
        · fin_cases l <;> rfl
      right_inv := by rintro (j | j) <;> rfl }
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rcases a with i | ⟨l, α⟩
  · exact Fin.elim0 i
  · rcases b with j | ⟨k, β⟩
    · exact Fin.elim0 j
    · fin_cases l <;> fin_cases k <;>
        simp [e, completeBipartiteGraph, modelGraph_adj_inr_inr]

private lemma modelGraph_one_two_iso : Nonempty (modelGraph 1 2 ≃g k122Graph) := by
  let e : Fin 1 ⊕ (Fin 2 × Fin 2) ≃ Σ i : Fin 3, k122Part i :=
    { toFun := fun
        | .inl i => ⟨0, i⟩
        | .inr (0, j) => ⟨1, j⟩
        | .inr (1, j) => ⟨2, j⟩
      invFun := fun
        | ⟨0, i⟩ => .inl i
        | ⟨1, j⟩ => .inr (0, j)
        | ⟨2, j⟩ => .inr (1, j)
      left_inv := by
        rintro (i | ⟨l, j⟩)
        · rfl
        · fin_cases l <;> rfl
      right_inv := by
        rintro ⟨i, j⟩
        fin_cases i <;> rfl }
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rcases a with i | ⟨l, α⟩ <;> rcases b with j | ⟨k, β⟩
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [e]
  · fin_cases k <;> simp [e, comap_adj, modelGraph_adj_inl_inr]
  · fin_cases l <;> simp [e, comap_adj, modelGraph_adj_inr_inl]
  · fin_cases l <;> fin_cases k <;> simp [e, comap_adj, modelGraph_adj_inr_inr]

private lemma modelGraph_zero_iso_completeTwoPart (p : ℕ) :
    Nonempty (modelGraph 0 p ≃g completeTwoPartGraph p) := by
  let e : Fin 0 ⊕ (Fin p × Fin 2) ≃ Fin p × Fin 2 :=
    { toFun := fun
        | .inl i => Fin.elim0 i
        | .inr x => x
      invFun := .inr
      left_inv := by
        rintro (i | x)
        · exact Fin.elim0 i
        · rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rcases a with i | ⟨l, α⟩
  · exact Fin.elim0 i
  · rcases b with j | ⟨k, β⟩
    · exact Fin.elim0 j
    · rw [completeEquipartiteGraph_adj]
      exact modelGraph_adj_inr_inr (q := 0)

end SmallModelCases

section LineCounting

private lemma graphLine_modelGraph_inl_inl {q p : ℕ} (hdiam : (modelGraph q p).diam = 2)
    {i j : Fin q} (hij : i ≠ j) :
    graphLine (modelGraph q p) (.inl i) (.inl j) = {.inl i, .inl j} := by
  have hadj : (modelGraph q p).Adj (.inl i) (.inl j) := hij
  rw [graphLine_eq_of_adj hdiam hadj]
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  rcases z with m | ⟨m, γ⟩
  · simp only [modelGraph_adj_inl_inl, Sum.inl.injEq]
    tauto
  · simp [modelGraph_adj_inl_inr]

private lemma graphLine_modelGraph_inl_inr {q p : ℕ} (hdiam : (modelGraph q p).diam = 2)
    (i : Fin q) (l : Fin p) (α : Fin 2) :
    graphLine (modelGraph q p) (.inl i) (.inr (l, α)) = {.inl i, .inr (l, 0), .inr (l, 1)} := by
  have hadj : (modelGraph q p).Adj (.inl i) (.inr (l, α)) := modelGraph_adj_inl_inr
  rw [graphLine_eq_of_adj hdiam hadj]
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  rcases z with m | ⟨m, γ⟩
  · simp only [modelGraph_adj_inl_inl, modelGraph_adj_inr_inl, Sum.inl.injEq]
    tauto
  · simp only [modelGraph_adj_inl_inr, modelGraph_adj_inr_inr, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, false_or, true_and]
    fin_cases γ <;> simp <;> tauto

private lemma graphLine_modelGraph_inr_same {q p : ℕ} (hdiam : (modelGraph q p).diam = 2)
    (l : Fin p) :
    graphLine (modelGraph q p) (.inr (l, 0)) (.inr (l, 1)) = Set.univ := by
  have hne : (Sum.inr (l, (0 : Fin 2)) : Fin q ⊕ (Fin p × Fin 2)) ≠ .inr (l, 1) := by simp
  have hnadj : ¬ (modelGraph q p).Adj (.inr (l, 0)) (.inr (l, 1)) := by
    simp [modelGraph_adj_inr_inr]
  rw [graphLine_eq_of_not_adj hdiam hne hnadj]
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff,
    mem_neighborSet, Set.mem_univ, iff_true]
  rcases z with m | ⟨m, γ⟩
  · exact Or.inr ⟨modelGraph_adj_inr_inl, modelGraph_adj_inr_inl⟩
  · by_cases hm : m = l
    · subst hm; fin_cases γ <;> [exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl)]
    · exact Or.inr ⟨modelGraph_adj_inr_inr.mpr (Ne.symm hm),
        modelGraph_adj_inr_inr.mpr (Ne.symm hm)⟩

private lemma graphLine_modelGraph_inr_diff {q p : ℕ} (hdiam : (modelGraph q p).diam = 2)
    {l k : Fin p} (hlk : l ≠ k) :
    graphLine (modelGraph q p) (.inr (l, 0)) (.inr (k, 0)) =
      {.inr (l, 0), .inr (l, 1), .inr (k, 0), .inr (k, 1)} := by
  have hadj : (modelGraph q p).Adj (.inr (l, 0)) (.inr (k, 0)) := hlk
  rw [graphLine_eq_of_adj hdiam hadj]
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff,
    mem_neighborSet]
  rcases z with m | ⟨m, γ⟩
  · simp [modelGraph_adj_inr_inl]
  · simp only [modelGraph_adj_inr_inr, Sum.inr.injEq, Prod.mk.injEq]
    rcases eq_or_ne m l with rfl | hml <;> rcases eq_or_ne m k with rfl | hmk
    · exact absurd rfl hlk
    · fin_cases γ <;> simp [hlk, hlk.symm]
    · fin_cases γ <;> simp [hlk, hlk.symm]
    · fin_cases γ <;> simp [hml, hmk, hml.symm, hmk.symm]

private lemma lineCount_ineq_of_modelGraph {q p : ℕ} (hp : 1 ≤ p)
    (hdiam : (modelGraph q p).diam = 2)
    (hlines : (lineSet (modelGraph q p)).ncard < Fintype.card (Fin q ⊕ (Fin p × Fin 2)))
    (hpq10 : ¬ (p = 1 ∧ q = 0)) (hpq11 : ¬ (p = 1 ∧ q = 1)) (hpq20 : ¬ (p = 2 ∧ q = 0)) :
    1 + q.choose 2 + q * p + p.choose 2 ≤ 2 * p + q - 1 := by
  classical
  let Vm := Fin q ⊕ (Fin p × Fin 2)
  let H := modelGraph q p
  let f2 : Finset (Fin q) → Set Vm := fun s ↦ Sum.inl '' (s : Set (Fin q))
  let f3 : Fin q × Fin p → Set Vm := fun x ↦ {.inl x.1, .inr (x.2, 0), .inr (x.2, 1)}
  let f4 : Finset (Fin p) → Set Vm := fun s ↦ Sum.inr '' ((s : Set (Fin p)) ×ˢ Set.univ)
  let fam1 : Finset (Set Vm) := {Set.univ}
  let fam2 : Finset (Set Vm) := ((Finset.univ : Finset (Fin q)).powersetCard 2).image f2
  let fam3 : Finset (Set Vm) :=
    ((Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin p))).image f3
  let fam4 : Finset (Set Vm) := ((Finset.univ : Finset (Fin p)).powersetCard 2).image f4
  have hf2_inj : Function.Injective f2 := by
    intro s₁ s₂ heq
    ext i
    have hmem : (Sum.inl i : Vm) ∈ f2 s₁ ↔ (Sum.inl i : Vm) ∈ f2 s₂ := by rw [heq]
    simpa [f2] using hmem
  have hf3_inj : Function.Injective f3 := by
    rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq
    have hi : (Sum.inl i₁ : Vm) ∈ f3 (i₂, l₂) := by rw [← heq]; simp [f3]
    have hl : (Sum.inr (l₁, 0) : Vm) ∈ f3 (i₂, l₂) := by rw [← heq]; simp [f3]
    simp only [f3, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, false_or, or_false] at hi hl
    rcases hl with ⟨hl', _⟩ | ⟨hl', _⟩ <;> exact Prod.ext hi hl'
  have hf4_inj : Function.Injective f4 := by
    intro s₁ s₂ heq
    ext l
    have hmem : (Sum.inr (l, 0) : Vm) ∈ f4 s₁ ↔ (Sum.inr (l, 0) : Vm) ∈ f4 s₂ := by rw [heq]
    simpa [f4] using hmem
  have hcard1 : fam1.card = 1 := Finset.card_singleton _
  have hcard2 : fam2.card = q.choose 2 := by
    rw [Finset.card_image_of_injective _ hf2_inj, Finset.card_powersetCard, Finset.card_fin]
  have hcard3 : fam3.card = q * p := by
    rw [Finset.card_image_of_injective _ hf3_inj, Finset.card_product, Finset.card_fin,
      Finset.card_fin]
  have hcard4 : fam4.card = p.choose 2 := by
    rw [Finset.card_image_of_injective _ hf4_inj, Finset.card_powersetCard, Finset.card_fin]
  have hsz1 : ∀ L ∈ fam1, L ∈ lineSet H ∧ L.ncard = q + 2 * p := by
    rintro L hL
    rw [Finset.mem_singleton.mp hL]
    refine ⟨?_, ?_⟩
    · let l₀ : Fin p := ⟨0, hp⟩
      rw [← graphLine_modelGraph_inr_same hdiam l₀]
      exact graphLine_mem_lineSet (by simp)
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm p 2]
  have hsz2 : ∀ L ∈ fam2, L ∈ lineSet H ∧ L.ncard = 2 := by
    intro L hL
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs2
    refine ⟨?_, ?_⟩
    · have himg : f2 {i, j} = graphLine H (.inl i) (.inl j) := by
        rw [graphLine_modelGraph_inl_inl hdiam hij]
        ext z
        simp only [f2, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨i, Or.inl rfl, rfl⟩
          · exact ⟨j, Or.inr rfl, rfl⟩
      rw [himg]
      exact graphLine_mem_lineSet (fun h ↦ hij (Sum.inl.inj h))
    · rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset, hs2]
  have hsz3 : ∀ L ∈ fam3, L ∈ lineSet H ∧ L.ncard = 3 := by
    intro L hL
    obtain ⟨⟨i, l⟩, _, rfl⟩ := Finset.mem_image.mp hL
    refine ⟨?_, ?_⟩
    · dsimp only [f3]
      rw [← graphLine_modelGraph_inl_inr hdiam i l 0]
      exact graphLine_mem_lineSet (by simp)
    · dsimp only [f3]
      have hne01 : (Sum.inr (l, (0 : Fin 2)) : Vm) ∉ ({Sum.inr (l, 1)} : Set Vm) := by
        simp only [Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, true_and]
        decide
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem hne01,
        Set.ncard_singleton]
  have hsz4 : ∀ L ∈ fam4, L ∈ lineSet H ∧ L.ncard = 4 ∧ 2 ≤ p := by
    intro L hL
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL
    have hs_sub : s ⊆ Finset.univ := (Finset.mem_powersetCard.mp hs).1
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have hp2 : 2 ≤ p := by simpa [hs2] using Finset.card_le_card hs_sub
    obtain ⟨l, k, hlk, rfl⟩ := Finset.card_eq_two.mp hs2
    refine ⟨?_, ?_, hp2⟩
    · have himg : f4 {l, k} = graphLine H (.inr (l, 0)) (.inr (k, 0)) := by
        rw [graphLine_modelGraph_inr_diff hdiam hlk]
        ext z
        rcases z with m | ⟨m, γ⟩
        · simp [f4]
        · simp only [f4, Set.mem_image, Set.mem_prod, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
          constructor
          · rintro ⟨⟨m', β⟩, hm', h⟩
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj h)
            fin_cases β <;> rcases hm' with rfl | rfl <;> simp
          · rintro (h | h | h | h)
            · exact ⟨(l, 0), Or.inl rfl, h.symm⟩
            · exact ⟨(l, 1), Or.inl rfl, h.symm⟩
            · exact ⟨(k, 0), Or.inr rfl, h.symm⟩
            · exact ⟨(k, 1), Or.inr rfl, h.symm⟩
      rw [himg]
      exact graphLine_mem_lineSet (fun h ↦ hlk (Prod.ext_iff.mp (Sum.inr.inj h)).1)
    · have hprod : ((({l, k} : Finset (Fin p)) : Set (Fin p)) ×ˢ (Set.univ : Set (Fin 2))) =
          ((({l, k} : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin 2)) :
            Finset (Fin p × Fin 2)) : Set (Fin p × Fin 2)) := by
        ext x; simp
      dsimp only [f4]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective, hprod, Set.ncard_coe_finset,
        Finset.card_product, hs2, Finset.card_fin]
  have hge4 : 4 ≤ q + 2 * p := by
    by_cases hp1 : p = 1
    · have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with hq0 | hq1
        · exact hpq10 ⟨hp1, hq0⟩
        · exact hpq11 ⟨hp1, hq1⟩
      omega
    · omega
  have hdisj12 : Disjoint fam1 fam2 := Finset.disjoint_left.mpr fun L h1 h2 ↦ by
    have := (hsz1 L h1).2; have := (hsz2 L h2).2; omega
  have hdisj13 : Disjoint fam1 fam3 := Finset.disjoint_left.mpr fun L h1 h3 ↦ by
    have := (hsz1 L h1).2; have := (hsz3 L h3).2; omega
  have hdisj14 : Disjoint fam1 fam4 := Finset.disjoint_left.mpr fun L h1 h4 ↦ by
    obtain ⟨_, hc4, hp2⟩ := hsz4 L h4
    have hc1 := (hsz1 L h1).2
    have hge5 : 5 ≤ q + 2 * p := by
      by_cases hp2' : p = 2
      · have hq1 : 1 ≤ q := by
          by_contra hlt
          have hq0 : q = 0 := by omega
          exact hpq20 ⟨hp2', hq0⟩
        omega
      · omega
    omega
  have hdisj23 : Disjoint fam2 fam3 := Finset.disjoint_left.mpr fun L h2 h3 ↦ by
    have := (hsz2 L h2).2; have := (hsz3 L h3).2; omega
  have hdisj24 : Disjoint fam2 fam4 := Finset.disjoint_left.mpr fun L h2 h4 ↦ by
    have := (hsz2 L h2).2; have := (hsz4 L h4).2.1; omega
  have hdisj34 : Disjoint fam3 fam4 := Finset.disjoint_left.mpr fun L h3 h4 ↦ by
    have := (hsz3 L h3).2; have := (hsz4 L h4).2.1; omega
  let fam := fam1 ∪ fam2 ∪ fam3 ∪ fam4
  have hfam_sub : (fam : Set (Set Vm)) ⊆ lineSet H := by
    intro L hL
    simp only [fam, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hL
    rcases hL with ((h1 | h2) | h3) | h4
    · exact (hsz1 L h1).1
    · exact (hsz2 L h2).1
    · exact (hsz3 L h3).1
    · exact (hsz4 L h4).1
  have hfam_card : fam.card = 1 + q.choose 2 + q * p + p.choose 2 := by
    have d123 : Disjoint (fam1 ∪ fam2) fam3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    have d1234 : Disjoint (fam1 ∪ fam2 ∪ fam3) fam4 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj14, hdisj24⟩, hdisj34⟩
    rw [Finset.card_union_of_disjoint d1234, Finset.card_union_of_disjoint d123,
      Finset.card_union_of_disjoint hdisj12, hcard1, hcard2, hcard3, hcard4]
  have hle_ncard : fam.card ≤ (lineSet (modelGraph q p)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hfam_sub (Set.toFinite _)
  have hcard_Vm : Fintype.card (Fin q ⊕ (Fin p × Fin 2)) = q + 2 * p := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm p 2]
  rw [hcard_Vm] at hlines
  omega

end LineCounting

section ArithmeticConclusion

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) (n - 1)
    · have hsub : (n - 1) % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hsub) n
  exact Nat.mul_div_cancel' hdvd

private lemma arithmetic_bound {q p : ℕ} (hp : 1 ≤ p) (hpq10 : ¬ (p = 1 ∧ q = 0))
    (hpq11 : ¬ (p = 1 ∧ q = 1)) (hpq20 : ¬ (p = 2 ∧ q = 0))
    (hineq : 1 + q.choose 2 + q * p + p.choose 2 ≤ 2 * p + q - 1) :
    (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 0) ∨ (p = 4 ∧ q = 0) := by
  have hmul : 2 + q * (q - 1) + 2 * (q * p) + p * (p - 1) ≤ 2 * (2 * p + q - 1) := by
    have h1 := two_mul_choose_two q
    have h2 := two_mul_choose_two p
    omega
  have hq_le : q ≤ 1 := by
    by_contra hlt
    have hq2 : 2 ≤ q := by omega
    have hle1 : 2 * (2 * p + (q - 1)) ≤ q * (2 * p + (q - 1)) :=
      Nat.mul_le_mul_right (2 * p + (q - 1)) hq2
    have hmul_id : q * (2 * p + (q - 1)) = 2 * (q * p) + q * (q - 1) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    have hsub_id : 2 * p + q - 1 = 2 * p + (q - 1) := by omega
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with rfl | rfl
  · have hq0 : 2 + p * (p - 1) ≤ 2 * (2 * p - 1) := by omega
    have hp_le : p ≤ 4 := by
      by_contra hlt
      have hp5 : 5 ≤ p := by omega
      have h4le : 4 ≤ p - 1 := by omega
      have hprod : 4 * p ≤ p * (p - 1) := by
        calc
          4 * p = p * 4 := Nat.mul_comm 4 p
          _ ≤ p * (p - 1) := Nat.mul_le_mul_left p h4le
      omega
    have hp34 : p = 3 ∨ p = 4 := by omega
    rcases hp34 with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · have hq1 : 2 + 2 * p + p * (p - 1) ≤ 4 * p := by omega
    have hp_le : p ≤ 2 := by
      by_contra hlt
      have hp3 : 3 ≤ p := by omega
      have h2le : 2 ≤ p - 1 := by omega
      have hprod : 2 * p ≤ p * (p - 1) := by
        calc
          2 * p = p * 2 := Nat.mul_comm 2 p
          _ ≤ p * (p - 1) := Nat.mul_le_mul_left p h2le
      omega
    have hp2 : p = 2 := by omega
    exact Or.inl ⟨hp2, rfl⟩

end ArithmeticConclusion

/-- Classification of diameter-two graphs with fewer lines than vertices and maximum second
degree equal to `1`: such a graph is isomorphic to `K_{1,2}`, `K_{2,2}`, `K_{1,2,2}`, `K_6'`,
or `K_8'`. -/
theorem claim_two_smallSecondDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (hx1 : secondDegree G x = 1) :
    Nonempty (G ≃g k12Graph) ∨
    Nonempty (G ≃g k22Graph) ∨
    Nonempty (G ≃g k122Graph) ∨
    Nonempty (G ≃g completeTwoPartGraph 3) ∨
    Nonempty (G ≃g completeTwoPartGraph 4) := by
  have hmax : ∀ y : V, secondDegree G y ≤ 1 := fun y ↦ (hx_max y).trans_eq hx1
  obtain ⟨q, p, hp, ⟨e⟩⟩ := exists_iso_modelGraph hmax hx1
  have hdiam : (modelGraph q p).diam = 2 := (Iso.diam_eq e).trans hG
  have hconn : (modelGraph q p).Connected := (ediam_eq_two_props hdiam).1
  have hlines' : (lineSet (modelGraph q p)).ncard < Fintype.card (Fin q ⊕ (Fin p × Fin 2)) := by
    rw [Iso.ncard_lineSet_eq e, ← Fintype.card_congr e.toEquiv]
    exact hlines
  have hpq10 : ¬ (p = 1 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩
    exact modelGraph_zero_one_not_connected hconn
  by_cases hpq11 : p = 1 ∧ q = 1
  · rcases hpq11 with ⟨rfl, rfl⟩
    exact Or.inl ⟨e.trans modelGraph_one_one_iso.some⟩
  by_cases hpq20 : p = 2 ∧ q = 0
  · rcases hpq20 with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨e.trans modelGraph_zero_two_iso.some⟩)
  have hineq := lineCount_ineq_of_modelGraph hp hdiam hlines' hpq10 hpq11 hpq20
  rcases arithmetic_bound hp hpq10 hpq11 hpq20 hineq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨e.trans modelGraph_one_two_iso.some⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans (modelGraph_zero_iso_completeTwoPart 3).some⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans (modelGraph_zero_iso_completeTwoPart 4).some⟩)))

/-- Under the hypotheses of `claim_two_smallSecondDegree`, `G` belongs to `InExceptionFamily`. -/
theorem inExceptionFamily_of_secondDegree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.diam = 2) (hlines : (lineSet G).ncard < Fintype.card V)
    {x : V} (hx_max : ∀ y : V, secondDegree G y ≤ secondDegree G x)
    (hx1 : secondDegree G x = 1) :
    InExceptionFamily G := by
  rw [inExceptionFamily_iff]
  rcases claim_two_smallSecondDegree hG hlines hx_max hx1 with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

end Papers.arxiv_2510_19601
