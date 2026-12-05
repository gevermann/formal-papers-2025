module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2511_16799.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Non-Simultaneous Labeled Histories for Specific Topologies

This module formalizes Section 3.1.2 of Dickey and Rosenberg (`arXiv:2511.16799v1`), establishing
the multinomial recurrence and closed-form factorial-product formula for the number $N(T)$ of
non-simultaneous labeled histories of a specific rooted topology $T$.

## Main declarations

- `card_fiberTags`, `labeledHistoryNodeEquiv`, `numLabeledHistories_node`: multinomial fiber
  counting lemma, explicit decomposition of `LabeledHistory (.node k children)`, and the node
  recurrence for `numLabeledHistories`.
- `numLabeledHistories_eq_multinomial_paddedSubtree`, `numLabeledHistories_binaryNode`: Equation
  (1) in terms of padded subtrees $s(T)$ and binary specialization.
- `prod_subtreeAt_numInternal_pos`, `numLabeledHistories_mul_prod_numInternal`,
  `numLabeledHistories_eq_factorial_div`: Proposition 2.
- `numInternal_eq_div_of_isStrictlyRFurcating`,
  `numLabeledHistories_mul_prod_of_isStrictlyRFurcating`,
  `numLabeledHistories_eq_div_of_isStrictlyRFurcating`: Equation (2).

## Source correspondence

Corresponds to Section 3.1.2 of Emily H. Dickey and Noah A. Rosenberg, *Labeled histories and
maximally probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`,
`mainForArxiv.tex`, lines 159–185), including Equation (1),
Proposition 2, and Equation (2). All
results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti PhylogeneticTree

/-! ### 1. Multinomial Fiber Counting and Node Recurrence for `LabeledHistory` -/

private abbrev FinsetTags {ι : Type*} [DecidableEq ι] (n : ℕ) (s : Finset ι) (w : ι → ℕ) :
    Type _ :=
  {tag : Fin n → ι //
    (∀ x, tag x ∈ s) ∧ ∀ i ∈ s, (Finset.univ.filter fun x ↦ tag x = i).card = w i}

private noncomputable instance instFintypeFinsetTags {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (s : Finset ι) (w : ι → ℕ) : Fintype (FinsetTags n s w) := by
  classical
  exact Subtype.fintype _

private lemma val_orderIsoOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {k : ℕ} (h₁ : s₁.card = k) (h₂ : s₂.card = k) (y : Fin k) :
    (s₁.orderIsoOfFin h₁ y).1 = (s₂.orderIsoOfFin h₂ y).1 := by subst hs; rfl

private lemma orderIsoOfFin_symm_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {k : ℕ} (h₁ : s₁.card = k) (h₂ : s₂.card = k) (x₁ : s₁) (x₂ : s₂)
    (hx : x₁.1 = x₂.1) :
    (s₁.orderIsoOfFin h₁).symm x₁ = (s₂.orderIsoOfFin h₂).symm x₂ := by
  subst hs; have hsub : x₁ = x₂ := Subtype.ext hx; subst hsub; rfl

private lemma card_finset_card_eq {n k : ℕ} :
    Fintype.card {A : Finset (Fin n) // A.card = k} = n.choose k := by
  have hmem : ∀ A : Finset (Fin n),
      A ∈ (Finset.univ : Finset (Fin n)).powersetCard k ↔ A.card = k := by simp
  rw [Fintype.card_of_subtype (Finset.univ.powersetCard k) hmem,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma compl_card_eq {n k M : ℕ} (hn : n = k + M) {A : Finset (Fin n)} (hA : A.card = k) :
    Aᶜ.card = M := by
  have hsum := Finset.card_add_card_compl A; rw [Fintype.card_fin, hA] at hsum; omega

private lemma filter_card_eq_of_orderIso {n M : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Finset (Fin n)} (eA : Fin M ≃o ↥(Aᶜ)) {f : Fin n → ι} {i : ι}
    (hi : ∀ x, f x = i → x ∉ A) :
    (Finset.univ.filter fun y : Fin M ↦ f (eA y).1 = i).card =
      (Finset.univ.filter fun x : Fin n ↦ f x = i).card := by
  refine Finset.card_bij (fun y _ ↦ (eA y).1)
    (fun y hy ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy)
    (fun _ _ _ _ h ↦ eA.injective (Subtype.ext h)) (fun x hx ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine ⟨eA.symm ⟨x, Finset.mem_compl.mpr (hi x hx)⟩, ?_, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp [hx]

private def finsetTagsInsertToFun {ι : Type*} [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (w : ι → ℕ) {n : ℕ} (hn : n = ∑ i ∈ insert a s, w i)
    (t : FinsetTags n (insert a s) w) :
    Σ _ : {A : Finset (Fin n) // A.card = w a}, FinsetTags (∑ i ∈ s, w i) s w :=
  let A : Finset (Fin n) := Finset.univ.filter fun x ↦ t.1 x = a
  let hA : A.card = w a := t.2.2 a (Finset.mem_insert_self a s)
  let hAc : Aᶜ.card = ∑ i ∈ s, w i := compl_card_eq (hn.trans (Finset.sum_insert ha)) hA
  let eA := Aᶜ.orderIsoOfFin hAc
  ⟨⟨A, hA⟩, ⟨fun y ↦ t.1 (eA y).1, fun y ↦ (Finset.mem_insert.mp (t.2.1 (eA y).1)).resolve_left
      fun heq ↦ Finset.mem_compl.mp (eA y).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩),
    fun i hi ↦ by
      rw [filter_card_eq_of_orderIso eA fun x hx hmem ↦
        ne_of_mem_of_not_mem hi ha (hx.symm.trans (Finset.mem_filter.mp hmem).2)]
      exact t.2.2 i (Finset.mem_insert_of_mem hi)⟩⟩

private def finsetTagsInsertInvFun {ι : Type*} [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (w : ι → ℕ) {n : ℕ} (hn : n = ∑ i ∈ insert a s, w i)
    (p : Σ _ : {A : Finset (Fin n) // A.card = w a}, FinsetTags (∑ i ∈ s, w i) s w) :
    FinsetTags n (insert a s) w :=
  let A := p.1.1; let hA := p.1.2; let t' := p.2
  let eA := Aᶜ.orderIsoOfFin (compl_card_eq (hn.trans (Finset.sum_insert ha)) hA)
  let tag : Fin n → ι := fun x ↦
    if hx : x ∈ A then a else t'.1 (eA.symm ⟨x, Finset.mem_compl.mpr hx⟩)
  ⟨tag, fun x ↦ by
      by_cases hx : x ∈ A
      · simp only [tag, hx, ↓reduceDIte]; exact Finset.mem_insert_self a s
      · simp only [tag, hx, ↓reduceDIte]; exact Finset.mem_insert_of_mem (t'.2.1 _),
    fun i hi ↦ by
      by_cases hia : i = a
      · subst hia
        have hflt : (Finset.univ.filter fun x : Fin n ↦ tag x = i) = A := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tag]
          by_cases hx : x ∈ A
          · simp [hx]
          · simp only [hx, ↓reduceDIte, iff_false]; exact fun heq ↦ ha (heq ▸ t'.2.1 _)
        rw [hflt, hA]
      · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        rw [← filter_card_eq_of_orderIso eA (f := tag) (i := i) fun x hx hmem ↦ by
          have hxa : tag x = a := by simp [tag, hmem]
          exact hia (hx.symm.trans hxa)]
        have hflt : (Finset.univ.filter fun y ↦ tag (eA y).1 = i) =
            Finset.univ.filter fun y ↦ t'.1 y = i := Finset.filter_congr fun y _ ↦ by
          have hnotA : (eA y).1 ∉ A := Finset.mem_compl.mp (eA y).2
          have hsub : (⟨(eA y).1, Finset.mem_compl.mpr hnotA⟩ : ↥(Aᶜ)) = eA y := Subtype.ext rfl
          simp only [tag, hnotA, ↓reduceDIte, hsub, OrderIso.symm_apply_apply]
        rw [hflt]; exact t'.2.2 i his⟩

private def finsetTagsInsertEquiv {ι : Type*} [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (w : ι → ℕ) {n : ℕ} (hn : n = ∑ i ∈ insert a s, w i) :
    FinsetTags n (insert a s) w ≃
      Σ _ : {A : Finset (Fin n) // A.card = w a}, FinsetTags (∑ i ∈ s, w i) s w where
  toFun := finsetTagsInsertToFun ha w hn
  invFun := finsetTagsInsertInvFun ha w hn
  left_inv t := by
    refine Subtype.ext (funext fun x ↦ ?_)
    dsimp only [finsetTagsInsertToFun, finsetTagsInsertInvFun]
    by_cases hx : t.1 x = a
    · have hmem : x ∈ Finset.univ.filter fun y ↦ t.1 y = a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      simp [hmem, hx]
    · have hnot : x ∉ Finset.univ.filter fun y ↦ t.1 y = a :=
        fun h ↦ hx (Finset.mem_filter.mp h).2
      simp [hnot]
  right_inv := fun ⟨⟨A, hA⟩, t'⟩ ↦ by
    dsimp only [finsetTagsInsertToFun, finsetTagsInsertInvFun]
    set hAc : Aᶜ.card = ∑ i ∈ s, w i := compl_card_eq (hn.trans (Finset.sum_insert ha)) hA
    set eA := Aᶜ.orderIsoOfFin hAc
    set A' : Finset (Fin n) := Finset.univ.filter fun x ↦
      (if hx : x ∈ A then a else t'.1 (eA.symm ⟨x, Finset.mem_compl.mpr hx⟩)) = a
    have hAeq : A' = A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, ↓reduceDIte, iff_false]; exact fun heq ↦ ha (heq ▸ t'.2.1 _)
    refine Sigma.ext (Subtype.ext hAeq) (heq_of_eq (Subtype.ext (funext fun y ↦ ?_)))
    dsimp only; rw [val_orderIsoOfFin_congr (congrArg (·ᶜ) hAeq) _ hAc y]
    have hnotA : (eA y).1 ∉ A := Finset.mem_compl.mp (eA y).2
    split_ifs with hmem
    · exact absurd hmem hnotA
    · exact congrArg t'.1 (eA.symm_apply_apply y)

private lemma card_finsetTags {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) :
    Fintype.card (FinsetTags (∑ i ∈ s, w i) s w) = Nat.multinomial s w := by
  induction s using Finset.induction with
  | empty =>
    rw [Nat.multinomial_empty, Fintype.card_eq_one_iff]
    refine ⟨⟨fun x ↦ Fin.elim0 (Fin.cast Finset.sum_empty x),
      fun x ↦ Fin.elim0 (Fin.cast Finset.sum_empty x),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
      fun _ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 (Fin.cast Finset.sum_empty x))⟩
  | @insert a s ha ih =>
    rw [Fintype.card_congr (finsetTagsInsertEquiv ha w rfl), Fintype.card_sigma,
      Finset.sum_const, smul_eq_mul, Finset.card_univ, card_finset_card_eq, ih,
      Finset.sum_insert ha, Nat.multinomial_insert ha w]

/-- The number of length-`∑ i, w i` tag assignments with fiber sizes `w i` equals the
multinomial coefficient `Nat.multinomial Finset.univ w`. -/
theorem card_fiberTags {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) :
    Fintype.card {tag : Fin (∑ i, w i) → ι //
      ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = w i} =
      Nat.multinomial Finset.univ w := by
  let e : {tag : Fin (∑ i, w i) → ι //
      ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = w i} ≃
      FinsetTags (∑ i, w i) Finset.univ w :=
    { toFun := fun t ↦ ⟨t.1, fun _ ↦ Finset.mem_univ _, fun i _ ↦ t.2 i⟩
      invFun := fun t ↦ ⟨t.1, fun i ↦ t.2.2 i (Finset.mem_univ i)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (card_finsetTags Finset.univ w)

private def sigmaSndCast {ι : Type*} (P : ι → Type*) {i : ι} (p : Σ j, P j) (h : p.1 = i) :
    P i := h ▸ p.2

private lemma sigmaSndCast_eq_of_eq {ι : Type*} (P : ι → Type*) {i : ι} {p : Σ j, P j}
    (u : P i) (hp : p = ⟨i, u⟩) (h : p.1 = i) : sigmaSndCast P p h = u := by cases hp; rfl

private lemma sigma_mk_sigmaSndCast {ι : Type*} (P : ι → Type*) {i : ι} (p : Σ j, P j)
    (h : p.1 = i) : (⟨i, sigmaSndCast P p h⟩ : Σ j, P j) = p := by
  rcases p with ⟨j, u⟩; cases h; rfl

private lemma labeledHistory_node_root_val {k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree)
    (f : LabeledHistory (.node k children)) :
    (f.toEquiv (.inl ())).1 = ∑ i, (children i).numInternal := by
  set S := ∑ i : Fin (k + 2), (children i).numInternal
  have hlt : (f.toEquiv (.inl ())).1 < 1 + S := by
    rw [← ReducedPlanarTree.numInternal_node k children]; exact (f.toEquiv (.inl ())).isLt
  have hle : S ≤ (f.toEquiv (.inl ())).1 := by
    let r0 : Fin (ReducedPlanarTree.node k children).numInternal :=
      ⟨S, by rw [ReducedPlanarTree.numInternal_node]; omega⟩
    by_cases h : f.toEquiv.symm r0 = .inl ()
    · have hv := congrArg (fun u ↦ (f.toEquiv u).1) h
      simp only [Equiv.apply_symm_apply] at hv; dsimp only [r0] at hv; exact hv.le
    · have hanc := f.strictMono_ancestor (f.toEquiv.symm r0) (.inl ())
        ((isAncestor_root_right _).mpr trivial) h
      rw [Equiv.apply_symm_apply] at hanc
      change r0.1 < (f.toEquiv (.inl ())).1 at hanc; dsimp only [r0] at hanc; omega
  omega

private noncomputable def fiberEquiv {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (f : LabeledHistory (.node k children)) :
    (Σ i : Fin (k + 2), InternalNode (children i)) ≃
      Fin (∑ i : Fin (k + 2), (children i).numInternal) where
  toFun p := ⟨(f.toEquiv (.inr p)).1, by
    have hlt := f.strictMono_ancestor (.inr p) (.inl ())
      ((isAncestor_root_right (.inr p)).mpr trivial) (by rintro ⟨⟩)
    change (f.toEquiv (.inr p)).1 < (f.toEquiv (.inl ())).1 at hlt
    rw [labeledHistory_node_root_val] at hlt; exact hlt⟩
  invFun x :=
    match h : f.toEquiv.symm ⟨x.1, by rw [ReducedPlanarTree.numInternal_node]; omega⟩ with
    | .inl () => absurd (congrArg (fun u ↦ (f.toEquiv u).1) h) (by
        simp only [Equiv.apply_symm_apply]; rw [labeledHistory_node_root_val]; omega)
    | .inr p => p
  left_inv p := by
    dsimp only
    have h2 : f.toEquiv.symm ⟨(f.toEquiv (.inr p)).1, (f.toEquiv (.inr p)).isLt⟩ = .inr p :=
      f.toEquiv.symm_apply_apply (.inr p)
    split
    · next h => exact absurd (h.symm.trans h2) (by rintro ⟨⟩)
    · next p' h => exact Sum.inr.inj (h.symm.trans h2)
  right_inv x := by
    dsimp only; split
    · next h =>
      have hv := congrArg (fun u ↦ (f.toEquiv u).1) h
      simp only [Equiv.apply_symm_apply] at hv; rw [labeledHistory_node_root_val] at hv; omega
    · next p h =>
      ext; have hv := congrArg (fun u ↦ (f.toEquiv u).1) h
      simp only [Equiv.apply_symm_apply] at hv; exact hv.symm

private def invFiberEquiv {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (tag : Fin (∑ i, (children i).numInternal) → Fin (k + 2))
    (htag : ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = (children i).numInternal)
    (hs : ∀ i : Fin (k + 2), LabeledHistory (children i)) :
    (Σ i : Fin (k + 2), InternalNode (children i)) ≃
      Fin (∑ i, (children i).numInternal) :=
  let F (i : Fin (k + 2)) := Finset.univ.filter fun x ↦ tag x = i
  let iso (i : Fin (k + 2)) := (F i).orderIsoOfFin (htag i)
  { toFun := fun ⟨i, u⟩ ↦ (iso i ((hs i).toEquiv u)).1
    invFun := fun x ↦ ⟨tag x, (hs (tag x)).toEquiv.symm ((iso (tag x)).symm ⟨x, by simp [F]⟩)⟩
    left_inv := fun ⟨i, u⟩ ↦ by
      dsimp only
      set x := (iso i ((hs i).toEquiv u)).1
      have hx : tag x = i := (Finset.mem_filter.mp (iso i ((hs i).toEquiv u)).2).2
      have hgen : ∀ (j : Fin (k + 2)) (hj : j = i) (hmem : x ∈ F j),
          (⟨j, (hs j).toEquiv.symm ((iso j).symm ⟨x, hmem⟩)⟩ :
            Σ l : Fin (k + 2), InternalNode (children l)) = ⟨i, u⟩ := by
        rintro j rfl hmem; congr 1
        have hsub : (⟨x, hmem⟩ : F j) = iso j ((hs j).toEquiv u) := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply, Equiv.symm_apply_apply]
      exact hgen (tag x) hx _
    right_inv := fun x ↦ by dsimp only; simp }

private def nodeInl {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree} :
    InternalNode (.node k children) := Sum.inl ()

private def nodeInr {k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    (p : Σ i : Fin (k + 2), InternalNode (children i)) :
    InternalNode (.node k children) := Sum.inr p

private def labeledHistoryOfTag {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (tag : Fin (∑ i, (children i).numInternal) → Fin (k + 2))
    (htag : ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = (children i).numInternal)
    (hs : ∀ i : Fin (k + 2), LabeledHistory (children i)) :
    LabeledHistory (.node k children) :=
  let S := ∑ i : Fin (k + 2), (children i).numInternal
  let e := invFiberEquiv children tag htag hs
  { toEquiv :=
      { toFun := Sum.elim (fun _ ↦ ⟨S, by rw [ReducedPlanarTree.numInternal_node]; omega⟩)
          fun p ↦ ⟨(e p).1, by rw [ReducedPlanarTree.numInternal_node]; omega⟩
        invFun := fun r ↦ if hr : r.1 < S then nodeInr (e.symm ⟨r.1, hr⟩) else nodeInl
        left_inv := fun u ↦ by
          cases u with
          | inl u => cases u; dsimp only; rw [Sum.elim_inl, dite_eq_right (Nat.lt_irrefl S)]; rfl
          | inr p =>
            dsimp only; rw [Sum.elim_inr, dite_eq_left (e p).isLt]
            change Sum.inr (e.symm (e p)) = Sum.inr p; rw [e.symm_apply_apply]
        right_inv := fun r ↦ by
          dsimp only; by_cases hr : r.1 < S
          · rw [dite_eq_left hr]; dsimp only [nodeInr]; rw [Sum.elim_inr]
            apply Fin.ext; dsimp only; exact congrArg Fin.val (e.apply_symm_apply ⟨r.1, hr⟩)
          · rw [dite_eq_right hr]; dsimp only [nodeInl]; rw [Sum.elim_inl]; apply Fin.ext
            have hlt : r.1 < 1 + S := by
              rw [← ReducedPlanarTree.numInternal_node k children]; exact r.isLt
            dsimp only; omega }
    strictMono_ancestor := by
      rintro (⟨⟩ | ⟨i, u⟩) (⟨⟩ | ⟨j, v⟩) hanc hne
      · exact absurd rfl hne
      · exact False.elim ((isAncestor_root_left_inr _).mp hanc)
      · exact (e ⟨i, u⟩).isLt
      · rcases (isAncestor_inr_inr ⟨i, u⟩ ⟨j, v⟩).mp hanc with ⟨hij, huv⟩
        dsimp only at hij huv; subst hij
        have hne' : u ≠ v :=
          fun h ↦ hne (congrArg (fun x ↦ (Sum.inr ⟨i, x⟩ : InternalNode (.node k children))) h)
        exact ((Finset.univ.filter fun x : Fin S ↦ tag x = i).orderIsoOfFin
          (htag i)).strictMono ((hs i).strictMono_ancestor u v huv hne') }

/-- Explicit equivalence decomposing a non-simultaneous labeled history of `.node k children` into
a fiber tag vector partitioning the child ranks and an independent labeled history for each child
subtree. -/
noncomputable def labeledHistoryNodeEquiv {k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree) :
    LabeledHistory (.node k children) ≃
      Σ _ : {tag : Fin (∑ i, (children i).numInternal) → Fin (k + 2) //
        ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = (children i).numInternal},
        ∀ i : Fin (k + 2), LabeledHistory (children i) where
  toFun f :=
    let S := ∑ i : Fin (k + 2), (children i).numInternal
    let P := fun j : Fin (k + 2) ↦ InternalNode (children j)
    let e := fiberEquiv children f
    let tag : Fin S → Fin (k + 2) := fun x ↦ (e.symm x).1
    let htag : ∀ i, (Finset.univ.filter fun x ↦ tag x = i).card = (children i).numInternal := by
      intro i; rw [← card_internalNode (children i)]
      refine Finset.card_bij
        (fun x hx ↦ sigmaSndCast P (e.symm x) (Finset.mem_filter.mp hx).2)
        (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ h ↦ e.symm.injective (by
          rw [← sigma_mk_sigmaSndCast P (e.symm x₁) (Finset.mem_filter.mp hx₁).2,
            ← sigma_mk_sigmaSndCast P (e.symm x₂) (Finset.mem_filter.mp hx₂).2, h]))
        (fun u _ ↦ ⟨e ⟨i, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tag]⟩,
          sigmaSndCast_eq_of_eq P u (e.symm_apply_apply ⟨i, u⟩) _⟩)
    let hs : ∀ i : Fin (k + 2), LabeledHistory (children i) := fun i ↦
      let F := Finset.univ.filter fun x : Fin S ↦ tag x = i
      let iso := F.orderIsoOfFin (htag i)
      { toEquiv :=
          { toFun := fun u ↦ iso.symm ⟨e ⟨i, u⟩, by simp [F, tag]⟩
            invFun := fun r ↦
              sigmaSndCast P (e.symm (iso r).1) (Finset.mem_filter.mp (iso r).2).2
            left_inv := fun u ↦ by
              dsimp only; rw [OrderIso.apply_symm_apply]
              exact sigmaSndCast_eq_of_eq P u (e.symm_apply_apply ⟨i, u⟩) _
            right_inv := fun r ↦ by
              dsimp only; apply iso.injective; apply Subtype.ext; rw [OrderIso.apply_symm_apply]
              change e ⟨i, sigmaSndCast P (e.symm (iso r).1)
                (Finset.mem_filter.mp (iso r).2).2⟩ = (iso r).1
              rw [sigma_mk_sigmaSndCast, Equiv.apply_symm_apply] }
        strictMono_ancestor := fun u v huv hne ↦ by
          simp only [Equiv.coe_fn_mk, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
          have hanc : IsAncestor (t := .node k children) (.inr ⟨i, u⟩) (.inr ⟨i, v⟩) :=
            (isAncestor_inr_inr ⟨i, u⟩ ⟨i, v⟩).mpr ⟨rfl, huv⟩
          exact f.strictMono_ancestor (.inr ⟨i, u⟩) (.inr ⟨i, v⟩) hanc
            fun h ↦ hne (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2) }
    ⟨⟨tag, htag⟩, hs⟩
  invFun p := labeledHistoryOfTag children p.1.1 p.1.2 p.2
  left_inv f := by
    refine LabeledHistory.ext (Equiv.ext fun u ↦ Fin.ext ?_)
    cases u with
    | inl u => cases u; exact (labeledHistory_node_root_val children f).symm
    | inr p =>
      rcases p with ⟨i, u⟩; dsimp only [labeledHistoryOfTag, invFiberEquiv]
      simp only [Equiv.coe_fn_mk, OrderIso.apply_symm_apply]; rfl
  right_inv := fun ⟨⟨tag, htag⟩, hs⟩ ↦ by
    dsimp only; let f := labeledHistoryOfTag children tag htag hs
    have he_eq : fiberEquiv children f = invFiberEquiv children tag htag hs :=
      Equiv.ext fun ⟨_, _⟩ ↦ Fin.ext rfl
    have htag_eq : (fun x ↦ ((fiberEquiv children f).symm x).1) = tag := funext fun x ↦ by
      rw [he_eq]; rfl
    refine Sigma.ext (Subtype.ext htag_eq) (heq_of_eq (funext fun i ↦ ?_))
    refine LabeledHistory.ext (Equiv.ext fun u ↦ Fin.ext ?_); dsimp only
    let F' := Finset.univ.filter fun x ↦ ((fiberEquiv children f).symm x).1 = i
    let F := Finset.univ.filter fun x ↦ tag x = i
    have hF : F' = F := by dsimp only [F', F]; congr 1; funext x; rw [congrFun htag_eq x]
    let x₁ : F' := ⟨fiberEquiv children f ⟨i, u⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]⟩⟩
    let x₂ : F := F.orderIsoOfFin (htag i) ((hs i).toEquiv u)
    have hx : x₁.1 = x₂.1 := by dsimp only [x₁, x₂]; rw [he_eq]; rfl
    have hcard : F'.card = (children i).numInternal := by rw [hF]; exact htag i
    change ((F'.orderIsoOfFin hcard).symm x₁).1 = ((hs i).toEquiv u).1
    rw [orderIsoOfFin_symm_congr hF hcard (htag i) x₁ x₂ hx, OrderIso.symm_apply_apply]

/-- Recurrence for the number of non-simultaneous labeled histories of an internal node `.node k
children`. -/
theorem numLabeledHistories_node (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    numLabeledHistories (.node k children) =
      Nat.multinomial Finset.univ (fun i ↦ (children i).numInternal) *
        ∏ i, numLabeledHistories (children i) := by
  rw [numLabeledHistories_def, Fintype.card_congr (labeledHistoryNodeEquiv children),
    Fintype.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_pi]
  convert congrArg (· * ∏ i, numLabeledHistories (children i))
    (card_fiberTags (fun i ↦ (children i).numInternal))
  simp [numLabeledHistories_def]

/-! ### 2. Equation (1) for Padded Subtrees and Binary Nodes -/

/-- Equation (1): for any non-leaf at-most-$r$-furcating tree,
$N(T)$ equals the multinomial coefficient of the padded subtree internal-node counts times the
product of the padded subtree history counts. -/
theorem numLabeledHistories_eq_multinomial_paddedSubtree {r : ℕ} {t : ReducedPlanarTree}
    (hr : IsAtMostRFurcating r t) (ht : t ≠ .leaf) :
    numLabeledHistories t =
      Nat.multinomial Finset.univ (fun j : Fin r ↦ optNumInternal (paddedSubtree r t j)) *
        ∏ j : Fin r, optNumLabeledHistories (paddedSubtree r t j) := by
  cases t with
  | leaf => exact absurd rfl ht
  | node k children =>
    obtain ⟨hk, _⟩ := (isAtMostRFurcating_node r k children).mp hr
    rw [numLabeledHistories_node]
    let emb : Fin (k + 2) ↪ Fin r := Fin.castLEEmb hk
    let s : Finset (Fin r) := Finset.univ.map emb
    have hval : ∀ i, paddedSubtree r (.node k children) (emb i) = some (children i) :=
      fun i ↦ paddedSubtree_node_of_lt children (emb i) i.isLt
    have hnone : ∀ j : Fin r, j ∉ s → paddedSubtree r (.node k children) j = none := fun j hj ↦
      paddedSubtree_node_of_ge children j <| by
        by_contra hlt; exact hj (Finset.mem_map.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hmult : Nat.multinomial Finset.univ (fun i ↦ (children i).numInternal) =
        Nat.multinomial Finset.univ
          (fun j : Fin r ↦ optNumInternal (paddedSubtree r (.node k children) j)) := by
      have hs : Nat.multinomial Finset.univ (fun i ↦ (children i).numInternal) =
          Nat.multinomial s
            (fun j : Fin r ↦ optNumInternal (paddedSubtree r (.node k children) j)) := by
        simp only [Nat.multinomial, s, Finset.sum_map, Finset.prod_map, hval, optNumInternal_some]
      rw [hs]
      exact Nat.multinomial_congr_of_sdiff (Finset.subset_univ s)
        (fun j hj ↦ by rw [hnone j (Finset.mem_sdiff.mp hj).2, optNumInternal_none])
        (fun _ _ ↦ rfl)
    have hprod : (∏ i : Fin (k + 2), numLabeledHistories (children i)) =
        ∏ j : Fin r, optNumLabeledHistories (paddedSubtree r (.node k children) j) := by
      have hs : (∏ i : Fin (k + 2), numLabeledHistories (children i)) =
          ∏ j ∈ s, optNumLabeledHistories (paddedSubtree r (.node k children) j) := by
        simp only [s, Finset.prod_map, hval, optNumLabeledHistories_some]
      rw [hs]
      exact Finset.prod_subset (Finset.subset_univ s) fun j _ hj ↦ by
        rw [hnone j hj, optNumLabeledHistories_none]
    rw [hmult, hprod]

/-- Binary specialization of Equation (1): `numLabeledHistories (binaryNode l r)` equals
`Nat.choose (l.numInternal + r.numInternal) l.numInternal * numLabeledHistories l *
numLabeledHistories r`. -/
theorem numLabeledHistories_binaryNode (l r : ReducedPlanarTree) :
    numLabeledHistories (binaryNode l r) =
      Nat.choose (l.numInternal + r.numInternal) l.numInternal *
        numLabeledHistories l * numLabeledHistories r := by
  rw [binaryNode_def, numLabeledHistories_node, Nat.multinomial, Fin.sum_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_two]
  have hc0 : Fin.cases l (fun _ ↦ r) (0 : Fin 2) = l := rfl
  have hc1 : Fin.cases l (fun _ ↦ r) (1 : Fin 2) = r := rfl
  have hch := Nat.choose_eq_factorial_div_factorial (Nat.le_add_right l.numInternal r.numInternal)
  rw [Nat.add_sub_cancel_left] at hch; rw [hc0, hc1, ← hch, mul_assoc]

/-! ### 3. Proposition 2 -/

private lemma subtreeAt_numInternal_pos :
    ∀ (t : ReducedPlanarTree) (v : InternalNode t), 0 < (subtreeAt t v).numInternal
  | .leaf, v => v.elim
  | .node _ _, .inl () => by rw [subtreeAt_root, ReducedPlanarTree.numInternal_node]; omega
  | .node _ children, .inr ⟨i, v⟩ => by
    rw [subtreeAt_child]; exact subtreeAt_numInternal_pos (children i) v

/-- For any reduced planar tree `t`, the product $\prod_{v \in V^0(T)} w(v)$ of subtree
internal-node counts is strictly positive. -/
theorem prod_subtreeAt_numInternal_pos (t : ReducedPlanarTree) :
    0 < ∏ v : InternalNode t, (subtreeAt t v).numInternal :=
  Finset.prod_pos fun v _ ↦ subtreeAt_numInternal_pos t v

/-- Product identity for Proposition 2:
$N(T) \cdot \prod_{v \in V^0(T)} w(v) = (w(T))!$. -/
theorem numLabeledHistories_mul_prod_numInternal :
    ∀ t : ReducedPlanarTree,
      numLabeledHistories t * (∏ v : InternalNode t, (subtreeAt t v).numInternal) =
        t.numInternal.factorial
  | .leaf => by
    have hprod : (∏ v : InternalNode .leaf, (subtreeAt .leaf v).numInternal) = 1 := by
      change (∏ v : Empty, (subtreeAt .leaf v).numInternal) = 1; exact Fintype.prod_empty _
    rw [hprod, numLabeledHistories_leaf, ReducedPlanarTree.numInternal_leaf, Nat.factorial_zero]
  | .node k children => by
    have hprod : (∏ v : InternalNode (.node k children),
        (subtreeAt (.node k children) v).numInternal) =
        (ReducedPlanarTree.node k children).numInternal *
          ∏ i : Fin (k + 2), ∏ v : InternalNode (children i),
            (subtreeAt (children i) v).numInternal := by
      change (∏ v : Unit ⊕ (Σ i : Fin (k + 2), InternalNode (children i)), _) = _
      have hroot : (default : Unit) = () := rfl
      rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma, hroot, subtreeAt_root]
      simp only [subtreeAt_child]
    rw [numLabeledHistories_node, hprod]
    set w : Fin (k + 2) → ℕ := fun i ↦ (children i).numInternal
    set P : Fin (k + 2) → ℕ := fun i ↦
      ∏ v : InternalNode (children i), (subtreeAt (children i) v).numInternal
    have hmul : (∏ i, numLabeledHistories (children i)) * ∏ i, P i = ∏ i, (w i).factorial := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ numLabeledHistories_mul_prod_numInternal (children i)
    have hstep : (Nat.multinomial Finset.univ w * ∏ i, numLabeledHistories (children i)) *
        ((ReducedPlanarTree.node k children).numInternal * ∏ i, P i) =
        (ReducedPlanarTree.node k children).numInternal *
          (((∏ i, numLabeledHistories (children i)) * ∏ i, P i) *
            Nat.multinomial Finset.univ w) := by ring
    rw [hstep, hmul, Nat.multinomial_spec, ReducedPlanarTree.numInternal_node, Nat.add_comm 1,
      ← Nat.factorial_succ]

/-- Proposition 2: for any reduced planar tree `t`,
$N(T) = (w(T))! / \prod_{v \in V^0(T)} w(v)$. -/
theorem numLabeledHistories_eq_factorial_div (t : ReducedPlanarTree) :
    numLabeledHistories t =
      t.numInternal.factorial / ∏ v : InternalNode t, (subtreeAt t v).numInternal :=
  Nat.eq_div_of_mul_eq_left (prod_subtreeAt_numInternal_pos t).ne'
    (numLabeledHistories_mul_prod_numInternal t)

/-- Base case of Proposition 2 for single-leaf trees (`t.numLeaves = 1`). -/
theorem numLabeledHistories_eq_one_of_numLeaves_eq_one {t : ReducedPlanarTree}
    (ht : t.numLeaves = 1) : numLabeledHistories t = 1 := by
  rw [(ReducedPlanarTree.numLeaves_eq_one_iff t).mp ht, numLabeledHistories_leaf]

/-! ### 4. Equation (2) for Strictly $r$-Furcating Trees -/

/-- Any subtree rooted at an internal node of a strictly $r$-furcating tree is strictly
$r$-furcating. -/
theorem isStrictlyRFurcating_subtreeAt {r : ℕ} :
    ∀ {t : ReducedPlanarTree} (v : InternalNode t),
      IsStrictlyRFurcating r t → IsStrictlyRFurcating r (subtreeAt t v)
  | .leaf, v, _ => v.elim
  | .node _ _, .inl (), ht => by rw [subtreeAt_root]; exact ht
  | .node k children, .inr ⟨i, v⟩, ht => by
    rw [subtreeAt_child]
    exact isStrictlyRFurcating_subtreeAt v (((isStrictlyRFurcating_node r k children).mp ht).2 i)

/-- For a strictly $r$-furcating tree (`2 ≤ r`), `t.numInternal = (t.numLeaves - 1) / (r - 1)`. -/
theorem numInternal_eq_div_of_isStrictlyRFurcating {r : ℕ} (hr : 2 ≤ r)
    {t : ReducedPlanarTree} (ht : IsStrictlyRFurcating r t) :
    t.numInternal = (t.numLeaves - 1) / (r - 1) := by
  have h := numLeaves_eq_of_isStrictlyRFurcating ht
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

private lemma prod_subtreeAt_div_eq {r : ℕ} (hr : 2 ≤ r) {t : ReducedPlanarTree}
    (ht : IsStrictlyRFurcating r t) :
    (∏ v : InternalNode t, ((subtreeAt t v).numLeaves - 1) / (r - 1)) =
      ∏ v : InternalNode t, (subtreeAt t v).numInternal :=
  Finset.prod_congr rfl fun v _ ↦
    (numInternal_eq_div_of_isStrictlyRFurcating hr (isStrictlyRFurcating_subtreeAt v ht)).symm

/-- Product identity for Equation (2) on strictly $r$-furcating trees. -/
theorem numLabeledHistories_mul_prod_of_isStrictlyRFurcating {r : ℕ} (hr : 2 ≤ r)
    {t : ReducedPlanarTree} (ht : IsStrictlyRFurcating r t) :
    numLabeledHistories t * (∏ v : InternalNode t, ((subtreeAt t v).numLeaves - 1) / (r - 1)) =
      ((t.numLeaves - 1) / (r - 1)).factorial := by
  rw [prod_subtreeAt_div_eq hr ht, ← numInternal_eq_div_of_isStrictlyRFurcating hr ht]
  exact numLabeledHistories_mul_prod_numInternal t

/-- Equation (2): for a strictly $r$-furcating tree (`2 ≤ r`),
$N(T) = \left(\frac{n - 1}{r - 1}\right)! / \prod_{v \in V^0(T)} \frac{m(v) - 1}{r - 1}$. -/
theorem numLabeledHistories_eq_div_of_isStrictlyRFurcating {r : ℕ} (hr : 2 ≤ r)
    {t : ReducedPlanarTree} (ht : IsStrictlyRFurcating r t) :
    numLabeledHistories t =
      ((t.numLeaves - 1) / (r - 1)).factorial /
        ∏ v : InternalNode t, ((subtreeAt t v).numLeaves - 1) / (r - 1) := by
  rw [prod_subtreeAt_div_eq hr ht, ← numInternal_eq_div_of_isStrictlyRFurcating hr ht]
  exact numLabeledHistories_eq_factorial_div t

end Papers.arxiv_2511_16799
