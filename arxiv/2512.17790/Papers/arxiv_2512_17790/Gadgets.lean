module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2512_17790.Blueprints
public import Papers.arxiv_2512_17790.AlgebraBasics

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Gadgets and Realizations (Section 5)

Formalization of Section 5 (`\label{sec.gadgets}`) of Katz, Lian, Malekshahian, and Shapiro
(`arXiv:2512.17790`): `edgeColor`, `starSum`, `projSub` (`projSub_zero`), `projΓ` (`projΓ_def`,
`projΓ_zero`), `gadgetEval`, `Gadget`, `StarGadget`, `RealizationFamily` (`oplus`), `evalMap`,
`evalSet`, and `BlueprintRealization`, proved under standard Lean axioms (`\label{def:gadgets}`,
`\label{colourful}`, `\label{def:realization}`, `\label{Bundles_correct}`, `\label{oplus}`).
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset
open scoped Pointwise

/-! ### 1. Symmetric Edge Colorings, Star Sums, and Subgroup Projections -/
section EdgeColorAndProj

section OptVertex
variable {R₀ M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
/-- Vertex color map on `Option R₀`, returning `0` on `none`. -/
def optVertexColor (C : R₀ → M) : Option R₀ → M | some r => C r | none => 0
/-- Expansion of `optVertexColor`. -/ theorem optVertexColor_def (C : R₀ → M) (o : Option R₀) :
    optVertexColor C o = (match o with | some r => C r | none => 0) := by cases o <;> rfl
/-- `optVertexColor` on `some`. -/ @[simp] theorem optVertexColor_some (C : R₀ → M) (r) :
    optVertexColor C (some r) = C r := by rfl
/-- `optVertexColor` on `none`. -/ @[simp] theorem optVertexColor_none (C : R₀ → M) :
    optVertexColor C none = 0 := by rfl
/-- Functoriality of `optVertexColor`. -/ theorem optVertexColor_comp (φ : M →+ N) (C : R₀ → M)
    (o : Option R₀) : φ (optVertexColor C o) = optVertexColor (fun r ↦ φ (C r)) o := by
  cases o <;> simp
end OptVertex

section EdgeColor
variable {V R₀ M : Type*} [DecidableEq R₀] [AddCommMonoid M] (c : TopEdgeLabeling R₀ M)
/-- Symmetric edge color of `(x, y)`, `0` on `x = y`. -/ def edgeColor (x y : R₀) : M :=
  if h : x ≠ y then c.get x y h else 0
/-- Expansion of `edgeColor`. -/ theorem edgeColor_def (x y : R₀) :
    edgeColor c x y = if h : x ≠ y then c.get x y h else 0 := by rfl
/-- `edgeColor` at `x, x`. -/ @[simp] theorem edgeColor_self (x) : edgeColor c x x = 0 := by
  simp [edgeColor_def]
/-- `edgeColor` on distinct vertices `x ≠ y`. -/ theorem edgeColor_of_ne {x y : R₀} (h : x ≠ y) :
    edgeColor c x y = c.get x y h := by rw [edgeColor_def]; split_ifs; rfl
/-- Symmetry of `edgeColor`. -/ theorem edgeColor_comm (x y : R₀) :
    edgeColor c x y = edgeColor c y x := if h : x = y then h ▸ by simp else by
  rw [edgeColor_of_ne c h, edgeColor_of_ne c (Ne.symm h), EdgeLabeling.get_comm]
/-- Functoriality of `edgeColor`. -/ theorem edgeColor_compRight {N : Type*} [AddCommMonoid N]
    (φ : M →+ N) (x y : R₀) : edgeColor (c.compRight φ) x y = φ (edgeColor c x y) :=
  if h : x = y then h ▸ by simp else by
    rw [edgeColor_of_ne _ h, edgeColor_of_ne _ h, EdgeLabeling.compRight_get]
/-- Extension of `edgeColor` to `Sym2 R₀`. -/ def edgeColorSym2 (e : Sym2 R₀) : M :=
  Sym2.lift ⟨fun x y ↦ edgeColor c x y, fun x y ↦ edgeColor_comm c x y⟩ e
/-- Expansion of `edgeColorSym2`. -/ theorem edgeColorSym2_def (e : Sym2 R₀) : edgeColorSym2 c e =
    Sym2.lift ⟨fun x y ↦ edgeColor c x y, fun x y ↦ edgeColor_comm c x y⟩ e := by rfl
/-- `edgeColorSym2` on `s(x, y)`. -/ @[simp] theorem edgeColorSym2_mk (x y) :
    edgeColorSym2 c s(x, y) = edgeColor c x y := by rfl
/-- Functoriality of `edgeColorSym2`. -/ theorem edgeColorSym2_compRight {N : Type*}
    [AddCommMonoid N] (φ : M →+ N) (e : Sym2 R₀) : edgeColorSym2 (c.compRight φ) e =
    φ (edgeColorSym2 c e) := by induction e using Sym2.inductionOn with | hf x y =>
  simp [edgeColor_compRight]
private def optEdgeColor (ox oy : Option R₀) : M :=
  match ox, oy with | some rx, some ry => edgeColor c rx ry | _, _ => 0
private lemma optEdgeColor_comm (ox oy : Option R₀) :
    optEdgeColor c ox oy = optEdgeColor c oy ox := by
  cases ox <;> cases oy <;> simp [optEdgeColor, edgeColor_comm]
/-- Pullback of `edgeColor` along `f : V → Option R₀` on `Sym2 V`. -/ def optEdgeColorSym2
    (f : V → Option R₀) (e : Sym2 V) : M :=
  Sym2.lift ⟨fun x y ↦ optEdgeColor c (f x) (f y), fun x y ↦ optEdgeColor_comm c (f x) (f y)⟩ e
/-- Evaluation of `optEdgeColorSym2` on `s(x, y)`. -/ theorem optEdgeColorSym2_mk
    (f : V → Option R₀) (x y : V) : optEdgeColorSym2 c f s(x, y) =
      match f x, f y with | some rx, some ry => edgeColor c rx ry | _, _ => 0 := by rfl
/-- `optEdgeColorSym2` when both endpoints are `some`. -/ @[simp] theorem optEdgeColorSym2_mk_some
    (f : V → Option R₀) {x y : V} {rx ry : R₀} (hx : f x = some rx) (hy : f y = some ry) :
    optEdgeColorSym2 c f s(x, y) = edgeColor c rx ry := by simp [optEdgeColorSym2_mk, hx, hy]
/-- `optEdgeColorSym2` on `none` left. -/ @[simp] theorem optEdgeColorSym2_mk_none_left
    (f : V → Option R₀) {x : V} (hx : f x = none) (y : V) :
    optEdgeColorSym2 c f s(x, y) = 0 := by simp [optEdgeColorSym2_mk, hx]
/-- `optEdgeColorSym2` on `none` right. -/ @[simp] theorem optEdgeColorSym2_mk_none_right
    (f : V → Option R₀) (x : V) {y : V} (hy : f y = none) :
    optEdgeColorSym2 c f s(x, y) = 0 := by cases h : f x <;> simp [optEdgeColorSym2_mk, h, hy]
/-- Functoriality of `optEdgeColorSym2`. -/ theorem optEdgeColorSym2_compRight {N : Type*}
    [AddCommMonoid N] (φ : M →+ N) (f : V → Option R₀) (e : Sym2 V) :
    optEdgeColorSym2 (c.compRight φ) f e = φ (optEdgeColorSym2 c f e) := by
  induction e using Sym2.inductionOn with
  | hf x y => cases hx : f x <;> cases hy : f y <;> simp [hx, hy, edgeColor_compRight]
/-- Endpoint congruence of `optEdgeColorSym2`. -/ theorem optEdgeColorSym2_congr
    {f g : V → Option R₀} {e : Sym2 V} (h : ∀ x ∈ e, f x = g x) :
    optEdgeColorSym2 c f e = optEdgeColorSym2 c g e := by
  induction e using Sym2.inductionOn with
  | hf x y => simp only [optEdgeColorSym2_mk]; rw [h x (by simp), h y (by simp)]
/-- Equality of `optEdgeColorSym2` and `edgeColorSym2` on total maps. -/ theorem
    optEdgeColorSym2_eq_edgeColorSym2_map {f : V → Option R₀} {g : V → R₀} {e : Sym2 V}
    (h : ∀ x ∈ e, f x = some (g x)) : optEdgeColorSym2 c f e = edgeColorSym2 c (e.map g) := by
  induction e using Sym2.inductionOn with
  | hf x y => rw [optEdgeColorSym2_mk_some c f (h x (by simp)) (h y (by simp)), Sym2.map_mk]; rfl
/-- Sum of edge colors from `x` to `U` (`c(xU)`). -/ def starSum (x : R₀) (U : Finset R₀) : M :=
  ∑ u ∈ U, edgeColor c x u
/-- Expansion of `starSum`. -/ theorem starSum_def (x : R₀) (U : Finset R₀) :
    starSum c x U = ∑ u ∈ U, edgeColor c x u := by rfl
/-- Functoriality of `starSum`. -/ theorem starSum_compRight {N : Type*} [AddCommMonoid N]
    (φ : M →+ N) (x : R₀) (U : Finset R₀) : starSum (c.compRight φ) x U = φ (starSum c x U) := by
  rw [starSum_def, starSum_def, map_sum]
  exact sum_congr rfl fun u _ ↦ edgeColor_compRight c φ x u
/-- `starSum` over `∅`. -/ @[simp] theorem starSum_empty (x) : starSum c x ∅ = 0 := by
  rw [starSum_def, sum_empty]
/-- `starSum` over `{u}`. -/ @[simp] theorem starSum_singleton (x u : R₀) :
    starSum c x {u} = edgeColor c x u := by rw [starSum_def, sum_singleton]
/-- `starSum` over `insert u U`. -/ @[simp] theorem starSum_insert (x : R₀) {u : R₀}
    {U : Finset R₀} (hu : u ∉ U) :
    starSum c x (insert u U) = edgeColor c x u + starSum c x U := by
  rw [starSum_def, starSum_def, sum_insert hu]
/-- Splitting a `starSum` at `u ∈ U`. -/ theorem starSum_erase (x : R₀) {u : R₀} {U : Finset R₀}
    (hu : u ∈ U) : edgeColor c x u + starSum c x (U.erase u) = starSum c x U := by
  rw [starSum_def, starSum_def, add_sum_erase _ _ hu]
/-- Additivity of `starSum` over disjoint unions. -/ theorem starSum_union (x : R₀)
    {U₁ U₂ : Finset R₀} (h : Disjoint U₁ U₂) : starSum c x (U₁ ∪ U₂) =
    starSum c x U₁ + starSum c x U₂ := by rw [starSum_def, starSum_def, starSum_def, sum_union h]
end EdgeColor

section Proj
variable {Γ₀ : Type*} [AddCommGroup Γ₀] (Γ : AddSubgroup Γ₀)
/-- Totalized projection into `Γ ≤ Γ₀`. -/ noncomputable def projSub (g : Γ₀) : Γ :=
  let _ := Classical.decPred (· ∈ Γ)
  if h : g ∈ Γ then ⟨g, h⟩ else 0
/-- Expansion of `projSub`. -/ theorem projSub_def [DecidablePred (· ∈ Γ)] (g : Γ₀) :
    projSub Γ g = if h : g ∈ Γ then ⟨g, h⟩ else 0 := by
  dsimp only [projSub]; split_ifs <;> rfl
/-- `projSub` on `g ∈ Γ`. -/ @[simp] theorem projSub_of_mem {g : Γ₀} (hg : g ∈ Γ) :
    projSub Γ g = ⟨g, hg⟩ := by
  dsimp only [projSub]; split_ifs; rfl
/-- `projSub` at `0`. -/ theorem projSub_zero : projSub Γ 0 = 0 := by
  rw [projSub_of_mem Γ Γ.zero_mem]; rfl
/-- Coercion of `projSub Γ g` to `Γ₀`. -/ theorem projSub_coe_of_mem {g : Γ₀} (hg : g ∈ Γ) :
    (projSub Γ g : Γ₀) = g := by simp [hg]
section ProjΓ
variable (H' : AddSubgroup Γ)
/-- Totalized projection into `Γ ⧸ H'`. -/ noncomputable def projΓ (g : Γ₀) : Γ ⧸ H' :=
  let _ := Classical.decPred (· ∈ Γ)
  if h : g ∈ Γ then QuotientAddGroup.mk' H' ⟨g, h⟩ else 0
/-- Expansion of `projΓ`. -/ theorem projΓ_def [DecidablePred (· ∈ Γ)] (g : Γ₀) :
    projΓ Γ H' g = if h : g ∈ Γ then QuotientAddGroup.mk' H' ⟨g, h⟩ else 0 := by
  dsimp only [projΓ]; split_ifs <;> rfl
/-- `projΓ` on `g ∈ Γ`. -/ @[simp] theorem projΓ_of_mem {g : Γ₀} (hg : g ∈ Γ) :
    projΓ Γ H' g = QuotientAddGroup.mk' H' ⟨g, hg⟩ := by
  dsimp only [projΓ]; split_ifs; rfl
/-- `projΓ` at `0`. -/ theorem projΓ_zero : projΓ Γ H' 0 = 0 := by
  rw [projΓ_of_mem Γ H' Γ.zero_mem]; exact map_zero (QuotientAddGroup.mk' H')
/-- Relation between `projSub` and `projΓ`. -/ theorem projΓ_eq_mk'_projSub (g : Γ₀) :
    QuotientAddGroup.mk' H' (projSub Γ g) = projΓ Γ H' g := by
  by_cases hg : g ∈ Γ <;> simp [projSub, projΓ, hg]
/-- Additivity of `projΓ` on `Γ`. -/ theorem projΓ_add_of_mem {a b : Γ₀} (ha : a ∈ Γ)
    (hb : b ∈ Γ) : projΓ Γ H' (a + b) = projΓ Γ H' a + projΓ Γ H' b := by
  rw [projΓ_of_mem Γ H' (Γ.add_mem ha hb), projΓ_of_mem Γ H' ha, projΓ_of_mem Γ H' hb]
  exact map_add (QuotientAddGroup.mk' H') ⟨a, ha⟩ ⟨b, hb⟩
/-- Compatibility of `projΓ` with `n • a` on `Γ`. -/ theorem projΓ_nsmul_of_mem (n : ℕ) {a : Γ₀}
    (ha : a ∈ Γ) : projΓ Γ H' (n • a) = n • projΓ Γ H' a := by
  rw [projΓ_of_mem Γ H' (Γ.nsmul_mem ha n), projΓ_of_mem Γ H' ha]
  exact map_nsmul (QuotientAddGroup.mk' H') n ⟨a, ha⟩
end ProjΓ
/-- Compatibility of `projΓ` with finite sums in `Γ`. -/ theorem projΓ_sum_of_mem {ι : Type*}
    (H' : AddSubgroup Γ) (s : Finset ι) (f : ι → Γ₀) (hf : ∀ i ∈ s, f i ∈ Γ) :
    projΓ Γ H' (∑ i ∈ s, f i) = ∑ i ∈ s, projΓ Γ H' (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, projΓ_zero]
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, f i ∈ Γ := fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [sum_insert has, sum_insert has, projΓ_add_of_mem Γ H' (hf a (mem_insert_self a s))
      (Γ.sum_mem hs), ih hs]
/-- Functoriality of `projΓ` along `H' ≤ H''`. -/ theorem projΓ_map_of_le {H' H'' : AddSubgroup Γ}
    (hle : H' ≤ H'') (g : Γ₀) : QuotientAddGroup.map H' H'' (AddMonoidHom.id Γ) hle
    (projΓ Γ H' g) = projΓ Γ H'' g := by
  by_cases hg : g ∈ Γ
  · simp [projΓ, hg]; rfl
  · simp [projΓ, hg]
/-- Gadget evaluation `c(D₁' v₁ v₂ D₂') + d₁ • C(v₁) + d₂ • C(v₂)` in `Γ ⧸ H'`. -/
noncomputable def gadgetEval {R₀ : Type*} [DecidableEq R₀] (H' : AddSubgroup Γ)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (d₁ d₂ : ℕ) (D₁' D₂' : Finset R₀)
    (v₁ v₂ : R₀) : Γ ⧸ H' := edgeColor c v₁ v₂ + starSum c v₁ D₁' + starSum c v₂ D₂' +
  projΓ Γ H' (d₁ • C v₁) + projΓ Γ H' (d₂ • C v₂)
/-- Expansion of `gadgetEval`. -/ theorem gadgetEval_def {R₀ : Type*} [DecidableEq R₀]
    (H' : AddSubgroup Γ) (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (d₁ d₂ : ℕ)
    (D₁' D₂' : Finset R₀) (v₁ v₂ : R₀) : gadgetEval Γ H' c C d₁ d₂ D₁' D₂' v₁ v₂ = edgeColor c
      v₁ v₂ + starSum c v₁ D₁' + starSum c v₂ D₂' + projΓ Γ H' (d₁ • C v₁) +
      projΓ Γ H' (d₂ • C v₂) := by rfl
end Proj

end EdgeColorAndProj

/-! ### 2. Gadgets (`\label{def:gadgets}`) and Star Gadgets -/

private lemma exists_subset_card_le_image {α β : Type*} [DecidableEq β] {S : Finset α}
    (f : α → β) {lam : ℕ} (h : lam ≤ (S.image f).card) :
    ∃ T ⊆ S, #T ≤ lam ∧ lam ≤ (T.image f).card := by
  classical
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq h
  let p (z : {z : β // z ∈ B}) := Classical.choose (mem_image.mp (hB z.2))
  have hp z : p z ∈ S ∧ f (p z) = z.1 := Classical.choose_spec (mem_image.mp (hB z.2))
  exact ⟨B.attach.image p, image_subset_iff.mpr fun z _ ↦ (hp z).1, card_image_le.trans
    (by rw [card_attach, hBc]), hBc ▸ card_le_card fun z hz ↦ mem_image.mpr
      ⟨p ⟨z, hz⟩, mem_image_of_mem _ (mem_attach _ _), (hp ⟨z, hz⟩).2⟩⟩

/-- A `(d₁, d₂, m, λ)`-gadget in `R ⊆ R₀` (`\label{def:gadgets}`, `\label{colourful}`). -/
structure Gadget {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq (Γ ⧸ H')] (R : Finset R₀)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (d₁ d₂ m lam : ℕ) where
  /-- Fixed neighbor set `D₁` adjacent to `X₁`. -/ D₁ : Finset R₀
  /-- Fixed neighbor set `D₂` adjacent to `X₂`. -/ D₂ : Finset R₀
  /-- Common fixed neighbor set `M` adjacent to `X₁` and `X₂`. -/ M : Finset R₀
  /-- Free-vertex candidate set `X₁`. -/ X₁ : Finset R₀
  /-- Free-vertex candidate set `X₂`. -/ X₂ : Finset R₀
  /-- Bundle sets `P v` attached to `v ∈ D₁ ∪ D₂ ∪ M`. -/ P : R₀ → Finset R₀
  /-- `D₁ ⊆ R`. -/ D₁_sub : D₁ ⊆ R
  /-- `D₂ ⊆ R`. -/ D₂_sub : D₂ ⊆ R
  /-- `M ⊆ R`. -/ M_sub : M ⊆ R
  /-- `X₁ ⊆ R`. -/ X₁_sub : X₁ ⊆ R
  /-- `X₂ ⊆ R`. -/ X₂_sub : X₂ ⊆ R
  /-- Each `P v ⊆ R`. -/ P_sub : ∀ v ∈ D₁ ∪ D₂ ∪ M, P v ⊆ R
  /-- `D₁` and `D₂` are disjoint. -/ disj_D₁_D₂ : Disjoint D₁ D₂
  /-- `D₁` and `M` are disjoint. -/ disj_D₁_M : Disjoint D₁ M
  /-- `D₂` and `M` are disjoint. -/ disj_D₂_M : Disjoint D₂ M
  /-- `X₁` is disjoint from `D₁ ∪ D₂ ∪ M`. -/ disj_X₁_fixed : Disjoint X₁ (D₁ ∪ D₂ ∪ M)
  /-- `X₂` is disjoint from `D₁ ∪ D₂ ∪ M`. -/ disj_X₂_fixed : Disjoint X₂ (D₁ ∪ D₂ ∪ M)
  /-- `X₁` and `X₂` are disjoint. -/ disj_X₁_X₂ : Disjoint X₁ X₂
  /-- Each `P v` is disjoint from `D₁ ∪ D₂ ∪ M ∪ X₁ ∪ X₂`. -/
  disj_P_core : ∀ v ∈ D₁ ∪ D₂ ∪ M, Disjoint (P v) (D₁ ∪ D₂ ∪ M ∪ X₁ ∪ X₂)
  /-- Pairwise disjoint `P v`. -/
  P_pairwiseDisjoint : (↑(D₁ ∪ D₂ ∪ M) : Set R₀).PairwiseDisjoint P
  /-- Lower bound `m + 1 ≤ d₁`. -/ hm_d₁ : m + 1 ≤ d₁
  /-- Lower bound `m + 1 ≤ d₂`. -/ hm_d₂ : m + 1 ≤ d₂
  /-- Cardinality `|D₁| = d₁ - m - 1`. -/ card_D₁ : #D₁ = d₁ - m - 1
  /-- Cardinality `|D₂| = d₂ - m - 1`. -/ card_D₂ : #D₂ = d₂ - m - 1
  /-- Cardinality `|M| = m`. -/ card_M : #M = m
  /-- Upper bound `|X₁| ≤ λ`. -/ card_X₁_le : #X₁ ≤ lam
  /-- Upper bound `|X₂| ≤ λ`. -/ card_X₂_le : #X₂ ≤ lam
  /-- `P` preserves `C`. -/ P_color : ∀ v ∈ D₁ ∪ D₂ ∪ M, ∀ w ∈ P v, C w = C v
  /-- Multiplicity (`\cref{colourful}`): at least `λ` distinct evaluation colors. -/
  colourful : lam ≤ ((X₁ ×ˢ X₂).image fun uv ↦
    gadgetEval Γ H' c C d₁ d₂ (D₁ ∪ M) (D₂ ∪ M) uv.1 uv.2).card

namespace Gadget
section
variable {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀}
  {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')] {R : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')}
  {C : R₀ → Γ₀} {d₁ d₂ m lam : ℕ} (γ : Gadget Γ H' R c C d₁ d₂ m lam)
/-- Fixed core `D₁ ∪ D₂ ∪ M`. -/ def fixed : Finset R₀ := γ.D₁ ∪ γ.D₂ ∪ γ.M
/-- Unfolding of `fixed`. -/ theorem fixed_def : γ.fixed = γ.D₁ ∪ γ.D₂ ∪ γ.M := by rfl
/-- Non-bundle core. -/ def core : Finset R₀ := γ.fixed ∪ γ.X₁ ∪ γ.X₂
/-- Unfolding of `core`. -/ theorem core_def : γ.core = γ.fixed ∪ γ.X₁ ∪ γ.X₂ := by rfl
/-- Total vertex set `V(γ)`. -/ def vertices : Finset R₀ := γ.core ∪ γ.fixed.biUnion γ.P
/-- Unfolding of `vertices`. -/ theorem vertices_def :
    γ.vertices = γ.core ∪ γ.fixed.biUnion γ.P := by rfl
/-- `γ.vertices ⊆ R`. -/ theorem vertices_subset : γ.vertices ⊆ R := union_subset (union_subset
  (union_subset (union_subset (union_subset γ.D₁_sub γ.D₂_sub) γ.M_sub) γ.X₁_sub) γ.X₂_sub)
  (biUnion_subset.mpr γ.P_sub)
/-- `#γ.fixed = d₁ + d₂ - m - 2`. -/ theorem card_fixed : #γ.fixed = d₁ + d₂ - m - 2 := by
  rw [fixed_def, card_union_of_disjoint (disjoint_union_left.mpr ⟨γ.disj_D₁_M, γ.disj_D₂_M⟩),
    card_union_of_disjoint γ.disj_D₁_D₂, γ.card_D₁, γ.card_D₂, γ.card_M]
  have := γ.hm_d₁; have := γ.hm_d₂; omega
/-- `Disjoint γ.core (γ.fixed.biUnion γ.P)`. -/ theorem disjoint_core_biUnion_P :
    Disjoint γ.core (γ.fixed.biUnion γ.P) := disjoint_right.mpr fun _ hw ↦
  let ⟨v, hv, hwv⟩ := mem_biUnion.mp hw; disjoint_left.mp (γ.disj_P_core v hv) hwv
/-- `#γ.core = (d₁ + d₂ - m - 2) + #γ.X₁ + #γ.X₂`. -/ theorem card_core :
    #γ.core = (d₁ + d₂ - m - 2) + #γ.X₁ + #γ.X₂ := by
  rw [core_def, card_union_of_disjoint (disjoint_union_left.mpr ⟨fixed_def γ ▸
    γ.disj_X₂_fixed.symm, γ.disj_X₁_X₂⟩), card_union_of_disjoint (fixed_def γ ▸
    γ.disj_X₁_fixed.symm), γ.card_fixed]
/-- Exact cardinality of `γ.vertices`. -/ theorem card_vertices_eq :
    #γ.vertices = (d₁ + d₂ - m - 2) + #γ.X₁ + #γ.X₂ + ∑ v ∈ γ.fixed, #(γ.P v) := by
  rw [vertices_def, card_union_of_disjoint γ.disjoint_core_biUnion_P, γ.card_core,
    card_biUnion fun u hu v hv ↦ γ.P_pairwiseDisjoint (fixed_def γ ▸ hu) (fixed_def γ ▸ hv)]
/-- Vertex bound `#γ.vertices ≤ 2 * lam + (d₁ + d₂ - m - 2) * κ`. -/
theorem card_vertices_le_of_card_P_le {κ : ℕ} (hκ : 1 ≤ κ)
    (hP : ∀ v ∈ γ.fixed, #(γ.P v) ≤ κ - 1) : #γ.vertices ≤ 2 * lam + (d₁ + d₂ - m - 2) * κ := by
  have := (sum_le_sum hP).trans_eq (by rw [sum_const, smul_eq_mul, γ.card_fixed])
  have : (d₁ + d₂ - m - 2) + (d₁ + d₂ - m - 2) * (κ - 1) = (d₁ + d₂ - m - 2) * κ := by
    (conv_rhs => rw [← Nat.sub_add_cancel hκ, mul_add, mul_one]); omega
  have := γ.card_X₁_le; have := γ.card_X₂_le; rw [γ.card_vertices_eq]; omega
/-- Coarse vertex-count bound (`\label{vertex_step}`). -/ theorem card_vertices_le {κ : ℕ}
    (hκ : 1 ≤ κ) (hP : ∀ v ∈ γ.fixed, #(γ.P v) ≤ κ - 1) :
    #γ.vertices ≤ 2 * lam - 2 + (d₁ + d₂) * κ := by
  have := γ.card_vertices_le_of_card_P_le hκ hP; have := γ.hm_d₁; have := γ.hm_d₂
  have := Nat.mul_le_mul_right κ (show d₁ + d₂ - m - 2 ≤ d₁ + d₂ - 2 by omega)
  have : (d₁ + d₂ - 2) * κ + 2 * κ = (d₁ + d₂) * κ := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  rcases Nat.eq_zero_or_pos lam with rfl | _ <;> omega
/-- `γ.vertices.image C = γ.core.image C`. -/ theorem image_C_vertices [DecidableEq Γ₀] :
    γ.vertices.image C = γ.core.image C := Subset.antisymm (image_subset_iff.mpr fun _ hw ↦
  (mem_union.mp (vertices_def γ ▸ hw)).elim (mem_image_of_mem C) fun hw ↦
    let ⟨v, hv, hwv⟩ := mem_biUnion.mp hw; mem_image.mpr ⟨v, core_def γ ▸ mem_union_left _
      (mem_union_left _ hv), (γ.P_color v hv _ hwv).symm⟩) (image_subset_image
  (vertices_def γ ▸ subset_union_left))
/-- Distinct `C`-colors on `γ.vertices` (`≤ 2 * lam - 2 + d₁ + d₂`, `\label{vertex_step}`). -/
theorem card_image_C_vertices_le [DecidableEq Γ₀] :
    #(γ.vertices.image C) ≤ 2 * lam - 2 + d₁ + d₂ := by
  rw [γ.image_C_vertices]; refine card_image_le.trans ?_; rw [γ.card_core]
  have := γ.card_X₁_le; have := γ.card_X₂_le; have := γ.hm_d₁; have := γ.hm_d₂; omega
/-- Construction of a `Gadget` from candidate sets `Y₁, Y₂ ⊆ R` attaining `≥ λ` colors. -/
theorem exists_of_large_sets {D₁ D₂ M Y₁ Y₂ : Finset R₀}
    (hD₁ : D₁ ⊆ R) (hD₂ : D₂ ⊆ R) (hM : M ⊆ R) (hY₁ : Y₁ ⊆ R) (hY₂ : Y₂ ⊆ R)
    (h12 : Disjoint D₁ D₂) (h1M : Disjoint D₁ M) (h2M : Disjoint D₂ M)
    (hY₁f : Disjoint Y₁ (D₁ ∪ D₂ ∪ M)) (hY₂f : Disjoint Y₂ (D₁ ∪ D₂ ∪ M))
    (hY₁₂ : Disjoint Y₁ Y₂) (hm₁ : m + 1 ≤ d₁) (hm₂ : m + 1 ≤ d₂)
    (hcD₁ : #D₁ = d₁ - m - 1) (hcD₂ : #D₂ = d₂ - m - 1) (hcM : #M = m)
    (hcol : lam ≤ ((Y₁ ×ˢ Y₂).image fun uv ↦
      gadgetEval Γ H' c C d₁ d₂ (D₁ ∪ M) (D₂ ∪ M) uv.1 uv.2).card) :
    Nonempty (Gadget Γ H' R c C d₁ d₂ m lam) := by
  classical
  obtain ⟨T, hT, hTc, hTcol⟩ := exists_subset_card_le_image _ hcol
  let X₁ := T.image Prod.fst; let X₂ := T.image Prod.snd
  have hX₁ : X₁ ⊆ Y₁ := image_subset_iff.mpr fun _ h ↦ (mem_product.mp (hT h)).1
  have hX₂ : X₂ ⊆ Y₂ := image_subset_iff.mpr fun _ h ↦ (mem_product.mp (hT h)).2
  exact ⟨⟨D₁, D₂, M, X₁, X₂, fun _ ↦ ∅, hD₁, hD₂, hM, hX₁.trans hY₁, hX₂.trans hY₂,
    fun _ _ ↦ empty_subset _, h12, h1M, h2M, hY₁f.mono_left hX₁, hY₂f.mono_left hX₂,
    hY₁₂.mono hX₁ hX₂, fun _ _ ↦ disjoint_empty_left _, fun _ _ _ _ _ ↦ disjoint_empty_left _,
    hm₁, hm₂, hcD₁, hcD₂, hcM, card_image_le.trans hTc, card_image_le.trans hTc,
    fun _ _ _ hw ↦ (notMem_empty _ hw).elim, hTcol.trans (card_le_card (image_subset_image
      fun _ h ↦ mem_product.mpr ⟨mem_image_of_mem _ h, mem_image_of_mem _ h⟩))⟩⟩
end
end Gadget

private def swapGadget {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')] {R : Finset R₀}
    {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {d₁ d₂ m lam : ℕ}
    (γ : Gadget Γ H' R c C d₂ d₁ m lam) : Gadget Γ H' R c C d₁ d₂ m lam :=
  ⟨γ.D₂, γ.D₁, γ.M, γ.X₂, γ.X₁, γ.P, γ.D₂_sub, γ.D₁_sub, γ.M_sub, γ.X₂_sub, γ.X₁_sub,
    fun v hv ↦ γ.P_sub v (by rwa [union_comm γ.D₁ γ.D₂]), γ.disj_D₁_D₂.symm, γ.disj_D₂_M,
    γ.disj_D₁_M, union_comm γ.D₂ γ.D₁ ▸ γ.disj_X₂_fixed, union_comm γ.D₂ γ.D₁ ▸ γ.disj_X₁_fixed,
    γ.disj_X₁_X₂.symm, fun v hv ↦ by
      have hc : γ.D₂ ∪ γ.D₁ ∪ γ.M ∪ γ.X₂ ∪ γ.X₁ = γ.D₁ ∪ γ.D₂ ∪ γ.M ∪ γ.X₁ ∪ γ.X₂ := by
        ext x; simp only [mem_union]; tauto
      rw [hc]; exact γ.disj_P_core v (by rwa [union_comm γ.D₁ γ.D₂]),
    union_comm γ.D₂ γ.D₁ ▸ γ.P_pairwiseDisjoint, γ.hm_d₂, γ.hm_d₁, γ.card_D₂, γ.card_D₁,
    γ.card_M, γ.card_X₂_le, γ.card_X₁_le, fun v hv ↦ γ.P_color v (by rwa [union_comm γ.D₁ γ.D₂]),
    by
      refine γ.colourful.trans_eq (congrArg card ?_); ext z; simp only [mem_image, mem_product]
      constructor <;> rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hz⟩ <;> refine ⟨(v, u), ⟨hv, hu⟩, ?_⟩ <;>
        [rw [← hz, gadgetEval_def, gadgetEval_def, edgeColor_comm c u v];
         rw [← hz, gadgetEval_def, gadgetEval_def, edgeColor_comm c v u]] <;> abel⟩

/-- A `(d, λ)`-star gadget in `R ⊆ R₀` (`zero_sum.tex:611`). -/
structure StarGadget {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq (Γ ⧸ H')] (R : Finset R₀)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (d lam : ℕ) where
  /-- Leaf set `S` of size `d`. -/ S : Finset R₀
  /-- Candidate set `X` of center vertices. -/ X : Finset R₀
  /-- `S ⊆ R`. -/ S_sub : S ⊆ R
  /-- `X ⊆ R`. -/ X_sub : X ⊆ R
  /-- `S` and `X` are disjoint. -/ disj : Disjoint S X
  /-- Cardinality `|S| = d`. -/ card_S : #S = d
  /-- Upper bound `|X| ≤ λ`. -/ card_X_le : #X ≤ lam
  /-- Multiplicity condition on `starSum c v S + projΓ Γ H' (d • C v)`. -/
  colourful : lam ≤ (X.image fun v ↦ starSum c v S + projΓ Γ H' (d • C v)).card

namespace StarGadget
section
variable {R₀ Γ₀ : Type*} [DecidableEq R₀] [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀}
  {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')] {R : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')}
  {C : R₀ → Γ₀} {d d₁ d₂ lam : ℕ}
/-- Construction of a `StarGadget` from a large candidate set `Y ⊆ R`. -/
theorem exists_of_large_set {S Y : Finset R₀} (hS : S ⊆ R) (hY : Y ⊆ R) (hdisj : Disjoint S Y)
    (hcS : #S = d) (hcol : lam ≤ (Y.image fun v ↦ starSum c v S + projΓ Γ H' (d • C v)).card) :
    Nonempty (StarGadget Γ H' R c C d lam) :=
  let ⟨X, hXY, hXc, hcol'⟩ := exists_subset_card_le_image _ hcol
  ⟨⟨S, X, hS, hXY.trans hY, hdisj.mono_right hXY, hcS, hXc, hcol'⟩⟩
/-- Contrapositive bound when no `(d, λ)`-star gadget exists in `R`. -/
theorem card_image_lt_of_not_nonempty (hno : ¬ Nonempty (StarGadget Γ H' R c C d lam))
    {S Y : Finset R₀} (hS : S ⊆ R) (hY : Y ⊆ R) (hdisj : Disjoint S Y) (hcS : #S = d) :
    (Y.image fun v ↦ starSum c v S + projΓ Γ H' (d • C v)).card < lam := by
  by_contra! hle; exact hno (exists_of_large_set hS hY hdisj hcS hle)
/-- When no `(d, 2)`-star gadget exists in `R`, vertices outside `S` have equal star eval. -/
theorem eq_of_not_nonempty_two (hno : ¬ Nonempty (StarGadget Γ H' R c C d 2))
    {S : Finset R₀} (hS : S ⊆ R) (hcS : #S = d) {a₁ a₂ : R₀} (ha₁R : a₁ ∈ R) (ha₂R : a₂ ∈ R)
    (ha₁S : a₁ ∉ S) (ha₂S : a₂ ∉ S) : starSum c a₁ S + projΓ Γ H' (d • C a₁) =
      starSum c a₂ S + projΓ Γ H' (d • C a₂) := by
  have hlt := card_image_lt_of_not_nonempty hno hS
    (insert_subset_iff.mpr ⟨ha₁R, singleton_subset_iff.mpr ha₂R⟩)
    (disjoint_insert_right.mpr ⟨ha₁S, disjoint_singleton_right.mpr ha₂S⟩) hcS
  apply card_le_one.mp (Nat.lt_succ_iff.mp hlt) <;> exact mem_image_of_mem _ (by simp)
/-- Converting a `(d₁, λ)`-star gadget into a `(d₁, d₂, m, λ)`-gadget (`zero_sum.tex:611`). -/
theorem toGadgetLeft (sg : StarGadget Γ H' R c C d₁ lam) {d₂ m : ℕ} (hlam : 1 ≤ lam)
    (hm₁ : m + 1 ≤ d₁) (hm₂ : m + 1 ≤ d₂) (hR : d₂ - m - 1 ≤ #(R \ (sg.S ∪ sg.X))) :
    Nonempty (Gadget Γ H' R c C d₁ d₂ m lam) := by
  obtain ⟨w₂, hw₂S⟩ := card_pos.mp (by rw [sg.card_S]; omega : 0 < #sg.S)
  obtain ⟨M, hMS', hM_card⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem hw₂S, sg.card_S]; omega : m ≤ #(sg.S.erase w₂))
  let D₁ := sg.S.erase w₂ \ M; obtain ⟨D₂, hD₂_sub, hD₂_card⟩ := exists_subset_card_eq hR
  have hD₁S : D₁ ⊆ sg.S := sdiff_subset.trans (erase_subset _ _)
  have hMS : M ⊆ sg.S := hMS'.trans (erase_subset _ _)
  have hD₂SX : Disjoint D₂ (sg.S ∪ sg.X) := disjoint_sdiff_self_left.mono_left hD₂_sub
  have hcD₁ : #D₁ = d₁ - m - 1 := by
    rw [card_sdiff, inter_eq_left.mpr hMS', hM_card, card_erase_of_mem hw₂S, sg.card_S]; omega
  let shift := starSum c w₂ (D₂ ∪ M) + projΓ Γ H' (d₂ • C w₂)
  have hsub : (sg.X.image fun v₁ ↦ starSum c v₁ sg.S + projΓ Γ H' (d₁ • C v₁)).image
      (· + shift) ⊆ (sg.X ×ˢ {w₂}).image fun uv ↦
        gadgetEval Γ H' c C d₁ d₂ (D₁ ∪ M) (D₂ ∪ M) uv.1 uv.2 := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(v₁, w₂), mem_product.mpr ⟨hv₁, by simp⟩, ?_⟩
    rw [gadgetEval_def, sdiff_union_of_subset hMS', ← starSum_erase c v₁ hw₂S]; dsimp [shift]; abel
  refine ⟨⟨D₁, D₂, M, sg.X, {w₂}, fun _ ↦ ∅, hD₁S.trans sg.S_sub, hD₂_sub.trans sdiff_subset,
    hMS.trans sg.S_sub, sg.X_sub, singleton_subset_iff.mpr (sg.S_sub hw₂S),
    fun _ _ ↦ empty_subset _,
    (hD₂SX.mono_right subset_union_left).symm.mono_left hD₁S, disjoint_sdiff_self_left,
    (hD₂SX.mono_right subset_union_left).mono_right hMS, disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨sg.disj.symm.mono_right hD₁S,
        (hD₂SX.mono_right subset_union_right).symm⟩, sg.disj.symm.mono_right hMS⟩,
    disjoint_singleton_left.mpr <| notMem_union.mpr ⟨notMem_union.mpr
      ⟨fun h ↦ notMem_erase w₂ sg.S (sdiff_subset h), disjoint_right.mp
        (hD₂SX.mono_right subset_union_left) hw₂S⟩, fun h ↦ notMem_erase w₂ sg.S (hMS' h)⟩,
    disjoint_singleton_right.mpr (disjoint_left.mp sg.disj hw₂S), fun _ _ ↦ disjoint_empty_left _,
    fun _ _ _ _ _ ↦ disjoint_empty_left _, hm₁, hm₂, hcD₁, hD₂_card, hM_card, sg.card_X_le,
    card_singleton w₂ ▸ hlam, fun _ _ _ hw ↦ (notMem_empty _ hw).elim, sg.colourful.trans <|
      (card_image_of_injective _ (add_left_injective shift)).symm.trans_le (card_le_card hsub)⟩⟩
/-- Converting a `(d₂, λ)`-star gadget into a `(d₁, d₂, m, λ)`-gadget (`zero_sum.tex:611`). -/
theorem toGadgetRight (sg : StarGadget Γ H' R c C d₂ lam) {d₁ m : ℕ} (hlam : 1 ≤ lam)
    (hm₁ : m + 1 ≤ d₁) (hm₂ : m + 1 ≤ d₂) (hR : d₁ - m - 1 ≤ #(R \ (sg.S ∪ sg.X))) :
    Nonempty (Gadget Γ H' R c C d₁ d₂ m lam) := (sg.toGadgetLeft hlam hm₂ hm₁ hR).map swapGadget
end
end StarGadget

/-! ### 3. Realization Families (`\label{def:realization}`) and Disjoint Union (`⊕`) -/

/-- A realization family of partial embeddings `V → Option R₀` (`\label{def:realization}`). -/
@[ext]
structure RealizationFamily {V : Type*} (G : SimpleGraph V) (R₀ : Type*) where
  /-- Domain `V_F ⊆ V(G)` of the partial maps. -/ dom : Finset V
  /-- Designated free vertices `ι(F) ⊆ V_F`. -/ free : Finset V
  /-- `free` is a subset of `dom`. -/ free_sub : free ⊆ dom
  /-- Free vertices have neighbors in `dom`. -/ free_closed : ∀ u ∈ free, ∀ w, G.Adj u w → w ∈ dom
  /-- Host vertex pool `pool ⊆ R₀` containing all image vertices. -/ pool : Finset R₀
  /-- Nonempty finset of partial maps `f : V → Option R₀`. -/ maps : Finset (V → Option R₀)
  /-- Nonemptiness of `maps`. -/ maps_nonempty : maps.Nonempty
  /-- Support `(f v).isSome ↔ v ∈ dom`. -/ maps_dom : ∀ f ∈ maps, ∀ v, (f v).isSome ↔ v ∈ dom
  /-- Values lie in `pool`. -/ maps_pool : ∀ f ∈ maps, ∀ v ∈ dom, ∀ r, f v = some r → r ∈ pool
  /-- Injectivity on `dom`. -/ maps_inj : ∀ f ∈ maps, ∀ u ∈ dom, ∀ v ∈ dom, f u = f v → u = v
  /-- Constancy on fixed vertices `dom \ free`. -/
  maps_const_fixed : ∀ f ∈ maps, ∀ g ∈ maps, ∀ v ∈ dom, v ∉ free → f v = g v

section MergeOpt
variable {V R₀ : Type*}
/-- Merging two partial maps `V → Option R₀`. -/ def mergeOpt (f f' : V → Option R₀)
    (v : V) : Option R₀ := (f v).or (f' v)
/-- Expansion of `mergeOpt`. -/ theorem mergeOpt_def (f f' : V → Option R₀) :
    mergeOpt f f' = fun v ↦ (f v).or (f' v) := by rfl
/-- Evaluation of `mergeOpt`. -/ @[simp] theorem mergeOpt_apply (f f' : V → Option R₀) (v) :
    mergeOpt f f' v = (f v).or (f' v) := by rfl
/-- `mergeOpt f f' v = f v` when `(f v).isSome`. -/ theorem mergeOpt_eq_left_of_isSome
    {f f' : V → Option R₀} {v : V} (hv : (f v).isSome) : mergeOpt f f' v = f v := by
  rcases Option.isSome_iff_exists.mp hv with ⟨r, hr⟩; simp [hr]
/-- `mergeOpt f f' v = f' v` when `f v = none`. -/ theorem mergeOpt_eq_right_of_eq_none
    {f f' : V → Option R₀} {v : V} (hv : f v = none) : mergeOpt f f' v = f' v := by simp [hv]
/-- Left identity for `mergeOpt`. -/ @[simp] theorem mergeOpt_none_left (f : V → Option R₀) :
    mergeOpt (fun _ ↦ none) f = f := by rfl
/-- Right identity for `mergeOpt`. -/ @[simp] theorem mergeOpt_none_right (f : V → Option R₀) :
    mergeOpt f (fun _ ↦ none) = f := by funext v; rw [mergeOpt_apply]; cases f v <;> rfl
end MergeOpt

private lemma mem_prod_image {α β γ : Type*} [DecidableEq γ] {A : Finset α} {B : Finset β}
    {g : α → β → γ} {y : γ} (hy : y ∈ (A ×ˢ B).image fun p ↦ g p.1 p.2) :
    ∃ a ∈ A, ∃ b ∈ B, g a b = y :=
  let ⟨p, h, hp⟩ := mem_image.mp hy; ⟨p.1, (mem_product.mp h).1, p.2, (mem_product.mp h).2, hp⟩

namespace RealizationFamily
section Basic
variable {V R₀ : Type*} {G : SimpleGraph V} (F : RealizationFamily G R₀)
/-- Outside `F.dom`, every `f ∈ F.maps` is `none`. -/ theorem maps_eq_none_of_notMem
    {f : V → Option R₀} (hf : f ∈ F.maps) {v : V} (hv : v ∉ F.dom) : f v = none :=
  Option.not_isSome_iff_eq_none.mp fun h ↦ hv ((F.maps_dom f hf v).mp h)
/-- Inside `F.dom`, every `f ∈ F.maps` is `some r` in `F.pool`. -/ theorem
    maps_exists_some_of_mem {f : V → Option R₀} (hf : f ∈ F.maps) {v : V} (hv : v ∈ F.dom) :
    ∃ r ∈ F.pool, f v = some r :=
  let ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((F.maps_dom f hf v).mpr hv)
  ⟨r, F.maps_pool f hf v hv r hr, hr⟩
/-- Constancy on `F.dom \ F.free`. -/ theorem maps_const_fixed_sdiff [DecidableEq V]
    {f g : V → Option R₀} (hf : f ∈ F.maps) (hg : g ∈ F.maps) {v : V} (hv : v ∈ F.dom \ F.free) :
    f v = g v := F.maps_const_fixed f hf g hg v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
/-- Lifting a full-domain map `f ∈ F.maps` to a total injection `V → R₀`. -/ theorem
    exists_inj_map_of_dom_univ [Fintype V] (hdom : F.dom = Finset.univ) {f : V → Option R₀}
    (hf : f ∈ F.maps) : ∃ g : V → R₀, (∀ v, f v = some (g v)) ∧ Function.Injective g ∧
      (∀ v, g v ∈ F.pool) ∧ (∀ f' ∈ F.maps, ∀ v ∉ F.free, f' v = some (g v)) := by
  have hs (v : V) : ∃ r, f v = some r :=
    Option.isSome_iff_exists.mp ((F.maps_dom f hf v).mpr (hdom ▸ mem_univ v))
  refine ⟨fun v ↦ Classical.choose (hs v), fun v ↦ Classical.choose_spec (hs v), fun u v huv ↦
    F.maps_inj f hf u (hdom ▸ mem_univ u) v (hdom ▸ mem_univ v)
      ((Classical.choose_spec (hs u)).trans
        (congrArg some huv |>.trans (Classical.choose_spec (hs v)).symm)),
    fun v ↦ F.maps_pool f hf
    v (hdom ▸ mem_univ v) _ (Classical.choose_spec (hs v)), fun f' hf' v hv ↦
    F.maps_const_fixed f' hf' f hf v (hdom ▸ mem_univ v) hv ▸ Classical.choose_spec (hs v)⟩
end Basic

section Constructors
variable {V R₀ : Type*} (G : SimpleGraph V)
/-- Empty-domain realization (`zero_sum.tex:744`). -/ def empty (R₀ : Type*) :
    RealizationFamily G R₀ :=
  ⟨∅, ∅, Subset.rfl, fun _ hu ↦ (notMem_empty _ hu).elim, ∅, {fun _ ↦ none}, singleton_nonempty _,
    fun f hf v ↦ by rw [mem_singleton.mp hf]; simp, fun _ _ _ hv ↦ (notMem_empty _ hv).elim,
    fun _ _ _ hu ↦ (notMem_empty _ hu).elim, fun _ _ _ _ _ hv _ ↦ (notMem_empty _ hv).elim⟩
/-- `empty.dom`. -/ @[simp] theorem dom_empty (R₀ : Type*) : (empty G R₀).dom = ∅ := by rfl
/-- `empty.free`. -/ @[simp] theorem free_empty (R₀ : Type*) : (empty G R₀).free = ∅ := by rfl
/-- `empty.pool`. -/ @[simp] theorem pool_empty (R₀ : Type*) : (empty G R₀).pool = ∅ := by rfl
/-- Maps of `empty`. -/ @[simp] theorem maps_empty (R₀ : Type*) :
    (empty G R₀).maps = {fun _ ↦ none} := by rfl

section SingletonAPI
variable (dom : Finset V) (pool : Finset R₀) (f : V → Option R₀)
  (hf_dom : ∀ v, (f v).isSome ↔ v ∈ dom) (hf_pool : ∀ v ∈ dom, ∀ r, f v = some r → r ∈ pool)
  (hf_inj : ∀ u ∈ dom, ∀ v ∈ dom, f u = f v → u = v)
/-- Singleton realization `{f}` on `dom` (`zero_sum.tex:738`). -/ def singleton :
    RealizationFamily G R₀ :=
  ⟨dom, ∅, empty_subset dom, fun _ hu ↦ (notMem_empty _ hu).elim, pool, {f}, singleton_nonempty f,
    fun _ hg ↦ mem_singleton.mp hg ▸ hf_dom, fun _ hg ↦ mem_singleton.mp hg ▸ hf_pool,
    fun _ hg ↦ mem_singleton.mp hg ▸ hf_inj,
    fun _ hg₁ _ hg₂ _ _ _ ↦ by rw [mem_singleton.mp hg₁, mem_singleton.mp hg₂]⟩
/-- Domain of `singleton`. -/ @[simp] theorem dom_singleton :
    (singleton G dom pool f hf_dom hf_pool hf_inj).dom = dom := by rfl
/-- Free set of `singleton`. -/ @[simp] theorem free_singleton :
    (singleton G dom pool f hf_dom hf_pool hf_inj).free = ∅ := by rfl
/-- Pool of `singleton`. -/ @[simp] theorem pool_singleton :
    (singleton G dom pool f hf_dom hf_pool hf_inj).pool = pool := by rfl
/-- Maps of `singleton`. -/ @[simp] theorem maps_singleton :
    (singleton G dom pool f hf_dom hf_pool hf_inj).maps = {f} := by rfl
end SingletonAPI

section OfInjOnAPI
variable [DecidableEq V] (dom : Finset V) (pool : Finset R₀) (g : V → R₀)
  (hg_pool : ∀ v ∈ dom, g v ∈ pool) (hg_inj : Set.InjOn g dom)
/-- Singleton realization built from `g : V → R₀` injective on `dom`. -/ def ofInjOn :
    RealizationFamily G R₀ :=
  singleton G dom pool (fun v ↦ if v ∈ dom then some (g v) else none)
    (fun v ↦ by by_cases hv : v ∈ dom <;> simp [hv])
    (fun v hv r hr ↦ (Option.some.inj (ite_eq_left_iff.mpr (absurd hv) ▸ hr)) ▸ hg_pool v hv)
    (fun u hu v hv huv ↦ by
      rw [ite_eq_left_iff.mpr (absurd hu), ite_eq_left_iff.mpr (absurd hv)] at huv
      exact hg_inj hu hv (Option.some.inj huv))
/-- Domain of `ofInjOn`. -/ @[simp] theorem dom_ofInjOn :
    (ofInjOn G dom pool g hg_pool hg_inj).dom = dom := by rfl
/-- Free set of `ofInjOn`. -/ @[simp] theorem free_ofInjOn :
    (ofInjOn G dom pool g hg_pool hg_inj).free = ∅ := by rfl
/-- Pool of `ofInjOn`. -/ @[simp] theorem pool_ofInjOn :
    (ofInjOn G dom pool g hg_pool hg_inj).pool = pool := by rfl
/-- Maps of `ofInjOn`. -/ @[simp] theorem maps_ofInjOn :
    (ofInjOn G dom pool g hg_pool hg_inj).maps = {fun v ↦ if v ∈ dom then some (g v) else none} :=
  by rfl
end OfInjOnAPI
end Constructors

/-- Disjoint union `F ⊕ F'` of two realization families (`zero_sum.tex:738-744`). -/
def oplus {V R₀ : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableEq R₀]
    [DecidableEq (V → Option R₀)] (F F' : RealizationFamily G R₀)
    (hdom : Disjoint F.dom F'.dom) (hpool : Disjoint F.pool F'.pool) :
    RealizationFamily G R₀ where
  dom := F.dom ∪ F'.dom; free := F.free ∪ F'.free; pool := F.pool ∪ F'.pool
  free_sub := union_subset_union F.free_sub F'.free_sub
  free_closed := fun _ hu _ hw ↦ (mem_union.mp hu).elim
    (fun h ↦ mem_union_left _ (F.free_closed _ h _ hw))
    (fun h ↦ mem_union_right _ (F'.free_closed _ h _ hw))
  maps := (F.maps ×ˢ F'.maps).image fun p ↦ mergeOpt p.1 p.2
  maps_nonempty := (F.maps_nonempty.product F'.maps_nonempty).image _
  maps_dom := fun _ hh v ↦ by
    obtain ⟨f, hf, f', hf', rfl⟩ := mem_prod_image hh
    rw [mergeOpt_apply, Option.isSome_or, Bool.or_eq_true, F.maps_dom f hf, F'.maps_dom f' hf',
      mem_union]
  maps_pool := fun _ hh v hv r hr ↦ by
    obtain ⟨f, hf, f', hf', rfl⟩ := mem_prod_image hh
    exact (mem_union.mp hv).elim (fun hv ↦ mem_union_left _ (F.maps_pool f hf v hv r (by
      rwa [mergeOpt_eq_left_of_isSome ((F.maps_dom f hf v).mpr hv)] at hr)))
      (fun hv ↦ mem_union_right _ (F'.maps_pool f' hf' v hv r (by
        rwa [mergeOpt_eq_right_of_eq_none (F.maps_eq_none_of_notMem hf
          (disjoint_right.mp hdom hv))] at hr)))
  maps_inj := fun _ hh u hu v hv huv ↦ by
    obtain ⟨f, hf, f', hf', rfl⟩ := mem_prod_image hh
    have hL w (hw : w ∈ F.dom) := mergeOpt_eq_left_of_isSome (f' := f') ((F.maps_dom f hf w).mpr hw)
    have hR w (hw : w ∈ F'.dom) := mergeOpt_eq_right_of_eq_none (f' := f')
      (F.maps_eq_none_of_notMem hf (disjoint_right.mp hdom hw))
    have hLR {a b} (ha : a ∈ F.dom) (hb : b ∈ F'.dom) : mergeOpt f f' a ≠ mergeOpt f f' b := by
      obtain ⟨_, hp1, hr1⟩ := F.maps_exists_some_of_mem hf ha
      obtain ⟨_, hp2, hr2⟩ := F'.maps_exists_some_of_mem hf' hb; rw [hL a ha, hR b hb, hr1, hr2]
      exact fun e ↦ disjoint_left.mp hpool hp1 (Option.some.inj e ▸ hp2)
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · rw [hL u hu, hL v hv] at huv; exact F.maps_inj f hf u hu v hv huv
    · exact (hLR hu hv huv).elim
    · exact (hLR hv hu huv.symm).elim
    · rw [hR u hu, hR v hv] at huv; exact F'.maps_inj f' hf' u hu v hv huv
  maps_const_fixed := fun _ hh₁ _ hh₂ v hv hnv ↦ by
    obtain ⟨f₁, hf₁, f₁', hf₁', rfl⟩ := mem_prod_image hh₁
    obtain ⟨f₂, hf₂, f₂', hf₂', rfl⟩ := mem_prod_image hh₂
    exact (mem_union.mp hv).elim (fun hv ↦ by
      rw [mergeOpt_eq_left_of_isSome ((F.maps_dom f₁ hf₁ v).mpr hv),
        mergeOpt_eq_left_of_isSome ((F.maps_dom f₂ hf₂ v).mpr hv)]
      exact F.maps_const_fixed f₁ hf₁ f₂ hf₂ v hv fun h ↦ hnv (mem_union_left _ h)) (fun hv ↦ by
      rw [mergeOpt_eq_right_of_eq_none (F.maps_eq_none_of_notMem hf₁ (disjoint_right.mp hdom hv)),
        mergeOpt_eq_right_of_eq_none (F.maps_eq_none_of_notMem hf₂ (disjoint_right.mp hdom hv))]
      exact F'.maps_const_fixed f₁' hf₁' f₂' hf₂' v hv fun h ↦ hnv (mem_union_right _ h))

section OplusAPI
variable {V R₀ : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableEq R₀]
  [DecidableEq (V → Option R₀)]
  (F F' : RealizationFamily G R₀) (hdom : Disjoint F.dom F'.dom) (hpool : Disjoint F.pool F'.pool)
/-- Domain of `F.oplus F'`. -/ @[simp] theorem dom_oplus :
    (F.oplus F' hdom hpool).dom = F.dom ∪ F'.dom := by rfl
/-- Free set of `F.oplus F'`. -/ @[simp] theorem free_oplus :
    (F.oplus F' hdom hpool).free = F.free ∪ F'.free := by rfl
/-- Pool of `F.oplus F'`. -/ @[simp] theorem pool_oplus :
    (F.oplus F' hdom hpool).pool = F.pool ∪ F'.pool := by rfl
/-- Expansion of `(F.oplus F').maps`. -/ theorem maps_oplus :
    (F.oplus F' hdom hpool).maps = (F.maps ×ˢ F'.maps).image fun p ↦ mergeOpt p.1 p.2 := by rfl
/-- Membership in `(F.oplus F').maps`. -/ @[simp] theorem mem_maps_oplus (h : V → Option R₀) :
    h ∈ (F.oplus F' hdom hpool).maps ↔ ∃ f ∈ F.maps, ∃ f' ∈ F'.maps, mergeOpt f f' = h :=
  ⟨mem_prod_image, fun ⟨f, hf, f', hf', heq⟩ ↦
    maps_oplus F F' hdom hpool ▸ mem_image.mpr ⟨(f, f'), mem_product.mpr ⟨hf, hf'⟩, heq⟩⟩
/-- Left identity `empty ⊕ F = F`. -/ @[simp] theorem empty_oplus
    (hd : Disjoint (empty G R₀).dom F.dom) (hp : Disjoint (empty G R₀).pool F.pool) :
    (empty G R₀).oplus F hd hp = F :=
  RealizationFamily.ext (by simp) (by simp) (by simp) (Finset.ext fun _ ↦ by simp)
/-- Right identity `F ⊕ empty = F`. -/ @[simp] theorem oplus_empty
    (hd : Disjoint F.dom (empty G R₀).dom) (hp : Disjoint F.pool (empty G R₀).pool) :
    F.oplus (empty G R₀) hd hp = F :=
  RealizationFamily.ext (by simp) (by simp) (by simp) (Finset.ext fun _ ↦ by simp)
end OplusAPI
end RealizationFamily

/-! ### 4. Evaluation Maps (`evalMap`, `evalSet`), `oplus` Shifts, and Blueprint Realizations -/
section Evaluation

private lemma oplus_cross_edge_const {V R₀ : Type*} [DecidableEq V] {G : SimpleGraph V}
    (F F' : RealizationFamily G R₀) (hdom : Disjoint F.dom F'.dom) {f₀ f f₀' f' : V → Option R₀}
    (hf₀ : f₀ ∈ F.maps) (hf : f ∈ F.maps) (hf₀' : f₀' ∈ F'.maps) (hf' : f' ∈ F'.maps)
    {e : Sym2 V} (heG : e ∈ G.edgeSet) (hsub : e.toFinset ⊆ F.dom ∪ F'.dom)
    (hn1 : ¬ e.toFinset ⊆ F.dom) (hn2 : ¬ e.toFinset ⊆ F'.dom) :
    ∀ z ∈ e, mergeOpt f f' z = mergeOpt f₀ f₀' z := by
  induction e using Sym2.inductionOn with | hf x y =>
  have hfix u w (huw : G.Adj u w) (heq : s(u, w) = s(x, y)) :
      mergeOpt f f' u = mergeOpt f₀ f₀' u := by
    have hu : u ∈ F.dom ∪ F'.dom := hsub (heq ▸ by simp)
    have hnw {A} (hn : ¬ s(x, y).toFinset ⊆ A) (huA : u ∈ A) : w ∉ A := fun hw ↦
      (heq ▸ hn) fun _ ht ↦ (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp ht)).elim (· ▸ huA) (· ▸ hw)
    rcases mem_union.mp hu with h | h
    · rw [mergeOpt_eq_left_of_isSome ((F.maps_dom f hf u).mpr h), mergeOpt_eq_left_of_isSome
        ((F.maps_dom f₀ hf₀ u).mpr h)]
      exact F.maps_const_fixed f hf f₀ hf₀ u h fun k ↦ hnw hn1 h (F.free_closed u k w huw)
    · have hnd := disjoint_right.mp hdom h
      rw [mergeOpt_eq_right_of_eq_none (F.maps_eq_none_of_notMem hf hnd),
        mergeOpt_eq_right_of_eq_none (F.maps_eq_none_of_notMem hf₀ hnd)]
      exact F'.maps_const_fixed f' hf' f₀' hf₀' u h fun k ↦ hnw hn2 h (F'.free_closed u k w huw)
  exact fun z hz ↦ (Sym2.mem_iff.mp hz).elim
    (fun h ↦ h.symm ▸ hfix x y heG rfl) (fun h ↦ h.symm ▸ hfix y x heG.symm Sym2.eq_swap)

section EvalOf
variable {V R₀ M : Type*} [DecidableEq V] [DecidableEq R₀] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [AddCommMonoid M] (c : TopEdgeLabeling R₀ M) (vEval : ℕ → R₀ → M)
private def evalMapOf (F : RealizationFamily G R₀) (f : V → Option R₀) : M :=
  ∑ u ∈ F.free, optVertexColor (vEval (G.degree u)) (f u) +
    ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F.dom), optEdgeColorSym2 c f e
private def evalSetOf [DecidableEq M] (F : RealizationFamily G R₀) : Finset M :=
  F.maps.image (evalMapOf c vEval F)
private lemma evalMapOf_compRight {N : Type*} [AddCommMonoid N] (φ : M →+ N)
    (F : RealizationFamily G R₀) (f : V → Option R₀) :
    evalMapOf (c.compRight φ) (fun d r ↦ φ (vEval d r)) F f = φ (evalMapOf c vEval F f) := by
  rw [evalMapOf, evalMapOf, map_add, map_sum, map_sum]; exact congrArg₂ (· + ·)
    (sum_congr rfl fun u _ ↦ (optVertexColor_comp φ (vEval (G.degree u)) (f u)).symm)
    (sum_congr rfl fun e _ ↦ optEdgeColorSym2_compRight c φ f e)
private lemma evalSetOf_oplus [DecidableEq M] [DecidableEq (V → Option R₀)]
    (F F' : RealizationFamily G R₀) (hdom : Disjoint F.dom F'.dom)
    (hpool : Disjoint F.pool F'.pool) : ∃ cShift : M, evalSetOf c vEval (F.oplus F' hdom hpool) =
      evalSetOf c vEval F + evalSetOf c vEval F' + {cShift} := by
  obtain ⟨f₀, hf₀⟩ := F.maps_nonempty; obtain ⟨f₀', hf₀'⟩ := F'.maps_nonempty
  let E_all := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ F.dom ∪ F'.dom
  let E₁₂ := (E_all.filter fun e ↦ ¬ e.toFinset ⊆ F.dom).filter fun e ↦ ¬ e.toFinset ⊆ F'.dom
  let cShift := ∑ e ∈ E₁₂, optEdgeColorSym2 c (mergeOpt f₀ f₀') e
  have hE1 : E_all.filter (fun e ↦ e.toFinset ⊆ F.dom) = G.edgeFinset.filter
      (fun e ↦ e.toFinset ⊆ F.dom) := by
    rw [filter_filter]
    exact filter_congr fun _ _ ↦ and_iff_right_of_imp (·.trans subset_union_left)
  have hE2 : (E_all.filter fun e ↦ ¬ e.toFinset ⊆ F.dom).filter (fun e ↦ e.toFinset ⊆ F'.dom) =
      G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F'.dom) := by
    rw [filter_filter, filter_filter]; refine filter_congr fun e _ ↦
      ⟨fun h ↦ h.2.2, fun h2 ↦ ⟨h2.trans subset_union_right, fun h1 ↦ ?_, h2⟩⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact disjoint_left.mp hdom (h1 hx) (h2 hx)
  have hcShift f (hf : f ∈ F.maps) f' (hf' : f' ∈ F'.maps) :
      evalMapOf c vEval (F.oplus F' hdom hpool) (mergeOpt f f') =
        evalMapOf c vEval F f + evalMapOf c vEval F' f' + cShift := by
    have hL x (hx : x ∈ F.dom) :=
      mergeOpt_eq_left_of_isSome (f' := f') ((F.maps_dom f hf x).mpr hx)
    have hR x (hx : x ∈ F'.dom) := mergeOpt_eq_right_of_eq_none (f' := f')
      (F.maps_eq_none_of_notMem hf (disjoint_right.mp hdom hx))
    have hV1 : ∑ u ∈ F.free, optVertexColor (vEval (G.degree u)) (mergeOpt f f' u) =
        ∑ u ∈ F.free, optVertexColor (vEval (G.degree u)) (f u) :=
      sum_congr rfl fun u hu ↦ congrArg _ (hL u (F.free_sub hu))
    have hV2 : ∑ u ∈ F'.free, optVertexColor (vEval (G.degree u)) (mergeOpt f f' u) =
        ∑ u ∈ F'.free, optVertexColor (vEval (G.degree u)) (f' u) :=
      sum_congr rfl fun u hu ↦ congrArg _ (hR u (F'.free_sub hu))
    have hE1' : ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F.dom),
        optEdgeColorSym2 c (mergeOpt f f') e =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F.dom), optEdgeColorSym2 c f e :=
      sum_congr rfl fun e he ↦
        optEdgeColorSym2_congr c fun x hx ↦ hL x ((mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hx))
    have hE2' : ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F'.dom),
        optEdgeColorSym2 c (mergeOpt f f') e =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F'.dom), optEdgeColorSym2 c f' e :=
      sum_congr rfl fun e he ↦
        optEdgeColorSym2_congr c fun x hx ↦ hR x ((mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hx))
    have hE12' : ∑ e ∈ E₁₂, optEdgeColorSym2 c (mergeOpt f f') e = cShift :=
      sum_congr rfl fun e he ↦ optEdgeColorSym2_congr c fun z hz ↦ by
        simp only [E₁₂, E_all, mem_filter] at he
        exact oplus_cross_edge_const F F' hdom hf₀ hf hf₀' hf'
          (G.mem_edgeFinset.mp he.1.1.1) he.1.1.2 he.1.2 he.2 z hz
    rw [evalMapOf, evalMapOf, evalMapOf, RealizationFamily.free_oplus,
      sum_union (hdom.mono F.free_sub F'.free_sub)]
    change (∑ u ∈ F.free, _ + ∑ u ∈ F'.free, _) +
      ∑ e ∈ E_all, optEdgeColorSym2 c (mergeOpt f f') e = _
    rw [← sum_filter_add_sum_filter_not E_all (fun e ↦ e.toFinset ⊆ F.dom),
      ← sum_filter_add_sum_filter_not (E_all.filter fun e ↦ ¬ e.toFinset ⊆ F.dom)
        (fun e ↦ e.toFinset ⊆ F'.dom),
      hE1, hE2, hV1, hV2, hE1', hE2', hE12']; abel
  refine ⟨cShift, Finset.ext fun z ↦ ?_⟩
  simp only [evalSetOf, mem_image, RealizationFamily.mem_maps_oplus, mem_add, mem_singleton]
  constructor
  · rintro ⟨_, ⟨f, hf, f', hf', rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, rfl⟩, cShift, rfl, (hcShift f hf f' hf').symm⟩
  · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨mergeOpt f f', ⟨f, hf, f', hf', rfl⟩, hcShift f hf f' hf'⟩
end EvalOf

section EvalSubAndQuot
variable {V R₀ Γ₀ : Type*} [DecidableEq V] [DecidableEq R₀] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [AddCommGroup Γ₀] (Γ : AddSubgroup Γ₀)
section Sub
variable (c : TopEdgeLabeling R₀ Γ) (C : R₀ → Γ₀)
/-- `Γ`-valued evaluation map. -/ noncomputable def evalMapSub (F : RealizationFamily G R₀)
    (f : V → Option R₀) : Γ := evalMapOf c (fun d r ↦ projSub Γ (d • C r)) F f
/-- Expansion of `evalMapSub`. -/ theorem evalMapSub_def (F : RealizationFamily G R₀)
    (f : V → Option R₀) : evalMapSub Γ c C F f = ∑ u ∈ F.free, optVertexColor (fun r ↦
      projSub Γ (G.degree u • C r)) (f u) + ∑ e ∈ G.edgeFinset.filter (fun e ↦
        e.toFinset ⊆ F.dom), optEdgeColorSym2 c f e := by rfl
variable [DecidableEq Γ]
/-- `Γ`-valued evaluation set. -/ noncomputable def evalSetSub (F : RealizationFamily G R₀) :
    Finset Γ := evalSetOf c (fun d r ↦ projSub Γ (d • C r)) F
/-- Expansion of `evalSetSub`. -/ theorem evalSetSub_def (F : RealizationFamily G R₀) :
    evalSetSub Γ c C F = F.maps.image (evalMapSub Γ c C F) := by rfl
/-- Membership in `evalSetSub`. -/ @[simp] theorem mem_evalSetSub (F : RealizationFamily G R₀)
    (g : Γ) : g ∈ evalSetSub Γ c C F ↔ ∃ f ∈ F.maps, evalMapSub Γ c C F f = g := mem_image
/-- Additivity of `evalSetSub` under `⊕` (`Remark \ref{oplus}`). -/ theorem evalSetSub_oplus
    [DecidableEq (V → Option R₀)] (F F' : RealizationFamily G R₀) (hdom : Disjoint F.dom F'.dom)
    (hpool : Disjoint F.pool F'.pool) : ∃ cShift : Γ, evalSetSub Γ c C (F.oplus F' hdom hpool) =
      evalSetSub Γ c C F + evalSetSub Γ c C F' + {cShift} :=
  evalSetOf_oplus c (fun d r ↦ projSub Γ (d • C r)) F F' hdom hpool
end Sub
/-- Full-domain identity for `evalMapSub` in `Γ₀` (`zero_sum.tex:980-984`). -/
theorem evalMap_full_eq (c₁ : TopEdgeLabeling R₀ Γ) (C : R₀ → Γ₀) {F : RealizationFamily G R₀}
    (hdom : F.dom = Finset.univ) {f : V → Option R₀} {g : V → R₀} (hg : ∀ v, f v = some (g v))
    (hmem : ∀ u ∈ F.free, G.degree u • C (g u) ∈ Γ) : (evalMapSub Γ c₁ C F f : Γ₀) =
      ∑ u ∈ F.free, G.degree u • C (g u) +
        ∑ e ∈ G.edgeFinset, ((edgeColorSym2 c₁ (e.map g) : Γ) : Γ₀) := by
  have hf : G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ F.dom) = G.edgeFinset :=
    filter_eq_self.mpr fun _ _ _ _ ↦ hdom ▸ mem_univ _
  change Γ.subtype (evalMapSub Γ c₁ C F f) = _
  rw [evalMapSub_def, hf, map_add, map_sum, map_sum]; exact congrArg₂ (· + ·)
    (sum_congr rfl fun u hu ↦ by
      rw [hg u, optVertexColor_some]; exact projSub_coe_of_mem Γ (hmem u hu))
    (sum_congr rfl fun e _ ↦ congrArg (fun m : Γ ↦ (m : Γ₀))
      (optEdgeColorSym2_eq_edgeColorSym2_map c₁ fun x _ ↦ hg x))
section Quot
variable (H' : AddSubgroup Γ) (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀)
/-- Quotient evaluation `c(h)` (`zero_sum.tex:760`). -/ noncomputable def evalMap
    (F : RealizationFamily G R₀) (f : V → Option R₀) : Γ ⧸ H' :=
  evalMapOf c (fun d r ↦ projΓ Γ H' (d • C r)) F f
/-- Expansion of `evalMap`. -/ theorem evalMap_def (F : RealizationFamily G R₀)
    (f : V → Option R₀) : evalMap Γ H' c C F f = ∑ u ∈ F.free, optVertexColor (fun r ↦
      projΓ Γ H' (G.degree u • C r)) (f u) + ∑ e ∈ G.edgeFinset.filter (fun e ↦
        e.toFinset ⊆ F.dom), optEdgeColorSym2 c f e := by rfl
/-- Quotient evaluation set `c(F)` (`zero_sum.tex:762`). -/ noncomputable def evalSet
    [DecidableEq (Γ ⧸ H')] (F : RealizationFamily G R₀) : Finset (Γ ⧸ H') :=
  evalSetOf c (fun d r ↦ projΓ Γ H' (d • C r)) F
/-- Expansion of `evalSet`. -/ theorem evalSet_def [DecidableEq (Γ ⧸ H')]
    (F : RealizationFamily G R₀) : evalSet Γ H' c C F = F.maps.image (evalMap Γ H' c C F) := by
  rfl
/-- Membership in `evalSet`. -/ @[simp] theorem mem_evalSet [DecidableEq (Γ ⧸ H')]
    (F : RealizationFamily G R₀) (q : Γ ⧸ H') :
    q ∈ evalSet Γ H' c C F ↔ ∃ f ∈ F.maps, evalMap Γ H' c C F f = q := mem_image
/-- Nonemptiness of `evalSet`. -/ theorem evalSet_nonempty [DecidableEq (Γ ⧸ H')]
    (F : RealizationFamily G R₀) : (evalSet Γ H' c C F).Nonempty := F.maps_nonempty.image _
/-- `evalSet` on `empty`. -/ @[simp] theorem evalSet_empty [DecidableEq (Γ ⧸ H')] :
    evalSet Γ H' c C (RealizationFamily.empty G R₀) = {0} := by simp [evalSet_def, evalMap_def]
/-- `evalSet` on a singleton has card `1`. -/ theorem card_evalSet_singleton
    [DecidableEq (Γ ⧸ H')] (dom : Finset V) (pool : Finset R₀) (f : V → Option R₀)
    (hf_dom hf_pool hf_inj) : (evalSet Γ H' c C (RealizationFamily.singleton G dom pool f
      hf_dom hf_pool hf_inj)).card = 1 := by
  rw [evalSet_def, RealizationFamily.maps_singleton, image_singleton, card_singleton]
/-- Additivity of `evalSet` under `⊕` (`Remark \ref{oplus}`). -/ theorem evalSet_oplus
    [DecidableEq (Γ ⧸ H')] [DecidableEq (V → Option R₀)] (F F' : RealizationFamily G R₀)
    (hdom : Disjoint F.dom F'.dom) (hpool : Disjoint F.pool F'.pool) : ∃ cShift : Γ ⧸ H',
      evalSet Γ H' c C (F.oplus F' hdom hpool) = evalSet Γ H' c C F + evalSet Γ H' c C F' +
        {cShift} := evalSetOf_oplus c (fun d r ↦ projΓ Γ H' (d • C r)) F F' hdom hpool
/-- Lifting between `c₁ : TopEdgeLabeling R₀ Γ` and `c₁.compRight (mk' H')`. -/
theorem evalMap_compRight (c₁ : TopEdgeLabeling R₀ Γ) (C : R₀ → Γ₀)
    (F : RealizationFamily G R₀) (f : V → Option R₀) : QuotientAddGroup.mk' H'
      (evalMapSub Γ c₁ C F f) = evalMap Γ H' (c₁.compRight (QuotientAddGroup.mk' H')) C F f := by
  change QuotientAddGroup.mk' H' (evalMapOf c₁ _ F f) = evalMapOf _ _ F f
  rw [← evalMapOf_compRight c₁ _ (QuotientAddGroup.mk' H')]; congr 1; funext d r
  exact projΓ_eq_mk'_projSub Γ H' (d • C r)
/-- Set-level lifting between `evalSetSub` and `evalSet`. -/ theorem evalSet_compRight
    [DecidableEq Γ] [DecidableEq (Γ ⧸ H')] (c₁ : TopEdgeLabeling R₀ Γ) (C : R₀ → Γ₀)
    (F : RealizationFamily G R₀) : (evalSetSub Γ c₁ C F).image (QuotientAddGroup.mk' H') =
      evalSet Γ H' (c₁.compRight (QuotientAddGroup.mk' H')) C F := by
  rw [evalSetSub_def, evalSet_def, image_image]
  exact image_congr fun f _ ↦ evalMap_compRight Γ H' c₁ C F f
end Quot
end EvalSubAndQuot

/-- A realization of a blueprint pair `p` at multiplicity `λ` (`\label{def:realization}`). -/
structure BlueprintRealization {V R₀ Γ₀ : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq R₀] [AddCommGroup Γ₀]
    (Γ : AddSubgroup Γ₀) (H' : AddSubgroup Γ) [DecidableEq (Γ ⧸ H')] (R : Finset R₀)
    (c : TopEdgeLabeling R₀ (Γ ⧸ H')) (C : R₀ → Γ₀) (p : BlueprintPair G)
    (P0 : Finpartition (Finset.univ : Finset V)) (lam : ℕ) where
  /-- `(d₁, d₂, m, λ)`-gadget. -/ gadget : Gadget Γ H' R c C p.type₁ p.type₂ p.commonCard lam
  /-- Realization family. -/ family : RealizationFamily G R₀
  /-- Domain `V_F`. -/ dom_eq : family.dom = p.iota ∪ p.zeta.biUnion P0.part
  /-- Free vertices `ι(p)`. -/ free_eq : family.free = p.iota
  /-- Target pool `V(γ)`. -/ pool_eq : family.pool = gadget.vertices
  /-- Cond (1): `|P_{f(u)}| = |π_u| - 1`. -/ bundle_card :
    ∀ f ∈ family.maps, ∀ u ∈ p.zeta, ∀ r : R₀, f u = some r → #(gadget.P r) = #(P0.part u) - 1
  /-- Cond (3a): `ζ₁Only` maps into `D₁`. -/ zeta₁Only_mem :
    ∀ f ∈ family.maps, ∀ u ∈ p.zeta₁Only, ∀ r : R₀, f u = some r → r ∈ gadget.D₁
  /-- Cond (3b): `ζ₂Only` maps into `D₂`. -/ zeta₂Only_mem :
    ∀ f ∈ family.maps, ∀ u ∈ p.zeta₂Only, ∀ r : R₀, f u = some r → r ∈ gadget.D₂
  /-- Cond (3c): `commonFixed` maps into `M`. -/ commonFixed_mem :
    ∀ f ∈ family.maps, ∀ u ∈ p.commonFixed, ∀ r : R₀, f u = some r → r ∈ gadget.M
  /-- Cond (4): `u' ∈ π_u \ {u}` maps into `P_{f u}`. -/ bundle_mem :
    ∀ f ∈ family.maps, ∀ u ∈ p.zeta, ∀ u' ∈ P0.part u \ {u},
      ∀ ru r' : R₀, f u = some ru → f u' = some r' → r' ∈ gadget.P ru
  /-- Cond (5): `(X₁, X₂)` surjects onto `(ι(Υ₁), ι(Υ₂))`. -/ free_surj :
    ∀ w₁ ∈ gadget.X₁, ∀ w₂ ∈ gadget.X₂, ∃ f ∈ family.maps,
      f p.fst.freeVertex = some w₁ ∧ f p.snd.freeVertex = some w₂
  /-- Cond (6): `ι(Υ₁), ι(Υ₂)` map into `X₁, X₂`. -/ free_mem :
    ∀ f ∈ family.maps, ∃ w₁ ∈ gadget.X₁, ∃ w₂ ∈ gadget.X₂,
      f p.fst.freeVertex = some w₁ ∧ f p.snd.freeVertex = some w₂

namespace BlueprintRealization
section
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [DecidableEq R₀] [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ}
  [DecidableEq (Γ ⧸ H')] {R : Finset R₀} {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀}
  {p : BlueprintPair G} {P0 : Finpartition (Finset.univ : Finset V)} {lam : ℕ}
  (br : BlueprintRealization Γ H' R c C p P0 lam)
/-- Every `u ∈ p.zeta` lies in `br.family.dom`. -/ theorem zeta_subset_dom :
    p.zeta ⊆ br.family.dom := fun u hu ↦
  br.dom_eq ▸ mem_union_right _ (mem_biUnion.mpr ⟨u, hu, P0.mem_part (mem_univ u)⟩)
/-- Condition (2): fixed vertices satisfy `f u = f' u' ↔ u = u'`. -/ theorem fixed_const_inj
    {f f' : V → Option R₀} (hf : f ∈ br.family.maps) (hf' : f' ∈ br.family.maps) {u u' : V}
    (hu : u ∈ p.zeta) (hu' : u' ∈ p.zeta) : f u = f' u' ↔ u = u' := by
  rw [br.family.maps_const_fixed f hf f' hf' u (br.zeta_subset_dom hu) (br.free_eq ▸
    disjoint_right.mp p.disjoint_iota_zeta hu)]
  exact ⟨br.family.maps_inj f' hf' u (br.zeta_subset_dom hu) u' (br.zeta_subset_dom hu'), (· ▸ rfl)⟩
/-- Every `u' ∈ P0.part u \ {u}` (`u ∈ p.zeta`) lies in `dom \ free`. -/
theorem bundle_mem_dom_not_free {u u' : V} (hu : u ∈ p.zeta) (hu' : u' ∈ P0.part u \ {u}) :
    u' ∈ br.family.dom ∧ u' ∉ br.family.free := by
  have hd : u' ∈ br.family.dom :=
    br.dom_eq ▸ mem_union_right _ (mem_biUnion.mpr ⟨u, hu, (mem_sdiff.mp hu').1⟩)
  refine ⟨hd, fun hfr ↦ ?_⟩; rw [br.free_eq, BlueprintPair.mem_iota] at hfr
  obtain ⟨f, hf⟩ := br.family.maps_nonempty
  obtain ⟨ru, _, hru⟩ := br.family.maps_exists_some_of_mem hf (br.zeta_subset_dom hu)
  obtain ⟨r', _, hr'⟩ := br.family.maps_exists_some_of_mem hf hd
  have hfix : ru ∈ br.gadget.fixed := by
    simp only [Gadget.fixed_def, mem_union]
    rcases mem_union.mp (p.zeta_eq_union ▸ hu) with h | h2
    · exact (mem_union.mp h).elim (fun h1 ↦ Or.inl (Or.inl (br.zeta₁Only_mem f hf u h1 ru hru)))
        (fun hm ↦ Or.inr (br.commonFixed_mem f hf u hm ru hru))
    · exact Or.inl (Or.inr (br.zeta₂Only_mem f hf u h2 ru hru))
  obtain ⟨w₁, hw₁, w₂, hw₂, hfw₁, hfw₂⟩ := br.free_mem f hf
  have hdj := disjoint_left.mp (br.gadget.disj_P_core ru hfix)
  have hrP := br.bundle_mem f hf u hu u' hu' ru r' hru hr'
  exact hfr.elim (fun h ↦ hdj (Option.some.inj (hfw₁ ▸ h ▸ hr') ▸ hrP) (mem_union_left _
    (mem_union_right _ hw₁))) (fun h ↦ hdj (Option.some.inj (hfw₂ ▸ h ▸ hr') ▸ hrP)
    (mem_union_right _ hw₂))
/-- Condition (4): `f u' = f' u'' ↔ u' = u''` on bundles. -/ theorem bundle_const_inj
    {f f' : V → Option R₀} (hf : f ∈ br.family.maps) (hf' : f' ∈ br.family.maps) {u u' u'' : V}
    (hu : u ∈ p.zeta) (hu' : u' ∈ P0.part u \ {u}) (hu'' : u'' ∈ P0.part u \ {u}) :
    f u' = f' u'' ↔ u' = u'' := by
  obtain ⟨hd', hnf'⟩ := br.bundle_mem_dom_not_free hu hu'
  obtain ⟨hd'', _⟩ := br.bundle_mem_dom_not_free hu hu''
  rw [br.family.maps_const_fixed f hf f' hf' u' hd' hnf']
  exact ⟨br.family.maps_inj f' hf' u' hd' u'' hd'', (· ▸ rfl)⟩
end
end BlueprintRealization

private lemma surj_of_inj_card_eq {V R₀ : Type*} {A : Finset V} {B : Finset R₀}
    (φ : (a : V) → a ∈ A → R₀) (hmap : ∀ a ha, φ a ha ∈ B)
    (hinj : ∀ a₁ ha₁ a₂ ha₂, φ a₁ ha₁ = φ a₂ ha₂ → a₁ = a₂) (hcard : #A = #B) :
    ∀ b ∈ B, ∃ a, ∃ ha : a ∈ A, φ a ha = b := by
  classical
  have hB : (A.attach.image fun a ↦ φ a.1 a.2) = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun a _ ↦ hmap a.1 a.2) (by rw [← hcard, ← card_attach (s := A)]; exact
      (card_image_of_injOn fun _ _ _ _ h ↦ Subtype.ext (hinj _ _ _ _ h)).symm.le)
  exact fun b hb ↦ let ⟨a, _, ha⟩ := mem_image.mp (hB.symm ▸ hb); ⟨a.1, a.2, ha⟩

private lemma free_edges_partition {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : BlueprintPair G} {dom free : Finset V} (hfs : free ⊆ dom)
    (hfe : free = p.iota) (hzd : p.zeta ⊆ dom) :
    G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ dom ∧ ¬ (e.toFinset ⊆ dom \ free)) =
      insert s(p.fst.freeVertex, p.snd.freeVertex)
        (((p.zeta₁Only ∪ p.commonFixed).image fun z ↦ s(p.fst.freeVertex, z)) ∪
          ((p.zeta₂Only ∪ p.commonFixed).image fun z ↦ s(p.snd.freeVertex, z))) := by
  have hz1 : p.zeta₁Only ⊆ p.zeta := p.zeta_eq_union ▸ subset_union_left.trans subset_union_left
  have hz2 : p.zeta₂Only ⊆ p.zeta := p.zeta_eq_union ▸ subset_union_right
  have hmk {a b} (hab : G.Adj a b) (ha : a ∈ free) (hb : b ∈ dom) : s(a, b) ∈ G.edgeFinset ∧
      s(a, b).toFinset ⊆ dom ∧ ¬ (s(a, b).toFinset ⊆ dom \ free) := ⟨G.mem_edgeFinset.mpr hab,
    fun _ hx ↦ (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx)).elim (· ▸ hfs ha) (· ▸ hb),
    fun h ↦ (mem_sdiff.mp (h (by simp))).2 ha⟩
  have hstep {u w} (huw : G.Adj u w) (hu : u ∈ p.iota) :
      s(u, w) = s(p.fst.freeVertex, p.snd.freeVertex) ∨
        (∃ z, (z ∈ p.zeta₁Only ∨ z ∈ p.commonFixed) ∧ s(p.fst.freeVertex, z) = s(u, w)) ∨
        (∃ z, (z ∈ p.zeta₂Only ∨ z ∈ p.commonFixed) ∧ s(p.snd.freeVertex, z) = s(u, w)) := by
    rcases (BlueprintPair.mem_iota p u).mp hu with rfl | rfl
    · exact if hw : w = p.snd.freeVertex then Or.inl (hw ▸ rfl) else Or.inr (Or.inl ⟨w,
        if h2 : G.Adj p.snd.freeVertex w then Or.inr ((p.mem_commonFixed w).mpr ⟨huw, h2⟩)
        else Or.inl ((p.mem_zeta₁Only w).mpr ⟨huw, hw, h2⟩), rfl⟩)
    · exact if hw : w = p.fst.freeVertex then Or.inl (hw ▸ Sym2.eq_swap) else Or.inr (Or.inr ⟨w,
        if h1 : G.Adj p.fst.freeVertex w then Or.inr ((p.mem_commonFixed w).mpr ⟨h1, huw⟩)
        else Or.inl ((p.mem_zeta₂Only w).mpr ⟨huw, hw, h1⟩), rfl⟩)
  ext e; simp only [mem_filter, mem_insert, mem_union, mem_image]; constructor
  · rintro ⟨heG, hsub, hnfix⟩
    obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ e, x ∈ free := by
      by_contra! h; exact hnfix fun z hz ↦ mem_sdiff.mpr ⟨hsub hz, h z (Sym2.mem_toFinset.mp hz)⟩
    induction e using Sym2.inductionOn with | hf a b =>
      have hadj := G.mem_edgeSet.mp (G.mem_edgeFinset.mp heG); rw [hfe] at hx2
      exact (Sym2.mem_iff.mp hx1).elim
        (fun h ↦ hstep hadj (h ▸ hx2)) (fun h ↦ Sym2.eq_swap ▸ hstep hadj.symm (h ▸ hx2))
  · rintro (rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hmk p.adj (hfe ▸ by simp) (hfs (hfe ▸ by simp))
    · exact hmk (hz.elim (fun h ↦ ((p.mem_zeta₁Only z).mp h).1) (fun h ↦
        ((p.mem_commonFixed z).mp h).1)) (hfe ▸ by simp)
        (hzd (hz.elim (hz1 ·) (p.commonFixed_subset_zeta ·)))
    · exact hmk (hz.elim (fun h ↦ ((p.mem_zeta₂Only z).mp h).1) (fun h ↦
        ((p.mem_commonFixed z).mp h).2)) (hfe ▸ by simp)
        (hzd (hz.elim (hz2 ·) (p.commonFixed_subset_zeta ·)))

private lemma sum_free_star_union {V R₀ M : Type*} [DecidableEq V] [DecidableEq R₀]
    [AddCommMonoid M] (c : TopEdgeLabeling R₀ M) {f : V → Option R₀} {v : V} {w : R₀}
    (hfv : f v = some w) {S₀ Z₁ Z₂ : Finset V} {D₁ D₂ : Finset R₀}
    {φ : (z : V) → z ∈ S₀ → R₀} (hs₁ : Z₁ ⊆ S₀) (hs₂ : Z₂ ⊆ S₀) (hvS : v ∉ S₀)
    (hfS : ∀ z (hz : z ∈ S₀), f z = some (φ z hz))
    (hinj : ∀ z₁ hz₁ z₂ hz₂, φ z₁ hz₁ = φ z₂ hz₂ → z₁ = z₂)
    (hm₁ : ∀ z (hz : z ∈ Z₁), φ z (hs₁ hz) ∈ D₁) (hm₂ : ∀ z (hz : z ∈ Z₂), φ z (hs₂ hz) ∈ D₂)
    (hc₁ : #Z₁ = #D₁) (hc₂ : #Z₂ = #D₂) :
    ∑ e ∈ (Z₁ ∪ Z₂).image (fun z ↦ s(v, z)), optEdgeColorSym2 c f e = starSum c w (D₁ ∪ D₂) := by
  have hsub := union_subset hs₁ hs₂
  have hsj₁ := surj_of_inj_card_eq (fun z hz ↦ φ z (hs₁ hz)) hm₁ (fun _ _ _ _ ↦ hinj _ _ _ _) hc₁
  have hsj₂ := surj_of_inj_card_eq (fun z hz ↦ φ z (hs₂ hz)) hm₂ (fun _ _ _ _ ↦ hinj _ _ _ _) hc₂
  have hinj_e : Set.InjOn (fun z ↦ s(v, z)) ↑(Z₁ ∪ Z₂) := fun z₁ hz₁ z₂ _ heq ↦
    (Sym2.eq_iff.mp heq).elim (·.2) fun h ↦ absurd (h.2 ▸ hsub (mem_coe.mp hz₁)) hvS
  rw [sum_image hinj_e, starSum_def]
  refine sum_bij (fun z hz ↦ φ z (hsub hz)) (fun z hz ↦ (mem_union.mp hz).elim
    (fun h ↦ mem_union_left _ (hm₁ z h)) (fun h ↦ mem_union_right _ (hm₂ z h)))
    (fun z₁ _ z₂ _ h ↦ hinj z₁ _ z₂ _ h) (fun b hb ↦ (mem_union.mp hb).elim
      (fun h ↦ let ⟨a, ha, hab⟩ := hsj₁ b h; ⟨a, mem_union_left _ ha, hab⟩)
      (fun h ↦ let ⟨a, ha, hab⟩ := hsj₂ b h; ⟨a, mem_union_right _ ha, hab⟩))
    (fun z hz ↦ optEdgeColorSym2_mk_some c f hfv (hfS z (hsub hz)))

/-- Realizing a blueprint pair at multiplicity `λ` yields `|c(F)| ≥ λ` (`zero_sum.tex:764`). -/
theorem card_evalSet_ge_of_blueprintRealization {V R₀ Γ₀ : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableEq R₀] [AddCommGroup Γ₀]
    {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ} [DecidableEq (Γ ⧸ H')] {R : Finset R₀}
    {c : TopEdgeLabeling R₀ (Γ ⧸ H')} {C : R₀ → Γ₀} {p : BlueprintPair G}
    {P0 : Finpartition (Finset.univ : Finset V)} {lam : ℕ}
    (br : BlueprintRealization Γ H' R c C p P0 lam) :
    lam ≤ (evalSet Γ H' c C br.family).card := by
  classical
  let F := br.family; let γ := br.gadget; let v₁ := p.fst.freeVertex; let v₂ := p.snd.freeVertex
  obtain ⟨f₀, hf₀⟩ := F.maps_nonempty; have hzd := br.zeta_subset_dom
  let φ u (hu : u ∈ p.zeta) := (F.maps_exists_some_of_mem hf₀ (hzd hu)).choose
  have hφ u (hu : u ∈ p.zeta) f (hf : f ∈ F.maps) : f u = some (φ u hu) :=
    (F.maps_const_fixed f hf f₀ hf₀ u (hzd hu) (br.free_eq ▸ disjoint_right.mp
      p.disjoint_iota_zeta hu)).trans (F.maps_exists_some_of_mem hf₀ (hzd hu)).choose_spec.2
  have hφi u₁ hu₁ u₂ hu₂ (h : φ u₁ hu₁ = φ u₂ hu₂) : u₁ = u₂ := F.maps_inj f₀ hf₀ u₁
    (hzd hu₁) u₂ (hzd hu₂) ((hφ u₁ hu₁ f₀ hf₀).trans (h ▸ (hφ u₂ hu₂ f₀ hf₀).symm))
  have hz1 : p.zeta₁Only ⊆ p.zeta := p.zeta_eq_union ▸ subset_union_left.trans subset_union_left
  have hz2 : p.zeta₂Only ⊆ p.zeta := p.zeta_eq_union ▸ subset_union_right
  have hcm := p.commonFixed_subset_zeta
  let E_dom := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ F.dom
  let E_fix := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ F.dom \ F.free
  let E₁ := (p.zeta₁Only ∪ p.commonFixed).image fun z ↦ s(v₁, z)
  let E₂ := (p.zeta₂Only ∪ p.commonFixed).image fun z ↦ s(v₂, z)
  let cFix := ∑ e ∈ E_fix, optEdgeColorSym2 c f₀ e
  have hno {z} (hz : z ∈ p.zeta) (u : V) (hu : u ∈ p.iota) : z ≠ u :=
    fun h ↦ disjoint_left.mp p.disjoint_iota_zeta hu (h ▸ hz)
  have hv12 : s(v₁, v₂) ∉ E₁ ∪ E₂ := by
    simp only [E₁, E₂, mem_union, mem_image, not_or]; constructor <;> rintro ⟨z, hz, he⟩
    · exact (Sym2.eq_iff.mp he).elim
        (fun ⟨_, hv⟩ ↦ hno (hz.elim (hz1 ·) (hcm ·)) v₂ (by simp [v₂]) hv) (p.freeVertex_ne ·.1)
    · exact (Sym2.eq_iff.mp he).elim (p.freeVertex_ne ·.1.symm)
        fun ⟨_, hv⟩ ↦ hno (hz.elim (hz2 ·) (hcm ·)) v₁ (by simp [v₁]) hv
  have hE12 : Disjoint E₁ E₂ := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨z, hz, he⟩ := mem_image.mp h2
    exact (Sym2.eq_iff.mp he).elim (p.freeVertex_ne ·.1.symm)
      fun ⟨_, hv⟩ ↦ hno ((mem_union.mp hz).elim (hz2 ·) (hcm ·)) v₁ (by simp [v₁]) hv
  have hev f (hf : f ∈ F.maps) w₁ w₂ (hw₁ : f v₁ = some w₁) (hw₂ : f v₂ = some w₂) :
      evalMap Γ H' c C F f =
        gadgetEval Γ H' c C p.type₁ p.type₂ (γ.D₁ ∪ γ.M) (γ.D₂ ∪ γ.M) w₁ w₂ + cFix := by
    have hfr : ∑ u ∈ F.free, optVertexColor (fun r ↦ projΓ Γ H' (G.degree u • C r)) (f u) =
        projΓ Γ H' (p.type₁ • C w₁) + projΓ Γ H' (p.type₂ • C w₂) := by
      rw [br.free_eq, p.iota_def, sum_pair p.freeVertex_ne, hw₁, hw₂,
        optVertexColor_some, optVertexColor_some, p.type₁_def, p.type₂_def]
    have hfx : ∑ e ∈ E_fix, optEdgeColorSym2 c f e = cFix := sum_congr rfl fun e he ↦
      optEdgeColorSym2_congr c fun x hx ↦ let h := mem_sdiff.mp ((mem_filter.mp he).2
        (Sym2.mem_toFinset.mpr hx)); F.maps_const_fixed f hf f₀ hf₀ x h.1 h.2
    have he1 := sum_free_star_union c hw₁ hz1 hcm (disjoint_left.mp p.disjoint_iota_zeta
      (by simp [v₁])) (fun z hz ↦ hφ z hz f hf) hφi (fun z hz ↦ br.zeta₁Only_mem f₀ hf₀ z hz _
      (hφ z (hz1 hz) f₀ hf₀)) (fun z hz ↦ br.commonFixed_mem f₀ hf₀ z hz _
      (hφ z (hcm hz) f₀ hf₀)) (p.card_zeta₁Only.trans γ.card_D₁.symm)
      (p.card_commonFixed.trans γ.card_M.symm)
    have he2 := sum_free_star_union c hw₂ hz2 hcm (disjoint_left.mp p.disjoint_iota_zeta
      (by simp [v₂])) (fun z hz ↦ hφ z hz f hf) hφi (fun z hz ↦ br.zeta₂Only_mem f₀ hf₀ z hz _
      (hφ z (hz2 hz) f₀ hf₀)) (fun z hz ↦ br.commonFixed_mem f₀ hf₀ z hz _
      (hφ z (hcm hz) f₀ hf₀)) (p.card_zeta₂Only.trans γ.card_D₂.symm)
      (p.card_commonFixed.trans γ.card_M.symm)
    rw [evalMap_def, hfr]; change _ + ∑ e ∈ E_dom, optEdgeColorSym2 c f e = _
    rw [← sum_filter_add_sum_filter_not E_dom (fun e ↦ e.toFinset ⊆ F.dom \ F.free),
      show E_dom.filter (fun e ↦ e.toFinset ⊆ F.dom \ F.free) = E_fix from by
        rw [filter_filter]
        exact filter_congr fun _ _ ↦ and_iff_right_of_imp (·.trans sdiff_subset),
      filter_filter, hfx, free_edges_partition F.free_sub br.free_eq hzd, sum_insert hv12,
      sum_union hE12, he1, he2, optEdgeColorSym2_mk_some c f hw₁ hw₂, gadgetEval_def]; abel
  have hsub : ((γ.X₁ ×ˢ γ.X₂).image fun uv ↦ gadgetEval Γ H' c C p.type₁ p.type₂ (γ.D₁ ∪ γ.M)
      (γ.D₂ ∪ γ.M) uv.1 uv.2).image (· + cFix) ⊆ evalSet Γ H' c C br.family := fun y hy ↦ by
    obtain ⟨_, hz, rfl⟩ := mem_image.mp hy; obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := mem_prod_image hz
    obtain ⟨f, hf, hw₁, hw₂⟩ := br.free_surj w₁ hw₁ w₂ hw₂
    exact (mem_evalSet Γ H' c C br.family _).mpr ⟨f, hf, hev f hf w₁ w₂ hw₁ hw₂⟩
  exact γ.colourful.trans <|
    (card_image_of_injective _ (add_left_injective cFix)).symm.trans_le (card_le_card hsub)
end Evaluation

end Papers.arxiv_2512_17790
