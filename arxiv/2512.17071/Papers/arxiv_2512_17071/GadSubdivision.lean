module

public import Papers.arxiv_2512_17071.Gadgets
public import Papers.arxiv_2512_17071.WalkParity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Gadget Subdivision Graph, Homomorphisms, and Linear Potentials

Formalizes bulk gadget subdivision (`gadSubdivGraph`) replacing a disjoint edge set in `H` by
`Gad(m r)` (Kun–Tóth `arXiv:2512.17071`, Section 3.3.2 and Section 4):
1. Vertex degrees, connectivity, and non-bipartiteness preservation
   (`gadSubdivGraph_not_isBipartite`).
2. Graph homomorphism extension (`gadSubdivHom`) along odd walks with exact edge-preimage counts
   (`gadSubdivHom_edgePreimage_ncard`).
3. Linear potential interpolation (`gadSubdivPotential`) with range and gradient bounds.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section GadSubdivision

/-- Vertex type obtained by replacing edges indexed by `R` with `Gad(m r)` gadgets. -/
abbrev GadSubdivVert (V : Type*) (d : ℕ) (R : Type*) (m : R → ℕ) :=
  V ⊕ (Σ r : R, GadVert d (m r))

private def gadSubdivAdj {V : Type*} {d : ℕ} {R : Type*} (H : SimpleGraph V)
    (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) :
    GadSubdivVert V d R m → GadSubdivVert V d R m → Prop
  | Sum.inl a, Sum.inl b => H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)
  | Sum.inl a, Sum.inr ⟨r, z⟩ =>
      (a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r))
  | Sum.inr ⟨r, z⟩, Sum.inl a =>
      (a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r))
  | Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₂, z₂⟩ =>
      ∃ h : r₁ = r₂, (gadGraph d (m r₁) (hm r₁)).Adj z₁ (h ▸ z₂)

/-- Simple graph obtained by replacing each edge `(eU r, eV r)` (`r : R`) in `H` by `Gad(m r)`. -/
def gadSubdivGraph {V : Type*} {d : ℕ} {R : Type*} (H : SimpleGraph V)
    (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) :
    SimpleGraph (GadSubdivVert V d R m) where
  Adj := gadSubdivAdj H eU eV hm
  symm := ⟨fun x y h ↦ by
    rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
    · exact ⟨h.1.symm, fun r hr ↦ h.2 r (by rwa [Sym2.eq_swap] at hr)⟩
    · exact h
    · exact h
    · rcases h with ⟨hr, hz⟩; cases hr; exact ⟨rfl, hz.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | ⟨r, z⟩
    · exact H.loopless.irrefl a h.1
    · rcases h with ⟨hr, hz⟩; cases hr; exact (gadGraph d (m r) (hm r)).loopless.irrefl z hz⟩

instance instDecidableRelGadSubdivGraph {V : Type*} [DecidableEq V] {d : ℕ}
    {R : Type*} [Fintype R] [DecidableEq R] (H : SimpleGraph V) [DecidableRel H.Adj]
    (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) :
    DecidableRel (gadSubdivGraph (d := d) H eU eV hm).Adj := fun x y ↦
  match x, y with
  | Sum.inl a, Sum.inl b =>
      decidable_of_iff (H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)) (by rfl)
  | Sum.inl a, Sum.inr ⟨r, z⟩ =>
      decidable_of_iff ((a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r)))
        (by rfl)
  | Sum.inr ⟨r, z⟩, Sum.inl a =>
      decidable_of_iff ((a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r)))
        (by rfl)
  | Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₂, z₂⟩ =>
      decidable_of_iff (∃ h : r₁ = r₂, (gadGraph d (m r₁) (hm r₁)).Adj z₁ (h ▸ z₂)) (by rfl)

@[simp] lemma gadSubdivGraph_adj_inl_inl {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (a b : V) :
    (gadSubdivGraph (d := d) H eU eV hm).Adj (Sum.inl a) (Sum.inl b) ↔
      H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r) := by rfl

@[simp] lemma gadSubdivGraph_adj_inl_inr {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (a : V) (r : R) (z : GadVert d (m r)) :
    (gadSubdivGraph H eU eV hm).Adj (Sum.inl a) (Sum.inr ⟨r, z⟩) ↔
      (a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r)) := by rfl

@[simp] lemma gadSubdivGraph_adj_inr_inl {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (r : R) (z : GadVert d (m r)) (a : V) :
    (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) (Sum.inl a) ↔
      (a = eU r ∧ z = gadLeft d (m r)) ∨ (a = eV r ∧ z = gadRight d (m r)) := by rfl

lemma gadSubdivGraph_adj_inr_inr {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (r₁ r₂ : R) (z₁ : GadVert d (m r₁)) (z₂ : GadVert d (m r₂)) :
    (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r₁, z₁⟩) (Sum.inr ⟨r₂, z₂⟩) ↔
      ∃ h : r₁ = r₂, (gadGraph d (m r₁) (hm r₁)).Adj z₁ (h ▸ z₂) := by rfl

@[simp] lemma gadSubdivGraph_adj_inr_inr_same {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (r : R) (z₁ z₂ : GadVert d (m r)) :
    (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z₁⟩) (Sum.inr ⟨r, z₂⟩) ↔
      (gadGraph d (m r) (hm r)).Adj z₁ z₂ := by
  simp [gadSubdivGraph_adj_inr_inr]

/-- Bijection between `H.neighborSet a` and `(gadSubdivGraph H eU eV hm).neighborSet (Sum.inl a)`.
-/
noncomputable def gadSubdivNeighborEquiv {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (a : V) :
    H.neighborSet a ≃ (gadSubdivGraph (d := d) H eU eV hm).neighborSet (Sum.inl a) := by
  classical
  refine
    { toFun := fun ⟨b, hb⟩ ↦
        if h : ∃ r, s(a, b) = s(eU r, eV r) then
          let r := Classical.choose h
          if ha : a = eU r then
            ⟨Sum.inr ⟨r, gadLeft d (m r)⟩,
              (gadSubdivGraph_adj_inl_inr (H := H) hm a r (gadLeft d (m r))).mpr
                (Or.inl ⟨ha, rfl⟩)⟩
          else
            ⟨Sum.inr ⟨r, gadRight d (m r)⟩, by
              rcases Sym2.eq_iff.mp (Classical.choose_spec h) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 ha
              · exact (gadSubdivGraph_adj_inl_inr (H := H) hm a r (gadRight d (m r))).mpr
                  (Or.inr ⟨h1, rfl⟩)⟩
        else
          ⟨Sum.inl b, (gadSubdivGraph_adj_inl_inl (d := d) hm a b).mpr
            ⟨hb, fun r hr ↦ h ⟨r, hr⟩⟩⟩
      invFun := fun ⟨y, hy⟩ ↦
        match y with
        | Sum.inl b => ⟨b, ((gadSubdivGraph_adj_inl_inl (d := d) hm a b).mp hy).1⟩
        | Sum.inr ⟨r, z⟩ =>
            if ha : a = eU r then ⟨eV r, ha ▸ hadj r⟩
            else ⟨eU r, by
              rcases (gadSubdivGraph_adj_inl_inr (H := H) hm a r z).mp hy with
                ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 ha
              · exact h1 ▸ (hadj r).symm⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        apply Subtype.ext
        dsimp only
        split
        · rename_i b' _ heq _
          by_cases h : ∃ r, s(a, b) = s(eU r, eV r)
          · rw [dite_eq_left h] at heq
            by_cases ha : a = eU (Classical.choose h)
            · rw [dite_eq_left ha] at heq; cases heq
            · rw [dite_eq_right ha] at heq; cases heq
          · rw [dite_eq_right h] at heq
            exact (Sum.inl.inj heq).symm
        · rename_i r' _ _ heq _
          by_cases h : ∃ r, s(a, b) = s(eU r, eV r)
          · rw [dite_eq_left h] at heq
            by_cases ha : a = eU (Classical.choose h)
            · rw [dite_eq_left ha] at heq
              have hr := (Sigma.ext_iff.mp (Sum.inr.inj heq)).1
              dsimp only at hr
              have ha' : a = eU r' := hr ▸ ha
              rw [dite_eq_left ha']
              dsimp only
              rcases Sym2.eq_iff.mp (Classical.choose_spec h) with ⟨_, h2⟩ | ⟨h1, _⟩
              · rw [← hr]; exact h2.symm
              · exact absurd (ha.symm.trans h1) (hadj _).ne
            · rw [dite_eq_right ha] at heq
              have hr := (Sigma.ext_iff.mp (Sum.inr.inj heq)).1
              dsimp only at hr
              have ha' : a ≠ eU r' := hr ▸ ha
              rw [dite_eq_right ha']
              dsimp only
              rcases Sym2.eq_iff.mp (Classical.choose_spec h) with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1 ha
              · rw [← hr]; exact h2.symm
          · rw [dite_eq_right h] at heq
            cases heq
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with b | ⟨r, z⟩
        · have hb := (gadSubdivGraph_adj_inl_inl (d := d) hm a b).mp hy
          dsimp only
          rw [dite_eq_right (fun ⟨r, hr⟩ ↦ hb.2 r hr)]
        · rcases (gadSubdivGraph_adj_inl_inr (H := H) hm a r z).mp hy with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hex : ∃ r', s(eU r, eV r) = s(eU r', eV r') := ⟨r, rfl⟩
            have hch : Classical.choose hex = r := hinj (Classical.choose_spec hex).symm
            dsimp only
            rw [dite_eq_left rfl, dite_eq_left hex, dite_eq_left (by rw [hch])]
            exact Subtype.ext (congrArg Sum.inr (Sigma.ext hch (by rw [hch])))
          · have hne : eV r ≠ eU r := (hadj r).ne.symm
            have hex : ∃ r', s(eV r, eU r) = s(eU r', eV r') := ⟨r, Sym2.eq_swap⟩
            have hch : Classical.choose hex = r :=
              hinj ((Classical.choose_spec hex).symm.trans Sym2.eq_swap)
            dsimp only
            rw [dite_eq_right hne, dite_eq_left hex, dite_eq_right (by rw [hch]; exact hne)]
            exact Subtype.ext (congrArg Sum.inr (Sigma.ext hch (by rw [hch]))) }

lemma gadSubdivNeighborEquiv_symm_val {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (a : V) (nb : (gadSubdivGraph (d := d) H eU eV hm).neighborSet (Sum.inl a)) :
    let b := ((gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a).symm nb).1
    match nb.1 with
    | Sum.inl b' => b = b'
    | Sum.inr ⟨r, z⟩ =>
        (a = eU r ∧ z = gadLeft d (m r) ∧ b = eV r) ∨
        (a = eV r ∧ z = gadRight d (m r) ∧ b = eU r) := by
  rcases nb with ⟨y, hy⟩; rcases y with b' | ⟨r, z⟩
  · dsimp [gadSubdivNeighborEquiv]
  · rcases (gadSubdivGraph_adj_inl_inr (H := H) hm a r z).mp hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨rfl, rfl, ?_⟩
      dsimp [gadSubdivNeighborEquiv]; rw [dite_eq_left rfl]
    · right; refine ⟨rfl, rfl, ?_⟩
      dsimp [gadSubdivNeighborEquiv]; rw [dite_eq_right (hadj r).ne.symm]

theorem gadSubdivGraph_degree_inl {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    [H.LocallyFinite] [(gadSubdivGraph (d := d) H eU eV hm).LocallyFinite] (a : V) :
    (gadSubdivGraph (d := d) H eU eV hm).degree (Sum.inl a) = H.degree a := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a)).symm

theorem gadSubdivGraph_degree_inr {V : Type*} {d : ℕ} (hd : 2 ≤ d) {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    [(gadSubdivGraph (d := d) H eU eV hm).LocallyFinite] (r : R) (z : GadVert d (m r)) :
    (gadSubdivGraph H eU eV hm).degree (Sum.inr ⟨r, z⟩) = d := by
  classical
  let injr : GadVert d (m r) → GadSubdivVert V d R m := fun z' ↦ Sum.inr ⟨r, z'⟩
  have hinj : Function.Injective injr := fun z₁ z₂ h ↦ by
    have hs := (Sigma.ext_iff.mp (Sum.inr.inj h)).2
    exact eq_of_heq hs
  have hcard : ∀ z₀, (((gadGraph d (m r) (hm r)).neighborFinset z₀).image injr).card =
      (gadGraph d (m r) (hm r)).degree z₀ := fun z₀ ↦ by
    rw [Finset.card_image_of_injective _ hinj, SimpleGraph.degree]
  have hinr_iff : ∀ (z₀ : GadVert d (m r)) (r' : R) (z' : GadVert d (m r')),
      (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z₀⟩) (Sum.inr ⟨r', z'⟩) ↔
        Sum.inr ⟨r', z'⟩ ∈ ((gadGraph d (m r) (hm r)).neighborFinset z₀).image injr :=
    fun z₀ r' z' ↦ by
      rw [gadSubdivGraph_adj_inr_inr, Finset.mem_image]
      refine ⟨fun ⟨hr, hz⟩ ↦ by subst hr; exact ⟨z', by simpa using hz, rfl⟩, ?_⟩
      rintro ⟨z₁, hz₁, hsig⟩
      obtain ⟨hr, hzeq⟩ := Sigma.ext_iff.mp (Sum.inr.inj hsig)
      dsimp only at hr hzeq
      subst hr
      obtain rfl := eq_of_heq hzeq
      exact ⟨rfl, by simpa using hz₁⟩
  induction z using gadVert_cases with
  | hL =>
    have hnf : (gadSubdivGraph H eU eV hm).neighborFinset (Sum.inr ⟨r, gadLeft d (m r)⟩) =
        insert (Sum.inl (eU r))
          (((gadGraph d (m r) (hm r)).neighborFinset (gadLeft d (m r))).image injr) := by
      ext (a | ⟨r', z'⟩)
      · simp [injr]
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or]
        exact hinr_iff (gadLeft d (m r)) r' z'
    rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem (by simp [injr]), hcard,
      gadGraph_degree_leftEnd (hm r)]; omega
  | hR =>
    have hnf : (gadSubdivGraph H eU eV hm).neighborFinset (Sum.inr ⟨r, gadRight d (m r)⟩) =
        insert (Sum.inl (eV r))
          (((gadGraph d (m r) (hm r)).neighborFinset (gadRight d (m r))).image injr) := by
      ext (a | ⟨r', z'⟩)
      · simp [injr]
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or]
        exact hinr_iff (gadRight d (m r)) r' z'
    rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem (by simp [injr]), hcard,
      gadGraph_degree_rightEnd (hm r)]; omega
  | hM l j =>
    have hnf : (gadSubdivGraph H eU eV hm).neighborFinset (Sum.inr ⟨r, gadLayer l j⟩) =
        ((gadGraph d (m r) (hm r)).neighborFinset (gadLayer l j)).image injr := by
      ext (a | ⟨r', z'⟩)
      · simp [injr]
      · simp only [SimpleGraph.mem_neighborFinset]
        exact hinr_iff (gadLayer l j) r' z'
    rw [SimpleGraph.degree, hnf, hcard, gadGraph_degree_layer hd (hm r) l j]

theorem gadSubdivGraph_connected {V : Type*} {d : ℕ} (hd : 2 ≤ d) {R : Type*}
    {H : SimpleGraph V} (hH : H.Connected) {eU eV : R → V}
    (_hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) :
    (gadSubdivGraph (d := d) H eU eV hm).Connected := by
  have hgad : ∀ (r : R) (z : GadVert d (m r)),
      (gadSubdivGraph (d := d) H eU eV hm).Reachable (Sum.inl (eU r)) (Sum.inr ⟨r, z⟩) :=
    fun r z ↦ by
      obtain ⟨w⟩ := (gadGraph_connected hd (hm r)) (gadLeft d (m r)) z
      let f : gadGraph d (m r) (hm r) →g gadSubdivGraph (d := d) H eU eV hm :=
        ⟨fun x ↦ Sum.inr ⟨r, x⟩, fun h ↦ by simpa using h⟩
      exact ((gadSubdivGraph_adj_inl_inr (H := H) hm (eU r) r (gadLeft d (m r))).mpr
        (Or.inl ⟨rfl, rfl⟩)).reachable.trans (w.map f).reachable
  have hinl : ∀ a b : V,
      (gadSubdivGraph (d := d) H eU eV hm).Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b; obtain ⟨w⟩ := hH a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hrep : ∀ r, s(x, y) ≠ s(eU r, eV r)
      · exact ((gadSubdivGraph_adj_inl_inl (d := d) hm x y).mpr ⟨hab, hrep⟩).reachable
      · push Not at hrep; obtain ⟨r, hr⟩ := hrep
        have hUV := (hgad r (gadRight d (m r))).trans
          ((gadSubdivGraph_adj_inr_inl (H := H) hm r (gadRight d (m r)) (eV r)).mpr
            (Or.inr ⟨rfl, rfl⟩)).reachable
        rw [Sym2.eq_iff] at hr
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hUV; exact hUV.symm]
  have : Nonempty (GadSubdivVert V d R m) := ⟨Sum.inl hH.nonempty.some⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · exact hinl a b
  · exact (hinl a (eU r₂)).trans (hgad r₂ z₂)
  · exact (hgad r₁ z₁).symm.trans (hinl (eU r₁) b)
  · exact (hgad r₁ z₁).symm.trans ((hinl (eU r₁) (eU r₂)).trans (hgad r₂ z₂))

theorem gadSubdivGraph_not_isBipartite {V : Type*} {d : ℕ} (hd : 2 ≤ d) {R : Type*}
    {H : SimpleGraph V} (hnb : ¬ IsBipartiteGraph H) {eU eV : R → V}
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) :
    ¬ IsBipartiteGraph (gadSubdivGraph (d := d) H eU eV hm) := by
  classical
  obtain ⟨x, c, hc⟩ := exists_oddCycle_of_not_isBipartite hnb
  have hstep : ∀ u v : V, H.Adj u v →
      ∃ w : (gadSubdivGraph (d := d) H eU eV hm).Walk (Sum.inl u) (Sum.inl v),
        Odd w.length := by
    intro u v huv
    by_cases hrep : ∀ r, s(u, v) ≠ s(eU r, eV r)
    · exact ⟨SimpleGraph.Walk.cons ((gadSubdivGraph_adj_inl_inl (d := d) hm u v).mpr ⟨huv, hrep⟩)
        SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩
    · push Not at hrep; obtain ⟨r, hr⟩ := hrep
      obtain ⟨p⟩ := gadGraph_connected hd (hm r) (gadLeft d (m r)) (gadRight d (m r))
      have hp_odd : Odd p.length := by
        have hxor := walk_color_xor_length gadBipartiteColor
          (fun _ _ h ↦ gadBipartiteColor_ne_of_adj (hm r) h) p
        by_contra hev
        rw [decide_eq_false hev, Bool.xor_false, gadBipartiteColor_left,
          gadBipartiteColor_right] at hxor
        exact Bool.false_ne_true hxor
      let f : gadGraph d (m r) (hm r) →g gadSubdivGraph (d := d) H eU eV hm :=
        ⟨fun z ↦ Sum.inr ⟨r, z⟩, fun h ↦ by simpa using h⟩
      let w : (gadSubdivGraph (d := d) H eU eV hm).Walk (Sum.inl (eU r)) (Sum.inl (eV r)) :=
        SimpleGraph.Walk.cons
          ((gadSubdivGraph_adj_inl_inr (H := H) hm (eU r) r (gadLeft d (m r))).mpr
            (Or.inl ⟨rfl, rfl⟩))
          ((p.map f).append (SimpleGraph.Walk.cons
            ((gadSubdivGraph_adj_inr_inl (H := H) hm r (gadRight d (m r)) (eV r)).mpr
              (Or.inr ⟨rfl, rfl⟩))
            SimpleGraph.Walk.nil))
      have hw_odd : Odd w.length := by
        rcases hp_odd with ⟨k, hk⟩; exact ⟨k + 1, by simp [w, hk]; omega⟩
      rw [Sym2.eq_iff] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w, hw_odd⟩
      · exact ⟨w.reverse, by simpa using hw_odd⟩
  have hwalk : ∀ (u v : V) (p : H.Walk u v),
      ∃ q : (gadSubdivGraph (d := d) H eU eV hm).Walk (Sum.inl u) (Sum.inl v),
        Even q.length ↔ Even p.length := fun u v p ↦ by
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, Iff.rfl⟩
    | cons hadj p ih =>
      obtain ⟨w₁, ⟨k₁, hk₁⟩⟩ := hstep _ _ hadj; obtain ⟨w₂, hw₂⟩ := ih
      refine ⟨w₁.append w₂, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hk₁]
      rcases Nat.even_or_odd w₂.length with ⟨k₂, hk2⟩ | ⟨k₂, hk2⟩
      · obtain ⟨kp, hkp⟩ := hw₂.mp ⟨k₂, hk2⟩
        exact iff_of_false (Nat.not_even_iff_odd.mpr ⟨k₁ + k₂, by omega⟩)
          (Nat.not_even_iff_odd.mpr ⟨kp, by omega⟩)
      · obtain ⟨kp, hkp⟩ := Nat.not_even_iff_odd.mp
          (mt hw₂.mpr (Nat.not_even_iff_odd.mpr ⟨k₂, hk2⟩))
        exact iff_of_true ⟨k₁ + k₂ + 1, by omega⟩ ⟨kp + 1, by omega⟩
  obtain ⟨q, hq⟩ := hwalk x x c
  exact not_isBipartiteGraph_of_oddWalk q
    (Nat.not_even_iff_odd.mp fun h ↦ Nat.not_even_iff_odd.mpr hc (hq.mp h))

/-- Graph homomorphism extending `f : H →g G_base` to `gadSubdivGraph` via walks `w r` of length
`2 * m r + 3` connecting `f (eU r)` and `f (eV r)`. -/
def gadSubdivHom {V V_base : Type*} {H : SimpleGraph V} {G_base : SimpleGraph V_base}
    {d : ℕ} {R : Type*} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (f : H →g G_base) (w : ∀ r, G_base.Walk (f (eU r)) (f (eV r)))
    (hw : ∀ r, (w r).length = 2 * m r + 3) :
    gadSubdivGraph (d := d) H eU eV hm →g G_base where
  toFun
    | Sum.inl a => f a
    | Sum.inr ⟨r, z⟩ => (w r).getVert (gadDepth z + 1)
  map_rel' := by
    intro x y hadj
    rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
    · exact f.map_rel hadj.1
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using (w r₂).adj_getVert_succ (i := 0) (by rw [hw r₂]; omega)
      · have hlen := (w r₂).adj_getVert_succ (i := 2 * m r₂ + 2) (by rw [hw r₂]; omega)
        rw [show 2 * m r₂ + 2 + 1 = (w r₂).length by rw [hw r₂],
          SimpleGraph.Walk.getVert_length] at hlen
        simpa using hlen.symm
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using ((w r₁).adj_getVert_succ (i := 0) (by rw [hw r₁]; omega)).symm
      · have hlen := (w r₁).adj_getVert_succ (i := 2 * m r₁ + 2) (by rw [hw r₁]; omega)
        rw [show 2 * m r₁ + 2 + 1 = (w r₁).length by rw [hw r₁],
          SimpleGraph.Walk.getVert_length] at hlen
        simpa using hlen
    · rcases (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp hadj with ⟨hr, hz⟩
      subst hr; dsimp only at hz ⊢
      have h1 := gadDepth_le z₁; have h2 := gadDepth_le z₂
      rcases gadDepth_eq_of_adj (hm r₁) hz with hdep | hdep
      · rw [hdep]; exact (w r₁).adj_getVert_succ (i := gadDepth z₁ + 1) (by rw [hw r₁]; omega)
      · rw [hdep]
        exact ((w r₁).adj_getVert_succ (i := gadDepth z₂ + 1) (by rw [hw r₁]; omega)).symm

@[simp] lemma gadSubdivHom_inl {V V_base : Type*} {H : SimpleGraph V}
    {G_base : SimpleGraph V_base} {d : ℕ} {R : Type*} {eU eV : R → V} {m : R → ℕ}
    (hm : ∀ r, 1 ≤ m r) (f : H →g G_base) (w : ∀ r, G_base.Walk (f (eU r)) (f (eV r)))
    (hw : ∀ r, (w r).length = 2 * m r + 3) (a : V) :
    gadSubdivHom (d := d) hm f w hw (Sum.inl a) = f a := by simp [gadSubdivHom]

@[simp] lemma gadSubdivHom_inr {V V_base : Type*} {H : SimpleGraph V}
    {G_base : SimpleGraph V_base} {d : ℕ} {R : Type*} {eU eV : R → V} {m : R → ℕ}
    (hm : ∀ r, 1 ≤ m r) (f : H →g G_base) (w : ∀ r, G_base.Walk (f (eU r)) (f (eV r)))
    (hw : ∀ r, (w r).length = 2 * m r + 3) (r : R) (z : GadVert d (m r)) :
    gadSubdivHom (d := d) hm f w hw (Sum.inr ⟨r, z⟩) = (w r).getVert (gadDepth z + 1) := by
  simp [gadSubdivHom]

/-- Directed edge multiplicity of step `t` (`0 ≤ t < 2 * m + 3`) along a `Gad(m)` subdivision. -/
def gadStepMult (d m t : ℕ) : ℕ :=
  if t = 0 ∨ t = 2 * m + 2 then 1 else if Odd t then d - 1 else (d - 1) ^ 2

private lemma gadDepth_eq_zero_iff {d m : ℕ} {z : GadVert d m} :
    gadDepth z = 0 ↔ z = gadLeft d m := by
  induction z using gadVert_cases <;> simp

private lemma gadDepth_eq_top_iff {d m : ℕ} {z : GadVert d m} :
    gadDepth z = 2 * m + 1 ↔ z = gadRight d m := by
  induction z using gadVert_cases <;> simp; omega

private lemma gadDepth_eq_mid_iff {d m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m)
    {z : GadVert d m} :
    gadDepth z = k ↔ ∃ j : Fin (d - 1), z = gadLayer ⟨k - 1, by omega⟩ j := by
  induction z using gadVert_cases with
  | hL => simp; omega
  | hR => simp; omega
  | hM l j =>
    simp only [gadDepth_layer, gadLayer_inj, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨j, by omega, rfl⟩, fun ⟨_, hl, _⟩ ↦ by omega⟩

private noncomputable def rDepth {V : Type*} {d : ℕ} {R : Type*} (eU eV : R → V) (m : R → ℕ)
    (r : R) : GadSubdivVert V d R m → Option ℕ
  | Sum.inl a =>
      by classical exact if a = eU r then some 0 else if a = eV r then some (2 * m r + 3) else none
  | Sum.inr ⟨r', z⟩ => by classical exact if r' = r then some (gadDepth z + 1) else none

private def subdivEdgeTag {V : Type*} {d : ℕ} {R : Type*} {m : R → ℕ} :
    GadSubdivVert V d R m × GadSubdivVert V d R m → Option (Σ r : R, Bool × Fin (2 * m r + 3))
  | (Sum.inl _, Sum.inl _) => none
  | (Sum.inl _, Sum.inr ⟨r, z⟩) =>
      if gadDepth z = 0 then some ⟨r, false, ⟨0, by omega⟩⟩
      else some ⟨r, true, ⟨2 * m r + 2, by omega⟩⟩
  | (Sum.inr ⟨r, z⟩, Sum.inl _) =>
      if gadDepth z = 0 then some ⟨r, true, ⟨0, by omega⟩⟩
      else some ⟨r, false, ⟨2 * m r + 2, by omega⟩⟩
  | (Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨_, z₂⟩) =>
      if gadDepth z₁ ≤ gadDepth z₂ then
        some ⟨r₁, false, ⟨min (gadDepth z₁ + 1) (2 * m r₁ + 2), by omega⟩⟩
      else
        some ⟨r₁, true, ⟨min (gadDepth z₂ + 1) (2 * m r₁ + 2), by omega⟩⟩

private lemma rDepth_eq_some_iff {V : Type*} {d : ℕ} {R : Type*} (eU eV : R → V)
    (hne : ∀ r, eU r ≠ eV r) (m : R → ℕ) (r : R) (p : GadSubdivVert V d R m) (k : ℕ) :
    rDepth eU eV m r p = some k ↔
      (k = 0 ∧ p = Sum.inl (eU r)) ∨ (k = 2 * m r + 3 ∧ p = Sum.inl (eV r)) ∨
      (1 ≤ k ∧ k ≤ 2 * m r + 2 ∧ ∃ z : GadVert d (m r),
        p = Sum.inr ⟨r, z⟩ ∧ gadDepth z + 1 = k) := by
  classical
  rcases p with a | ⟨r', z⟩
  · dsimp [rDepth]; split_ifs with h1 h2
    · subst h1
      refine ⟨fun h ↦ Or.inl ⟨(Option.some.inj h).symm, rfl⟩, ?_⟩
      rintro (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩)
      · rfl
      · exact absurd (by simpa using h) (hne r)
      · cases h
    · subst h2
      refine ⟨fun h ↦ Or.inr (Or.inl ⟨(Option.some.inj h).symm, rfl⟩), ?_⟩
      rintro (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h, _⟩)
      · exact absurd (by simpa using h.symm) (hne r)
      · rfl
      · cases h
    · refine ⟨fun h ↦ by simp at h, ?_⟩
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩)
      · exact absurd (by simpa using h) h1
      · exact absurd (by simpa using h) h2
      · cases h
  · dsimp [rDepth]; split_ifs with hr
    · subst hr; have := gadDepth_le z
      refine ⟨fun h ↦ let hk := Option.some.inj h;
          Or.inr (Or.inr ⟨by omega, by omega, z, rfl, hk⟩), ?_⟩
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, z', hz, hk⟩)
      · cases h
      · cases h
      · obtain rfl : z' = z := by simpa using hz.symm
        exact congrArg some hk
    · refine ⟨fun h ↦ by simp at h, ?_⟩
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, z', h, _⟩)
      · cases h
      · cases h
      · exact absurd (Sigma.ext_iff.mp (Sum.inr.inj h)).1 hr

private lemma rDepth_fwd_card {V : Type*} {d : ℕ} (hd : 2 ≤ d) {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (r : R) (t : Fin (2 * m r + 3)) :
    {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
      (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
      rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)}.ncard =
    gadStepMult d (m r) t.1 := by
  classical
  have hne : ∀ r', eU r' ≠ eV r' := fun r' ↦ (hadj r').ne
  have hm_pos := hm r; have ht_lt := t.isLt
  have hR := rDepth_eq_some_iff (d := d) eU eV hne m r
  by_cases ht0 : t.1 = 0
  · have hs : {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
        (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
        rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)} =
        {(Sum.inl (eU r), Sum.inr ⟨r, gadLeft d (m r)⟩)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, ht0, zero_add, hR]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, ?_⟩
      · rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
        rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, z, rfl, hz⟩ <;> try omega
        have hz0 : gadDepth z = 0 := by omega
        rw [gadDepth_eq_zero_iff] at hz0
        subst hz0
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by simp, Or.inl ⟨trivial, rfl⟩,
          Or.inr (Or.inr ⟨by omega, by omega, gadLeft d (m r), rfl, by simp⟩)⟩
    rw [hs, Set.ncard_singleton, gadStepMult, ite_eq_left (Or.inl ht0)]
  · by_cases htop : t.1 = 2 * m r + 2
    · have hs : {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
          (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
          rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)} =
          {(Sum.inr ⟨r, gadRight d (m r)⟩, Sum.inl (eV r))} := by
        ext ⟨p₁, p₂⟩
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, htop, hR]
        refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, ?_⟩
        · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, z, rfl, hz⟩ <;> try omega
          rcases h2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, h, _⟩ <;> try omega
          have hztop : gadDepth z = 2 * m r + 1 := by omega
          rw [gadDepth_eq_top_iff] at hztop
          subst hztop
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp,
            Or.inr (Or.inr ⟨by omega, by omega, gadRight d (m r), rfl, by simp⟩),
            Or.inr (Or.inl ⟨trivial, rfl⟩)⟩
      rw [hs, Set.ncard_singleton, gadStepMult, ite_eq_left (Or.inr htop)]
    · have hmid : ∀ p₁ p₂, ((gadSubdivGraph H eU eV hm).Adj p₁ p₂ ∧
          rDepth eU eV m r p₁ = some t.1 ∧ rDepth eU eV m r p₂ = some (t.1 + 1)) ↔
          ∃ z₁ z₂ : GadVert d (m r), p₁ = Sum.inr ⟨r, z₁⟩ ∧ p₂ = Sum.inr ⟨r, z₂⟩ ∧
          (gadGraph d (m r) (hm r)).Adj z₁ z₂ ∧
          gadDepth z₁ + 1 = t.1 ∧ gadDepth z₂ + 1 = t.1 + 1 := fun p₁ p₂ ↦ by
        simp only [hR]
        refine ⟨fun ⟨hadjp, h1, h2⟩ ↦ ?_, ?_⟩
        · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, z₁, rfl, hz1⟩ <;> try omega
          rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, z₂, rfl, hz2⟩ <;> try omega
          exact ⟨z₁, z₂, rfl, rfl, by simpa using hadjp, hz1, hz2⟩
        · rintro ⟨z₁, z₂, rfl, rfl, hz, h1, h2⟩
          exact ⟨by simpa using hz, Or.inr (Or.inr ⟨by omega, by omega, z₁, rfl, h1⟩),
            Or.inr (Or.inr ⟨by omega, by omega, z₂, rfl, h2⟩)⟩
      by_cases hodd : Odd t.1
      · have hs : ∃ f : Fin (d - 1) → GadSubdivVert V d R m × GadSubdivVert V d R m,
            Function.Injective f ∧ {p | (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
              rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)} =
              f '' Set.univ := by
          by_cases ht1 : t.1 = 1
          · refine ⟨fun j ↦ (Sum.inr ⟨r, gadLeft d (m r)⟩, Sum.inr ⟨r, gadLayer ⟨0, by omega⟩ j⟩),
              fun _ _ h ↦ by simpa using congrArg Prod.snd h, ?_⟩
            ext ⟨p₁, p₂⟩; simp only [Set.mem_ofPred_eq, hmid, Set.mem_image, Set.mem_univ,
              true_and, Prod.mk.injEq]
            refine ⟨?_, ?_⟩
            · rintro ⟨z₁, z₂, rfl, rfl, _, hz1, hz2⟩
              obtain rfl : z₁ = gadLeft d (m r) := gadDepth_eq_zero_iff.mp (by omega)
              obtain ⟨j, hj⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
                (show gadDepth z₂ = 1 by omega)
              exact ⟨j, rfl, by rw [hj]⟩
            · rintro ⟨j, rfl, rfl⟩
              exact ⟨_, _, rfl, rfl, (gadGraph_adj_left_layer (hm r) _ _).mpr rfl,
                by simp [ht1], by simp [ht1]⟩
          · by_cases htlast : t.1 = 2 * m r + 1
            · refine ⟨fun j ↦ (Sum.inr ⟨r, gadLayer ⟨2 * m r - 1, by omega⟩ j⟩,
                Sum.inr ⟨r, gadRight d (m r)⟩), fun _ _ h ↦ by simpa using congrArg Prod.fst h, ?_⟩
              ext ⟨p₁, p₂⟩; simp only [Set.mem_ofPred_eq, hmid, Set.mem_image, Set.mem_univ,
                true_and, Prod.mk.injEq]
              refine ⟨?_, ?_⟩
              · rintro ⟨z₁, z₂, rfl, rfl, _, hz1, hz2⟩
                obtain rfl : z₂ = gadRight d (m r) := gadDepth_eq_top_iff.mp (by omega)
                obtain ⟨j, hj⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
                  (show gadDepth z₁ = 2 * m r by omega)
                exact ⟨j, by rw [hj], rfl⟩
              · rintro ⟨j, rfl, rfl⟩
                exact ⟨_, _, rfl, rfl, (gadGraph_adj_layer_right (hm r) _ _).mpr rfl,
                  by simp [htlast]; omega, by simp [htlast]⟩
            · rcases hodd with ⟨k, hk⟩
              refine ⟨fun j ↦ (Sum.inr ⟨r, gadLayer ⟨t.1 - 2, by omega⟩ j⟩,
                Sum.inr ⟨r, gadLayer ⟨t.1 - 1, by omega⟩ j⟩),
                fun _ _ h ↦ by simpa using congrArg Prod.fst h, ?_⟩
              ext ⟨p₁, p₂⟩; simp only [Set.mem_ofPred_eq, hmid, Set.mem_image, Set.mem_univ,
                true_and, Prod.mk.injEq]
              refine ⟨?_, ?_⟩
              · rintro ⟨z₁, z₂, rfl, rfl, hadjz, hz1, hz2⟩
                obtain ⟨j₁, hj1⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
                  (show gadDepth z₁ = t.1 - 1 by omega)
                obtain ⟨j₂, hj2⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
                  (show gadDepth z₂ = t.1 by omega)
                rw [hj1, hj2, gadGraph_adj_layer_layer] at hadjz
                rcases hadjz with ⟨he, _⟩ | ⟨_, h⟩ | ⟨_, _, hj⟩ | ⟨_, h, _⟩
                · exfalso; rcases he with ⟨a, ha⟩; dsimp at ha; omega
                · dsimp at h; omega
                · subst hj; refine ⟨j₁, ?_, ?_⟩
                  · rw [hj1]
                    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg (gadLayer · _)
                      (Fin.ext (by dsimp; omega)))))
                  · rw [hj2]
                · dsimp at h; omega
              · rintro ⟨j, rfl, rfl⟩
                have ht1' : t.1 ≠ 1 := ht1
                exact ⟨_, _, rfl, rfl,
                  (gadGraph_adj_layer_layer (hm r) _ _ _ _).mpr (Or.inr (Or.inr (Or.inl
                    ⟨⟨k - 1, by dsimp; omega⟩, by dsimp; omega, rfl⟩))),
                  by simp; omega, by simp; omega⟩
        obtain ⟨f, hinj, himg⟩ := hs
        rw [himg, Set.InjOn.ncard_image (fun a _ b _ h ↦ hinj h), Set.ncard_univ, Nat.card_fin,
          gadStepMult, ite_eq_right (by omega), ite_eq_left hodd]
      · have heven := Nat.not_odd_iff_even.mp hodd
        rcases heven with ⟨k, hk⟩
        have himg : {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
            (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
            rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)} =
            (fun jp : Fin (d - 1) × Fin (d - 1) ↦
              (Sum.inr ⟨r, gadLayer ⟨t.1 - 2, by omega⟩ jp.1⟩,
               Sum.inr ⟨r, gadLayer ⟨t.1 - 1, by omega⟩ jp.2⟩)) '' Set.univ := by
          ext ⟨p₁, p₂⟩; simp only [Set.mem_ofPred_eq, hmid, Set.mem_image, Set.mem_univ,
            true_and, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · rintro ⟨z₁, z₂, rfl, rfl, _, hz1, hz2⟩
            obtain ⟨j₁, hj1⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
              (show gadDepth z₁ = t.1 - 1 by omega)
            obtain ⟨j₂, hj2⟩ := (gadDepth_eq_mid_iff (m := m r) (by omega) (by omega)).mp
              (show gadDepth z₂ = t.1 by omega)
            refine ⟨(j₁, j₂), ?_, ?_⟩
            · rw [hj1]
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg (gadLayer · j₁)
                (Fin.ext (by dsimp; omega)))))
            · rw [hj2]
          · rintro ⟨⟨j₁, j₂⟩, rfl, rfl⟩
            exact ⟨_, _, rfl, rfl,
              (gadGraph_adj_layer_layer (hm r) _ _ _ _).mpr
                (Or.inl ⟨⟨k - 1, by dsimp; omega⟩, by dsimp; omega⟩),
              by simp; omega, by simp; omega⟩
        rw [himg, Set.InjOn.ncard_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ by
          have hf := congrArg Prod.fst h; have hs := congrArg Prod.snd h
          simp only [Sum.inr.injEq, Sigma.ext_iff, heq_eq_eq, gadLayer_inj] at hf hs
          exact Prod.ext hf.2.2 hs.2.2), Set.ncard_univ, Nat.card_prod, Nat.card_fin,
          ← sq, gadStepMult, ite_eq_right (by omega), ite_eq_right hodd]

theorem gadSubdivHom_edgePreimage_ncard {V V_base : Type*} [Finite V] [DecidableEq V_base]
    {H : SimpleGraph V} {G_base : SimpleGraph V_base} {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [Fintype R] {eU eV : R → V}
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (f : H →g G_base) (w : ∀ r, G_base.Walk (f (eU r)) (f (eV r)))
    (hw : ∀ r, (w r).length = 2 * m r + 3) {x y : V_base} :
    {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
      (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
      gadSubdivHom hm f w hw p.1 = x ∧ gadSubdivHom hm f w hw p.2 = y}.ncard =
    {p : V × V | H.Adj p.1 p.2 ∧ (∀ r, s(p.1, p.2) ≠ s(eU r, eV r)) ∧
      f p.1 = x ∧ f p.2 = y}.ncard +
    ∑ r : R, ∑ t : Fin (2 * m r + 3),
      ((if (w r).getVert t.1 = x ∧ (w r).getVert (t.1 + 1) = y then
          gadStepMult d (m r) t.1 else 0) +
       (if (w r).getVert (t.1 + 1) = x ∧ (w r).getVert t.1 = y then
          gadStepMult d (m r) t.1 else 0)) := by
  classical
  have := Fintype.ofFinite V
  let E := Finset.univ.filter fun p : GadSubdivVert V d R m × GadSubdivVert V d R m ↦
    (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
    gadSubdivHom hm f w hw p.1 = x ∧ gadSubdivHom hm f w hw p.2 = y
  have htag_fwd : ∀ (p₁ p₂ : GadSubdivVert V d R m) (r : R) (t : Fin (2 * m r + 3)),
      (gadSubdivGraph H eU eV hm).Adj p₁ p₂ →
      ((subdivEdgeTag (p₁, p₂) = some ⟨r, false, t⟩ ↔
          rDepth eU eV m r p₁ = some t.1 ∧ rDepth eU eV m r p₂ = some (t.1 + 1)) ∧
       (subdivEdgeTag (p₁, p₂) = some ⟨r, true, t⟩ ↔
          rDepth eU eV m r p₁ = some (t.1 + 1) ∧ rDepth eU eV m r p₂ = some t.1)) := by
    intro p₁ p₂ r t hadjp
    have ht := t.isLt
    have hm_pos := hm r
    rcases p₁ with a | ⟨r₁, z₁⟩ <;> rcases p₂ with b | ⟨r₂, z₂⟩
    · have hR := rDepth_eq_some_iff (d := d) eU eV (fun r' ↦ (hadj r').ne) m r
      simp only [subdivEdgeTag, reduceCtorEq, false_iff, not_and]
      constructor <;> (
        rintro h1 h2
        rcases (hR (Sum.inl a) _).mp h1 with ⟨ha1, _⟩ | ⟨ha1, _⟩ | ⟨_, _, _, ha, _⟩
        · rcases (hR (Sum.inl b) _).mp h2 with ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨_, _, _, hb, _⟩ <;>
            first | omega | (exfalso; simp at hb)
        · rcases (hR (Sum.inl b) _).mp h2 with ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨_, _, _, hb, _⟩ <;>
            first | omega | (exfalso; simp at hb)
        · exfalso; simp at ha)
    · rcases (gadSubdivGraph_adj_inl_inr hm a r₂ z₂).mp hadjp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hr : r₂ = r
        · subst hr
          dsimp only [subdivEdgeTag, rDepth]
          simp only [gadDepth_left, ↓reduceIte, zero_add, Option.some.injEq, Sigma.ext_iff,
            heq_eq_eq, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, false_iff,
            not_and, Fin.ext_iff]
          constructor
          · exact ⟨fun h ↦ ⟨h, by omega⟩, fun ⟨h1, _⟩ ↦ h1⟩
          · intro h1 h2; omega
        · constructor
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨_, h⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h; rw [ite_eq_left (gadDepth_left _ _)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
          · refine iff_of_false (fun h ↦ ?_) (fun ⟨_, h⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h; rw [ite_eq_left (gadDepth_left _ _)] at h
              exact hr (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
      · by_cases hr : r₂ = r
        · subst hr
          dsimp only [subdivEdgeTag, rDepth]
          simp only [gadDepth_right, show 2 * m r₂ + 1 ≠ 0 by omega, ↓reduceIte,
            ite_eq_right (hadj r₂).ne.symm, Option.some.injEq, Sigma.ext_iff, heq_eq_eq,
            Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, false_iff,
            not_and, Fin.ext_iff]
          constructor
          · intro h1 h2; omega
          · exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun ⟨_, h2⟩ ↦ by omega⟩
        · constructor
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨_, h⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h
              rw [ite_eq_right (by rw [gadDepth_right]; omega)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨_, h⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h
              rw [ite_eq_right (by rw [gadDepth_right]; omega)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
    · rcases (gadSubdivGraph_adj_inr_inl hm r₁ z₁ b).mp hadjp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hr : r₁ = r
        · subst hr
          dsimp only [subdivEdgeTag, rDepth]
          simp only [gadDepth_left, ↓reduceIte, zero_add, Option.some.injEq, Sigma.ext_iff,
            heq_eq_eq, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, false_iff,
            not_and, Fin.ext_iff]
          constructor
          · intro h1 h2; omega
          · exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h2⟩ ↦ h2⟩
        · constructor
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h; rw [ite_eq_left (gadDepth_left _ _)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h; rw [ite_eq_left (gadDepth_left _ _)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
      · by_cases hr : r₁ = r
        · subst hr
          dsimp only [subdivEdgeTag, rDepth]
          simp only [gadDepth_right, show 2 * m r₁ + 1 ≠ 0 by omega, ↓reduceIte,
            ite_eq_right (hadj r₁).ne.symm, Option.some.injEq, Sigma.ext_iff, heq_eq_eq,
            Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, false_iff,
            not_and, Fin.ext_iff]
          constructor
          · exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun ⟨h1, _⟩ ↦ by omega⟩
          · intro h1 h2; omega
        · constructor
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h
              rw [ite_eq_right (by rw [gadDepth_right]; omega)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
          · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
            · dsimp only [subdivEdgeTag] at h
              rw [ite_eq_right (by rw [gadDepth_right]; omega)] at h
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
            · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
    · obtain ⟨hr', hz⟩ := (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp hadjp
      subst hr'
      dsimp only at hz
      have h1 := gadDepth_le z₁; have h2 := gadDepth_le z₂
      by_cases hr : r₁ = r
      · subst hr
        rcases gadDepth_eq_of_adj (hm r₁) hz with hdep | hdep
        · dsimp only [subdivEdgeTag, rDepth]
          rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left rfl]
          simp only [Option.some.injEq, Sigma.ext_iff, heq_eq_eq, Prod.mk.injEq, true_and,
            Bool.false_eq_true, false_and, false_iff, not_and, Fin.ext_iff,
            Nat.min_eq_left (by omega : gadDepth z₁ + 1 ≤ 2 * m r₁ + 2)]
          constructor
          · exact ⟨fun h ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦ h⟩
          · intro ha hb; omega
        · dsimp only [subdivEdgeTag, rDepth]
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
          simp only [Option.some.injEq, Sigma.ext_iff, heq_eq_eq, Prod.mk.injEq, true_and,
            Bool.true_eq_false, false_and, false_iff, not_and, Fin.ext_iff,
            Nat.min_eq_left (by omega : gadDepth z₂ + 1 ≤ 2 * m r₁ + 2)]
          constructor
          · intro ha hb; omega
          · exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · constructor
        · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
          · dsimp only [subdivEdgeTag] at h; split_ifs at h <;>
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
          · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
        · refine iff_of_false (fun h ↦ hr ?_) (fun ⟨h, _⟩ ↦ ?_)
          · dsimp only [subdivEdgeTag] at h; split_ifs at h <;>
              exact (Sigma.ext_iff.mp (Option.some.inj h)).1
          · dsimp only [rDepth] at h; rw [ite_eq_right hr] at h; cases h
  have hdepth_hom : ∀ (r : R) (p : GadSubdivVert V d R m) t, rDepth eU eV m r p = some t →
      t ≤ 2 * m r + 3 → gadSubdivHom hm f w hw p = (w r).getVert t := fun r p t hp _ ↦ by
    rcases p with a | ⟨r', z⟩
    · dsimp [rDepth] at hp
      by_cases h1 : a = eU r
      · subst h1
        rw [ite_eq_left rfl] at hp
        have ht0 : t = 0 := Option.some.inj hp.symm
        subst ht0
        simp
      · rw [ite_eq_right h1] at hp
        by_cases h2 : a = eV r
        · subst h2
          rw [ite_eq_left rfl] at hp
          have htop : t = 2 * m r + 3 := Option.some.inj hp.symm
          subst htop
          simp [← hw r]
        · rw [ite_eq_right h2] at hp
          cases hp
    · dsimp [rDepth] at hp
      by_cases h1 : r' = r
      · subst h1
        rw [ite_eq_left rfl] at hp
        have htz : t = gadDepth z + 1 := Option.some.inj hp.symm
        subst htz
        rfl
      · rw [ite_eq_right h1] at hp
        cases hp
  have hfib := Finset.card_eq_sum_card_fiberwise (f := subdivEdgeTag (V := V) (d := d) (m := m))
    (s := E) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [← Set.ncard_coe_finset, show (E : Set (GadSubdivVert V d R m × GadSubdivVert V d R m)) =
      {p | (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
        gadSubdivHom hm f w hw p.1 = x ∧ gadSubdivHom hm f w hw p.2 = y} by ext; simp [E]] at hfib
  rw [hfib, Fintype.sum_option, Fintype.sum_sigma]
  congr 1
  · have hbij : (Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2 ∧
        (∀ r, s(p.1, p.2) ≠ s(eU r, eV r)) ∧ f p.1 = x ∧ f p.2 = y).card =
        (E.filter fun p ↦ subdivEdgeTag p = none).card :=
      Finset.card_bij (fun p _ ↦ (Sum.inl p.1, Sum.inl p.2))
        (fun ⟨a, b⟩ hab ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨hab.1, hab.2.1⟩, hab.2.2.1, hab.2.2.2⟩, rfl⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
          (Sum.inl.inj (congrArg Prod.snd h)))
        (fun ⟨p₁, p₂⟩ hp ↦ by
          rcases p₁ with a | ⟨_, _⟩ <;> rcases p₂ with b | ⟨_, _⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E,
              gadSubdivGraph_adj_inl_inl, gadSubdivHom_inl] at hp
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1.1, hp.1.1.2,
              hp.1.2.1, hp.1.2.2⟩, rfl⟩
          all_goals
            rcases Finset.mem_filter.mp hp with ⟨_, htag⟩
            dsimp [subdivEdgeTag] at htag
            split_ifs at htag)
    rw [← hbij, ← Set.ncard_coe_finset]; congr 1; ext; simp
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun t _ ↦ ?_
    · have ht1 : t.1 ≤ 2 * m r + 3 := by omega
      have ht2 : t.1 + 1 ≤ 2 * m r + 3 := by omega
      split_ifs with hxy
      · rw [← rDepth_fwd_card hd hadj hm r t, ← Set.ncard_coe_finset]
        congr 1; ext ⟨p₁, p₂⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hadjp, _, _⟩, htag⟩ ↦ ⟨hadjp, (htag_fwd p₁ p₂ r t hadjp).1.mp htag⟩,
          fun ⟨hadjp, hp1, hp2⟩ ↦ ⟨⟨hadjp, (hdepth_hom r p₁ t.1 hp1 ht1).trans hxy.1,
            (hdepth_hom r p₂ (t.1 + 1) hp2 ht2).trans hxy.2⟩,
            (htag_fwd p₁ p₂ r t hadjp).1.mpr ⟨hp1, hp2⟩⟩⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ⟨p₁, p₂⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hp
        have ⟨hp1, hp2⟩ := (htag_fwd p₁ p₂ r t hp.1.1).1.mp hp.2
        exact hxy ⟨(hdepth_hom r p₁ t.1 hp1 ht1).symm.trans hp.1.2.1,
          (hdepth_hom r p₂ (t.1 + 1) hp2 ht2).symm.trans hp.1.2.2⟩
    · have ht1 : t.1 ≤ 2 * m r + 3 := by omega
      have ht2 : t.1 + 1 ≤ 2 * m r + 3 := by omega
      split_ifs with hxy
      · rw [← rDepth_fwd_card hd hadj hm r t,
          show {p : GadSubdivVert V d R m × GadSubdivVert V d R m |
              (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
              rDepth eU eV m r p.1 = some t.1 ∧ rDepth eU eV m r p.2 = some (t.1 + 1)}.ncard =
            (Finset.univ.filter fun p : GadSubdivVert V d R m × GadSubdivVert V d R m ↦
              (gadSubdivGraph H eU eV hm).Adj p.1 p.2 ∧
              rDepth eU eV m r p.1 = some t.1 ∧
              rDepth eU eV m r p.2 = some (t.1 + 1)).card by
            rw [← Set.ncard_coe_finset]; congr 1; ext; simp]
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun ⟨p₁, p₂⟩ hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hp ⊢
            exact ⟨hp.1.1.symm, ((htag_fwd p₁ p₂ r t hp.1.1).2.mp hp.2).2,
              ((htag_fwd p₁ p₂ r t hp.1.1).2.mp hp.2).1⟩)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun ⟨p₁, p₂⟩ hp ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hp ⊢
            exact ⟨(p₂, p₁), ⟨⟨hp.1.symm, (hdepth_hom r p₂ (t.1 + 1) hp.2.2 ht2).trans hxy.1,
              (hdepth_hom r p₁ t.1 hp.2.1 ht1).trans hxy.2⟩,
              (htag_fwd p₂ p₁ r t hp.1.symm).2.mpr ⟨hp.2.2, hp.2.1⟩⟩, rfl⟩)
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ⟨p₁, p₂⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hp
        have ⟨hp1, hp2⟩ := (htag_fwd p₁ p₂ r t hp.1.1).2.mp hp.2
        exact hxy ⟨(hdepth_hom r p₁ (t.1 + 1) hp1 ht2).symm.trans hp.1.2.1,
          (hdepth_hom r p₂ t.1 hp2 ht1).symm.trans hp.1.2.2⟩

/-- Linear potential extension of `h : V → ℝ` across all `Gad(m r)` subdivisions. -/
noncomputable def gadSubdivPotential {V : Type*} {d : ℕ} {R : Type*}
    (eU eV : R → V) (m : R → ℕ) (h : V → ℝ) : GadSubdivVert V d R m → ℝ
  | Sum.inl a => h a
  | Sum.inr ⟨r, z⟩ =>
      h (eU r) + (h (eV r) - h (eU r)) * ((gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ))

@[simp] lemma gadSubdivPotential_inl {V : Type*} {d : ℕ} {R : Type*}
    (eU eV : R → V) (m : R → ℕ) (h : V → ℝ) (a : V) :
    gadSubdivPotential (d := d) eU eV m h (Sum.inl a) = h a := by simp [gadSubdivPotential]

@[simp] lemma gadSubdivPotential_inr {V : Type*} {d : ℕ} {R : Type*}
    (eU eV : R → V) (m : R → ℕ) (h : V → ℝ) (r : R) (z : GadVert d (m r)) :
    gadSubdivPotential eU eV m h (Sum.inr ⟨r, z⟩) =
      h (eU r) + (h (eV r) - h (eU r)) * ((gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ)) := by
  simp [gadSubdivPotential]

theorem gadSubdivPotential_mem_Icc {V : Type*} {d : ℕ} {R : Type*}
    (eU eV : R → V) (m : R → ℕ) {h : V → ℝ} {lo hi : ℝ}
    (hh : ∀ a, h a ∈ Set.Icc lo hi) (x : GadSubdivVert V d R m) :
    gadSubdivPotential eU eV m h x ∈ Set.Icc lo hi := by
  rcases x with a | ⟨r, z⟩
  · exact hh a
  · have hden : (0 : ℝ) < 2 * m r + 3 := by positivity
    have ht0 : (0 : ℝ) ≤ (gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ) := by positivity
    have ht1 : (gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ) ≤ 1 :=
      (div_le_one hden).mpr
        (by exact_mod_cast (by have := gadDepth_le z; omega : gadDepth z + 1 ≤ 2 * m r + 3))
    rw [show gadSubdivPotential eU eV m h (Sum.inr ⟨r, z⟩) =
      (1 - (gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ)) * h (eU r) +
      ((gadDepth z + 1 : ℝ) / (2 * m r + 3 : ℝ)) * h (eV r) by simp; ring]
    exact ⟨by nlinarith [(hh (eU r)).1, (hh (eV r)).1],
      by nlinarith [(hh (eU r)).2, (hh (eV r)).2]⟩

theorem abs_gadSubdivPotential_le {V : Type*} {d : ℕ} {R : Type*}
    (eU eV : R → V) (m : R → ℕ) {h : V → ℝ} {B : ℝ}
    (hh : ∀ a, |h a| ≤ B) (x : GadSubdivVert V d R m) :
    |gadSubdivPotential eU eV m h x| ≤ B :=
  abs_le.mpr (gadSubdivPotential_mem_Icc eU eV m (fun a ↦ abs_le.mp (hh a)) x)

theorem abs_gadSubdivPotential_sub_le {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (h : V → ℝ)
    {C_surv C_gad : ℝ}
    (hsurv : ∀ a b, H.Adj a b → (∀ r, s(a, b) ≠ s(eU r, eV r)) → |h b - h a| ≤ C_surv)
    (hgad : ∀ r, |h (eV r) - h (eU r)| / (2 * m r + 3 : ℝ) ≤ C_gad)
    {x y : GadSubdivVert V d R m} (hadj : (gadSubdivGraph H eU eV hm).Adj x y) :
    |gadSubdivPotential eU eV m h y - gadSubdivPotential eU eV m h x| ≤ max C_surv C_gad := by
  have hstep : ∀ (r : R) (k₁ k₂ : ℕ), (k₂ = k₁ + 1 ∨ k₁ = k₂ + 1) →
      |(h (eU r) + (h (eV r) - h (eU r)) * ((k₂ : ℝ) / (2 * m r + 3 : ℝ))) -
       (h (eU r) + (h (eV r) - h (eU r)) * ((k₁ : ℝ) / (2 * m r + 3 : ℝ)))| ≤ C_gad := by
    intro r k₁ k₂ hk
    have hden : (0 : ℝ) < 2 * m r + 3 := by positivity
    rcases hk with rfl | rfl
    · rw [show (h (eU r) + (h (eV r) - h (eU r)) * (((k₁ + 1 : ℕ) : ℝ) / (2 * m r + 3 : ℝ))) -
          (h (eU r) + (h (eV r) - h (eU r)) * ((k₁ : ℝ) / (2 * m r + 3 : ℝ))) =
          (h (eV r) - h (eU r)) / (2 * m r + 3 : ℝ) by push_cast; ring,
        abs_div, abs_of_pos hden]; exact hgad r
    · rw [show (h (eU r) + (h (eV r) - h (eU r)) * ((k₂ : ℝ) / (2 * m r + 3 : ℝ))) -
          (h (eU r) + (h (eV r) - h (eU r)) * (((k₂ + 1 : ℕ) : ℝ) / (2 * m r + 3 : ℝ))) =
          -((h (eV r) - h (eU r)) / (2 * m r + 3 : ℝ)) by push_cast; ring,
        abs_neg, abs_div, abs_of_pos hden]; exact hgad r
  have hbound : ∀ r : R, |h (eV r) - h (eU r)| / (2 * m r + 3 : ℝ) ≤ max C_surv C_gad := fun r ↦
    (hgad r).trans (le_max_right _ _)
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · exact (hsurv a b hadj.1 hadj.2).trans (le_max_left _ _)
  · have hden : (0 : ℝ) < 2 * (m r₂ : ℝ) + 3 := by positivity
    have hne : (2 * (m r₂ : ℝ) + 3) ≠ 0 := hden.ne'
    rcases (gadSubdivGraph_adj_inl_inr hm a r₂ z₂).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gadSubdivPotential_inl, gadSubdivPotential_inr, gadDepth_left, Nat.cast_zero, zero_add,
        show h (eU r₂) + (h (eV r₂) - h (eU r₂)) * ((1 : ℝ) / (2 * m r₂ + 3 : ℝ)) -
          h (eU r₂) = (h (eV r₂) - h (eU r₂)) / (2 * m r₂ + 3 : ℝ) by ring,
        abs_div, abs_of_pos hden]
      exact hbound r₂
    · have hfrac : (1 : ℝ) - ((↑(2 * m r₂ + 1) + 1 : ℝ) / (2 * m r₂ + 3 : ℝ)) =
          1 / (2 * m r₂ + 3 : ℝ) := by
        rw [sub_eq_iff_eq_add, ← add_div]
        push_cast
        rw [show 1 + (2 * (m r₂ : ℝ) + 1 + 1) = 2 * (m r₂ : ℝ) + 3 by ring, div_self hne]
      rw [gadSubdivPotential_inl, gadSubdivPotential_inr, gadDepth_right,
        show h (eU r₂) + (h (eV r₂) - h (eU r₂)) *
          ((↑(2 * m r₂ + 1) + 1 : ℝ) / (2 * m r₂ + 3 : ℝ)) - h (eV r₂) =
          -((h (eV r₂) - h (eU r₂)) *
            (1 - (↑(2 * m r₂ + 1) + 1 : ℝ) / (2 * m r₂ + 3 : ℝ))) by ring,
        hfrac, abs_neg, mul_one_div, abs_div, abs_of_pos hden]
      exact hbound r₂
  · have hden : (0 : ℝ) < 2 * (m r₁ : ℝ) + 3 := by positivity
    have hne : (2 * (m r₁ : ℝ) + 3) ≠ 0 := hden.ne'
    rcases (gadSubdivGraph_adj_inr_inl hm r₁ z₁ b).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [gadSubdivPotential_inl, gadSubdivPotential_inr, gadDepth_left, Nat.cast_zero, zero_add,
        show h (eU r₁) - (h (eU r₁) + (h (eV r₁) - h (eU r₁)) *
          ((1 : ℝ) / (2 * m r₁ + 3 : ℝ))) =
          -((h (eV r₁) - h (eU r₁)) / (2 * m r₁ + 3 : ℝ)) by ring,
        abs_neg, abs_div, abs_of_pos hden]
      exact hbound r₁
    · have hfrac : (1 : ℝ) - ((↑(2 * m r₁ + 1) + 1 : ℝ) / (2 * m r₁ + 3 : ℝ)) =
          1 / (2 * m r₁ + 3 : ℝ) := by
        rw [sub_eq_iff_eq_add, ← add_div]
        push_cast
        rw [show 1 + (2 * (m r₁ : ℝ) + 1 + 1) = 2 * (m r₁ : ℝ) + 3 by ring, div_self hne]
      rw [gadSubdivPotential_inl, gadSubdivPotential_inr, gadDepth_right,
        show h (eV r₁) - (h (eU r₁) + (h (eV r₁) - h (eU r₁)) *
          ((↑(2 * m r₁ + 1) + 1 : ℝ) / (2 * m r₁ + 3 : ℝ))) =
          (h (eV r₁) - h (eU r₁)) *
            (1 - (↑(2 * m r₁ + 1) + 1 : ℝ) / (2 * m r₁ + 3 : ℝ)) by ring,
        hfrac, mul_one_div, abs_div, abs_of_pos hden]
      exact hbound r₁
  · rcases (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp hadj with ⟨hr, hz⟩
    subst hr
    dsimp only at hz
    rw [gadSubdivPotential_inr, gadSubdivPotential_inr]
    rcases gadDepth_eq_of_adj (hm r₁) hz with hdep | hdep
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (hstep r₁ (gadDepth z₁ + 1) (gadDepth z₂ + 1) (Or.inl (by omega))).trans
          (le_max_right C_surv C_gad)
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (hstep r₁ (gadDepth z₁ + 1) (gadDepth z₂ + 1) (Or.inr (by omega))).trans
          (le_max_right C_surv C_gad)

end GadSubdivision

end Papers.arxiv_2512_17071
