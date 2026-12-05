module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Gluing Lemma for `(k, r)`-Graphs

This module formalizes the graph gluing lemma (Section 2, Lemma `lem:glue`) of Skottova and
Steiner (*Critical edge sets in vertex-critical graphs*, `arXiv:2508.08703`): given a
`k`-chromatic-critical graph `H` (`SimpleGraph.IsChromaticCritical`) of order `h` with `t` edges
and `(k, r)`-graphs `G_1, ..., G_t` of orders `n_1, ..., n_t ≥ 1` (`k ≥ 4`, `r ≥ 1`, `h ≥ 1`),
replacing each edge `u_i w_i` of `H` by a vertex-deleted gadget `G_i - v_i` attached to `u_i` and
`w_i` according to a `(k - 1)`-coloring of `G_i - v_i` produces a `(k, r)`-graph of order
`h + ∑ i, (n_i - 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_08703.GlueVertex`: vertex type of the glued graph.
- `Papers.arxiv_2508_08703.glueGraph`: the glued simple graph on `GlueVertex`.
- `Papers.arxiv_2508_08703.isKRGraph_glueGraph`: the glued graph is a `(k, r)`-graph.
- `Papers.arxiv_2508_08703.existsKRGraphOrder_gluing`: order-gluing lemma (`lem:glue`).
- `Papers.arxiv_2508_08703.existsKRGraphOrder_gluing_witness`,
  `Papers.arxiv_2508_08703.glueGraph_nontrivial_witness`: non-degenerate intended-domain
  witnesses.

## Source correspondence

Corresponds to Section 2 (`sec:deduct`), Lemma `lem:glue`, of
`main.tex` (`arXiv:2508.08703`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

section Gluing

/-- Vertex type of the glued graph formed from a base type `V` and vertex-deleted gadgets
`{x : W i // x ≠ v i}` indexed by `i : ι`. -/
abbrev GlueVertex {ι : Type*} (V : Type*) {W : ι → Type*} (v : ∀ i : ι, W i) : Type _ :=
  V ⊕ Σ i : ι, {x : W i // x ≠ v i}

/-- Glued graph on `GlueVertex V v`: `V` forms an independent set, each gadget `{x // x ≠ v i}`
carries the induced subgraph `G i - v i`, and each `i : ι` joins `u i` to `A i` and `w i` to
`B i`. -/
def glueGraph {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) :
    SimpleGraph (GlueVertex V v) where
  Adj x y := match x, y with
    | .inl _, .inl _ => False
    | .inl a, .inr b => (a = u b.1 ∧ b.2 ∈ A b.1) ∨ (a = w b.1 ∧ b.2 ∈ B b.1)
    | .inr a, .inl b => (b = u a.1 ∧ a.2 ∈ A a.1) ∨ (b = w a.1 ∧ a.2 ∈ B a.1)
    | .inr a, .inr b => ∃ hij : a.1 = b.1, (G b.1).Adj (hij ▸ a.2.1) b.2.1
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact False.elim h
    · exact h
    · exact h
    · rcases a with ⟨i, x'⟩
      rcases b with ⟨j, y'⟩
      dsimp only at h
      rcases h with ⟨rfl, hadj⟩
      exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, x'⟩) h
    · exact False.elim h
    · rcases h with ⟨hij, hadj⟩
      have heq : hij = rfl := rfl
      rw [heq] at hadj
      exact (G i).loopless.irrefl x'.1 hadj⟩

/-- Definitional expansion of adjacency in `glueGraph`. -/
lemma glueGraph_adj_def {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (x y : GlueVertex V v) :
    (glueGraph G v u w A B).Adj x y =
      match x, y with
      | .inl _, .inl _ => False
      | .inl a, .inr b => (a = u b.1 ∧ b.2 ∈ A b.1) ∨ (a = w b.1 ∧ b.2 ∈ B b.1)
      | .inr a, .inl b => (b = u a.1 ∧ a.2 ∈ A a.1) ∨ (b = w a.1 ∧ a.2 ∈ B a.1)
      | .inr a, .inr b => ∃ hij : a.1 = b.1, (G b.1).Adj (hij ▸ a.2.1) b.2.1 :=
  rfl

@[simp]
theorem not_glueGraph_adj_inl_inl {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (a b : V) :
    ¬ (glueGraph G v u w A B).Adj (.inl a) (.inl b) :=
  id

@[simp]
theorem glueGraph_adj_inl_inr {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (a : V) (i : ι) (z : {x : W i // x ≠ v i}) :
    (glueGraph G v u w A B).Adj (.inl a) (.inr ⟨i, z⟩) ↔
      (a = u i ∧ z ∈ A i) ∨ (a = w i ∧ z ∈ B i) :=
  Iff.rfl

@[simp]
theorem glueGraph_adj_inr_inl {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (i : ι) (z : {x : W i // x ≠ v i}) (a : V) :
    (glueGraph G v u w A B).Adj (.inr ⟨i, z⟩) (.inl a) ↔
      (a = u i ∧ z ∈ A i) ∨ (a = w i ∧ z ∈ B i) :=
  Iff.rfl

theorem glueGraph_adj_inr_inr {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (i j : ι)
    (x' : {x : W i // x ≠ v i}) (y' : {x : W j // x ≠ v j}) :
    (glueGraph G v u w A B).Adj (.inr ⟨i, x'⟩) (.inr ⟨j, y'⟩) ↔
      ∃ hij : i = j, (G j).Adj (hij ▸ x'.1) y'.1 :=
  Iff.rfl

@[simp]
theorem glueGraph_adj_inr_inr_same {V ι : Type*} {W : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (W i)) (v : ∀ i : ι, W i) (u w : ι → V)
    (A B : ∀ i : ι, Set {x : W i // x ≠ v i}) (i : ι)
    (x' y' : {x : W i // x ≠ v i}) :
    (glueGraph G v u w A B).Adj (.inr ⟨i, x'⟩) (.inr ⟨i, y'⟩) ↔ (G i).Adj x'.1 y'.1 := by
  constructor
  · rintro ⟨hij, hadj⟩
    have heq : hij = rfl := rfl
    rw [heq] at hadj
    exact hadj
  · intro hadj
    exact ⟨rfl, hadj⟩

/-- Cardinality of `GlueVertex V v` for finite `V`, `ι`, and `W i`. -/
theorem card_glueVertex {V ι : Type*} {W : ι → Type*}
    [Fintype V] [Fintype ι] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (v : ∀ i : ι, W i) :
    Fintype.card (GlueVertex V v) = Fintype.card V + ∑ i : ι, (Fintype.card (W i) - 1) := by
  classical
  rw [Fintype.card_sum, Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_of_subtype (Finset.univ.erase (v i)) (fun x ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Permutation of `Fin m` sending `0 ↦ b` and `1 ↦ a` when `a ≠ b` and `2 ≤ m`. -/
private def swapTwoColors {m : ℕ} [NeZero m] (a b : Fin m) : Equiv.Perm (Fin m) :=
  (Equiv.swap 0 b).trans (Equiv.swap ((Equiv.swap 0 b) 1) a)

private lemma swapTwoColors_apply_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {a b : Fin m} (hab : a ≠ b) :
    swapTwoColors a b 0 = b := by
  have h01 : (0 : Fin m) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
    omega
  have hne1 : b ≠ (Equiv.swap (0 : Fin m) b) 1 := by
    intro h
    have h1 : (Equiv.swap (0 : Fin m) b) 0 = (Equiv.swap (0 : Fin m) b) 1 :=
      (Equiv.swap_apply_left (0 : Fin m) b).trans h
    exact h01 ((Equiv.swap (0 : Fin m) b).injective h1)
  simp only [swapTwoColors, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hne1 hab.symm

private lemma swapTwoColors_apply_one {m : ℕ} [NeZero m] (a b : Fin m) :
    swapTwoColors a b 1 = a := by
  simp [swapTwoColors]

private lemma glueGraph_not_colorable_deleteEdges {V ι : Type*} {W : ι → Type*}
    [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : ∀ i : ι, SimpleGraph (W i)} {v : ∀ i : ι, W i} {u w : ι → V}
    {k r : ℕ} [NeZero (k - 1)] (hk : 4 ≤ k)
    (hH : H.IsChromaticCritical k) (eEquiv : ι ≃ H.edgeFinset)
    (huw : ∀ i, s(u i, w i) = (eEquiv i).1)
    (hG : ∀ i, IsKRGraph (G i) k r)
    (c : ∀ i, ((G i).induce ({v i}ᶜ : Set (W i))).Coloring (Fin (k - 1)))
    (A B : ∀ i, Set {x : W i // x ≠ v i})
    (hA : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ A i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ = 0)
    (hB : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ B i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ ≠ 0)
    (R : Finset (Sym2 (GlueVertex V v))) (hR : R.card ≤ r) :
    ¬ ((glueGraph G v u w A B).deleteEdges (R : Set (Sym2 (GlueVertex V v)))).Colorable
        (k - 1) := by
  classical
  rintro ⟨C⟩
  have hH_nc : ¬ H.Colorable (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hvc := hH.isVertexCritical
    rw [hk1, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.1
  have hbad : ∃ a b : V, H.Adj a b ∧ C (.inl a) = C (.inl b) := by
    by_contra hno
    push Not at hno
    exact hH_nc ⟨Coloring.mk (fun a ↦ C (.inl a)) fun {a b} hab ↦ hno a b hab⟩
  obtain ⟨a, b, hab, hCab⟩ := hbad
  let i : ι := eEquiv.symm ⟨s(a, b), H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hab)⟩
  have hi_eq : s(u i, w i) = s(a, b) := by
    rw [huw i]
    exact congrArg Subtype.val (eEquiv.apply_symm_apply _)
  have hCuw : C (.inl (u i)) = C (.inl (w i)) := by
    rcases Sym2.eq_iff.mp hi_eq with ⟨hu_eq, hw_eq⟩ | ⟨hu_eq, hw_eq⟩
    · rw [hu_eq, hw_eq, hCab]
    · rw [hu_eq, hw_eq, hCab]
  let f : GlueVertex V v → W i := fun x ↦ match x with
    | .inl _ => v i
    | .inr ⟨j, y⟩ => if hij : j = i then hij ▸ y.1 else v i
  let Ri : Finset (Sym2 (W i)) := R.image (Sym2.map f)
  have hRi_card : Ri.card ≤ r := Finset.card_image_le.trans hR
  have step_v : ∀ (y : W i) (hy : y ≠ v i), (G i).Adj (v i) y →
      s(v i, y) ∉ (Ri : Set (Sym2 (W i))) →
      C (.inl (u i)) ≠ C (.inr ⟨i, ⟨y, hy⟩⟩) := by
    intro y hy hadj hnmem hCeq
    let y' : {x : W i // x ≠ v i} := ⟨y, hy⟩
    by_cases hc0 : c i ⟨y, hy⟩ = 0
    · have hyA : y' ∈ A i := (hA i y').mpr ⟨hadj, hc0⟩
      have hadj_g : (glueGraph G v u w A B).Adj (.inl (u i)) (.inr ⟨i, y'⟩) := by
        simp [hyA]
      have hmemR : s(.inl (u i), .inr ⟨i, y'⟩) ∈ R := by
        by_contra hnR
        have hadj_del : ((glueGraph G v u w A B).deleteEdges
            (R : Set (Sym2 (GlueVertex V v)))).Adj (.inl (u i)) (.inr ⟨i, y'⟩) :=
          deleteEdges_adj.mpr ⟨hadj_g, hnR⟩
        exact C.valid hadj_del hCeq
      apply hnmem
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨s(.inl (u i), .inr ⟨i, y'⟩), hmemR, ?_⟩
      simp [f, y']
    · have hyB : y' ∈ B i := (hB i y').mpr ⟨hadj, hc0⟩
      have hadj_g : (glueGraph G v u w A B).Adj (.inl (w i)) (.inr ⟨i, y'⟩) := by
        simp [hyB]
      have hmemR : s(.inl (w i), .inr ⟨i, y'⟩) ∈ R := by
        by_contra hnR
        have hadj_del : ((glueGraph G v u w A B).deleteEdges
            (R : Set (Sym2 (GlueVertex V v)))).Adj (.inl (w i)) (.inr ⟨i, y'⟩) :=
          deleteEdges_adj.mpr ⟨hadj_g, hnR⟩
        exact C.valid hadj_del (hCuw.symm.trans hCeq)
      apply hnmem
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨s(.inl (w i), .inr ⟨i, y'⟩), hmemR, ?_⟩
      simp [f, y']
  have hcol_Gi : ((G i).deleteEdges (Ri : Set (Sym2 (W i)))).Colorable (k - 1) := by
    refine ⟨Coloring.mk
      (fun x ↦ if hx : x = v i then C (.inl (u i)) else C (.inr ⟨i, ⟨x, hx⟩⟩)) ?_⟩
    intro x y hxy
    obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp hxy
    split_ifs with hx hy hy
    · exact absurd (hx.trans hy.symm) ((G i).ne_of_adj hadj)
    · subst hx
      exact step_v y hy hadj hnmem
    · subst hy
      have hnmem' : s(v i, x) ∉ (Ri : Set (Sym2 (W i))) := by
        rwa [Sym2.eq_swap]
      exact (step_v x hx hadj.symm hnmem').symm
    · have hadj_g : (glueGraph G v u w A B).Adj
          (.inr ⟨i, ⟨x, hx⟩⟩) (.inr ⟨i, ⟨y, hy⟩⟩) := by
        simp [hadj]
      have hnR : s(.inr ⟨i, ⟨x, hx⟩⟩, .inr ⟨i, ⟨y, hy⟩⟩) ∉
          (R : Set (Sym2 (GlueVertex V v))) := by
        intro hmemR
        apply hnmem
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨s(.inr ⟨i, ⟨x, hx⟩⟩, .inr ⟨i, ⟨y, hy⟩⟩), hmemR, by simp [f]⟩
      exact C.valid (deleteEdges_adj.mpr ⟨hadj_g, hnR⟩)
  exact ((isKRGraph_iff_finset (by omega : 1 ≤ k)).mp (hG i)).2 Ri hRi_card hcol_Gi

private lemma glueGraph_colorable_induce_compl_inl {V ι : Type*} {W : ι → Type*}
    [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : ∀ i : ι, SimpleGraph (W i)} {v : ∀ i : ι, W i} {u w : ι → V}
    {k : ℕ} [NeZero (k - 1)] (hk : 4 ≤ k)
    (hH : H.IsChromaticCritical k) (eEquiv : ι ≃ H.edgeFinset)
    (huw : ∀ i, s(u i, w i) = (eEquiv i).1)
    (c : ∀ i, ((G i).induce ({v i}ᶜ : Set (W i))).Coloring (Fin (k - 1)))
    (A B : ∀ i, Set {x : W i // x ≠ v i})
    (hA : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ A i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ = 0)
    (hB : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ B i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ ≠ 0)
    (v₀ : V) :
    ((glueGraph G v u w A B).induce ({.inl v₀}ᶜ : Set (GlueVertex V v))).Colorable (k - 1) := by
  classical
  have hHc : (H.induce ({v₀}ᶜ : Set V)).Colorable (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hvc := hH.isVertexCritical
    rw [hk1, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.2 v₀
  obtain ⟨cH⟩ := hHc
  have huw_adj : ∀ i, H.Adj (u i) (w i) := fun i ↦ by
    have hmem : s(u i, w i) ∈ H.edgeSet := by
      rw [huw i, ← H.mem_edgeFinset]
      exact (eEquiv i).2
    exact H.mem_edgeSet.mp hmem
  let otherColor : Fin (k - 1) → Fin (k - 1) := fun x ↦ if x = 0 then 1 else 0
  have hother : ∀ x : Fin (k - 1), otherColor x ≠ x := by
    intro x
    dsimp [otherColor]
    split_ifs with hx
    · intro h
      have hv := congrArg Fin.val (h.trans hx)
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k - 1)] at hv
      omega
    · exact Ne.symm hx
  let colPair : ∀ i : ι, {p : Fin (k - 1) × Fin (k - 1) // p.1 ≠ p.2} := fun i ↦
    if hu : u i = v₀ then
      have hw : w i ≠ v₀ := fun h ↦ (H.ne_of_adj (huw_adj i)) (hu.trans h.symm)
      ⟨(otherColor (cH ⟨w i, hw⟩), cH ⟨w i, hw⟩), hother _⟩
    else if hw : w i = v₀ then
      ⟨(cH ⟨u i, hu⟩, otherColor (cH ⟨u i, hu⟩)), (hother _).symm⟩
    else
      ⟨(cH ⟨u i, hu⟩, cH ⟨w i, hw⟩), cH.valid (huw_adj i)⟩
  have hcolPair_u : ∀ i (hu : u i ≠ v₀), (colPair i).1.1 = cH ⟨u i, hu⟩ := by
    intro i hu
    dsimp [colPair]
    split_ifs with hu0
    · exact absurd hu0 hu
    · rfl
    · rfl
  have hcolPair_w : ∀ i (hw : w i ≠ v₀), (colPair i).1.2 = cH ⟨w i, hw⟩ := by
    intro i hw
    dsimp [colPair]
    by_cases hu0 : u i = v₀
    · simp [hu0]
    · simp [hu0, hw]
  let φ : ∀ i, {x : W i // x ≠ v i} → Fin (k - 1) := fun i y ↦
    swapTwoColors (colPair i).1.1 (colPair i).1.2 (c i ⟨y.1, y.2⟩)
  let colFun : ∀ x : GlueVertex V v, x ≠ .inl v₀ → Fin (k - 1)
    | .inl z, hx => cH ⟨z, fun hz ↦ hx (congrArg Sum.inl (Set.mem_singleton_iff.mp hz))⟩
    | .inr ⟨i, y⟩, _ => φ i y
  refine ⟨Coloring.mk (fun x ↦ colFun x.1 (Set.mem_compl_singleton_iff.mp x.2)) ?_⟩
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
  rw [induce_adj] at hadj
  rcases x₁ with a | ⟨i, y₁⟩ <;> rcases x₂ with b | ⟨j, y₂⟩
  · exact absurd hadj (not_glueGraph_adj_inl_inl _ _ _ _ _ _ _ _)
  · have ha : a ≠ v₀ := fun h ↦ hx₁ (by simp [h])
    rw [glueGraph_adj_inl_inr] at hadj
    rcases hadj with ⟨rfl, hyA⟩ | ⟨rfl, hyB⟩
    · have hc0 : c j ⟨y₂.1, y₂.2⟩ = 0 := ((hA j y₂).mp hyA).2
      have hφ : φ j y₂ = (colPair j).1.2 := by
        dsimp [φ]
        rw [hc0]
        exact swapTwoColors_apply_zero (by omega) (colPair j).2
      change cH ⟨u j, _⟩ ≠ φ j y₂
      rw [hφ, ← hcolPair_u j ha]
      exact (colPair j).2
    · have hc0 : c j ⟨y₂.1, y₂.2⟩ ≠ 0 := ((hB j y₂).mp hyB).2
      change cH ⟨w j, _⟩ ≠ φ j y₂
      rw [← hcolPair_w j ha]
      intro heq
      apply hc0
      apply (swapTwoColors (colPair j).1.1 (colPair j).1.2).injective
      change φ j y₂ = swapTwoColors (colPair j).1.1 (colPair j).1.2 0
      rw [← heq, swapTwoColors_apply_zero (by omega) (colPair j).2]
  · have hb : b ≠ v₀ := fun h ↦ hx₂ (by simp [h])
    rw [glueGraph_adj_inr_inl] at hadj
    rcases hadj with ⟨rfl, hyA⟩ | ⟨rfl, hyB⟩
    · have hc0 : c i ⟨y₁.1, y₁.2⟩ = 0 := ((hA i y₁).mp hyA).2
      have hφ : φ i y₁ = (colPair i).1.2 := by
        dsimp [φ]
        rw [hc0]
        exact swapTwoColors_apply_zero (by omega) (colPair i).2
      change φ i y₁ ≠ cH ⟨u i, _⟩
      rw [hφ, ← hcolPair_u i hb]
      exact (colPair i).2.symm
    · have hc0 : c i ⟨y₁.1, y₁.2⟩ ≠ 0 := ((hB i y₁).mp hyB).2
      change φ i y₁ ≠ cH ⟨w i, _⟩
      rw [← hcolPair_w i hb]
      intro heq
      apply hc0
      apply (swapTwoColors (colPair i).1.1 (colPair i).1.2).injective
      change φ i y₁ = swapTwoColors (colPair i).1.1 (colPair i).1.2 0
      rw [heq, swapTwoColors_apply_zero (by omega) (colPair i).2]
  · rw [glueGraph_adj_inr_inr] at hadj
    rcases hadj with ⟨rfl, hadj_G⟩
    change φ i y₁ ≠ φ i y₂
    dsimp [φ]
    exact (swapTwoColors (colPair i).1.1 (colPair i).1.2).injective.ne (c i |>.valid hadj_G)

private lemma glueGraph_colorable_induce_compl_inr {V ι : Type*} {W : ι → Type*}
    [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : ∀ i : ι, SimpleGraph (W i)} {v : ∀ i : ι, W i} {u w : ι → V}
    {k r : ℕ} [NeZero (k - 1)] (hk : 4 ≤ k)
    (hH : H.IsChromaticCritical k) (eEquiv : ι ≃ H.edgeFinset)
    (huw : ∀ i, s(u i, w i) = (eEquiv i).1)
    (hG : ∀ i, IsKRGraph (G i) k r)
    (c : ∀ i, ((G i).induce ({v i}ᶜ : Set (W i))).Coloring (Fin (k - 1)))
    (A B : ∀ i, Set {x : W i // x ≠ v i})
    (hA : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ A i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ = 0)
    (hB : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ B i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ ≠ 0)
    (j : ι) (y₀ : {x : W j // x ≠ v j}) :
    ((glueGraph G v u w A B).induce ({.inr ⟨j, y₀⟩}ᶜ : Set (GlueVertex V v))).Colorable
      (k - 1) := by
  classical
  have hk1 : k = (k - 1) + 1 := by omega
  have hH_nc : ¬ H.Colorable (k - 1) := by
    have hvc := hH.isVertexCritical
    rw [hk1, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.1
  have hHc_edge : (H.deleteEdges {(eEquiv j).1}).Colorable (k - 1) := by
    have hec := hH.isEdgeChromaticCritical
    rw [hk1, isEdgeChromaticCritical_succ_iff_colorable] at hec
    exact hec.2 (eEquiv j).1 (H.mem_edgeFinset.mp (eEquiv j).2)
  obtain ⟨cH⟩ := hHc_edge
  have hCuw_eq : cH (u j) = cH (w j) := by
    by_contra hne
    apply hH_nc
    refine ⟨Coloring.mk cH ?_⟩
    intro a b hab
    by_cases he : s(a, b) = (eEquiv j).1
    · have he' : s(a, b) = s(u j, w j) := he.trans (huw j).symm
      rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact Ne.symm hne
    · exact cH.valid (deleteEdges_adj.mpr ⟨hab, he⟩)
  have hCuw_ne : ∀ i, i ≠ j → cH (u i) ≠ cH (w i) := by
    intro i hij
    have hadj : H.Adj (u i) (w i) := by
      have hmem : s(u i, w i) ∈ H.edgeSet := by
        rw [huw i, ← H.mem_edgeFinset]
        exact (eEquiv i).2
      exact H.mem_edgeSet.mp hmem
    have hne_e : s(u i, w i) ≠ (eEquiv j).1 := by
      rw [huw i]
      intro h
      exact hij (eEquiv.injective (Subtype.ext h))
    exact cH.valid (deleteEdges_adj.mpr ⟨hadj, hne_e⟩)
  have hGj_c : ((G j).induce ({y₀.1}ᶜ : Set (W j))).Colorable (k - 1) := by
    have hvc := (hG j).isVertexCritical
    rw [hk1, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.2 y₀.1
  obtain ⟨ψ₀⟩ := hGj_c
  have hv_mem : v j ∈ ({y₀.1}ᶜ : Set (W j)) := Set.mem_compl_singleton_iff.mpr y₀.2.symm
  let σ : Equiv.Perm (Fin (k - 1)) := Equiv.swap (ψ₀ ⟨v j, hv_mem⟩) (cH (u j))
  have hσ_vj : σ (ψ₀ ⟨v j, hv_mem⟩) = cH (u j) := Equiv.swap_apply_left _ _
  let φ : ∀ i, {x : W i // x ≠ v i} → Fin (k - 1) := fun i y ↦
    swapTwoColors (cH (u i)) (cH (w i)) (c i ⟨y.1, y.2⟩)
  let colFun : ∀ x : GlueVertex V v, x ≠ .inr ⟨j, y₀⟩ → Fin (k - 1)
    | .inl z, _ => cH z
    | .inr ⟨i, y⟩, hx =>
      if hij : i = j then
        have hy_mem : hij ▸ y.1 ∈ ({y₀.1}ᶜ : Set (W j)) := by
          rw [Set.mem_compl_singleton_iff]
          intro heq
          subst hij
          have hy_eq : y = y₀ := Subtype.ext heq
          exact hx (by rw [hy_eq])
        σ (ψ₀ ⟨hij ▸ y.1, hy_mem⟩)
      else φ i y
  refine ⟨Coloring.mk (fun x ↦ colFun x.1 (Set.mem_compl_singleton_iff.mp x.2)) ?_⟩
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
  rw [induce_adj] at hadj
  rcases x₁ with a | ⟨i₁, y₁⟩ <;> rcases x₂ with b | ⟨i₂, y₂⟩
  · exact absurd hadj (not_glueGraph_adj_inl_inl _ _ _ _ _ _ _ _)
  · rw [glueGraph_adj_inl_inr] at hadj
    rcases eq_or_ne i₂ j with rfl | hij
    · change cH a ≠ if hij : i₂ = i₂ then _ else _
      simp only [↓reduceDIte]
      have hCuw_a : cH a = cH (u i₂) := by
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact hCuw_eq.symm
      have hadj_v : (G i₂).Adj (v i₂) y₂.1 := by
        rcases hadj with ⟨_, hyA⟩ | ⟨_, hyB⟩
        · exact ((hA i₂ y₂).mp hyA).1
        · exact ((hB i₂ y₂).mp hyB).1
      rw [hCuw_a, ← hσ_vj]
      have hy₂_mem : y₂.1 ∈ ({y₀.1}ᶜ : Set (W i₂)) :=
        Set.mem_compl_singleton_iff.mpr fun heq ↦
          Set.mem_compl_singleton_iff.mp hx₂ (by rw [Subtype.ext heq])
      exact σ.injective.ne (ψ₀.valid (v := ⟨v i₂, hv_mem⟩) (w := ⟨y₂.1, hy₂_mem⟩)
        (induce_adj.mpr hadj_v))
    · change cH a ≠ if hij' : i₂ = j then _ else φ i₂ y₂
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hne_uw : cH (u i₂) ≠ cH (w i₂) := hCuw_ne i₂ hij
      rcases hadj with ⟨rfl, hyA⟩ | ⟨rfl, hyB⟩
      · have hc0 : c i₂ ⟨y₂.1, y₂.2⟩ = 0 := ((hA i₂ y₂).mp hyA).2
        dsimp [φ]
        rw [hc0, swapTwoColors_apply_zero (by omega) hne_uw]
        exact hne_uw
      · have hc0 : c i₂ ⟨y₂.1, y₂.2⟩ ≠ 0 := ((hB i₂ y₂).mp hyB).2
        intro heq
        apply hc0
        apply (swapTwoColors (cH (u i₂)) (cH (w i₂))).injective
        change φ i₂ y₂ = swapTwoColors (cH (u i₂)) (cH (w i₂)) 0
        rw [← heq, swapTwoColors_apply_zero (by omega) hne_uw]
  · rw [glueGraph_adj_inr_inl] at hadj
    rcases eq_or_ne i₁ j with rfl | hij
    · change (if hij : i₁ = i₁ then _ else _) ≠ cH b
      simp only [↓reduceDIte]
      have hCuw_b : cH b = cH (u i₁) := by
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · exact hCuw_eq.symm
      have hadj_v : (G i₁).Adj (v i₁) y₁.1 := by
        rcases hadj with ⟨_, hyA⟩ | ⟨_, hyB⟩
        · exact ((hA i₁ y₁).mp hyA).1
        · exact ((hB i₁ y₁).mp hyB).1
      rw [hCuw_b, ← hσ_vj]
      have hy₁_mem : y₁.1 ∈ ({y₀.1}ᶜ : Set (W i₁)) :=
        Set.mem_compl_singleton_iff.mpr fun heq ↦
          Set.mem_compl_singleton_iff.mp hx₁ (by rw [Subtype.ext heq])
      exact (σ.injective.ne (ψ₀.valid (v := ⟨v i₁, hv_mem⟩) (w := ⟨y₁.1, hy₁_mem⟩)
        (induce_adj.mpr hadj_v))).symm
    · change (if hij' : i₁ = j then _ else φ i₁ y₁) ≠ cH b
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have hne_uw : cH (u i₁) ≠ cH (w i₁) := hCuw_ne i₁ hij
      rcases hadj with ⟨rfl, hyA⟩ | ⟨rfl, hyB⟩
      · have hc0 : c i₁ ⟨y₁.1, y₁.2⟩ = 0 := ((hA i₁ y₁).mp hyA).2
        dsimp [φ]
        rw [hc0, swapTwoColors_apply_zero (by omega) hne_uw]
        exact hne_uw.symm
      · have hc0 : c i₁ ⟨y₁.1, y₁.2⟩ ≠ 0 := ((hB i₁ y₁).mp hyB).2
        intro heq
        apply hc0
        apply (swapTwoColors (cH (u i₁)) (cH (w i₁))).injective
        change φ i₁ y₁ = swapTwoColors (cH (u i₁)) (cH (w i₁)) 0
        rw [heq, swapTwoColors_apply_zero (by omega) hne_uw]
  · rw [glueGraph_adj_inr_inr] at hadj
    rcases hadj with ⟨rfl, hadj_G⟩
    rcases eq_or_ne i₁ j with rfl | hij
    · change (if hij : i₁ = i₁ then _ else _) ≠ (if hij : i₁ = i₁ then _ else _)
      simp only [↓reduceDIte]
      exact σ.injective.ne (ψ₀.valid (induce_adj.mpr hadj_G))
    · change (if hij' : i₁ = j then _ else φ i₁ y₁) ≠ (if hij' : i₁ = j then _ else φ i₁ y₂)
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      dsimp [φ]
      exact (swapTwoColors (cH (u i₁)) (cH (w i₁))).injective.ne (c i₁ |>.valid hadj_G)

/-- The glued graph `glueGraph G v u w A B` is a `(k, r)`-graph whenever `k ≥ 4`, `H` is
`k`-critical with edges enumerated by `eEquiv`, each `G i` is a `(k, r)`-graph, and `A i`, `B i`
partition `N_{G i}(v i)` into color-`0` and non-color-`0` neighbors under a `(k - 1)`-coloring
`c i` of `G i - v i`. -/
theorem isKRGraph_glueGraph {V ι : Type*} {W : ι → Type*}
    [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {G : ∀ i : ι, SimpleGraph (W i)} {v : ∀ i : ι, W i} {u w : ι → V}
    {k r : ℕ} [NeZero (k - 1)] (hk : 4 ≤ k)
    (hH : H.IsChromaticCritical k) (eEquiv : ι ≃ H.edgeFinset)
    (huw : ∀ i, s(u i, w i) = (eEquiv i).1)
    (hG : ∀ i, IsKRGraph (G i) k r)
    (c : ∀ i, ((G i).induce ({v i}ᶜ : Set (W i))).Coloring (Fin (k - 1)))
    (A B : ∀ i, Set {x : W i // x ≠ v i})
    (hA : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ A i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ = 0)
    (hB : ∀ i (y : {x : W i // x ≠ v i}),
      y ∈ B i ↔ (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ ≠ 0) :
    IsKRGraph (glueGraph G v u w A B) k r := by
  classical
  have hdel : ∀ R : Finset (Sym2 (GlueVertex V v)), R.card ≤ r →
      ¬ ((glueGraph G v u w A B).deleteEdges
          (R : Set (Sym2 (GlueVertex V v)))).Colorable (k - 1) :=
    glueGraph_not_colorable_deleteEdges hk hH eEquiv huw hG c A B hA hB
  refine (isKRGraph_iff_finset (by omega : 1 ≤ k)).mpr ⟨?_, hdel⟩
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, isVertexCritical_succ_iff_colorable]
  refine ⟨?_, ?_⟩
  · have h0 := hdel ∅ (Nat.zero_le r)
    simpa using h0
  · rintro (v₀ | ⟨j, y₀⟩)
    · exact glueGraph_colorable_induce_compl_inl hk hH eEquiv huw c A B hA hB v₀
    · exact glueGraph_colorable_induce_compl_inr hk hH eEquiv huw hG c A B hA hB j y₀

/-- **Gluing lemma**: if `k ≥ 4`, `n_1, ..., n_t ≥ 1` are orders of `(k, r)`-graphs, and there
exists a `k`-critical graph of order `h` with `t` edges, then there exists a `(k, r)`-graph of
order `h + ∑ i : Fin t, (n i - 1)`. (This holds for all `r : ℕ`, generalizing `r ≥ 1`, and
`4 ≤ k`-criticality already ensures `h ≥ 4`.) -/
theorem existsKRGraphOrder_gluing {k r h t : ℕ} (hk : 4 ≤ k)
    {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i) (hG : ∀ i, ExistsKRGraphOrder k r (n i))
    (hH : ∃ H : SimpleGraph (Fin h), H.IsChromaticCritical k ∧ H.edgeSet.ncard = t) :
    ExistsKRGraphOrder k r (h + ∑ i : Fin t, (n i - 1)) := by
  classical
  obtain ⟨H, hH_crit, hH_ncard⟩ := hH
  choose G hG_kr using hG
  let v : ∀ i : Fin t, Fin (n i) := fun i ↦ ⟨0, hn i⟩
  have hk1 : k = (k - 1) + 1 := by omega
  have : NeZero (k - 1) := ⟨by omega⟩
  have hcol_ex : ∀ i : Fin t, ((G i).induce ({v i}ᶜ : Set (Fin (n i)))).Colorable (k - 1) := by
    intro i
    have hvc := (hG_kr i).isVertexCritical
    rw [hk1, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.2 (v i)
  let c : ∀ i : Fin t, ((G i).induce ({v i}ᶜ : Set (Fin (n i)))).Coloring (Fin (k - 1)) :=
    fun i ↦ Classical.choice (hcol_ex i)
  let A : ∀ i : Fin t, Set {x : Fin (n i) // x ≠ v i} :=
    fun i ↦ {y | (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ = 0}
  let B : ∀ i : Fin t, Set {x : Fin (n i) // x ≠ v i} :=
    fun i ↦ {y | (G i).Adj (v i) y.1 ∧ c i ⟨y.1, y.2⟩ ≠ 0}
  have hH_finset_card : H.edgeFinset.card = t := by
    rw [← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]
    exact hH_ncard
  let eEquiv : Fin t ≃ H.edgeFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_finset_card])).symm
  let u : Fin t → Fin h := fun i ↦ (eEquiv i).1.out.1
  let w : Fin t → Fin h := fun i ↦ (eEquiv i).1.out.2
  have huw : ∀ i : Fin t, s(u i, w i) = (eEquiv i).1 := fun i ↦ Quot.out_eq (eEquiv i).1
  have hglued_kr : IsKRGraph (glueGraph G v u w A B) k r :=
    isKRGraph_glueGraph hk hH_crit eEquiv huw hG_kr c A B
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  have hcard : Fintype.card (GlueVertex (Fin h) v) = h + ∑ i : Fin t, (n i - 1) := by
    rw [card_glueVertex]
    simp [Fintype.card_fin]
  exact existsKRGraphOrder_of_card_eq hcard hglued_kr

end Gluing

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Intended-domain witness for `existsKRGraphOrder_gluing`: `K_4` is `4`-chromatic-critical with
`6` edges, and gluing six copies of `K_4` along `K_4` yields a `(4, 0)`-graph of order `22`. -/
theorem existsKRGraphOrder_gluing_witness :
    (∃ H : SimpleGraph (Fin 4), H.IsChromaticCritical 4 ∧ H.edgeSet.ncard = 6) ∧
      ExistsKRGraphOrder 4 0 22 := by
  have hK4_crit : (⊤ : SimpleGraph (Fin 4)).IsChromaticCritical 4 := by
    simpa using (isChromaticCritical_top (V := Fin 4))
  have hK4_edges : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hH : ∃ H : SimpleGraph (Fin 4), H.IsChromaticCritical 4 ∧ H.edgeSet.ncard = 6 :=
    ⟨⊤, hK4_crit, hK4_edges⟩
  refine ⟨hH, ?_⟩
  have hglue := existsKRGraphOrder_gluing (k := 4) (r := 0) (h := 4) (t := 6) (by decide)
    (n := fun _ ↦ 4) (fun _ ↦ by decide) (fun _ ↦ existsKRGraphOrder_four_zero_four) hH
  simpa using hglue

/-- Intended-domain witness for `glueGraph` and `isKRGraph_glueGraph`: gluing six copies of `K_4`
along the edges of `K_4` produces a `(4, 0)`-graph with at least one edge. -/
theorem glueGraph_nontrivial_witness :
    ∃ (u w : Fin 6 → Fin 4) (A B : ∀ _ : Fin 6, Set {x : Fin 4 // x ≠ (0 : Fin 4)}),
      IsKRGraph
        (glueGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 4))) (fun _ ↦ (0 : Fin 4)) u w A B)
        4 0 ∧
        ∃ x y : GlueVertex (Fin 4) (fun _ : Fin 6 ↦ (0 : Fin 4)),
          (glueGraph (fun _ : Fin 6 ↦ (⊤ : SimpleGraph (Fin 4)))
            (fun _ ↦ (0 : Fin 4)) u w A B).Adj x y := by
  let H : SimpleGraph (Fin 4) := ⊤
  have hH_crit : H.IsChromaticCritical 4 := by
    simpa [H] using (isChromaticCritical_top (V := Fin 4))
  have hH_card : H.edgeFinset.card = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  let eEquiv : Fin 6 ≃ H.edgeFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hH_card])).symm
  let u : Fin 6 → Fin 4 := fun i ↦ (eEquiv i).1.out.1
  let w : Fin 6 → Fin 4 := fun i ↦ (eEquiv i).1.out.2
  have huw : ∀ i : Fin 6, s(u i, w i) = (eEquiv i).1 := fun i ↦ Quot.out_eq (eEquiv i).1
  let c₀ : (H.induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).Coloring (Fin 3) :=
    Coloring.mk
      (fun x ↦ ⟨x.1.val - 1, by
        have hx : x.1 ≠ 0 := Set.mem_compl_singleton_iff.mp x.2
        have hxpos : 0 < x.1.val := Fin.pos_of_ne_zero hx
        omega⟩)
      (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hne : a ≠ b := H.ne_of_adj (induce_adj.mp hab)
        have ha0 : a ≠ 0 := Set.mem_compl_singleton_iff.mp ha
        have hb0 : b ≠ 0 := Set.mem_compl_singleton_iff.mp hb
        have hap : 0 < a.val := Fin.pos_of_ne_zero ha0
        have hbp : 0 < b.val := Fin.pos_of_ne_zero hb0
        intro heq
        apply hne
        have hv : a.val - 1 = b.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega))
  let A : ∀ _ : Fin 6, Set {x : Fin 4 // x ≠ (0 : Fin 4)} :=
    fun _ ↦ {y | H.Adj 0 y.1 ∧ c₀ ⟨y.1, y.2⟩ = 0}
  let B : ∀ _ : Fin 6, Set {x : Fin 4 // x ≠ (0 : Fin 4)} :=
    fun _ ↦ {y | H.Adj 0 y.1 ∧ c₀ ⟨y.1, y.2⟩ ≠ 0}
  refine ⟨u, w, A, B, ?_, .inr ⟨0, ⟨1, by decide⟩⟩, .inr ⟨0, ⟨2, by decide⟩⟩, ?_⟩
  · exact isKRGraph_glueGraph (by decide) hH_crit eEquiv huw (fun _ ↦ isKRGraph_top_four_zero)
      (fun _ ↦ c₀) A B (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  · rw [glueGraph_adj_inr_inr_same]
    decide

end Witnesses

end Papers.arxiv_2508_08703
