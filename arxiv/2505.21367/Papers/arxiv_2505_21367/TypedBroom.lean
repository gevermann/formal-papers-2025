module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_21367.BroomPruning

import Mathlib.Tactic

/-!
# Monochromatic Leaf Pruning and $t$-Typed Broom Subdigraphs

This module formalizes the Ramsey leaf-coloring and $t$-typing results of Section 2 of
`arXiv:2505.21367`:

1. **Monochromatic sub-arborescences** (Lemma 2.8):
   `exists_monochromatic_outArborescence_subgraph` passes from any finite out-arborescence whose
   leaves are colored with `C` colors to a sub-arborescence with the same root whose leaves form a
   monochromatic subset of the original leaves while preserving at least a `1 / C` fraction of
   every out-degree.
2. **Monochromatic sub-brooms** (Corollary 2.9):
   `exists_monochromatic_broom_subgraph` prunes any leaf-colored finite `(k, d)`-broom to a
   `(k, ⌈d / C⌉)`-broom with monochromatic leaves.
3. **Constructing $t$-typed broom subdigraphs** (Lemma 2.10):
   `exists_typed_broomDigraph_subgraph` passes from any finite `(k, d)`-broom digraph `(D, R)` and
   `t ≤ k` to a $t$-typed `(k, ⌈d / 2^{t(t-1)/2}⌉)`-broom subdigraph with the same root set `R`.

## Main declarations

- `Papers.arxiv_2505_21367.exists_monochromatic_outArborescence_subgraph`
- `Papers.arxiv_2505_21367.exists_monochromatic_broom_subgraph`
- `Papers.arxiv_2505_21367.exists_typed_broomDigraph_subgraph`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Lemma `\label{lem:monochromatic}` (L223–L232).
  - Corollary `\label{cor: colored trees}` (L234–L236).
  - Lemma `\label{lem: get typed}` (L238–L245).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section MonochromaticAndTyped

/-- Push forward `IsBroomDigraph` along a digraph isomorphism `φ : D₁.Iso D₂`. -/
theorem IsBroomDigraph.map_iso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) {R : Set U} {k d : ℕ} (hBD : IsBroomDigraph D₁ R k d) :
    IsBroomDigraph D₂ (φ '' R) k d := by
  rw [isBroomDigraph_iff] at hBD ⊢
  obtain ⟨hR, T₁, hadj₁, hcov₁, hbroom₁, hdisj₁⟩ := hBD
  have hmem_img : ∀ y : V, y ∈ φ '' R ↔ φ.symm y ∈ R := fun y ↦ by
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (φ.symm_apply_apply x).symm ▸ hx,
      fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
  let rPull : φ '' R → R := fun r₂ ↦ ⟨φ.symm r₂.1, (hmem_img r₂.1).mp r₂.2⟩
  let T₂ : (φ '' R) → D₂.Subgraph := fun r₂ ↦
    { verts := {y : V | φ.symm y ∈ (T₁ (rPull r₂)).verts}
      Adj := fun x y ↦ (T₁ (rPull r₂)).Adj (φ.symm x) (φ.symm y)
      adj_sub := @fun x y h ↦ by
        have hadj := (T₁ (rPull r₂)).adj_sub h
        have hrel := φ.map_rel_iff.mpr hadj
        rwa [φ.apply_symm_apply, φ.apply_symm_apply] at hrel
      head_vert := fun h ↦ (T₁ (rPull r₂)).head_vert h
      tail_vert := fun h ↦ (T₁ (rPull r₂)).tail_vert h }
  refine ⟨hR.image φ, T₂, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro hxy
      have hxy₁ : D₁.Adj (φ.symm x) (φ.symm y) :=
        φ.map_rel_iff.mp (by rwa [φ.apply_symm_apply, φ.apply_symm_apply])
      obtain ⟨r₁, hr₁⟩ := (hadj₁ _ _).mp hxy₁
      refine ⟨⟨φ r₁.1, Set.mem_image_of_mem φ r₁.2⟩, ?_⟩
      have heq : rPull ⟨φ r₁.1, Set.mem_image_of_mem φ r₁.2⟩ = r₁ :=
        Subtype.ext (φ.symm_apply_apply r₁.1)
      change (T₁ (rPull _)).Adj _ _
      rwa [heq]
    · rintro ⟨r₂, hr₂⟩
      exact (T₂ r₂).adj_sub hr₂
  · intro y
    obtain ⟨r₁, hy₁⟩ := hcov₁ (φ.symm y)
    refine ⟨⟨φ r₁.1, Set.mem_image_of_mem φ r₁.2⟩, ?_⟩
    have heq : rPull ⟨φ r₁.1, Set.mem_image_of_mem φ r₁.2⟩ = r₁ :=
      Subtype.ext (φ.symm_apply_apply r₁.1)
    change φ.symm y ∈ (T₁ (rPull _)).verts
    rwa [heq]
  · intro r₂
    let r₁ := rPull r₂
    have hr₂_mem : r₂.1 ∈ (T₂ r₂).verts := (hbroom₁ r₁).choose
    let ψ : (T₂ r₂).coe.Iso (T₁ r₁).coe :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨φ.symm z.1, z.2⟩
            invFun := fun w ↦
              ⟨φ w.1, by change φ.symm (φ w.1) ∈ (T₁ r₁).verts; rw [φ.symm_apply_apply]; exact w.2⟩
            left_inv := fun z ↦ by ext; exact φ.apply_symm_apply z.1
            right_inv := fun w ↦ by ext; exact φ.symm_apply_apply w.1 }
        map_rel_iff' := Iff.rfl }
    have hroot_ψ : ψ ⟨r₂.1, hr₂_mem⟩ = ⟨r₁.1, (hbroom₁ r₁).choose⟩ := by ext; rfl
    refine ⟨hr₂_mem, ?_, ?_, ?_⟩
    · apply IsBroom.of_iso ψ
      rw [hroot_ψ]
      exact (hbroom₁ r₁).choose_spec.1
    · intro y hy hsy
      rw [hmem_img]
      have hs₁ : (T₁ r₁).coe.IsSink ⟨φ.symm y, hy⟩ := fun w hw ↦
        hsy (ψ.symm w) (by
          change (T₁ r₁).Adj (φ.symm y) (φ.symm (φ w.1))
          rwa [φ.symm_apply_apply])
      exact (hbroom₁ r₁).choose_spec.2.1 (φ.symm y) hy hs₁
    · intro y hy hne hnsy hyR
      have hne₁ : φ.symm y ≠ r₁.1 := fun h ↦
        hne (by rw [← φ.apply_symm_apply y, h, φ.apply_symm_apply])
      have hns₁ : ¬ (T₁ r₁).coe.IsSink ⟨φ.symm y, hy⟩ := fun hs₁ ↦
        hnsy fun w hw ↦ hs₁ (ψ w) hw
      exact (hbroom₁ r₁).choose_spec.2.2 (φ.symm y) hy hne₁ hns₁ ((hmem_img y).mp hyR)
  · intro r₂ r₂' hne y ⟨hy, hy'⟩
    rw [hmem_img]
    have hne₁ : rPull r₂ ≠ rPull r₂' := fun h ↦ hne (Subtype.ext (by
      have hv : φ.symm r₂.1 = φ.symm r₂'.1 := congrArg Subtype.val h
      rw [← φ.apply_symm_apply r₂.1, hv, φ.apply_symm_apply]))
    exact hdisj₁ _ _ hne₁ ⟨hy, hy'⟩

/-- Push forward `IsTyped` along a digraph isomorphism `φ : D₁.Iso D₂`. -/
theorem IsTyped.map_iso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) {R : Set U} {t : ℕ} (hT : IsTyped D₁ R t) :
    IsTyped D₂ (φ '' R) t := by
  rw [isTyped_iff] at hT ⊢
  intro v
  obtain ⟨a, ha⟩ := hT (φ.symm v)
  refine ⟨a, ?_⟩
  rw [hasType_iff] at ha ⊢
  intro i u w hw
  let mapW : ∀ {x y : V},
      TauCeti.ArrowWalk D₂.AdjHom x y → TauCeti.ArrowWalk D₁.AdjHom (φ.symm x) (φ.symm y) := by
    intro x y p; induction p with
    | nil => exact TauCeti.ArrowWalk.nil _
    | cons p' e ih =>
      refine TauCeti.ArrowWalk.cons ih ⟨φ.map_rel_iff.mp ?_⟩
      simpa only [φ.apply_symm_apply] using e.down
  have hlen : ∀ {x y : V} (p : TauCeti.ArrowWalk D₂.AdjHom x y),
      TauCeti.ArrowWalk.length (mapW p) = TauCeti.ArrowWalk.length p := by
    intro x y p; induction p with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have hmem : u ∈ φ '' R ↔ φ.symm u ∈ R := by
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ (φ.symm_apply_apply x).symm ▸ hx,
      fun hu ↦ ⟨φ.symm u, hu, φ.apply_symm_apply u⟩⟩
  rw [hmem]
  exact ha i (φ.symm u) (mapW w) ((hlen w).trans hw)

private lemma exists_color_ceil_le {α : Type*} [Fintype α] {C : ℕ} (hC : 1 ≤ C)
    (hn : 1 ≤ Fintype.card α) (f : α → Fin C) :
    ∃ c₀ : Fin C, ⌈(Fintype.card α : ℝ) / (C : ℝ)⌉₊ ≤
      (Finset.univ.filter fun x : α ↦ f x = c₀).card := by
  classical
  let q : ℕ := ⌈(Fintype.card α : ℝ) / (C : ℝ)⌉₊
  have hq_pos : 1 ≤ q := Nat.ceil_pos.mpr (by positivity)
  by_contra hnone
  push Not at hnone
  have hsum : Fintype.card α =
      ∑ c : Fin C, (Finset.univ.filter fun x : α ↦ f x = c).card := by
    rw [← Finset.card_biUnion]
    · simp only [← Finset.card_univ]; congr 1; ext x; simp
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hle : ∑ c : Fin C, (Finset.univ.filter fun x : α ↦ f x = c).card ≤ C * (q - 1) := by
    calc ∑ c : Fin C, (Finset.univ.filter fun x : α ↦ f x = c).card
        ≤ ∑ _ : Fin C, (q - 1) := Finset.sum_le_sum fun c _ ↦ by
          have hc : (Finset.univ.filter fun x : α ↦ f x = c).card < q := hnone c
          omega
      _ = C * (q - 1) := by simp
  have hlt_real : ((q - 1 : ℕ) : ℝ) < (Fintype.card α : ℝ) / (C : ℝ) :=
    Nat.lt_ceil.mp (by omega)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hmul : ((C * (q - 1) : ℕ) : ℝ) < (Fintype.card α : ℝ) := by
    push_cast
    calc (C : ℝ) * ((q - 1 : ℕ) : ℝ) < (C : ℝ) * ((Fintype.card α : ℝ) / (C : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_real hC_pos
      _ = (Fintype.card α : ℝ) := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  have hlt_nat : C * (q - 1) < Fintype.card α := by exact_mod_cast hmul
  omega

/-- **Lemma 2.8** (`\label{lem:monochromatic}`, `main.tex` L223–L232): Every finite
out-arborescence `T` rooted at `r` whose leaves are colored with `C ≥ 1` colors contains an
out-arborescence `G` rooted at `r` whose leaves form a monochromatic subset of the leaves of `T`
and in which every vertex `u` satisfies `T.outDegree u / C ≤ (G.coe.outNeighborSet u).ncard`. -/
theorem exists_monochromatic_outArborescence_subgraph {C : ℕ} (hC : 1 ≤ C) :
    ∀ {V : Type*} [Fintype V] {T : Digraph V} {r : V},
      IsOutArborescence T r → (col : V → Fin C) →
      ∃ (G : T.Subgraph) (hr : r ∈ G.verts) (c₀ : Fin C),
        IsOutArborescence G.coe ⟨r, hr⟩ ∧
        (∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x ∧ col x = c₀) ∧
        (∀ x : V, ∀ hx : x ∈ G.verts,
          (T.outDegree x : ℝ) / (C : ℝ) ≤ ((G.coe.outNeighborSet ⟨x, hx⟩).ncard : ℝ)) := by
  intro V _
  generalize hcard : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    intro T r hT col
    classical
    by_cases hsr : T.IsSink r
    · let G : T.Subgraph :=
        { verts := {r}
          Adj := fun _ _ ↦ False
          adj_sub := False.elim
          head_vert := False.elim
          tail_vert := False.elim }
      have hrG : r ∈ G.verts := Set.mem_singleton r
      have hG_arb : IsOutArborescence G.coe ⟨r, hrG⟩ := by
        apply hT.of_subgraph_reflTransGen hrG
        rintro ⟨v, hv⟩
        have hvr : v = r := Set.mem_singleton_iff.mp hv
        subst hvr; exact .refl
      refine ⟨G, hrG, col r, hG_arb, ?_, ?_⟩
      · intro x hx _
        have hxr : x = r := Set.mem_singleton_iff.mp hx
        subst hxr; exact ⟨hsr, rfl⟩
      · intro x hx
        have hxr : x = r := Set.mem_singleton_iff.mp hx
        subst hxr
        have hemp : G.coe.outNeighborSet ⟨x, hx⟩ = ∅ := by
          ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hy ↦ hy
        rw [Digraph.isSink_iff_outDegree_eq_zero.mp hsr, hemp, Set.ncard_empty]
        simp
    · have hchild : ∀ c : {x : V // T.Adj r x},
          ∃ (Bc : (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
            (hrc : ⟨c.1, .refl⟩ ∈ Bc.verts) (γ : Fin C),
            IsOutArborescence Bc.coe ⟨⟨c.1, .refl⟩, hrc⟩ ∧
            (∀ z : {v : V | ReflTransGen T.Adj c.1 v}, ∀ hz : z ∈ Bc.verts,
              Bc.coe.IsSink ⟨z, hz⟩ → T.IsSink z.1 ∧ col z.1 = γ) ∧
            (∀ z : {v : V | ReflTransGen T.Adj c.1 v}, ∀ hz : z ∈ Bc.verts,
              (T.outDegree z.1 : ℝ) / (C : ℝ) ≤
                (((Bc.coe.outNeighborSet ⟨z, hz⟩).ncard) : ℝ)) := by
        intro c
        let Sc : Set V := {v : V | ReflTransGen T.Adj c.1 v}
        have hlt_card : Fintype.card Sc < n := by
          rw [← hcard, Fintype.card_of_finset' (Finset.univ.filter fun v : V ↦ v ∈ Sc) (by simp)]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
          have hr_mem : r ∈ Finset.univ.filter fun v : V ↦ v ∈ Sc := by
            rw [heq]; exact Finset.mem_univ r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem
          exact root_notMem_reflTransGen_child hT c.2 hr_mem
        obtain ⟨Bc, hrc, γ, hBc_arb, hBc_sink, hBc_deg⟩ :=
          ih (Fintype.card Sc) hlt_card rfl (hT.induce_reflTransGen c.1) (fun z ↦ col z.1)
        refine ⟨Bc, hrc, γ, hBc_arb, fun z hz hs ↦ ?_, fun z hz ↦ ?_⟩
        · obtain ⟨hsz, hcolz⟩ := hBc_sink z hz hs
          exact ⟨(isSink_induce_reflTransGen_iff c.1 z).mp hsz, hcolz⟩
        · have hdeg_eq : (T.induce Sc).outDegree z = T.outDegree z.1 := by
            rw [Digraph.outDegree_def, Digraph.outDegree_def,
              outNeighborSet_ncard_induce_reflTransGen]
          rw [← hdeg_eq]
          exact hBc_deg z hz
      choose Bc hrc γ hBc_arb hBc_sink hBc_deg using hchild
      have hdeg_pos : 1 ≤ Fintype.card {x : V // T.Adj r x} := by
        rw [Digraph.isSink_iff] at hsr; push Not at hsr
        obtain ⟨y, hry⟩ := hsr; exact Fintype.card_pos_iff.mpr ⟨⟨y, hry⟩⟩
      obtain ⟨c₀, hc₀_card⟩ := exists_color_ceil_le hC hdeg_pos γ
      let Cset : Set V := {x : V | ∃ hrx : T.Adj r x, γ ⟨x, hrx⟩ = c₀}
      have hCset_sub : Cset ⊆ T.outNeighborSet r := fun _ ⟨hrx, _⟩ ↦ hrx
      have hCset_ncard : ⌈(T.outDegree r : ℝ) / (C : ℝ)⌉₊ ≤ Cset.ncard := by
        have hout_eq : Fintype.card {x : V // T.Adj r x} = T.outDegree r := by
          rw [Digraph.outDegree_def]
          have himg : T.outNeighborSet r =
              Subtype.val '' (Set.univ : Set {x : V // T.Adj r x}) := by
            ext y; simp [Digraph.mem_outNeighborSet_iff]
          rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
            Nat.card_eq_fintype_card]
        have hnc_eq : Cset.ncard =
            (Finset.univ.filter fun x : {x : V // T.Adj r x} ↦ γ x = c₀).card := by
          have himg : Cset =
              Subtype.val '' (↑(Finset.univ.filter fun x : {x : V // T.Adj r x} ↦ γ x = c₀) :
                Set {x : V // T.Adj r x}) := by
            ext y; simp [Cset]
          rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
        rw [← hout_eq, hnc_eq]
        exact hc₀_card
      let B : ∀ c : Cset, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph :=
        fun c ↦ Bc ⟨c.1, hCset_sub c.2⟩
      let hroot : ∀ c : Cset, ⟨c.1, .refl⟩ ∈ (B c).verts :=
        fun c ↦ hrc ⟨c.1, hCset_sub c.2⟩
      let G : T.Subgraph :=
        { verts := {r} ∪ ⋃ c : Cset, Subtype.val '' (B c).verts
          Adj := fun x y ↦ (x = r ∧ y ∈ Cset) ∨
            ∃ (c : Cset) (hx : ReflTransGen T.Adj c.1 x) (hy : ReflTransGen T.Adj c.1 y),
              (B c).Adj ⟨x, hx⟩ ⟨y, hy⟩
          adj_sub := by
            rintro x y (⟨rfl, hy⟩ | ⟨c, _, _, hadj⟩)
            · exact hCset_sub hy
            · exact Digraph.induce_adj.mp ((B c).adj_sub hadj)
          head_vert := by
            rintro x y (⟨rfl, _⟩ | ⟨c, hx, _, hadj⟩)
            · exact Or.inl (Set.mem_singleton x)
            · exact .inr (Set.mem_iUnion.mpr ⟨c, ⟨x, hx⟩, (B c).head_vert hadj, rfl⟩)
          tail_vert := by
            rintro x y (⟨_, hy⟩ | ⟨c, _, hy, hadj⟩)
            · exact .inr (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨y, .refl⟩, hroot ⟨y, hy⟩, rfl⟩)
            · exact .inr (Set.mem_iUnion.mpr ⟨c, ⟨y, hy⟩, (B c).tail_vert hadj, rfl⟩) }
      have hrG : r ∈ G.verts := Or.inl (Set.mem_singleton r)
      have hG_arb : IsOutArborescence G.coe ⟨r, hrG⟩ := by
        apply hT.of_subgraph_reflTransGen hrG
        rintro ⟨v, hv_r | hv⟩
        · have hvr : v = r := Set.mem_singleton_iff.mp hv_r
          subst hvr; exact .refl
        · obtain ⟨c, ⟨x, hx⟩, hxb, rfl⟩ := Set.mem_iUnion.mp hv
          have hcG : c.1 ∈ G.verts :=
            .inr (Set.mem_iUnion.mpr ⟨c, ⟨c.1, .refl⟩, hroot c, rfl⟩)
          have hrc_G : G.coe.Adj ⟨r, hrG⟩ ⟨c.1, hcG⟩ := .inl ⟨rfl, c.2⟩
          have hcx_coe : ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hroot c⟩ ⟨⟨x, hx⟩, hxb⟩ :=
            (hBc_arb ⟨c.1, hCset_sub c.2⟩).reflTransGen _
          have hlift : ∀ z : (B c).verts,
              ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hroot c⟩ z →
                ReflTransGen G.coe.Adj ⟨c.1, hcG⟩
                  ⟨z.1.1, .inr (Set.mem_iUnion.mpr ⟨c, z.1, z.2, rfl⟩)⟩ := by
            intro z hz; induction hz with
            | refl => exact .refl
            | @tail a b _ hab ihz => exact ihz.tail (.inr ⟨c, a.1.2, b.1.2, hab⟩)
          exact (ReflTransGen.single hrc_G).trans (hlift ⟨⟨x, hx⟩, hxb⟩ hcx_coe)
      have hroot_out : Subtype.val '' (G.coe.outNeighborSet ⟨r, hrG⟩) = Cset := by
        ext y
        simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
          Digraph.Subgraph.coe_adj]
        constructor
        · rintro ⟨_, _, ⟨_, hyC⟩ | ⟨c, hr_c, _, _⟩, rfl⟩
          · exact hyC
          · exact (root_notMem_reflTransGen_child hT (hCset_sub c.2) hr_c).elim
        · intro hyC
          exact ⟨y, .inr (Set.mem_iUnion.mpr ⟨⟨y, hyC⟩, ⟨y, .refl⟩, hroot ⟨y, hyC⟩, rfl⟩),
            .inl ⟨rfl, hyC⟩, rfl⟩
      have hadj_child : ∀ (c : Cset) {x : V} (hx : ReflTransGen T.Adj c.1 x) (y : V),
          G.Adj x y ↔ ∃ hy : ReflTransGen T.Adj c.1 y, (B c).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro c x hx y
        constructor
        · rintro (⟨rfl, _⟩ | ⟨c', hx', hy', hadj⟩)
          · exact (root_notMem_reflTransGen_child hT (hCset_sub c.2) hx).elim
          · have heqc : c' = c := by
              by_contra hne
              have hne_val : c'.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h)
              exact Set.disjoint_left.mp
                (disjoint_reflTransGen_of_children hT (hCset_sub c'.2) (hCset_sub c.2) hne_val)
                hx' hx
            subst heqc
            exact ⟨hy', hadj⟩
        · rintro ⟨hy, hadj⟩
          exact .inr ⟨c, hx, hy, hadj⟩
      have hCset_pos : 1 ≤ Cset.ncard := by
        have hpos_r : 1 ≤ T.outDegree r := by
          rw [Digraph.isSink_iff] at hsr; push Not at hsr
          obtain ⟨y, hry⟩ := hsr
          rw [Digraph.outDegree_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hry⟩
        have hceil_pos : 1 ≤ ⌈(T.outDegree r : ℝ) / (C : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        exact hceil_pos.trans hCset_ncard
      have hr_nsinkG : ¬ G.coe.IsSink ⟨r, hrG⟩ := by
        intro hsrG
        have hemp : G.coe.outNeighborSet ⟨r, hrG⟩ = ∅ := by
          ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
          exact fun hy ↦ hsrG y hy
        rw [hemp, Set.image_empty] at hroot_out
        rw [← hroot_out, Set.ncard_empty] at hCset_pos; omega
      refine ⟨G, hrG, c₀, hG_arb, ?_, ?_⟩
      · intro x hx hsx
        rcases hx with hx_r | hv
        · have hx_eq : x = r := Set.mem_singleton_iff.mp hx_r
          subst hx_eq
          exact (hr_nsinkG hsx).elim
        · obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
          have hsB : (B c).coe.IsSink ⟨z, hz⟩ := fun w hw ↦
            hsx ⟨w.1.1, .inr (Set.mem_iUnion.mpr ⟨c, w.1, w.2, rfl⟩)⟩
              ((hadj_child c z.2 w.1.1).mpr ⟨w.1.2, hw⟩)
          obtain ⟨hsz, hcolz⟩ := hBc_sink ⟨c.1, hCset_sub c.2⟩ z hz hsB
          obtain ⟨_, hγ_eq⟩ := c.2
          exact ⟨hsz, hcolz.trans hγ_eq⟩
      · intro x hx
        rcases hx with hx_r | hv
        · have hx_eq : x = r := Set.mem_singleton_iff.mp hx_r
          subst hx_eq
          have hsub_eq : (⟨x, .inl hx_r⟩ : G.verts) = ⟨x, hrG⟩ := rfl
          rw [hsub_eq]
          have hdeg_r : (G.coe.outNeighborSet ⟨x, hrG⟩).ncard = Cset.ncard := by
            have hnc1 : (Subtype.val '' (G.coe.outNeighborSet ⟨x, hrG⟩)).ncard =
                (G.coe.outNeighborSet ⟨x, hrG⟩).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
            rw [← hnc1, hroot_out]
          rw [hdeg_r]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hCset_ncard)
        · obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
          have himg_child : Subtype.val '' (G.coe.outNeighborSet
              ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩) =
              Subtype.val '' (Subtype.val '' ((B c).coe.outNeighborSet ⟨z, hz⟩)) := by
            ext y
            simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
              Digraph.Subgraph.coe_adj]
            constructor
            · rintro ⟨y', _, hxy, heq⟩
              subst heq
              obtain ⟨hy, hadj⟩ := (hadj_child c z.2 y').mp hxy
              exact ⟨y', hy, ⟨y', hy, (B c).tail_vert hadj, hadj, rfl⟩, rfl⟩
            · rintro ⟨a', _, ⟨y', hy', hyb, hadj, heq1⟩, rfl⟩
              have hy_eq : y' = a' := congrArg Subtype.val heq1
              subst hy_eq
              exact ⟨y', .inr (Set.mem_iUnion.mpr ⟨c, ⟨y', hy'⟩, hyb, rfl⟩),
                (hadj_child c z.2 y').mpr ⟨hy', hadj⟩, rfl⟩
          have hdeg_z :
              (G.coe.outNeighborSet ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩).ncard =
              ((B c).coe.outNeighborSet ⟨z, hz⟩).ncard := by
            have hnc1 : (Subtype.val '' (G.coe.outNeighborSet
                ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩)).ncard =
                (G.coe.outNeighborSet
                  ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
            rw [← hnc1, himg_child, Set.ncard_image_of_injective _ Subtype.val_injective,
              Set.ncard_image_of_injective _ Subtype.val_injective]
          rw [hdeg_z]
          exact hBc_deg ⟨c.1, hCset_sub c.2⟩ z hz

/-- **Corollary 2.9** (`\label{cor: colored trees}`, `main.tex` L234–L236): Every finite
`(k, d)`-broom `T` rooted at `v` whose leaves are colored with `C ≥ 1` colors contains a
`(k, ⌈d / C⌉)`-broom rooted at `v` whose leaves form a monochromatic subset of the leaves of `T`. -/
theorem exists_monochromatic_broom_subgraph {V : Type*} [Finite V] {T : Digraph V} {v : V}
    {k d C : ℕ} (hB : IsBroom T v k d) (hC : 1 ≤ C) (col : V → Fin C) :
    ∃ (G : T.Subgraph) (hv : v ∈ G.verts) (c₀ : Fin C),
      IsBroom G.coe ⟨v, hv⟩ k ⌈(d : ℝ) / (C : ℝ)⌉₊ ∧
      ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x ∧ col x = c₀ := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let m : ℕ := ⌈(d : ℝ) / (C : ℝ)⌉₊
  rw [isBroom_iff] at hB
  obtain ⟨hd, hT, hcases⟩ := hB
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨G₀, hv₀, c₀, hG₀_arb, hG₀_sink, hG₀_deg⟩ :=
    exists_monochromatic_outArborescence_subgraph hC hT col
  have hG₀_deg_ceil : ∀ z : G₀.verts,
      ⌈(T.outDegree z.1 : ℝ) / (C : ℝ)⌉₊ ≤ (G₀.coe.outNeighborSet z).ncard :=
    fun z ↦ Nat.ceil_le.mpr (hG₀_deg z.1 z.2)
  rcases hcases with ⟨ℓ, hℓ1, hℓk, hBal⟩ | ⟨hrdeg, hsub⟩
  · rw [isBalancedOutArborescence_iff] at hBal
    obtain ⟨_, hsink_T, hdeg_T⟩ := hBal
    have hG₀_sink_depth : ∀ z : G₀.verts, G₀.coe.IsSink z →
        arborDepth G₀.coe ⟨v, hv₀⟩ z = ℓ := by
      intro z hsz
      rw [arborDepth_subgraph_eq hT hG₀_arb z]
      exact hsink_T z.1 (hG₀_sink z.1 z.2 hsz).1
    have hG₀_deg_m : ∀ z : G₀.verts, ¬ G₀.coe.IsSink z → m ≤ G₀.coe.outDegree z := by
      intro z hnsz
      have hnsT : ¬ T.IsSink z.1 := fun hsT ↦ hnsz fun y hzy ↦ hsT y.1 (G₀.adj_sub hzy)
      have hTd : T.outDegree z.1 = d := by rw [Digraph.outDegree_def, hdeg_T z.1 hnsT]
      rw [Digraph.outDegree_def]
      simpa [m, hTd] using hG₀_deg_ceil z
    obtain ⟨G₁, hv₁, hG₁_bal, hG₁_sink⟩ :=
      exists_balancedOutArborescence_subgraph_of_ge hm_pos hG₀_arb hG₀_sink_depth hG₀_deg_m
    let B : T.Subgraph :=
      { verts := {x : V | ∃ hx₀ : x ∈ G₀.verts, ⟨x, hx₀⟩ ∈ G₁.verts}
        Adj := fun x y ↦ ∃ (hx₀ : x ∈ G₀.verts) (hy₀ : y ∈ G₀.verts),
          G₁.Adj ⟨x, hx₀⟩ ⟨y, hy₀⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ G₀.adj_sub (G₁.adj_sub h)
        head_vert := fun ⟨hx₀, _, h⟩ ↦ ⟨hx₀, G₁.head_vert h⟩
        tail_vert := fun ⟨_, hy₀, h⟩ ↦ ⟨hy₀, G₁.tail_vert h⟩ }
    have hvB : v ∈ B.verts := ⟨hv₀, hv₁⟩
    let isoB : B.coe.Iso G₁.coe :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨⟨z.1, z.2.choose⟩, z.2.choose_spec⟩
            invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
            left_inv := fun z ↦ by ext; rfl
            right_inv := fun w ↦ by ext; rfl }
        map_rel_iff' := by
          intro a b
          exact ⟨fun h ↦ ⟨a.2.choose, b.2.choose, h⟩,
            fun h ↦ by rcases h with ⟨_, _, h⟩; exact h⟩ }
    have hroot_isoB : isoB ⟨v, hvB⟩ = ⟨⟨v, hv₀⟩, hv₁⟩ := by ext; rfl
    have hB_bal : IsBalancedOutArborescence B.coe ⟨v, hvB⟩ ℓ m := by
      apply IsBalancedOutArborescence.of_iso isoB
      rwa [hroot_isoB]
    refine ⟨B, hvB, c₀, ?_, fun x hx hsx ↦ ?_⟩
    · rw [isBroom_iff]
      exact ⟨hm_pos, (isBalancedOutArborescence_iff.mp hB_bal).1, .inl ⟨ℓ, hℓ1, hℓk, hB_bal⟩⟩
    · have hsG₁ : G₁.coe.IsSink ⟨⟨x, hx.choose⟩, hx.choose_spec⟩ := fun w hw ↦
        hsx (isoB.symm w) ⟨hx.choose, w.1.2, hw⟩
      exact hG₀_sink x hx.choose (hG₁_sink ⟨x, hx.choose⟩ hx.choose_spec hsG₁)
  · have hv_deg_G₀ : m ≤ (G₀.coe.outNeighborSet ⟨v, hv₀⟩).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      have hTv : T.outDegree v = d := by rw [Digraph.outDegree_def, hrdeg]
      simpa [m, hTv] using hG₀_deg_ceil ⟨v, hv₀⟩
    obtain ⟨C_fin, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hv_deg_G₀
    let C' : Set G₀.verts := ↑C_fin
    have hC' : C' ⊆ G₀.coe.outNeighborSet ⟨v, hv₀⟩ := fun x hx ↦ Set.mem_toFinset.mp (hC_sub hx)
    have hC'_ncard : C'.ncard = m := by rw [Set.ncard_coe_finset, hC_card]
    have hex_u : ∀ c : C',
        ∃ (uc : G₀.verts) (_ : ReflTransGen G₀.coe.Adj c.1 uc)
          (Gu : (G₀.coe.induce {w : G₀.verts | ReflTransGen G₀.coe.Adj uc w}).Subgraph)
          (hru : ⟨uc, .refl⟩ ∈ Gu.verts),
          IsBalancedOutArborescence Gu.coe ⟨⟨uc, .refl⟩, hru⟩ k m ∧
          ∀ z : {w : G₀.verts | ReflTransGen G₀.coe.Adj uc w}, ∀ hz : z ∈ Gu.verts,
            Gu.coe.IsSink ⟨z, hz⟩ → G₀.coe.IsSink z.1 := by
      intro c
      have hvc_T : T.Adj v c.1.1 := G₀.adj_sub (hC' c.2)
      obtain ⟨u, hcu_T, hw1, hBal_u⟩ := hsub c.1.1 hvc_T
      have hc_reaches_u : ∀ (x : V) (hx₀ : x ∈ G₀.verts),
          ReflTransGen T.Adj c.1.1 x → ReflTransGen T.Adj x u →
          ∃ hu₀ : u ∈ G₀.verts, ReflTransGen G₀.coe.Adj ⟨x, hx₀⟩ ⟨u, hu₀⟩ := by
        intro x hx₀ hcx hxu
        obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hxu
        generalize hq_len : TauCeti.ArrowWalk.length q = n
        induction n generalizing x with
        | zero =>
          cases q with
          | nil => exact ⟨hx₀, .refl⟩
          | cons _ _ => nomatch hq_len
        | succ n ihn =>
          rcases ReflTransGen.cases_head hxu with rfl | ⟨x₁, hxx₁, hx₁u⟩
          · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
              hT.isRootedTree.isAcyclic x q
            omega
          · have hxtu : TransGen T.Adj x u := TransGen.head' hxx₁ hx₁u
            obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hw1 x hcx hxtu)
            have hx₁a : x₁ = a := Set.mem_singleton_iff.mp (ha ▸ hxx₁)
            subst a
            have hdeg1 : 1 ≤ (G₀.coe.outNeighborSet ⟨x, hx₀⟩).ncard := by
              have hTx_pos : 1 ≤ T.outDegree x := by
                rw [Digraph.outDegree_def, ha, Set.ncard_singleton]
              have hceil1 : 1 ≤ ⌈(T.outDegree x : ℝ) / (C : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
              exact hceil1.trans (hG₀_deg_ceil ⟨x, hx₀⟩)
            obtain ⟨y, hxy_G₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdeg1
            have hy_eq : y.1 = x₁ := Set.mem_singleton_iff.mp (ha ▸ G₀.adj_sub hxy_G₀)
            have hx₁_G₀ : x₁ ∈ G₀.verts := hy_eq ▸ y.2
            have hxx₁_G₀ : G₀.coe.Adj ⟨x, hx₀⟩ ⟨x₁, hx₁_G₀⟩ := by
              have hy_sub : y = ⟨x₁, hx₁_G₀⟩ := Subtype.ext hy_eq
              rwa [← hy_sub]
            obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hx₁u
            let q_comp : TauCeti.ArrowWalk T.AdjHom x u :=
              TauCeti.ArrowWalk.comp
                (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil x) ⟨hxx₁⟩) q₁
            have hq_eq : q = q_comp := hT.isOutForest.eq_of_arrowWalk q q_comp
            have hcomp_len : TauCeti.ArrowWalk.length q_comp = 1 + TauCeti.ArrowWalk.length q₁ := by
              rw [arrowWalk_length_comp]
              rfl
            rw [hq_eq, hcomp_len] at hq_len
            obtain ⟨hu₀, hx₁u_G₀⟩ := ihn x₁ hx₁_G₀ (hcx.tail hxx₁) hx₁u q₁ (by omega)
            exact ⟨hu₀, ReflTransGen.head hxx₁_G₀ hx₁u_G₀⟩
      obtain ⟨hu₀, hcu_G₀⟩ := hc_reaches_u c.1.1 c.1.2 .refl hcu_T
      let uc : G₀.verts := ⟨u, hu₀⟩
      let Tu_G₀ := G₀.coe.induce {w : G₀.verts | ReflTransGen G₀.coe.Adj uc w}
      have hTu_G₀_arb := hG₀_arb.induce_reflTransGen uc
      rw [isBalancedOutArborescence_iff] at hBal_u
      obtain ⟨hTu_T, hTu_sink_T, hTu_deg_T⟩ := hBal_u
      have hTu_G₀_sink : ∀ z : {w : G₀.verts | ReflTransGen G₀.coe.Adj uc w},
          Tu_G₀.IsSink z → arborDepth Tu_G₀ ⟨uc, .refl⟩ z = k := by
        intro z hsz
        have hsz_G₀ : G₀.coe.IsSink z.1 := (isSink_induce_reflTransGen_iff uc z).mp hsz
        have hsz_T : T.IsSink z.1.1 := (hG₀_sink z.1.1 z.1.2 hsz_G₀).1
        have huz_T : ReflTransGen T.Adj u z.1.1 := by
          have hstep : ∀ b : G₀.verts, ReflTransGen G₀.coe.Adj uc b → ReflTransGen T.Adj u b.1 := by
            intro b hub; induction hub with
            | refl => exact .refl
            | @tail a b' _ hab' ihb => exact ihb.tail (G₀.adj_sub hab')
          exact hstep z.1 z.2
        have hsz_Tu : (T.induce {v : V | ReflTransGen T.Adj u v}).IsSink ⟨z.1.1, huz_T⟩ :=
          (isSink_induce_reflTransGen_iff u ⟨z.1.1, huz_T⟩).mpr hsz_T
        have hd1 := arborDepth_induce_reflTransGen hG₀_arb uc z
        have hd2 := arborDepth_subgraph_eq hT hG₀_arb z.1
        have hd3 := arborDepth_subgraph_eq hT hG₀_arb uc
        have hd4 := arborDepth_induce_reflTransGen hT u ⟨z.1.1, huz_T⟩
        have hd5 := hTu_sink_T ⟨z.1.1, huz_T⟩ hsz_Tu
        dsimp only [Tu_G₀, uc] at hd1 hd2 hd3 hd4 hd5 ⊢
        omega
      have hTu_G₀_deg : ∀ z : {w : G₀.verts | ReflTransGen G₀.coe.Adj uc w},
          ¬ Tu_G₀.IsSink z → m ≤ Tu_G₀.outDegree z := by
        intro z hnsz
        have hnsz_G₀ : ¬ G₀.coe.IsSink z.1 :=
          fun hs ↦ hnsz ((isSink_induce_reflTransGen_iff uc z).mpr hs)
        have hnsz_T : ¬ T.IsSink z.1.1 :=
          fun hsT ↦ hnsz_G₀ fun y hzy ↦ hsT y.1 (G₀.adj_sub hzy)
        have huz_T : ReflTransGen T.Adj u z.1.1 := by
          have hstep : ∀ b : G₀.verts, ReflTransGen G₀.coe.Adj uc b → ReflTransGen T.Adj u b.1 := by
            intro b hub; induction hub with
            | refl => exact .refl
            | @tail a b' _ hab' ihb => exact ihb.tail (G₀.adj_sub hab')
          exact hstep z.1 z.2
        have hnsz_Tu : ¬ (T.induce {v : V | ReflTransGen T.Adj u v}).IsSink ⟨z.1.1, huz_T⟩ :=
          fun hs ↦ hnsz_T ((isSink_induce_reflTransGen_iff u ⟨z.1.1, huz_T⟩).mp hs)
        have hdeg_eq_d : T.outDegree z.1.1 = d := by
          rw [Digraph.outDegree_def, ← outNeighborSet_ncard_induce_reflTransGen u ⟨z.1.1, huz_T⟩]
          exact hTu_deg_T ⟨z.1.1, huz_T⟩ hnsz_Tu
        rw [Digraph.outDegree_def, outNeighborSet_ncard_induce_reflTransGen]
        simpa [m, hdeg_eq_d] using hG₀_deg_ceil z.1
      obtain ⟨Gu, hru, hGu_bal, hGu_sink⟩ :=
        exists_balancedOutArborescence_subgraph_of_ge hm_pos hTu_G₀_arb hTu_G₀_sink hTu_G₀_deg
      exact ⟨uc, hcu_G₀, Gu, hru, hGu_bal, fun z hz hs ↦
        (isSink_induce_reflTransGen_iff uc z).mp (hGu_sink z hz hs)⟩
    choose uc hcu_G₀ Gu hru hGu_bal hGu_sink using hex_u
    obtain ⟨G₁, hv₁, hG₁_broom, hG₁_sink⟩ :=
      exists_broom_by_stems hG₀_arb hm_pos hC' hC'_ncard uc hcu_G₀ Gu hru hGu_bal hGu_sink
    let B : T.Subgraph :=
      { verts := {x : V | ∃ hx₀ : x ∈ G₀.verts, ⟨x, hx₀⟩ ∈ G₁.verts}
        Adj := fun x y ↦ ∃ (hx₀ : x ∈ G₀.verts) (hy₀ : y ∈ G₀.verts),
          G₁.Adj ⟨x, hx₀⟩ ⟨y, hy₀⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ G₀.adj_sub (G₁.adj_sub h)
        head_vert := fun ⟨hx₀, _, h⟩ ↦ ⟨hx₀, G₁.head_vert h⟩
        tail_vert := fun ⟨_, hy₀, h⟩ ↦ ⟨hy₀, G₁.tail_vert h⟩ }
    have hvB : v ∈ B.verts := ⟨hv₀, hv₁⟩
    let isoB : B.coe.Iso G₁.coe :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨⟨z.1, z.2.choose⟩, z.2.choose_spec⟩
            invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
            left_inv := fun z ↦ by ext; rfl
            right_inv := fun w ↦ by ext; rfl }
        map_rel_iff' := by
          intro a b
          exact ⟨fun h ↦ ⟨a.2.choose, b.2.choose, h⟩,
            fun h ↦ by rcases h with ⟨_, _, h⟩; exact h⟩ }
    have hroot_isoB : isoB ⟨v, hvB⟩ = ⟨⟨v, hv₀⟩, hv₁⟩ := by ext; rfl
    refine ⟨B, hvB, c₀, ?_, fun x hx hsx ↦ ?_⟩
    · apply IsBroom.of_iso isoB
      dsimp only [m] at hG₁_broom
      rwa [hroot_isoB]
    · have hsG₁ : G₁.coe.IsSink ⟨⟨x, hx.choose⟩, hx.choose_spec⟩ := fun w hw ↦
        hsx (isoB.symm w) ⟨hx.choose, w.1.2, hw⟩
      exact hG₀_sink x hx.choose (hG₁_sink ⟨x, hx.choose⟩ hx.choose_spec hsG₁)

private lemma nat_ceil_div_ceil_div (d A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ⌈(⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) / (B : ℝ)⌉₊ = ⌈(d : ℝ) / ((A * B : ℕ) : ℝ)⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    let m := ⌈(d : ℝ) / ((A * B : ℕ) : ℝ)⌉₊
    have hm : (d : ℝ) / ((A * B : ℕ) : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := by positivity
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have hd_le : (d : ℝ) ≤ (A : ℝ) * ((B : ℝ) * (m : ℝ)) := by
      have h1 : (d : ℝ) ≤ (m : ℝ) * ((A * B : ℕ) : ℝ) := (div_le_iff₀ hAB_pos).mp hm
      push_cast at h1; linarith
    have hceil1 : ⌈(d : ℝ) / (A : ℝ)⌉₊ ≤ B * m := by
      rw [Nat.ceil_le, div_le_iff₀ hA_pos]
      push_cast; linarith
    rw [div_le_iff₀ hB_pos]
    have hcast : (⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) ≤ ((B * m : ℕ) : ℝ) := by exact_mod_cast hceil1
    push_cast at hcast; linarith
  · rw [Nat.ceil_le]
    let m := ⌈(⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) / (B : ℝ)⌉₊
    have hm : (⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) / (B : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have hAB_pos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := by positivity
    have h1 : (d : ℝ) / (A : ℝ) ≤ (⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(d : ℝ) / (A : ℝ)⌉₊ : ℝ) ≤ (m : ℝ) * (B : ℝ) := (div_le_iff₀ hB_pos).mp hm
    rw [div_le_iff₀ hAB_pos]
    have h3 : (d : ℝ) ≤ (A : ℝ) * ((m : ℝ) * (B : ℝ)) := by
      have := (div_le_iff₀ hA_pos).mp (h1.trans h2); linarith
    push_cast; linarith

private lemma choose_two_add : ∀ t : ℕ, t * (t - 1) / 2 + t = (t + 1) * t / 2
  | 0 => rfl
  | t + 1 => by
    simp only [Nat.add_sub_cancel]
    have hmul : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

private lemma arrowWalk_split {U : Type*} {Q : U → U → Type*} :
    ∀ {s : ℕ} {x y : U} (p : TauCeti.ArrowWalk Q x y) {ℓ : ℕ},
      TauCeti.ArrowWalk.length p = ℓ + s →
      ∃ (z : U) (p₁ : TauCeti.ArrowWalk Q x z) (p₂ : TauCeti.ArrowWalk Q z y),
        TauCeti.ArrowWalk.length p₁ = ℓ ∧ TauCeti.ArrowWalk.length p₂ = s
  | 0, x, y, p, ℓ, hlen => ⟨y, p, TauCeti.ArrowWalk.nil y, by simpa using hlen, rfl⟩
  | s + 1, x, y, p, ℓ, hlen => by
    cases p with
    | nil => nomatch hlen
    | @cons a _ p' e =>
      have hp'_len : TauCeti.ArrowWalk.length p' = ℓ + s := Nat.succ.inj hlen
      obtain ⟨z, p₁, p₂', h₁, h₂⟩ := arrowWalk_split p' hp'_len
      exact ⟨z, p₁, TauCeti.ArrowWalk.cons p₂' e, h₁, congrArg Nat.succ h₂⟩

-- In a finite `(k, d)`-broom `B` rooted at `r`, for any non-sink vertex `u` and any `t` with
-- `t ≤ k`, either every directed walk from `u` to a sink has the same length `ℓ` (`1 ≤ ℓ ≤ t`),
-- or every directed walk in `B` starting at `u` of length in `[1, t]` avoids `r` and all sinks.
private lemma broom_nonSink_walk_dichotomy {W : Type*} [Finite W] {B : Digraph W} {r u : W}
    {k d t : ℕ} (hB : IsBroom B r k d) (hns : ¬ B.IsSink u) (htk : t ≤ k) :
    (∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ t ∧
      (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
        1 ≤ TauCeti.ArrowWalk.length p → TauCeti.ArrowWalk.length p < ℓ →
          y ≠ r ∧ ¬ B.IsSink y) ∧
      (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
        TauCeti.ArrowWalk.length p = ℓ → B.IsSink y)) ∨
    (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
      1 ≤ TauCeti.ArrowWalk.length p → TauCeti.ArrowWalk.length p ≤ t →
        y ≠ r ∧ ¬ B.IsSink y) := by
  rw [isBroom_iff] at hB
  obtain ⟨_, hArb, hcases⟩ := hB
  have hy_ne_r : ∀ {y : W} (p : TauCeti.ArrowWalk B.AdjHom u y),
      1 ≤ TauCeti.ArrowWalk.length p → y ≠ r := by
    intro y p hp heq; subst heq
    cases p with
    | nil => simp at hp
    | cons _ e => exact hArb.isSource _ e.down
  let byUniformDist (L : ℕ) (hL_pos : 1 ≤ L)
      (hdist : ∀ (s : W) (p : TauCeti.ArrowWalk B.AdjHom u s),
        B.IsSink s → TauCeti.ArrowWalk.length p = L) :
      (∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ t ∧
        (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
          1 ≤ TauCeti.ArrowWalk.length p → TauCeti.ArrowWalk.length p < ℓ →
            y ≠ r ∧ ¬ B.IsSink y) ∧
        (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
          TauCeti.ArrowWalk.length p = ℓ → B.IsSink y)) ∨
      (∀ (y : W) (p : TauCeti.ArrowWalk B.AdjHom u y),
        1 ≤ TauCeti.ArrowWalk.length p → TauCeti.ArrowWalk.length p ≤ t →
          y ≠ r ∧ ¬ B.IsSink y) := by
    by_cases hLt : L ≤ t
    · refine .inl ⟨L, hL_pos, hLt, ?_, ?_⟩
      · intro y p hpos hlt
        exact ⟨hy_ne_r p hpos, fun hsy ↦ by have := hdist y p hsy; omega⟩
      · intro y p hlen
        by_contra hnsy
        obtain ⟨s, hss, hys⟩ := hArb.isOutForest.exists_isSink_reflTransGen y
        obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hys
        have hq_pos : 1 ≤ TauCeti.ArrowWalk.length q := by
          cases q with
          | nil => exact (hnsy hss).elim
          | cons _ _ => exact Nat.succ_pos _
        let pq := TauCeti.ArrowWalk.comp p q
        have hpq_len := arrowWalk_length_comp p q
        have htot := hdist s pq hss
        dsimp only [pq] at htot
        omega
    · refine .inr fun y p hpos hle ↦ ⟨hy_ne_r p hpos, fun hsy ↦ ?_⟩
      have := hdist y p hsy; omega
  obtain ⟨s₀, hss₀, hus₀⟩ := hArb.isOutForest.exists_isSink_reflTransGen u
  obtain ⟨p₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hus₀
  have hp₀_pos : 1 ≤ TauCeti.ArrowWalk.length p₀ := by
    cases p₀ with
    | nil => exact (hns hss₀).elim
    | cons _ _ => exact Nat.succ_pos _
  obtain ⟨pru⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hArb.reflTransGen u)
  rcases hcases with ⟨h, _, _, hBal⟩ | ⟨_, hsub⟩
  · rw [isBalancedOutArborescence_iff] at hBal
    obtain ⟨_, hsink_h, _⟩ := hBal
    have hlen_s₀ : arborDepth B r u + TauCeti.ArrowWalk.length p₀ = h := by
      have htot := arrowWalk_length_comp pru p₀
      rw [← hArb.arborDepth_eq_length (TauCeti.ArrowWalk.comp pru p₀),
        ← hArb.arborDepth_eq_length pru, hsink_h s₀ hss₀] at htot
      exact htot.symm
    refine byUniformDist (h - arborDepth B r u) (by omega) fun s p hss ↦ ?_
    have htot := arrowWalk_length_comp pru p
    rw [← hArb.arborDepth_eq_length (TauCeti.ArrowWalk.comp pru p),
      ← hArb.arborDepth_eq_length pru, hsink_h s hss] at htot
    omega
  · -- Helper: in Disjunct 2, every sink `s` reachable from a child `c` of `r` lies at depth
    -- `arborDepth B r u_c + k`!
    have hchild_sink_depth : ∀ (c : W) (hrc : B.Adj r c),
        ∃ Hc : ℕ, k + 1 ≤ Hc ∧ ∀ s : W, ReflTransGen B.Adj c s → B.IsSink s →
          arborDepth B r s = Hc := by
      intro c hrc
      obtain ⟨uc, hcuc, hw1, hBal_u⟩ := hsub c hrc
      rw [isBalancedOutArborescence_iff] at hBal_u
      obtain ⟨_, hsink_uc, _⟩ := hBal_u
      have hreach_uc : ∀ (x s : W), ReflTransGen B.Adj c x → ReflTransGen B.Adj x uc →
          ReflTransGen B.Adj x s → B.IsSink s → ReflTransGen B.Adj uc s := by
        intro x s hcx hxuc hxs hss
        obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hxuc
        generalize hq_len : TauCeti.ArrowWalk.length q = n
        induction n generalizing x with
        | zero =>
          cases q with
          | nil => exact hxs
          | cons _ _ => nomatch hq_len
        | succ n ihn =>
          rcases ReflTransGen.cases_head hxuc with rfl | ⟨x₁, hxx₁, hx₁uc⟩
          · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
              hArb.isRootedTree.isAcyclic x q
            omega
          · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hw1 x hcx (TransGen.head' hxx₁ hx₁uc))
            have hx₁a : x₁ = a := Set.mem_singleton_iff.mp (ha ▸ hxx₁)
            subst a
            rcases ReflTransGen.cases_head hxs with rfl | ⟨y, hxy, hys⟩
            · exact (hss x₁ hxx₁).elim
            · have hy_eq : y = x₁ := Set.mem_singleton_iff.mp (ha ▸ hxy)
              subst y
              obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hx₁uc
              let q_comp : TauCeti.ArrowWalk B.AdjHom x uc :=
                TauCeti.ArrowWalk.comp
                  (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil x) ⟨hxx₁⟩) q₁
              have hq_eq : q = q_comp := hArb.isOutForest.eq_of_arrowWalk q q_comp
              have hcomp_len :
                  TauCeti.ArrowWalk.length q_comp = 1 + TauCeti.ArrowWalk.length q₁ := by
                rw [arrowWalk_length_comp]; rfl
              rw [hq_eq, hcomp_len] at hq_len
              exact ihn x₁ (hcx.tail hxx₁) hx₁uc hys q₁ (by omega)
      have hdc : arborDepth B r c = 1 := by
        rw [hArb.arborDepth_of_adj hrc, arborDepth_self hArb.isRootedTree.isAcyclic r]
      have hduc_ge : 1 ≤ arborDepth B r uc := by
        have h := arborDepth_induce_reflTransGen hArb c ⟨uc, hcuc⟩
        dsimp only at h
        omega
      refine ⟨arborDepth B r uc + k, by omega, fun s hcs hss ↦ ?_⟩
      have hucs : ReflTransGen B.Adj uc s := hreach_uc c s .refl hcuc hcs hss
      have hs_ind : (B.induce {v : W | ReflTransGen B.Adj uc v}).IsSink ⟨s, hucs⟩ :=
        (isSink_induce_reflTransGen_iff uc ⟨s, hucs⟩).mpr hss
      rw [arborDepth_induce_reflTransGen hArb uc ⟨s, hucs⟩, hsink_uc ⟨s, hucs⟩ hs_ind]
    rcases eq_or_ne u r with rfl | hne_ur
    · refine .inr fun y p hpos hle ↦ ⟨hy_ne_r p hpos, fun hsy ↦ ?_⟩
      have huy : ReflTransGen B.Adj u y := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
      rcases ReflTransGen.cases_head huy with rfl | ⟨c, huc, hcy⟩
      · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
          hArb.isRootedTree.isAcyclic u p
        omega
      · obtain ⟨Hc, hHc_ge, hHc_eq⟩ := hchild_sink_depth c huc
        have hdy : arborDepth B u y = TauCeti.ArrowWalk.length p := hArb.arborDepth_eq_length p
        have hds := hHc_eq y hcy hsy
        omega
    · rcases ReflTransGen.cases_head (hArb.reflTransGen u) with rfl | ⟨c, hrc, hcu⟩
      · exact (hne_ur rfl).elim
      · obtain ⟨Hc, _, hHc_eq⟩ := hchild_sink_depth c hrc
        have hlen_s₀ : arborDepth B r u + TauCeti.ArrowWalk.length p₀ = Hc := by
          have htot := arrowWalk_length_comp pru p₀
          rw [← hArb.arborDepth_eq_length (TauCeti.ArrowWalk.comp pru p₀),
            ← hArb.arborDepth_eq_length pru, hHc_eq s₀ (hcu.trans hus₀) hss₀] at htot
          exact htot.symm
        refine byUniformDist (Hc - arborDepth B r u) (by omega) fun s p hss ↦ ?_
        have hus : ReflTransGen B.Adj u s := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
        have htot := arrowWalk_length_comp pru p
        rw [← hArb.arborDepth_eq_length (TauCeti.ArrowWalk.comp pru p),
          ← hArb.arborDepth_eq_length pru, hHc_eq s (hcu.trans hus) hss] at htot
        omega

/-- **Lemma 2.10** (`\label{lem: get typed}`, `main.tex` L238–L245): For any `k, d ≥ 1`, any
`t ≤ k`, and any finite `(k, d)`-broom digraph `(D, R)`, there exists a subdigraph `D' : D.Subgraph`
containing `R` such that `(D'.coe, {x : D'.verts | x.1 ∈ R})` is a $t$-typed
`(k, ⌈d / 2^{t(t-1)/2}⌉)`-broom digraph. -/
theorem exists_typed_broomDigraph_subgraph {V : Type*} [Finite V] {D : Digraph V} {R : Set V}
    {k d t : ℕ} (htk : t ≤ k) (hBD : IsBroomDigraph D R k d) :
    ∃ D' : D.Subgraph, R ⊆ D'.verts ∧
      IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R} k
        ⌈(d : ℝ) / ((2 ^ (t * (t - 1) / 2) : ℕ) : ℝ)⌉₊ ∧
      IsTyped D'.coe {x : D'.verts | x.1 ∈ R} t := by
  induction t with
  | zero =>
    have hd_eq : ⌈(d : ℝ) / ((2 ^ (0 * (0 - 1) / 2) : ℕ) : ℝ)⌉₊ = d := by simp
    rw [hd_eq]
    let D' : D.Subgraph :=
      { verts := Set.univ
        Adj := D.Adj
        adj_sub := id
        head_vert := fun _ ↦ Set.mem_univ _
        tail_vert := fun _ ↦ Set.mem_univ _ }
    let φ : D.Iso D'.coe :=
      { toEquiv := (Equiv.Set.univ V).symm
        map_rel_iff' := Iff.rfl }
    have hset : φ '' R = {x : D'.verts | x.1 ∈ R} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
    refine ⟨D', fun _ _ ↦ Set.mem_univ _, ?_, isTyped_zero D'.coe _⟩
    rw [← hset]
    exact hBD.map_iso φ
  | succ t ih =>
    let _ : Fintype V := Fintype.ofFinite V
    classical
    obtain ⟨D₁, hR_D₁, hBD₁, hTyp₁⟩ := ih (by omega)
    let R₁ : Set D₁.verts := {x : D₁.verts | x.1 ∈ R}
    let d₁ : ℕ := ⌈(d : ℝ) / ((2 ^ (t * (t - 1) / 2) : ℕ) : ℝ)⌉₊
    rw [isTyped_iff] at hTyp₁
    choose τ₁ hτ₁ using hTyp₁
    rw [isBroomDigraph_iff] at hBD₁
    obtain ⟨hR₁_ne, T₁, _, _, hbroom₁, hdisj₁⟩ := hBD₁
    let C : ℕ := 2 ^ t
    have hC_pos : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
    have hcard_bool : Fintype.card (Fin t → Bool) = C := by simp [C]
    let eCol : (Fin t → Bool) ≃ Fin C :=
      (Fintype.equivFin (Fin t → Bool)).trans (finCongr hcard_bool)
    have hex_mono : ∀ r : R₁,
        ∃ (Gr : (T₁ r).coe.Subgraph) (hrG : ⟨r.1, (hbroom₁ r).choose⟩ ∈ Gr.verts)
          (c₀ : Fin C),
          IsBroom Gr.coe ⟨⟨r.1, (hbroom₁ r).choose⟩, hrG⟩ k ⌈(d₁ : ℝ) / (C : ℝ)⌉₊ ∧
          ∀ z : (T₁ r).verts, ∀ hz : z ∈ Gr.verts,
            Gr.coe.IsSink ⟨z, hz⟩ → (T₁ r).coe.IsSink z ∧ eCol (τ₁ z.1) = c₀ := by
      intro r
      obtain ⟨Gr, hrG, c₀, hGr_b, hGr_s⟩ :=
        exists_monochromatic_broom_subgraph (hbroom₁ r).choose_spec.1 hC_pos
          (fun z : (T₁ r).verts ↦ eCol (τ₁ z.1))
      exact ⟨Gr, hrG, c₀, hGr_b, hGr_s⟩
    choose G hrG col_r hG_broom hG_mono using hex_mono
    let γ : R₁ → (Fin t → Bool) := fun r ↦ eCol.symm (col_r r)
    have hd₂_eq : ⌈(d₁ : ℝ) / (C : ℝ)⌉₊ =
        ⌈(d : ℝ) / ((2 ^ ((t + 1) * t / 2) : ℕ) : ℝ)⌉₊ := by
      have hA : 1 ≤ 2 ^ (t * (t - 1) / 2) := Nat.one_le_pow _ _ (by omega)
      rw [nat_ceil_div_ceil_div d (2 ^ (t * (t - 1) / 2)) C hA hC_pos]
      have hpow : 2 ^ (t * (t - 1) / 2) * C = 2 ^ ((t + 1) * t / 2) := by
        dsimp only [C]
        rw [← pow_add, choose_two_add]
      rw [hpow]
    let d₂ : ℕ := ⌈(d₁ : ℝ) / (C : ℝ)⌉₊
    -- Assemble `D₂ : D₁.coe.Subgraph` together with its explicit broom family `T₂`!
    let D₂ : D₁.coe.Subgraph :=
      { verts := R₁ ∪ ⋃ r : R₁, Subtype.val '' (G r).verts
        Adj := fun u v ↦ ∃ (r : R₁) (hu : u ∈ (T₁ r).verts) (hv : v ∈ (T₁ r).verts),
          (G r).Adj ⟨u, hu⟩ ⟨v, hv⟩
        adj_sub := fun ⟨r, _, _, h⟩ ↦ (T₁ r).adj_sub ((G r).adj_sub h)
        head_vert := @fun u _ ⟨r, hu, _, h⟩ ↦
          .inr (Set.mem_iUnion.mpr ⟨r, ⟨u, hu⟩, (G r).head_vert h, rfl⟩)
        tail_vert := @fun _ v ⟨r, _, hv, h⟩ ↦
          .inr (Set.mem_iUnion.mpr ⟨r, ⟨v, hv⟩, (G r).tail_vert h, rfl⟩) }
    have hmem_D₂ : ∀ (r : R₁) (z : (T₁ r).verts), z ∈ (G r).verts → z.1 ∈ D₂.verts :=
      fun r z hz ↦ .inr (Set.mem_iUnion.mpr ⟨r, z, hz, rfl⟩)
    let R₂ : Set D₂.verts := {x : D₂.verts | x.1 ∈ R₁}
    obtain ⟨r₀, hr₀⟩ := hR₁_ne
    have hR₂_ne : R₂.Nonempty := ⟨⟨r₀, .inl hr₀⟩, hr₀⟩
    let T₂ : R₂ → D₂.coe.Subgraph := fun r ↦
      let rR : R₁ := ⟨r.1.1, r.2⟩
      { verts := {x : D₂.verts | ∃ hx : x.1 ∈ (T₁ rR).verts, ⟨x.1, hx⟩ ∈ (G rR).verts}
        Adj := fun x y ↦ ∃ (hx : x.1 ∈ (T₁ rR).verts) (hy : y.1 ∈ (T₁ rR).verts),
          (G rR).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
        adj_sub := fun ⟨hx, hy, h⟩ ↦ ⟨rR, hx, hy, h⟩
        head_vert := fun ⟨hx, _, h⟩ ↦ ⟨hx, (G rR).head_vert h⟩
        tail_vert := fun ⟨_, hy, h⟩ ↦ ⟨hy, (G rR).tail_vert h⟩ }
    have hT₂_adj : ∀ x y : D₂.verts, D₂.coe.Adj x y ↔
        ∃ r : R₂, ∃ hx : x ∈ (T₂ r).verts, ∃ hy : y ∈ (T₂ r).verts,
          (T₂ r).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun x y ↦
      ⟨fun ⟨r, hx, hy, h⟩ ↦ ⟨⟨⟨r.1, .inl r.2⟩, r.2⟩, ⟨hx, (G r).head_vert h⟩,
        ⟨hy, (G r).tail_vert h⟩, hx, hy, h⟩,
       fun ⟨r, _, _, hx, hy, h⟩ ↦ ⟨⟨r.1.1, r.2⟩, hx, hy, h⟩⟩
    have hT₂_cov : ∀ u : D₂.verts, ∃ r : R₂, u ∈ (T₂ r).verts := by
      rintro ⟨v, hvR | hvU⟩
      · exact ⟨⟨⟨v, .inl hvR⟩, hvR⟩, (hbroom₁ ⟨v, hvR⟩).choose, hrG ⟨v, hvR⟩⟩
      · obtain ⟨r, z, hz, rfl⟩ := Set.mem_iUnion.mp hvU
        exact ⟨⟨⟨r.1, .inl r.2⟩, r.2⟩, z.2, hz⟩
    have hT₂_root : ∀ r : R₂, r.1 ∈ (T₂ r).verts := fun r ↦
      ⟨(hbroom₁ ⟨r.1.1, r.2⟩).choose, hrG ⟨r.1.1, r.2⟩⟩
    have hT₂_broom : ∀ r : R₂, IsBroom (T₂ r).coe ⟨r.1, hT₂_root r⟩ k d₂ := by
      intro r
      let rR : R₁ := ⟨r.1.1, r.2⟩
      let ψ : (T₂ r).coe.Iso (G rR).coe :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨z.1.1, z.2.choose⟩, z.2.choose_spec⟩
              invFun := fun w ↦ ⟨⟨w.1.1, hmem_D₂ rR w.1 w.2⟩, w.1.2, w.2⟩
              left_inv := fun z ↦ by ext; rfl
              right_inv := fun w ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦ ⟨a.2.choose, b.2.choose, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
      have hroot_ψ : ψ ⟨r.1, hT₂_root r⟩ = ⟨⟨rR.1, (hbroom₁ rR).choose⟩, hrG rR⟩ := by ext; rfl
      apply IsBroom.of_iso ψ
      rw [hroot_ψ]
      exact hG_broom rR
    have hT₂_sink : ∀ r : R₂, ∀ x : D₂.verts, ∀ hx : x ∈ (T₂ r).verts,
        (T₂ r).coe.IsSink ⟨x, hx⟩ → x ∈ R₂ ∧ τ₁ x.1 = γ ⟨r.1.1, r.2⟩ := by
      intro r x hx hsx
      let rR : R₁ := ⟨r.1.1, r.2⟩
      have hsG : (G rR).coe.IsSink ⟨⟨x.1, hx.choose⟩, hx.choose_spec⟩ := fun w hw ↦
        hsx ⟨⟨w.1.1, hmem_D₂ rR w.1 w.2⟩, w.1.2, w.2⟩ ⟨hx.choose, w.1.2, hw⟩
      obtain ⟨hsT₁, hcol⟩ := hG_mono rR ⟨x.1, hx.choose⟩ hx.choose_spec hsG
      refine ⟨(hbroom₁ rR).choose_spec.2.1 x.1 hx.choose hsT₁, ?_⟩
      exact eCol.injective (by simpa [γ] using hcol)
    have hT₂_int : ∀ r : R₂, ∀ x : D₂.verts, ∀ hx : x ∈ (T₂ r).verts,
        x ≠ r.1 → ¬ (T₂ r).coe.IsSink ⟨x, hx⟩ → x ∉ R₂ := by
      intro r x hx hne hnsx hxR
      let rR : R₁ := ⟨r.1.1, r.2⟩
      have hne_val : x.1 ≠ rR.1 := fun h ↦ hne (Subtype.ext h)
      have hnsT₁ : ¬ (T₁ rR).coe.IsSink ⟨x.1, hx.choose⟩ := fun hsT₁ ↦
        hnsx fun y ⟨_, hyT₁, hxyG⟩ ↦ hsT₁ ⟨y.1, hyT₁⟩ ((G rR).adj_sub hxyG)
      exact (hbroom₁ rR).choose_spec.2.2 x.1 hx.choose hne_val hnsT₁ hxR
    have hT₂_disj : ∀ r₁ r₂ : R₂, r₁ ≠ r₂ → (T₂ r₁).verts ∩ (T₂ r₂).verts ⊆ R₂ := by
      intro r₁ r₂ hne x ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
      have hneR : (⟨r₁.1.1, r₁.2⟩ : R₁) ≠ ⟨r₂.1.1, r₂.2⟩ := fun h ↦ by
        have hv : r₁.1.1 = r₂.1.1 := congrArg (fun z : R₁ ↦ z.1) h
        exact hne (Subtype.ext (Subtype.ext hv))
      exact hdisj₁ _ _ hneR ⟨hx1, hx2⟩
    have hBD₂ : IsBroomDigraph D₂.coe R₂ k d₂ := by
      rw [isBroomDigraph_iff]
      refine ⟨hR₂_ne, T₂, ?_, hT₂_cov, fun r ↦ ⟨hT₂_root r, hT₂_broom r,
        fun x hx hs ↦ (hT₂_sink r x hx hs).1, hT₂_int r⟩, hT₂_disj⟩
      intro x y
      exact ⟨fun ⟨r, hx, hy, h⟩ ↦ ⟨⟨⟨r.1, .inl r.2⟩, r.2⟩, hx, hy, h⟩,
        fun ⟨r, hx, hy, h⟩ ↦ ⟨⟨r.1.1, r.2⟩, hx, hy, h⟩⟩
    -- Prove `D₂.coe` is `(t + 1)`-typed with respect to `R₂`!
    have hout_step_T₂ : ∀ (r : R₂) (z : (T₂ r).verts), ¬ (T₂ r).coe.IsSink z →
        ∀ w : D₂.verts, D₂.coe.Adj z.1 w →
          ∃ hw : w ∈ (T₂ r).verts, (T₂ r).coe.Adj z ⟨w, hw⟩ := by
      intro r z hnsz w hzw
      obtain ⟨r', hz', hw', hadj'⟩ := (hT₂_adj z.1 w).mp hzw
      have hnsz' : ¬ (T₂ r').coe.IsSink ⟨z.1, hz'⟩ := fun hs ↦ hs ⟨w, hw'⟩ hadj'
      have heqr : r' = r := by
        by_contra hne
        have hzR₂ : z.1 ∈ R₂ := hT₂_disj r' r hne ⟨hz', z.2⟩
        have hzr : z.1 = r.1 := by
          by_contra hne_zr; exact hT₂_int r z.1 z.2 hne_zr hnsz hzR₂
        have hzr' : z.1 = r'.1 := by
          by_contra hne_zr'; exact hT₂_int r' z.1 hz' hne_zr' hnsz' hzR₂
        exact hne (Subtype.ext (hzr'.symm.trans hzr))
      subst heqr
      exact ⟨hw', hadj'⟩
    have hwalk_stays_T₂ : ∀ (r : R₂) (u : (T₂ r).verts) (L : ℕ),
        (∀ (y : (T₂ r).verts) (q : TauCeti.ArrowWalk (T₂ r).coe.AdjHom u y),
          TauCeti.ArrowWalk.length q < L → ¬ (T₂ r).coe.IsSink y) →
        ∀ {y : D₂.verts} (p : TauCeti.ArrowWalk D₂.coe.AdjHom u.1 y),
          TauCeti.ArrowWalk.length p ≤ L →
          ∃ (hy : y ∈ (T₂ r).verts) (q : TauCeti.ArrowWalk (T₂ r).coe.AdjHom u ⟨y, hy⟩),
            TauCeti.ArrowWalk.length q = TauCeti.ArrowWalk.length p := by
      intro r u L hns_lt y p
      induction p with
      | nil => intro _; exact ⟨u.2, TauCeti.ArrowWalk.nil u, rfl⟩
      | @cons a b p' e ihp =>
        intro hle
        have hc : TauCeti.ArrowWalk.length p' + 1 ≤ L := hle
        obtain ⟨ha, q', hq'_len⟩ := ihp (by omega)
        have hnsa : ¬ (T₂ r).coe.IsSink ⟨a, ha⟩ := hns_lt ⟨a, ha⟩ q' (by omega)
        obtain ⟨hb, hadj⟩ := hout_step_T₂ r ⟨a, ha⟩ hnsa b e.down
        exact ⟨hb, TauCeti.ArrowWalk.cons q' ⟨hadj⟩, congrArg Nat.succ hq'_len⟩
    have hτ₁_D₂ : ∀ u : D₂.verts, HasType D₂.coe R₂ t u (τ₁ u.1) :=
      fun u ↦ (hτ₁ u.1).of_subgraph D₂ u.2
    have hex_bit : ∀ (u : D₂.verts) (j : Fin (t + 1)),
        ∃ b : Bool, ∀ (y : D₂.verts) (p : TauCeti.ArrowWalk D₂.coe.AdjHom u y),
          TauCeti.ArrowWalk.length p = j.1 + 1 → (y ∈ R₂ ↔ b = true) := by
      intro u j
      by_cases hj : j.1 < t
      · refine ⟨τ₁ u.1 ⟨j.1, hj⟩, fun y p hp ↦ ?_⟩
        exact (hasType_iff.mp (hτ₁_D₂ u)) ⟨j.1, hj⟩ y p hp
      · have hj_eq : j.1 = t := by omega
        -- Choose `r : R₂` so that `u ∈ (T₂ r).verts` and `¬ (T₂ r).coe.IsSink ⟨u, hu⟩`!
        have hex_ru : ∃ (r : R₂) (hu : u ∈ (T₂ r).verts), ¬ (T₂ r).coe.IsSink ⟨u, hu⟩ := by
          by_cases huR : u ∈ R₂
          · refine ⟨⟨u, huR⟩, hT₂_root ⟨u, huR⟩, (hT₂_broom ⟨u, huR⟩).not_isSink_root⟩
          · obtain ⟨r, hu⟩ := hT₂_cov u
            refine ⟨r, hu, fun hs ↦ huR (hT₂_sink r u hu hs).1⟩
        obtain ⟨r, hu, hnsu⟩ := hex_ru
        rcases broom_nonSink_walk_dichotomy (hT₂_broom r) hnsu htk with
          ⟨ℓ, hℓ1, hℓ_le, hlt_ℓ, heq_ℓ⟩ | havoid
        · have hns_lt : ∀ (y : (T₂ r).verts) (q : TauCeti.ArrowWalk (T₂ r).coe.AdjHom ⟨u, hu⟩ y),
              TauCeti.ArrowWalk.length q < ℓ → ¬ (T₂ r).coe.IsSink y := by
            intro y q hlt
            cases q with
            | nil => exact hnsu
            | cons q' e =>
              exact (hlt_ℓ y (TauCeti.ArrowWalk.cons q' e) (Nat.succ_pos _) hlt).2
          rcases eq_or_lt_of_le hℓ_le with hℓ_eq | hℓ_lt
          · refine ⟨true, fun y p hp ↦ ?_⟩
            simp only [iff_true]
            have hp_len : TauCeti.ArrowWalk.length p = ℓ := by omega
            obtain ⟨hy, q, hq_len⟩ := hwalk_stays_T₂ r ⟨u, hu⟩ ℓ hns_lt p (by omega)
            exact (hT₂_sink r y hy (heq_ℓ ⟨y, hy⟩ q (hq_len.trans hp_len))).1
          · let s : ℕ := (t + 1) - ℓ
            have hs1 : 1 ≤ s := by omega
            have hst : s ≤ t := by omega
            let idx : Fin t := ⟨s - 1, by omega⟩
            refine ⟨γ ⟨r.1.1, r.2⟩ idx, fun y p hp ↦ ?_⟩
            obtain ⟨z, p₁, p₂, hp₁, hp₂⟩ := arrowWalk_split p (ℓ := ℓ) (s := s) (by omega)
            obtain ⟨hz, q₁, hq₁_len⟩ := hwalk_stays_T₂ r ⟨u, hu⟩ ℓ hns_lt p₁ (by omega)
            have hsz : (T₂ r).coe.IsSink ⟨z, hz⟩ := heq_ℓ ⟨z, hz⟩ q₁ (hq₁_len.trans hp₁)
            have hcol_z : τ₁ z.1 = γ ⟨r.1.1, r.2⟩ := (hT₂_sink r z hz hsz).2
            have hstep2 := (hasType_iff.mp (hτ₁_D₂ z)) idx y p₂ (by dsimp [idx]; omega)
            rwa [hcol_z] at hstep2
        · refine ⟨false, fun y p hp ↦ ?_⟩
          simp only [Bool.false_eq_true, iff_false]
          have hns_lt : ∀ (w : (T₂ r).verts) (q : TauCeti.ArrowWalk (T₂ r).coe.AdjHom ⟨u, hu⟩ w),
              TauCeti.ArrowWalk.length q < t + 1 → ¬ (T₂ r).coe.IsSink w := by
            intro w q hlt
            cases q with
            | nil => exact hnsu
            | cons q' e =>
              exact (havoid w (TauCeti.ArrowWalk.cons q' e) (Nat.succ_pos _) (Nat.le_of_lt hlt)).2
          obtain ⟨hy, q, hq_len⟩ := hwalk_stays_T₂ r ⟨u, hu⟩ (t + 1) hns_lt p (by omega)
          have hq_t1 : TauCeti.ArrowWalk.length q = t + 1 := by omega
          obtain ⟨hne_r, hnsy⟩ := havoid ⟨y, hy⟩ q (by omega) (by omega)
          exact hT₂_int r y hy (fun h ↦ hne_r (Subtype.ext h)) hnsy
    have hTyp₂ : IsTyped D₂.coe R₂ (t + 1) := by
      rw [isTyped_iff]
      intro u
      refine ⟨fun j ↦ (hex_bit u j).choose, ?_⟩
      rw [hasType_iff]
      intro j y p hp
      exact (hex_bit u j).choose_spec y p hp
    -- Finally, compose `D₂ : D₁.coe.Subgraph` with `D₁ : D.Subgraph` into `D' : D.Subgraph`!
    let D' : D.Subgraph :=
      { verts := {x : V | ∃ hx₁ : x ∈ D₁.verts, ⟨x, hx₁⟩ ∈ D₂.verts}
        Adj := fun x y ↦ ∃ (hx₁ : x ∈ D₁.verts) (hy₁ : y ∈ D₁.verts),
          D₂.Adj ⟨x, hx₁⟩ ⟨y, hy₁⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ D₁.adj_sub (D₂.adj_sub h)
        head_vert := fun ⟨hx₁, _, h⟩ ↦ ⟨hx₁, D₂.head_vert h⟩
        tail_vert := fun ⟨_, hy₁, h⟩ ↦ ⟨hy₁, D₂.tail_vert h⟩ }
    have hR_D' : R ⊆ D'.verts := fun x hxR ↦ ⟨hR_D₁ hxR, .inl hxR⟩
    let φ : D₂.coe.Iso D'.coe :=
      { toEquiv :=
          { toFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
            invFun := fun z ↦ ⟨⟨z.1, z.2.choose⟩, z.2.choose_spec⟩
            left_inv := fun w ↦ by ext; rfl
            right_inv := fun z ↦ by ext; rfl }
        map_rel_iff' := by
          intro a b
          exact ⟨fun h ↦ by rcases h with ⟨_, _, h⟩; exact h,
            fun h ↦ ⟨a.1.2, b.1.2, h⟩⟩ }
    have hR_img : φ '' R₂ = {x : D'.verts | x.1 ∈ R} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, R₂, R₁]
      exact ⟨fun ⟨w, hwR, hwz⟩ ↦ hwz ▸ hwR,
        fun hzR ↦ ⟨⟨⟨z.1, z.2.choose⟩, z.2.choose_spec⟩, hzR, by ext; rfl⟩⟩
    refine ⟨D', hR_D', ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]
      rw [← hd₂_eq, ← hR_img]
      exact hBD₂.map_iso φ
    · rw [← hR_img]
      exact hTyp₂.map_iso φ

end MonochromaticAndTyped

end Papers.arxiv_2505_21367
