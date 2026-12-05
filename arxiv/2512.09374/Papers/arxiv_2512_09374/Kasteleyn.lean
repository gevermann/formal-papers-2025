module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.KasteleynSign
import Mathlib.Tactic.Ring

/-!
# Kasteleyn Orientations via Dual Spanning Forests

Constructs Kasteleyn orientations on simple genus-zero planar graphs via rooted spanning forests
of the dual graph (`DualSpanningForest`) and BFS shortest-path distances (`bfsDualSpanningForest`),
re-exporting Kasteleyn's Pfaffian matching theorem from `KasteleynSign`.

## Main definitions

* `Papers.arxiv_2512_09374.DualSpanningForest`: rooted spanning forest of the dual graph.
* `Papers.arxiv_2512_09374.kasteleynOriOfForest`: subtree-parity orientation flip construction.
* `Papers.arxiv_2512_09374.bfsDualSpanningForest`: explicit BFS dual spanning forest.

## Main results

* `Papers.arxiv_2512_09374.isKasteleynOrientation_of_dualSpanningForest`: correctness of the
  dual-spanning-forest Kasteleyn orientation whenever every component has even vertex count.
* `Papers.arxiv_2512_09374.exists_dualSpanningForest`: existence of a dual spanning forest.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm TauCeti

/-! ### 4. Dual Spanning Forest Construction of Kasteleyn Orientations -/

section DualForest

/-- A rooted spanning forest of the dual graph of `P`: every non-root face chooses an incident edge
leading to a strictly smaller-depth neighboring face, and each connected component has a unique
root face. -/
structure DualSpanningForest {m : ℕ} (P : SimplePlanarGraph m) where
  /-- Optional parent edge of each face toward its forest root. -/
  parentEdge : P.rot.Face → Option (Fin P.graph.edges.length)
  /-- Tree depth of each face in the dual spanning forest. -/
  depth : P.rot.Face → ℕ
  parent_spec : ∀ f e, parentEdge f = some e →
    ∃ d : Dart P.graph, d.1 = e ∧ (Quotient.mk _ d : P.rot.Face) = f ∧
      depth (Quotient.mk _ d.reverse) < depth f
  unique_root : ∀ f₁ f₂ : P.rot.Face, parentEdge f₁ = none → parentEdge f₂ = none →
    ∀ d₁ d₂ : Dart P.graph, (Quotient.mk _ d₁ : P.rot.Face) = f₁ →
      (Quotient.mk _ d₂ : P.rot.Face) = f₂ →
      RotationCertificate.SameComponent P.graph d₁.vertex d₂.vertex → f₁ = f₂

/-- Unique parent face of a non-root face `f` in a `DualSpanningForest`. -/
@[expose] noncomputable def DualSpanningForest.parentFace {m : ℕ} {P : SimplePlanarGraph m}
    (F : DualSpanningForest P) (f : P.rot.Face) : Option P.rot.Face :=
  match h : F.parentEdge f with
  | none => none
  | some e => some (Quotient.mk _ (Classical.choose (F.parent_spec f e h)).reverse)

theorem DualSpanningForest.parentFace_eq {m : ℕ} {P : SimplePlanarGraph m}
    (F : DualSpanningForest P) (f : P.rot.Face) :
    F.parentFace f =
      match h : F.parentEdge f with
      | none => none
      | some e => some (Quotient.mk _ (Classical.choose (F.parent_spec f e h)).reverse) := rfl

theorem DualSpanningForest.depth_parent_lt {m : ℕ} {P : SimplePlanarGraph m}
    (F : DualSpanningForest P) {f g : P.rot.Face} (h : F.parentFace f = some g) :
    F.depth g < F.depth f := by
  unfold DualSpanningForest.parentFace at h
  split at h
  · cases h
  · rename_i e he
    have hg := Option.some.inj h
    rw [← hg]
    exact (Classical.choose_spec (F.parent_spec f e he)).2.2

/-- Whether face `g` lies in the subtree rooted at face `f` in `F`. -/
@[expose] def DualSpanningForest.inSubtree {m : ℕ} {P : SimplePlanarGraph m}
    (F : DualSpanningForest P) (f g : P.rot.Face) : Prop :=
  Relation.ReflTransGen (fun a b => F.parentFace a = some b) g f

/-- Kasteleyn edge orientation constructed from a dual spanning forest `F`: starting from the base
orientation `fun _ => false`, flip each tree edge `parentEdge f` iff the subtree of `f` has an odd
number of faces whose base orientation parity is `false`. -/
@[expose] noncomputable def kasteleynOriOfForest {m : ℕ} (P : SimplePlanarGraph m)
    (F : DualSpanningForest P) : Fin P.graph.edges.length → Bool :=
  let _ := Classical.propDecidable
  let _ : Fintype P.rot.Face := Fintype.ofFinite P.rot.Face
  fun e =>
    if h : ∃ f : P.rot.Face, F.parentEdge f = some e then
      let f := Classical.choose h
      parityOn (Finset.univ.filter fun g : P.rot.Face => F.inSubtree f g)
        (fun g => !(faceOrientParity P.rot (fun _ => false) g))
    else false

theorem kasteleynOriOfForest_eq {m : ℕ} (P : SimplePlanarGraph m)
    (F : DualSpanningForest P) (e : Fin P.graph.edges.length) :
    kasteleynOriOfForest P F e =
      let _ := Classical.propDecidable
      let _ : Fintype P.rot.Face := Fintype.ofFinite P.rot.Face
      if h : ∃ f : P.rot.Face, F.parentEdge f = some e then
        let f := Classical.choose h
        parityOn (Finset.univ.filter fun g : P.rot.Face => F.inSubtree f g)
          (fun g => !(faceOrientParity P.rot (fun _ => false) g))
      else false := rfl

/-- **Soundness of the Dual Spanning Forest Construction**: if every connected component of `P` has
an even number of vertices (automatic whenever `P` admits a perfect matching), then
`kasteleynOriOfForest P F` is a valid Kasteleyn orientation on `P.rot`. -/
theorem isKasteleynOrientation_of_dualSpanningForest {m : ℕ} (P : SimplePlanarGraph m)
    (F : DualSpanningForest P)
    (heven : ∀ d : Dart P.graph, Even (P.graph.componentVertexSet d.vertex).card) :
    IsKasteleynOrientation P.rot (kasteleynOriOfForest P F) := by
  classical
  let : Fintype P.rot.Face := Fintype.ofFinite P.rot.Face
  have hG := P.endpoints_declared
  let ori₀ : Fin P.graph.edges.length → Bool := fun _ => false
  let flip : Fin P.graph.edges.length → Bool := kasteleynOriOfForest P F
  -- Each tree edge `e = parentEdge f` uniquely determines its deeper endpoint face `f`.
  have huniq_f : ∀ f₁ f₂ e, F.parentEdge f₁ = some e → F.parentEdge f₂ = some e → f₁ = f₂ := by
    intro f₁ f₂ e h1 h2
    obtain ⟨d₁, he₁, hf₁, hlt₁⟩ := F.parent_spec f₁ e h1
    obtain ⟨d₂, he₂, hf₂, hlt₂⟩ := F.parent_spec f₂ e h2
    have hcase : d₂ = d₁ ∨ d₂ = d₁.reverse := by
      rcases d₁ with ⟨i₁, b₁⟩; rcases d₂ with ⟨i₂, b₂⟩
      have hi : i₂ = i₁ := he₂.trans he₁.symm
      subst hi; cases b₁ <;> cases b₂ <;> simp [Dart.reverse]
    rcases hcase with rfl | rfl
    · exact hf₁.symm.trans hf₂
    · rw [hf₂] at hlt₁; rw [Dart.reverse_reverse, hf₁] at hlt₂; omega
  have hflip_tree : ∀ f e, F.parentEdge f = some e →
      flip e = ∑ g ∈ Finset.univ.filter (fun g : P.rot.Face => F.inSubtree f g),
        !(faceOrientParity P.rot ori₀ g) := by
    intro f e hfe
    dsimp only [flip, kasteleynOriOfForest]
    have hex : ∃ f', F.parentEdge f' = some e := ⟨f, hfe⟩
    rw [dite_eq_left hex, huniq_f (Classical.choose hex) f e (Classical.choose_spec hex) hfe,
      parityOn_eq_sum]
  have hflip_nontree : ∀ e, (∀ f, F.parentEdge f ≠ some e) → flip e = false := by
    intro e hne
    dsimp only [flip, kasteleynOriOfForest]
    exact dite_eq_right fun h => by obtain ⟨f, hf⟩ := h; exact hne f hf
  -- Express `faceOrientParity P.rot flip f` as `faceOrientParity P.rot ori₀ f + ∑_{d ∈ f} flip
  -- d.1`.
  have hpar_flip : ∀ f : P.rot.Face,
      faceOrientParity P.rot flip f =
      faceOrientParity P.rot ori₀ f +
        ∑ d ∈ Finset.univ.filter (fun d : Dart P.graph => (Quotient.mk _ d : P.rot.Face) = f),
          flip d.1 := by
    intro f
    simp only [faceOrientParity_eq, parityOn_eq_sum]
    refine Eq.trans ?_ (congrArg _ (Finset.sum_congr
      (@Finset.filter_congr_decidable _ Finset.univ
        (fun d : Dart P.graph => (Quotient.mk _ d : P.rot.Face) = f)
        (fun _ => Classical.propDecidable _) _) fun _ _ => rfl))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Bool.add_eq_xor]; dsimp only [dartFwd_eq, ori₀]
    cases flip d.1 <;> cases d.2 <;> rfl
  -- For any face `f`, the tree-darts on `f` are `{d_f}` (if `f` non-root) and `{d_c.reverse |
  -- parent c = f}`!
  have htree_sum : ∀ f : P.rot.Face,
      (∑ d ∈ Finset.univ.filter (fun d : Dart P.graph => (Quotient.mk _ d : P.rot.Face) = f),
        flip d.1) =
      (if F.parentEdge f ≠ none then
        ∑ g ∈ Finset.univ.filter (fun g : P.rot.Face => F.inSubtree f g),
          !(faceOrientParity P.rot ori₀ g)
      else 0) +
      ∑ c ∈ Finset.univ.filter (fun c : P.rot.Face => F.parentFace c = some f),
        ∑ g ∈ Finset.univ.filter (fun g : P.rot.Face => F.inSubtree c g),
          !(faceOrientParity P.rot ori₀ g) := by
    intro f
    -- Each face `h` with `parentEdge h = some e` has a chosen dart `d_h` with `d_h.1 = e`, `face
    -- d_h = h`, `face d_h.reverse = parent h`.
    let treeDarts := Finset.univ.filter fun d : Dart P.graph =>
      (Quotient.mk _ d : P.rot.Face) = f ∧ ∃ h : P.rot.Face, F.parentEdge h = some d.1
    have hfilt : (∑ d ∈ Finset.univ.filter (fun d : Dart P.graph =>
          (Quotient.mk _ d : P.rot.Face) = f), flip d.1) =
        ∑ d ∈ treeDarts, flip d.1 := by
      symm; refine Finset.sum_subset (fun d hd => by
        simp only [treeDarts, Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩) fun d hd hnot => ?_
      simp only [treeDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd hnot
      exact hflip_nontree d.1 fun h hh => hnot ⟨hd, h, hh⟩
    rw [hfilt]
    -- Partition `treeDarts` into `d_f` (if `f` non-root) and `{d_c.reverse | parentFace c = some
    -- f}`!
    let selfSet : Finset (Dart P.graph) :=
      treeDarts.filter fun d => F.parentEdge f = some d.1
    let childSet : Finset (Dart P.graph) :=
      treeDarts.filter fun d => F.parentEdge f ≠ some d.1
    have hsplit : (∑ d ∈ treeDarts, flip d.1) =
        (∑ d ∈ selfSet, flip d.1) + ∑ d ∈ childSet, flip d.1 :=
      (Finset.sum_filter_add_sum_filter_not treeDarts (fun d => F.parentEdge f = some d.1) _).symm
    rw [hsplit]
    congr 1
    · by_cases hroot : F.parentEdge f = none
      · simp only [hroot, ne_eq, not_true_eq_false, ↓reduceIte]
        have hemp : selfSet = ∅ := by
          ext d; simp [selfSet, hroot]
        rw [hemp, Finset.sum_empty]
      · simp only [ne_eq, hroot, not_false_eq_true, ↓reduceIte]
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hroot
        let df := Classical.choose (F.parent_spec f e he)
        have hdf := Classical.choose_spec (F.parent_spec f e he)
        have hdf1 : df.1 = e := hdf.1
        have hdf2 : (Quotient.mk _ df : P.rot.Face) = f := hdf.2.1
        have hdf3 : F.depth (Quotient.mk _ df.reverse) < F.depth f := hdf.2.2
        have hsing : selfSet = {df} := by
          ext d; simp only [selfSet, treeDarts, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_singleton, true_and, he, Option.some.injEq]
          constructor
          · rintro ⟨⟨hfd, _⟩, hed⟩
            have hcase : d = df ∨ d = df.reverse := by
              have hi : d.1 = df.1 := hed.symm.trans hdf1.symm
              rcases d with ⟨id, bd⟩; rcases df with ⟨if_, bf⟩
              dsimp only at hi; subst hi; cases bd <;> cases bf <;> simp [Dart.reverse]
            rcases hcase with rfl | rfl
            · rfl
            · rw [hfd] at hdf3; exact absurd hdf3 (lt_irrefl _)
          · rintro rfl; exact ⟨⟨hdf2, f, he.trans (congrArg some hdf1.symm)⟩, hdf1.symm⟩
        rw [hsing, Finset.sum_singleton, hflip_tree f df.1 (hdf1 ▸ he)]
    · -- Bijection between `childSet` and `{c | F.parentFace c = some f}`.
      refine Finset.sum_bij (fun d hd =>
          Classical.choose ((Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2)) ?_ ?_ ?_ ?_
      · intro d hd
        have htd := (Finset.mem_filter.mp hd).1
        have hne := (Finset.mem_filter.mp hd).2
        have hfd : (Quotient.mk _ d : P.rot.Face) = f := (Finset.mem_filter.mp htd).2.1
        let c := Classical.choose (Finset.mem_filter.mp htd).2.2
        have hc : F.parentEdge c = some d.1 := Classical.choose_spec (Finset.mem_filter.mp htd).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold DualSpanningForest.parentFace
        split
        · rename_i hnone; rw [hnone] at hc; cases hc
        · rename_i e' he'
          have hee : e' = d.1 := Option.some.inj (he'.symm.trans hc)
          let dc := Classical.choose (F.parent_spec c e' he')
          have hdc := Classical.choose_spec (F.parent_spec c e' he')
          have hdc1 : dc.1 = e' := hdc.1
          have hdc2 : (Quotient.mk _ dc : P.rot.Face) = c := hdc.2.1
          have hcase : d = dc ∨ d = dc.reverse := by
            have hi : d.1 = dc.1 := hee.symm.trans hdc1.symm
            rcases d with ⟨id, bd⟩; rcases dc with ⟨ic, bc⟩
            dsimp only at hi; subst hi; cases bd <;> cases bc <;> simp [Dart.reverse]
          rcases hcase with hEq | hEq
          · exfalso; apply hne
            have hcf : c = f := hdc2.symm.trans ((congrArg (Quotient.mk _) hEq.symm).trans hfd)
            rw [← hcf]; exact hc
          · congr 1
            exact (congrArg (Quotient.mk _) hEq.symm).trans hfd
      · intro d₁ hd₁ d₂ hd₂ heq
        have htd₁ := (Finset.mem_filter.mp hd₁).1
        have htd₂ := (Finset.mem_filter.mp hd₂).1
        let c₁ := Classical.choose (Finset.mem_filter.mp htd₁).2.2
        have hc₁ : F.parentEdge c₁ = some d₁.1 :=
          Classical.choose_spec (Finset.mem_filter.mp htd₁).2.2
        have hc₂ : F.parentEdge (Classical.choose (Finset.mem_filter.mp htd₂).2.2) = some d₂.1 :=
          Classical.choose_spec (Finset.mem_filter.mp htd₂).2.2
        change c₁ = Classical.choose (Finset.mem_filter.mp htd₂).2.2 at heq
        rw [← heq] at hc₂
        have he12 : d₁.1 = d₂.1 := Option.some.inj (hc₁.symm.trans hc₂)
        have hcase : d₁ = d₂ ∨ d₁ = d₂.reverse := by
          rcases d₁ with ⟨i₁, b₁⟩; rcases d₂ with ⟨i₂, b₂⟩
          dsimp only at he12; subst he12; cases b₁ <;> cases b₂ <;> simp [Dart.reverse]
        rcases hcase with rfl | rfl
        · rfl
        · exfalso
          have hf1 : (Quotient.mk _ d₂.reverse : P.rot.Face) = f := (Finset.mem_filter.mp htd₁).2.1
          have hf2 : (Quotient.mk _ d₂ : P.rot.Face) = f := (Finset.mem_filter.mp htd₂).2.1
          obtain ⟨dc, hdc1, hdc2, hdclt⟩ := F.parent_spec c₁ d₂.1 hc₂
          have hcd : d₂ = dc ∨ d₂ = dc.reverse := by
            have hi : d₂.1 = dc.1 := hdc1.symm
            rcases d₂ with ⟨i₂, b₂⟩; rcases dc with ⟨ic, bc⟩
            dsimp only at hi; subst hi; cases b₂ <;> cases bc <;> simp [Dart.reverse]
          rcases hcd with rfl | rfl
          · rw [hf2] at hdc2; rw [hf1, hdc2] at hdclt; exact lt_irrefl _ hdclt
          · rw [Dart.reverse_reverse] at hf1
            rw [hf1] at hdc2; rw [hf2, hdc2] at hdclt; exact lt_irrefl _ hdclt
      · intro c hc
        have hpf : F.parentFace c = some f := (Finset.mem_filter.mp hc).2
        unfold DualSpanningForest.parentFace at hpf
        split at hpf
        · cases hpf
        · rename_i e he
          let dc := Classical.choose (F.parent_spec c e he)
          have hdc := Classical.choose_spec (F.parent_spec c e he)
          have hdc1 : dc.1 = e := hdc.1
          have hf_rev : (Quotient.mk _ dc.reverse : P.rot.Face) = f := Option.some.inj hpf
          have hne_cf : c ≠ f := fun h => by
            have := hdc.2.2; rw [hf_rev, ← h] at this; exact lt_irrefl _ this
          have hne_pe : F.parentEdge f ≠ some dc.reverse.1 := fun hfpe =>
            hne_cf (huniq_f c f e he (by simpa [Dart.reverse, hdc1] using hfpe))
          have hmem : dc.reverse ∈ childSet := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_rev, c,
              by simpa [Dart.reverse, hdc1] using he⟩, hne_pe⟩
          refine ⟨dc.reverse, hmem, ?_⟩
          exact huniq_f _ c dc.reverse.1
            (Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2)
            (by simpa [Dart.reverse, hdc1] using he)
      · intro d hd
        have htd := (Finset.mem_filter.mp hd).1
        exact hflip_tree _ d.1 (Classical.choose_spec (Finset.mem_filter.mp htd).2.2)
  -- Subtree partition: `Subtree(f) = {f} ⊔ ⨆_{parentFace c = some f} Subtree(c)`.
  have hsub_part : ∀ f : P.rot.Face,
      (Finset.univ.filter fun g : P.rot.Face => F.inSubtree f g) =
      insert f ((Finset.univ.filter fun c : P.rot.Face => F.parentFace c = some f).biUnion
        fun c => Finset.univ.filter fun g : P.rot.Face => F.inSubtree c g) := by
    intro f; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, true_and]
    constructor
    · intro hgf
      rcases Relation.ReflTransGen.cases_tail hgf with rfl | ⟨c, hgc, hcf⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hcf, hgc⟩
    · rintro (rfl | ⟨c, hcf, hgc⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail hgc hcf
  have hdep : ∀ x y : P.rot.Face,
      Relation.ReflTransGen (fun u v => F.parentFace u = some v) x y → F.depth y ≤ F.depth x := by
    intro x y hr; induction hr with
    | refl => exact le_rfl
    | tail _ hst ih => exact le_trans (F.depth_parent_lt hst).le ih
  have hsub_not_mem : ∀ f : P.rot.Face,
      f ∉ (Finset.univ.filter fun c : P.rot.Face => F.parentFace c = some f).biUnion
        fun c => Finset.univ.filter fun g : P.rot.Face => F.inSubtree c g := by
    intro f hf
    obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.mp hf
    have hlt1 : F.depth f < F.depth c := F.depth_parent_lt (Finset.mem_filter.mp hc).2
    have hle : F.depth c ≤ F.depth f := hdep f c (Finset.mem_filter.mp hfc).2
    omega
  have hsub_disj : ∀ f : P.rot.Face,
      Set.PairwiseDisjoint
        ((Finset.univ.filter fun c : P.rot.Face => F.parentFace c = some f) : Set P.rot.Face)
        (fun c => Finset.univ.filter fun g : P.rot.Face => F.inSubtree c g) := by
    intro f c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ => hne ?_
    have h1 : F.inSubtree c₁ g := (Finset.mem_filter.mp hg₁).2
    have h2 : F.inSubtree c₂ g := (Finset.mem_filter.mp hg₂).2
    have hp1 : F.parentFace c₁ = some f := (Finset.mem_filter.mp hc₁).2
    have hp2 : F.parentFace c₂ = some f := (Finset.mem_filter.mp hc₂).2
    -- Since `parentFace` is deterministic and `depth` strictly decreases, paths from `g` to `f`
    -- coincide.
    have hdet : ∀ a b₁ b₂ : P.rot.Face,
        Relation.ReflTransGen (fun x y => F.parentFace x = some y) a b₁ →
        Relation.ReflTransGen (fun x y => F.parentFace x = some y) a b₂ →
        F.parentFace b₁ = some f → F.parentFace b₂ = some f → b₁ = b₂ := by
      intro a b₁ b₂ hr₁ hr₂ hb₁ hb₂
      -- Walk from `a` by `parentFace` deterministically: both `b₁` and `b₂` are the last node
      -- before `f`!
      suffices ∀ n a, F.depth a = n →
          Relation.ReflTransGen (fun x y => F.parentFace x = some y) a b₁ →
          Relation.ReflTransGen (fun x y => F.parentFace x = some y) a b₂ → b₁ = b₂ from
        this (F.depth a) a rfl hr₁ hr₂
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a ha r₁ r₂
        rcases Relation.ReflTransGen.cases_head r₁ with rfl | ⟨a₁, ha₁, r₁'⟩
        · rcases Relation.ReflTransGen.cases_head r₂ with rfl | ⟨a₂, ha₂, r₂'⟩
          · rfl
          · exfalso
            have ha₂f : a₂ = f := Option.some.inj (ha₂.symm.trans hb₁)
            rw [ha₂f] at r₂'
            have := hdep f b₂ r₂'
            have := F.depth_parent_lt hb₂
            omega
        · rcases Relation.ReflTransGen.cases_head r₂ with rfl | ⟨a₂, ha₂, r₂'⟩
          · exfalso
            have ha₁f : a₁ = f := Option.some.inj (ha₁.symm.trans hb₂)
            rw [ha₁f] at r₁'
            have := hdep f b₁ r₁'
            have := F.depth_parent_lt hb₁
            omega
          · have ha12 : a₁ = a₂ := Option.some.inj (ha₁.symm.trans ha₂)
            subst ha12
            exact ih (F.depth a₁) (ha ▸ F.depth_parent_lt ha₁) a₁ rfl r₁' r₂'
    exact hdet g c₁ c₂ h1 h2 hp1 hp2
  -- 1. Every non-root face `f` has `faceOrientParity P.rot flip f = true`!
  have hnonroot : ∀ f : P.rot.Face, F.parentEdge f ≠ none →
      faceOrientParity P.rot flip f = true := by
    intro f hnr
    rw [hpar_flip f, htree_sum f, ite_eq_left hnr, hsub_part f,
      Finset.sum_insert (hsub_not_mem f), Finset.sum_biUnion (hsub_disj f)]
    set S : Bool := ∑ c ∈ Finset.univ.filter (fun c : P.rot.Face => F.parentFace c = some f),
      ∑ g ∈ Finset.univ.filter (fun g : P.rot.Face => F.inSubtree c g),
        !(faceOrientParity P.rot ori₀ g)
    have hrearr :
        faceOrientParity P.rot ori₀ f + (((!faceOrientParity P.rot ori₀ f) + S) + S) =
        (faceOrientParity P.rot ori₀ f + (!faceOrientParity P.rot ori₀ f)) + (S + S) := by ring
    rw [hrearr, BooleanRing.add_self, add_zero, Bool.add_eq_xor]
    cases faceOrientParity P.rot ori₀ f <;> rfl
  -- 2. Every root face `f` ALSO has `faceOrientParity P.rot flip f = true` by component Euler
  -- parity!
  intro f
  by_cases hnr : F.parentEdge f ≠ none
  · exact hnonroot f hnr
  · push Not at hnr
    induction f using Quotient.inductionOn with | _ d0 =>
      have hnat_bool : ∀ n : ℕ, (n : Bool) = decide (n % 2 = 1) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Nat.cast_succ, ih, Bool.add_eq_xor]
          have h1 : (1 : Bool) = true := rfl
          rw [h1]
          by_cases hm : n % 2 = 1
          · rw [show (n + 1) % 2 = 0 by omega, decide_eq_true hm]; rfl
          · rw [show (n + 1) % 2 = 1 by omega, decide_eq_false hm]; rfl
      let Kfaces := P.rot.componentFaceIndices d0.vertex
      have hsum_all : (∑ idx ∈ Kfaces, faceOrientParity P.rot flip
          (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx))) =
          decide ((P.graph.componentEdgeSet d0.vertex).card % 2 = 1) := by
        let Kdarts := Finset.univ.filter fun a : Dart P.graph =>
          RotationCertificate.SameComponent P.graph d0.vertex a.vertex
        have hbi : Kdarts = Kfaces.biUnion fun idx =>
            Finset.univ.filter fun a : Dart P.graph =>
              (Quotient.mk _ a : P.rot.Face) =
                Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx) := by
          ext a; simp only [Kdarts, Kfaces, RotationSystem.componentFaceIndices, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro haK
            obtain ⟨e, he_idx, hsc, hrep⟩ := P.rot.faceId_spec a
            let idx : Fin (2 * P.graph.edges.length) := ⟨P.rot.faceId a, P.rot.faceId_lt a⟩
            have heq_e : (Dart.indexEquiv P.graph).symm idx = e := by
              apply (Dart.indexEquiv P.graph).injective
              rw [Equiv.apply_symm_apply]; exact Fin.ext he_idx.symm
            exact ⟨idx, ⟨by rw [heq_e]; exact haK.trans (P.rot.sameComponent_of_sameFace hG hsc),
              by rw [heq_e]; exact hrep⟩, by rw [heq_e]; exact Quotient.sound hsc⟩
          · rintro ⟨idx, ⟨hcomp, _⟩, hface⟩
            exact hcomp.trans (P.rot.sameComponent_of_sameFace hG (Quotient.exact hface)).symm
        have hpw : Set.PairwiseDisjoint (Kfaces : Set (Fin (2 * P.graph.edges.length)))
            (fun idx => Finset.univ.filter fun a : Dart P.graph =>
              (Quotient.mk _ a : P.rot.Face) =
                Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) := by
          intro i₁ h₁ i₂ h₂ hne
          refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
          have hrep₁ := (Finset.mem_filter.mp h₁).2.2
          have hrep₂ := (Finset.mem_filter.mp h₂).2.2
          have hsc : P.rot.faceNext.SameCycle ((Dart.indexEquiv P.graph).symm i₁)
              ((Dart.indexEquiv P.graph).symm i₂) :=
            Quotient.exact ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
          exact (Dart.indexEquiv P.graph).symm.injective
            ((P.rot.existsUnique_faceRepresentative _).unique ⟨.rfl, hrep₁⟩ ⟨hsc, hrep₂⟩)
        have hLHS : (∑ idx ∈ Kfaces, faceOrientParity P.rot flip
            (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx))) =
            ∑ a ∈ Kdarts, dartFwd flip a := by
          rw [hbi, Finset.sum_biUnion hpw]
          exact Finset.sum_congr rfl fun idx _ => by
            rw [faceOrientParity_eq, parityOn_eq_sum]
            exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ => rfl
        have hKE : Kdarts = (P.graph.componentEdgeSet d0.vertex).biUnion
            fun i => {(i, false), (i, true)} := by
          ext a; simp only [Kdarts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and]
          constructor
          · intro ha
            exact ⟨a.1, (Graph.mem_componentEdgeSet_iff d0.vertex hG a.1 a.2).mpr
              ((Graph.mem_componentVertexSet_dart d0.vertex hG a).mpr ha),
              by rcases a with ⟨i, b⟩; cases b <;> simp⟩
          · rintro ⟨i, hi, rfl | rfl⟩
            · exact (Graph.mem_componentVertexSet_dart d0.vertex hG (i, false)).mp
                ((Graph.mem_componentEdgeSet_iff d0.vertex hG i false).mp hi)
            · exact (Graph.mem_componentVertexSet_dart d0.vertex hG (i, true)).mp
                ((Graph.mem_componentEdgeSet_iff d0.vertex hG i true).mp hi)
        have hpwE : Set.PairwiseDisjoint
            ((P.graph.componentEdgeSet d0.vertex) : Set (Fin P.graph.edges.length))
            (fun i => ({(i, false), (i, true)} : Finset (Dart P.graph))) := by
          intro i₁ _ i₂ _ hne
          refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact congrArg Prod.fst h
        rw [hLHS, hKE, Finset.sum_biUnion hpwE]
        have hpair : ∀ i ∈ P.graph.componentEdgeSet d0.vertex,
            (∑ a ∈ ({(i, false), (i, true)} : Finset (Dart P.graph)), dartFwd flip a) = true :=
          fun i _ => by
            rw [Finset.sum_pair (by intro h; cases congrArg Prod.snd h), Bool.add_eq_xor]
            dsimp only [dartFwd_eq]; cases flip i <;> rfl
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
        change ((P.graph.componentEdgeSet d0.vertex).card : Bool) * 1 = _
        rw [mul_one]; exact hnat_bool _
      -- Find `idx0 ∈ Kfaces` representing `Quotient.mk _ d0`; all other `idx ∈ Kfaces` are
      -- non-root!
      obtain ⟨e0, he0_idx, hsc0, hrep0⟩ := P.rot.faceId_spec d0
      let idx0 : Fin (2 * P.graph.edges.length) := ⟨P.rot.faceId d0, P.rot.faceId_lt d0⟩
      have heq_e0 : (Dart.indexEquiv P.graph).symm idx0 = e0 := by
        apply (Dart.indexEquiv P.graph).injective
        rw [Equiv.apply_symm_apply]; exact Fin.ext he0_idx.symm
      have hidx0_mem : idx0 ∈ Kfaces := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [heq_e0]; exact P.rot.sameComponent_of_sameFace hG hsc0, by rw [heq_e0]; exact hrep0⟩
      have hf0_eq : (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx0) : P.rot.Face) =
          Quotient.mk _ d0 := by rw [heq_e0]; exact Quotient.sound hsc0.symm
      rw [← Finset.add_sum_erase Kfaces _ hidx0_mem, hf0_eq] at hsum_all
      have hrest : (∑ idx ∈ Kfaces.erase idx0, faceOrientParity P.rot flip
          (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx))) =
          decide ((Kfaces.card - 1) % 2 = 1) := by
        have hall : ∀ idx ∈ Kfaces.erase idx0, faceOrientParity P.rot flip
            (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true := by
          intro idx hidx
          apply hnonroot
          intro hroot_idx
          have hcomp := (Finset.mem_filter.mp (Finset.mem_erase.mp hidx).2).2.1
          have hrep := (Finset.mem_filter.mp (Finset.mem_erase.mp hidx).2).2.2
          have heqF := F.unique_root _ _ hroot_idx hnr _ d0 rfl rfl hcomp.symm
          have hsc := Quotient.exact (heqF.trans hf0_eq.symm)
          have hdeq := (P.rot.existsUnique_faceRepresentative _).unique ⟨.rfl, hrep⟩
            ⟨hsc, by rw [heq_e0]; exact hrep0⟩
          exact (Finset.mem_erase.mp hidx).1 ((Dart.indexEquiv P.graph).symm.injective hdeq)
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hidx0_mem,
          nsmul_eq_mul]
        change ((Kfaces.card - 1 : ℕ) : Bool) * 1 = decide ((Kfaces.card - 1) % 2 = 1)
        rw [mul_one]; exact hnat_bool _
      rw [hrest, Bool.add_eq_xor] at hsum_all
      have heuler := (P.rot.numericalGenusZero_iff_component_cards hG).mp P.genusZero d0
      obtain ⟨r, hr⟩ := heven d0
      have hposF : 0 < Kfaces.card := Finset.card_pos.mpr ⟨idx0, hidx0_mem⟩
      have hmod : Kfaces.card % 2 = (P.graph.componentEdgeSet d0.vertex).card % 2 := by
        dsimp only [Kfaces]; omega
      cases hF : decide ((Kfaces.card - 1) % 2 = 1) <;>
        cases hE : decide ((P.graph.componentEdgeSet d0.vertex).card % 2 = 1) <;>
        cases hp : faceOrientParity P.rot flip (Quotient.mk _ d0)
      · rw [hF, hE, hp] at hsum_all
        have h1 := of_decide_eq_false hF; have h2 := of_decide_eq_false hE; omega
      · rfl
      · rw [hF, hE, hp] at hsum_all; cases hsum_all
      · rfl
      · rw [hF, hE, hp] at hsum_all; cases hsum_all
      · rfl
      · rw [hF, hE, hp] at hsum_all
        have h1 := of_decide_eq_true hF; have h2 := of_decide_eq_true hE; omega
      · rfl

/-- Any `SimplePlanarGraph m` admitting a perfect matching has even component vertex counts. -/
theorem even_componentVertexSet_of_isGraphMatching {m : ℕ} (P : SimplePlanarGraph m)
    {M : PerfectMatching (Fin (2 * m))} (hM : IsGraphMatching P M) (d : Dart P.graph) :
    Even (P.graph.componentVertexSet d.vertex).card := by
  classical
  have hG := P.endpoints_declared
  let S : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun u => u.val ∈ P.graph.componentVertexSet d.vertex
  have hcard : S.card = (P.graph.componentVertexSet d.vertex).card := by
    refine Finset.card_bij (fun u _ => u.val) (fun _ hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
    have hvlt : v < 2 * m := by
      have hm := List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
      rw [P.vertices_eq, List.mem_range] at hm; exact hm
    exact ⟨⟨v, hvlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  rw [← hcard]
  refine M.2.even_card_of_mapsTo fun u hu => ?_
  have huK : RotationCertificate.SameComponent P.graph d.vertex u.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
  obtain ⟨e, heu, hev⟩ := hM u
  have hrev := RotationSystem.sameComponent_reverse hG e
  rw [heu, hev] at hrev
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (by rw [P.vertices_eq, List.mem_range]; exact (M.val u).isLt),
      huK.trans hrev⟩⟩

/-- Every `SimplePlanarGraph m` admits a constructive `DualSpanningForest` via BFS distance from
the minimum-`faceId` root in each connected component. -/
noncomputable def bfsDualSpanningForest {m : ℕ} (P : SimplePlanarGraph m) :
    DualSpanningForest P := by
  classical
  have hG := P.endpoints_declared
  let dualG := P.rot.dualGraph
  -- Component root of a face `f`: minimum dual vertex ID in `f`'s dual connected component.
  let fId (f : P.rot.Face) : ℕ := (P.rot.faceDualVertexEquiv f).val
  let rootId (f : P.rot.Face) : ℕ :=
    (dualG.componentVertexSet (fId f)).min' ⟨fId f, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (P.rot.faceDualVertexEquiv f).2,
        RotationCertificate.SameComponent.refl (P.rot.faceDualVertexEquiv f).2⟩⟩
  have hroot_mem (f : P.rot.Face) : rootId f ∈ dualG.vertices :=
    List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  have hroot_sc (f : P.rot.Face) : RotationCertificate.SameComponent dualG (fId f) (rootId f) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hreach (f : P.rot.Face) : dualG.induced.Reachable ⟨rootId f, hroot_mem f⟩
      ⟨fId f, (P.rot.faceDualVertexEquiv f).2⟩ :=
    (hroot_sc f).symm.2.2
  -- BFS distance in `dualG.induced` from `rootId f` to `fId f` via `Nat.find`.
  have hwalk_ex (f : P.rot.Face) :
      ∃ n : ℕ, ∃ p : dualG.induced.Walk ⟨rootId f, hroot_mem f⟩
        ⟨fId f, (P.rot.faceDualVertexEquiv f).2⟩, p.length = n := by
    obtain ⟨p⟩ := hreach f; exact ⟨p.length, p, rfl⟩
  let dep (f : P.rot.Face) : ℕ := Nat.find (hwalk_ex f)
  have hroot_eq : ∀ f₁ f₂ : P.rot.Face,
      RotationCertificate.SameComponent dualG (fId f₁) (fId f₂) → rootId f₁ = rootId f₂ := by
    intro f₁ f₂ hsc
    dsimp only [rootId]; congr 1; ext v
    simp only [Graph.componentVertexSet, Finset.mem_filter]
    exact and_congr_right fun _ => ⟨hsc.symm.trans, hsc.trans⟩
  have hparent_ex : ∀ f : P.rot.Face, fId f ≠ rootId f →
      ∃ d : Dart P.graph, (Quotient.mk _ d : P.rot.Face) = f ∧
        dep (Quotient.mk _ d.reverse) < dep f := by
    intro f hne
    obtain ⟨p, hp⟩ := Nat.find_spec (hwalk_ex f)
    have hplen : p.length ≠ 0 := by
      intro h0
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0
      exact hne (congrArg Subtype.val heq).symm
    -- Take the last edge of the shortest walk `p` from `rootId f` to `fId f`!
    have hlast : ∀ {u v : {v // v ∈ dualG.vertices}} (q : dualG.induced.Walk u v), u ≠ v →
        ∃ w, ∃ q' : dualG.induced.Walk u w, dualG.induced.Adj w v ∧ q'.length + 1 = q.length := by
      intro u v q huv
      have hfirst : ∀ {a b : {v // v ∈ dualG.vertices}} (r : dualG.induced.Walk a b), a ≠ b →
          ∃ w, ∃ r' : dualG.induced.Walk w b, dualG.induced.Adj a w ∧ r'.length + 1 = r.length := by
        intro a b r hab
        cases r with
        | nil => exact absurd rfl hab
        | cons hadj r' => exact ⟨_, r', hadj, by simp⟩
      obtain ⟨w, r', hadj, hlen⟩ := hfirst q.reverse huv.symm
      refine ⟨w, r'.reverse, hadj.symm, ?_⟩
      simp only [SimpleGraph.Walk.length_reverse] at hlen ⊢
      omega
    have hne_sub : (⟨rootId f, hroot_mem f⟩ : {v // v ∈ dualG.vertices}) ≠
        ⟨fId f, (P.rot.faceDualVertexEquiv f).2⟩ := fun h => hne (congrArg Subtype.val h).symm
    obtain ⟨w, p', hadj, hp_len⟩ := hlast p hne_sub
    -- Edge `w - fId f` in `dualG.induced` corresponds to a dart `d : Dart P.graph` with `face d =
    -- f`, `face d.reverse = w`!
    have hdual_edges : dualG.edges =
        List.ofFn fun j : Fin P.graph.edges.length =>
          (P.rot.faceId (j, false), P.rot.faceId (j, true)) := rfl
    have hedg : ∃ d : Dart P.graph, P.rot.faceId d = fId f ∧ P.rot.faceId d.reverse = w.val := by
      rcases hadj.2 with h1 | h1
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hdual_edges ▸ h1)
        exact ⟨(j, true), (Prod.mk.inj hj).2, by simpa [Dart.reverse] using (Prod.mk.inj hj).1⟩
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hdual_edges ▸ h1)
        exact ⟨(j, false), (Prod.mk.inj hj).1, by simpa [Dart.reverse] using (Prod.mk.inj hj).2⟩
    obtain ⟨d, hd1, hd2⟩ := hedg
    refine ⟨d, ?_, ?_⟩
    · apply P.rot.faceDualVertexEquiv.injective
      exact Subtype.ext ((P.rot.faceDualVertexEquiv_mk d).trans hd1)
    · let g : P.rot.Face := Quotient.mk _ d.reverse
      have hg_id : fId g = w.val := (P.rot.faceDualVertexEquiv_mk d.reverse).trans hd2
      have hsc_fg : RotationCertificate.SameComponent dualG (fId f) (fId g) :=
        ⟨(P.rot.faceDualVertexEquiv f).2, (P.rot.faceDualVertexEquiv g).2,
          SimpleGraph.Adj.reachable (by
            have hw_eq : (⟨fId g, (P.rot.faceDualVertexEquiv g).2⟩ : {v // v ∈ dualG.vertices}) =
              w :=
              Subtype.ext hg_id
            rw [hw_eq]; exact hadj.symm)⟩
      have hr_eq : rootId g = rootId f := (hroot_eq f g hsc_fg).symm
      have hdist_le : dep g ≤ p'.length := by
        have hsub1 : (⟨rootId f, hroot_mem f⟩ : {v // v ∈ dualG.vertices}) =
            ⟨rootId g, hroot_mem g⟩ := Subtype.ext hr_eq.symm
        have hsub2 : w = ⟨fId g, (P.rot.faceDualVertexEquiv g).2⟩ := Subtype.ext hg_id.symm
        exact Nat.find_min' (hwalk_ex g) ⟨p'.copy hsub1 hsub2, SimpleGraph.Walk.length_copy _ _ _⟩
      have hdep_f : dep f = p.length := hp.symm
      change dep g < dep f
      omega
  exact
    { parentEdge := fun f =>
        if h : fId f = rootId f then none else some (Classical.choose (hparent_ex f h)).1
      depth := dep
      parent_spec := fun f e h => by
        by_cases hr : fId f = rootId f
        · rw [dite_eq_left hr] at h; cases h
        · rw [dite_eq_right hr] at h
          have he : (Classical.choose (hparent_ex f hr)).1 = e := Option.some.inj h
          have hsp := Classical.choose_spec (hparent_ex f hr)
          exact ⟨Classical.choose (hparent_ex f hr), he, hsp.1, hsp.2⟩
      unique_root := fun f₁ f₂ hr₁ hr₂ d₁ d₂ hd₁ hd₂ hcomp => by
        have hid₁ : fId f₁ = rootId f₁ := by
          by_contra hne; rw [dite_eq_right hne] at hr₁; cases hr₁
        have hid₂ : fId f₂ = rootId f₂ := by
          by_contra hne; rw [dite_eq_right hne] at hr₂; cases hr₂
        have hsc_dual : RotationCertificate.SameComponent dualG (fId f₁) (fId f₂) := by
          rw [← hd₁, ← hd₂, show fId (Quotient.mk _ d₁) = P.rot.faceId d₁ from
              P.rot.faceDualVertexEquiv_mk d₁,
            show fId (Quotient.mk _ d₂) = P.rot.faceId d₂ from
              P.rot.faceDualVertexEquiv_mk d₂]
          simpa only [RotationSystem.vertex_dualDartEquiv] using
            (P.rot.sameComponent_dual_iff hG d₁ d₂).mpr hcomp
        apply P.rot.faceDualVertexEquiv.injective
        exact Subtype.ext (hid₁.trans ((hroot_eq f₁ f₂ hsc_dual).trans hid₂.symm)) }

theorem exists_dualSpanningForest {m : ℕ} (P : SimplePlanarGraph m) :
    Nonempty (DualSpanningForest P) :=
  ⟨bfsDualSpanningForest P⟩

end DualForest

end Papers.arxiv_2512_09374
