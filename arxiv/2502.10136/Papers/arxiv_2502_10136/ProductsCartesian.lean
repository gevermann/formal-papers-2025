module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.FailedZeroForcing.Products
import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Basic

/-!
# Radius Capture Number: Product Basics, Lemma `l:farEnough`, and Cartesian Products

Formalizes the first part of Section 5.4 (*Graph products*,
`main.tex`, lines 516–576) of Tanja Dravec, Vesna Iršič Chenoweth,
and Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`), under standard Lean axioms.

## Main declarations

* Edge inclusions, layers, and weak retracts: `boxProd_le_strongProd`, `strongProd_le_lexProd`,
  `boxProd_le_lexProd`, `boxProdLayerLeftIso`/`RightIso`, `lexProdLayerLeftIso`/`RightIso`
  (complementing `SimpleGraph.strongProdLayerLeftIso`/`RightIso` and `Embedding.lexProdBase`/
  `Fiber`), `IsWeakRetractOf`, `isWeakRetractOf_{boxProd,strongProd}_{left,right}`,
  `isWeakRetractOf_lexProd_left`, `not_isHom_{fst,snd}_boxProd`, and
  `not_isRetractOf_{boxProd,strongProd,lexProd}_left_fin_two_fin_three`.
* Lemma `\label{l:farEnough}`: `not_exists_farEnough_sequences_top_fin_one`,
  `not_exists_evasion_invariant_top_fin_one`, `exists_farEnough_sequences_of_nontrivial`,
  `exists_evasion_invariant_of_nontrivial`.
* Theorem `\label{thm:Cartesian}` & Hamming graphs: `radiusCaptureNumber_boxProd_le`,
  `radiusCaptureNumber_boxProd_top_fin_one_lt`, `le_radiusCaptureNumber_boxProd`,
  `radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one`,
  `radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one_right`,
  `radiusCaptureNumber_uniformHammingGraph_two_one_ne`, `radiusCaptureNumber_uniformHammingGraph`.

## Formalization Notes

1. **`l:farEnough` (`main.tex:547-549`)**: Fails on `K₁` (`⊤ : SimpleGraph (Fin 1)`):
   `rc(K₁) = 0`, yet `K₁` has no edges or vertices at distance `≥ 1`. Moreover, Cartesian (ii)
   requires the interactive invariant `exists_evasion_invariant_of_nontrivial`.
2. **`thm:Cartesian` (ii) (`main.tex:558`)**: Fails when a factor is `K₁` (`rc(K₁ □ K₂) = 0 < 1`);
   holds for nontrivial connected graphs (`[Nontrivial V] [Nontrivial W]`).
3. **Hamming graph corollary (`main.tex:572-574`)**: Fails for `q = 1, d ≥ 2`
   (`rc(H(2, 1)) = 0 ≠ 1`); holds for `(1 ≤ d ∧ 2 ≤ q) ∨ (d = 1 ∧ 1 ≤ q)`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Edge Inclusions, Layer Isomorphisms, and Weak Retracts -/

section ProductBasics

variable {V W : Type*}

/-- Spanning subgraph inclusion `G □ H ≤ G ⊠ H` (`main.tex:528-529`). -/
theorem boxProd_le_strongProd (G : SimpleGraph V) (H : SimpleGraph W) : G □ H ≤ G ⊠ H :=
  SimpleGraph.boxProd_le_strongProd G H

/-- Spanning subgraph inclusion `G ⊠ H ≤ G.lexProd H` (`main.tex:528-529`). -/
theorem strongProd_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) : G ⊠ H ≤ G.lexProd H :=
  SimpleGraph.strongProd_le_lexProd G H

/-- Spanning subgraph inclusion `G □ H ≤ G.lexProd H`. -/
theorem boxProd_le_lexProd (G : SimpleGraph V) (H : SimpleGraph W) : G □ H ≤ G.lexProd H :=
  SimpleGraph.boxProd_le_lexProd G H

/-- Induced `G`-layer isomorphism `(G □ H).induce {p : V × W | p.2 = h} ≃g G`. -/
@[expose]
def boxProdLayerLeftIso (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    (G □ H).induce {p : V × W | p.2 = h} ≃g G where
  toFun p := p.1.1
  invFun g := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (p.1.1, h) := Prod.ext rfl p.2
    have hq : q.1 = (q.1.1, h) := Prod.ext rfl q.2
    change G.Adj p.1.1 q.1.1 ↔ (G □ H).Adj p.1 q.1; rw [hp, hq, boxProd_adj_left]

/-- Forward evaluation of `boxProdLayerLeftIso`. -/
@[simp] theorem boxProdLayerLeftIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (p : {p : V × W | p.2 = h}) : boxProdLayerLeftIso G H h p = p.1.1 := rfl

/-- Inverse evaluation of `boxProdLayerLeftIso`. -/
@[simp] theorem boxProdLayerLeftIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (g : V) : (boxProdLayerLeftIso G H h).symm g = ⟨(g, h), rfl⟩ := rfl

/-- Induced `H`-layer isomorphism `(G □ H).induce {p : V × W | p.1 = g} ≃g H`. -/
@[expose]
def boxProdLayerRightIso (G : SimpleGraph V) (H : SimpleGraph W) (g : V) :
    (G □ H).induce {p : V × W | p.1 = g} ≃g H where
  toFun p := p.1.2
  invFun h := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (g, p.1.2) := Prod.ext p.2 rfl
    have hq : q.1 = (g, q.1.2) := Prod.ext q.2 rfl
    change H.Adj p.1.2 q.1.2 ↔ (G □ H).Adj p.1 q.1; rw [hp, hq, boxProd_adj_right]

/-- Forward evaluation of `boxProdLayerRightIso`. -/
@[simp] theorem boxProdLayerRightIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (p : {p : V × W | p.1 = g}) : boxProdLayerRightIso G H g p = p.1.2 := rfl

/-- Inverse evaluation of `boxProdLayerRightIso`. -/
@[simp] theorem boxProdLayerRightIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (h : W) : (boxProdLayerRightIso G H g).symm h = ⟨(g, h), rfl⟩ := rfl

/-- Induced `G`-layer isomorphism `(G.lexProd H).induce {p : V × W | p.2 = h} ≃g G`. -/
@[expose]
def lexProdLayerLeftIso (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    (G.lexProd H).induce {p : V × W | p.2 = h} ≃g G where
  toFun p := p.1.1
  invFun g := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (p.1.1, h) := Prod.ext rfl p.2
    have hq : q.1 = (q.1.1, h) := Prod.ext rfl q.2
    change G.Adj p.1.1 q.1.1 ↔ (G.lexProd H).Adj p.1 q.1; rw [hp, hq]; simp [lexProd_adj]

/-- Forward evaluation of `lexProdLayerLeftIso`. -/
@[simp] theorem lexProdLayerLeftIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (p : {p : V × W | p.2 = h}) : lexProdLayerLeftIso G H h p = p.1.1 := rfl

/-- Inverse evaluation of `lexProdLayerLeftIso`. -/
@[simp] theorem lexProdLayerLeftIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (h : W)
    (g : V) : (lexProdLayerLeftIso G H h).symm g = ⟨(g, h), rfl⟩ := rfl

/-- Induced `H`-layer isomorphism `(G.lexProd H).induce {p : V × W | p.1 = g} ≃g H`. -/
@[expose]
def lexProdLayerRightIso (G : SimpleGraph V) (H : SimpleGraph W) (g : V) :
    (G.lexProd H).induce {p : V × W | p.1 = g} ≃g H where
  toFun p := p.1.2
  invFun h := ⟨(g, h), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hp : p.1 = (g, p.1.2) := Prod.ext p.2 rfl
    have hq : q.1 = (g, q.1.2) := Prod.ext q.2 rfl
    change H.Adj p.1.2 q.1.2 ↔ (G.lexProd H).Adj p.1 q.1; rw [hp, hq, lexProd_adj]; simp

/-- Forward evaluation of `lexProdLayerRightIso`. -/
@[simp] theorem lexProdLayerRightIso_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (p : {p : V × W | p.1 = g}) : lexProdLayerRightIso G H g p = p.1.2 := rfl

/-- Inverse evaluation of `lexProdLayerRightIso`. -/
@[simp] theorem lexProdLayerRightIso_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (g : V)
    (h : W) : (lexProdLayerRightIso G H g).symm h = ⟨(g, h), rfl⟩ := rfl

/-- `IsWeakRetractOf H G` holds when `H` embeds as an induced subgraph `ι : H ↪g G` admitting a
step-or-stay preserving retraction `f : V → W` with `∀ h, f (ι h) = h`. -/
@[expose]
def IsWeakRetractOf (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (ι : H ↪g G) (f : V → W),
    (∀ x y : V, G.IsStepOrStay x y → H.IsStepOrStay (f x) (f y)) ∧ ∀ h : W, f (ι h) = h

/-- Definitional expansion of `IsWeakRetractOf`. -/
theorem isWeakRetractOf_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsWeakRetractOf H G =
      ∃ (ι : H ↪g G) (f : V → W),
        (∀ x y : V, G.IsStepOrStay x y → H.IsStepOrStay (f x) (f y)) ∧ ∀ h : W, f (ι h) = h := rfl

/-- Logical characterization of `IsWeakRetractOf`. -/
@[simp, grind =]
theorem isWeakRetractOf_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsWeakRetractOf H G ↔
      ∃ (ι : H ↪g G) (f : V → W),
        (∀ x y : V, G.IsStepOrStay x y → H.IsStepOrStay (f x) (f y)) ∧ ∀ h : W, f (ι h) = h :=
  Iff.rfl

/-- Every strict graph retract (`IsRetractOf`) is a weak retract. -/
theorem IsRetractOf.toIsWeakRetractOf {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsRetractOf H G) : IsWeakRetractOf H G :=
  let ⟨ι, f, hf⟩ := h
  ⟨ι, f, fun _ _ hxy ↦ Papers.arxiv_2502_10136.Hom.isStepOrStay f hxy, hf⟩

/-- Any step-or-stay preserving map contracts extended graph distances. -/
theorem edist_le_of_isStepOrStay {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (hf : ∀ x y : V, G.IsStepOrStay x y → H.IsStepOrStay (f x) (f y)) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases hreach : G.Reachable x y
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    rw [← hp]; clear hp hreach
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      have hstep : H.edist (f a) (f b) ≤ 1 := by
        rcases hf a b (IsStepOrStay.of_adj hadj) with heq | hadj'
        · simp [heq]
        · rw [edist_eq_one_iff_adj.mpr hadj']
      calc H.edist (f a) (f c)
          ≤ H.edist (f a) (f b) + H.edist (f b) (f c) := H.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add hstep ih
        _ = ((Walk.cons hadj q).length : ℕ∞) := by simp [Walk.length_cons, Nat.add_comm]
  · rw [edist_eq_top_of_not_reachable hreach]; exact le_top

/-- If `H` is a weak retract of `G` and `G ∈ \mathcal{CWRC}(k)`, then `H ∈ \mathcal{CWRC}(k)`. -/
theorem IsWeakRetractOf.isRadiusCaptureWin {H : SimpleGraph W} {G : SimpleGraph V}
    (hret : IsWeakRetractOf H G) {k : ℕ} (hwin : IsRadiusCaptureWin G k) :
    IsRadiusCaptureWin H k := by
  obtain ⟨ι, f, hf_step, hf⟩ := hret; obtain ⟨c₁, hc₁⟩ := hwin
  refine ⟨f c₁, fun r₁' ↦ ?_⟩
  suffices ∀ c₁ r₁ : V, CopTurnRadiusCaptures G k c₁ r₁ →
      ∀ r₁' : W, ι r₁' = r₁ → CopTurnRadiusCaptures H k (f c₁) r₁' from
    this c₁ (ι r₁') (hc₁ (ι r₁')) r₁' rfl
  intro c₁ r₁ hGcap
  induction hGcap with
  | @caught c r hd =>
    intro r₁' hr; subst hr
    refine .caught ?_
    calc H.edist (f c) r₁' = H.edist (f c) (f (ι r₁')) := by rw [hf r₁']
      _ ≤ G.edist c (ι r₁') := edist_le_of_isStepOrStay hf_step c (ι r₁')
      _ ≤ k := hd
  | @copWin c r c' hc' hd =>
    intro r₁' hr; subst hr
    refine .copWin (hf_step c c' hc') ?_
    calc H.edist (f c') r₁' = H.edist (f c') (f (ι r₁')) := by rw [hf r₁']
      _ ≤ G.edist c' (ι r₁') := edist_le_of_isStepOrStay hf_step c' (ι r₁')
      _ ≤ k := hd
  | @step c r c' hc' _ ih =>
    intro r₁' hr; subst hr
    refine .step (hf_step c c' hc') fun r₂' hr₂' ↦ ?_
    exact ih (ι r₂') (Papers.arxiv_2502_10136.Hom.isStepOrStay ι.toHom hr₂') r₂' rfl

/-- If `H` is a weak retract of `G`, then `radiusCaptureNumber H ≤ radiusCaptureNumber G`. -/
theorem IsWeakRetractOf.radiusCaptureNumber_le {H : SimpleGraph W} {G : SimpleGraph V}
    (hret : IsWeakRetractOf H G) : radiusCaptureNumber H ≤ radiusCaptureNumber G := by
  refine le_sInf ?_; rintro n ⟨k, hwin, rfl⟩
  exact radiusCaptureNumber_le_of_isRadiusCaptureWin (hret.isRadiusCaptureWin hwin)

/-- First-coordinate projection of a step-or-stay move in `G □ H`. -/
theorem isStepOrStay_fst_of_boxProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h : (G □ H).IsStepOrStay x y) : G.IsStepOrStay x.1 y.1 := by
  rcases h with rfl | hadj
  · exact G.isStepOrStay_refl _
  · rcases boxProd_adj.mp hadj with ⟨hG, _⟩ | ⟨_, hfst⟩
    · exact IsStepOrStay.of_adj hG
    · rw [hfst]; exact G.isStepOrStay_refl _

/-- Second-coordinate projection of a step-or-stay move in `G □ H`. -/
theorem isStepOrStay_snd_of_boxProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h : (G □ H).IsStepOrStay x y) : H.IsStepOrStay x.2 y.2 := by
  rcases h with rfl | hadj
  · exact H.isStepOrStay_refl _
  · rcases boxProd_adj.mp hadj with ⟨_, hsnd⟩ | ⟨hH, _⟩
    · rw [hsnd]; exact H.isStepOrStay_refl _
    · exact IsStepOrStay.of_adj hH

/-- First-coordinate projection of a step-or-stay move in `G ⊠ H`. -/
theorem isStepOrStay_fst_of_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h : (G ⊠ H).IsStepOrStay x y) : G.IsStepOrStay x.1 y.1 :=
  h.elim (fun e ↦ e ▸ G.isStepOrStay_refl _) fun a ↦ (strongProd_adj.mp a).2.1

/-- Second-coordinate projection of a step-or-stay move in `G ⊠ H`. -/
theorem isStepOrStay_snd_of_strongProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h : (G ⊠ H).IsStepOrStay x y) : H.IsStepOrStay x.2 y.2 :=
  h.elim (fun e ↦ e ▸ H.isStepOrStay_refl _) fun a ↦ (strongProd_adj.mp a).2.2

/-- Characterization of step-or-stay moves in `G ⊠ H` as componentwise step-or-stay moves. -/
theorem isStepOrStay_strongProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G ⊠ H).IsStepOrStay x y ↔ G.IsStepOrStay x.1 y.1 ∧ H.IsStepOrStay x.2 y.2 := by
  refine ⟨fun h ↦ ⟨isStepOrStay_fst_of_strongProd h, isStepOrStay_snd_of_strongProd h⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr (strongProd_adj.mpr ⟨hxy, h1, h2⟩)

/-- First-coordinate projection of a step-or-stay move in `G.lexProd H`. -/
theorem isStepOrStay_fst_of_lexProd {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W}
    (h : (G.lexProd H).IsStepOrStay x y) : G.IsStepOrStay x.1 y.1 := by
  rcases h with rfl | hadj
  · exact G.isStepOrStay_refl _
  · rcases lexProd_adj.mp hadj with hG | ⟨hfst, _⟩
    · exact IsStepOrStay.of_adj hG
    · rw [hfst]; exact G.isStepOrStay_refl _

private lemma isStepOrStay_boxProd_left {G : SimpleGraph V} {H : SimpleGraph W} {g g' : V}
    (h : W) (hg : G.IsStepOrStay g g') : (G □ H).IsStepOrStay (g, h) (g', h) :=
  hg.elim (fun e ↦ e ▸ (G □ H).isStepOrStay_refl _)
    fun a ↦ IsStepOrStay.of_adj (boxProd_adj_left.mpr a)

private lemma isStepOrStay_boxProd_right {G : SimpleGraph V} {H : SimpleGraph W} (g : V)
    {h h' : W} (hh : H.IsStepOrStay h h') : (G □ H).IsStepOrStay (g, h) (g, h') :=
  hh.elim (fun e ↦ e ▸ (G □ H).isStepOrStay_refl _)
    fun a ↦ IsStepOrStay.of_adj (boxProd_adj_right.mpr a)

/-- Left-layer step-or-stay lift in `G.lexProd H`. -/
theorem isStepOrStay_lexProd_left {G : SimpleGraph V} {H : SimpleGraph W} {g g' : V}
    (h : W) (hg : G.IsStepOrStay g g') : (G.lexProd H).IsStepOrStay (g, h) (g', h) :=
  hg.elim (fun e ↦ e ▸ (G.lexProd H).isStepOrStay_refl _)
    fun a ↦ IsStepOrStay.of_adj (lexProd_adj.mpr (Or.inl a))

/-- Fiber step-or-stay lift in `G.lexProd H`. -/
theorem isStepOrStay_lexProd_right {G : SimpleGraph V} {H : SimpleGraph W} (g : V)
    {h h' : W} (hh : H.IsStepOrStay h h') : (G.lexProd H).IsStepOrStay (g, h) (g, h') :=
  hh.elim (fun e ↦ e ▸ (G.lexProd H).isStepOrStay_refl _)
    fun a ↦ IsStepOrStay.of_adj (lexProd_adj.mpr (Or.inr ⟨rfl, a⟩))

/-- Every step-or-stay pair has extended graph distance at most `1`. -/
theorem edist_le_one_of_isStepOrStay {G : SimpleGraph V} {x y : V}
    (h : G.IsStepOrStay x y) : G.edist x y ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]; exact h.elim Or.inr Or.inl

/-- When `W` is nonempty, `G` is a weak retract of `G □ H` via a `G`-layer and `Prod.fst`. -/
theorem isWeakRetractOf_boxProd_left [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWeakRetractOf G (G □ H) :=
  ⟨G.boxProdLeft H (Classical.arbitrary W), Prod.fst,
    fun _ _ h ↦ isStepOrStay_fst_of_boxProd h, fun _ ↦ rfl⟩

/-- When `V` is nonempty, `H` is a weak retract of `G □ H` via an `H`-layer and `Prod.snd`. -/
theorem isWeakRetractOf_boxProd_right [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWeakRetractOf H (G □ H) :=
  ⟨G.boxProdRight H (Classical.arbitrary V), Prod.snd,
    fun _ _ h ↦ isStepOrStay_snd_of_boxProd h, fun _ ↦ rfl⟩

/-- When `W` is nonempty, `G` is a weak retract of `G ⊠ H` via a `G`-layer and `Prod.fst`. -/
theorem isWeakRetractOf_strongProd_left [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWeakRetractOf G (G ⊠ H) :=
  ⟨PaperLib.SimpleGraph.strongProdLeft G H (Classical.arbitrary W), Prod.fst,
    fun _ _ h ↦ isStepOrStay_fst_of_strongProd h, fun _ ↦ rfl⟩

/-- When `V` is nonempty, `H` is a weak retract of `G ⊠ H` via an `H`-layer and `Prod.snd`. -/
theorem isWeakRetractOf_strongProd_right [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWeakRetractOf H (G ⊠ H) :=
  ⟨PaperLib.SimpleGraph.strongProdRight G H (Classical.arbitrary V), Prod.snd,
    fun _ _ h ↦ isStepOrStay_snd_of_strongProd h, fun _ ↦ rfl⟩

/-- When `W` is nonempty, `G` is a weak retract of `G.lexProd H` via a `G`-layer and
`Prod.fst`. -/
theorem isWeakRetractOf_lexProd_left [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsWeakRetractOf G (G.lexProd H) :=
  ⟨Embedding.lexProdBase G H (Classical.arbitrary W), Prod.fst,
    fun _ _ h ↦ isStepOrStay_fst_of_lexProd h, fun _ ↦ rfl⟩

/-- `Prod.fst` is not a graph homomorphism `(G □ H) →g G` whenever `V` is nonempty and `H` has an
edge, because fiber edges `(g, h₁) ~ (g, h₂)` collapse to `g`. -/
theorem not_isHom_fst_boxProd [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    {h₁ h₂ : W} (hh : H.Adj h₁ h₂) :
    ¬ ∃ f : G □ H →g G, (f : V × W → V) = Prod.fst := by
  rintro ⟨f, hf⟩
  obtain ⟨g⟩ := ‹Nonempty V›
  have hadj : G.Adj (f (g, h₁)) (f (g, h₂)) := f.map_rel (boxProd_adj_right.mpr hh)
  rw [hf] at hadj
  exact G.loopless.irrefl g hadj

/-- `Prod.snd` is not a graph homomorphism `(G □ H) →g H` whenever `W` is nonempty and `G` has an
edge. -/
theorem not_isHom_snd_boxProd [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} (hg : G.Adj g₁ g₂) :
    ¬ ∃ f : G □ H →g H, (f : V × W → W) = Prod.snd := by
  rintro ⟨f, hf⟩
  obtain ⟨h⟩ := ‹Nonempty W›
  have hadj : H.Adj (f (g₁, h)) (f (g₂, h)) := f.map_rel (boxProd_adj_left.mpr hg)
  rw [hf] at hadj
  exact H.loopless.irrefl h hadj

private lemma not_isRetractOf_fin_two_of_boxProd_fin_three {K : SimpleGraph (Fin 2 × Fin 3)}
    (hK : (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)) ≤ K) :
    ¬ IsRetractOf (⊤ : SimpleGraph (Fin 2)) K := by
  rintro ⟨_, f, _⟩
  have a01 : f (0, 0) ≠ f (0, 1) :=
    (top_adj ..).mp (f.map_rel (hK (boxProd_adj_right.mpr (by decide))))
  have a02 : f (0, 0) ≠ f (0, 2) :=
    (top_adj ..).mp (f.map_rel (hK (boxProd_adj_right.mpr (by decide))))
  have a12 : f (0, 1) ≠ f (0, 2) :=
    (top_adj ..).mp (f.map_rel (hK (boxProd_adj_right.mpr (by decide))))
  omega

/-- Strict `IsRetractOf` fails in general even for nontrivial connected factors `K₂, K₃`. -/
theorem not_isRetractOf_boxProd_left_fin_two_fin_three :
    ¬ IsRetractOf (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) :=
  not_isRetractOf_fin_two_of_boxProd_fin_three le_rfl

/-- Strict `IsRetractOf` fails for `K₂ ⊠ K₃` onto `K₂`. -/
theorem not_isRetractOf_strongProd_left_fin_two_fin_three :
    ¬ IsRetractOf (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 3))) :=
  not_isRetractOf_fin_two_of_boxProd_fin_three (boxProd_le_strongProd _ _)

/-- Strict `IsRetractOf` fails for `K₂ ∘ K₃` onto `K₂`. -/
theorem not_isRetractOf_lexProd_left_fin_two_fin_three :
    ¬ IsRetractOf (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 3))) :=
  not_isRetractOf_fin_two_of_boxProd_fin_three (boxProd_le_lexProd _ _)

end ProductBasics

/-! ### 2. Lemma `l:farEnough`: Counterexample on `K₁` and Repaired Versions -/

section FarEnough

/-- Every vertex in a nontrivial connected graph has at least one neighbor. -/
theorem exists_adj_of_nontrivial_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) : ∃ v : V, G.Adj u v := by
  obtain ⟨w, hne⟩ := exists_ne u
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

/-- **Erratum (`\label{l:farEnough}`, `main.tex:547-549`)**: literal statement fails for `K₁`
(`⊤ : SimpleGraph (Fin 1)`). -/
theorem not_exists_farEnough_sequences_top_fin_one :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      radiusCaptureNumber (⊤ : SimpleGraph (Fin 1)) = (0 : ℕ) ∧
      ¬ ∃ c r : ℕ → Fin 1,
        (∀ i : ℕ, (⊤ : SimpleGraph (Fin 1)).Adj (c i) (c (i + 1))) ∧
        (∀ i : ℕ, (⊤ : SimpleGraph (Fin 1)).Adj (r i) (r (i + 1))) ∧
        (∀ i : ℕ, ((0 + 1 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 1)).edist (c i) (r i)) ∧
        (∀ i : ℕ, (0 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 1)).edist (c (i + 1)) (r i)) := by
  refine ⟨connected_top, by simpa using (radiusCaptureNumber_top (V := Fin 1)), ?_⟩
  rintro ⟨c, _, hc, _⟩
  exact (⊤ : SimpleGraph (Fin 1)).loopless.irrefl (c 0)
    (Subsingleton.elim (c 1) (c 0) ▸ hc 0)

/-- The interactive evasion-invariant version of `\label{l:farEnough}` likewise fails on `K₁`. -/
theorem not_exists_evasion_invariant_top_fin_one :
    ¬ ∃ I : Fin 1 → Fin 1 → Prop,
      (∀ c₁ : Fin 1, ∃ r₁ : Fin 1, I c₁ r₁) ∧
      (∀ c r : Fin 1, I c r → ((0 + 1 : ℕ) : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 1)).edist c r) ∧
      (∀ c r c' : Fin 1, I c r → (⊤ : SimpleGraph (Fin 1)).IsStepOrStay c c' →
        (0 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 1)).edist c' r ∧
          ∃ r' : Fin 1, (⊤ : SimpleGraph (Fin 1)).IsStepOrStay r r' ∧ I c' r') := by
  rintro ⟨I, hinit, hdist, _⟩
  obtain ⟨r₁, hr₁⟩ := hinit 0
  have hd := hdist 0 r₁ hr₁; rw [Subsingleton.elim r₁ 0, edist_self] at hd; simp at hd

private lemma exists_adj_pair_ge_of_not_win {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) (hnot : ¬ IsRadiusCaptureWin G (k - 1)) :
    ∃ c₀ c₁ r₀ r₁ : V,
      G.Adj c₀ c₁ ∧ G.Adj r₀ r₁ ∧
        ((k + 1 : ℕ) : ℕ∞) ≤ G.edist c₀ r₀ ∧ ((k + 1 : ℕ) : ℕ∞) ≤ G.edist c₁ r₁ := by
  by_contra hnone
  have hno : ∀ c₀ c₁ r₀ r₁ : V,
      G.Adj c₀ c₁ → G.Adj r₀ r₁ → k + 1 ≤ G.dist c₀ r₀ → G.dist c₁ r₁ ≤ k := by
    intro c₀ c₁ r₀ r₁ hc hr hdist; by_contra! hgt
    exact hnone ⟨c₀, c₁, r₀, r₁, hc, hr,
      by rw [← (hG c₀ r₀).coe_dist_eq_edist, Nat.cast_le]; exact hdist,
      by rw [← (hG c₁ r₁).coe_dist_eq_edist, Nat.cast_le]; omega⟩
  have hwin_d : ∀ d : ℕ, ∀ c r : V, G.dist c r = d → CopTurnRadiusCaptures G (k - 1) c r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro c r hdist
      rcases le_or_gt d (k - 1) with hle | hgt
      · refine .caught ?_; rw [← (hG c r).coe_dist_eq_edist, hdist, Nat.cast_le]; exact hle
      · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c r
        rw [hdist] at hp
        cases p with
        | nil => simp at hp; omega
        | @cons _ c₁ _ hc₁ q =>
          rcases eq_or_lt_of_le (show k ≤ d by omega) with rfl | hgt'
          · refine .copWin (IsStepOrStay.of_adj hc₁) ?_
            have hq : q.length ≤ k - 1 := by rw [Walk.length_cons] at hp; omega
            exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)
          · rcases lt_or_ge d (k + 3) with hlt3 | hge3
            · refine .step (IsStepOrStay.of_adj hc₁) fun r' hr' ↦ ?_
              rcases hr' with rfl | hr_adj
              · have hc₁r : G.dist c₁ r ≤ d - 1 := by
                  have hle : G.edist c₁ r ≤ ((q.length : ℕ) : ℕ∞) := SimpleGraph.edist_le q
                  rw [← (hG c₁ r).coe_dist_eq_edist, Nat.cast_le] at hle
                  rw [Walk.length_cons] at hp; omega
                exact ih (G.dist c₁ r) (by omega) c₁ r rfl
              · have hc₁r' := hno c c₁ r r' hc₁ hr_adj (by omega)
                exact ih (G.dist c₁ r') (by omega) c₁ r' rfl
            · have hqnot : ¬ q.Nil := fun hnil ↦ by
                rw [Walk.length_cons, hnil.length_eq_zero] at hp; omega
              have hr₁ : G.Adj r q.penultimate := (q.adj_penultimate hqnot).symm
              have hc₁r₁ := hno c c₁ r q.penultimate hc₁ hr₁ (by omega)
              have htri : G.dist c r ≤
                  G.dist c c₁ + G.dist c₁ q.penultimate + G.dist q.penultimate r :=
                (hG.dist_triangle (u := c) (v := q.penultimate) (w := r)).trans
                  (Nat.add_le_add_right
                    (hG.dist_triangle (u := c) (v := c₁) (w := q.penultimate)) _)
              rw [dist_eq_one_iff_adj.mpr hc₁, dist_eq_one_iff_adj.mpr hr₁.symm] at htri
              omega
  obtain ⟨c₀⟩ := hG.nonempty
  exact hnot ⟨c₀, fun r₁ ↦ hwin_d (G.dist c₀ r₁) c₀ r₁ rfl⟩

/-- **Repaired Lemma (`\label{l:farEnough}`, strict-edge sequences)**: for any nontrivial
connected graph `G` with `radiusCaptureNumber G = (k : ℕ∞)`, there exist walks `c, r : ℕ → V`
with strict edges at every step, `G.edist (c i) (r i) ≥ k + 1`, and
`G.edist (c (i + 1)) (r i) ≥ k` for all `i : ℕ`. -/
theorem exists_farEnough_sequences_of_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hrc : radiusCaptureNumber G = (k : ℕ∞)) :
    ∃ c r : ℕ → V,
      (∀ i : ℕ, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : ℕ, G.Adj (r i) (r (i + 1))) ∧
      (∀ i : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ G.edist (c i) (r i)) ∧
      (∀ i : ℕ, (k : ℕ∞) ≤ G.edist (c (i + 1)) (r i)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨u⟩ := hG.nonempty
    obtain ⟨v, hadj⟩ := exists_adj_of_nontrivial_connected hG u
    refine ⟨fun i ↦ if Even i then u else v, fun i ↦ if Even i then v else u,
      fun i ↦ by by_cases hi : Even i <;> simp [hi, Nat.even_add_one, hadj, hadj.symm],
      fun i ↦ by by_cases hi : Even i <;> simp [hi, Nat.even_add_one, hadj, hadj.symm],
      fun i ↦ by by_cases hi : Even i <;>
        simp [hi, Order.one_le_iff_pos, G.edist_pos_of_ne hadj.ne, G.edist_pos_of_ne hadj.symm.ne],
      fun _ ↦ zero_le⟩
  · have hnot : ¬ IsRadiusCaptureWin G (k - 1) := by
      rw [← lt_radiusCaptureNumber_iff, hrc, Nat.cast_lt]; omega
    obtain ⟨c₀, c₁, r₀, r₁, hc, hr, hd₀, hd₁⟩ := exists_adj_pair_ge_of_not_win hG hk hnot
    let c : ℕ → V := fun i ↦ if Even i then c₀ else c₁
    let r : ℕ → V := fun i ↦ if Even i then r₀ else r₁
    have hcd : ∀ i : ℕ, G.Adj (c i) (c (i + 1)) := fun i ↦ by
      by_cases hi : Even i <;> simp [c, hi, Nat.even_add_one, hc, hc.symm]
    have hrd : ∀ i : ℕ, G.Adj (r i) (r (i + 1)) := fun i ↦ by
      by_cases hi : Even i <;> simp [r, hi, Nat.even_add_one, hr, hr.symm]
    have hcr : ∀ i : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ G.edist (c i) (r i) := fun i ↦ by
      by_cases hi : Even i <;> [simpa [c, r, hi] using hd₀; simpa [c, r, hi] using hd₁]
    refine ⟨c, r, hcd, hrd, hcr, fun i ↦ ?_⟩
    have htri := (hcr i).trans (G.edist_triangle (v := c (i + 1)))
    rw [edist_eq_one_iff_adj.mpr (hcd i), ← (hG (c (i + 1)) (r i)).coe_dist_eq_edist] at htri
    norm_cast at htri
    rw [← (hG (c (i + 1)) (r i)).coe_dist_eq_edist, Nat.cast_le]; omega

/-- **Repaired interactive Lemma (`\label{l:farEnough}`, evasion invariant)**: for any nontrivial
connected graph `G` with `(k : ℕ∞) ≤ radiusCaptureNumber G`, there exists an invariant `I`
maintaining `G.edist c r ≥ k + 1` after robber moves and `G.edist c' r ≥ k` after cop moves. -/
theorem exists_evasion_invariant_of_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hrc : (k : ℕ∞) ≤ radiusCaptureNumber G) :
    ∃ I : V → V → Prop,
      (∀ c₁ : V, ∃ r₁ : V, I c₁ r₁) ∧
      (∀ c r : V, I c r → ((k + 1 : ℕ) : ℕ∞) ≤ G.edist c r) ∧
      (∀ c r c' : V, I c r → G.IsStepOrStay c c' →
        (k : ℕ∞) ≤ G.edist c' r ∧ ∃ r' : V, G.IsStepOrStay r r' ∧ I c' r') := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun c r ↦ c ≠ r, fun c₁ ↦ let ⟨r₁, hr₁⟩ := exists_ne c₁; ⟨r₁, hr₁.symm⟩,
      fun c r hne ↦ by simpa using Order.one_le_iff_pos.mpr (G.edist_pos_of_ne hne),
      fun c r c' _ _ ↦ ⟨zero_le, ?_⟩⟩
    by_cases hc'r : c' = r
    · obtain ⟨r', hr'⟩ := exists_adj_of_nontrivial_connected hG r
      exact ⟨r', IsStepOrStay.of_adj hr', hc'r ▸ hr'.ne⟩
    · exact ⟨r, G.isStepOrStay_refl r, hc'r⟩
  · have hnot : ¬ IsRadiusCaptureWin G (k - 1) := by
      rw [← lt_radiusCaptureNumber_iff]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hrc
    let I : V → V → Prop := fun c r ↦ ¬ CopTurnRadiusCaptures G (k - 1) c r
    have hinit : ∀ c₁ : V, ∃ r₁ : V, I c₁ r₁ := fun c₁ ↦ by
      by_contra hall; dsimp only [I] at hall; push Not at hall; exact hnot ⟨c₁, hall⟩
    have hdist : ∀ c r : V, I c r → ((k + 1 : ℕ) : ℕ∞) ≤ G.edist c r := fun c r hI ↦ by
      by_contra hlt
      rw [not_le, ← (hG c r).coe_dist_eq_edist, Nat.cast_lt] at hlt
      apply hI; obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c r
      cases p with
      | nil => exact .caught (by simp)
      | @cons _ c' _ hc' q =>
        have hq : q.length ≤ k - 1 := by rw [Walk.length_cons] at hp; omega
        exact .copWin (IsStepOrStay.of_adj hc')
          ((SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq))
    refine ⟨I, hinit, hdist, fun c r c' hI hc' ↦ ⟨?_, ?_⟩⟩
    · have hle := ((hdist c r hI).trans G.edist_triangle).trans
        (add_le_add (edist_le_one_of_isStepOrStay hc') le_rfl)
      rw [← (hG c' r).coe_dist_eq_edist] at hle; norm_cast at hle
      rw [← (hG c' r).coe_dist_eq_edist, Nat.cast_le]; omega
    · by_contra hall; dsimp only [I] at hall; push Not at hall; exact hI (.step hc' hall)

end FarEnough

/-! ### 3. Cartesian Product Bounds and Hamming Graphs -/

section CartesianProduct

variable {V W : Type*}

private lemma radiusCaptureNumber_boxProd_le_left {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    radiusCaptureNumber (G □ H) ≤ G.radius + radiusCaptureNumber H := by
  by_cases hrad : G.radius = ⊤
  · simp [hrad]
  · by_cases hrc : radiusCaptureNumber H = ⊤
    · simp [hrc]
    · have : Nonempty V := hG.nonempty
      obtain ⟨g₀, hg₀⟩ := G.exists_eccent_eq_radius
      obtain ⟨h₁, hh₁⟩ := isRadiusCaptureWin_toNat hrc
      set R : ℕ := G.radius.toNat; set ℓ : ℕ := (radiusCaptureNumber H).toNat
      have hR : (R : ℕ∞) = G.radius := ENat.natCast_toNat hrad
      have hℓ : (ℓ : ℕ∞) = radiusCaptureNumber H := ENat.natCast_toNat hrc
      rw [← hR, ← hℓ, ← Nat.cast_add, radiusCaptureNumber_le_iff]
      refine ⟨(g₀, h₁), fun ⟨g', h'⟩ ↦ ?_⟩
      suffices ∀ h v : W, CopTurnRadiusCaptures H ℓ h v →
          ∀ g : V, CopTurnRadiusCaptures (G □ H) (R + ℓ) (g₀, h) (g, v) from
        this h₁ h' (hh₁ h') g'
      intro h v hcap
      have hgd : ∀ g : V, G.edist g₀ g ≤ R := fun g ↦ by rw [hR, ← hg₀]; exact G.edist_le_eccent
      induction hcap with
      | @caught h v hd =>
        intro g
        exact .caught (by rw [edist_boxProd, Nat.cast_add]; exact add_le_add (hgd g) hd)
      | @copWin h v h' hh' hd =>
        intro g
        refine .copWin (isStepOrStay_boxProd_right g₀ hh') ?_
        rw [edist_boxProd, Nat.cast_add]; exact add_le_add (hgd g) hd
      | @step h v h' hh' _ ih =>
        intro g
        refine .step (isStepOrStay_boxProd_right g₀ hh') fun ⟨g'', v'⟩ hrob ↦ ?_
        exact ih v' (isStepOrStay_snd_of_boxProd hrob) g''

/-- **Theorem (i)**: for any connected graphs `G` and `H`,
`rc(G □ H) ≤ min (rad(G) + rc(H)) (rad(H) + rc(G))`. -/
theorem radiusCaptureNumber_boxProd_le {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    radiusCaptureNumber (G □ H) ≤
      min (G.radius + radiusCaptureNumber H) (H.radius + radiusCaptureNumber G) := by
  refine le_min (radiusCaptureNumber_boxProd_le_left hG) ?_
  rw [Iso.radiusCaptureNumber_eq (SimpleGraph.boxProdComm G H)]
  exact radiusCaptureNumber_boxProd_le_left hH

/-- **Erratum (`\label{thm:Cartesian}` (ii), `main.tex:558`)**: `rc(K₁ □ K₂) = 0 < 1 = 0 + 0 + 1`.
-/
theorem radiusCaptureNumber_boxProd_top_fin_one_lt :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 2))) = 0 ∧
      radiusCaptureNumber (⊤ : SimpleGraph (Fin 1)) +
          radiusCaptureNumber (⊤ : SimpleGraph (Fin 2)) + 1 = 1 ∧
      radiusCaptureNumber ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 2))) <
        radiusCaptureNumber (⊤ : SimpleGraph (Fin 1)) +
          radiusCaptureNumber (⊤ : SimpleGraph (Fin 2)) + 1 := by
  have hrc :
      radiusCaptureNumber ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 2))) = 0 := by
    rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, radiusCaptureNumber_le_iff]
    refine ⟨(0, 0), fun ⟨g, h⟩ ↦ ?_⟩
    obtain rfl : g = 0 := Subsingleton.elim g 0
    by_cases hh : h = 0
    · subst hh; exact .caught (by simp)
    · have hadj : ((⊤ : SimpleGraph (Fin 1)) □ (⊤ : SimpleGraph (Fin 2))).Adj (0, 0) (0, h) :=
        boxProd_adj_right.mpr (Ne.symm hh)
      exact .copWin (IsStepOrStay.of_adj hadj) (by simp)
  have hsum :
      radiusCaptureNumber (⊤ : SimpleGraph (Fin 1)) +
        radiusCaptureNumber (⊤ : SimpleGraph (Fin 2)) + 1 = 1 := by
    rw [radiusCaptureNumber_top, radiusCaptureNumber_top]; simp
  refine ⟨hrc, hsum, ?_⟩
  rw [hrc, hsum]
  exact zero_lt_one

/-- **Theorem (ii), repaired**: for nontrivial connected graphs `G` and
`H`, `rc(G) + rc(H) + 1 ≤ rc(G □ H)`. -/
theorem le_radiusCaptureNumber_boxProd [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    radiusCaptureNumber G + radiusCaptureNumber H + 1 ≤ radiusCaptureNumber (G □ H) := by
  have : Nonempty V := hG.nonempty; have : Nonempty W := hH.nonempty
  by_cases hGtop : radiusCaptureNumber G = ⊤
  · have htop : radiusCaptureNumber (G □ H) = ⊤ :=
      eq_top_iff.mpr (hGtop ▸ (isWeakRetractOf_boxProd_left G H).radiusCaptureNumber_le)
    simp [hGtop, htop]
  · by_cases hHtop : radiusCaptureNumber H = ⊤
    · have htop : radiusCaptureNumber (G □ H) = ⊤ :=
        eq_top_iff.mpr (hHtop ▸ (isWeakRetractOf_boxProd_right G H).radiusCaptureNumber_le)
      simp [hHtop, htop]
    · set k : ℕ := (radiusCaptureNumber G).toNat; set ℓ : ℕ := (radiusCaptureNumber H).toNat
      have hk : (k : ℕ∞) = radiusCaptureNumber G := ENat.natCast_toNat hGtop
      have hℓ : (ℓ : ℕ∞) = radiusCaptureNumber H := ENat.natCast_toNat hHtop
      rw [← hk, ← hℓ, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
      refine succ_le_radiusCaptureNumber_iff.mpr ?_
      obtain ⟨IG, hGinit, hGdist, hGstep⟩ := exists_evasion_invariant_of_nontrivial hG hk.le
      obtain ⟨IH, hHinit, hHdist, hHstep⟩ := exists_evasion_invariant_of_nontrivial hH hℓ.le
      let I : V × W → V × W → Prop := fun p q ↦ IG p.1 q.1 ∧ IH p.2 q.2
      have hnot_le : ∀ {g u : V} {h v : W},
          ((k + 1 : ℕ) : ℕ∞) ≤ G.edist g u → ((ℓ + 1 : ℕ) : ℕ∞) ≤ H.edist h v →
          ¬ (G □ H).edist (g, h) (u, v) ≤ ((k + ℓ : ℕ) : ℕ∞) := fun hg hh hd ↦ by
        rw [edist_boxProd] at hd
        have hadd := (add_le_add hg hh).trans hd; norm_cast at hadd; omega
      refine not_isRadiusCaptureWin_of_invariant I
        (fun ⟨g₁, h₁⟩ ↦
          let ⟨u₁, hu₁⟩ := hGinit g₁; let ⟨v₁, hv₁⟩ := hHinit h₁; ⟨(u₁, v₁), hu₁, hv₁⟩)
        (fun ⟨g, h⟩ ⟨u, v⟩ ⟨hgu, hhv⟩ ↦ hnot_le (hGdist g u hgu) (hHdist h v hhv)) ?_
      rintro ⟨g, h⟩ ⟨u, v⟩ ⟨g', h'⟩ ⟨hgu, hhv⟩ hstep
      rcases hstep with heq | hadj
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hnot_le (hGdist g u hgu) (hHdist h v hhv),
          (u, v), (G □ H).isStepOrStay_refl _, hgu, hhv⟩
      · rcases boxProd_adj.mp hadj with ⟨hg_adj, hh_eq⟩ | ⟨hh_adj, hg_eq⟩
        · dsimp only at hh_eq; subst hh_eq
          obtain ⟨hk', u', hu', hu'I⟩ := hGstep g u g' hgu (IsStepOrStay.of_adj hg_adj)
          refine ⟨fun hd ↦ ?_, (u', v), isStepOrStay_boxProd_left v hu', hu'I, hhv⟩
          rw [edist_boxProd] at hd
          have hadd := (add_le_add hk' (hHdist h v hhv)).trans hd; norm_cast at hadd; omega
        · dsimp only at hg_eq; subst hg_eq
          obtain ⟨hℓ', v', hv', hv'I⟩ := hHstep h v h' hhv (IsStepOrStay.of_adj hh_adj)
          refine ⟨fun hd ↦ ?_, (u, v'), isStepOrStay_boxProd_right u hv', hgu, hv'I⟩
          rw [edist_boxProd] at hd
          have hadd := (add_le_add (hGdist g u hgu) hℓ').trans hd; norm_cast at hadd; omega

/-- **Equality corollary (`main.tex:570`, left factor)**: if `G` and `H` are nontrivial connected
graphs and `rc(G) = rad(G) - 1`, then `rc(G □ H) = rc(G) + rc(H) + 1`. -/
theorem radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (heq : radiusCaptureNumber G = G.radius - 1) :
    radiusCaptureNumber (G □ H) = radiusCaptureNumber G + radiusCaptureNumber H + 1 := by
  by_cases hrad : G.radius = ⊤
  · have hGtop : radiusCaptureNumber G = ⊤ := by simp [heq, hrad]
    have hlo := le_radiusCaptureNumber_boxProd hG hH
    rw [hGtop, top_add, top_add, top_le_iff] at hlo; simp [hlo, hGtop]
  · have hne0 : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
    set R : ℕ := G.radius.toNat
    have hR : (R : ℕ∞) = G.radius := ENat.natCast_toNat hrad
    have hR1 : 1 ≤ R := by
      have hz : R ≠ 0 := fun h ↦ hne0 (by rw [← hR, h, Nat.cast_zero]); omega
    have hG_add : radiusCaptureNumber G + 1 = G.radius := by
      rw [heq, ← hR, ← Nat.cast_one, ← ENat.natCast_sub, ← Nat.cast_add, Nat.sub_add_cancel hR1]
    refine le_antisymm ?_ (le_radiusCaptureNumber_boxProd hG hH)
    calc radiusCaptureNumber (G □ H) ≤ G.radius + radiusCaptureNumber H :=
        (radiusCaptureNumber_boxProd_le hG hH).trans (min_le_left _ _)
      _ = radiusCaptureNumber G + radiusCaptureNumber H + 1 := by rw [← hG_add, add_right_comm]

/-- **Equality corollary (`main.tex:570`, right factor)**: if `G` and `H` are nontrivial connected
graphs and `rc(H) = rad(H) - 1`, then `rc(G □ H) = rc(G) + rc(H) + 1`. -/
theorem radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one_right [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (heq : radiusCaptureNumber H = H.radius - 1) :
    radiusCaptureNumber (G □ H) = radiusCaptureNumber G + radiusCaptureNumber H + 1 := by
  rw [Iso.radiusCaptureNumber_eq (SimpleGraph.boxProdComm G H),
    radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one hH hG heq,
    add_comm (radiusCaptureNumber H)]

private def boxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨g₁, h₁⟩; rcases y with ⟨g₂, h₂⟩
    simp [boxProd_adj, e₁.map_adj_iff, e₂.map_adj_iff]

/-- **Erratum (`main.tex:572-574`)**: `rc(H(2, 1)) = 0 ≠ 1`. -/
theorem radiusCaptureNumber_uniformHammingGraph_two_one_ne :
    radiusCaptureNumber (uniformHammingGraph 2 1) = 0 ∧
      radiusCaptureNumber (uniformHammingGraph 2 1) ≠ (1 : ℕ∞) := by
  have h0 : radiusCaptureNumber (uniformHammingGraph 2 1) = 0 :=
    radiusCaptureNumber_of_subsingleton _
  refine ⟨h0, ?_⟩; rw [h0]; decide

/-- **Hamming graph corollary (`main.tex:572-574`), repaired**: for `(1 ≤ d ∧ 2 ≤ q)` or
`(d = 1 ∧ 1 ≤ q)`, `radiusCaptureNumber (uniformHammingGraph d q) = ((d - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_uniformHammingGraph {d q : ℕ}
    (hdq : (1 ≤ d ∧ 2 ≤ q) ∨ (d = 1 ∧ 1 ≤ q)) :
    radiusCaptureNumber (uniformHammingGraph d q) = ((d - 1 : ℕ) : ℕ∞) := by
  rcases hdq with ⟨hd, hq⟩ | ⟨rfl, hq⟩
  · induction d, hd using Nat.le_induction with
    | base =>
      have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      let e : uniformHammingGraph 1 q ≃g (⊤ : SimpleGraph (Fin q)) :=
        hammingGraphUniqueIsoTop (Fin 1) (Fin q)
      rw [Iso.radiusCaptureNumber_eq e, radiusCaptureNumber_top]; rfl
    | succ d hd ih =>
      have : Nontrivial (Fin q) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
      have : Nontrivial (Fin d → Fin q) :=
        ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨1, by omega⟩, fun h ↦ by
          have h0 := congrFun h ⟨0, by omega⟩; simp [Fin.ext_iff] at h0⟩⟩
      let eTop : uniformHammingGraph 1 q ≃g (⊤ : SimpleGraph (Fin q)) :=
        hammingGraphUniqueIsoTop (Fin 1) (Fin q)
      let eBox : uniformHammingGraph (d + 1) q ≃g
          (⊤ : SimpleGraph (Fin q)) □ uniformHammingGraph d q :=
        ((hammingGraphCongr (finCongr (Nat.add_comm d 1)) (Equiv.refl (Fin q))).trans
          (uniformHammingGraphAddIsoBoxProd 1 d q)).trans (boxProdCongr eTop Iso.refl)
      rw [Iso.radiusCaptureNumber_eq eBox]
      have heqTop : radiusCaptureNumber (⊤ : SimpleGraph (Fin q)) =
          (⊤ : SimpleGraph (Fin q)).radius - 1 := by
        rw [radiusCaptureNumber_top, radius_top]; simp
      rw [radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one connected_top
        (connected_uniformHammingGraph d (by omega)) heqTop,
        radiusCaptureNumber_top, zero_add, ih, Nat.add_sub_cancel]
      norm_cast; omega
  · have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    let e : uniformHammingGraph 1 q ≃g (⊤ : SimpleGraph (Fin q)) :=
      hammingGraphUniqueIsoTop (Fin 1) (Fin q)
    rw [Iso.radiusCaptureNumber_eq e, radiusCaptureNumber_top]; rfl

end CartesianProduct

end Papers.arxiv_2502_10136
