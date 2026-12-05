module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis J. Diaz-Diaz, Isaías F.
   de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, Victoria
   Terrones-Segura, "Bikernels by monochromatic paths", arXiv:2503.11923 (v1),
   https://arxiv.org/abs/2503.11923. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11923.PathsCyclesProducts
public import PaperLib.Combinatorics.Digraph.BoxProduct

/-!
# Cartesian Products of Bicolored Digraphs, Paths, and Cycles

This module formalizes the Cartesian product results from the second half of Section 1.1
(`Paths, cycles and products`, `\label{Sec1}`) of *Bikernels by monochromatic paths* by Dennis J.
Diaz-Diaz, Isaías F. de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez,
and Victoria Terrones-Segura (`arXiv:2503.11923v1`), covering Definition 4, Theorem 2
(`\label{prodge}`), Figure 4 (`\label{c4}`), Theorem 3 (`\label{prodtray}`), Corollary 1
(`\label{monociclo}`), and Theorem 4 under standard Lean axioms:

1. **Cartesian box product of bicolored digraphs (Definition 4)**: binary `BicoloredDigraph.boxProd`
   reusing canonical `Digraph.boxProd`, proper-bicoloring and equivalence preservation, the
   `n`-ary product `bicoloredBoxProdPi`, and the `Fin 2` equivalence bridge
   `boxProd_iso_bicoloredBoxProdPi_fin2`.
2. **Product bikernel theorem (Theorem 2, `\label{prodge}`)**: `IsBikernel.boxProd`,
   `HasBikernel.boxProd`, and the finite-family generalizations `IsBikernel.bicoloredBoxProdPi`
   and `HasBikernel.bicoloredBoxProdPi`.
3. **Monochromatic cycle products (Figure 4, `\label{c4}`)**: `monochromaticCycle`, the general
   diagonal bikernel theorem for `2 ≤ n`, and the concrete `4 × 4` witness
   `fig4Digraph_isProperlyBicolored_and_isBikernel`.
4. **Products of directed paths (Theorem 3, `\label{prodtray}`)**: exact equivalence
   `(bicoloredBoxProdPi G).HasBikernel ↔ ∀ i, (G i).HasBikernel` for finite families of directed
   paths (`orientedPath_bicoloredBoxProdPi_hasBikernel_iff`), its `Fin n` specialization, its
   `Iso`-transferred form, and its binary `boxProd` corollary.
5. **Products of monochromatic and general directed cycles (Corollary 1, `\label{monociclo}`, and
   Theorem 4)**: `monochromaticCycle_boxProd_hasBikernel_iff` and
   `directedCycle_boxProd_hasBikernel_iff`, together with their `Iso`-transferred forms.

## Main declarations

- `Papers.«arxiv-2503.11923».BicoloredDigraph.boxProd`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsProperlyBicolored.boxProd`
- `Papers.«arxiv-2503.11923».bicoloredBoxProdPi`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsProperlyBicolored.bicoloredBoxProdPi`
- `Papers.«arxiv-2503.11923».boxProd_iso_bicoloredBoxProdPi_fin2`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel.boxProd`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.HasBikernel.boxProd`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel.bicoloredBoxProdPi`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.HasBikernel.bicoloredBoxProdPi`
- `Papers.«arxiv-2503.11923».monochromaticCycle`
- `Papers.«arxiv-2503.11923».monochromaticCycle_boxProd_isBikernel`
- `Papers.«arxiv-2503.11923».fig4Digraph_isProperlyBicolored_and_isBikernel`
- `Papers.«arxiv-2503.11923».orientedPath_bicoloredBoxProdPi_hasBikernel_iff`
- `Papers.«arxiv-2503.11923».orientedPath_boxProd_hasBikernel_iff`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsMonochromaticColor`
- `Papers.«arxiv-2503.11923».monochromaticCycle_boxProd_hasBikernel_iff`
- `Papers.«arxiv-2503.11923».directedCycle_boxProd_hasBikernel_iff`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`,
  lines 273–334, and `C4_2.pdf`).
- Section 1.1, Definition 4 (lines 274–284): `BicoloredDigraph.boxProd`, `bicoloredBoxProdPi`,
  `BicoloredDigraph.IsProperlyBicolored.boxProd`,
  `BicoloredDigraph.IsProperlyBicolored.bicoloredBoxProdPi`, `boxProd_iso_bicoloredBoxProdPi_fin2`.
- Section 1.1, Theorem 2 (`\label{prodge}`, lines 285–294): `BicoloredDigraph.IsBikernel.boxProd`,
  `BicoloredDigraph.HasBikernel.boxProd`, `BicoloredDigraph.IsBikernel.bicoloredBoxProdPi`,
  `BicoloredDigraph.HasBikernel.bicoloredBoxProdPi`.
- Section 1.1, Figure 4 (`\label{c4}`, lines 298–303, `C4_2.pdf`): `monochromaticCycle`,
  `monochromaticCycle_boxProd_isBikernel`, `fig4Digraph`, `fig4Bikernel`,
  `fig4Digraph_isProperlyBicolored_and_isBikernel`.
- Section 1.1, Theorem 3 (`\label{prodtray}`, lines 306–315):
  `orientedPath_bicoloredBoxProdPi_hasBikernel_iff`,
  `orientedPath_bicoloredBoxProdPi_fin_hasBikernel_iff`,
  `orientedPath_bicoloredBoxProdPi_hasBikernel_iff_of_iso`,
  `orientedPath_boxProd_hasBikernel_iff`, `orientedPath_boxProd_hasBikernel_iff_of_iso`.
- Section 1.1, Corollary 1 (`\label{monociclo}`, lines 318–320):
  `monochromaticCycle_boxProd_hasBikernel_iff`,
  `monochromaticCycle_boxProd_hasBikernel_iff_of_iso`.
- Section 1.1, Theorem 4 (lines 322–334): `BicoloredDigraph.IsMonochromaticColor`,
  `directedCycle_boxProd_hasBikernel_iff`, `directedCycle_boxProd_hasBikernel_iff_of_iso`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2503_11923

/-! ### 1. Definition 4: Binary and `n`-ary Cartesian Products of Bicolored Digraphs -/

namespace BicoloredDigraph

section BinaryBoxProd
variable {V W V' W' : Type*}

/-- Definition 4: the Cartesian box product of two bicolored digraphs `G` and `H`, coloring
`G`-arcs from `G` and `H`-arcs from `H` via `Digraph.boxProd`. -/
def boxProd (G : BicoloredDigraph V) (H : BicoloredDigraph W) : BicoloredDigraph (V × W) where
  arc1 := G.arc1.boxProd H.arc1
  arc2 := G.arc2.boxProd H.arc2

lemma boxProd_def (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    G.boxProd H = ⟨G.arc1.boxProd H.arc1, G.arc2.boxProd H.arc2⟩ := by
  unfold boxProd; rfl

@[simp] theorem boxProd_arc1 (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    (G.boxProd H).arc1 = G.arc1.boxProd H.arc1 := by
  unfold boxProd; rfl

@[simp] theorem boxProd_arc2 (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    (G.boxProd H).arc2 = G.arc2.boxProd H.arc2 := by
  unfold boxProd; rfl

@[simp] theorem boxProd_colorDigraph (G : BicoloredDigraph V) (H : BicoloredDigraph W)
    (c : ArcColor) :
    (G.boxProd H).colorDigraph c = (G.colorDigraph c).boxProd (H.colorDigraph c) := by
  cases c <;> simp

@[simp] theorem boxProd_toDigraph (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    (G.boxProd H).toDigraph = G.toDigraph.boxProd H.toDigraph := by
  ext p q
  simp only [toDigraph_adj, boxProd_arc1, boxProd_arc2, Digraph.boxProd_adj]
  tauto

/-- The Cartesian box product of two properly bicolored digraphs is properly bicolored whenever at
least one factor has a loopless underlying digraph. -/
theorem IsProperlyBicolored.boxProd {G : BicoloredDigraph V} {H : BicoloredDigraph W}
    (hG : G.IsProperlyBicolored) (hH : H.IsProperlyBicolored)
    (hloop : G.toDigraph.IsLoopless ∨ H.toDigraph.IsLoopless) :
    (G.boxProd H).IsProperlyBicolored := by
  rw [isProperlyBicolored_iff] at hG hH ⊢
  rintro p q ⟨h1, h2⟩
  simp only [boxProd_arc1, boxProd_arc2, Digraph.boxProd_adj] at h1 h2
  rcases h1 with ⟨ha1, hq2⟩ | ⟨hq1, hb1⟩ <;> rcases h2 with ⟨ha2, hp2⟩ | ⟨hp1, hb2⟩
  · exact hG ⟨ha1, ha2⟩
  · have hloopG : G.toDigraph.Adj p.1 p.1 :=
      (toDigraph_adj G p.1 p.1).mpr (.inl (hp1 ▸ ha1))
    have hloopH : H.toDigraph.Adj p.2 p.2 :=
      (toDigraph_adj H p.2 p.2).mpr (.inr (hq2 ▸ hb2))
    exact hloop.elim (fun h ↦ h.not_adj_self p.1 hloopG) (fun h ↦ h.not_adj_self p.2 hloopH)
  · have hloopG : G.toDigraph.Adj p.1 p.1 :=
      (toDigraph_adj G p.1 p.1).mpr (.inr (hq1 ▸ ha2))
    have hloopH : H.toDigraph.Adj p.2 p.2 :=
      (toDigraph_adj H p.2 p.2).mpr (.inl (hp2 ▸ hb1))
    exact hloop.elim (fun h ↦ h.not_adj_self p.1 hloopG) (fun h ↦ h.not_adj_self p.2 hloopH)
  · exact hH ⟨hb1, hb2⟩

/-- Swapping coordinates commutes with `BicoloredDigraph.boxProd` via `Equiv.prodComm`. -/
theorem boxProd_mapEquiv_prodComm (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    (G.boxProd H).mapEquiv (Equiv.prodComm V W) = H.boxProd G := by
  ext p q <;> simp [Digraph.mapEquiv_adj] <;> tauto

/-- `BicoloredDigraph.boxProd` is equivariant under vertex equivalences. -/
theorem mapEquiv_boxProd (G : BicoloredDigraph V) (H : BicoloredDigraph W)
    (e₁ : V ≃ V') (e₂ : W ≃ W') :
    (G.mapEquiv e₁).boxProd (H.mapEquiv e₂) =
      (G.boxProd H).mapEquiv (Equiv.prodCongr e₁ e₂) := by
  ext p q <;> simp [Digraph.mapEquiv_adj]

theorem boxProd_comm_hasBikernel_iff (G : BicoloredDigraph V) (H : BicoloredDigraph W) :
    (G.boxProd H).HasBikernel ↔ (H.boxProd G).HasBikernel := by
  rw [← boxProd_mapEquiv_prodComm G H, mapEquiv_hasBikernel_iff]

end BinaryBoxProd

end BicoloredDigraph

section NaryBoxProd

/-- The `n`-ary (arbitrary index family) Cartesian box product of bicolored digraphs `G i`. -/
def bicoloredBoxProdPi {ι : Type*} {V : ι → Type*} (G : ∀ i, BicoloredDigraph (V i)) :
    BicoloredDigraph (∀ i, V i) where
  arc1 := { Adj := fun x y ↦ ∃ i, (G i).arc1.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j }
  arc2 := { Adj := fun x y ↦ ∃ i, (G i).arc2.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j }

lemma bicoloredBoxProdPi_def {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) :
    bicoloredBoxProdPi G =
      ⟨⟨fun x y ↦ ∃ i, (G i).arc1.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j⟩,
        ⟨fun x y ↦ ∃ i, (G i).arc2.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j⟩⟩ := by
  unfold bicoloredBoxProdPi; rfl

@[simp] theorem bicoloredBoxProdPi_arc1_adj {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (x y : ∀ i, V i) :
    (bicoloredBoxProdPi G).arc1.Adj x y ↔
      ∃ i, (G i).arc1.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j := by
  unfold bicoloredBoxProdPi; rfl

@[simp] theorem bicoloredBoxProdPi_arc2_adj {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (x y : ∀ i, V i) :
    (bicoloredBoxProdPi G).arc2.Adj x y ↔
      ∃ i, (G i).arc2.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j := by
  unfold bicoloredBoxProdPi; rfl

@[simp] theorem bicoloredBoxProdPi_colorDigraph_adj {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (c : ArcColor) (x y : ∀ i, V i) :
    ((bicoloredBoxProdPi G).colorDigraph c).Adj x y ↔
      ∃ i, ((G i).colorDigraph c).Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j := by
  cases c <;> simp

theorem bicoloredBoxProdPi_toDigraph_adj {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (x y : ∀ i, V i) :
    (bicoloredBoxProdPi G).toDigraph.Adj x y ↔
      ∃ i, (G i).toDigraph.Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j := by
  simp only [BicoloredDigraph.toDigraph_adj, bicoloredBoxProdPi_arc1_adj,
    bicoloredBoxProdPi_arc2_adj]
  constructor
  · rintro (⟨i, hi, hrest⟩ | ⟨i, hi, hrest⟩)
    · exact ⟨i, .inl hi, hrest⟩
    · exact ⟨i, .inr hi, hrest⟩
  · rintro ⟨i, hi | hi, hrest⟩
    · exact .inl ⟨i, hi, hrest⟩
    · exact .inr ⟨i, hi, hrest⟩

theorem bicoloredBoxProdPi_adj_iff {ι : Type*} {V : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (c : ArcColor) (x y : ∀ i, V i) :
    ((bicoloredBoxProdPi G).colorDigraph c).Adj x y ↔
      ∃ i, ((G i).colorDigraph c).Adj (x i) (y i) ∧ ∀ j ≠ i, x j = y j :=
  bicoloredBoxProdPi_colorDigraph_adj G c x y

/-- The `n`-ary Cartesian box product is properly bicolored when every factor is properly
bicolored and loopless. -/
theorem BicoloredDigraph.IsProperlyBicolored.bicoloredBoxProdPi {ι : Type*} {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} (hprop : ∀ i, (G i).IsProperlyBicolored)
    (hloop : ∀ i, (G i).toDigraph.IsLoopless) :
    (bicoloredBoxProdPi G).IsProperlyBicolored := by
  rw [BicoloredDigraph.isProperlyBicolored_iff]
  rintro x y ⟨h1, h2⟩
  rw [bicoloredBoxProdPi_arc1_adj] at h1
  rw [bicoloredBoxProdPi_arc2_adj] at h2
  obtain ⟨i₁, hi₁, hrest₁⟩ := h1
  obtain ⟨i₂, hi₂, hrest₂⟩ := h2
  by_cases heq : i₁ = i₂
  · subst heq
    exact (BicoloredDigraph.isProperlyBicolored_iff (G i₁)).mp (hprop i₁) ⟨hi₁, hi₂⟩
  · have hloop_i : (G i₁).toDigraph.Adj (x i₁) (x i₁) :=
      (BicoloredDigraph.toDigraph_adj (G i₁) (x i₁) (x i₁)).mpr
        (.inl ((hrest₂ i₁ heq) ▸ hi₁))
    exact (hloop i₁).not_adj_self (x i₁) hloop_i

theorem bicoloredBoxProdPi_mapEquiv {ι : Type*} {V W : ι → Type*}
    (G : ∀ i, BicoloredDigraph (V i)) (e : ∀ i, V i ≃ W i) :
    bicoloredBoxProdPi (fun i ↦ (G i).mapEquiv (e i)) =
      (bicoloredBoxProdPi G).mapEquiv (Equiv.piCongrRight e) := by
  ext x y
  · simp only [bicoloredBoxProdPi_arc1_adj, BicoloredDigraph.mapEquiv_arc1, Digraph.mapEquiv_adj,
      Equiv.piCongrRight_symm_apply, Pi.map_apply]
    refine exists_congr fun i ↦ and_congr Iff.rfl ?_
    exact ⟨fun h j hj ↦ congrArg (e j).symm (h j hj),
      fun h j hj ↦ (e j).symm.injective (h j hj)⟩
  · simp only [bicoloredBoxProdPi_arc2_adj, BicoloredDigraph.mapEquiv_arc2, Digraph.mapEquiv_adj,
      Equiv.piCongrRight_symm_apply, Pi.map_apply]
    refine exists_congr fun i ↦ and_congr Iff.rfl ?_
    exact ⟨fun h j hj ↦ congrArg (e j).symm (h j hj),
      fun h j hj ↦ (e j).symm.injective (h j hj)⟩

/-- Canonical equivalence between `V 0 × V 1` and `(i : Fin 2) → V i`. -/
def fin2ProdEquiv (V : Fin 2 → Type*) : V 0 × V 1 ≃ (∀ i : Fin 2, V i) where
  toFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

@[simp] theorem fin2ProdEquiv_symm_apply {V : Fin 2 → Type*} (f : ∀ i : Fin 2, V i) :
    (fin2ProdEquiv V).symm f = (f 0, f 1) := by
  unfold fin2ProdEquiv; rfl

theorem boxProd_mapEquiv_bicoloredBoxProdPi_fin2 {V : Fin 2 → Type*}
    (G : ∀ i : Fin 2, BicoloredDigraph (V i)) :
    ((G 0).boxProd (G 1)).mapEquiv (fin2ProdEquiv V) = bicoloredBoxProdPi G := by
  ext x y
  · simp only [BicoloredDigraph.mapEquiv_arc1, Digraph.mapEquiv_adj,
      BicoloredDigraph.boxProd_arc1, Digraph.boxProd_adj, bicoloredBoxProdPi_arc1_adj,
      fin2ProdEquiv_symm_apply]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨0, h0, fun ⟨j, hj'⟩ hj ↦ by
          match j with | 0 => exact absurd rfl hj | 1 => exact h1 | _ + 2 => omega⟩
      · exact ⟨1, h1, fun ⟨j, hj'⟩ hj ↦ by
          match j with | 0 => exact h0 | 1 => exact absurd rfl hj | _ + 2 => omega⟩
    · rintro ⟨i, hi, hrest⟩
      fin_cases i
      · exact .inl ⟨hi, hrest 1 (by decide)⟩
      · exact .inr ⟨hrest 0 (by decide), hi⟩
  · simp only [BicoloredDigraph.mapEquiv_arc2, Digraph.mapEquiv_adj,
      BicoloredDigraph.boxProd_arc2, Digraph.boxProd_adj, bicoloredBoxProdPi_arc2_adj,
      fin2ProdEquiv_symm_apply]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨0, h0, fun ⟨j, hj'⟩ hj ↦ by
          match j with | 0 => exact absurd rfl hj | 1 => exact h1 | _ + 2 => omega⟩
      · exact ⟨1, h1, fun ⟨j, hj'⟩ hj ↦ by
          match j with | 0 => exact h0 | 1 => exact absurd rfl hj | _ + 2 => omega⟩
    · rintro ⟨i, hi, hrest⟩
      fin_cases i
      · exact .inl ⟨hi, hrest 1 (by decide)⟩
      · exact .inr ⟨hrest 0 (by decide), hi⟩

/-- Digraph isomorphism between the binary box product `(G 0).boxProd (G 1)` and the `Fin 2`
product `bicoloredBoxProdPi G`. -/
def boxProd_iso_bicoloredBoxProdPi_fin2 {V : Fin 2 → Type*}
    (G : ∀ i : Fin 2, BicoloredDigraph (V i)) :
    ((G 0).boxProd (G 1)).toDigraph.Iso (bicoloredBoxProdPi G).toDigraph where
  toEquiv := fin2ProdEquiv V
  map_rel_iff' {p q} := by
    have hmap : (((G 0).boxProd (G 1)).mapEquiv (fin2ProdEquiv V)).toDigraph =
        (bicoloredBoxProdPi G).toDigraph :=
      congrArg BicoloredDigraph.toDigraph (boxProd_mapEquiv_bicoloredBoxProdPi_fin2 G)
    have hadj := congrArg (fun D : Digraph (∀ i : Fin 2, V i) ↦
      D.Adj (fin2ProdEquiv V p) (fin2ProdEquiv V q)) hmap
    rw [BicoloredDigraph.mapEquiv_toDigraph, Digraph.mapEquiv_adj,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hadj
    exact (eq_iff_iff.mp hadj).symm

end NaryBoxProd

/-! ### 2. Theorem 2 (`\label{prodge}`): Bikernels of Cartesian Products -/

namespace BicoloredDigraph

section ProductBikernel
variable {V W : Type*}

private lemma reflTransGen_boxProd_fst {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W}
    (h : Relation.ReflTransGen (D₁.boxProd D₂).Adj p q) :
    Relation.ReflTransGen D₁.Adj p.1 q.1 := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    rw [Digraph.boxProd_adj] at hyz
    rcases hyz with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ih.tail h1
    · exact h1 ▸ ih

private lemma reflTransGen_boxProd_snd {D₁ : Digraph V} {D₂ : Digraph W} {p q : V × W}
    (h : Relation.ReflTransGen (D₁.boxProd D₂).Adj p q) :
    Relation.ReflTransGen D₂.Adj p.2 q.2 := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    rw [Digraph.boxProd_adj] at hyz
    rcases hyz with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 ▸ ih
    · exact ih.tail h2

private lemma reflTransGen_boxProd_left (D₁ : Digraph V) (D₂ : Digraph W)
    {x z : V} (y : W) (h : Relation.ReflTransGen D₁.Adj x z) :
    Relation.ReflTransGen (D₁.boxProd D₂).Adj (x, y) (z, y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    exact ih.tail ((Digraph.boxProd_adj D₁ D₂ (a, y) (b, y)).mpr (.inl ⟨hab, rfl⟩))

private lemma reflTransGen_boxProd_right (D₁ : Digraph V) (D₂ : Digraph W)
    (x : V) {y w : W} (h : Relation.ReflTransGen D₂.Adj y w) :
    Relation.ReflTransGen (D₁.boxProd D₂).Adj (x, y) (x, w) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    exact ih.tail ((Digraph.boxProd_adj D₁ D₂ (x, a) (x, b)).mpr (.inr ⟨rfl, hab⟩))

/-- Theorem 2 (`\label{prodge}`): if `K_G` is a bikernel of `G` and `K_H` is a bikernel of `H`,
then `K_G ×ˢ K_H` is a bikernel of `G.boxProd H`. -/
theorem IsBikernel.boxProd {G : BicoloredDigraph V} {H : BicoloredDigraph W}
    {K_G : Set V} {K_H : Set W} (hG : G.IsBikernel K_G) (hH : H.IsBikernel K_H) :
    (G.boxProd H).IsBikernel (K_G ×ˢ K_H) := by
  rw [isBikernel_iff] at hG hH ⊢
  rcases hG with ⟨⟨g₀, hg₀⟩, hindG, habsG, hdomG⟩
  rcases hH with ⟨⟨h₀, hh₀⟩, hindH, habsH, hdomH⟩
  refine ⟨⟨(g₀, h₀), ⟨hg₀, hh₀⟩⟩, ?_, ?_, ?_⟩
  · rw [isIndependentByMonochromaticPaths_iff_not_transGen]
    intro p hp q hq hne c htr
    simp only [boxProd_colorDigraph] at htr
    have h1 := reflTransGen_boxProd_fst htr.to_reflTransGen
    have h2 := reflTransGen_boxProd_snd htr.to_reflTransGen
    by_cases hpq1 : p.1 = q.1
    · have hpq2 : p.2 ≠ q.2 := fun h ↦ hne (Prod.ext hpq1 h)
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with heq | htr2
      · exact hpq2 heq.symm
      · exact (isIndependentByMonochromaticPaths_iff_not_transGen H K_H).mp hindH
          hp.2 hq.2 hpq2 c htr2
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with heq | htr1
      · exact hpq1 heq.symm
      · exact (isIndependentByMonochromaticPaths_iff_not_transGen G K_G).mp hindG
          hp.1 hq.1 hpq1 c htr1
  · rw [isAbsorbentColor1_iff_transGen]
    rintro ⟨x, y⟩ hxy
    have hx : ∃ g ∈ K_G, Relation.ReflTransGen G.arc1.Adj x g := by
      by_cases hxK : x ∈ K_G
      · exact ⟨x, hxK, .refl⟩
      · obtain ⟨g, hg, htr⟩ := (isAbsorbentColor1_iff_transGen G K_G).mp habsG hxK
        exact ⟨g, hg, htr.to_reflTransGen⟩
    have hy : ∃ h ∈ K_H, Relation.ReflTransGen H.arc1.Adj y h := by
      by_cases hyK : y ∈ K_H
      · exact ⟨y, hyK, .refl⟩
      · obtain ⟨h, hh, htr⟩ := (isAbsorbentColor1_iff_transGen H K_H).mp habsH hyK
        exact ⟨h, hh, htr.to_reflTransGen⟩
    obtain ⟨g, hg, hxg⟩ := hx
    obtain ⟨h, hh, hyh⟩ := hy
    have hne : (x, y) ≠ (g, h) := fun heq ↦ hxy (heq ▸ ⟨hg, hh⟩)
    have hr : Relation.ReflTransGen (G.boxProd H).arc1.Adj (x, y) (g, h) := by
      rw [boxProd_arc1]
      exact (reflTransGen_boxProd_left G.arc1 H.arc1 y hxg).trans
        (reflTransGen_boxProd_right G.arc1 H.arc1 g hyh)
    exact ⟨(g, h), ⟨hg, hh⟩,
      (Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm⟩
  · rw [isDominantColor2_iff_transGen]
    rintro ⟨x, y⟩ hxy
    have hx : ∃ p ∈ K_G, Relation.ReflTransGen G.arc2.Adj p x := by
      by_cases hxK : x ∈ K_G
      · exact ⟨x, hxK, .refl⟩
      · obtain ⟨p, hp, htr⟩ := (isDominantColor2_iff_transGen G K_G).mp hdomG hxK
        exact ⟨p, hp, htr.to_reflTransGen⟩
    have hy : ∃ q ∈ K_H, Relation.ReflTransGen H.arc2.Adj q y := by
      by_cases hyK : y ∈ K_H
      · exact ⟨y, hyK, .refl⟩
      · obtain ⟨q, hq, htr⟩ := (isDominantColor2_iff_transGen H K_H).mp hdomH hyK
        exact ⟨q, hq, htr.to_reflTransGen⟩
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨q, hq, hqy⟩ := hy
    have hne : (p, q) ≠ (x, y) := fun heq ↦ hxy (heq ▸ ⟨hp, hq⟩)
    have hr : Relation.ReflTransGen (G.boxProd H).arc2.Adj (p, q) (x, y) := by
      rw [boxProd_arc2]
      exact (reflTransGen_boxProd_left G.arc2 H.arc2 q hpx).trans
        (reflTransGen_boxProd_right G.arc2 H.arc2 x hqy)
    exact ⟨(p, q), ⟨hp, hq⟩,
      (Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm⟩

/-- Theorem 2 (`\label{prodge}`): if `G` and `H` both have a bikernel, then `G.boxProd H` has a
bikernel. -/
theorem HasBikernel.boxProd {G : BicoloredDigraph V} {H : BicoloredDigraph W}
    (hG : G.HasBikernel) (hH : H.HasBikernel) : (G.boxProd H).HasBikernel := by
  rw [hasBikernel_iff] at hG hH ⊢
  obtain ⟨K_G, hKG⟩ := hG
  obtain ⟨K_H, hKH⟩ := hH
  exact ⟨K_G ×ˢ K_H, hKG.boxProd hKH⟩

private lemma reflTransGen_bicoloredBoxProdPi_coord {ι : Type*} {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} {c : ArcColor} {x y : ∀ i, V i}
    (h : Relation.ReflTransGen ((bicoloredBoxProdPi G).colorDigraph c).Adj x y) (i : ι) :
    Relation.ReflTransGen ((G i).colorDigraph c).Adj (x i) (y i) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    rw [bicoloredBoxProdPi_colorDigraph_adj] at huv
    obtain ⟨k, hk, hrest⟩ := huv
    by_cases hik : i = k
    · subst hik; exact ih.tail hk
    · rw [← hrest i hik]; exact ih

private lemma reflTransGen_bicoloredBoxProdPi_update {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} (G : ∀ i, BicoloredDigraph (V i)) (c : ArcColor)
    (x : ∀ i, V i) (i : ι) {v : V i}
    (h : Relation.ReflTransGen ((G i).colorDigraph c).Adj (x i) v) :
    Relation.ReflTransGen ((bicoloredBoxProdPi G).colorDigraph c).Adj x
      (Function.update x i v) := by
  induction h with
  | refl => simpa using Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    refine ih.tail ?_
    rw [bicoloredBoxProdPi_colorDigraph_adj]
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · simpa using hab
    · simp [hj]

private lemma reflTransGen_bicoloredBoxProdPi_of_coords {ι : Type*} [Finite ι]
    {V : ι → Type*} (G : ∀ i, BicoloredDigraph (V i)) (c : ArcColor) {x y : ∀ i, V i}
    (h : ∀ i, Relation.ReflTransGen ((G i).colorDigraph c).Adj (x i) (y i)) :
    Relation.ReflTransGen ((bicoloredBoxProdPi G).colorDigraph c).Adj x y := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hs : ∀ s : Finset ι,
      Relation.ReflTransGen ((bicoloredBoxProdPi G).colorDigraph c).Adj x
        (fun i ↦ if i ∈ s then y i else x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | @insert a s has ih =>
      have hupd : (fun i ↦ if i ∈ insert a s then y i else x i) =
          Function.update (fun i ↦ if i ∈ s then y i else x i) a (y a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [hupd]
      refine ih.trans (reflTransGen_bicoloredBoxProdPi_update G c _ a ?_)
      simpa [has] using h a
  simpa using hs Finset.univ

/-- Theorem 2 (`\label{prodge}`), finite-family form: if each `B i` is a bikernel of `G i`, then
`Set.pi Set.univ B` is a bikernel of `bicoloredBoxProdPi G`. -/
theorem IsBikernel.bicoloredBoxProdPi {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} {B : ∀ i, Set (V i)}
    (hB : ∀ i, (G i).IsBikernel (B i)) :
    (bicoloredBoxProdPi G).IsBikernel (Set.pi Set.univ B) := by
  rw [isBikernel_iff]
  have hnonempty : (Set.pi Set.univ B).Nonempty := by
    let b₀ : ∀ i, V i := fun i ↦ ((isBikernel_iff _ _).mp (hB i)).1.choose
    refine ⟨b₀, fun i _ ↦ ((isBikernel_iff _ _).mp (hB i)).1.choose_spec⟩
  refine ⟨hnonempty, ?_, ?_, ?_⟩
  · rw [isIndependentByMonochromaticPaths_iff_not_transGen]
    intro x hx y hy hne c htr
    have hcoord : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hcoord
    have hr := reflTransGen_bicoloredBoxProdPi_coord htr.to_reflTransGen i
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | htr_i
    · exact hi heq.symm
    · have hind := ((isBikernel_iff _ _).mp (hB i)).2.1
      exact (isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp hind
        (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)) hi c htr_i
  · rw [isAbsorbentColor1_iff_transGen]
    intro x hx
    have hcoord : ∀ i, ∃ b ∈ B i, Relation.ReflTransGen (G i).arc1.Adj (x i) b := by
      intro i
      by_cases hxi : x i ∈ B i
      · exact ⟨x i, hxi, .refl⟩
      · have habs := ((isBikernel_iff _ _).mp (hB i)).2.2.1
        obtain ⟨b, hb, htr⟩ := (isAbsorbentColor1_iff_transGen _ _).mp habs hxi
        exact ⟨b, hb, htr.to_reflTransGen⟩
    choose b hb hreach using hcoord
    have hne : x ≠ b := fun heq ↦ hx fun i _ ↦ heq ▸ hb i
    have hr := reflTransGen_bicoloredBoxProdPi_of_coords G .one (x := x) (y := b) fun i ↦ by
      rw [colorDigraph_one]; exact hreach i
    rw [colorDigraph_one] at hr
    exact ⟨b, fun i _ ↦ hb i,
      (Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm⟩
  · rw [isDominantColor2_iff_transGen]
    intro x hx
    have hcoord : ∀ i, ∃ b ∈ B i, Relation.ReflTransGen (G i).arc2.Adj b (x i) := by
      intro i
      by_cases hxi : x i ∈ B i
      · exact ⟨x i, hxi, .refl⟩
      · have hdom := ((isBikernel_iff _ _).mp (hB i)).2.2.2
        obtain ⟨b, hb, htr⟩ := (isDominantColor2_iff_transGen _ _).mp hdom hxi
        exact ⟨b, hb, htr.to_reflTransGen⟩
    choose b hb hreach using hcoord
    have hne : b ≠ x := fun heq ↦ hx fun i _ ↦ heq ▸ hb i
    have hr := reflTransGen_bicoloredBoxProdPi_of_coords G .two (x := b) (y := x) fun i ↦ by
      rw [colorDigraph_two]; exact hreach i
    rw [colorDigraph_two] at hr
    exact ⟨b, fun i _ ↦ hb i,
      (Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm⟩

/-- Theorem 2 (`\label{prodge}`), finite-family existence form. -/
theorem HasBikernel.bicoloredBoxProdPi {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} (hG : ∀ i, (G i).HasBikernel) :
    (bicoloredBoxProdPi G).HasBikernel := by
  simp only [hasBikernel_iff] at hG ⊢
  choose B hB using hG
  exact ⟨Set.pi Set.univ B, IsBikernel.bicoloredBoxProdPi hB⟩

end ProductBikernel

end BicoloredDigraph

/-! ### 3. Monochromatic Cycles and Figure 4 (`\label{c4}`) -/

section MonochromaticCycles

/-- A bicolored directed cycle `C_n` in which every arc has color `c`. -/
def monochromaticCycle (n : ℕ) (c : ArcColor) : BicoloredDigraph (Fin n) :=
  BicoloredDigraph.ofColorFn (Digraph.directedCycle n) (fun _ _ ↦ c)

lemma monochromaticCycle_def (n : ℕ) (c : ArcColor) :
    monochromaticCycle n c =
      BicoloredDigraph.ofColorFn (Digraph.directedCycle n) (fun _ _ ↦ c) := by
  unfold monochromaticCycle; rfl

@[simp] theorem monochromaticCycle_toDigraph (n : ℕ) (c : ArcColor) :
    (monochromaticCycle n c).toDigraph = Digraph.directedCycle n := by
  rw [monochromaticCycle_def, BicoloredDigraph.ofColorFn_toDigraph]

theorem monochromaticCycle_isProperlyBicolored (n : ℕ) (c : ArcColor) :
    (monochromaticCycle n c).IsProperlyBicolored := by
  rw [monochromaticCycle_def]
  exact BicoloredDigraph.ofColorFn_isProperlyBicolored _ _

@[simp] theorem monochromaticCycle_colorDigraph_self (n : ℕ) (c : ArcColor) :
    (monochromaticCycle n c).colorDigraph c = Digraph.directedCycle n := by
  ext u v
  cases c <;> simp [monochromaticCycle_def]

@[simp] theorem monochromaticCycle_colorDigraph_other (n : ℕ) (c : ArcColor) :
    (monochromaticCycle n c).colorDigraph c.other = ⊥ := by
  ext u v
  cases c <;> simp [monochromaticCycle_def]

theorem monochromaticCycle_colorDigraph_one_two (n : ℕ) :
    (monochromaticCycle n .one).colorDigraph .two = ⊥ := by
  rw [← ArcColor.other_one, monochromaticCycle_colorDigraph_other]

theorem monochromaticCycle_colorDigraph_two_one (n : ℕ) :
    (monochromaticCycle n .two).colorDigraph .one = ⊥ := by
  rw [← ArcColor.other_two, monochromaticCycle_colorDigraph_other]

@[simp] theorem monochromaticCycle_arc1_one (n : ℕ) :
    (monochromaticCycle n .one).arc1 = Digraph.directedCycle n := by
  rw [← BicoloredDigraph.colorDigraph_one, monochromaticCycle_colorDigraph_self]

@[simp] theorem monochromaticCycle_arc2_one (n : ℕ) :
    (monochromaticCycle n .one).arc2 = ⊥ := by
  rw [← BicoloredDigraph.colorDigraph_two, monochromaticCycle_colorDigraph_one_two]

@[simp] theorem monochromaticCycle_arc1_two (n : ℕ) :
    (monochromaticCycle n .two).arc1 = ⊥ := by
  rw [← BicoloredDigraph.colorDigraph_one, monochromaticCycle_colorDigraph_two_one]

@[simp] theorem monochromaticCycle_arc2_two (n : ℕ) :
    (monochromaticCycle n .two).arc2 = Digraph.directedCycle n := by
  rw [← BicoloredDigraph.colorDigraph_two, monochromaticCycle_colorDigraph_self]

/-- A monochromatic directed cycle `monochromaticCycle n c` is properly bicolored (`2 ≤ n` gives
looplessness), and any box product of two such cycles (`2 ≤ m, 2 ≤ n`) is properly bicolored. -/
theorem monochromaticCycle_boxProd_isProperlyBicolored {m n : ℕ} (hm : 2 ≤ m) (_hn : 2 ≤ n)
    (c₁ c₂ : ArcColor) :
    ((monochromaticCycle m c₁).boxProd (monochromaticCycle n c₂)).IsProperlyBicolored := by
  refine BicoloredDigraph.IsProperlyBicolored.boxProd
    (monochromaticCycle_isProperlyBicolored m c₁)
    (monochromaticCycle_isProperlyBicolored n c₂) (.inl ?_)
  rw [monochromaticCycle_toDigraph]
  exact Digraph.isLoopless_directedCycle hm

private lemma directedCycle_reflTransGen_add (n k : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    Relation.ReflTransGen (Digraph.directedCycle n).Adj i
      ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
  induction k with
  | zero =>
    simpa [Nat.mod_eq_of_lt i.isLt] using Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ?_
    rw [Digraph.directedCycle_adj, Nat.mod_add_mod, add_assoc]

private lemma directedCycle_transGen_of_ne {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hne : i ≠ j) :
    Relation.TransGen (Digraph.directedCycle n).Adj i j := by
  let k : ℕ := (j.val + n - i.val) % n
  have hmod : (i.val + k) % n = j.val := by
    dsimp [k]
    rw [Nat.add_mod_mod, show i.val + (j.val + n - i.val) = j.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hfin : (⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hmod
  have hr := hfin ▸ directedCycle_reflTransGen_add n k hn i
  exact (Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne.symm

/-- Figure 4 (`\label{c4}`), general `n ≥ 2` diagonal bikernel: the box product of a monochromatic
`n`-cycle of color `1` and a monochromatic `n`-cycle of color `2` admits the diagonal as a
bikernel. -/
theorem monochromaticCycle_boxProd_isBikernel {n : ℕ} (hn : 2 ≤ n) :
    ((monochromaticCycle n .one).boxProd (monochromaticCycle n .two)).IsBikernel
      {p : Fin n × Fin n | p.1 = p.2} := by
  rw [BicoloredDigraph.isBikernel_iff]
  refine ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩, ?_, ?_, ?_⟩
  · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
    rintro ⟨i₁, j₁⟩ hij₁ ⟨i₂, j₂⟩ hij₂ hne c htr
    dsimp only [Set.mem_ofPred_eq] at hij₁ hij₂
    subst hij₁ hij₂
    simp only [BicoloredDigraph.boxProd_colorDigraph] at htr
    cases c with
    | one =>
      have h2 := BicoloredDigraph.reflTransGen_boxProd_snd htr.to_reflTransGen
      rw [monochromaticCycle_colorDigraph_two_one] at h2
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with heq | hbot
      · exact hne (Prod.ext heq.symm heq.symm)
      · obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hbot
        exact hadj
    | two =>
      have h1 := BicoloredDigraph.reflTransGen_boxProd_fst htr.to_reflTransGen
      rw [monochromaticCycle_colorDigraph_one_two] at h1
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with heq | hbot
      · exact hne (Prod.ext heq.symm heq.symm)
      · obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hbot
        exact hadj
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    rintro ⟨i, j⟩ hij
    dsimp only [Set.mem_ofPred_eq] at hij
    have htr_cyc : Relation.TransGen (Digraph.directedCycle n).Adj i j :=
      directedCycle_transGen_of_ne (by omega) hij
    have hr := BicoloredDigraph.reflTransGen_boxProd_left (Digraph.directedCycle n) ⊥ j
      htr_cyc.to_reflTransGen
    have htr : Relation.TransGen
        (((monochromaticCycle n .one).boxProd (monochromaticCycle n .two)).arc1.Adj)
        (i, j) (j, j) := by
      have hr' : Relation.ReflTransGen
          (((monochromaticCycle n .one).boxProd (monochromaticCycle n .two)).arc1.Adj)
          (i, j) (j, j) := by
        simpa [BicoloredDigraph.boxProd_arc1] using hr
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hr').resolve_left
        (fun heq ↦ hij (congrArg Prod.fst heq).symm)
    exact ⟨(j, j), rfl, htr⟩
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    rintro ⟨i, j⟩ hij
    dsimp only [Set.mem_ofPred_eq] at hij
    have htr_cyc : Relation.TransGen (Digraph.directedCycle n).Adj i j :=
      directedCycle_transGen_of_ne (by omega) hij
    have hr := BicoloredDigraph.reflTransGen_boxProd_right ⊥ (Digraph.directedCycle n) i
      htr_cyc.to_reflTransGen
    have htr : Relation.TransGen
        (((monochromaticCycle n .one).boxProd (monochromaticCycle n .two)).arc2.Adj)
        (i, i) (i, j) := by
      have hr' : Relation.ReflTransGen
          (((monochromaticCycle n .one).boxProd (monochromaticCycle n .two)).arc2.Adj)
          (i, i) (i, j) := by
        simpa [BicoloredDigraph.boxProd_arc2] using hr
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hr').resolve_left
        (fun heq ↦ hij (congrArg Prod.snd heq).symm)
    exact ⟨(i, i), rfl, htr⟩

/-- Swapped color orientation of `monochromaticCycle_boxProd_isBikernel`. -/
theorem monochromaticCycle_boxProd_isBikernel_two_one {n : ℕ} (hn : 2 ≤ n) :
    ((monochromaticCycle n .two).boxProd (monochromaticCycle n .one)).IsBikernel
      {p : Fin n × Fin n | p.1 = p.2} := by
  have h := monochromaticCycle_boxProd_isBikernel hn
  have hmap := (BicoloredDigraph.mapEquiv_isBikernel_iff
    ((monochromaticCycle n .one).boxProd (monochromaticCycle n .two))
    (Equiv.prodComm (Fin n) (Fin n)) {p : Fin n × Fin n | p.1 = p.2}).mpr h
  rw [BicoloredDigraph.boxProd_mapEquiv_prodComm] at hmap
  have himg : (Equiv.prodComm (Fin n) (Fin n) '' {p : Fin n × Fin n | p.1 = p.2}) =
      {p : Fin n × Fin n | p.1 = p.2} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rwa [himg] at hmap

/-- The `4 × 4` torus product `C₄ □ C₄` of Figure 4 (`\label{c4}`, `C4_2.pdf`). -/
def fig4Digraph : BicoloredDigraph (Fin 4 × Fin 4) :=
  (monochromaticCycle 4 .one).boxProd (monochromaticCycle 4 .two)

/-- The 4 diagonal gray vertices of Figure 4 (`\label{c4}`, `C4_2.pdf`). -/
def fig4Bikernel : Set (Fin 4 × Fin 4) := {p | p.1 = p.2}

/-- Verification of Figure 4 (`\label{c4}`): `fig4Digraph` is properly bicolored and `fig4Bikernel`
is a bikernel by monochromatic paths. -/
theorem fig4Digraph_isProperlyBicolored_and_isBikernel :
    fig4Digraph.IsProperlyBicolored ∧ fig4Digraph.IsBikernel fig4Bikernel :=
  ⟨monochromaticCycle_boxProd_isProperlyBicolored (by omega) (by omega) .one .two,
    monochromaticCycle_boxProd_isBikernel (by omega)⟩

end MonochromaticCycles

/-! ### 4. Theorem 3 (`\label{prodtray}`): Cartesian Products of Directed Paths -/

section PathProducts

private lemma bicoloredBoxProdPi_isOneSink {ι : Type*} {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} {x : ∀ i, V i}
    (hx : ∀ i, (G i).IsOneSink (x i)) :
    (bicoloredBoxProdPi G).IsOneSink x := by
  rw [BicoloredDigraph.isOneSink_iff]
  rintro y hy
  rw [bicoloredBoxProdPi_arc1_adj] at hy
  obtain ⟨i, hi, _⟩ := hy
  exact (BicoloredDigraph.isOneSink_iff (G i) (x i)).mp (hx i) (y i) hi

private lemma bicoloredBoxProdPi_isTwoSource {ι : Type*} {V : ι → Type*}
    {G : ∀ i, BicoloredDigraph (V i)} {x : ∀ i, V i}
    (hx : ∀ i, (G i).IsTwoSource (x i)) :
    (bicoloredBoxProdPi G).IsTwoSource x := by
  rw [BicoloredDigraph.isTwoSource_iff]
  rintro y hy
  rw [bicoloredBoxProdPi_arc2_adj] at hy
  obtain ⟨i, hi, _⟩ := hy
  exact (BicoloredDigraph.isTwoSource_iff (G i) (x i)).mp (hx i) (y i) hi

/-- Theorem 3 (`\label{prodtray}`): a finite Cartesian product of properly bicolored directed paths
`Digraph.orientedPath (len i)` (`1 ≤ len i`) has a bikernel if and only if every factor has a
bikernel. -/
theorem orientedPath_bicoloredBoxProdPi_hasBikernel_iff {ι : Type*} [Finite ι]
    {len : ι → ℕ} (hlen : ∀ i, 1 ≤ len i)
    {G : ∀ i, BicoloredDigraph (Fin (len i))}
    (hG : ∀ i, (G i).toDigraph = Digraph.orientedPath (len i))
    (hprop : ∀ i, (G i).IsProperlyBicolored) :
    (bicoloredBoxProdPi G).HasBikernel ↔ ∀ i, (G i).HasBikernel := by
  classical
  constructor
  · intro hbik j
    rw [BicoloredDigraph.hasBikernel_iff] at hbik
    obtain ⟨B, hB⟩ := hbik
    by_contra hj
    obtain ⟨x, y, hadj, (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)⟩ :=
      orientedPath_exists_adj_critical_of_not_hasBikernel (hlen j) (hG j) (hprop j) hj
    · let w : ∀ i, Fin (len i) := fun i ↦ ⟨len i - 1, Nat.sub_lt (hlen i) Nat.one_pos⟩
      have hw_sink : ∀ i, (G i).IsOneSink (w i) := by
        intro i
        apply BicoloredDigraph.IsSink.isOneSink
        rw [BicoloredDigraph.isSink_iff, hG i, ← Digraph.isSink_iff,
          Digraph.isSink_orientedPath_iff]
        have := hlen i
        dsimp [w]
        omega
      let px : ∀ i, Fin (len i) := Function.update w j x
      let py : ∀ i, Fin (len i) := Function.update w j y
      have hpx_sink : (bicoloredBoxProdPi G).IsOneSink px := by
        refine bicoloredBoxProdPi_isOneSink fun i ↦ ?_
        by_cases hi : i = j
        · subst hi; simpa [px] using hx1
        · simpa [px, hi] using hw_sink i
      have hpy_sink : (bicoloredBoxProdPi G).IsOneSink py := by
        refine bicoloredBoxProdPi_isOneSink fun i ↦ ?_
        by_cases hi : i = j
        · subst hi; simpa [py] using hy1
        · simpa [py, hi] using hw_sink i
      have hne_xy : x ≠ y := by
        intro heq; rw [Digraph.orientedPath_adj] at hadj; omega
      have hne_p : px ≠ py := fun heq ↦ by
        have hxy_eq := congrFun heq j
        simp only [px, py, Function.update_self] at hxy_eq
        exact hne_xy hxy_eq
      have hadj_xy : (G j).toDigraph.Adj x y := (hG j) ▸ hadj
      have hnot1 : ¬ (G j).arc1.Adj x y :=
        (BicoloredDigraph.isOneSink_iff (G j) x).mp hx1 y
      have hadj2 : (G j).arc2.Adj x y :=
        ((BicoloredDigraph.toDigraph_adj (G j) x y).mp hadj_xy).resolve_left hnot1
      have hadj_p : (bicoloredBoxProdPi G).arc2.Adj px py := by
        rw [bicoloredBoxProdPi_arc2_adj]
        refine ⟨j, by simpa [px, py] using hadj2, fun i hi ↦ ?_⟩
        simp [px, py, hi]
      exact hB.not_adj (hB.mem_of_isOneSink hpx_sink) (hB.mem_of_isOneSink hpy_sink)
        hne_p .two (by simpa using hadj_p)
    · let v : ∀ i, Fin (len i) := fun i ↦ ⟨0, hlen i⟩
      have hv_src : ∀ i, (G i).IsTwoSource (v i) := by
        intro i
        apply BicoloredDigraph.IsSource.isTwoSource
        rw [BicoloredDigraph.isSource_iff, hG i, ← Digraph.isSource_iff,
          Digraph.isSource_orientedPath_iff]
      let px : ∀ i, Fin (len i) := Function.update v j x
      let py : ∀ i, Fin (len i) := Function.update v j y
      have hpx_src : (bicoloredBoxProdPi G).IsTwoSource px := by
        refine bicoloredBoxProdPi_isTwoSource fun i ↦ ?_
        by_cases hi : i = j
        · subst hi; simpa [px] using hx2
        · simpa [px, hi] using hv_src i
      have hpy_src : (bicoloredBoxProdPi G).IsTwoSource py := by
        refine bicoloredBoxProdPi_isTwoSource fun i ↦ ?_
        by_cases hi : i = j
        · subst hi; simpa [py] using hy2
        · simpa [py, hi] using hv_src i
      have hne_xy : x ≠ y := by
        intro heq; rw [Digraph.orientedPath_adj] at hadj; omega
      have hne_p : px ≠ py := fun heq ↦ by
        have hxy_eq := congrFun heq j
        simp only [px, py, Function.update_self] at hxy_eq
        exact hne_xy hxy_eq
      have hadj_xy : (G j).toDigraph.Adj x y := (hG j) ▸ hadj
      have hnot2 : ¬ (G j).arc2.Adj x y :=
        (BicoloredDigraph.isTwoSource_iff (G j) y).mp hy2 x
      have hadj1 : (G j).arc1.Adj x y :=
        ((BicoloredDigraph.toDigraph_adj (G j) x y).mp hadj_xy).resolve_right hnot2
      have hadj_p : (bicoloredBoxProdPi G).arc1.Adj px py := by
        rw [bicoloredBoxProdPi_arc1_adj]
        refine ⟨j, by simpa [px, py] using hadj1, fun i hi ↦ ?_⟩
        simp [px, py, hi]
      exact hB.not_adj (hB.mem_of_isTwoSource hpx_src) (hB.mem_of_isTwoSource hpy_src)
        hne_p .one (by simpa using hadj_p)
  · exact BicoloredDigraph.HasBikernel.bicoloredBoxProdPi

/-- Theorem 3 (`\label{prodtray}`), `Fin n` specialization (`1 ≤ n`). -/
theorem orientedPath_bicoloredBoxProdPi_fin_hasBikernel_iff {n : ℕ} (_hn : 1 ≤ n)
    {len : Fin n → ℕ} (hlen : ∀ i, 1 ≤ len i)
    {G : ∀ i : Fin n, BicoloredDigraph (Fin (len i))}
    (hG : ∀ i, (G i).toDigraph = Digraph.orientedPath (len i))
    (hprop : ∀ i, (G i).IsProperlyBicolored) :
    (bicoloredBoxProdPi G).HasBikernel ↔ ∀ i, (G i).HasBikernel :=
  orientedPath_bicoloredBoxProdPi_hasBikernel_iff hlen hG hprop

/-- Theorem 3 (`\label{prodtray}`), transferred along digraph isomorphisms
`e i : (G i).toDigraph.Iso (Digraph.orientedPath (len i))`. -/
theorem orientedPath_bicoloredBoxProdPi_hasBikernel_iff_of_iso {ι : Type*} [Finite ι]
    {V : ι → Type*} {len : ι → ℕ} (hlen : ∀ i, 1 ≤ len i)
    {G : ∀ i, BicoloredDigraph (V i)}
    (e : ∀ i, (G i).toDigraph.Iso (Digraph.orientedPath (len i)))
    (hprop : ∀ i, (G i).IsProperlyBicolored) :
    (bicoloredBoxProdPi G).HasBikernel ↔ ∀ i, (G i).HasBikernel := by
  let G' : ∀ i, BicoloredDigraph (Fin (len i)) := fun i ↦ (G i).mapEquiv (e i).toEquiv
  have hG' : ∀ i, (G' i).toDigraph = Digraph.orientedPath (len i) := by
    intro i
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := ((e i).map_rel_iff (a := (e i).symm x) (b := (e i).symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hprop' : ∀ i, (G' i).IsProperlyBicolored := fun i ↦
    (BicoloredDigraph.mapEquiv_isProperlyBicolored_iff (G i) (e i).toEquiv).mpr (hprop i)
  have hiff := orientedPath_bicoloredBoxProdPi_hasBikernel_iff hlen hG' hprop'
  have heq : bicoloredBoxProdPi G' =
      (bicoloredBoxProdPi G).mapEquiv (Equiv.piCongrRight fun i ↦ (e i).toEquiv) :=
    bicoloredBoxProdPi_mapEquiv G fun i ↦ (e i).toEquiv
  rw [heq, BicoloredDigraph.mapEquiv_hasBikernel_iff] at hiff
  refine hiff.trans (forall_congr' fun i ↦ ?_)
  exact BicoloredDigraph.mapEquiv_hasBikernel_iff (G i) (e i).toEquiv

/-- Binary specialization of Theorem 3 (`\label{prodtray}`): a Cartesian product of two properly
bicolored directed paths has a bikernel iff both paths have a bikernel. -/
theorem orientedPath_boxProd_hasBikernel_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {G : BicoloredDigraph (Fin m)} {H : BicoloredDigraph (Fin n)}
    (hG : G.toDigraph = Digraph.orientedPath m) (hH : H.toDigraph = Digraph.orientedPath n)
    (hpropG : G.IsProperlyBicolored) (hpropH : H.IsProperlyBicolored) :
    (G.boxProd H).HasBikernel ↔ G.HasBikernel ∧ H.HasBikernel := by
  let len : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => m | ⟨1, _⟩ => n
  let V : Fin 2 → Type := fun i ↦ match i with | ⟨0, _⟩ => Fin m | ⟨1, _⟩ => Fin n
  let F : ∀ i : Fin 2, BicoloredDigraph (V i) := fun i ↦
    match i with
    | ⟨0, _⟩ => G
    | ⟨1, _⟩ => H
  have hF_iso : ∀ i : Fin 2, (F i).toDigraph.Iso (Digraph.orientedPath (len i)) := by
    rintro ⟨_ | _ | k, hk⟩
    · exact { toEquiv := Equiv.refl _, map_rel_iff' := by simp [F, len, hG] }
    · exact { toEquiv := Equiv.refl _, map_rel_iff' := by simp [F, len, hH] }
    · exact absurd hk (by omega)
  have hlen : ∀ i : Fin 2, 1 ≤ len i := by
    rintro ⟨_ | _ | k, hk⟩
    · exact hm
    · exact hn
    · exact absurd hk (by omega)
  have hprop : ∀ i : Fin 2, (F i).IsProperlyBicolored := by
    rintro ⟨_ | _ | k, hk⟩
    · exact hpropG
    · exact hpropH
    · exact absurd hk (by omega)
  have hiff := orientedPath_bicoloredBoxProdPi_hasBikernel_iff_of_iso hlen hF_iso hprop
  have hpi : ((F 0).boxProd (F 1)).mapEquiv (fin2ProdEquiv V) = bicoloredBoxProdPi F :=
    boxProd_mapEquiv_bicoloredBoxProdPi_fin2 F
  rw [← hpi, BicoloredDigraph.mapEquiv_hasBikernel_iff] at hiff
  change (G.boxProd H).HasBikernel ↔ ∀ i : Fin 2, (F i).HasBikernel at hiff
  refine hiff.trans ⟨fun h ↦ ⟨h 0, h 1⟩, ?_⟩
  rintro ⟨h0, h1⟩ ⟨_ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact absurd hk (by omega)

/-- Binary `Iso`-transferred form of Theorem 3 (`\label{prodtray}`). -/
theorem orientedPath_boxProd_hasBikernel_iff_of_iso {V₁ V₂ : Type*} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {G : BicoloredDigraph V₁} {H : BicoloredDigraph V₂}
    (e₁ : G.toDigraph.Iso (Digraph.orientedPath m))
    (e₂ : H.toDigraph.Iso (Digraph.orientedPath n))
    (hpropG : G.IsProperlyBicolored) (hpropH : H.IsProperlyBicolored) :
    (G.boxProd H).HasBikernel ↔ G.HasBikernel ∧ H.HasBikernel := by
  let G' := G.mapEquiv e₁.toEquiv
  let H' := H.mapEquiv e₂.toEquiv
  have hG' : G'.toDigraph = Digraph.orientedPath m := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₁.map_rel_iff (a := e₁.symm x) (b := e₁.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hH' : H'.toDigraph = Digraph.orientedPath n := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₂.map_rel_iff (a := e₂.symm x) (b := e₂.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hiff := orientedPath_boxProd_hasBikernel_iff hm hn hG' hH'
    ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G e₁.toEquiv).mpr hpropG)
    ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff H e₂.toEquiv).mpr hpropH)
  rw [BicoloredDigraph.mapEquiv_boxProd, BicoloredDigraph.mapEquiv_hasBikernel_iff,
    BicoloredDigraph.mapEquiv_hasBikernel_iff, BicoloredDigraph.mapEquiv_hasBikernel_iff] at hiff
  exact hiff

end PathProducts

/-! ### 5. Corollary 1 (`\label{monociclo}`) and Theorem 4: Products of Directed Cycles -/

namespace BicoloredDigraph

section MonochromaticPredicate
variable {V W : Type*}

/-- A bicolored digraph is monochromatic of color `c` if it contains no arcs of `c.other`. -/
def IsMonochromaticColor (G : BicoloredDigraph V) (c : ArcColor) : Prop :=
  G.colorDigraph c.other = ⊥

lemma isMonochromaticColor_def (G : BicoloredDigraph V) (c : ArcColor) :
    G.IsMonochromaticColor c = (G.colorDigraph c.other = ⊥) := by
  unfold IsMonochromaticColor; rfl

@[simp] theorem isMonochromaticColor_iff (G : BicoloredDigraph V) (c : ArcColor) :
    G.IsMonochromaticColor c ↔ G.colorDigraph c.other = ⊥ := by
  unfold IsMonochromaticColor; rfl

theorem isMonochromaticColor_iff_forall_adj {G : BicoloredDigraph V}
    (hprop : G.IsProperlyBicolored) (c : ArcColor) :
    G.IsMonochromaticColor c ↔ ∀ ⦃u v : V⦄, G.toDigraph.Adj u v → (G.colorDigraph c).Adj u v := by
  rw [isMonochromaticColor_iff]
  constructor
  · intro hbot u v huv
    rw [toDigraph_adj] at huv
    cases c with
    | one =>
      rw [ArcColor.other_one, colorDigraph_two] at hbot
      rw [colorDigraph_one]
      rcases huv with h1 | h2
      · exact h1
      · rw [hbot] at h2; exact h2.elim
    | two =>
      rw [ArcColor.other_two, colorDigraph_one] at hbot
      rw [colorDigraph_two]
      rcases huv with h1 | h2
      · rw [hbot] at h1; exact h1.elim
      · exact h2
  · intro h
    ext u v
    simp only [Digraph.bot_adj, iff_false]
    intro hadj
    have hto : G.toDigraph.Adj u v := by
      rw [toDigraph_adj]
      cases c with
      | one => rw [ArcColor.other_one, colorDigraph_two] at hadj; exact .inr hadj
      | two => rw [ArcColor.other_two, colorDigraph_one] at hadj; exact .inl hadj
    have hc := h hto
    rw [isProperlyBicolored_iff] at hprop
    cases c with
    | one =>
      rw [ArcColor.other_one, colorDigraph_two] at hadj
      rw [colorDigraph_one] at hc
      exact hprop ⟨hc, hadj⟩
    | two =>
      rw [ArcColor.other_two, colorDigraph_one] at hadj
      rw [colorDigraph_two] at hc
      exact hprop ⟨hadj, hc⟩

theorem mapEquiv_isMonochromaticColor_iff (G : BicoloredDigraph V) (e : V ≃ W) (c : ArcColor) :
    (G.mapEquiv e).IsMonochromaticColor c ↔ G.IsMonochromaticColor c := by
  simp only [isMonochromaticColor_iff, mapEquiv_colorDigraph]
  constructor
  · intro h
    ext u v
    have heq := congrArg (fun D : Digraph W ↦ D.Adj (e u) (e v)) h
    simpa [Digraph.mapEquiv_adj] using heq
  · intro h
    ext u v
    simp [Digraph.mapEquiv_adj, h]

end MonochromaticPredicate

end BicoloredDigraph

section CycleProducts

theorem monochromaticCycle_isMonochromaticColor (n : ℕ) (c : ArcColor) :
    (monochromaticCycle n c).IsMonochromaticColor c := by
  rw [BicoloredDigraph.isMonochromaticColor_iff, monochromaticCycle_colorDigraph_other]

private lemma eq_monochromaticCycle_of_isMonochromaticColor {n : ℕ}
    {C : BicoloredDigraph (Fin n)} (hC : C.toDigraph = Digraph.directedCycle n)
    (hprop : C.IsProperlyBicolored) {c : ArcColor} (hc : C.IsMonochromaticColor c) :
    C = monochromaticCycle n c := by
  have hall := (BicoloredDigraph.isMonochromaticColor_iff_forall_adj hprop c).mp hc
  have hbot : C.colorDigraph c.other = ⊥ :=
    (BicoloredDigraph.isMonochromaticColor_iff C c).mp hc
  have hself : C.colorDigraph c = Digraph.directedCycle n := by
    ext u v
    constructor
    · intro huv
      rw [← hC, BicoloredDigraph.toDigraph_adj]
      cases c with
      | one => rw [BicoloredDigraph.colorDigraph_one] at huv; exact .inl huv
      | two => rw [BicoloredDigraph.colorDigraph_two] at huv; exact .inr huv
    · intro huv
      exact hall (hC ▸ huv)
  cases c with
  | one =>
    rw [BicoloredDigraph.colorDigraph_one] at hself
    rw [ArcColor.other_one, BicoloredDigraph.colorDigraph_two] at hbot
    ext u v
    · simp only [monochromaticCycle_def, BicoloredDigraph.ofColorFn_arc1_adj, and_true]
      exact iff_of_eq (congrArg (fun D : Digraph (Fin n) ↦ D.Adj u v) hself)
    · simp [monochromaticCycle_def, hbot]
  | two =>
    rw [BicoloredDigraph.colorDigraph_two] at hself
    rw [ArcColor.other_two, BicoloredDigraph.colorDigraph_one] at hbot
    ext u v
    · simp [monochromaticCycle_def, hbot]
    · simp only [monochromaticCycle_def, BicoloredDigraph.ofColorFn_arc2_adj, and_true]
      exact iff_of_eq (congrArg (fun D : Digraph (Fin n) ↦ D.Adj u v) hself)

private lemma not_hasBikernel_monochromaticCycle_boxProd_same {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (c : ArcColor) :
    ¬ ((monochromaticCycle m c).boxProd (monochromaticCycle n c)).HasBikernel := by
  intro hbik
  rw [BicoloredDigraph.hasBikernel_iff] at hbik
  obtain ⟨B, hB⟩ := hbik
  let P := (monochromaticCycle m c).boxProd (monochromaticCycle n c)
  have h01 : (Digraph.directedCycle m).Adj ⟨0, by omega⟩ ⟨1 % m, Nat.mod_lt _ (by omega)⟩ := by
    rw [Digraph.directedCycle_adj]
  have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1 % m, Nat.mod_lt _ (by omega)⟩ := by
    intro h
    have hval : (0 : ℕ) = 1 % m := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  let p : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin m × Fin n := (⟨1 % m, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩)
  have hne_pq : p ≠ q := fun heq ↦ hne01 (congrArg Prod.fst heq)
  cases c with
  | one =>
    have harc2 : P.arc2 = ⊥ := by simp [P]
    have hp2 : P.IsTwoSource p := by
      rw [BicoloredDigraph.isTwoSource_iff, harc2]; intro x hx; exact hx
    have hq2 : P.IsTwoSource q := by
      rw [BicoloredDigraph.isTwoSource_iff, harc2]; intro x hx; exact hx
    have hadj : P.arc1.Adj p q := by
      rw [BicoloredDigraph.boxProd_arc1, Digraph.boxProd_adj]
      refine .inl ⟨?_, rfl⟩
      rw [monochromaticCycle_arc1_one]
      exact h01
    exact hB.not_adj (hB.mem_of_isTwoSource hp2) (hB.mem_of_isTwoSource hq2)
      hne_pq .one (by rw [BicoloredDigraph.colorDigraph_one]; exact hadj)
  | two =>
    have harc1 : P.arc1 = ⊥ := by simp [P]
    have hp1 : P.IsOneSink p := by
      rw [BicoloredDigraph.isOneSink_iff, harc1]; intro x hx; exact hx
    have hq1 : P.IsOneSink q := by
      rw [BicoloredDigraph.isOneSink_iff, harc1]; intro x hx; exact hx
    have hadj : P.arc2.Adj p q := by
      rw [BicoloredDigraph.boxProd_arc2, Digraph.boxProd_adj]
      refine .inl ⟨?_, rfl⟩
      rw [monochromaticCycle_arc2_two]
      exact h01
    exact hB.not_adj (hB.mem_of_isOneSink hp1) (hB.mem_of_isOneSink hq1)
      hne_pq .two (by rw [BicoloredDigraph.colorDigraph_two]; exact hadj)

private lemma eq_of_monochromaticCycle_boxProd_hasBikernel {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : ((monochromaticCycle m .one).boxProd (monochromaticCycle n .two)).HasBikernel) :
    m = n := by
  rw [BicoloredDigraph.hasBikernel_iff] at h
  obtain ⟨B, hB⟩ := h
  let P := (monochromaticCycle m .one).boxProd (monochromaticCycle n .two)
  have hB' := (BicoloredDigraph.isBikernel_iff P B).mp hB
  have hind := (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen P B).mp
    hB'.2.1
  have habs := (BicoloredDigraph.isAbsorbentColor1_iff_transGen P B).mp hB'.2.2.1
  have hdom := (BicoloredDigraph.isDominantColor2_iff_transGen P B).mp hB'.2.2.2
  have hrow : ∀ j : Fin n, ∃! i : Fin m, (i, j) ∈ B := by
    intro j
    have hex : ∃ i : Fin m, (i, j) ∈ B := by
      by_cases h0 : (⟨0, by omega⟩, j) ∈ B
      · exact ⟨⟨0, by omega⟩, h0⟩
      · obtain ⟨⟨i, j'⟩, hij, htr⟩ := habs h0
        have h2 := BicoloredDigraph.reflTransGen_boxProd_snd htr.to_reflTransGen
        rw [monochromaticCycle_arc1_two] at h2
        have hj' : j = j' := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with heq | hbot
          · exact heq.symm
          · obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hbot
            exact hadj.elim
        exact ⟨i, hj' ▸ hij⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun i' hi' ↦ ?_⟩
    by_contra hne
    have hcyc : Relation.TransGen (Digraph.directedCycle m).Adj i' i :=
      directedCycle_transGen_of_ne (by omega) hne
    have hr := BicoloredDigraph.reflTransGen_boxProd_left (Digraph.directedCycle m) ⊥ j
      hcyc.to_reflTransGen
    have htr : Relation.TransGen P.arc1.Adj (i', j) (i, j) := by
      have hr' : Relation.ReflTransGen P.arc1.Adj (i', j) (i, j) := by
        simpa [P] using hr
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hr').resolve_left
        (fun heq ↦ hne (congrArg Prod.fst heq).symm)
    exact hind hi' hi (fun heq ↦ hne (congrArg Prod.fst heq)) .one (by simpa using htr)
  have hcol : ∀ i : Fin m, ∃! j : Fin n, (i, j) ∈ B := by
    intro i
    have hex : ∃ j : Fin n, (i, j) ∈ B := by
      by_cases h0 : (i, ⟨0, by omega⟩) ∈ B
      · exact ⟨⟨0, by omega⟩, h0⟩
      · obtain ⟨⟨i', j⟩, hij, htr⟩ := hdom h0
        have h1 := BicoloredDigraph.reflTransGen_boxProd_fst htr.to_reflTransGen
        rw [monochromaticCycle_arc2_one] at h1
        have hi' : i' = i := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with heq | hbot
          · exact heq.symm
          · obtain ⟨_, hadj, -⟩ := Relation.TransGen.head'_iff.mp hbot
            exact hadj.elim
        exact ⟨j, hi' ▸ hij⟩
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    by_contra hne
    have hcyc : Relation.TransGen (Digraph.directedCycle n).Adj j' j :=
      directedCycle_transGen_of_ne (by omega) hne
    have hr := BicoloredDigraph.reflTransGen_boxProd_right ⊥ (Digraph.directedCycle n) i
      hcyc.to_reflTransGen
    have htr : Relation.TransGen P.arc2.Adj (i, j') (i, j) := by
      have hr' : Relation.ReflTransGen P.arc2.Adj (i, j') (i, j) := by
        simpa [P] using hr
      exact (Relation.reflTransGen_iff_eq_or_transGen.mp hr').resolve_left
        (fun heq ↦ hne (congrArg Prod.snd heq).symm)
    exact hind hj' hj (fun heq ↦ hne (congrArg Prod.snd heq)) .two (by simpa using htr)
  let f : Fin n → Fin m := fun j ↦ (hrow j).choose
  let g : Fin m → Fin n := fun i ↦ (hcol i).choose
  have hf_mem : ∀ j : Fin n, (f j, j) ∈ B := fun j ↦ (hrow j).choose_spec.1
  have hg_mem : ∀ i : Fin m, (i, g i) ∈ B := fun i ↦ (hcol i).choose_spec.1
  let e : Fin n ≃ Fin m :=
    { toFun := f
      invFun := g
      left_inv := fun j ↦ ((hcol (f j)).choose_spec.2 j (hf_mem j)).symm
      right_inv := fun i ↦ ((hrow (g i)).choose_spec.2 i (hg_mem i)).symm }
  simpa using Fintype.card_congr e.symm

/-- Corollary 1 (`\label{monociclo}`): the Cartesian product of two monochromatic directed cycles
of lengths `m, n ≥ 2` has a bikernel if and only if they have the same length and opposite colors.
-/
theorem monochromaticCycle_boxProd_hasBikernel_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c₁ c₂ : ArcColor) :
    ((monochromaticCycle m c₁).boxProd (monochromaticCycle n c₂)).HasBikernel ↔
      m = n ∧ c₁ ≠ c₂ := by
  constructor
  · intro h
    have hne : c₁ ≠ c₂ := by
      intro heq
      subst heq
      exact not_hasBikernel_monochromaticCycle_boxProd_same hm hn c₁ h
    refine ⟨?_, hne⟩
    cases c₁ <;> cases c₂
    · exact (hne rfl).elim
    · exact eq_of_monochromaticCycle_boxProd_hasBikernel hm hn h
    · rw [BicoloredDigraph.boxProd_comm_hasBikernel_iff] at h
      exact (eq_of_monochromaticCycle_boxProd_hasBikernel hn hm h).symm
    · exact (hne rfl).elim
  · rintro ⟨rfl, hne⟩
    cases c₁ <;> cases c₂
    · exact (hne rfl).elim
    · exact (BicoloredDigraph.hasBikernel_iff _).mpr ⟨_, monochromaticCycle_boxProd_isBikernel hm⟩
    · exact (BicoloredDigraph.hasBikernel_iff _).mpr
        ⟨_, monochromaticCycle_boxProd_isBikernel_two_one hm⟩
    · exact (hne rfl).elim

/-- Corollary 1 (`\label{monociclo}`), general isomorphism-transferred form on arbitrary vertex
types. -/
theorem monochromaticCycle_boxProd_hasBikernel_iff_of_iso {V₁ V₂ : Type*} {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) {G₁ : BicoloredDigraph V₁} {G₂ : BicoloredDigraph V₂}
    (e₁ : G₁.toDigraph.Iso (Digraph.directedCycle m))
    (e₂ : G₂.toDigraph.Iso (Digraph.directedCycle n))
    (hprop₁ : G₁.IsProperlyBicolored) (hprop₂ : G₂.IsProperlyBicolored)
    {c₁ c₂ : ArcColor} (hc₁ : G₁.IsMonochromaticColor c₁)
    (hc₂ : G₂.IsMonochromaticColor c₂) :
    (G₁.boxProd G₂).HasBikernel ↔ m = n ∧ c₁ ≠ c₂ := by
  let G₁' := G₁.mapEquiv e₁.toEquiv
  let G₂' := G₂.mapEquiv e₂.toEquiv
  have hG₁' : G₁'.toDigraph = Digraph.directedCycle m := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₁.map_rel_iff (a := e₁.symm x) (b := e₁.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hG₂' : G₂'.toDigraph = Digraph.directedCycle n := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₂.map_rel_iff (a := e₂.symm x) (b := e₂.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have heq₁ : G₁' = monochromaticCycle m c₁ := eq_monochromaticCycle_of_isMonochromaticColor
    hG₁' ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G₁ e₁.toEquiv).mpr hprop₁)
    ((BicoloredDigraph.mapEquiv_isMonochromaticColor_iff G₁ e₁.toEquiv c₁).mpr hc₁)
  have heq₂ : G₂' = monochromaticCycle n c₂ := eq_monochromaticCycle_of_isMonochromaticColor
    hG₂' ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff G₂ e₂.toEquiv).mpr hprop₂)
    ((BicoloredDigraph.mapEquiv_isMonochromaticColor_iff G₂ e₂.toEquiv c₂).mpr hc₂)
  have hiff := monochromaticCycle_boxProd_hasBikernel_iff hm hn c₁ c₂
  rw [← heq₁, ← heq₂, BicoloredDigraph.mapEquiv_boxProd,
    BicoloredDigraph.mapEquiv_hasBikernel_iff] at hiff
  exact hiff

private lemma directedCycle_unique_inNeighbor {n : ℕ} {w₁ w₂ v : Fin n}
    (h₁ : (Digraph.directedCycle n).Adj w₁ v) (h₂ : (Digraph.directedCycle n).Adj w₂ v) :
    w₁ = w₂ := by
  rw [Digraph.directedCycle_adj] at h₁ h₂
  apply Fin.ext
  have hw₁ : w₁.val < n := w₁.isLt
  have hw₂ : w₂.val < n := w₂.isLt
  have hmod : (w₁.val + 1) % n = (w₂.val + 1) % n := h₁.trans h₂.symm
  by_cases h1n : w₁.val + 1 < n <;> by_cases h2n : w₂.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt h2n] at hmod; omega
  · rw [Nat.mod_eq_of_lt h1n, show w₂.val + 1 = n by omega, Nat.mod_self] at hmod; omega
  · rw [Nat.mod_eq_of_lt h2n, show w₁.val + 1 = n by omega, Nat.mod_self] at hmod; omega
  · omega

private lemma directedCycle_unique_outNeighbor {n : ℕ} {u v₁ v₂ : Fin n}
    (h₁ : (Digraph.directedCycle n).Adj u v₁) (h₂ : (Digraph.directedCycle n).Adj u v₂) :
    v₁ = v₂ := by
  rw [Digraph.directedCycle_adj] at h₁ h₂
  exact Fin.ext (h₁.symm.trans h₂)

private lemma directedCycle_isOneSink_of_arc2 {n : ℕ} {C : BicoloredDigraph (Fin n)}
    (hC : C.toDigraph = Digraph.directedCycle n) (hprop : C.IsProperlyBicolored)
    {x y : Fin n} (hxy : C.arc2.Adj x y) : C.IsOneSink x := by
  rw [BicoloredDigraph.isOneSink_iff]
  intro w hxw
  have hxy' : (Digraph.directedCycle n).Adj x y :=
    hC ▸ (BicoloredDigraph.toDigraph_adj C x y).mpr (.inr hxy)
  have hxw' : (Digraph.directedCycle n).Adj x w :=
    hC ▸ (BicoloredDigraph.toDigraph_adj C x w).mpr (.inl hxw)
  have hwy := directedCycle_unique_outNeighbor hxw' hxy'
  subst hwy
  exact (BicoloredDigraph.isProperlyBicolored_iff C).mp hprop ⟨hxw, hxy⟩

private lemma directedCycle_isTwoSource_of_arc1 {n : ℕ} {C : BicoloredDigraph (Fin n)}
    (hC : C.toDigraph = Digraph.directedCycle n) (hprop : C.IsProperlyBicolored)
    {x y : Fin n} (hxy : C.arc1.Adj x y) : C.IsTwoSource y := by
  rw [BicoloredDigraph.isTwoSource_iff]
  intro w hwy
  have hxy' : (Digraph.directedCycle n).Adj x y :=
    hC ▸ (BicoloredDigraph.toDigraph_adj C x y).mpr (.inl hxy)
  have hwy' : (Digraph.directedCycle n).Adj w y :=
    hC ▸ (BicoloredDigraph.toDigraph_adj C w y).mpr (.inr hwy)
  have hwx := directedCycle_unique_inNeighbor hwy' hxy'
  subst hwx
  exact (BicoloredDigraph.isProperlyBicolored_iff C).mp hprop ⟨hxy, hwy⟩

private lemma boxProd_isOneSink {V₁ V₂ : Type*} {G₁ : BicoloredDigraph V₁}
    {G₂ : BicoloredDigraph V₂} {x : V₁} {u : V₂}
    (hx : G₁.IsOneSink x) (hu : G₂.IsOneSink u) :
    (G₁.boxProd G₂).IsOneSink (x, u) := by
  rw [BicoloredDigraph.isOneSink_iff]
  rintro ⟨x', u'⟩ h
  simp only [BicoloredDigraph.boxProd_arc1, Digraph.boxProd_adj] at h
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact (BicoloredDigraph.isOneSink_iff G₁ x).mp hx x' h1
  · exact (BicoloredDigraph.isOneSink_iff G₂ u).mp hu u' h2

private lemma boxProd_isTwoSource {V₁ V₂ : Type*} {G₁ : BicoloredDigraph V₁}
    {G₂ : BicoloredDigraph V₂} {y : V₁} {v : V₂}
    (hy : G₁.IsTwoSource y) (hv : G₂.IsTwoSource v) :
    (G₁.boxProd G₂).IsTwoSource (y, v) := by
  rw [BicoloredDigraph.isTwoSource_iff]
  rintro ⟨y', v'⟩ h
  simp only [BicoloredDigraph.boxProd_arc2, Digraph.boxProd_adj] at h
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact (BicoloredDigraph.isTwoSource_iff G₁ y).mp hy y' h1
  · exact (BicoloredDigraph.isTwoSource_iff G₂ v).mp hv v' h2

private lemma monochromatic_other_of_consec_boxProd_hasBikernel {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) {C₁ : BicoloredDigraph (Fin n₁)} {C₂ : BicoloredDigraph (Fin n₂)}
    (hC₁ : C₁.toDigraph = Digraph.directedCycle n₁)
    (hC₂ : C₂.toDigraph = Digraph.directedCycle n₂)
    (hprop₁ : C₁.IsProperlyBicolored) (hprop₂ : C₂.IsProperlyBicolored)
    (hbik : (C₁.boxProd C₂).HasBikernel) {c : ArcColor} {x y z : Fin n₁}
    (hxy : (C₁.colorDigraph c).Adj x y) (hyz : (C₁.colorDigraph c).Adj y z) :
    C₂.IsMonochromaticColor c.other := by
  rw [BicoloredDigraph.hasBikernel_iff] at hbik
  obtain ⟨B, hB⟩ := hbik
  rw [BicoloredDigraph.isMonochromaticColor_iff, ArcColor.other_other]
  ext u v
  simp only [Digraph.bot_adj, iff_false]
  intro huv
  cases c with
  | one =>
    rw [BicoloredDigraph.colorDigraph_one] at hxy hyz huv
    have hy2 := directedCycle_isTwoSource_of_arc1 hC₁ hprop₁ hxy
    have hz2 := directedCycle_isTwoSource_of_arc1 hC₁ hprop₁ hyz
    have hv2 := directedCycle_isTwoSource_of_arc1 hC₂ hprop₂ huv
    have hp2 := boxProd_isTwoSource hy2 hv2
    have hq2 := boxProd_isTwoSource hz2 hv2
    have hne_yz : y ≠ z := (Digraph.isLoopless_directedCycle hn₁).ne_of_adj
      (hC₁ ▸ (BicoloredDigraph.toDigraph_adj C₁ y z).mpr (.inl hyz))
    have hne_pq : (y, v) ≠ (z, v) := fun heq ↦ hne_yz (congrArg Prod.fst heq)
    have hadj : (C₁.boxProd C₂).arc1.Adj (y, v) (z, v) := by
      rw [BicoloredDigraph.boxProd_arc1, Digraph.boxProd_adj]
      exact .inl ⟨hyz, rfl⟩
    exact hB.not_adj (hB.mem_of_isTwoSource hp2) (hB.mem_of_isTwoSource hq2)
      hne_pq .one (by rw [BicoloredDigraph.colorDigraph_one]; exact hadj)
  | two =>
    rw [BicoloredDigraph.colorDigraph_two] at hxy hyz huv
    have hx1 := directedCycle_isOneSink_of_arc2 hC₁ hprop₁ hxy
    have hy1 := directedCycle_isOneSink_of_arc2 hC₁ hprop₁ hyz
    have hu1 := directedCycle_isOneSink_of_arc2 hC₂ hprop₂ huv
    have hp1 := boxProd_isOneSink hx1 hu1
    have hq1 := boxProd_isOneSink hy1 hu1
    have hne_xy : x ≠ y := (Digraph.isLoopless_directedCycle hn₁).ne_of_adj
      (hC₁ ▸ (BicoloredDigraph.toDigraph_adj C₁ x y).mpr (.inr hxy))
    have hne_pq : (x, u) ≠ (y, u) := fun heq ↦ hne_xy (congrArg Prod.fst heq)
    have hadj : (C₁.boxProd C₂).arc2.Adj (x, u) (y, u) := by
      rw [BicoloredDigraph.boxProd_arc2, Digraph.boxProd_adj]
      exact .inl ⟨hxy, rfl⟩
    exact hB.not_adj (hB.mem_of_isOneSink hp1) (hB.mem_of_isOneSink hq1)
      hne_pq .two (by rw [BicoloredDigraph.colorDigraph_two]; exact hadj)

private lemma exists_consec_of_isMonochromaticColor {n : ℕ} (hn : 2 ≤ n)
    {C : BicoloredDigraph (Fin n)} (hC : C.toDigraph = Digraph.directedCycle n)
    (hprop : C.IsProperlyBicolored) {c : ArcColor} (hc : C.IsMonochromaticColor c) :
    ∃ x y z : Fin n, (C.colorDigraph c).Adj x y ∧ (C.colorDigraph c).Adj y z := by
  have heq := eq_monochromaticCycle_of_isMonochromaticColor hC hprop hc
  refine ⟨⟨0, by omega⟩, ⟨1 % n, Nat.mod_lt _ (by omega)⟩,
    ⟨2 % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
  · rw [heq, monochromaticCycle_colorDigraph_self, Digraph.directedCycle_adj]
  · rw [heq, monochromaticCycle_colorDigraph_self, Digraph.directedCycle_adj]
    simp [Nat.mod_add_mod]

private lemma theorem4_asym_case {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {C₁ : BicoloredDigraph (Fin n₁)} {C₂ : BicoloredDigraph (Fin n₂)}
    (hC₁ : C₁.toDigraph = Digraph.directedCycle n₁)
    (hC₂ : C₂.toDigraph = Digraph.directedCycle n₂)
    (hprop₁ : C₁.IsProperlyBicolored) (hprop₂ : C₂.IsProperlyBicolored)
    (hbik : (C₁.boxProd C₂).HasBikernel) (hno₁ : ¬ C₁.HasBikernel) :
    n₁ = n₂ ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧ C₁.IsMonochromaticColor c₁ ∧ C₂.IsMonochromaticColor c₂ := by
  obtain ⟨c, x, y, z, hxy, hyz⟩ :=
    directedCycle_exists_consec_adj_of_not_hasBikernel hn₁ hC₁ hprop₁ hno₁
  have hc₂ : C₂.IsMonochromaticColor c.other :=
    monochromatic_other_of_consec_boxProd_hasBikernel hn₁ hC₁ hC₂ hprop₁ hprop₂ hbik hxy hyz
  obtain ⟨u, v, w, huv, hvw⟩ := exists_consec_of_isMonochromaticColor hn₂ hC₂ hprop₂ hc₂
  have hbik_swap : (C₂.boxProd C₁).HasBikernel :=
    (BicoloredDigraph.boxProd_comm_hasBikernel_iff C₁ C₂).mp hbik
  have hc₁ : C₁.IsMonochromaticColor c.other.other :=
    monochromatic_other_of_consec_boxProd_hasBikernel hn₂ hC₂ hC₁ hprop₂ hprop₁ hbik_swap huv hvw
  rw [ArcColor.other_other] at hc₁
  have heq₁ : C₁ = monochromaticCycle n₁ c :=
    eq_monochromaticCycle_of_isMonochromaticColor hC₁ hprop₁ hc₁
  have heq₂ : C₂ = monochromaticCycle n₂ c.other :=
    eq_monochromaticCycle_of_isMonochromaticColor hC₂ hprop₂ hc₂
  rw [heq₁, heq₂, monochromaticCycle_boxProd_hasBikernel_iff hn₁ hn₂ c c.other] at hbik
  exact ⟨hbik.1, c, c.other, c.other_ne.symm, hc₁, hc₂⟩

/-- Theorem 4 (`main.tex:322–334`): the Cartesian product of two properly bicolored directed
cycles `C₁` (`2 ≤ n₁`) and `C₂` (`2 ≤ n₂`) has a bikernel if and only if either both cycles have
a bikernel, or both cycles are monochromatic of the same length and opposite colors. -/
theorem directedCycle_boxProd_hasBikernel_iff {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {C₁ : BicoloredDigraph (Fin n₁)} {C₂ : BicoloredDigraph (Fin n₂)}
    (hC₁ : C₁.toDigraph = Digraph.directedCycle n₁)
    (hC₂ : C₂.toDigraph = Digraph.directedCycle n₂)
    (hprop₁ : C₁.IsProperlyBicolored) (hprop₂ : C₂.IsProperlyBicolored) :
    (C₁.boxProd C₂).HasBikernel ↔
      (C₁.HasBikernel ∧ C₂.HasBikernel) ∨
        (n₁ = n₂ ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧
          C₁.IsMonochromaticColor c₁ ∧ C₂.IsMonochromaticColor c₂) := by
  constructor
  · intro hbik
    by_cases h1 : C₁.HasBikernel
    · by_cases h2 : C₂.HasBikernel
      · exact .inl ⟨h1, h2⟩
      · have hbik' := (BicoloredDigraph.boxProd_comm_hasBikernel_iff C₁ C₂).mp hbik
        obtain ⟨heq, c₂, c₁, hne, hc₂, hc₁⟩ :=
          theorem4_asym_case hn₂ hn₁ hC₂ hC₁ hprop₂ hprop₁ hbik' h2
        exact .inr ⟨heq.symm, c₁, c₂, hne.symm, hc₁, hc₂⟩
    · exact .inr (theorem4_asym_case hn₁ hn₂ hC₁ hC₂ hprop₁ hprop₂ hbik h1)
  · rintro (⟨h1, h2⟩ | ⟨rfl, c₁, c₂, hne, hc₁, hc₂⟩)
    · exact BicoloredDigraph.HasBikernel.boxProd h1 h2
    · rw [eq_monochromaticCycle_of_isMonochromaticColor hC₁ hprop₁ hc₁,
        eq_monochromaticCycle_of_isMonochromaticColor hC₂ hprop₂ hc₂,
        monochromaticCycle_boxProd_hasBikernel_iff hn₁ hn₂]
      exact ⟨rfl, hne⟩

/-- Theorem 4 (`main.tex:322–334`), general isomorphism-transferred form on arbitrary vertex
types. -/
theorem directedCycle_boxProd_hasBikernel_iff_of_iso {V₁ V₂ : Type*} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) {C₁ : BicoloredDigraph V₁} {C₂ : BicoloredDigraph V₂}
    (e₁ : C₁.toDigraph.Iso (Digraph.directedCycle n₁))
    (e₂ : C₂.toDigraph.Iso (Digraph.directedCycle n₂))
    (hprop₁ : C₁.IsProperlyBicolored) (hprop₂ : C₂.IsProperlyBicolored) :
    (C₁.boxProd C₂).HasBikernel ↔
      (C₁.HasBikernel ∧ C₂.HasBikernel) ∨
        (n₁ = n₂ ∧ ∃ c₁ c₂, c₁ ≠ c₂ ∧
          C₁.IsMonochromaticColor c₁ ∧ C₂.IsMonochromaticColor c₂) := by
  let C₁' := C₁.mapEquiv e₁.toEquiv
  let C₂' := C₂.mapEquiv e₂.toEquiv
  have hC₁' : C₁'.toDigraph = Digraph.directedCycle n₁ := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₁.map_rel_iff (a := e₁.symm x) (b := e₁.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hC₂' : C₂'.toDigraph = Digraph.directedCycle n₂ := by
    rw [BicoloredDigraph.mapEquiv_toDigraph]
    ext x y
    rw [Digraph.mapEquiv_adj]
    have hrel := (e₂.map_rel_iff (a := e₂.symm x) (b := e₂.symm y)).symm
    rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel
  have hiff := directedCycle_boxProd_hasBikernel_iff hn₁ hn₂ hC₁' hC₂'
    ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff C₁ e₁.toEquiv).mpr hprop₁)
    ((BicoloredDigraph.mapEquiv_isProperlyBicolored_iff C₂ e₂.toEquiv).mpr hprop₂)
  dsimp only [C₁', C₂'] at hiff
  simp only [BicoloredDigraph.mapEquiv_boxProd, BicoloredDigraph.mapEquiv_hasBikernel_iff,
    BicoloredDigraph.mapEquiv_isMonochromaticColor_iff] at hiff
  exact hiff

end CycleProducts

end Papers.arxiv_2503_11923
