module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.SetAgreement.ImmediateSnapshot
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Space-Time Trade-off in Bounded Iterated Memory (`arXiv:2509.13157`)

This module defines the combinatorial-topological and distributed-computing carriers used in
Toyos-Marfurt and Kuznetsov, *"Space-Time Trade-off in Bounded Iterated Memory"*
(`arXiv:2509.13157`, Sections 3–5):

## Main definitions

* `Papers.arxiv_2509_13157.ChromaticComplex`: chromatic abstract simplicial complexes built on
  Mathlib's `PreAbstractSimplicialComplex` and TauCeti's `closedStar`, together with vertex
  adjacency, vertex degree (`deg`), dimension (`HasDim`), the standard chromatic simplex
  (`stdSimplex`), and chromatic simplicial isomorphisms (`ChromaticIso`).
* `Papers.arxiv_2509_13157.chromaticSubdiv`, `Papers.arxiv_2509_13157.iterChromaticSubdiv`:
  the standard chromatic subdivision $\mathrm{Ch}\,\mathcal{A}$ and its $r$-fold iterate
  $\mathrm{Ch}^r\,\mathcal{A}$, with corner vertex lifts (`cornerVertex`, `iterCornerVertex`).
* `Papers.arxiv_2509_13157.WriteReadPattern`, `Papers.arxiv_2509_13157.IsIISScheduleOn`,
  `Papers.arxiv_2509_13157.IsIASScheduleOn`, `Papers.arxiv_2509_13157.IsICScheduleOn`:
  one-round shared-memory write-read patterns (`ic`, `ias`, `iis`), bridging directly to
  `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn`.
* `Papers.arxiv_2509_13157.IterProtocol`, `Papers.arxiv_2509_13157.protocolComplexOn`,
  `Papers.arxiv_2509_13157.fiStep`, `Papers.arxiv_2509_13157.iterFIStep`:
  the family $\mathit{ITER}$ of iterated shared-memory protocols (Algorithm 1, `main.tex:370-384`),
  bit-boundedness (`UsesAtMostBits`), unbounded full-information protocol maps
  $\Xi_{\textit{FI}_P}$, and carrier-preserving protocol-map isomorphisms (`ProtocolMapIso`).
* `Papers.arxiv_2509_13157.IsVertexDistinguishable`,
  `Papers.arxiv_2509_13157.IsSubcomplexDistinguishable`,
  `Papers.arxiv_2509_13157.distinguishableSubcomplex`:
  vertex distinguishability (Definition 1, `main.tex:553-556`), subcomplex distinguishability
  (Definition 2, `main.tex:558-560`), and the distinguishable subcomplex $\mathcal{D}(\omega_A, \I)$
  (Definition 3, `main.tex:668-676`).

## Main results

* `Papers.arxiv_2509_13157.fiStep_iis_eq_chromaticSubdiv`: exact identity
  $\Xi_{\textit{FI}_{\textit{IIS}}}(\mathcal{K}) = \mathrm{Ch}(\mathcal{K})$.
* `Papers.arxiv_2509_13157.iterChromaticSubdiv_le_iterFIStep`: inclusion hierarchy
  $\mathrm{Ch}^r(\mathcal{K}) = \Xi_{\textit{FI}_{\textit{IIS}}}^r(\mathcal{K}) \le
  \Xi_{\textit{FI}_P}^r(\mathcal{K})$.
-/

public section

namespace Papers.arxiv_2509_13157

open Finset
open Cslib.Distributed.SetAgreement

/-! ### Chromatic Simplicial Complexes -/

/-- A chromatic abstract simplicial complex with vertices in `V` and process colors in `Proc`
(`main.tex:250-280`), built on Mathlib's `PreAbstractSimplicialComplex`. Every face is properly
colored: distinct vertices in a face receive distinct colors. -/
@[ext]
structure ChromaticComplex (V Proc : Type*) where
  /-- Underlying abstract simplicial complex of nonempty faces. -/
  complex : PreAbstractSimplicialComplex V
  /-- Coloring function assigning each vertex to a process identifier. -/
  color : V → Proc
  /-- Distinct vertices in every face carry distinct colors. -/
  chromatic : ∀ σ ∈ complex, Set.InjOn color (σ : Set V)

namespace ChromaticComplex

variable {V Proc : Type*}

/-- A vertex belongs to `K` when its singleton `{v}` is a face of `K`. -/
def IsVertex (K : ChromaticComplex V Proc) (v : V) : Prop :=
  ({v} : Finset V) ∈ K.complex

/-- Two vertices are adjacent in `K` when they are distinct and belong to a common face
(equivalently, `{v, u}` is a `1`-face of `K`, `main.tex:273`). -/
def Adj (K : ChromaticComplex V Proc) (v u : V) : Prop :=
  v ≠ u ∧ ∃ σ ∈ K.complex, v ∈ σ ∧ u ∈ σ

/-- The set of vertices adjacent to `v` in `K`. -/
def neighborSet (K : ChromaticComplex V Proc) (v : V) : Set V :=
  {u | K.Adj v u}

/-- The degree `deg(K, v)` of a vertex `v` in `K`: the number of vertices adjacent to `v`
(`main.tex:275`). -/
noncomputable def deg (K : ChromaticComplex V Proc) (v : V) : ℕ :=
  (K.neighborSet v).ncard

/-- A chromatic simplicial complex has dimension `n` when every face has at most `n + 1` vertices
and some face has exactly `n + 1` vertices (`main.tex:259-261`). -/
def HasDim (K : ChromaticComplex V Proc) (n : ℕ) : Prop :=
  (∀ σ ∈ K.complex, σ.card ≤ n + 1) ∧ ∃ σ ∈ K.complex, σ.card = n + 1

/-- The closed star `St(K, v)` of a vertex `v` in `K` (`main.tex:279`), built directly on
TauCeti's `PreAbstractSimplicialComplex.closedStar`. -/
def star [DecidableEq V] (K : ChromaticComplex V Proc) (v : V) : ChromaticComplex V Proc where
  complex := K.complex.closedStar {v}
  color := K.color
  chromatic _ hσ := K.chromatic _ (PreAbstractSimplicialComplex.closedStar_le hσ)

/-- Restrict a chromatic complex `K` to a subcomplex `C ≤ K.complex`. -/
def subcomplex (K : ChromaticComplex V Proc) (C : PreAbstractSimplicialComplex V)
    (hC : C ≤ K.complex) : ChromaticComplex V Proc where
  complex := C
  color := K.color
  chromatic _ hσ := K.chromatic _ (hC hσ)

theorem isVertex_iff {K : ChromaticComplex V Proc} {v : V} :
    K.IsVertex v ↔ ({v} : Finset V) ∈ K.complex :=
  Iff.rfl

@[simp]
theorem subcomplex_complex {K : ChromaticComplex V Proc} {C : PreAbstractSimplicialComplex V}
    (hC : C ≤ K.complex) : (K.subcomplex C hC).complex = C := by
  rw [subcomplex]

@[simp]
theorem subcomplex_color {K : ChromaticComplex V Proc} {C : PreAbstractSimplicialComplex V}
    (hC : C ≤ K.complex) : (K.subcomplex C hC).color = K.color := by
  rw [subcomplex]

theorem deg_eq_ncard (K : ChromaticComplex V Proc) (v : V) :
    K.deg v = (K.neighborSet v).ncard := by
  rw [deg]

theorem adj_iff {K : ChromaticComplex V Proc} {v u : V} :
    K.Adj v u ↔ v ≠ u ∧ ∃ σ ∈ K.complex, v ∈ σ ∧ u ∈ σ :=
  Iff.rfl

theorem adj_iff_pair_mem [DecidableEq V] {K : ChromaticComplex V Proc} {v u : V} :
    K.Adj v u ↔ v ≠ u ∧ ({v, u} : Finset V) ∈ K.complex := by
  constructor
  · rintro ⟨hne, σ, hσ, hv, hu⟩
    refine ⟨hne, (K.complex.isRelLowerSet_faces hσ).2 ?_ (Finset.insert_nonempty v {u})⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rintro ⟨hne, hpair⟩
    exact ⟨hne, {v, u}, hpair, Finset.mem_insert_self v {u},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩

theorem mem_neighborSet_iff {K : ChromaticComplex V Proc} {v u : V} :
    u ∈ K.neighborSet v ↔ K.Adj v u :=
  Iff.rfl

theorem adj_symm {K : ChromaticComplex V Proc} {v u : V} (h : K.Adj v u) : K.Adj u v :=
  ⟨h.1.symm, let ⟨σ, hσ, hv, hu⟩ := h.2; ⟨σ, hσ, hu, hv⟩⟩

theorem isVertex_of_mem_face {K : ChromaticComplex V Proc} {σ : Finset V} {v : V}
    (hσ : σ ∈ K.complex) (hv : v ∈ σ) : K.IsVertex v :=
  PreAbstractSimplicialComplex.singleton_mem_of_mem hσ hv

theorem adj_of_mem_face {K : ChromaticComplex V Proc} {σ : Finset V} {v u : V}
    (hσ : σ ∈ K.complex) (hv : v ∈ σ) (hu : u ∈ σ) (hne : v ≠ u) : K.Adj v u :=
  ⟨hne, σ, hσ, hv, hu⟩

theorem color_ne_of_adj {K : ChromaticComplex V Proc} {v u : V} (h : K.Adj v u) :
    K.color v ≠ K.color u := by
  obtain ⟨hne, σ, hσ, hv, hu⟩ := h
  exact fun heq => hne (K.chromatic σ hσ hv hu heq)

theorem isVertex_left_of_adj {K : ChromaticComplex V Proc} {v u : V} (h : K.Adj v u) :
    K.IsVertex v :=
  let ⟨_, _, hσ, hv, _⟩ := h; K.isVertex_of_mem_face hσ hv

theorem isVertex_right_of_adj {K : ChromaticComplex V Proc} {v u : V} (h : K.Adj v u) :
    K.IsVertex u :=
  let ⟨_, _, hσ, _, hu⟩ := h; K.isVertex_of_mem_face hσ hu

theorem deg_mono {K L : ChromaticComplex V Proc} {v : V} (hKL : K.complex ≤ L.complex)
    (hfin : (L.neighborSet v).Finite) : K.deg v ≤ L.deg v :=
  Set.ncard_le_ncard (fun _ ⟨hne, σ, hσ, hv, hu⟩ => ⟨hne, σ, hKL hσ, hv, hu⟩) hfin

theorem mem_star_iff [DecidableEq V] {K : ChromaticComplex V Proc} {v : V} {σ : Finset V} :
    σ ∈ (K.star v).complex ↔ σ ∈ K.complex ∧ σ ∪ {v} ∈ K.complex :=
  PreAbstractSimplicialComplex.mem_closedStar

theorem isVertex_star_iff [DecidableEq V] {K : ChromaticComplex V Proc} {v w : V} :
    (K.star v).IsVertex w ↔ K.IsVertex w ∧ ({w, v} : Finset V) ∈ K.complex := by
  change ({w} : Finset V) ∈ K.complex.closedStar {v} ↔ _
  rw [PreAbstractSimplicialComplex.mem_closedStar, Finset.singleton_union]
  rfl

theorem isVertex_star_iff_eq_or_adj [DecidableEq V] {K : ChromaticComplex V Proc} {v w : V}
    (hv : K.IsVertex v) :
    (K.star v).IsVertex w ↔ w = v ∨ K.Adj v w := by
  rw [isVertex_star_iff]
  constructor
  · rintro ⟨_, hpair⟩
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (adj_iff_pair_mem.mpr ⟨Ne.symm h, by
        simpa only [Finset.pair_comm] using hpair⟩)
  · rintro (rfl | hadj)
    · refine ⟨hv, ?_⟩
      simpa only [Finset.pair_eq_singleton] using isVertex_iff.mp hv
    · exact ⟨K.isVertex_right_of_adj hadj, by
        simpa only [Finset.pair_comm] using (adj_iff_pair_mem.mp hadj).2⟩

/-- The unique vertex of color `p` in a face `σ` of a chromatic complex. -/
theorem eq_of_mem_face_of_color_eq {K : ChromaticComplex V Proc} {σ : Finset V} {v w : V}
    (hσ : σ ∈ K.complex) (hv : v ∈ σ) (hw : w ∈ σ) (hcol : K.color v = K.color w) :
    v = w :=
  K.chromatic σ hσ hv hw hcol

/-- A face `σ` of a chromatic complex is uniquely recovered by filtering a containing face `τ`
by the colors occurring in `σ`. -/
theorem filter_color_eq_of_subset [DecidableEq Proc] {K : ChromaticComplex V Proc} {σ τ : Finset V}
    (hτ : τ ∈ K.complex) (hστ : σ ⊆ τ) :
    τ.filter (fun v => K.color v ∈ σ.image K.color) = σ := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hvτ, w, hwσ, hcol⟩
    have heq := K.eq_of_mem_face_of_color_eq hτ (hστ hwσ) hvτ hcol
    exact heq ▸ hwσ
  · intro hvσ
    exact ⟨hστ hvσ, v, hvσ, rfl⟩

/-- The standard chromatic `n`-simplex `Δ^n` on `n + 1` vertices (`main.tex:255`). -/
def stdSimplex (n : ℕ) : ChromaticComplex (Fin (n + 1)) (Fin (n + 1)) where
  complex := ⊤
  color := id
  chromatic _ _ := Set.injOn_id _

theorem stdSimplex_hasDim (n : ℕ) : (stdSimplex n).HasDim n := by
  refine ⟨fun σ _ => ?_, Finset.univ, Finset.univ_nonempty, by simp⟩
  exact (Finset.card_le_univ σ).trans_eq (Fintype.card_fin (n + 1))

theorem stdSimplex_isVertex (n : ℕ) (v : Fin (n + 1)) : (stdSimplex n).IsVertex v :=
  Finset.singleton_nonempty v

theorem mem_stdSimplex_iff {n : ℕ} {σ : Finset (Fin (n + 1))} :
    σ ∈ (stdSimplex n).complex ↔ σ.Nonempty :=
  Iff.rfl

theorem color_stdSimplex (n : ℕ) (v : Fin (n + 1)) : (stdSimplex n).color v = v := by
  rw [stdSimplex]; rfl

end ChromaticComplex

/-- A chromatic simplicial isomorphism between two chromatic simplicial complexes: a
color-preserving bijection on vertex sets preserving and reflecting faces (`main.tex:445`). -/
structure ChromaticIso {V₁ V₂ Proc : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (K : ChromaticComplex V₁ Proc) (L : ChromaticComplex V₂ Proc) where
  /-- Forward vertex map. -/
  toFun : V₁ → V₂
  /-- Inverse vertex map. -/
  invFun : V₂ → V₁
  /-- Left inverse on vertices of `K`. -/
  left_inv : ∀ v, K.IsVertex v → invFun (toFun v) = v
  /-- Right inverse on vertices of `L`. -/
  right_inv : ∀ w, L.IsVertex w → toFun (invFun w) = w
  /-- Forward map preserves vertex colors. -/
  color_toFun : ∀ v, K.IsVertex v → L.color (toFun v) = K.color v
  /-- Forward map sends faces of `K` to faces of `L`. -/
  map_mem : ∀ σ ∈ K.complex, σ.image toFun ∈ L.complex
  /-- Inverse map sends faces of `L` to faces of `K`. -/
  inv_mem : ∀ τ ∈ L.complex, τ.image invFun ∈ K.complex

namespace ChromaticIso

variable {V₁ V₂ V₃ Proc : Type*} [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

theorem isVertex_map {K : ChromaticComplex V₁ Proc} {L : ChromaticComplex V₂ Proc}
    (e : ChromaticIso K L) {v : V₁} (hv : K.IsVertex v) : L.IsVertex (e.toFun v) := by
  rw [ChromaticComplex.isVertex_iff]
  simpa only [Finset.image_singleton] using e.map_mem {v} hv

theorem isVertex_inv {K : ChromaticComplex V₁ Proc} {L : ChromaticComplex V₂ Proc}
    (e : ChromaticIso K L) {w : V₂} (hw : L.IsVertex w) : K.IsVertex (e.invFun w) := by
  rw [ChromaticComplex.isVertex_iff]
  simpa only [Finset.image_singleton] using e.inv_mem {w} hw

/-- Reflexivity of chromatic simplicial isomorphism. -/
def refl (K : ChromaticComplex V₁ Proc) : ChromaticIso K K where
  toFun := id
  invFun := id
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  color_toFun _ _ := rfl
  map_mem σ hσ := by simpa only [Finset.image_id] using hσ
  inv_mem σ hσ := by simpa only [Finset.image_id] using hσ

/-- Symmetry of chromatic simplicial isomorphism. -/
def symm {K : ChromaticComplex V₁ Proc} {L : ChromaticComplex V₂ Proc}
    (e : ChromaticIso K L) : ChromaticIso L K where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  color_toFun w hw := by
    have hinv := e.isVertex_inv hw
    rw [← e.color_toFun (e.invFun w) hinv, e.right_inv w hw]
  map_mem := e.inv_mem
  inv_mem := e.map_mem

/-- Transitivity of chromatic simplicial isomorphism. -/
def trans {K : ChromaticComplex V₁ Proc} {L : ChromaticComplex V₂ Proc}
    {M : ChromaticComplex V₃ Proc}
    (e₁ : ChromaticIso K L) (e₂ : ChromaticIso L M) : ChromaticIso K M where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  left_inv v hv := by
    simp only [Function.comp_apply, e₂.left_inv _ (e₁.isVertex_map hv), e₁.left_inv v hv]
  right_inv w hw := by
    simp only [Function.comp_apply, e₁.right_inv _ (e₂.isVertex_inv hw), e₂.right_inv w hw]
  color_toFun v hv := by
    simp only [Function.comp_apply, e₂.color_toFun _ (e₁.isVertex_map hv), e₁.color_toFun v hv]
  map_mem σ hσ := by
    simpa only [Finset.image_image] using e₂.map_mem _ (e₁.map_mem σ hσ)
  inv_mem τ hτ := by
    simpa only [Finset.image_image] using e₁.inv_mem _ (e₂.inv_mem τ hτ)

theorem adj_iff {K : ChromaticComplex V₁ Proc} {L : ChromaticComplex V₂ Proc}
    (e : ChromaticIso K L) {v u : V₁} (hv : K.IsVertex v) (hu : K.IsVertex u) :
    L.Adj (e.toFun v) (e.toFun u) ↔ K.Adj v u := by
  rw [ChromaticComplex.adj_iff_pair_mem, ChromaticComplex.adj_iff_pair_mem]
  constructor
  · rintro ⟨hne, hpair⟩
    refine ⟨fun h => hne (congrArg e.toFun h), ?_⟩
    have hinv := e.inv_mem {e.toFun v, e.toFun u} hpair
    simpa only [Finset.image_insert, Finset.image_singleton, e.left_inv v hv, e.left_inv u hu]
      using hinv
  · rintro ⟨hne, hpair⟩
    refine ⟨fun h => hne (by rw [← e.left_inv v hv, ← e.left_inv u hu, h]), ?_⟩
    have hmap := e.map_mem {v, u} hpair
    simpa only [Finset.image_insert, Finset.image_singleton] using hmap

end ChromaticIso

/-! ### Standard Chromatic Subdivision -/

/-- Vertices of the `r`-fold iterated chromatic subdivision (equivalently, `r`-round
full-information views): round `0` vertices are input vertices `V`, and round `r + 1` vertices pair
a process color with a finite set of round-`r` vertices (`main.tex:288`). -/
@[expose] def ChVertex.{u} (V Proc : Type u) : ℕ → Type u
  | 0 => V
  | r + 1 => Proc × Finset (ChVertex V Proc r)

/-- Computable decidable equality on `ChVertex V Proc r`. -/
@[expose] def decEqChVertex.{u} {V Proc : Type u} [DecidableEq V] [DecidableEq Proc] :
    (r : ℕ) → DecidableEq (ChVertex V Proc r)
  | 0 => inferInstanceAs (DecidableEq V)
  | r + 1 =>
    let _ : DecidableEq (ChVertex V Proc r) := decEqChVertex r
    inferInstanceAs (DecidableEq (Proc × Finset (ChVertex V Proc r)))

instance instDecidableEqChVertex.{u} {V Proc : Type u} [DecidableEq V] [DecidableEq Proc]
    {r : ℕ} : DecidableEq (ChVertex V Proc r) :=
  decEqChVertex r

/-- The standard chromatic subdivision `Ch(K)` of a chromatic simplicial complex `K`
(`main.tex:288-296`, Herlihy–Kozlov–Rajsbaum Chapter 3). Its vertices are pairs `(c, σ)` where
`σ ∈ K` contains a vertex of color `c`; a nonempty finite set `τ` is a face when its colors are
distinct, its carrier simplices are nested by inclusion, and immediacy holds
(`c ∈ color(σ') → σ ⊆ σ'`). -/
def chromaticSubdiv {V Proc : Type*}
    (K : ChromaticComplex V Proc) : ChromaticComplex (Proc × Finset V) Proc where
  complex :=
    { faces := {τ | τ.Nonempty ∧
        (∀ x ∈ τ, x.2 ∈ K.complex ∧ ∃ v ∈ x.2, K.color v = x.1) ∧
        (∀ x ∈ τ, ∀ y ∈ τ, x.1 = y.1 → x = y) ∧
        (∀ x ∈ τ, ∀ y ∈ τ, x.2 ⊆ y.2 ∨ y.2 ⊆ x.2) ∧
        (∀ x ∈ τ, ∀ y ∈ τ, (∃ v ∈ y.2, K.color v = x.1) → x.2 ⊆ y.2)}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, hmem, hcol, hchain, himm⟩
        refine ⟨hne, fun {τ'} hτ' hne' =>
          ⟨hne', fun x hx => hmem x (hτ' hx),
            fun x hx y hy => hcol x (hτ' hx) y (hτ' hy),
            fun x hx y hy => hchain x (hτ' hx) y (hτ' hy),
            fun x hx y hy => himm x (hτ' hx) y (hτ' hy)⟩⟩ }
  color := Prod.fst
  chromatic := by
    rintro τ ⟨-, -, hcol, -, -⟩ x hx y hy hxy
    exact hcol x hx y hy hxy

/-- Corner vertex `(color v, {v})` of `v` in `chromaticSubdiv K`. -/
def cornerVertex {V Proc : Type*} (K : ChromaticComplex V Proc) (v : V) : Proc × Finset V :=
  (K.color v, {v})

/-- The `r`-fold iterated standard chromatic subdivision `Ch^r(K)` (`main.tex:310`). -/
def iterChromaticSubdiv.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) : (r : ℕ) → ChromaticComplex (ChVertex V Proc r) Proc
  | 0 => K
  | r + 1 => chromaticSubdiv (iterChromaticSubdiv K r)

/-- The corner vertex corresponding to `v ∈ V(K)` in `Ch^r(K)`. -/
def iterCornerVertex.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) : (r : ℕ) → V → ChVertex V Proc r
  | 0, v => v
  | r + 1, v => cornerVertex (iterChromaticSubdiv K r) (iterCornerVertex K r v)

theorem mem_chromaticSubdiv_iff {V Proc : Type*}
    {K : ChromaticComplex V Proc} {τ : Finset (Proc × Finset V)} :
    τ ∈ (chromaticSubdiv K).complex ↔
      τ.Nonempty ∧
      (∀ x ∈ τ, x.2 ∈ K.complex ∧ ∃ v ∈ x.2, K.color v = x.1) ∧
      (∀ x ∈ τ, ∀ y ∈ τ, x.1 = y.1 → x = y) ∧
      (∀ x ∈ τ, ∀ y ∈ τ, x.2 ⊆ y.2 ∨ y.2 ⊆ x.2) ∧
      (∀ x ∈ τ, ∀ y ∈ τ, (∃ v ∈ y.2, K.color v = x.1) → x.2 ⊆ y.2) :=
  Iff.rfl

theorem color_chromaticSubdiv {V Proc : Type*}
    (K : ChromaticComplex V Proc) (x : Proc × Finset V) :
    (chromaticSubdiv K).color x = x.1 := by
  rw [chromaticSubdiv]

theorem cornerVertex_eq {V Proc : Type*} (K : ChromaticComplex V Proc) (v : V) :
    cornerVertex K v = (K.color v, {v}) := by
  rw [cornerVertex]

theorem cornerVertex_isVertex {V Proc : Type*}
    {K : ChromaticComplex V Proc} {v : V} (hv : K.IsVertex v) :
    (chromaticSubdiv K).IsVertex (cornerVertex K v) := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨hv, v, Finset.mem_singleton_self v, rfl⟩
  · intro x hx y hy _
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  · intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact Or.inl Subset.rfl
  · intro x hx y hy _
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

theorem iterChromaticSubdiv_zero.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) : iterChromaticSubdiv K 0 = K := by
  rw [iterChromaticSubdiv]

theorem iterChromaticSubdiv_succ.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (r : ℕ) :
    iterChromaticSubdiv K (r + 1) = chromaticSubdiv (iterChromaticSubdiv K r) := by
  rw [iterChromaticSubdiv]

theorem iterCornerVertex_zero.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (v : V) : iterCornerVertex K 0 v = v := by
  rw [iterCornerVertex]

theorem iterCornerVertex_succ.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (r : ℕ) (v : V) :
    iterCornerVertex K (r + 1) v =
      cornerVertex (iterChromaticSubdiv K r) (iterCornerVertex K r v) := by
  rw [iterCornerVertex]

theorem iterCornerVertex_isVertex.{u} {V Proc : Type u}
    {K : ChromaticComplex V Proc} {v : V} (hv : K.IsVertex v) :
    ∀ r : ℕ, (iterChromaticSubdiv K r).IsVertex (iterCornerVertex K r v)
  | 0 => hv
  | r + 1 => cornerVertex_isVertex (iterCornerVertex_isVertex hv r)

theorem color_iterCornerVertex.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (v : V) :
    ∀ r : ℕ, (iterChromaticSubdiv K r).color (iterCornerVertex K r v) = K.color v
  | 0 => rfl
  | r + 1 => color_iterCornerVertex K v r

theorem iterChromaticSubdiv_deg_zero.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (v : V) :
    (iterChromaticSubdiv K 0).deg (iterCornerVertex K 0 v) = K.deg v := by
  rw [iterChromaticSubdiv_zero, iterCornerVertex_zero]
  rfl

theorem iterChromaticSubdiv_deg_succ.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) (r : ℕ) (v : V) :
    (iterChromaticSubdiv K (r + 1)).deg (iterCornerVertex K (r + 1) v) =
      (chromaticSubdiv (iterChromaticSubdiv K r)).deg
        (cornerVertex (iterChromaticSubdiv K r) (iterCornerVertex K r v)) := by
  rw [iterChromaticSubdiv_succ, iterCornerVertex_succ]
  rfl

theorem iterCornerVertex_injective.{u} {V Proc : Type u}
    (K : ChromaticComplex V Proc) :
    ∀ r : ℕ, Function.Injective (iterCornerVertex K r)
  | 0, _, _, h => h
  | r + 1, _, _, h => by
    rw [iterCornerVertex_succ, iterCornerVertex_succ, cornerVertex_eq, cornerVertex_eq] at h
    exact iterCornerVertex_injective K r (Finset.singleton_injective (Prod.mk.inj h).2)

/-! ### Write-Read Patterns and Schedule Hierarchy -/

/-- The three iterated shared-memory write-read patterns studied in `arXiv:2509.13157`
(`main.tex:390-396`): Iterated Collect (`ic`), Iterated Atomic Snapshot (`ias`), and Iterated
Immediate Snapshot (`iis`). -/
inductive WriteReadPattern where
  /-- Iterated Collect: each process writes its register, then reads all registers one by one. -/
  | ic
  /-- Iterated Atomic Snapshot: each process writes its register, then atomically scans all. -/
  | ias
  /-- Iterated Immediate Snapshot: write and atomic scan execute as a single immediate block. -/
  | iis
  deriving DecidableEq, Repr

/-- One-round Immediate Snapshot schedule predicate on participating processes `U`, directly
reusing `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn` from `CslibFrontier`. -/
abbrev IsIISScheduleOn {Proc : Type*} (U : Finset Proc)
    (S : Proc → Finset Proc) : Prop :=
  Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn U S

/-- One-round Atomic Snapshot schedule predicate on participating processes `U`: inactive processes
observe `∅`, active snapshots lie in `U`, every active process sees itself, and all active
snapshots are comparable by inclusion (containment). -/
structure IsIASScheduleOn {Proc : Type*} (U : Finset Proc) (S : Proc → Finset Proc) : Prop where
  /-- Non-participating processes observe the empty set. -/
  outside : ∀ p ∉ U, S p = ∅
  /-- Every active process observes only participating processes. -/
  subset : ∀ p ∈ U, S p ⊆ U
  /-- Every active process observes its own write. -/
  self_mem : ∀ p ∈ U, p ∈ S p
  /-- Any two active snapshots are comparable under subset inclusion. -/
  containment : ∀ p ∈ U, ∀ q ∈ U, S p ⊆ S q ∨ S q ⊆ S p

/-- One-round Iterated Collect schedule predicate on participating processes `U`: inactive
processes observe `∅`, active collects lie in `U`, and there exists a write-completion linear
order `rank` on `U` such that every process observes all processes that finished writing no later
than itself. -/
structure IsICScheduleOn {Proc : Type*} (U : Finset Proc) (S : Proc → Finset Proc) : Prop where
  /-- Non-participating processes observe the empty set. -/
  outside : ∀ p ∉ U, S p = ∅
  /-- Every active process observes only participating processes. -/
  subset : ∀ p ∈ U, S p ⊆ U
  /-- Write-completion order witnessing that reads occur after the reader's own write. -/
  exists_writeOrder : ∃ rank : Proc → ℕ, Set.InjOn rank (U : Set Proc) ∧
    ∀ p ∈ U, ∀ q ∈ U, rank p ≤ rank q → p ∈ S q

/-- Whether a one-round view assignment `S : Proc → Finset Proc` is admissible under write-read
pattern `P` on participating process set `U`. -/
def WriteReadPattern.Allows {Proc : Type*} :
    WriteReadPattern → Finset Proc → (Proc → Finset Proc) → Prop
  | .ic, U, S => IsICScheduleOn U S
  | .ias, U, S => IsIASScheduleOn U S
  | .iis, U, S => IsIISScheduleOn U S

theorem WriteReadPattern.allows_ic_iff {Proc : Type*}
    {U : Finset Proc} {S : Proc → Finset Proc} :
    WriteReadPattern.ic.Allows U S ↔ IsICScheduleOn U S := Iff.rfl

theorem WriteReadPattern.allows_ias_iff {Proc : Type*}
    {U : Finset Proc} {S : Proc → Finset Proc} :
    WriteReadPattern.ias.Allows U S ↔ IsIASScheduleOn U S := Iff.rfl

theorem WriteReadPattern.allows_iis_iff {Proc : Type*}
    {U : Finset Proc} {S : Proc → Finset Proc} :
    WriteReadPattern.iis.Allows U S ↔ IsIISScheduleOn U S := Iff.rfl

/-- Every Immediate Snapshot schedule is an Atomic Snapshot schedule. -/
theorem isIASScheduleOn_of_iis {Proc : Type*} {U : Finset Proc}
    {S : Proc → Finset Proc} (h : IsIISScheduleOn U S) : IsIASScheduleOn U S where
  outside := h.outside
  subset := h.subset
  self_mem := h.self_mem
  containment := h.containment

/-- Every Atomic Snapshot schedule is an Iterated Collect schedule. -/
theorem isICScheduleOn_of_ias {Proc : Type*} {U : Finset Proc}
    {S : Proc → Finset Proc} (h : IsIASScheduleOn U S) : IsICScheduleOn U S := by
  classical
  refine ⟨h.outside, h.subset, ?_⟩
  let L : List Proc := U.toList
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ U := fun p => Finset.mem_toList
  let B : ℕ := L.length + 1
  let rank : Proc → ℕ := fun p => (S p).card * B + L.idxOf p
  have hidx_lt : ∀ p ∈ U, L.idxOf p < B := fun p hp =>
    Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr ((hL_mem p).mpr hp))
  refine ⟨rank, ?_, ?_⟩
  · intro p hp q hq heq
    have hmod : L.idxOf p = L.idxOf q := by
      have h1 := congrArg (· % B) heq
      simp only [rank, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hidx_lt p hp),
        Nat.mod_eq_of_lt (hidx_lt q hq)] at h1
      exact h1
    have hp' := List.idxOf_lt_length_iff.mpr ((hL_mem p).mpr hp)
    have hq' := List.idxOf_lt_length_iff.mpr ((hL_mem q).mpr hq)
    have h1 := List.getElem_idxOf hp'
    have h2 := List.getElem_idxOf hq'
    rw [← h1, ← h2]
    congr 1
  · intro p hp q hq hle
    have hcard : (S p).card ≤ (S q).card := by
      have hp_lt := hidx_lt p hp
      have hq_lt := hidx_lt q hq
      by_contra hgt
      have hlt : (S q).card + 1 ≤ (S p).card := Nat.lt_of_not_ge hgt
      have : rank q < rank p := by
        dsimp only [rank]
        have hmul : ((S q).card + 1) * B ≤ (S p).card * B := Nat.mul_le_mul_right B hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      omega
    rcases h.containment p hp q hq with hsub | hsub
    · exact hsub (h.self_mem p hp)
    · have heq : S q = S p := Finset.eq_of_subset_of_card_le hsub hcard
      rw [heq]
      exact h.self_mem p hp

/-- Every Immediate Snapshot schedule is allowed by every write-read pattern `P ∈ {IC, IAS, IIS}`.
-/
theorem WriteReadPattern.allows_of_iis {Proc : Type*} (P : WriteReadPattern)
    {U : Finset Proc} {S : Proc → Finset Proc} (h : IsIISScheduleOn U S) : P.Allows U S := by
  cases P with
  | ic => exact isICScheduleOn_of_ias (isIASScheduleOn_of_iis h)
  | ias => exact isIASScheduleOn_of_iis h
  | iis => exact h

/-- Every schedule allowed by any pattern `P ∈ {IC, IAS, IIS}` is an `IC` schedule. -/
theorem WriteReadPattern.isICScheduleOn_of_allows {Proc : Type*}
    {P : WriteReadPattern} {U : Finset Proc} {S : Proc → Finset Proc} (h : P.Allows U S) :
    IsICScheduleOn U S := by
  cases P with
  | ic => exact h
  | ias => exact isICScheduleOn_of_ias h
  | iis => exact isICScheduleOn_of_ias (isIASScheduleOn_of_iis h)

/-- Every schedule allowed by `P ∈ {IC, IAS, IIS}` has views contained in `U`. -/
theorem WriteReadPattern.subset_of_allows {Proc : Type*}
    {P : WriteReadPattern} {U : Finset Proc} {S : Proc → Finset Proc} (h : P.Allows U S)
    {p : Proc} (hp : p ∈ U) : S p ⊆ U :=
  (P.isICScheduleOn_of_allows h).subset p hp

/-- Every schedule allowed by `P ∈ {IC, IAS, IIS}` satisfies self-inclusion on `U`. -/
theorem WriteReadPattern.self_mem_of_allows {Proc : Type*}
    {P : WriteReadPattern} {U : Finset Proc} {S : Proc → Finset Proc} (h : P.Allows U S)
    {p : Proc} (hp : p ∈ U) : p ∈ S p := by
  obtain ⟨_, _, rank, _, hord⟩ := P.isICScheduleOn_of_allows h
  exact hord p hp p hp le_rfl

/-- Every schedule allowed by `P ∈ {IC, IAS, IIS}` satisfies the no-mutual-miss property:
no two distinct active processes both miss each other's writes. -/
theorem WriteReadPattern.no_mutual_miss {Proc : Type*}
    {P : WriteReadPattern} {U : Finset Proc} {S : Proc → Finset Proc} (h : P.Allows U S)
    {p q : Proc} (hp : p ∈ U) (hq : q ∈ U) : p ∈ S q ∨ q ∈ S p := by
  obtain ⟨_, _, rank, _, hord⟩ := P.isICScheduleOn_of_allows h
  rcases le_total (rank p) (rank q) with hle | hle
  · exact Or.inl (hord p hp q hq hle)
  · exact Or.inr (hord q hq p hp hle)

/-- Every schedule allowed by `P` restricts to any subset `W ⊆ U` by intersecting snapshots with
`W`. This wait-free restriction property powers intersection preservation (Lemma 3). -/
theorem WriteReadPattern.allows_restrict {Proc : Type*} [DecidableEq Proc]
    {P : WriteReadPattern} {U W : Finset Proc} (hWU : W ⊆ U) {S : Proc → Finset Proc}
    (h : P.Allows U S) :
    P.Allows W (fun p => if p ∈ W then S p ∩ W else ∅) := by
  cases P with
  | ic =>
    obtain ⟨_, _, rank, hinj, hord⟩ := h
    refine ⟨fun p hp => by simp [hp], fun p hp => by simp [hp],
      rank, hinj.mono hWU, fun p hp q hq hle => ?_⟩
    simp only [hq, ↓reduceIte, Finset.mem_inter]
    exact ⟨hord p (hWU hp) q (hWU hq) hle, hp⟩
  | ias =>
    refine ⟨fun p hp => by simp [hp], fun p hp => by simp [hp], fun p hp => ?_,
      fun p hp q hq => ?_⟩
    · simp only [hp, ↓reduceIte, Finset.mem_inter, and_true]
      exact h.self_mem p (hWU hp)
    · simp only [hp, hq, ↓reduceIte]
      rcases h.containment p (hWU hp) q (hWU hq) with hsub | hsub
      · exact Or.inl (Finset.inter_subset_inter_right hsub)
      · exact Or.inr (Finset.inter_subset_inter_right hsub)
  | iis =>
    refine ⟨fun p hp => by simp [hp], fun p hp => by simp [hp], fun p hp => ?_,
      fun p hp q hq => ?_, fun p hp q hq hpq => ?_⟩
    · simp only [hp, ↓reduceIte, Finset.mem_inter, and_true]
      exact h.self_mem p (hWU hp)
    · simp only [hp, hq, ↓reduceIte]
      rcases h.containment p (hWU hp) q (hWU hq) with hsub | hsub
      · exact Or.inl (Finset.inter_subset_inter_right hsub)
      · exact Or.inr (Finset.inter_subset_inter_right hsub)
    · simp only [hq, ↓reduceIte, Finset.mem_inter] at hpq
      simp only [hp, hq, ↓reduceIte]
      exact Finset.inter_subset_inter_right (h.immediacy p (hWU hp) q (hWU hq) hpq.1)

/-- For at most two participating processes (`U.card ≤ 2`), all three write-read patterns
`IC`, `IAS`, and `IIS` admit the exact same set of one-round schedules. -/
theorem isIISScheduleOn_of_ic_of_card_le_two {Proc : Type*}
    {U : Finset Proc} (hU : U.card ≤ 2) {S : Proc → Finset Proc} (h : IsICScheduleOn U S) :
    IsIISScheduleOn U S := by
  classical
  have hself : ∀ p ∈ U, p ∈ S p := fun p hp =>
    WriteReadPattern.self_mem_of_allows (P := .ic) h hp
  have hmiss : ∀ p ∈ U, ∀ q ∈ U, p ∈ S q ∨ q ∈ S p := fun p hp q hq =>
    WriteReadPattern.no_mutual_miss (P := .ic) h hp hq
  have htwo : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → U = {p, q} := by
    intro p hp q hq hne
    have hsub : ({p, q} : Finset Proc) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hU)).symm
  refine ⟨h.outside, h.subset, hself, ?_, ?_⟩
  · intro p hp q hq
    by_cases hpq : p = q
    · subst hpq; exact Or.inl Subset.rfl
    · have hUeq := htwo p hp q hq hpq
      rcases hmiss p hp q hq with hpSq | hqSp
      · left
        intro r hr
        have hrU : r ∈ U := h.subset p hp hr
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hrU
        rcases hrU with hrp | hrq
        · rw [hrp]; exact hpSq
        · rw [hrq]; exact hself q hq
      · right
        intro r hr
        have hrU : r ∈ U := h.subset q hq hr
        rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hrU
        rcases hrU with hrp | hrq
        · rw [hrp]; exact hself p hp
        · rw [hrq]; exact hqSp
  · intro p hp q hq hpq
    by_cases hpeq : p = q
    · subst hpeq; exact Subset.rfl
    · have hUeq := htwo p hp q hq hpeq
      intro r hr
      have hrU : r ∈ U := h.subset p hp hr
      rw [hUeq, Finset.mem_insert, Finset.mem_singleton] at hrU
      rcases hrU with hrp | hrq
      · rw [hrp]; exact hpq
      · rw [hrq]; exact hself q hq

/-- Every schedule on at most two processes is allowed by `P` iff it is an `IIS` schedule. -/
theorem WriteReadPattern.allows_iff_iis_of_card_le_two {Proc : Type*}
    (P : WriteReadPattern) {U : Finset Proc} (hU : U.card ≤ 2) {S : Proc → Finset Proc} :
    P.Allows U S ↔ IsIISScheduleOn U S :=
  ⟨fun h => isIISScheduleOn_of_ic_of_card_le_two hU (P.isICScheduleOn_of_allows h),
    fun h => P.allows_of_iis h⟩

/-- The all-simultaneous one-round schedule where every active process observes all of `U`. -/
def simultaneousSchedule {Proc : Type*} [DecidableEq Proc] (U : Finset Proc) (p : Proc) :
    Finset Proc :=
  if p ∈ U then U else ∅

theorem simultaneousSchedule_allows {Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) (U : Finset Proc) : P.Allows U (simultaneousSchedule U) := by
  apply P.allows_of_iis
  refine ⟨fun p hp => by simp [simultaneousSchedule, hp],
    fun p hp => by simp [simultaneousSchedule, hp],
    fun p hp => by simp [simultaneousSchedule, hp],
    fun p hp q hq => by simp [simultaneousSchedule, hp, hq],
    fun p hp q hq _ => by simp [simultaneousSchedule, hp, hq]⟩

/-- Solo-first schedule: process `p₀` runs alone first and sees `{p₀}`, while all other active
processes run simultaneously afterwards and see all of `U`. -/
def soloFirstSchedule {Proc : Type*} [DecidableEq Proc] (U : Finset Proc) (p₀ : Proc)
    (p : Proc) : Finset Proc :=
  if p ∈ U then if p = p₀ then {p₀} else U else ∅

theorem soloFirstSchedule_allows {Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) {U : Finset Proc} {p₀ : Proc} (hp₀ : p₀ ∈ U) :
    P.Allows U (soloFirstSchedule U p₀) := by
  apply P.allows_of_iis
  refine ⟨fun p hp => by simp [soloFirstSchedule, hp],
    fun p hp => ?_,
    fun p hp => ?_,
    fun p hp q hq => ?_,
    fun p hp q hq hpq => ?_⟩
  · simp only [soloFirstSchedule, hp, ↓reduceIte]
    split_ifs
    · exact Finset.singleton_subset_iff.mpr hp₀
    · exact Subset.rfl
  · simp only [soloFirstSchedule, hp, ↓reduceIte]
    split_ifs with h
    · subst h; exact Finset.mem_singleton_self _
    · exact hp
  · simp only [soloFirstSchedule, hp, hq, ↓reduceIte]
    split_ifs <;> simp [Finset.singleton_subset_iff, hp₀]
  · simp only [soloFirstSchedule, hp, hq, ↓reduceIte] at hpq ⊢
    split_ifs at hpq with hq0
    · have hp0 : p = p₀ := Finset.mem_singleton.mp hpq
      subst hp0; subst hq0
      simp
    · split_ifs
      · exact Finset.singleton_subset_iff.mpr hp₀
      · exact Subset.rfl

/-! ### Unbounded Full-Information Protocols `FI_P` -/

/-- One round of the unbounded full-information protocol `FI_P` applied to a chromatic complex `K`
(`main.tex:404-410`): a nonempty set `τ` of `(color, view)` pairs is a face iff it arises as a
subface of a valid `P`-schedule execution on some input face `σ ∈ K`. -/
def fiStep {V Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) :
    ChromaticComplex (Proc × Finset V) Proc where
  complex :=
    { faces := {τ | τ.Nonempty ∧ ∃ σ ∈ K.complex, ∃ S : Proc → Finset Proc,
        P.Allows (σ.image K.color) S ∧
        ∀ x ∈ τ, x.1 ∈ σ.image K.color ∧ x.2 = σ.filter (fun v => K.color v ∈ S x.1)}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, σ, hσ, S, hS, hτ⟩
        exact ⟨hne, fun {τ'} hτ' hne' => ⟨hne', σ, hσ, S, hS, fun x hx => hτ x (hτ' hx)⟩⟩ }
  color := Prod.fst
  chromatic := by
    rintro τ ⟨-, σ, -, S, -, hτ⟩ x hx y hy hxy
    have hx' := hτ x hx
    have hy' := hτ y hy
    ext
    · exact hxy
    · rw [hx'.2, hy'.2, hxy]

/-- The `r`-round unbounded full-information protocol complex `Ξ_{FI_P}^r(K)` (`main.tex:438`). -/
def iterFIStep.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) :
    (r : ℕ) → ChromaticComplex (ChVertex V Proc r) Proc
  | 0 => K
  | r + 1 => fiStep P (iterFIStep P K r)

theorem mem_fiStep_iff {V Proc : Type*} [DecidableEq Proc]
    {P : WriteReadPattern} {K : ChromaticComplex V Proc} {τ : Finset (Proc × Finset V)} :
    τ ∈ (fiStep P K).complex ↔
      τ.Nonempty ∧ ∃ σ ∈ K.complex, ∃ S : Proc → Finset Proc,
        P.Allows (σ.image K.color) S ∧
        ∀ x ∈ τ, x.1 ∈ σ.image K.color ∧ x.2 = σ.filter (fun v => K.color v ∈ S x.1) :=
  Iff.rfl

theorem iterFIStep_zero.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) : iterFIStep P K 0 = K := by
  rw [iterFIStep]

theorem iterFIStep_succ.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) (r : ℕ) :
    iterFIStep P K (r + 1) = fiStep P (iterFIStep P K r) := by
  rw [iterFIStep]

theorem fiStep_color {V Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) :
    (fiStep P K).color = Prod.fst := by
  rw [fiStep]

theorem iterFIStep_color_eq.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) {K L : ChromaticComplex V Proc} (hcol : K.color = L.color) :
    ∀ r : ℕ, (iterFIStep P K r).color = (iterFIStep P L r).color
  | 0 => hcol
  | _ + 1 => rfl

theorem iterChromaticSubdiv_color_eq_iterFIStep.{u} {V Proc : Type u}
    [DecidableEq Proc] (P : WriteReadPattern) (K : ChromaticComplex V Proc) :
    ∀ r : ℕ, (iterChromaticSubdiv K r).color = (iterFIStep P K r).color
  | 0 => rfl
  | _ + 1 => rfl

theorem fiStep_mono_complex {V Proc : Type*} [DecidableEq Proc]
    (P : WriteReadPattern) {K L : ChromaticComplex V Proc}
    (hKL : K.complex ≤ L.complex) (hcol : K.color = L.color) :
    (fiStep P K).complex ≤ (fiStep P L).complex := by
  rintro τ ⟨hne, σ, hσ, S, hS, hτ⟩
  refine ⟨hne, σ, hKL hσ, S, ?_, ?_⟩
  · simpa only [hcol] using hS
  · simpa only [hcol] using hτ

/-- One round of `FI_IIS` yields the exact standard chromatic subdivision `Ch(K)`
(`main.tex:445, 471`). -/
theorem fiStep_iis_eq_chromaticSubdiv {V Proc : Type*} [DecidableEq Proc]
    (K : ChromaticComplex V Proc) :
    fiStep .iis K = chromaticSubdiv K := by
  classical
  ext τ
  · change τ ∈ (fiStep .iis K).complex ↔ τ ∈ (chromaticSubdiv K).complex
    rw [mem_fiStep_iff, mem_chromaticSubdiv_iff]
    constructor
    · rintro ⟨hne, σ, hσ, S, hS, hτ⟩
      refine ⟨hne, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxU, hx2⟩ := hτ x hx
        obtain ⟨v, hvσ, hvcol⟩ := Finset.mem_image.mp hxU
        have hv_mem : v ∈ x.2 := by
          rw [hx2, Finset.mem_filter]
          exact ⟨hvσ, hvcol.symm ▸ hS.self_mem x.1 hxU⟩
        have hsub : x.2 ⊆ σ := by rw [hx2]; exact Finset.filter_subset _ _
        exact ⟨(K.complex.isRelLowerSet_faces hσ).2 hsub ⟨v, hv_mem⟩, v, hv_mem, hvcol⟩
      · intro x hx y hy hxy
        have hx' := (hτ x hx).2
        have hy' := (hτ y hy).2
        exact Prod.ext hxy (by rw [hx', hy', hxy])
      · intro x hx y hy
        obtain ⟨hxU, hx2⟩ := hτ x hx
        obtain ⟨hyU, hy2⟩ := hτ y hy
        rcases hS.containment x.1 hxU y.1 hyU with hsub | hsub
        · left; rw [hx2, hy2]
          intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hsub hv.2⟩
        · right; rw [hx2, hy2]
          intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hsub hv.2⟩
      · intro x hx y hy ⟨v, hvy, hvcol⟩
        obtain ⟨hxU, hx2⟩ := hτ x hx
        obtain ⟨hyU, hy2⟩ := hτ y hy
        rw [hy2, Finset.mem_filter] at hvy
        have hxy : x.1 ∈ S y.1 := hvcol ▸ hvy.2
        have hsub : S x.1 ⊆ S y.1 := hS.immediacy x.1 hxU y.1 hyU hxy
        rw [hx2, hy2]
        intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hsub hw.2⟩
    · rintro ⟨hne, hmem, hcol, hchain, himm⟩
      obtain ⟨xmax, hxmax_mem, hxmax⟩ := Finset.exists_max_image τ (fun x => x.2.card) hne
      have hsub_max : ∀ x ∈ τ, x.2 ⊆ xmax.2 := by
        intro x hx
        rcases hchain x hx xmax hxmax_mem with hle | hge
        · exact hle
        · exact (Finset.eq_of_subset_of_card_le hge (hxmax x hx)).symm.subset
      let σ : Finset V := xmax.2
      have hσ : σ ∈ K.complex := (hmem xmax hxmax_mem).1
      let U : Finset Proc := σ.image K.color
      have hcov : ∀ p ∈ U, (τ.filter (fun x => p ∈ x.2.image K.color)).Nonempty := by
        intro p hp
        exact ⟨xmax, Finset.mem_filter.mpr ⟨hxmax_mem, hp⟩⟩
      let S : Proc → Finset Proc := fun p =>
        if hp : p ∈ U then
          (τ.filter (fun x => p ∈ x.2.image K.color)).inf' (hcov p hp) (fun x => x.2.image K.color)
        else ∅
      have hS_eq_of_mem : ∀ x ∈ τ, S x.1 = x.2.image K.color := by
        intro x hx
        have hxU : x.1 ∈ U := by
          obtain ⟨v, hvx, hvcol⟩ := (hmem x hx).2
          exact Finset.mem_image.mpr ⟨v, hsub_max x hx hvx, hvcol⟩
        simp only [S, hxU, ↓reduceDIte]
        apply le_antisymm
        · have hmem_f : x ∈ τ.filter (fun y => x.1 ∈ y.2.image K.color) := by
            refine Finset.mem_filter.mpr ⟨hx, ?_⟩
            obtain ⟨v, hvx, hvcol⟩ := (hmem x hx).2
            exact Finset.mem_image.mpr ⟨v, hvx, hvcol⟩
          exact Finset.inf'_le (fun y => y.2.image K.color) hmem_f
        · refine Finset.le_inf' (hcov x.1 hxU) _ fun y hy => ?_
          rw [Finset.mem_filter] at hy
          obtain ⟨v, hvy, hvcol⟩ := Finset.mem_image.mp hy.2
          exact Finset.image_subset_image (himm x hx y hy.1 ⟨v, hvy, hvcol⟩)
      have hS_exists_rep : ∀ p ∈ U, ∃ y ∈ τ, p ∈ y.2.image K.color ∧ S p = y.2.image K.color := by
        intro p hp
        let F := τ.filter (fun x => p ∈ x.2.image K.color)
        obtain ⟨ymin, hymin_mem, hymin⟩ :=
          Finset.exists_min_image F (fun x => x.2.card) (hcov p hp)
        have hymin_f := Finset.mem_filter.mp hymin_mem
        refine ⟨ymin, hymin_f.1, hymin_f.2, ?_⟩
        simp only [S, hp, ↓reduceDIte]
        apply le_antisymm
        · exact Finset.inf'_le (fun x => x.2.image K.color) hymin_mem
        · refine Finset.le_inf' (hcov p hp) _ fun z hz => ?_
          have hz_f := Finset.mem_filter.mp hz
          rcases hchain ymin hymin_f.1 z hz_f.1 with hle | hge
          · exact Finset.image_subset_image hle
          · have heq := Finset.eq_of_subset_of_card_le hge (hymin z hz)
            rw [← heq]
      have hS_iis : IsIISScheduleOn U S := by
        refine ⟨fun p hp => by simp [S, hp], ?_, ?_, ?_, ?_⟩
        · intro p hp
          obtain ⟨y, hy, _, hyS⟩ := hS_exists_rep p hp
          rw [hyS]
          exact Finset.image_subset_image (hsub_max y hy)
        · intro p hp
          obtain ⟨y, _, hpy, hyS⟩ := hS_exists_rep p hp
          rwa [hyS]
        · intro p hp q hq
          obtain ⟨yp, hyp, _, hpS⟩ := hS_exists_rep p hp
          obtain ⟨yq, hyq, _, hqS⟩ := hS_exists_rep q hq
          rw [hpS, hqS]
          rcases hchain yp hyp yq hyq with hle | hge
          · exact Or.inl (Finset.image_subset_image hle)
          · exact Or.inr (Finset.image_subset_image hge)
        · intro p hp q hq hpq
          obtain ⟨yq, hyq, _, hqS⟩ := hS_exists_rep q hq
          rw [hqS] at hpq ⊢
          simp only [S, hp, ↓reduceDIte]
          have hmem_f : yq ∈ τ.filter (fun x => p ∈ x.2.image K.color) :=
            Finset.mem_filter.mpr ⟨hyq, hpq⟩
          exact Finset.inf'_le (fun x => x.2.image K.color) hmem_f
      refine ⟨hne, σ, hσ, S, hS_iis, fun x hx => ?_⟩
      have hxU : x.1 ∈ U := by
        obtain ⟨v, hvx, hvcol⟩ := (hmem x hx).2
        exact Finset.mem_image.mpr ⟨v, hsub_max x hx hvx, hvcol⟩
      refine ⟨hxU, ?_⟩
      rw [hS_eq_of_mem x hx]
      exact (K.filter_color_eq_of_subset hσ (hsub_max x hx)).symm
  · rfl

/-- `r`-round `FI_IIS` equals the `r`-fold standard chromatic subdivision `Ch^r(K)`. -/
theorem iterFIStep_iis_eq_iterChromaticSubdiv.{u} {V Proc : Type u}
    [DecidableEq Proc] (K : ChromaticComplex V Proc) :
    ∀ r : ℕ, iterFIStep .iis K r = iterChromaticSubdiv K r
  | 0 => rfl
  | r + 1 => by
    rw [iterFIStep_succ, iterChromaticSubdiv_succ, iterFIStep_iis_eq_iterChromaticSubdiv K r,
      fiStep_iis_eq_chromaticSubdiv]

/-- For every write-read pattern `P ∈ {IC, IAS, IIS}`, the `r`-fold standard chromatic subdivision
is a subcomplex of `Ξ_{FI_P}^r(K)`. -/
theorem iterChromaticSubdiv_le_iterFIStep.{u} {V Proc : Type u} [DecidableEq Proc]
    (P : WriteReadPattern) (K : ChromaticComplex V Proc) :
    ∀ r : ℕ, (iterChromaticSubdiv K r).complex ≤ (iterFIStep P K r).complex
  | 0 => le_rfl
  | r + 1 => by
    have ih := iterChromaticSubdiv_le_iterFIStep P K r
    have hcol : (iterChromaticSubdiv K r).color = (iterFIStep P K r).color := by
      cases r <;> rfl
    rw [iterChromaticSubdiv_succ, iterFIStep_succ, ← fiStep_iis_eq_chromaticSubdiv]
    intro τ hτ
    obtain ⟨hne, σ, hσ, S, hS, hτ'⟩ := hτ
    refine ⟨hne, σ, ih hσ, S, ?_, ?_⟩
    · rw [← hcol]; exact P.allows_of_iis hS
    · simpa only [hcol] using hτ'

/-- `Ξ_{FI_IAS}(K)` is a subcomplex of `Ξ_{FI_IC}(K)`. -/
theorem fiStep_ias_le_ic {V Proc : Type*} [DecidableEq Proc]
    (K : ChromaticComplex V Proc) :
    (fiStep .ias K).complex ≤ (fiStep .ic K).complex := by
  rintro τ ⟨hne, σ, hσ, S, hS, hτ⟩
  exact ⟨hne, σ, hσ, S, isICScheduleOn_of_ias hS, hτ⟩

/-! ### Generic `ITER` Family of Iterated Shared-Memory Algorithms (Algorithm 1) -/

/-- An `R`-round iterated shared-memory algorithm `A ∈ ITER` (`main.tex:370-384, 421-424`).
Each process starts in `initState v` (determined by its input vertex `v`), in round `k : Fin R`
writes `encode k s` to its SWMR register (`none` represents writing `⊥` / staying silent), reads
the shared-memory layer according to the write-read pattern, and updates its local state via
`nextState k s view`. -/
structure IterProtocol (V Proc S E : Type*) (R : ℕ) where
  /-- Initial local state from an input vertex (`next_state(v, ⊥, 0)`). -/
  initState : V → S
  /-- Round-`k` encoding function `ω_k : S → Option E` (`none` represents `⊥`). -/
  encode : Fin R → S → Option E
  /-- Round-`k` state transition function `σ_k : S × (Proc → Option E) → S`. -/
  nextState : Fin R → S → (Proc → Option E) → S

namespace IterProtocol

variable {V Proc S E : Type*} {R : ℕ}

/-- A protocol `A ∈ ITER` uses at most `b` bits per process entry per round (`main.tex:658`) when
in every round `k`, the non-`⊥` image of `encode k` has cardinality at most `2^b - 1`. -/
def UsesAtMostBits (A : IterProtocol V Proc S E R) (b : ℕ) : Prop :=
  ∀ k : Fin R, ∃ F : Finset E, F.card ≤ 2 ^ b - 1 ∧ ∀ s e, A.encode k s = some e → e ∈ F

theorem usesAtMostBits_iff {A : IterProtocol V Proc S E R} {b : ℕ} :
    A.UsesAtMostBits b ↔
      ∀ k : Fin R, ∃ F : Finset E, F.card ≤ 2 ^ b - 1 ∧ ∀ s e, A.encode k s = some e → e ∈ F :=
  Iff.rfl

/-- Execute round `k` of `A` from partial process-state map `st : Proc → Option S` under one-round
schedule `sched : Proc → Finset Proc`. -/
def runRound [DecidableEq Proc] (A : IterProtocol V Proc S E R) (k : Fin R)
    (sched : Proc → Finset Proc) (st : Proc → Option S) (p : Proc) : Option S :=
  match st p with
  | none => none
  | some sp =>
    let view : Proc → Option E := fun q =>
      if q ∈ sched p then (st q).bind (A.encode k) else none
    some (A.nextState k sp view)

theorem runRound_none [DecidableEq Proc] (A : IterProtocol V Proc S E R) (k : Fin R)
    (sched : Proc → Finset Proc) {st : Proc → Option S} {p : Proc} (hp : st p = none) :
    A.runRound k sched st p = none := by
  rw [runRound, hp]

theorem runRound_some [DecidableEq Proc] (A : IterProtocol V Proc S E R) (k : Fin R)
    (sched : Proc → Finset Proc) {st : Proc → Option S} {p : Proc} {sp : S} (hp : st p = some sp) :
    A.runRound k sched st p =
      some (A.nextState k sp
        (fun q => if q ∈ sched p then (st q).bind (A.encode k) else none)) := by
  rw [runRound, hp]

/-- Execute the first `m` rounds (`m ≤ R`) of `A` under schedule sequence `scheds`. -/
def runPrefix [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) :
    (m : ℕ) → m ≤ R → (Proc → Option S)
  | 0, _ => st₀
  | m + 1, hm =>
    A.runRound ⟨m, hm⟩ (scheds ⟨m, hm⟩) (A.runPrefix scheds st₀ m (Nat.le_of_succ_le hm))

theorem runPrefix_zero [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) (h0 : 0 ≤ R) :
    A.runPrefix scheds st₀ 0 h0 = st₀ := by
  rw [runPrefix]

theorem runPrefix_succ [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) (m : ℕ) (hm : m + 1 ≤ R) :
    A.runPrefix scheds st₀ (m + 1) hm =
      A.runRound ⟨m, hm⟩ (scheds ⟨m, hm⟩) (A.runPrefix scheds st₀ m (Nat.le_of_succ_le hm)) := by
  rw [runPrefix]

/-- Final partial process-state map after all `R` rounds of `A`. -/
def runFinal [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) : Proc → Option S :=
  A.runPrefix scheds st₀ R le_rfl

theorem runFinal_eq [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) :
    A.runFinal scheds st₀ = A.runPrefix scheds st₀ R le_rfl := by
  rw [runFinal]

/-- Initial process-state assignment induced by an input face `σ ∈ I.complex`: process `p` gets
`some (A.initState v)` for the unique vertex `v ∈ σ` of color `p`, and `none` if `p` is absent. -/
noncomputable def initStateOn (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (σ : Finset V) (p : Proc) : Option S := by
  classical
  exact if h : ∃ v ∈ σ, I.color v = p then some (A.initState h.choose) else none

theorem initStateOn_eq_some (A : IterProtocol V Proc S E R)
    {I : ChromaticComplex V Proc} {σ : Finset V} (hσ : σ ∈ I.complex) {v : V} (hv : v ∈ σ) :
    A.initStateOn I σ (I.color v) = some (A.initState v) := by
  classical
  have hex : ∃ w ∈ σ, I.color w = I.color v := ⟨v, hv, rfl⟩
  simp only [initStateOn, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  congr 2
  exact I.eq_of_mem_face_of_color_eq hσ hspec.1 hv hspec.2

theorem initStateOn_eq_none [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    {I : ChromaticComplex V Proc} {σ : Finset V} {p : Proc} (hp : p ∉ σ.image I.color) :
    A.initStateOn I σ p = none := by
  classical
  have hnex : ¬ ∃ w ∈ σ, I.color w = p := by
    rintro ⟨w, hw, rfl⟩
    exact hp (Finset.mem_image_of_mem I.color hw)
  simp only [initStateOn, hnex, ↓reduceDIte]

theorem runRound_isSome_iff [DecidableEq Proc] (A : IterProtocol V Proc S E R) (k : Fin R)
    (sched : Proc → Finset Proc) (st : Proc → Option S) (p : Proc) :
    (A.runRound k sched st p).isSome ↔ (st p).isSome := by
  unfold runRound
  cases st p <;> simp

theorem runPrefix_isSome_iff [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (scheds : Fin R → (Proc → Finset Proc)) (st₀ : Proc → Option S) (p : Proc) :
    ∀ (m : ℕ) (hm : m ≤ R), (A.runPrefix scheds st₀ m hm p).isSome ↔ (st₀ p).isSome
  | 0, _ => Iff.rfl
  | m + 1, hm => by
    rw [runPrefix, runRound_isSome_iff,
      runPrefix_isSome_iff A scheds st₀ p m (Nat.le_of_succ_le hm)]

/-- Solo-execution state reached by process `I.color v` after `m ≤ R` rounds starting from input
vertex `v` when no other process writes. -/
def soloState [DecidableEq Proc] (A : IterProtocol V Proc S E R) (I : ChromaticComplex V Proc)
    (v : V) : (m : ℕ) → m ≤ R → S
  | 0, _ => A.initState v
  | m + 1, hm =>
    let sp := A.soloState I v m (Nat.le_of_succ_le hm)
    let k : Fin R := ⟨m, hm⟩
    A.nextState k sp (fun q => if q = I.color v then A.encode k sp else none)

theorem soloState_zero [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (v : V) (h0 : 0 ≤ R) :
    A.soloState I v 0 h0 = A.initState v := by
  rw [soloState]

theorem soloState_succ [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (v : V) (m : ℕ) (hm : m + 1 ≤ R) :
    A.soloState I v (m + 1) hm =
      A.nextState ⟨m, hm⟩ (A.soloState I v m (Nat.le_of_succ_le hm))
        (fun q => if q = I.color v then
          A.encode ⟨m, hm⟩ (A.soloState I v m (Nat.le_of_succ_le hm)) else none) := by
  rw [soloState]

/-- Round-`k` encoding function on input vertices `V` induced by solo executions of `A`
(`main.tex:608`). When `A.encode k` depends only on the initial input, this equals
`A.encode k (A.initState v)`. -/
def soloEncode [DecidableEq Proc] (A : IterProtocol V Proc S E R) (I : ChromaticComplex V Proc)
    (k : Fin R) (v : V) : Option E :=
  A.encode k (A.soloState I v k.val (Nat.le_of_lt k.isLt))

theorem soloEncode_eq [DecidableEq Proc] (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (k : Fin R) (v : V) :
    A.soloEncode I k v = A.encode k (A.soloState I v k.val (Nat.le_of_lt k.isLt)) := by
  rw [soloEncode]

/-- The protocol complex `Ξ_A(sub)` of algorithm `A ∈ ITER` under write-read pattern `P` on a
subcomplex `sub ≤ I.complex` (`main.tex:434-440`). -/
def protocolComplexOn [DecidableEq Proc] (P : WriteReadPattern) (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (sub : PreAbstractSimplicialComplex V) :
    ChromaticComplex (Proc × S) Proc where
  complex :=
    { faces := {τ | τ.Nonempty ∧ ∃ σ ∈ sub, σ ∈ I.complex ∧
        ∃ scheds : Fin R → (Proc → Finset Proc),
          (∀ k, P.Allows (σ.image I.color) (scheds k)) ∧
          ∀ x ∈ τ, A.runFinal scheds (A.initStateOn I σ) x.1 = some x.2}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, σ, hsub, hσ, scheds, hallows, hτ⟩
        exact ⟨hne, fun {τ'} hτ' hne' =>
          ⟨hne', σ, hsub, hσ, scheds, hallows, fun x hx => hτ x (hτ' hx)⟩⟩ }
  color := Prod.fst
  chromatic := by
    rintro τ ⟨-, σ, -, -, scheds, -, hτ⟩ x hx y hy hxy
    have hx' := hτ x hx
    have hy' := hτ y hy
    rw [hxy] at hx'
    exact Prod.ext hxy (Option.some.inj (hx'.symm.trans hy'))

/-- The full protocol complex `Ξ_A(I)` of `A` on the entire input complex `I`. -/
def protocolComplex [DecidableEq Proc] (P : WriteReadPattern) (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) : ChromaticComplex (Proc × S) Proc :=
  A.protocolComplexOn P I I.complex

theorem mem_protocolComplexOn_iff [DecidableEq Proc] {P : WriteReadPattern}
    {A : IterProtocol V Proc S E R} {I : ChromaticComplex V Proc}
    {sub : PreAbstractSimplicialComplex V} {τ : Finset (Proc × S)} :
    τ ∈ (A.protocolComplexOn P I sub).complex ↔
      τ.Nonempty ∧ ∃ σ ∈ sub, σ ∈ I.complex ∧
        ∃ scheds : Fin R → (Proc → Finset Proc),
          (∀ k, P.Allows (σ.image I.color) (scheds k)) ∧
          ∀ x ∈ τ, A.runFinal scheds (A.initStateOn I σ) x.1 = some x.2 :=
  Iff.rfl

theorem mem_protocolComplex_iff [DecidableEq Proc] {P : WriteReadPattern}
    {A : IterProtocol V Proc S E R} {I : ChromaticComplex V Proc} {τ : Finset (Proc × S)} :
    τ ∈ (A.protocolComplex P I).complex ↔
      τ.Nonempty ∧ ∃ σ ∈ I.complex,
        ∃ scheds : Fin R → (Proc → Finset Proc),
          (∀ k, P.Allows (σ.image I.color) (scheds k)) ∧
          ∀ x ∈ τ, A.runFinal scheds (A.initStateOn I σ) x.1 = some x.2 := by
  simp only [protocolComplex, mem_protocolComplexOn_iff]
  constructor
  · rintro ⟨hne, σ, hσ, _, scheds, ha, hτ⟩
    exact ⟨hne, σ, hσ, scheds, ha, hτ⟩
  · rintro ⟨hne, σ, hσ, scheds, ha, hτ⟩
    exact ⟨hne, σ, hσ, hσ, scheds, ha, hτ⟩

theorem protocolComplexOn_color [DecidableEq Proc] (P : WriteReadPattern)
    (A : IterProtocol V Proc S E R) (I : ChromaticComplex V Proc)
    (sub : PreAbstractSimplicialComplex V) :
    (A.protocolComplexOn P I sub).color = Prod.fst := by
  rw [protocolComplexOn]

theorem protocolComplex_color [DecidableEq Proc] (P : WriteReadPattern)
    (A : IterProtocol V Proc S E R) (I : ChromaticComplex V Proc) :
    (A.protocolComplex P I).color = Prod.fst := by
  rw [protocolComplex, protocolComplexOn_color]

theorem protocolComplex_eq_protocolComplexOn [DecidableEq Proc] (P : WriteReadPattern)
    (A : IterProtocol V Proc S E R) (I : ChromaticComplex V Proc) :
    A.protocolComplex P I = A.protocolComplexOn P I I.complex := by
  rw [protocolComplex]

end IterProtocol

/-- A carrier-preserving chromatic isomorphism between protocol complex `Ξ_A(I)` and
`Ξ_{FI_P}^r(I)`: a global chromatic isomorphism `Ξ_A(I) ≅ Ξ_{FI_P}^r(I)` that restricts to an
isomorphism `Ξ_A(sub) ≅ Ξ_{FI_P}^r(sub)` on every subcomplex `sub ≤ I.complex`
(`main.tex:445, 590, 620`). -/
structure ProtocolMapIso.{u} {V Proc : Type u} {S E : Type*} [DecidableEq V] [DecidableEq Proc]
    [DecidableEq S] (P : WriteReadPattern) {R : ℕ} (A : IterProtocol V Proc S E R)
    (I : ChromaticComplex V Proc) (r : ℕ) where
  /-- Global chromatic simplicial isomorphism `Ξ_A(I) ≅ Ξ_{FI_P}^r(I)`. -/
  iso : ChromaticIso (A.protocolComplex P I) (iterFIStep P I r)
  /-- Forward carrier preservation on every subcomplex `sub ≤ I.complex`. -/
  map_sub : ∀ (sub : PreAbstractSimplicialComplex V) (hsub : sub ≤ I.complex),
    ∀ τ ∈ (A.protocolComplexOn P I sub).complex,
      τ.image iso.toFun ∈ (iterFIStep P (I.subcomplex sub hsub) r).complex
  /-- Inverse carrier preservation on every subcomplex `sub ≤ I.complex`. -/
  inv_sub : ∀ (sub : PreAbstractSimplicialComplex V) (hsub : sub ≤ I.complex),
    ∀ τ ∈ (iterFIStep P (I.subcomplex sub hsub) r).complex,
      τ.image iso.invFun ∈ (A.protocolComplexOn P I sub).complex

/-! ### Distinguishability (Definitions 1, 2, 3) -/

/-- Raw vertex distinguishability (literal formula of Definition 1, `main.tex:553-556`):
no adjacent vertex `u` to `v` has another neighbor `x ≠ v` of the same color and same encoding. -/
def IsVertexDistinguishableRaw {V Proc E : Type*} (K : ChromaticComplex V Proc) (ω : V → E)
    (v : V) : Prop :=
  K.IsVertex v ∧
    ∀ u, K.Adj v u → ¬ ∃ x, x ≠ v ∧ K.Adj u x ∧ ω v = ω x ∧ K.color x = K.color v

/-- Active vertex distinguishability for `Option E`-valued encodings (`none` = silent `⊥`,
matching `main.tex:553-556, 658, 699, 741, 876`): `v` writes a non-`⊥` value and satisfies the
distinguishability condition of Definition 1. -/
def IsVertexDistinguishable {V Proc E : Type*} (K : ChromaticComplex V Proc) (ω : V → Option E)
    (v : V) : Prop :=
  (ω v).isSome ∧ IsVertexDistinguishableRaw K ω v

/-- Subcomplex distinguishability (Definition 2, `main.tex:558-560`): every vertex of `B` is
distinguishable in `K` under `ω`. -/
def IsSubcomplexDistinguishable {V Proc E : Type*} (K : ChromaticComplex V Proc)
    (B : PreAbstractSimplicialComplex V) (ω : V → Option E) : Prop :=
  ∀ v, ({v} : Finset V) ∈ B → IsVertexDistinguishable K ω v

/-- Face distinguishability (`main.tex:602`): every vertex of a face `σ` is distinguishable in `K`
under `ω`. -/
def IsFaceDistinguishable {V Proc E : Type*} (K : ChromaticComplex V Proc)
    (σ : Finset V) (ω : V → Option E) : Prop :=
  ∀ v ∈ σ, IsVertexDistinguishable K ω v

/-- Raw face distinguishability under literal Definition 1 (without excluding `⊥`). -/
def IsFaceDistinguishableRaw {V Proc E : Type*} (K : ChromaticComplex V Proc)
    (σ : Finset V) (ω : V → E) : Prop :=
  ∀ v ∈ σ, IsVertexDistinguishableRaw K ω v

theorem isVertexDistinguishableRaw_iff {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {ω : V → E} {v : V} :
    IsVertexDistinguishableRaw K ω v ↔
      K.IsVertex v ∧
        ∀ u, K.Adj v u → ¬ ∃ x, x ≠ v ∧ K.Adj u x ∧ ω v = ω x ∧ K.color x = K.color v :=
  Iff.rfl

theorem isVertexDistinguishable_iff {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {ω : V → Option E} {v : V} :
    IsVertexDistinguishable K ω v ↔ (ω v).isSome ∧ IsVertexDistinguishableRaw K ω v :=
  Iff.rfl

theorem isSubcomplexDistinguishable_iff {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {B : PreAbstractSimplicialComplex V} {ω : V → Option E} :
    IsSubcomplexDistinguishable K B ω ↔ ∀ v, ({v} : Finset V) ∈ B → IsVertexDistinguishable K ω v :=
  Iff.rfl

theorem isFaceDistinguishable_iff {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {σ : Finset V} {ω : V → Option E} :
    IsFaceDistinguishable K σ ω ↔ ∀ v ∈ σ, IsVertexDistinguishable K ω v :=
  Iff.rfl

theorem isFaceDistinguishableRaw_iff {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {σ : Finset V} {ω : V → E} :
    IsFaceDistinguishableRaw K σ ω ↔ ∀ v ∈ σ, IsVertexDistinguishableRaw K ω v :=
  Iff.rfl

/-- The distinguishable subcomplex `D(ωs, I)` of an input complex `I` under a sequence of encoding
functions `ωs : Fin R → V → Option E` (Definition 3, `main.tex:668-676`). By `main.tex:678`, this
is automatically a downward-closed simplicial subcomplex of `I`. -/
def distinguishableSubcomplex {V Proc E : Type*} {R : ℕ}
    (ωs : Fin R → V → Option E) (I : ChromaticComplex V Proc) : ChromaticComplex V Proc where
  complex :=
    { faces := {σ | σ ∈ I.complex ∧ ∃ k : Fin R, IsFaceDistinguishable I σ (ωs k)}
      isRelLowerSet_faces := by
        rintro σ ⟨hσ, k, hk⟩
        refine ⟨(I.complex.isRelLowerSet_faces hσ).1, fun {τ} hτσ hτne =>
          ⟨(I.complex.isRelLowerSet_faces hσ).2 hτσ hτne, k, fun v hv => hk v (hτσ hv)⟩⟩ }
  color := I.color
  chromatic _ hσ := I.chromatic _ hσ.1

theorem distinguishableSubcomplex_le {V Proc E : Type*} {R : ℕ}
    (ωs : Fin R → V → Option E) (I : ChromaticComplex V Proc) :
    (distinguishableSubcomplex ωs I).complex ≤ I.complex :=
  fun _ hσ => hσ.1

theorem mem_distinguishableSubcomplex_iff {V Proc E : Type*} {R : ℕ}
    {ωs : Fin R → V → Option E} {I : ChromaticComplex V Proc} {σ : Finset V} :
    σ ∈ (distinguishableSubcomplex ωs I).complex ↔
      σ ∈ I.complex ∧ ∃ k : Fin R, IsFaceDistinguishable I σ (ωs k) :=
  Iff.rfl

theorem distinguishableSubcomplex_eq_self_iff {V Proc E : Type*} {R : ℕ}
    {ωs : Fin R → V → Option E} {I : ChromaticComplex V Proc} :
    distinguishableSubcomplex ωs I = I ↔
      ∀ σ ∈ I.complex, ∃ k : Fin R, IsFaceDistinguishable I σ (ωs k) := by
  constructor
  · intro heq σ hσ
    have hmem : σ ∈ (distinguishableSubcomplex ωs I).complex := by rw [heq]; exact hσ
    exact hmem.2
  · intro hall
    ext σ
    · change σ ∈ (distinguishableSubcomplex ωs I).complex ↔ σ ∈ I.complex
      rw [mem_distinguishableSubcomplex_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hall σ h⟩⟩
    · rfl

theorem isVertexDistinguishable_imp_raw {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {ω : V → Option E} {v : V} (h : IsVertexDistinguishable K ω v) :
    IsVertexDistinguishableRaw K ω v :=
  h.2

theorem isFaceDistinguishable_imp_raw {V Proc E : Type*} {K : ChromaticComplex V Proc}
    {σ : Finset V} {ω : V → Option E} (h : IsFaceDistinguishable K σ ω) :
    IsFaceDistinguishableRaw K σ ω :=
  fun v hv => (h v hv).2

end Papers.arxiv_2509_13157
