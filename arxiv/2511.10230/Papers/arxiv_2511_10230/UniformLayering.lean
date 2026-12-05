module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth
public import PaperLib.Combinatorics.SimpleGraph.TreeOrder
public import Papers.arxiv_2511_10230.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Uniformly Layered Tree Embeddings, Sources, Parallel Parts, and $P_5$ Diamond Chains

Formalizes the introductory $P_5$ diamond-chain example and Section 4.1 (plus the start of
Section 4.2 up to Observation 4.8) of Humeau, Kanté, Mock, Picavet, and Vigny, *"Testing
$H$-freeness on sparse graphs, the case of bounded expansion"* (`arXiv:2511.10230v1`,
`4-td-algorithm.tex`, lines 6–199, and `counter_example_td.pdf`).

## Main declarations

* `Papers.arxiv_2511_10230.IsUniformlyColored`, `exists_uniformlyColored_subset`,
  `exists_uniformlyColored_subset_real`: uniformly colored copy families and Lemma 4.2.
* `Papers.arxiv_2511_10230.linearOrderRefiningLevel`, `UniformlyLayeredEmbedding`,
  `exists_uniformlyLayeredEmbedding_of_hasTreedepthLe`,
  `exists_uniformlyLayeredEmbedding_of_hasTreedepthLe_real`: uniformly-layered tree embeddings and
  Lemma 4.4.
* `Papers.arxiv_2511_10230.IsSource`, `IsInnerVertex`, `InnerVertex`, `innerSubgraph`,
  `ParallelPart`, `parallelPartOf`, `not_adj_of_isSource`,
  `unique_partition_sources_and_parallelParts`: sources, inner vertices, parallel parts, and
  Observation 4.7.
* `Papers.arxiv_2511_10230.UniformlyLayeredEmbedding.IsCompatibleOrder`,
  `UniformlyLayeredEmbedding.eq_of_isInnerVertex_of_apply_eq`,
  `UniformlyLayeredEmbedding.isSource_of_ne_of_apply_eq`,
  `UniformlyLayeredEmbedding.adj_copyUnionGraph_iff_of_isInnerVertex`,
  `UniformlyLayeredEmbedding.degree_copyUnionGraph_of_isInnerVertex`,
  `UniformlyLayeredEmbedding.degree_copyUnionGraph_of_isSource`: Observation 4.8 and
  neighborhoods in `G[ℋ]`.
* `Papers.arxiv_2511_10230.p5Graph`, `P5DiamondVert`, `p5DiamondGraph`,
  `p5DiamondRecombinedCopy`, `p5DiamondCopy`, `p5DiamondFamily`, `hasTreedepthLe_p5DiamondGraph`:
  the $n$-branch $P_5$ diamond-chain family.

## Source correspondence

* Section 4 intro (`4-td-algorithm.tex:6-36`, `counter_example_td.pdf`) ↔ `p5Graph`,
  `P5DiamondVert`, `p5DiamondColor`, `p5DiamondGraph`, `p5DiamondRecombinedCopy`, `p5DiamondCopy`,
  `p5DiamondFamily`, `card_p5DiamondFamily`, `isUniformlyColored_p5DiamondFamily`,
  `isEdgeDisjointFamily_p5DiamondFamily`, `hasTreedepthLe_p5DiamondGraph`.
* Definition 4.1 (`\label{def-colored}`, `4-td-algorithm.tex:63-69`) & Lemma 4.2
  (`\label{lem:many-uniformly-colored-copies}`, `4-td-algorithm.tex:73-109`) ↔
  `IsUniformlyColored`, `copyCompatibleColorMapEquiv`, `card_filter_compatible_mul_pow`,
  `exists_uniformlyColored_subset`, `exists_uniformlyColored_subset_real`.
* Definition 4.3 (`4-td-algorithm.tex:111-119`) & Lemma 4.4 (`\label{lem:many-layered-copies}`,
  `4-td-algorithm.tex:121-149`) ↔ `UniformlyLayeredEmbedding`,
  `UniformlyLayeredEmbedding.hasTreedepthLe_induce_copyUnionVerts`,
  `exists_uniformlyLayeredEmbedding_of_hasTreedepthLe`,
  `exists_uniformlyLayeredEmbedding_of_hasTreedepthLe_real`.
* Definitions 4.5–4.6 (`\label{def:source}`, `4-td-algorithm.tex:160-176`) & Observation 4.7
  (`4-td-algorithm.tex:178-181`) ↔ `IsSource`, `IsInnerVertex`, `InnerVertex`, `innerSubgraph`,
  `ParallelPart`, `parallelPartOf`, `isSource_bot`, `not_adj_of_isSource`,
  `unique_partition_sources_and_parallelParts`.
* Observation 4.8 (`4-td-algorithm.tex:187-199`) ↔
  `UniformlyLayeredEmbedding.IsCompatibleOrder`,
  `UniformlyLayeredEmbedding.eq_of_isInnerVertex_of_apply_eq`,
  `UniformlyLayeredEmbedding.isSource_of_ne_of_apply_eq`,
  `UniformlyLayeredEmbedding.adj_copyUnionGraph_iff_of_isInnerVertex`,
  `UniformlyLayeredEmbedding.degree_copyUnionGraph_of_isInnerVertex`,
  `UniformlyLayeredEmbedding.degree_copyUnionGraph_of_isSource`.

## Formalization Notes

* In Lemma 4.4 (`4-td-algorithm.tex:128-129, 147`), the statement writes that `G[ℋ']` has a
  uniformly-layered tree embedding of depth `|H|`. Strictly speaking, `G[ℋ']` has treedepth at
  most `|V(H)|` (and can have depth strictly less than `|V(H)|`), while multiple colors sharing a
  level in `treeOrder` are accommodated by choosing a compatible linear order `colorOrder` on `W`
  refining `colorLevel` (as noted in Footnote 2 of `4-td-algorithm.tex:147`).
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. Uniformly Colored Copy Families (`4-td-algorithm.tex:63-109`) -/

section UniformlyColored

variable {H : SimpleGraph W} {G : SimpleGraph V}

/-- A family `ℋ` of copies of `H` in `G` is *uniformly colored* (by the vertices of `H`) if
whenever two copies `h₁, h₂ ∈ ℋ` overlap at a vertex of `G` (`h₁ a₁ = h₂ a₂`), they assign it
the same vertex of `H` (`a₁ = a₂`) (`4-td-algorithm.tex:63-69`). -/
def IsUniformlyColored (ℋ : Finset (SimpleGraph.Copy H G)) : Prop :=
  ∀ ⦃h₁ : SimpleGraph.Copy H G⦄, h₁ ∈ ℋ →
    ∀ ⦃h₂ : SimpleGraph.Copy H G⦄, h₂ ∈ ℋ → ∀ ⦃a₁ a₂ : W⦄, h₁ a₁ = h₂ a₂ → a₁ = a₂

theorem isUniformlyColored_def (ℋ : Finset (SimpleGraph.Copy H G)) :
    IsUniformlyColored ℋ =
      ∀ ⦃h₁ : SimpleGraph.Copy H G⦄, h₁ ∈ ℋ →
        ∀ ⦃h₂ : SimpleGraph.Copy H G⦄, h₂ ∈ ℋ → ∀ ⦃a₁ a₂ : W⦄, h₁ a₁ = h₂ a₂ → a₁ = a₂ := by
  unfold IsUniformlyColored; rfl

@[simp]
theorem isUniformlyColored_iff {ℋ : Finset (SimpleGraph.Copy H G)} :
    IsUniformlyColored ℋ ↔
      ∀ ⦃h₁ : SimpleGraph.Copy H G⦄, h₁ ∈ ℋ →
        ∀ ⦃h₂ : SimpleGraph.Copy H G⦄, h₂ ∈ ℋ → ∀ ⦃a₁ a₂ : W⦄, h₁ a₁ = h₂ a₂ → a₁ = a₂ := Iff.rfl

theorem IsUniformlyColored.empty : IsUniformlyColored (∅ : Finset (SimpleGraph.Copy H G)) :=
  fun _ hh ↦ False.elim (Finset.notMem_empty _ hh)

theorem IsUniformlyColored.singleton (h : SimpleGraph.Copy H G) :
    IsUniformlyColored ({h} : Finset (SimpleGraph.Copy H G)) := by
  intro h₁ hh₁ h₂ hh₂ a₁ a₂ heq
  rw [Finset.mem_singleton] at hh₁ hh₂; rw [hh₁, hh₂] at heq; exact h.injective heq

theorem IsUniformlyColored.subset {ℋ' ℋ : Finset (SimpleGraph.Copy H G)}
    (hsub : ℋ' ⊆ ℋ) (hcol : IsUniformlyColored ℋ) : IsUniformlyColored ℋ' :=
  fun _ hh₁ _ hh₂ _ _ heq ↦ hcol (hsub hh₁) (hsub hh₂) heq

/-- Any family of copies `ℋ` compatible with a global color assignment `f : V → W`
(`∀ h ∈ ℋ, ∀ a, f (h a) = a`) is uniformly colored (`4-td-algorithm.tex:85-88`). -/
theorem IsUniformlyColored.of_colorMap {ℋ : Finset (SimpleGraph.Copy H G)}
    (f : V → W) (hf : ∀ h ∈ ℋ, ∀ a : W, f (h a) = a) : IsUniformlyColored ℋ :=
  fun _ hh₁ _ hh₂ a₁ a₂ heq ↦ (hf _ hh₁ a₁).symm.trans ((congrArg f heq).trans (hf _ hh₂ a₂))

/-- Any uniformly colored family `ℋ` on a nonempty vertex type `W` admits a global color map
`f : V → W` compatible with all copies in `ℋ`. -/
theorem IsUniformlyColored.exists_colorMap [Nonempty W] {ℋ : Finset (SimpleGraph.Copy H G)}
    (hcol : IsUniformlyColored ℋ) : ∃ f : V → W, ∀ h ∈ ℋ, ∀ a : W, f (h a) = a := by
  classical
  let f : V → W := fun v ↦
    if hex : ∃ a : W, ∃ h ∈ ℋ, h a = v then hex.choose else Classical.arbitrary W
  refine ⟨f, fun h hh a ↦ ?_⟩
  have hex : ∃ a' : W, ∃ h' ∈ ℋ, h' a' = h a := ⟨a, h, hh, rfl⟩
  rcases hex.choose_spec with ⟨h', hh', heq⟩
  dsimp only [f]; simp only [hex, ↓reduceDIte]; exact hcol hh' hh heq

/-- For a fixed copy `h : SimpleGraph.Copy H G`, global colorings `f : V → W` compatible with `h`
(`∀ a : W, f (h a) = a`) correspond bijectively to functions `(copyVertexFinset h)ᶜ → W`. -/
noncomputable def copyCompatibleColorMapEquiv [Fintype W] [Fintype V] [DecidableEq V]
    (h : SimpleGraph.Copy H G) :
    {f : V → W // ∀ a : W, f (h a) = a} ≃ (((copyVertexFinset h)ᶜ : Finset V) → W) where
  toFun f u := f.1 u.1
  invFun g :=
    ⟨fun v ↦ if hv : v ∈ copyVertexFinset h then ((mem_copyVertexFinset h).mp hv).choose
      else g ⟨v, Finset.mem_compl.mpr hv⟩,
    fun a ↦ by
      have ha : h a ∈ copyVertexFinset h := apply_mem_copyVertexFinset h a
      simp only [ha, ↓reduceDIte]; exact h.injective ((mem_copyVertexFinset h).mp ha).choose_spec⟩
  left_inv f := by
    ext v; dsimp only; by_cases hv : v ∈ copyVertexFinset h
    · simp only [hv, ↓reduceDIte]
      exact (f.2 _).symm.trans (congrArg f.1 ((mem_copyVertexFinset h).mp hv).choose_spec)
    · simp only [hv, ↓reduceDIte]
  right_inv g := by
    ext ⟨v, hv⟩; have hv' : v ∉ copyVertexFinset h := Finset.mem_compl.mp hv
    simp only [hv', ↓reduceDIte]

/-- The number of functions `f : V → W` compatible with a fixed copy `h : SimpleGraph.Copy H G`,
multiplied by `|W| ^ |W|`, equals `|W| ^ |V| = Fintype.card (V → W)`. -/
theorem card_filter_compatible_mul_pow [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (h : SimpleGraph.Copy H G) :
    ((Finset.univ : Finset (V → W)).filter (fun f ↦ ∀ a : W, f (h a) = a)).card *
      (Fintype.card W) ^ (Fintype.card W) = Fintype.card (V → W) := by
  have hcard : ((Finset.univ : Finset (V → W)).filter (fun f ↦ ∀ a : W, f (h a) = a)).card =
      (Fintype.card W) ^ (Fintype.card V - Fintype.card W) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (copyCompatibleColorMapEquiv h),
      Fintype.card_fun, Fintype.card_coe, Finset.card_compl, card_copyVertexFinset]
  rw [hcard, ← pow_add, Nat.sub_add_cancel (Fintype.card_le_of_injective h h.injective),
    Fintype.card_fun]

/-- Every finite family `ℋ` of copies of `H` in `G` contains a uniformly colored subfamily
`ℋ' ⊆ ℋ` satisfying `ℋ.card ≤ ℋ'.card * (Fintype.card W) ^ (Fintype.card W)`
(`4-td-algorithm.tex:73-109`). -/
theorem exists_uniformlyColored_subset [Fintype W] [Finite V]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    ∃ ℋ' ⊆ ℋ, IsUniformlyColored ℋ' ∧
      ℋ.card ≤ ℋ'.card * (Fintype.card W) ^ (Fintype.card W) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hW : IsEmpty W
  · exact ⟨ℋ, Finset.Subset.rfl, fun _ _ _ _ a₁ _ _ ↦ IsEmpty.elim hW a₁, by simp⟩
  · rw [not_isEmpty_iff] at hW
    let compat (f : V → W) := ℋ.filter (fun h ↦ ∀ a : W, f (h a) = a)
    have hsum : (∑ _ : V → W, ℋ.card) ≤
        ∑ f : V → W, (compat f).card * (Fintype.card W) ^ (Fintype.card W) := by
      rw [← Finset.sum_mul]
      have hswap : (∑ f : V → W, (compat f).card) =
          ∑ h ∈ ℋ, ((Finset.univ : Finset (V → W)).filter
            (fun f ↦ ∀ a : W, f (h a) = a)).card := by
        simp only [compat, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hswap, Finset.sum_mul]
      have hrhs : (∑ h ∈ ℋ, ((Finset.univ : Finset (V → W)).filter
          (fun f ↦ ∀ a : W, f (h a) = a)).card * (Fintype.card W) ^ (Fintype.card W)) =
          ∑ _ ∈ ℋ, Fintype.card (V → W) :=
        Finset.sum_congr rfl fun h _ ↦ card_filter_compatible_mul_pow h
      rw [hrhs, Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul,
        mul_comm]
    obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := V → W)) hsum
    exact ⟨compat f, Finset.filter_subset _ _,
      IsUniformlyColored.of_colorMap f fun h hh ↦ (Finset.mem_filter.mp hh).2, hf⟩

/-- Real-valued division form of extracting a uniformly colored subfamily
(`4-td-algorithm.tex:73-109`). -/
theorem exists_uniformlyColored_subset_real [Fintype W] [Finite V] [DecidableRel H.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    ∃ ℋ' ⊆ ℋ, IsUniformlyColored ℋ' ∧
      (IsEdgeDisjointFamily ℋ → IsEdgeDisjointFamily ℋ') ∧
      (ℋ.card : ℝ) / ((Fintype.card W : ℝ) ^ (Fintype.card W)) ≤ (ℋ'.card : ℝ) := by
  obtain ⟨ℋ', hsub, hcol, hcard⟩ := exists_uniformlyColored_subset ℋ
  refine ⟨ℋ', hsub, hcol, fun hdisj ↦ hdisj.subset hsub, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card W : ℝ) ^ (Fintype.card W) := by
    rcases Nat.eq_zero_or_pos (Fintype.card W) with h0 | hpos
    · simp [h0]
    · exact pow_pos (Nat.cast_pos.mpr hpos) _
  rw [div_le_iff₀ hpos]; exact_mod_cast hcard

end UniformlyColored

/-! ### 2. Uniformly-Layered Tree Embeddings (`4-td-algorithm.tex:111-149`) -/

section UniformlyLayered

variable {H : SimpleGraph W} {G : SimpleGraph V}

/-- Construct a `LinearOrder W` on a finite type `W` refining a given level function `ℓ : W → ℕ`,
so that `ℓ a < ℓ b` implies `a < b` (`4-td-algorithm.tex:147, 187`). -/
@[instance_reducible]
noncomputable def linearOrderRefiningLevel [Fintype W] (ℓ : W → ℕ) : LinearOrder W :=
  let e := Fintype.equivFin W
  let encode : W → ℕ := fun a ↦ ℓ a * (Fintype.card W + 1) + (e a : ℕ)
  have henc : Function.Injective encode := by
    intro a b hab; dsimp only [encode] at hab
    have ha : (e a : ℕ) < Fintype.card W + 1 := Nat.lt_succ_of_lt (e a).isLt
    have hb : (e b : ℕ) < Fintype.card W + 1 := Nat.lt_succ_of_lt (e b).isLt
    have hdiv : ℓ a = ℓ b := by
      rcases lt_trichotomy (ℓ a) (ℓ b) with hlt | heq | hgt
      · have h1 := Nat.mul_le_mul_right (Fintype.card W + 1) hlt; rw [Nat.succ_mul] at h1; omega
      · exact heq
      · have h1 := Nat.mul_le_mul_right (Fintype.card W + 1) hgt; rw [Nat.succ_mul] at h1; omega
    rw [hdiv] at hab; exact e.injective (Fin.ext (Nat.add_left_cancel hab))
  LinearOrder.lift' encode henc

/-- Strict inequalities in `ℓ : W → ℕ` are preserved by `linearOrderRefiningLevel ℓ`. -/
theorem lt_linearOrderRefiningLevel_of_lt [Fintype W] (ℓ : W → ℕ) {a b : W} (hlt : ℓ a < ℓ b) :
    @LT.lt W (linearOrderRefiningLevel ℓ).toLT a b := by
  unfold linearOrderRefiningLevel
  let e := Fintype.equivFin W
  change ℓ a * (Fintype.card W + 1) + (e a : ℕ) < ℓ b * (Fintype.card W + 1) + (e b : ℕ)
  have ha : (e a : ℕ) < Fintype.card W + 1 := Nat.lt_succ_of_lt (e a).isLt
  have h1 := Nat.mul_le_mul_right (Fintype.card W + 1) hlt; rw [Nat.succ_mul] at h1; omega

/-- A *uniformly-layered tree embedding* for a family `ℋ` of copies of `H` in `G`
(`4-td-algorithm.tex:111-149, 187`): `ℋ` is uniformly colored, `treeOrder` is a tree embedding
of `G[ℋ]` mapping every copy of vertex `a : W` to level `colorLevel a`, and `colorOrder` is a
linear order on `W` refining `colorLevel`. -/
structure UniformlyLayeredEmbedding [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (ℋ : Finset (SimpleGraph.Copy H G)) where
  /-- The copy family `ℋ` is uniformly colored. -/
  uniformlyColored : IsUniformlyColored ℋ
  /-- The underlying tree order on `V`. -/
  treeOrder : TreeOrder V
  /-- The tree order is a tree embedding of `G[ℋ]`. -/
  isTreeEmbedding : IsTreeEmbedding (copyUnionGraph ℋ) treeOrder
  /-- Level in `treeOrder` assigned to each vertex color of `H`. -/
  colorLevel : W → ℕ
  /-- Every copy in `ℋ` places each vertex `a` of `H` at level `colorLevel a`. -/
  level_apply : ∀ ⦃h : SimpleGraph.Copy H G⦄, h ∈ ℋ → ∀ a : W,
    treeOrder.level (h a) = colorLevel a
  /-- Linear order on `W` refining `colorLevel`. -/
  colorOrder : LinearOrder W
  /-- Strict level inequalities in `colorLevel` are preserved by `colorOrder`. -/
  colorLevel_lt_imp_lt : ∀ ⦃a b : W⦄, colorLevel a < colorLevel b →
    @LT.lt W colorOrder.toLT a b

namespace UniformlyLayeredEmbedding

variable [Fintype V] {ℋ : Finset (SimpleGraph.Copy H G)}

@[simp]
theorem level_eq_colorLevel (U : UniformlyLayeredEmbedding ℋ) {h : SimpleGraph.Copy H G}
    (hh : h ∈ ℋ) (a : W) : U.treeOrder.level (h a) = U.colorLevel a := U.level_apply hh a

/-- Uniformly-layered tree embeddings restrict downward to any subfamily `ℋ' ⊆ ℋ`. -/
def restrict (U : UniformlyLayeredEmbedding ℋ) {ℋ' : Finset (SimpleGraph.Copy H G)}
    (hsub : ℋ' ⊆ ℋ) : UniformlyLayeredEmbedding ℋ' where
  uniformlyColored := U.uniformlyColored.subset hsub
  treeOrder := U.treeOrder
  isTreeEmbedding := U.isTreeEmbedding.mono (copyUnionGraph_mono hsub)
  colorLevel := U.colorLevel
  level_apply := fun _ hh a ↦ U.level_apply (hsub hh) a
  colorOrder := U.colorOrder
  colorLevel_lt_imp_lt := U.colorLevel_lt_imp_lt

/-- Two copies `h₁, h₂ ∈ ℋ` with a common descendant `v` below `h₁ a` and `h₂ a` in `U.treeOrder`
agree on `a` (`h₁ a = h₂ a`). -/
theorem apply_eq_of_le_of_le (U : UniformlyLayeredEmbedding ℋ)
    {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) {a : W} {v : V}
    (hle₁ : U.treeOrder.le (h₁ a) v) (hle₂ : U.treeOrder.le (h₂ a) v) : h₁ a = h₂ a := by
  refine U.treeOrder.eq_of_le_of_le_of_level_eq hle₁ hle₂ ?_
  rw [U.level_eq_colorLevel hh₁, U.level_eq_colorLevel hh₂]

/-- The restriction of `U.treeOrder` to the active vertex set `copyUnionVerts ℋ` of `G[ℋ]`
(`4-td-algorithm.tex:148`). -/
def inducedTreeOrder [Fintype W] [DecidableEq V] (U : UniformlyLayeredEmbedding ℋ) :
    TreeOrder (copyUnionVerts ℋ) :=
  U.treeOrder.comap (Function.Embedding.subtype (· ∈ copyUnionVerts ℋ))

@[simp]
theorem inducedTreeOrder_le [Fintype W] [DecidableEq V] (U : UniformlyLayeredEmbedding ℋ)
    {u v : copyUnionVerts ℋ} : U.inducedTreeOrder.le u v ↔ U.treeOrder.le u.1 v.1 := by
  unfold inducedTreeOrder; exact TreeOrder.comap_le _ _

/-- `U.inducedTreeOrder` is a tree embedding of `(copyUnionGraph ℋ).induce (copyUnionVerts ℋ)`. -/
theorem isTreeEmbedding_inducedTreeOrder [Fintype W] [DecidableEq V]
    (U : UniformlyLayeredEmbedding ℋ) :
    IsTreeEmbedding ((copyUnionGraph ℋ).induce (copyUnionVerts ℋ : Set V)) U.inducedTreeOrder :=
  U.isTreeEmbedding.induce (copyUnionVerts ℋ : Set V)

/-- The depth of `U.inducedTreeOrder` on `copyUnionVerts ℋ` is at most `|W|`
(`4-td-algorithm.tex:128-129, 147-148`). -/
theorem depth_inducedTreeOrder_le [Fintype W] [DecidableEq V]
    (U : UniformlyLayeredEmbedding ℋ) : U.inducedTreeOrder.depth ≤ Fintype.card W := by
  classical
  rw [TreeOrder.depth_def]; refine Finset.sup_le fun v _ ↦ ?_
  rcases mem_copyUnionVerts.mp v.2 with ⟨h, hh, a, hva⟩
  let L : Finset ℕ := Finset.univ.image U.colorLevel
  have hvL : U.treeOrder.level v.1 ∈ L :=
    hva ▸ U.level_eq_colorLevel hh a ▸ Finset.mem_image_of_mem U.colorLevel (Finset.mem_univ a)
  have hanc : (U.inducedTreeOrder.ancestors v).card ≤ (L.erase (U.treeOrder.level v.1)).card := by
    refine Finset.card_le_card_of_injOn (fun u : copyUnionVerts ℋ ↦ U.treeOrder.level u.1)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hlev ↦ ?_)
    · rw [Finset.mem_coe, TreeOrder.mem_ancestors] at hu
      rcases mem_copyUnionVerts.mp u.2 with ⟨h', hh', b, hub⟩
      have huL : U.treeOrder.level u.1 ∈ L :=
        hub ▸ U.level_eq_colorLevel hh' b ▸ Finset.mem_image_of_mem U.colorLevel (Finset.mem_univ b)
      have hlt := U.treeOrder.level_lt_of_lt (U.inducedTreeOrder_le.mp hu.1)
        (fun heq ↦ hu.2 (Subtype.ext heq))
      exact Finset.mem_erase.mpr ⟨hlt.ne, huL⟩
    · rw [Finset.mem_coe, TreeOrder.mem_ancestors] at hu₁ hu₂
      exact Subtype.ext (U.treeOrder.eq_of_le_of_le_of_level_eq
        (U.inducedTreeOrder_le.mp hu₁.1) (U.inducedTreeOrder_le.mp hu₂.1) hlev)
  have h1 : U.inducedTreeOrder.level v + 1 ≤ L.card := by
    rw [TreeOrder.level_def]
    exact (Nat.add_le_add_right hanc 1).trans_eq (Finset.card_erase_add_one hvL)
  exact h1.trans Finset.card_image_le

/-- The active-vertex induced subgraph of `G[ℋ]` has treedepth at most `|W|`. -/
theorem hasTreedepthLe_induce_copyUnionVerts [Fintype W] [DecidableEq V]
    (U : UniformlyLayeredEmbedding ℋ) :
    HasTreedepthLe ((copyUnionGraph ℋ).induce (copyUnionVerts ℋ : Set V)) (Fintype.card W) :=
  hasTreedepthLe_iff_exists_treeOrder_depth_le.mpr
    ⟨U.inducedTreeOrder, U.isTreeEmbedding_inducedTreeOrder, U.depth_inducedTreeOrder_le⟩

/-- The treedepth of `(copyUnionGraph ℋ).induce (copyUnionVerts ℋ)` is at most `|W|`. -/
theorem treedepth_induce_copyUnionVerts_le [Fintype W] [DecidableEq V]
    (U : UniformlyLayeredEmbedding ℋ) :
    treedepth ((copyUnionGraph ℋ).induce (copyUnionVerts ℋ : Set V)) ≤ Fintype.card W :=
  treedepth_le_iff.mpr U.hasTreedepthLe_induce_copyUnionVerts

end UniformlyLayeredEmbedding

/-- Given a finite graph `G` of treedepth at most `d` and a uniformly colored family `ℋ` of copies
of `H` in `G`, there exist a subfamily `ℋ' ⊆ ℋ` and a uniformly-layered tree embedding of `ℋ'`
with `ℋ.card ≤ ℋ'.card * d ^ (Fintype.card W)` (`4-td-algorithm.tex:121-149`). -/
theorem exists_uniformlyLayeredEmbedding_of_hasTreedepthLe [Fintype W] [Fintype V]
    {d : ℕ} (htd : HasTreedepthLe G d) {ℋ : Finset (SimpleGraph.Copy H G)}
    (hcol : IsUniformlyColored ℋ) :
    ∃ (ℋ' : Finset (SimpleGraph.Copy H G)) (_ : ℋ' ⊆ ℋ),
      Nonempty (UniformlyLayeredEmbedding ℋ') ∧ ℋ.card ≤ ℋ'.card * d ^ (Fintype.card W) := by
  classical
  obtain ⟨T, hT, hdepth⟩ := hasTreedepthLe_iff_exists_treeOrder_depth_le.mp htd
  by_cases hne : ℋ.Nonempty
  · let tupleOf (h : SimpleGraph.Copy H G) : W → Fin d :=
      fun a ↦ ⟨T.level (h a), (T.level_lt_depth (h a)).trans_le hdepth⟩
    let fiber (ℓ : W → Fin d) := ℋ.filter (fun h ↦ tupleOf h = ℓ)
    rcases hne with ⟨h₀, _⟩
    have hpart : (∑ ℓ : W → Fin d, (fiber ℓ).card) = ℋ.card := by
      simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
        (f := tupleOf) (s := ℋ) (t := (Finset.univ : Finset (W → Fin d)))
        (fun h _ ↦ Finset.mem_univ (tupleOf h))).symm
    have hsum : (∑ _ : W → Fin d, ℋ.card) ≤
        ∑ ℓ : W → Fin d, (fiber ℓ).card * d ^ (Fintype.card W) := by
      rw [← Finset.sum_mul, hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_fun, Fintype.card_fin, mul_comm]
    obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_le_of_sum_le ⟨tupleOf h₀, Finset.mem_univ _⟩ hsum
    have hsub : fiber ℓ ⊆ ℋ := Finset.filter_subset _ _
    let levelFun : W → ℕ := fun a ↦ (ℓ a : ℕ)
    exact ⟨fiber ℓ, hsub, ⟨⟨hcol.subset hsub, T, hT.mono (copyUnionGraph_le _), levelFun,
      fun h hh a ↦ congrArg Fin.val (congrFun (Finset.mem_filter.mp hh).2 a),
      linearOrderRefiningLevel levelFun,
      fun _ _ hlt ↦ lt_linearOrderRefiningLevel_of_lt levelFun hlt⟩⟩, hℓ⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    let levelFun : W → ℕ := fun _ ↦ 0
    exact ⟨∅, Finset.Subset.rfl, ⟨⟨IsUniformlyColored.empty, T, hT.mono (copyUnionGraph_le _),
      levelFun, fun _ hh ↦ False.elim (Finset.notMem_empty _ hh),
      linearOrderRefiningLevel levelFun,
      fun _ _ hlt ↦ lt_linearOrderRefiningLevel_of_lt levelFun hlt⟩⟩, by simp⟩

/-- Real-valued division form for extracting a subfamily admitting a uniformly-layered tree
embedding (`4-td-algorithm.tex:121-149`). -/
theorem exists_uniformlyLayeredEmbedding_of_hasTreedepthLe_real [Fintype W] [Fintype V]
    [DecidableRel H.Adj] {d : ℕ} (hd : 0 < d) (htd : HasTreedepthLe G d)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hcol : IsUniformlyColored ℋ) :
    ∃ (ℋ' : Finset (SimpleGraph.Copy H G)) (_ : ℋ' ⊆ ℋ),
      Nonempty (UniformlyLayeredEmbedding ℋ') ∧
      (IsEdgeDisjointFamily ℋ → IsEdgeDisjointFamily ℋ') ∧
      (ℋ.card : ℝ) / ((d : ℝ) ^ (Fintype.card W)) ≤ (ℋ'.card : ℝ) := by
  obtain ⟨ℋ', hsub, hU, hcard⟩ := exists_uniformlyLayeredEmbedding_of_hasTreedepthLe htd hcol
  refine ⟨ℋ', hsub, hU, fun hdisj ↦ hdisj.subset hsub, ?_⟩
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hd) _)]; exact_mod_cast hcard

end UniformlyLayered

/-! ### 3. Sources, Inner Vertices, and Parallel Parts (`4-td-algorithm.tex:159-181`) -/

section SourcesAndParts

variable (H : SimpleGraph W) [LinearOrder W]

/-- A vertex `v` of `H` is a *source* (with respect to `[LinearOrder W]`) if it is not adjacent to
any of its predecessors `u < v` (`4-td-algorithm.tex:160-166`). -/
def IsSource (v : W) : Prop := ∀ ⦃u : W⦄, u < v → ¬ H.Adj u v

theorem isSource_def (v : W) : IsSource H v = ∀ ⦃u : W⦄, u < v → ¬ H.Adj u v := by
  unfold IsSource; rfl

@[simp]
theorem isSource_iff {v : W} : IsSource H v ↔ ∀ ⦃u : W⦄, u < v → ¬ H.Adj u v := Iff.rfl

/-- A vertex `v` of `H` is an *inner vertex* (with respect to `[LinearOrder W]`) if it is adjacent
to at least one predecessor `u < v` (`4-td-algorithm.tex:160-166`). -/
def IsInnerVertex (v : W) : Prop := ∃ u < v, H.Adj u v

theorem isInnerVertex_def (v : W) : IsInnerVertex H v = ∃ u < v, H.Adj u v := by
  unfold IsInnerVertex; rfl

@[simp]
theorem isInnerVertex_iff {v : W} : IsInnerVertex H v ↔ ∃ u < v, H.Adj u v := Iff.rfl

variable {H}

instance instDecidablePredIsSource [Fintype W] [DecidableRel H.Adj] :
    DecidablePred (IsSource H) :=
  fun v ↦ decidable_of_iff (∀ u : W, u < v → ¬ H.Adj u v) (isSource_iff (H := H)).symm

instance instDecidablePredIsInnerVertex [Fintype W] [DecidableRel H.Adj] :
    DecidablePred (IsInnerVertex H) :=
  fun v ↦ decidable_of_iff (∃ u : W, u < v ∧ H.Adj u v) (isInnerVertex_iff (H := H)).symm

theorem not_isSource_iff_isInnerVertex {v : W} : ¬ IsSource H v ↔ IsInnerVertex H v := by
  simp [isSource_iff, isInnerVertex_iff]

theorem IsSource.not_isInnerVertex {v : W} (h : IsSource H v) : ¬ IsInnerVertex H v :=
  fun hin ↦ not_isSource_iff_isInnerVertex.mpr hin h

/-- The minimal vertex in a bounded-below linear order on `W` is always a source
(`4-td-algorithm.tex:168`). -/
theorem isSource_bot [OrderBot W] (H : SimpleGraph W) : IsSource H (⊥ : W) :=
  fun _ hlt ↦ False.elim (not_lt_bot hlt)

/-- The set of sources of `H` is an independent set in `H` (`4-td-algorithm.tex:180-181`). -/
theorem not_adj_of_isSource {u v : W} (hu : IsSource H u) (hv : IsSource H v) : ¬ H.Adj u v := by
  intro hadj
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hv hlt hadj
  · exact H.loopless.irrefl u hadj
  · exact hu hgt hadj.symm

theorem IsSource.lt_of_adj {s u : W} (hs : IsSource H s) (hadj : H.Adj s u) : s < u := by
  rcases lt_trichotomy s u with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (H.loopless.irrefl s hadj)
  · exact False.elim (hs hgt hadj.symm)

theorem IsSource.isInnerVertex_of_adj {s u : W} (hs : IsSource H s) (hadj : H.Adj s u) :
    IsInnerVertex H u := ⟨s, hs.lt_of_adj hadj, hadj⟩

/-- The subtype of inner vertices of `H`. -/
abbrev InnerVertex (H : SimpleGraph W) : Type _ := {v : W // IsInnerVertex H v}

/-- The induced subgraph of `H` on its inner vertices (`4-td-algorithm.tex:173-174`). -/
def innerSubgraph (H : SimpleGraph W) : SimpleGraph (InnerVertex H) :=
  H.induce {v : W | IsInnerVertex H v}

theorem innerSubgraph_def (H : SimpleGraph W) :
    innerSubgraph H = H.induce {v : W | IsInnerVertex H v} := by unfold innerSubgraph; rfl

@[simp]
theorem innerSubgraph_adj {u v : InnerVertex H} :
    (innerSubgraph H).Adj u v ↔ H.Adj u.1 v.1 := by unfold innerSubgraph; rfl

instance instDecidableRelInnerSubgraphAdj [DecidableRel H.Adj] :
    DecidableRel (innerSubgraph H).Adj :=
  fun u v ↦ decidable_of_iff (H.Adj u.1 v.1) innerSubgraph_adj.symm

/-- A *parallel part* of `H` is a connected component of `innerSubgraph H`, i.e., a maximal
connected subgraph of `H` containing no source (`4-td-algorithm.tex:173-175`). -/
abbrev ParallelPart (H : SimpleGraph W) : Type _ := (innerSubgraph H).ConnectedComponent

/-- The parallel part containing a given inner vertex `u : InnerVertex H`. -/
def parallelPartOf (H : SimpleGraph W) (u : InnerVertex H) : ParallelPart H :=
  (innerSubgraph H).connectedComponentMk u

@[simp]
theorem parallelPartOf_eq_iff {u v : InnerVertex H} :
    parallelPartOf H u = parallelPartOf H v ↔ (innerSubgraph H).Reachable u v :=
  SimpleGraph.ConnectedComponent.eq

namespace ParallelPart

/-- The finset of vertices of `W` belonging to a parallel part `P : ParallelPart H`. -/
noncomputable def verts [Fintype W] (P : ParallelPart H) : Finset W := by
  classical
  exact (Finset.univ.filter (fun u : InnerVertex H ↦ parallelPartOf H u = P)).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem mem_verts [Fintype W] {P : ParallelPart H} {v : W} :
    v ∈ P.verts ↔ ∃ hv : IsInnerVertex H v, parallelPartOf H ⟨v, hv⟩ = P := by
  unfold verts; classical
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨_, hu⟩, hP, rfl⟩ ↦ ⟨hu, hP⟩, fun ⟨hv, hP⟩ ↦ ⟨⟨v, hv⟩, hP, rfl⟩⟩

theorem verts_nonempty [Fintype W] (P : ParallelPart H) : P.verts.Nonempty := by
  obtain ⟨u, rfl⟩ := P.exists_rep; exact ⟨u.1, mem_verts.mpr ⟨u.2, rfl⟩⟩

theorem isInnerVertex_of_mem_verts [Fintype W] {P : ParallelPart H} {v : W}
    (hv : v ∈ P.verts) : IsInnerVertex H v := (mem_verts.mp hv).1

theorem not_isSource_of_mem_verts [Fintype W] {P : ParallelPart H} {v : W}
    (hv : v ∈ P.verts) : ¬ IsSource H v :=
  not_isSource_iff_isInnerVertex.mpr (isInnerVertex_of_mem_verts hv)

theorem disjoint_verts [Fintype W] {P₁ P₂ : ParallelPart H} (hne : P₁ ≠ P₂) :
    Disjoint P₁.verts P₂.verts :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((mem_verts.mp hv₁).2.symm.trans (mem_verts.mp hv₂).2)

theorem eq_of_mem_verts_of_adj [Fintype W] {P₁ P₂ : ParallelPart H} {u v : W}
    (hu : u ∈ P₁.verts) (hv : v ∈ P₂.verts) (hadj : H.Adj u v) : P₁ = P₂ := by
  rcases mem_verts.mp hu with ⟨_, rfl⟩; rcases mem_verts.mp hv with ⟨_, rfl⟩
  exact parallelPartOf_eq_iff.mpr (Adj.reachable (innerSubgraph_adj.mpr hadj))

theorem mem_verts_or_isSource_of_adj [Fintype W] {P : ParallelPart H} {u w : W}
    (hu : u ∈ P.verts) (hadj : H.Adj u w) : w ∈ P.verts ∨ IsSource H w := by
  by_cases hw : IsSource H w
  · exact Or.inr hw
  · left; rcases mem_verts.mp hu with ⟨_, rfl⟩
    exact mem_verts.mpr ⟨not_isSource_iff_isInnerVertex.mp hw,
      parallelPartOf_eq_iff.mpr (Adj.reachable (innerSubgraph_adj.mpr hadj.symm))⟩

theorem exists_walk_subset_verts [Fintype W] {P : ParallelPart H} {u v : W}
    (hu : u ∈ P.verts) (hv : v ∈ P.verts) :
    ∃ w : H.Walk u v, ∀ x ∈ w.support, x ∈ P.verts := by
  rcases mem_verts.mp hu with ⟨_, rfl⟩; rcases mem_verts.mp hv with ⟨_, hP⟩
  obtain ⟨w⟩ := parallelPartOf_eq_iff.mp hP.symm
  let f : innerSubgraph H →g H := ⟨Subtype.val, fun hadj ↦ innerSubgraph_adj.mp hadj⟩
  refine ⟨w.map f, fun x hx ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
  exact mem_verts.mpr ⟨y.2, parallelPartOf_eq_iff.mpr (w.takeUntil y hy).reachable.symm⟩

/-- The minimum vertex of a parallel part `P` with respect to `[LinearOrder W]`. -/
noncomputable def minVert [Fintype W] (P : ParallelPart H) : W := P.verts.min' P.verts_nonempty

theorem minVert_mem_verts [Fintype W] (P : ParallelPart H) : P.minVert ∈ P.verts :=
  Finset.min'_mem P.verts P.verts_nonempty

theorem minVert_le [Fintype W] (P : ParallelPart H) {v : W} (hv : v ∈ P.verts) : P.minVert ≤ v :=
  Finset.min'_le P.verts v hv

theorem isInnerVertex_minVert [Fintype W] (P : ParallelPart H) : IsInnerVertex H P.minVert :=
  isInnerVertex_of_mem_verts P.minVert_mem_verts

theorem exists_isSource_lt_minVert_adj [Fintype W] (P : ParallelPart H) :
    ∃ s < P.minVert, IsSource H s ∧ H.Adj s P.minVert := by
  obtain ⟨s, hslt, hadj⟩ := P.isInnerVertex_minVert
  rcases mem_verts_or_isSource_of_adj P.minVert_mem_verts hadj.symm with hsP | hssrc
  · exact False.elim (not_lt_of_ge (P.minVert_le hsP) hslt)
  · exact ⟨s, hslt, hssrc, hadj⟩

end ParallelPart

/-- Every vertex `v` of `H` is either a source (belonging to no parallel part) or is not a source
and belongs to `P.verts` for a unique parallel part `P : ParallelPart H`
(`4-td-algorithm.tex:178-181`). -/
theorem unique_partition_sources_and_parallelParts [Fintype W] (v : W) :
    (IsSource H v ∧ ∀ P : ParallelPart H, v ∉ P.verts) ∨
      (¬ IsSource H v ∧ ∃! P : ParallelPart H, v ∈ P.verts) := by
  by_cases hs : IsSource H v
  · exact Or.inl ⟨hs, fun _ hvP ↦ ParallelPart.not_isSource_of_mem_verts hvP hs⟩
  · right; have hvin : IsInnerVertex H v := not_isSource_iff_isInnerVertex.mp hs
    exact ⟨hs, parallelPartOf H ⟨v, hvin⟩, ParallelPart.mem_verts.mpr ⟨hvin, rfl⟩,
      fun _ hvP ↦ (ParallelPart.mem_verts.mp hvP).2.symm⟩

end SourcesAndParts

/-! ### 4. Compatible Orders and Neighborhoods in $G[\mathcal{H}]$ (`4-td-algorithm.tex:187-199`) -/

namespace UniformlyLayeredEmbedding

variable [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}

/-- A linear order on `W` is compatible with `U` if strictly smaller `U.colorLevel` values
precede larger ones (`U.colorLevel a < U.colorLevel b → a < b`). -/
def IsCompatibleOrder (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W] : Prop :=
  ∀ ⦃a b : W⦄, U.colorLevel a < U.colorLevel b → a < b

theorem isCompatibleOrder_def (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W] :
    U.IsCompatibleOrder = ∀ ⦃a b : W⦄, U.colorLevel a < U.colorLevel b → a < b := by
  unfold IsCompatibleOrder; rfl

theorem isCompatibleOrder_colorOrder (U : UniformlyLayeredEmbedding ℋ) :
    @IsCompatibleOrder W V _ H G ℋ U U.colorOrder := U.colorLevel_lt_imp_lt

theorem colorLevel_mono_of_isCompatibleOrder (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {a b : W} (hab : a ≤ b) : U.colorLevel a ≤ U.colorLevel b := by
  by_contra hlt; exact not_lt_of_ge hab (hord (Nat.lt_of_not_ge hlt))

theorem le_and_colorLevel_lt_of_adj_of_lt (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) {a b : W}
    (hadj : H.Adj a b) (hlt : a < b) :
    U.treeOrder.le (h a) (h b) ∧ U.colorLevel a < U.colorLevel b := by
  have hadjG : (copyUnionGraph ℋ).Adj (h a) (h b) :=
    copyUnionGraph_adj.mpr ⟨h, hh, a, b, hadj, rfl, rfl⟩
  rcases isTreeEmbedding_iff.mp U.isTreeEmbedding hadjG with hle | hge
  · refine ⟨hle, ?_⟩
    rw [← U.level_eq_colorLevel hh a, ← U.level_eq_colorLevel hh b]
    exact U.treeOrder.level_lt_of_lt hle hadjG.ne
  · have hlev : U.colorLevel b < U.colorLevel a := by
      rw [← U.level_eq_colorLevel hh b, ← U.level_eq_colorLevel hh a]
      exact U.treeOrder.level_lt_of_lt hge hadjG.ne.symm
    exact False.elim (lt_asymm hlt (hord hlev))

theorem le_of_isSource_of_adj (U : UniformlyLayeredEmbedding ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) {s u : W}
    (hs : IsSource H s) (hadj : H.Adj s u) : U.treeOrder.le (h s) (h u) :=
  (U.le_and_colorLevel_lt_of_adj_of_lt hord hh hadj (hs.lt_of_adj hadj)).1

private theorem apply_eq_of_lt_of_adj_of_apply_eq (U : UniformlyLayeredEmbedding ℋ)
    [LinearOrder W] (hord : U.IsCompatibleOrder) {h₁ h₂ : SimpleGraph.Copy H G}
    (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) {u v : W} (hlt : u < v) (hadj : H.Adj u v)
    (heq : h₁ v = h₂ v) : h₁ u = h₂ u :=
  U.apply_eq_of_le_of_le hh₁ hh₂
    (U.le_and_colorLevel_lt_of_adj_of_lt hord hh₁ hadj hlt).1
    (heq ▸ (U.le_and_colorLevel_lt_of_adj_of_lt hord hh₂ hadj hlt).1)

/-- If `ℋ` is an edge-disjoint family with a uniformly-layered tree embedding `U` and `v : W` is
an inner vertex of `H`, then every image `h₁ v` (`h₁ ∈ ℋ`) belongs to a unique copy in `ℋ`:
`h₁ v = h₂ v` implies `h₁ = h₂` (`4-td-algorithm.tex:191-199`). -/
theorem eq_of_isInnerVertex_of_apply_eq [Fintype W] [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {v : W} (hv : IsInnerVertex H v)
    {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) (heq : h₁ v = h₂ v) :
    h₁ = h₂ := by
  obtain ⟨u, hlt, hadj⟩ := hv
  have hueq : h₁ u = h₂ u := U.apply_eq_of_lt_of_adj_of_apply_eq hord hh₁ hh₂ hlt hadj heq
  by_contra hne
  have he₁ : s(h₁ u, h₁ v) ∈ copyEdgeFinset h₁ := (mk_mem_copyEdgeFinset_iff h₁).mpr hadj
  have he₂ : s(h₁ u, h₁ v) ∈ copyEdgeFinset h₂ := by
    rw [hueq, heq]; exact (mk_mem_copyEdgeFinset_iff h₂).mpr hadj
  exact Finset.disjoint_left.mp (isEdgeDisjointFamily_iff.mp hdisj _ hh₁ _ hh₂ hne) he₁ he₂

/-- If a vertex of `G[ℋ]` belongs to two distinct copies `h₁ ≠ h₂` in `ℋ` (`h₁ a = h₂ b`), then
`a = b` and `a` is a source of `H` (`4-td-algorithm.tex:196-198`). -/
theorem isSource_of_ne_of_apply_eq [Fintype W] [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ)
    (hne : h₁ ≠ h₂) {a b : W} (heq : h₁ a = h₂ b) : a = b ∧ IsSource H a := by
  have hab : a = b := U.uniformlyColored hh₁ hh₂ heq; subst hab
  refine ⟨rfl, ?_⟩; by_contra hns
  exact hne (U.eq_of_isInnerVertex_of_apply_eq hdisj hord
    (not_isSource_iff_isInnerVertex.mp hns) hh₁ hh₂ heq)

/-- In `G[ℋ]`, the neighbors of an inner-vertex image `h u` (`h ∈ ℋ`) are precisely the images
`h w` of neighbors `w` of `u` in `H` (`4-td-algorithm.tex:189`). -/
theorem adj_copyUnionGraph_iff_of_isInnerVertex [Fintype W] [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {u : W} (hu : IsInnerVertex H u)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) (y : V) :
    (copyUnionGraph ℋ).Adj (h u) y ↔ ∃ w : W, H.Adj u w ∧ h w = y := by
  rw [copyUnionGraph_adj]; constructor
  · rintro ⟨h', hh', a, b, hadj, hau, hby⟩
    have hau' : a = u := U.uniformlyColored hh' hh hau; subst hau'
    have hh'eq : h' = h := U.eq_of_isInnerVertex_of_apply_eq hdisj hord hu hh' hh hau
    subst hh'eq; exact ⟨b, hadj, hby⟩
  · rintro ⟨w, hadj, rfl⟩; exact ⟨h, hh, u, w, hadj, rfl, rfl⟩

theorem neighborFinset_copyUnionGraph_of_isInnerVertex [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    [LinearOrder W] (hord : U.IsCompatibleOrder) {u : W} (hu : IsInnerVertex H u)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    (copyUnionGraph ℋ).neighborFinset (h u) = (H.neighborFinset u).image h := by
  ext y; rw [mem_neighborFinset, Finset.mem_image,
    U.adj_copyUnionGraph_iff_of_isInnerVertex hdisj hord hu hh]
  simp only [mem_neighborFinset]

theorem degree_copyUnionGraph_of_isInnerVertex [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    [LinearOrder W] (hord : U.IsCompatibleOrder) {u : W} (hu : IsInnerVertex H u)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    (copyUnionGraph ℋ).degree (h u) = H.degree u := by
  have hinj : Function.Injective (h : W → V) := fun _ _ heq ↦ h.injective heq
  rw [← card_neighborFinset_eq_degree,
    U.neighborFinset_copyUnionGraph_of_isInnerVertex hdisj hord hu hh,
    Finset.card_image_of_injective _ hinj, card_neighborFinset_eq_degree]

theorem adj_copyUnionGraph_iff_of_isSource (U : UniformlyLayeredEmbedding ℋ)
    {s : W} {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) (y : V) :
    (copyUnionGraph ℋ).Adj (h s) y ↔
      ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w : W, H.Adj s w ∧ h' w = y := by
  rw [copyUnionGraph_adj]; constructor
  · rintro ⟨h', hh', a, b, hadj, has, hby⟩
    have has' : a = s := U.uniformlyColored hh' hh has; subst has'
    exact ⟨h', hh', has, b, hadj, hby⟩
  · rintro ⟨h', hh', has, w, hadj, rfl⟩; exact ⟨h', hh', s, w, hadj, has, rfl⟩

private theorem eq_of_isSource_of_adj_of_apply_eq [Fintype W] [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W]
    (hord : U.IsCompatibleOrder) {s w₁ w₂ : W} (hs : IsSource H s)
    (hadj₁ : H.Adj s w₁) (hadj₂ : H.Adj s w₂)
    {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) (heq : h₁ w₁ = h₂ w₂) :
    h₁ = h₂ ∧ w₁ = w₂ := by
  have hw : w₁ = w₂ := U.uniformlyColored hh₁ hh₂ heq; subst hw
  exact ⟨U.eq_of_isInnerVertex_of_apply_eq hdisj hord
    (hs.isInnerVertex_of_adj hadj₁) hh₁ hh₂ heq, rfl⟩

theorem card_image_prod_source_neighbors [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    [LinearOrder W] (hord : U.IsCompatibleOrder) {s : W} (hs : IsSource H s)
    (h : SimpleGraph.Copy H G) {S : Finset W} (hS : S ⊆ H.neighborFinset s) :
    (((ℋ.filter (fun h' ↦ h' s = h s)) ×ˢ S).image
      (fun p : SimpleGraph.Copy H G × W ↦ p.1 p.2)).card =
      (ℋ.filter (fun h' ↦ h' s = h s)).card * S.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro ⟨h₁, w₁⟩ hp₁ ⟨h₂, w₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
  obtain ⟨rfl, rfl⟩ := U.eq_of_isSource_of_adj_of_apply_eq hdisj hord hs
    ((H.mem_neighborFinset s w₁).mp (hS hp₁.2))
    ((H.mem_neighborFinset s w₂).mp (hS hp₂.2)) hp₁.1.1 hp₂.1.1 heq
  rfl

theorem neighborFinset_copyUnionGraph_of_isSource [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (U : UniformlyLayeredEmbedding ℋ)
    {s : W} {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    (copyUnionGraph ℋ).neighborFinset (h s) =
      ((ℋ.filter (fun h' ↦ h' s = h s)) ×ˢ (H.neighborFinset s)).image
        (fun p : SimpleGraph.Copy H G × W ↦ p.1 p.2) := by
  ext y; rw [mem_neighborFinset, U.adj_copyUnionGraph_iff_of_isSource hh, Finset.mem_image]
  constructor
  · rintro ⟨h', hh', has, w, hadj, rfl⟩
    exact ⟨(h', w), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hh', has⟩, (H.mem_neighborFinset s w).mpr hadj⟩, rfl⟩
  · rintro ⟨⟨h', w⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_filter, H.mem_neighborFinset] at hp
    exact ⟨h', hp.1.1, hp.1.2, w, hp.2, rfl⟩

/-- The degree of a source image `h s` in `G[ℋ]` equals the number of copies in `ℋ` agreeing at
`h s` multiplied by `H.degree s`. -/
theorem degree_copyUnionGraph_of_isSource [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    [LinearOrder W] (hord : U.IsCompatibleOrder) {s : W} (hs : IsSource H s)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    (copyUnionGraph ℋ).degree (h s) =
      (ℋ.filter (fun h' ↦ h' s = h s)).card * H.degree s := by
  rw [← card_neighborFinset_eq_degree, U.neighborFinset_copyUnionGraph_of_isSource hh,
    U.card_image_prod_source_neighbors hdisj hord hs h Finset.Subset.rfl,
    card_neighborFinset_eq_degree]

end UniformlyLayeredEmbedding

/-! ### 5. The $P_5$ Diamond-Chain Family (`4-td-algorithm.tex:6-36`, `counter_example_td.pdf`) -/

section P5DiamondExample

/-- The 5-vertex path graph `P_5` on `Fin 5` (`0 - 1 - 2 - 3 - 4`, representing `u - a - v - b - w`
in `4-td-algorithm.tex:12-33`). -/
def p5Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b : Fin 5 ↦ (a : ℕ) + 1 = (b : ℕ))

@[simp]
theorem p5Graph_adj {a b : Fin 5} :
    p5Graph.Adj a b ↔ ((a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) := by
  unfold p5Graph; rw [fromRel_adj]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

instance instDecidableRelP5GraphAdj : DecidableRel p5Graph.Adj :=
  fun a b ↦ decidable_of_iff ((a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) p5Graph_adj.symm

/-- The vertex type of the `n`-branch `P_5` diamond-chain graph (`counter_example_td.pdf`,
`4-td-algorithm.tex:6-14`): `Sum.inl 0 = u`, `Sum.inl 1 = v`, `Sum.inl 2 = w`,
`Sum.inr (Sum.inl i) = a_i`, and `Sum.inr (Sum.inr i) = b_i`. -/
abbrev P5DiamondVert (n : ℕ) : Type := Fin 3 ⊕ Fin n ⊕ Fin n

/-- The canonical `Fin 5`-coloring of `P5DiamondVert n` sending `u ↦ 0`, `a_i ↦ 1`, `v ↦ 2`,
`b_i ↦ 3`, and `w ↦ 4` (`4-td-algorithm.tex:22-25`). -/
def p5DiamondColor (n : ℕ) : P5DiamondVert n → Fin 5
  | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inl 2 => 4
  | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 3

private def p5DiamondDirBool (n : ℕ) : P5DiamondVert n → P5DiamondVert n → Bool
  | Sum.inl 0, Sum.inr (Sum.inl _) => true | Sum.inr (Sum.inl _), Sum.inl 1 => true
  | Sum.inl 1, Sum.inr (Sum.inr _) => true | Sum.inr (Sum.inr _), Sum.inl 2 => true
  | _, _ => false

/-- The `n`-branch `P_5` diamond-chain graph (`counter_example_td.pdf`, `4-td-algorithm.tex:6-14`).
-/
def p5DiamondGraph (n : ℕ) : SimpleGraph (P5DiamondVert n) :=
  SimpleGraph.fromRel (fun x y ↦ p5DiamondDirBool n x y = true)

private def p5DiamondRecombinedFun (n : ℕ) (i j : Fin n) : Fin 5 → P5DiamondVert n
  | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inl i) | 2 => Sum.inl 1
  | 3 => Sum.inr (Sum.inr j) | 4 => Sum.inl 2

private theorem p5DiamondColor_recombinedFun (n : ℕ) (i j : Fin n) (a : Fin 5) :
    p5DiamondColor n (p5DiamondRecombinedFun n i j a) = a := by fin_cases a <;> rfl

private theorem p5DiamondRecombinedFun_injective (n : ℕ) (i j : Fin n) :
    Function.Injective (p5DiamondRecombinedFun n i j) :=
  Function.LeftInverse.injective (p5DiamondColor_recombinedFun n i j)

/-- For any `i, j : Fin n`, the recombined path `u - a_i - v - b_j - w` is a copy of `P_5` in
`p5DiamondGraph n` (`4-td-algorithm.tex:17-33`). -/
def p5DiamondRecombinedCopy (n : ℕ) (i j : Fin n) :
    SimpleGraph.Copy p5Graph (p5DiamondGraph n) where
  toHom :=
    { toFun := p5DiamondRecombinedFun n i j
      map_rel' := by
        intro a b hadj; rw [p5DiamondGraph, fromRel_adj]
        refine ⟨(p5DiamondRecombinedFun_injective n i j).ne hadj.ne, ?_⟩
        fin_cases a <;> fin_cases b <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hadj; decide) }
  injective' := p5DiamondRecombinedFun_injective n i j

@[simp] theorem p5DiamondRecombinedCopy_zero (n : ℕ) (i j : Fin n) :
    p5DiamondRecombinedCopy n i j 0 = Sum.inl 0 := by unfold p5DiamondRecombinedCopy; rfl
@[simp] theorem p5DiamondRecombinedCopy_one (n : ℕ) (i j : Fin n) :
    p5DiamondRecombinedCopy n i j 1 = Sum.inr (Sum.inl i) := by unfold p5DiamondRecombinedCopy; rfl
@[simp] theorem p5DiamondRecombinedCopy_two (n : ℕ) (i j : Fin n) :
    p5DiamondRecombinedCopy n i j 2 = Sum.inl 1 := by unfold p5DiamondRecombinedCopy; rfl
@[simp] theorem p5DiamondRecombinedCopy_three (n : ℕ) (i j : Fin n) :
    p5DiamondRecombinedCopy n i j 3 = Sum.inr (Sum.inr j) := by unfold p5DiamondRecombinedCopy; rfl
@[simp] theorem p5DiamondRecombinedCopy_four (n : ℕ) (i j : Fin n) :
    p5DiamondRecombinedCopy n i j 4 = Sum.inl 2 := by unfold p5DiamondRecombinedCopy; rfl

/-- The `i`-th canonical copy `u - a_i - v - b_i - w` of `P_5` in `p5DiamondGraph n`. -/
abbrev p5DiamondCopy (n : ℕ) (i : Fin n) : SimpleGraph.Copy p5Graph (p5DiamondGraph n) :=
  p5DiamondRecombinedCopy n i i

@[simp]
theorem p5DiamondColor_recombinedCopy (n : ℕ) (i j : Fin n) (a : Fin 5) :
    p5DiamondColor n (p5DiamondRecombinedCopy n i j a) = a := by fin_cases a <;> rfl

private theorem p5DiamondCopy_injective (n : ℕ) : Function.Injective (p5DiamondCopy n) := by
  intro i j heq; have h1 := DFunLike.congr_fun heq 1
  simp only [p5DiamondRecombinedCopy_one] at h1; exact Sum.inl.inj (Sum.inr.inj h1)

/-- The canonical family of `n` copies `u - a_i - v - b_i - w` of `P_5` in `p5DiamondGraph n`
(`4-td-algorithm.tex:13-14`). -/
def p5DiamondFamily (n : ℕ) : Finset (SimpleGraph.Copy p5Graph (p5DiamondGraph n)) :=
  Finset.univ.image (p5DiamondCopy n)

@[simp]
theorem card_p5DiamondFamily (n : ℕ) : (p5DiamondFamily n).card = n := by
  rw [p5DiamondFamily, Finset.card_image_of_injective _ (p5DiamondCopy_injective n),
    Finset.card_univ, Fintype.card_fin]

/-- The canonical family `p5DiamondFamily n` is uniformly colored by `V(P_5)`. -/
theorem isUniformlyColored_p5DiamondFamily (n : ℕ) : IsUniformlyColored (p5DiamondFamily n) := by
  refine IsUniformlyColored.of_colorMap (p5DiamondColor n) fun h hh a ↦ ?_
  rw [p5DiamondFamily, Finset.mem_image] at hh; rcases hh with ⟨i, _, rfl⟩
  exact p5DiamondColor_recombinedCopy n i i a

private theorem eq_of_p5DiamondCopy_apply_eq (n : ℕ) {i j : Fin n} {a b : Fin 5}
    (heq : p5DiamondCopy n i a = p5DiamondCopy n j b) : a = b := by
  simpa only [p5DiamondColor_recombinedCopy] using congrArg (p5DiamondColor n) heq

private theorem eq_of_p5DiamondCopy_odd_eq (n : ℕ) {i j : Fin n} {a : Fin 5}
    (ha : a = 1 ∨ a = 3) (heq : p5DiamondCopy n i a = p5DiamondCopy n j a) : i = j := by
  rcases ha with rfl | rfl
  · simp only [p5DiamondRecombinedCopy_one] at heq; exact Sum.inl.inj (Sum.inr.inj heq)
  · simp only [p5DiamondRecombinedCopy_three] at heq; exact Sum.inr.inj (Sum.inr.inj heq)

/-- The canonical family `p5DiamondFamily n` consists of `n` pairwise edge-disjoint copies of
`P_5` (`4-td-algorithm.tex:12-14`). -/
theorem isEdgeDisjointFamily_p5DiamondFamily (n : ℕ) :
    IsEdgeDisjointFamily (p5DiamondFamily n) := by
  rw [isEdgeDisjointFamily_iff]; intro h₁ hh₁ h₂ hh₂ hne
  rw [p5DiamondFamily, Finset.mem_image] at hh₁ hh₂
  rcases hh₁ with ⟨i, _, rfl⟩; rcases hh₂ with ⟨j, _, rfl⟩
  rw [Finset.disjoint_left]; intro e he₁ he₂
  rw [mem_copyEdgeFinset] at he₁ he₂
  rcases he₁ with ⟨e₁, he₁, rfl⟩; rcases he₂ with ⟨e₂, he₂, heq⟩
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      rw [mem_edgeFinset, mem_edgeSet] at he₁ he₂
      rw [copyEdgeEmbedding_mk, copyEdgeEmbedding_mk, Sym2.eq_iff] at heq
      have hodd : (a₁ = 1 ∨ a₁ = 3) ∨ (b₁ = 1 ∨ b₁ = 3) := by
        fin_cases a₁ <;> fin_cases b₁ <;> revert he₁ <;> decide
      have hij : i = j := by
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : a₂ = a₁ := eq_of_p5DiamondCopy_apply_eq n h1
          have hb : b₂ = b₁ := eq_of_p5DiamondCopy_apply_eq n h2
          subst ha hb; rcases hodd with ha1 | hb1
          · exact (eq_of_p5DiamondCopy_odd_eq n ha1 h1).symm
          · exact (eq_of_p5DiamondCopy_odd_eq n hb1 h2).symm
        · have ha : a₂ = b₁ := eq_of_p5DiamondCopy_apply_eq n h1
          have hb : b₂ = a₁ := eq_of_p5DiamondCopy_apply_eq n h2
          subst ha hb; rcases hodd with ha1 | hb1
          · exact (eq_of_p5DiamondCopy_odd_eq n ha1 h2).symm
          · exact (eq_of_p5DiamondCopy_odd_eq n hb1 h1).symm
      exact hne (congrArg (p5DiamondCopy n) hij)

private def p5DiamondTreeOrder (n : ℕ) : TreeOrder (P5DiamondVert n) where
  le x y := match x, y with
    | Sum.inl i, Sum.inl j => i ≤ j | Sum.inl _, Sum.inr _ => True
    | Sum.inr a, Sum.inr b => a = b | Sum.inr _, Sum.inl _ => False
  lt x y := match x, y with
    | Sum.inl i, Sum.inl j => i < j | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inr _ => False | Sum.inr _, Sum.inl _ => False
  le_refl x := by cases x <;> simp
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact le_trans hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact Eq.trans hxy hyz
  lt_iff_le_not_ge x y := by
    cases x <;> cases y
    · exact lt_iff_le_not_ge
    · simp
    · simp
    · simp [eq_comm]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · exact congrArg Sum.inl (le_antisymm hxy hyx)
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg Sum.inr hxy
  le_total_of_le x y z hxz hyz := by
    cases x <;> cases y
    · exact le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · cases z
      · exact False.elim hxz
      · exact Or.inl (hxz.trans hyz.symm)

/-- The `n`-branch `P_5` diamond-chain graph has treedepth at most `5` (`4-td-algorithm.tex:11-12`):
placing `u < v < w` above every `a_i` and `b_i` yields a tree embedding of depth at most `4 ≤ 5`.
-/
theorem hasTreedepthLe_p5DiamondGraph (n : ℕ) : (p5DiamondGraph n).HasTreedepthLe 5 := by
  refine hasTreedepthLe_iff_exists_treeOrder_depth_le.mpr
    ⟨p5DiamondTreeOrder n, isTreeEmbedding_iff.mpr fun x y hadj ↦ ?_, ?_⟩
  · rw [p5DiamondGraph, fromRel_adj] at hadj
    cases x with
    | inl i =>
      cases y with
      | inl j => rcases hadj.2 with h | h <;> simp [p5DiamondDirBool] at h
      | inr b => exact Or.inl trivial
    | inr a =>
      cases y with
      | inl j => exact Or.inr trivial
      | inr b =>
        rcases hadj.2 with h | h <;>
          · revert h; cases a <;> cases b <;> simp [p5DiamondDirBool]
  · classical
    rw [TreeOrder.depth_def]
    refine Finset.sup_le fun v _ ↦ ?_
    have hsub : (p5DiamondTreeOrder n).ancestors v ⊆
        (Finset.univ : Finset (Fin 3)).image Sum.inl := by
      intro u hu
      rw [TreeOrder.mem_ancestors] at hu
      cases u with
      | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | inr a =>
        cases v with
        | inl j => exact False.elim hu.1
        | inr b => exact absurd (congrArg Sum.inr hu.1) hu.2
    have hcard : (p5DiamondTreeOrder n).level v ≤ 3 := by
      rw [TreeOrder.level_def]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega

end P5DiamondExample

end Papers.arxiv_2511_10230
