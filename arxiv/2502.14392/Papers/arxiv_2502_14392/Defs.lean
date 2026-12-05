module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.LabelledReduction
public import Papers.arxiv_2502_14392.WallpaperGroups

/-!
# Sparsity Conditions, $K_1^1$ Base Graphs, and Gained Henneberg Moves

This module formalizes the core combinatorial notions of orientation-reversing crystallographic
rigidity: purely periodic gain graphs, wallpaper-tightness (`IsWallpaperTight`, `IsPmTight`,
`IsCmTight`, `IsPgTight`), single-vertex single-loop base gain graphs (`IsK11GainGraph`), and
gained $0$-extensions, $1$-extensions, and loop-$1$-extensions together with their inverse
reductions.

## Main declarations

* `IsPurelyPeriodic`, `isPurelyPeriodic_iff_isHomBalanced`: pure-translation gain-space predicate
  and equivalence with `IsHomBalanced (subgroupReflectionSignHom hH)` for `H ≤ pmGroup`.
* `IsWallpaperTight`, `IsPmTight`, `IsCmTight`, `IsPgTight`, `isWallpaperTight_iff_isSplitTight`:
  combinatorial sparsity conditions for $pm$, $cm$, and $pg$ gain graphs and equivalence with
  `Graph.GainGraph.IsSplitTight`.
* `IsK11GainGraph`, `isK11GainGraph_iff_ncard_eq_one`, `isWallpaperTight_iff_of_isK11GainGraph`:
  single-vertex single-loop base graphs $K_1^1$ and their tightness characterization.
* `IsGainedZeroExtAt`, `IsGainedZeroExt`, `IsGainedOneExtAt`, `IsGainedOneExt`,
  `IsGainedLoopOneExtAtWith`, `IsGainedLoopOneExtWith`, `IsGainedLoopOneExt`,
  `IsGainedZeroRedAt`, `IsGainedOneRedAt`, `IsGainedLoopOneRedAtWith`, `IsGainedExtStep`,
  `IsConstructibleFromK11With`, `IsConstructibleFromK11`: gained Henneberg extension and reduction
  moves and inductive constructibility from $K_1^1$.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Section `\ref{SectionReflection}` (purely periodic
  gain graphs and Definition `\ref{DefReflective}`), Section `\ref{ReflectiveSufficiency}` ($K_1^1$
  base graphs and Definition `\ref{Fig0Extension}`, `\ref{Fig1Extension}`, `\ref{FigLoop1Extension}`
  of gained extensions and reductions), and Section `\ref{ReflectiveReductions}` (statement of
  Theorem `\ref{Induction}` and Section 5 conditions for $cm$ and $pg$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open EuclideanGeometry Set
open scoped EuclideanGeometry Graph

/-! ### Purely periodic gain multigraphs and wallpaper-tightness -/

section Tightness

/-- A Euclidean isometry is a pure translation `x ↦ x + γ 0` iff its linear part is `1`. -/
theorem isometry_eq_add_const_iff_isometryLinearPart_eq_one
    {d : ℕ} (γ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    (∀ x, γ x = x + γ 0) ↔ isometryLinearPart γ = 1 := by
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext x i
    rw [isometryLinearPart_apply, h x, add_sub_cancel_right, LinearIsometryEquiv.coe_one, id_eq]
  · rw [isometry_apply_eq_linearPart_add, h, LinearIsometryEquiv.coe_one, id_eq]

/-- A `(Γ, ι)`-gain multigraph is purely periodic if at every starting vertex `v`, every element of
the gain space `M.gainSpace v` acts on `ℝ²` as a pure translation (`isometryLinearPart = 1`). -/
def IsPurelyPeriodic {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ v : V(M.graph), ∀ g ∈ M.gainSpace v, isometryLinearPart (ι g) = 1

theorem isPurelyPeriodic_def {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ)
    (ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))) :
    IsPurelyPeriodic M ι =
      (∀ v : V(M.graph), ∀ g ∈ M.gainSpace v, isometryLinearPart (ι g) = 1) := by rfl

@[simp]
theorem isPurelyPeriodic_iff {α β Γ : Type*} [Group Γ] {M : Graph.GainGraph α β Γ}
    {ι : Γ →* (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))} :
    IsPurelyPeriodic M ι ↔
      ∀ v : V(M.graph), ∀ g ∈ M.gainSpace v, isometryLinearPart (ι g) = 1 := by
  rw [isPurelyPeriodic_def]

/-- For any subgroup `H ≤ pmGroup`, pure periodicity coincides with homomorphism-balance relative
to `subgroupReflectionSignHom hH`. -/
theorem isPurelyPeriodic_iff_isHomBalanced {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) :
    IsPurelyPeriodic M H.subtype ↔ M.IsHomBalanced (subgroupReflectionSignHom hH) := by
  rw [isPurelyPeriodic_iff, M.isHomBalanced_def]
  refine forall_congr' fun v ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · exact (mem_ker_subgroupReflectionSignHom_iff hH g).mpr (h g hg)
  · exact (mem_ker_subgroupReflectionSignHom_iff hH g).mp (h hg)

/-- Unified crystallographic tightness for an `H`-gain multigraph (`H ≤ Isom(ℝ²)`):
1. `M.graph` is `(2, 1)`-tight;
2. every purely periodic subgraph of `M` is `(2, 2)`-sparse;
3. every balanced subgraph of `M` is `(2, 3)`-sparse. -/
def IsWallpaperTight {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (M : Graph.GainGraph α β H) : Prop :=
  M.graph.IsKLTight 2 1 ∧
    (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
      IsPurelyPeriodic (M.restrictSubgraph hG') H.subtype → G'.IsKLSparse 2 2) ∧
    (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
      (M.restrictSubgraph hG').IsBalanced → G'.IsKLSparse 2 3)

theorem isWallpaperTight_def {α β : Type*}
    (H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)))
    (M : Graph.GainGraph α β H) :
    IsWallpaperTight H M = (M.graph.IsKLTight 2 1 ∧
      (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
        IsPurelyPeriodic (M.restrictSubgraph hG') H.subtype → G'.IsKLSparse 2 2) ∧
      (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
        (M.restrictSubgraph hG').IsBalanced → G'.IsKLSparse 2 3)) := by rfl

@[simp]
theorem isWallpaperTight_iff {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {M : Graph.GainGraph α β H} :
    IsWallpaperTight H M ↔ M.graph.IsKLTight 2 1 ∧
      (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
        IsPurelyPeriodic (M.restrictSubgraph hG') H.subtype → G'.IsKLSparse 2 2) ∧
      (∀ ⦃G' : Graph α β⦄ (hG' : G' ≤ M.graph),
        (M.restrictSubgraph hG').IsBalanced → G'.IsKLSparse 2 3) := by
  rw [isWallpaperTight_def]

/-- `ℤ² ⋊ C_s`-tightness (`pm`-tightness) of a `pmGroup`-gain multigraph. -/
def IsPmTight {α β : Type*} (M : Graph.GainGraph α β pmGroup) : Prop :=
  IsWallpaperTight pmGroup M

theorem isPmTight_def {α β : Type*} (M : Graph.GainGraph α β pmGroup) :
    IsPmTight M = IsWallpaperTight pmGroup M := by rfl

@[simp]
theorem isPmTight_iff_isWallpaperTight {α β : Type*} (M : Graph.GainGraph α β pmGroup) :
    IsPmTight M ↔ IsWallpaperTight pmGroup M := by rw [isPmTight_def]

/-- `cm`-tightness of a `cmGroup`-gain multigraph. -/
def IsCmTight {α β : Type*} (M : Graph.GainGraph α β cmGroup) : Prop :=
  IsWallpaperTight cmGroup M

theorem isCmTight_def {α β : Type*} (M : Graph.GainGraph α β cmGroup) :
    IsCmTight M = IsWallpaperTight cmGroup M := by rfl

@[simp]
theorem isCmTight_iff_isWallpaperTight {α β : Type*} (M : Graph.GainGraph α β cmGroup) :
    IsCmTight M ↔ IsWallpaperTight cmGroup M := by rw [isCmTight_def]

/-- `pg`-tightness of a `pgGroup`-gain multigraph. -/
def IsPgTight {α β : Type*} (M : Graph.GainGraph α β pgGroup) : Prop :=
  IsWallpaperTight pgGroup M

theorem isPgTight_def {α β : Type*} (M : Graph.GainGraph α β pgGroup) :
    IsPgTight M = IsWallpaperTight pgGroup M := by rfl

@[simp]
theorem isPgTight_iff_isWallpaperTight {α β : Type*} (M : Graph.GainGraph α β pgGroup) :
    IsPgTight M ↔ IsWallpaperTight pgGroup M := by rw [isPgTight_def]

/-- For `H ≤ pmGroup`, `IsWallpaperTight H M` is equivalent to
`M.IsSplitTight (subgroupReflectionSignHom hH)`. -/
theorem isWallpaperTight_iff_isSplitTight {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) :
    IsWallpaperTight H M ↔ M.IsSplitTight (subgroupReflectionSignHom hH) := by
  rw [isWallpaperTight_iff, Graph.GainGraph.isSplitTight_iff]
  refine and_congr_right' (and_congr_left' (forall_congr' fun G' ↦ forall_congr' fun hG' ↦ ?_))
  rw [isPurelyPeriodic_iff_isHomBalanced hH (M.restrictSubgraph hG')]

/-- `IsPmTight M` is equivalent to `M.IsSplitTight (subgroupReflectionSignHom le_rfl)`. -/
theorem isPmTight_iff_isSplitTight {α β : Type*} (M : Graph.GainGraph α β pmGroup) :
    IsPmTight M ↔ M.IsSplitTight (subgroupReflectionSignHom le_rfl) := by
  rw [isPmTight_iff_isWallpaperTight, isWallpaperTight_iff_isSplitTight le_rfl M]

/-- `IsCmTight M` is equivalent to `M.IsSplitTight (subgroupReflectionSignHom cmGroup_le_pmGroup)`.
-/
theorem isCmTight_iff_isSplitTight {α β : Type*} (M : Graph.GainGraph α β cmGroup) :
    IsCmTight M ↔ M.IsSplitTight (subgroupReflectionSignHom cmGroup_le_pmGroup) := by
  rw [isCmTight_iff_isWallpaperTight, isWallpaperTight_iff_isSplitTight cmGroup_le_pmGroup M]

/-- `IsPgTight M` is equivalent to `M.IsSplitTight (subgroupReflectionSignHom pgGroup_le_pmGroup)`.
-/
theorem isPgTight_iff_isSplitTight {α β : Type*} (M : Graph.GainGraph α β pgGroup) :
    IsPgTight M ↔ M.IsSplitTight (subgroupReflectionSignHom pgGroup_le_pmGroup) := by
  rw [isPgTight_iff_isWallpaperTight, isWallpaperTight_iff_isSplitTight pgGroup_le_pmGroup M]

end Tightness

/-! ### Single-vertex single-loop base gain graphs ($K_1^1$) -/

section BaseGraph

/-- A gain multigraph `M` is on $K_1^1$ if it has a single vertex `v` and a single loop edge `l`
at `v`. -/
def IsK11GainGraph {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ) : Prop :=
  ∃ (v : α) (l : E(M.graph)),
    V(M.graph) = {v} ∧ E(M.graph) = {l.1} ∧ M.graph.IsLoopAt l.1 v

theorem isK11GainGraph_def {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ) :
    IsK11GainGraph M = ∃ (v : α) (l : E(M.graph)),
      V(M.graph) = {v} ∧ E(M.graph) = {l.1} ∧ M.graph.IsLoopAt l.1 v := by rfl

@[simp]
theorem isK11GainGraph_iff {α β Γ : Type*} [Group Γ] {M : Graph.GainGraph α β Γ} :
    IsK11GainGraph M ↔ ∃ (v : α) (l : E(M.graph)),
      V(M.graph) = {v} ∧ E(M.graph) = {l.1} ∧ M.graph.IsLoopAt l.1 v := by
  rw [isK11GainGraph_def]

/-- A gain multigraph is on $K_1^1$ iff `|V| = 1` and `|E| = 1`. -/
theorem isK11GainGraph_iff_ncard_eq_one {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ) :
    IsK11GainGraph M ↔ V(M.graph).ncard = 1 ∧ E(M.graph).ncard = 1 := by
  rw [isK11GainGraph_iff]
  refine ⟨fun ⟨v, l, hv, he, _⟩ ↦ ⟨by rw [hv, ncard_singleton], by rw [he, ncard_singleton]⟩,
    fun ⟨hV, hE⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := ncard_eq_one.mp hV
  obtain ⟨e, he⟩ := ncard_eq_one.mp hE
  have heM : e ∈ E(M.graph) := he ▸ mem_singleton e
  obtain ⟨x, y, hxy⟩ := M.graph.exists_isLink_of_mem_edgeSet heM
  have hx : x = v := mem_singleton_iff.mp (hv ▸ hxy.left_mem)
  have hy : y = v := mem_singleton_iff.mp (hv ▸ hxy.right_mem)
  rw [hx, hy] at hxy
  exact ⟨v, ⟨e, heM⟩, hv, he, hxy⟩

/-- Characterization of `IsWallpaperTight` on $K_1^1$: a $K_1^1$ gain graph over `H ≤ pmGroup`
is `H`-tight iff its loop gain has non-trivial reflection component (`≠ 1`). -/
theorem isWallpaperTight_iff_of_isK11GainGraph {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) {M : Graph.GainGraph α β H} {v : α} {l : E(M.graph)}
    (hv : V(M.graph) = {v}) (he : E(M.graph) = {l.1}) (hl : M.graph.IsLoopAt l.1 v) :
    IsWallpaperTight H M ↔ subgroupReflectionSignHom hH (M.gain l) ≠ 1 := by
  have hV : V(M.graph).ncard = 1 := by rw [hv, ncard_singleton]
  rw [isWallpaperTight_iff_isSplitTight hH,
    Graph.GainGraph.isSplitTight_iff_of_ncard_vertexSet_eq_one _ M hV]
  refine ⟨fun ⟨_, l', _, _, _, hχ⟩ ↦ ?_, fun hχ ↦ ⟨v, l, hv, he, hl, hχ⟩⟩
  have hl' : l' = l := Subtype.ext (mem_singleton_iff.mp (he ▸ l'.2))
  exact hl' ▸ hχ

end BaseGraph

/-! ### Gained 0-extensions, 1-extensions, loop-1-extensions, and reductions -/

section ExtensionsAndReductions

/-- `M'` is formed from `M` by a gained $0$-extension at new vertex `v₀` if `M' - v₀ = M` and `v₀`
has exactly two distinct non-loop incident edges linking `v₀` to (not necessarily distinct)
vertices `v₁, v₂ ∈ V(M.graph)`. -/
def IsGainedZeroExtAt {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) (v₀ : α) : Prop :=
  v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧ M'.deleteVertex v₀ = M ∧
    ∃ (e₁ e₂ : E(M'.graph)) (v₁ v₂ : V(M.graph)),
      e₁ ≠ e₂ ∧ M'.graph.incidenceSet v₀ = {e₁.1, e₂.1} ∧
      M'.graph.IsLink e₁.1 v₀ v₁.1 ∧ M'.graph.IsLink e₂.1 v₀ v₂.1

theorem isGainedZeroExtAt_def {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedZeroExtAt M M' v₀ = (v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧ M'.deleteVertex v₀ = M ∧
      ∃ (e₁ e₂ : E(M'.graph)) (v₁ v₂ : V(M.graph)),
        e₁ ≠ e₂ ∧ M'.graph.incidenceSet v₀ = {e₁.1, e₂.1} ∧
        M'.graph.IsLink e₁.1 v₀ v₁.1 ∧ M'.graph.IsLink e₂.1 v₀ v₂.1) := by rfl

@[simp]
theorem isGainedZeroExtAt_iff {α β Γ : Type*} [Group Γ] {M M' : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedZeroExtAt M M' v₀ ↔ v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧ M'.deleteVertex v₀ = M ∧
      ∃ (e₁ e₂ : E(M'.graph)) (v₁ v₂ : V(M.graph)),
        e₁ ≠ e₂ ∧ M'.graph.incidenceSet v₀ = {e₁.1, e₂.1} ∧
        M'.graph.IsLink e₁.1 v₀ v₁.1 ∧ M'.graph.IsLink e₂.1 v₀ v₂.1 := by
  rw [isGainedZeroExtAt_def]

/-- `M'` is formed from `M` by a gained $0$-extension if `IsGainedZeroExtAt M M' v₀` holds for
some new vertex `v₀`. -/
def IsGainedZeroExt {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) : Prop :=
  ∃ v₀ : α, IsGainedZeroExtAt M M' v₀

theorem isGainedZeroExt_def {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) :
    IsGainedZeroExt M M' = ∃ v₀ : α, IsGainedZeroExtAt M M' v₀ := by rfl

@[simp]
theorem isGainedZeroExt_iff {α β Γ : Type*} [Group Γ] {M M' : Graph.GainGraph α β Γ} :
    IsGainedZeroExt M M' ↔ ∃ v₀ : α, IsGainedZeroExtAt M M' v₀ := by rw [isGainedZeroExt_def]

/-- `M'` is formed from `M` by a gained $1$-extension at new vertex `v₀` if removing an edge
`e ∈ E(M.graph)` and deleting `v₀` from `M'` agree (`M' - v₀ = M - e`), and `v₀` has three
distinct incident edges `e₁, e₂, e₃` linking `v₀` to `tail e`, `head e`, and some `v₃ ∈ V(M)`
with `(M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e`. -/
def IsGainedOneExtAt {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) (v₀ : α) : Prop :=
  v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧
    ∃ (e : E(M.graph)) (e₁ e₂ e₃ : E(M'.graph)) (v₃ : V(M.graph)),
      e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
      M'.deleteVertex v₀ = M.deleteEdge e.1 ∧
      M'.graph.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1} ∧
      M'.graph.IsLink e₁.1 v₀ (M.orient.tail e).1 ∧
      M'.graph.IsLink e₂.1 v₀ (M.orient.head e).1 ∧
      M'.graph.IsLink e₃.1 v₀ v₃.1 ∧
      (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e

theorem isGainedOneExtAt_def {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedOneExtAt M M' v₀ = (v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧
      ∃ (e : E(M.graph)) (e₁ e₂ e₃ : E(M'.graph)) (v₃ : V(M.graph)),
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        M'.deleteVertex v₀ = M.deleteEdge e.1 ∧
        M'.graph.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1} ∧
        M'.graph.IsLink e₁.1 v₀ (M.orient.tail e).1 ∧
        M'.graph.IsLink e₂.1 v₀ (M.orient.head e).1 ∧
        M'.graph.IsLink e₃.1 v₀ v₃.1 ∧
        (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e) := by rfl

@[simp]
theorem isGainedOneExtAt_iff {α β Γ : Type*} [Group Γ] {M M' : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedOneExtAt M M' v₀ ↔ v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧
      ∃ (e : E(M.graph)) (e₁ e₂ e₃ : E(M'.graph)) (v₃ : V(M.graph)),
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        M'.deleteVertex v₀ = M.deleteEdge e.1 ∧
        M'.graph.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1} ∧
        M'.graph.IsLink e₁.1 v₀ (M.orient.tail e).1 ∧
        M'.graph.IsLink e₂.1 v₀ (M.orient.head e).1 ∧
        M'.graph.IsLink e₃.1 v₀ v₃.1 ∧
        (M'.outwardGain v₀ e₁)⁻¹ * M'.outwardGain v₀ e₂ = M.gain e := by
  rw [isGainedOneExtAt_def]

/-- `M'` is formed from `M` by a gained $1$-extension if `IsGainedOneExtAt M M' v₀` holds for some
new vertex `v₀`. -/
def IsGainedOneExt {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) : Prop :=
  ∃ v₀ : α, IsGainedOneExtAt M M' v₀

theorem isGainedOneExt_def {α β Γ : Type*} [Group Γ] (M M' : Graph.GainGraph α β Γ) :
    IsGainedOneExt M M' = ∃ v₀ : α, IsGainedOneExtAt M M' v₀ := by rfl

@[simp]
theorem isGainedOneExt_iff {α β Γ : Type*} [Group Γ] {M M' : Graph.GainGraph α β Γ} :
    IsGainedOneExt M M' ↔ ∃ v₀ : α, IsGainedOneExtAt M M' v₀ := by rw [isGainedOneExt_def]

/-- `M'` is formed from `M` by a gained loop-$1$-extension at `v₀` relative to `χ : Γ →* ℤˣ` if
`M' - v₀ = M` and `v₀` is incident only to a loop `l` at `v₀` with `χ (M'.gain l) ≠ 1` and an
edge `e` linking `v₀` to some `v₁ ∈ V(M.graph)`. -/
def IsGainedLoopOneExtAtWith {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) (v₀ : α) : Prop :=
  v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧ M'.deleteVertex v₀ = M ∧
    ∃ (l e : E(M'.graph)) (v₁ : V(M.graph)),
      M'.graph.incidenceSet v₀ = {l.1, e.1} ∧
      M'.graph.IsLoopAt l.1 v₀ ∧ M'.graph.IsLink e.1 v₀ v₁.1 ∧
      χ (M'.gain l) ≠ 1

theorem isGainedLoopOneExtAtWith_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedLoopOneExtAtWith χ M M' v₀ = (v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧
      M'.deleteVertex v₀ = M ∧
      ∃ (l e : E(M'.graph)) (v₁ : V(M.graph)),
        M'.graph.incidenceSet v₀ = {l.1, e.1} ∧
        M'.graph.IsLoopAt l.1 v₀ ∧ M'.graph.IsLink e.1 v₀ v₁.1 ∧
        χ (M'.gain l) ≠ 1) := by rfl

@[simp]
theorem isGainedLoopOneExtAtWith_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedLoopOneExtAtWith χ M M' v₀ ↔ v₀ ∈ V(M'.graph) ∧ v₀ ∉ V(M.graph) ∧
      M'.deleteVertex v₀ = M ∧
      ∃ (l e : E(M'.graph)) (v₁ : V(M.graph)),
        M'.graph.incidenceSet v₀ = {l.1, e.1} ∧
        M'.graph.IsLoopAt l.1 v₀ ∧ M'.graph.IsLink e.1 v₀ v₁.1 ∧
        χ (M'.gain l) ≠ 1 := by
  rw [isGainedLoopOneExtAtWith_def]

/-- `M'` is formed from `M` by a gained loop-$1$-extension relative to `χ : Γ →* ℤˣ`. -/
def IsGainedLoopOneExtWith {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) : Prop :=
  ∃ v₀ : α, IsGainedLoopOneExtAtWith χ M M' v₀

theorem isGainedLoopOneExtWith_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) :
    IsGainedLoopOneExtWith χ M M' = ∃ v₀ : α, IsGainedLoopOneExtAtWith χ M M' v₀ := by rfl

@[simp]
theorem isGainedLoopOneExtWith_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} :
    IsGainedLoopOneExtWith χ M M' ↔ ∃ v₀ : α, IsGainedLoopOneExtAtWith χ M M' v₀ := by
  rw [isGainedLoopOneExtWith_def]

/-- Wallpaper gained loop-$1$-extension for `H ≤ pmGroup`. -/
def IsGainedLoopOneExt {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M M' : Graph.GainGraph α β H) : Prop :=
  IsGainedLoopOneExtWith (subgroupReflectionSignHom hH) M M'

theorem isGainedLoopOneExt_def {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M M' : Graph.GainGraph α β H) :
    IsGainedLoopOneExt hH M M' =
      IsGainedLoopOneExtWith (subgroupReflectionSignHom hH) M M' := by rfl

@[simp]
theorem isGainedLoopOneExt_iff {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    {hH : H ≤ pmGroup} {M M' : Graph.GainGraph α β H} :
    IsGainedLoopOneExt hH M M' ↔
      IsGainedLoopOneExtWith (subgroupReflectionSignHom hH) M M' := by
  rw [isGainedLoopOneExt_def]

/-- Gained $0$-reduction at `v₀` (`M` reduces to `M_red` iff `M` is a gained $0$-extension of
`M_red` at `v₀`). -/
def IsGainedZeroRedAt {α β Γ : Type*} [Group Γ] (M M_red : Graph.GainGraph α β Γ) (v₀ : α) :
    Prop := IsGainedZeroExtAt M_red M v₀

theorem isGainedZeroRedAt_def {α β Γ : Type*} [Group Γ]
    (M M_red : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedZeroRedAt M M_red v₀ = IsGainedZeroExtAt M_red M v₀ := by rfl

@[simp]
theorem isGainedZeroRedAt_iff {α β Γ : Type*} [Group Γ]
    {M M_red : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedZeroRedAt M M_red v₀ ↔ IsGainedZeroExtAt M_red M v₀ := by rw [isGainedZeroRedAt_def]

/-- Gained $1$-reduction at `v₀` (`M` reduces to `M_red` iff `M` is a gained $1$-extension of
`M_red` at `v₀`). -/
def IsGainedOneRedAt {α β Γ : Type*} [Group Γ] (M M_red : Graph.GainGraph α β Γ) (v₀ : α) :
    Prop := IsGainedOneExtAt M_red M v₀

theorem isGainedOneRedAt_def {α β Γ : Type*} [Group Γ]
    (M M_red : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedOneRedAt M M_red v₀ = IsGainedOneExtAt M_red M v₀ := by rfl

@[simp]
theorem isGainedOneRedAt_iff {α β Γ : Type*} [Group Γ]
    {M M_red : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedOneRedAt M M_red v₀ ↔ IsGainedOneExtAt M_red M v₀ := by rw [isGainedOneRedAt_def]

/-- Gained loop-$1$-reduction at `v₀` (`M` reduces to `M_red` iff `M` is a gained
loop-$1$-extension of `M_red` at `v₀`). -/
def IsGainedLoopOneRedAtWith {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M_red : Graph.GainGraph α β Γ) (v₀ : α) : Prop :=
  IsGainedLoopOneExtAtWith χ M_red M v₀

theorem isGainedLoopOneRedAtWith_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M_red : Graph.GainGraph α β Γ) (v₀ : α) :
    IsGainedLoopOneRedAtWith χ M M_red v₀ = IsGainedLoopOneExtAtWith χ M_red M v₀ := by rfl

@[simp]
theorem isGainedLoopOneRedAtWith_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M_red : Graph.GainGraph α β Γ} {v₀ : α} :
    IsGainedLoopOneRedAtWith χ M M_red v₀ ↔ IsGainedLoopOneExtAtWith χ M_red M v₀ := by
  rw [isGainedLoopOneRedAtWith_def]

/-- One single gained extension step (`0`-extension, `1`-extension, or `χ`-loop-`1`-extension). -/
def IsGainedExtStep {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) : Prop :=
  IsGainedZeroExt M M' ∨ IsGainedOneExt M M' ∨ IsGainedLoopOneExtWith χ M M'

theorem isGainedExtStep_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M M' : Graph.GainGraph α β Γ) :
    IsGainedExtStep χ M M' =
      (IsGainedZeroExt M M' ∨ IsGainedOneExt M M' ∨ IsGainedLoopOneExtWith χ M M') := by rfl

@[simp]
theorem isGainedExtStep_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M M' : Graph.GainGraph α β Γ} :
    IsGainedExtStep χ M M' ↔
      IsGainedZeroExt M M' ∨ IsGainedOneExt M M' ∨ IsGainedLoopOneExtWith χ M M' := by
  rw [isGainedExtStep_def]

/-- Constructibility of `M` from a `χ`-split-tight gain graph on $K_1^1$ via a finite sequence of
gained $0$-extensions, $1$-extensions, and `χ`-loop-$1$-extensions. -/
def IsConstructibleFromK11With {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M : Graph.GainGraph α β Γ) : Prop :=
  ∃ M₀ : Graph.GainGraph α β Γ,
    IsK11GainGraph M₀ ∧ M₀.IsSplitTight χ ∧
      Relation.ReflTransGen (IsGainedExtStep χ) M₀ M

theorem isConstructibleFromK11With_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M : Graph.GainGraph α β Γ) :
    IsConstructibleFromK11With χ M = ∃ M₀ : Graph.GainGraph α β Γ,
      IsK11GainGraph M₀ ∧ M₀.IsSplitTight χ ∧
        Relation.ReflTransGen (IsGainedExtStep χ) M₀ M := by rfl

/-- Constructibility of an `H`-gain multigraph (`H ≤ pmGroup`) from an `H`-tight gain graph on
$K_1^1$ via a finite sequence of gained $0$-, $1$-, and loop-$1$-extensions. -/
def IsConstructibleFromK11 {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) : Prop :=
  ∃ M₀ : Graph.GainGraph α β H,
    IsK11GainGraph M₀ ∧ IsWallpaperTight H M₀ ∧
      Relation.ReflTransGen (IsGainedExtStep (subgroupReflectionSignHom hH)) M₀ M

theorem isConstructibleFromK11_def {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) :
    IsConstructibleFromK11 hH M = ∃ M₀ : Graph.GainGraph α β H,
      IsK11GainGraph M₀ ∧ IsWallpaperTight H M₀ ∧
        Relation.ReflTransGen (IsGainedExtStep (subgroupReflectionSignHom hH)) M₀ M := by rfl

@[simp]
theorem isConstructibleFromK11_iff_with {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) :
    IsConstructibleFromK11 hH M ↔
      IsConstructibleFromK11With (subgroupReflectionSignHom hH) M := by
  rw [isConstructibleFromK11_def, isConstructibleFromK11With_def]
  simp only [isWallpaperTight_iff_isSplitTight hH]

end ExtensionsAndReductions

end Papers.arxiv_2502_14392
