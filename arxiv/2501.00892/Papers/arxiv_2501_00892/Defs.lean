module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2501_00892.AhlforsRegular

/-!
# Geometrically Regular Partitions, Separation Dimension, and Partition Graphs

Core geometric and combinatorial definitions from Robin Jackson, *The Chromatic Tiling Theorem:
Scaling Laws and the Separation Dimension of Fractal Partitions* (`arXiv:2501.00892`), Section 2
and Section 6.2: relative interiors in the subspace topology, tile partitions, separation sets and
separation dimension, geometrically regular partitions (GRPs), the associated partition graph and
chromatic number, and the minimal separation dimension variational infimum.

## Main declarations

- **Relative interior**: `Papers.arxiv_2501_00892.relInterior`,
  `Papers.arxiv_2501_00892.relInterior_def`,
  `Papers.arxiv_2501_00892.relInterior_subset_fst`,
  `Papers.arxiv_2501_00892.relInterior_subset`,
  `Papers.arxiv_2501_00892.mem_relInterior_iff`,
  `Papers.arxiv_2501_00892.mem_relInterior_iff_ball`,
  `Papers.arxiv_2501_00892.relInterior_self`,
  `Papers.arxiv_2501_00892.relInterior_mono`,
  `Papers.arxiv_2501_00892.isOpen_preimage_relInterior`,
  `Papers.arxiv_2501_00892.ball_inter_subset_relInterior`,
  `Papers.arxiv_2501_00892.inter_ball_subset_relInterior`.
- **Tile partitions and separation dimension**: `Papers.arxiv_2501_00892.IsTilePartition`,
  `Papers.arxiv_2501_00892.isTilePartition_def`,
  `Papers.arxiv_2501_00892.isTilePartition_iff`,
  `Papers.arxiv_2501_00892.separationSet`,
  `Papers.arxiv_2501_00892.separationDim`,
  `Papers.arxiv_2501_00892.isCompact_separationSet`,
  `Papers.arxiv_2501_00892.separationSet_subset`,
  `Papers.arxiv_2501_00892.dimH_separationSet_le`,
  `Papers.arxiv_2501_00892.separationDim_nonneg`,
  `Papers.arxiv_2501_00892.separationDim_eq_of_dimH`.
- **Geometrically regular partitions and partition graph**:
  `Papers.arxiv_2501_00892.IsGeomRegularPartitionWith`,
  `Papers.arxiv_2501_00892.IsGeomRegularPartition`,
  `Papers.arxiv_2501_00892.IsGeomRegularPartitionWith.dSep_eq_separationDim`,
  `Papers.arxiv_2501_00892.IsGeomRegularPartitionWith.finite_tiles`,
  `Papers.arxiv_2501_00892.isGeomRegularPartition_iff_exists`,
  `Papers.arxiv_2501_00892.partitionGraph`,
  `Papers.arxiv_2501_00892.partitionChromaticNumber`,
  `Papers.arxiv_2501_00892.partitionGraph_adj_iff_inter_nonempty`,
  `Papers.arxiv_2501_00892.IsGeomRegularPartitionWith.chromaticNumber_lt_top`.
- **Minimal separation dimension**: `Papers.arxiv_2501_00892.minimalSeparationDim`,
  `Papers.arxiv_2501_00892.nontrivialMinimalSeparationDim`,
  `Papers.arxiv_2501_00892.minimalSeparationDim_nonneg`,
  `Papers.arxiv_2501_00892.nontrivialMinimalSeparationDim_nonneg`,
  `Papers.arxiv_2501_00892.minimalSeparationDim_le_of_isGeomRegularPartition`,
  `Papers.arxiv_2501_00892.nontrivialMinimalSeparationDim_le_of_isGeomRegularPartition`,
  `Papers.arxiv_2501_00892.minimalSeparationDim_le_dimH`,
  `Papers.arxiv_2501_00892.nontrivialMinimalSeparationDim_le_dimH`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  `\label{sec:framework}` (Definitions 2.2–2.5,
  lines 131–166), Section 6.2 Conjecture (lines 250–257).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00892

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Relative Interior in the Subspace Topology -/

section RelInterior

variable {X : Type*}

/-- The *relative interior* $\mathrm{int}_F(A)$ of $A$ in $F$, defined as the image in $X$ of the
interior of $F \cap A$ in the subspace topology on $F$. -/
def relInterior [TopologicalSpace X] (F A : Set X) : Set X :=
  Subtype.val '' interior ((Subtype.val : F → X) ⁻¹' A)

/-- Definitional unfolding of `relInterior`. -/
theorem relInterior_def [TopologicalSpace X] (F A : Set X) :
    relInterior F A = Subtype.val '' interior ((Subtype.val : F → X) ⁻¹' A) := by rfl

/-- The relative interior $\mathrm{int}_F(A)$ is contained in the ambient domain $F$. -/
theorem relInterior_subset_fst [TopologicalSpace X] (F A : Set X) : relInterior F A ⊆ F :=
  Subtype.coe_image_subset F _

/-- The relative interior $\mathrm{int}_F(A)$ is contained in $A$. -/
theorem relInterior_subset [TopologicalSpace X] (F A : Set X) : relInterior F A ⊆ A := by
  rintro x ⟨y, hy, rfl⟩
  exact interior_subset (s := (Subtype.val : F → X) ⁻¹' A) hy

/-- Characterization of membership in `relInterior` via open sets in $X$. -/
theorem mem_relInterior_iff [TopologicalSpace X] {F A : Set X} {x : X} :
    x ∈ relInterior F A ↔ x ∈ F ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ F ∩ U ⊆ A := by
  constructor
  · rintro ⟨⟨y, hyF⟩, hyint, rfl⟩
    refine ⟨hyF, ?_⟩
    rw [mem_interior] at hyint
    rcases hyint with ⟨V, hVA, hVopen, hyV⟩
    rw [isOpen_induced_iff] at hVopen
    rcases hVopen with ⟨U, hUopen, rfl⟩
    exact ⟨U, hUopen, hyV, fun z ⟨hzF, hzU⟩ ↦
      hVA (show (⟨z, hzF⟩ : F) ∈ (Subtype.val : F → X) ⁻¹' U from hzU)⟩
  · rintro ⟨hxF, U, hUopen, hxU, hsub⟩
    exact ⟨⟨x, hxF⟩, mem_interior.mpr ⟨(Subtype.val : F → X) ⁻¹' U, fun y hy ↦ hsub ⟨y.2, hy⟩,
      hUopen.preimage continuous_subtype_val, hxU⟩, rfl⟩

/-- Characterization of membership in `relInterior` via open metric balls. -/
theorem mem_relInterior_iff_ball [PseudoMetricSpace X] {F A : Set X} {x : X} :
    x ∈ relInterior F A ↔ x ∈ F ∧ ∃ r : ℝ, 0 < r ∧ F ∩ Metric.ball x r ⊆ A := by
  rw [mem_relInterior_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hUopen, hxU, hsub⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUopen x hxU
    exact ⟨r, hr, (inter_subset_inter_right F hrU).trans hsub⟩
  · rintro ⟨r, hr, hsub⟩
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hsub⟩

@[simp]
theorem relInterior_self [TopologicalSpace X] (F : Set X) : relInterior F F = F := by
  ext x
  rw [mem_relInterior_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, Set.univ, isOpen_univ, mem_univ x, inter_subset_left⟩⟩

@[simp]
theorem relInterior_empty [TopologicalSpace X] (F : Set X) : relInterior F ∅ = ∅ :=
  subset_empty_iff.mp (relInterior_subset F ∅)

/-- Monotonicity of `relInterior` in its second argument. -/
theorem relInterior_mono [TopologicalSpace X] {F A B : Set X} (h : A ⊆ B) :
    relInterior F A ⊆ relInterior F B := by
  intro x hx
  rw [mem_relInterior_iff] at hx ⊢
  exact ⟨hx.1, let ⟨U, hU, hxU, hsub⟩ := hx.2; ⟨U, hU, hxU, hsub.trans h⟩⟩

/-- The preimage of `relInterior F A` in the subtype $F$ is open in $F$. -/
theorem isOpen_preimage_relInterior [TopologicalSpace X] (F A : Set X) :
    IsOpen ((Subtype.val : F → X) ⁻¹' relInterior F A) := by
  rw [relInterior_def, Subtype.val_injective.preimage_image]; exact isOpen_interior

/-- Any open ball intersected with $F$ that lies in $A$ is contained in `relInterior F A`. -/
theorem ball_inter_subset_relInterior [PseudoMetricSpace X] {F A : Set X} {x : X} {r : ℝ}
    (h : Metric.ball x r ∩ F ⊆ A) : Metric.ball x r ∩ F ⊆ relInterior F A := by
  intro y ⟨hyball, hyF⟩
  rw [mem_relInterior_iff]
  exact ⟨hyF, Metric.ball x r, Metric.isOpen_ball, hyball, fun z ⟨hzF, hzball⟩ ↦ h ⟨hzball, hzF⟩⟩

/-- Any intersection $F \cap B(x, r) \subseteq A$ is contained in `relInterior F A`. -/
theorem inter_ball_subset_relInterior [PseudoMetricSpace X] {F A : Set X} {x : X} {r : ℝ}
    (h : F ∩ Metric.ball x r ⊆ A) : F ∩ Metric.ball x r ⊆ relInterior F A := by
  rw [inter_comm]; exact ball_inter_subset_relInterior (by rwa [inter_comm])

end RelInterior

/-! ### Tile Partitions, Separation Set, and Separation Dimension -/

section Partitions

variable {X : Type*}

/-- A *tile partition* (or *tiling*) $\mathcal{T}$ of $F \subseteq X$ is a countable collection of
compact, connected subsets of $X$ whose union is $F$ and whose relative interiors in $F$ are
pairwise disjoint. -/
def IsTilePartition [TopologicalSpace X] (F : Set X) (T : Set (Set X)) : Prop :=
  T.Countable ∧ (∀ t ∈ T, IsCompact t ∧ IsConnected t) ∧ ⋃₀ T = F ∧
    T.PairwiseDisjoint (relInterior F)

/-- Definitional unfolding of `IsTilePartition`. -/
theorem isTilePartition_def [TopologicalSpace X] (F : Set X) (T : Set (Set X)) :
    IsTilePartition F T = (T.Countable ∧ (∀ t ∈ T, IsCompact t ∧ IsConnected t) ∧
      ⋃₀ T = F ∧ T.PairwiseDisjoint (relInterior F)) := by rfl

@[simp, grind =]
theorem isTilePartition_iff [TopologicalSpace X] {F : Set X} {T : Set (Set X)} :
    IsTilePartition F T ↔ T.Countable ∧ (∀ t ∈ T, IsCompact t ∧ IsConnected t) ∧
      ⋃₀ T = F ∧ T.PairwiseDisjoint (relInterior F) := by rfl

section TilePartitionProjections

variable [TopologicalSpace X] {F : Set X} {T : Set (Set X)}

/-- Countability of the tile collection $\mathcal{T}$. -/
theorem IsTilePartition.countable (h : IsTilePartition F T) : T.Countable := h.1

/-- Compactness of every tile $t \in \mathcal{T}$. -/
theorem IsTilePartition.isCompact (h : IsTilePartition F T) {t : Set X} (ht : t ∈ T) :
    IsCompact t := (h.2.1 t ht).1

/-- Connectedness of every tile $t \in \mathcal{T}$. -/
theorem IsTilePartition.isConnected (h : IsTilePartition F T) {t : Set X} (ht : t ∈ T) :
    IsConnected t := (h.2.1 t ht).2

/-- Nonemptiness of every tile $t \in \mathcal{T}$. -/
theorem IsTilePartition.nonempty (h : IsTilePartition F T) {t : Set X} (ht : t ∈ T) :
    t.Nonempty := (h.isConnected ht).nonempty

/-- Union coverage $\bigcup \mathcal{T} = F$. -/
theorem IsTilePartition.sUnion_eq (h : IsTilePartition F T) : ⋃₀ T = F := h.2.2.1

/-- Every tile $t \in \mathcal{T}$ is a subset of $F$. -/
theorem IsTilePartition.subset (h : IsTilePartition F T) {t : Set X} (ht : t ∈ T) : t ⊆ F :=
  h.sUnion_eq ▸ subset_sUnion_of_mem ht

/-- Pairwise disjointness of the relative interiors of tiles in $\mathcal{T}$. -/
theorem IsTilePartition.pairwiseDisjoint (h : IsTilePartition F T) :
    T.PairwiseDisjoint (relInterior F) := h.2.2.2

/-- Disjointness of relative interiors of two distinct tiles $t_1, t_2 \in \mathcal{T}$. -/
theorem IsTilePartition.disjoint_relInterior (h : IsTilePartition F T) {t₁ t₂ : Set X}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    Disjoint (relInterior F t₁) (relInterior F t₂) := h.pairwiseDisjoint ht₁ ht₂ hne

/-- Closedness of every tile $t \in \mathcal{T}$ in a Hausdorff space. -/
theorem IsTilePartition.isClosed [T2Space X] (h : IsTilePartition F T) {t : Set X}
    (ht : t ∈ T) : IsClosed t := (h.isCompact ht).isClosed

end TilePartitionProjections

/-- The *separation set* $S(\mathcal{T}) := F \setminus \bigcup_{t \in \mathcal{T}}
\mathrm{int}_F(t)$ consisting of points in $F$ outside the relative interior of every tile. -/
def separationSet [TopologicalSpace X] (F : Set X) (T : Set (Set X)) : Set X :=
  F \ ⋃ t ∈ T, relInterior F t

/-- Definitional unfolding of `separationSet`. -/
theorem separationSet_def [TopologicalSpace X] (F : Set X) (T : Set (Set X)) :
    separationSet F T = F \ ⋃ t ∈ T, relInterior F t := by rfl

/-- Membership characterization for `separationSet`. -/
theorem mem_separationSet_iff [TopologicalSpace X] {F : Set X} {T : Set (Set X)} {x : X} :
    x ∈ separationSet F T ↔ x ∈ F ∧ ∀ t ∈ T, x ∉ relInterior F t := by
  simp [separationSet]

/-- The separation set is contained in $F$. -/
theorem separationSet_subset [TopologicalSpace X] (F : Set X) (T : Set (Set X)) :
    separationSet F T ⊆ F := Set.sdiff_subset

/-- If $F$ is compact, then the separation set $S(\mathcal{T})$ is compact. -/
theorem isCompact_separationSet [TopologicalSpace X] {F : Set X} (hF : IsCompact F)
    (T : Set (Set X)) : IsCompact (separationSet F T) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let U : Set F := ⋃ t ∈ T, (Subtype.val : F → X) ⁻¹' relInterior F t
  have hU_open : IsOpen U := isOpen_biUnion fun t _ ↦ isOpen_preimage_relInterior F t
  have himg : Subtype.val '' Uᶜ = separationSet F T := by
    ext x
    constructor
    · rintro ⟨⟨y, hyF⟩, hyU, rfl⟩
      exact ⟨hyF, fun hmem ↦ hyU (by simpa [U] using hmem)⟩
    · rintro ⟨hxF, hxmem⟩
      exact ⟨⟨x, hxF⟩, fun hmem ↦ hxmem (by simpa [U] using hmem), rfl⟩
  rw [← himg]
  exact hU_open.isClosed_compl.isCompact.image continuous_subtype_val

/-- The *separation dimension* $d_{\mathrm{sep}}(\mathcal{T}) :=
\dim_{\mathrm{H}}(S(\mathcal{T})) \in \mathbb{R}$ (projected to $\mathbb{R}$ via
`ENNReal.toReal`). -/
noncomputable def separationDim [MetricSpace X] (F : Set X) (T : Set (Set X)) : ℝ :=
  (dimH (separationSet F T)).toReal

/-- Definitional unfolding of `separationDim`. -/
theorem separationDim_def [MetricSpace X] (F : Set X) (T : Set (Set X)) :
    separationDim F T = (dimH (separationSet F T)).toReal := by rfl

/-- Monotonicity bound $\dim_{\mathrm{H}}(S(\mathcal{T})) \le \dim_{\mathrm{H}}(F)$. -/
theorem dimH_separationSet_le [MetricSpace X] (F : Set X) (T : Set (Set X)) :
    dimH (separationSet F T) ≤ dimH F := dimH_mono (separationSet_subset F T)

/-- Nonnegativity $0 \le d_{\mathrm{sep}}(\mathcal{T})$ of the separation dimension. -/
theorem separationDim_nonneg [MetricSpace X] (F : Set X) (T : Set (Set X)) :
    0 ≤ separationDim F T := ENNReal.toReal_nonneg

/-- Exact value of `separationDim` when $\dim_{\mathrm{H}}(S(\mathcal{T})) = d \ge 0$. -/
theorem separationDim_eq_of_dimH [MetricSpace X] {F : Set X} {T : Set (Set X)} {d : ℝ}
    (hd : 0 ≤ d) (h : dimH (separationSet F T) = ENNReal.ofReal d) :
    separationDim F T = d := by rw [separationDim_def, h, ENNReal.toReal_ofReal hd]

/-- Whenever $\dim_{\mathrm{H}}(F) < \infty$, the separation dimension is bounded above by
$(\dim_{\mathrm{H}}(F)).\mathrm{toReal}$. -/
theorem separationDim_le_dimH [MetricSpace X] {F : Set X} (T : Set (Set X))
    (hdim : dimH F ≠ ⊤) : separationDim F T ≤ (dimH F).toReal :=
  ENNReal.toReal_mono hdim (dimH_separationSet_le F T)

end Partitions

/-! ### Geometrically Regular Partitions and Partition Graph -/

section GeomRegularPartition

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A tile partition $\mathcal{T}$ of $F$ is a *geometrically regular partition (GRP) with
parameters $(r_{\min}, r_{\max}, c, d_{\mathrm{sep}})$* if:
1. $0 < r_{\min} \le r_{\max}$ and every tile $t \in \mathcal{T}$ contains a center $x_t \in t$
   with $F \cap B(x_t, r_{\min}) \subseteq t \subseteq F \cap B(x_t, r_{\max})$;
2. the separation set $S(\mathcal{T})$ is Hausdorff Ahlfors $d_{\mathrm{sep}}$-regular;
3. $c > 0$ and for any two distinct tiles $t_1, t_2 \in \mathcal{T}$ with nonempty intersection,
   $\overline{t_1} \cap \overline{t_2}$ contains a ball $S(\mathcal{T}) \cap B(z, c \cdot r_{\min})$
   centered at some $z \in S(\mathcal{T})$. -/
def IsGeomRegularPartitionWith (F : Set X) (T : Set (Set X))
    (rMin rMax c dSep : ℝ) : Prop :=
  IsTilePartition F T ∧
    0 < rMin ∧ rMin ≤ rMax ∧
    (∀ t ∈ T, ∃ x ∈ t, F ∩ Metric.ball x rMin ⊆ t ∧ t ⊆ F ∩ Metric.ball x rMax) ∧
    IsHausdorffAhlforsRegular dSep (separationSet F T) ∧
    0 < c ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → (t₁ ∩ t₂).Nonempty →
      ∃ z ∈ separationSet F T,
        separationSet F T ∩ Metric.ball z (c * rMin) ⊆ closure t₁ ∩ closure t₂)

/-- Definitional unfolding of `IsGeomRegularPartitionWith`. -/
theorem isGeomRegularPartitionWith_def (F : Set X) (T : Set (Set X))
    (rMin rMax c dSep : ℝ) :
    IsGeomRegularPartitionWith F T rMin rMax c dSep =
      (IsTilePartition F T ∧
        0 < rMin ∧ rMin ≤ rMax ∧
        (∀ t ∈ T, ∃ x ∈ t, F ∩ Metric.ball x rMin ⊆ t ∧ t ⊆ F ∩ Metric.ball x rMax) ∧
        IsHausdorffAhlforsRegular dSep (separationSet F T) ∧
        0 < c ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → (t₁ ∩ t₂).Nonempty →
          ∃ z ∈ separationSet F T,
            separationSet F T ∩ Metric.ball z (c * rMin) ⊆ closure t₁ ∩ closure t₂)) := by rfl

@[simp, grind =]
theorem isGeomRegularPartitionWith_iff {F : Set X} {T : Set (Set X)}
    {rMin rMax c dSep : ℝ} :
    IsGeomRegularPartitionWith F T rMin rMax c dSep ↔
      IsTilePartition F T ∧
        0 < rMin ∧ rMin ≤ rMax ∧
        (∀ t ∈ T, ∃ x ∈ t, F ∩ Metric.ball x rMin ⊆ t ∧ t ⊆ F ∩ Metric.ball x rMax) ∧
        IsHausdorffAhlforsRegular dSep (separationSet F T) ∧
        0 < c ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → (t₁ ∩ t₂).Nonempty →
          ∃ z ∈ separationSet F T,
            separationSet F T ∩ Metric.ball z (c * rMin) ⊆ closure t₁ ∩ closure t₂) := by rfl

/-- A collection $\mathcal{T}$ is a *geometrically regular partition (GRP)* of $F$ if it satisfies
`IsGeomRegularPartitionWith F T rMin rMax c (separationDim F T)` for some parameters
$r_{\min}, r_{\max}, c$. -/
def IsGeomRegularPartition (F : Set X) (T : Set (Set X)) : Prop :=
  ∃ rMin rMax c : ℝ, IsGeomRegularPartitionWith F T rMin rMax c (separationDim F T)

/-- Definitional unfolding of `IsGeomRegularPartition`. -/
theorem isGeomRegularPartition_def (F : Set X) (T : Set (Set X)) :
    IsGeomRegularPartition F T =
      ∃ rMin rMax c : ℝ, IsGeomRegularPartitionWith F T rMin rMax c (separationDim F T) := by rfl

@[simp, grind =]
theorem isGeomRegularPartition_iff {F : Set X} {T : Set (Set X)} :
    IsGeomRegularPartition F T ↔
      ∃ rMin rMax c : ℝ, IsGeomRegularPartitionWith F T rMin rMax c (separationDim F T) := by rfl

section GRPProjections

variable {F : Set X} {T : Set (Set X)} {rMin rMax c dSep : ℝ}

/-- Underlying tile partition of a GRP. -/
theorem IsGeomRegularPartitionWith.isTilePartition
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : IsTilePartition F T := h.1

/-- Strict positivity $r_{\min} > 0$ of the inner tile radius. -/
theorem IsGeomRegularPartitionWith.rMin_pos
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : 0 < rMin := h.2.1

/-- Radius ordering $r_{\min} \le r_{\max}$. -/
theorem IsGeomRegularPartitionWith.rMin_le_rMax
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : rMin ≤ rMax := h.2.2.1

/-- Strict positivity $r_{\max} > 0$ of the outer tile radius. -/
theorem IsGeomRegularPartitionWith.rMax_pos
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : 0 < rMax :=
  h.rMin_pos.trans_le h.rMin_le_rMax

/-- Uniform geometric regularity of tiles in a GRP. -/
theorem IsGeomRegularPartitionWith.exists_ball_subset_and_subset_ball
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) {t : Set X} (ht : t ∈ T) :
    ∃ x ∈ t, F ∩ Metric.ball x rMin ⊆ t ∧ t ⊆ F ∩ Metric.ball x rMax := h.2.2.2.1 t ht

/-- Hausdorff Ahlfors $d_{\mathrm{sep}}$-regularity of the separation set of a GRP. -/
theorem IsGeomRegularPartitionWith.isHausdorffAhlforsRegular_separationSet
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) :
    IsHausdorffAhlforsRegular dSep (separationSet F T) := h.2.2.2.2.1

/-- Strict positivity $c > 0$ of the interface substantiality constant. -/
theorem IsGeomRegularPartitionWith.c_pos
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : 0 < c := h.2.2.2.2.2.1

/-- Interface substantiality for intersecting distinct tiles of a GRP. -/
theorem IsGeomRegularPartitionWith.exists_ball_subset_closure_inter
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) {t₁ t₂ : Set X}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) (hint : (t₁ ∩ t₂).Nonempty) :
    ∃ z ∈ separationSet F T,
      separationSet F T ∩ Metric.ball z (c * rMin) ⊆ closure t₁ ∩ closure t₂ :=
  h.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂ hne hint

/-- Nonnegativity $d_{\mathrm{sep}} \ge 0$ of the separation dimension parameter in a GRP. -/
theorem IsGeomRegularPartitionWith.dSep_nonneg
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : 0 ≤ dSep :=
  h.isHausdorffAhlforsRegular_separationSet.nonneg_dim

/-- Coincidence of the parameter $d_{\mathrm{sep}}$ with `separationDim F T`. -/
theorem IsGeomRegularPartitionWith.dSep_eq_separationDim
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : dSep = separationDim F T := by
  have hs := h.isHausdorffAhlforsRegular_separationSet
  exact (separationDim_eq_of_dimH hs.nonneg_dim hs.dimH_eq).symm

/-- Existential projection from `IsGeomRegularPartitionWith` to `IsGeomRegularPartition`. -/
theorem IsGeomRegularPartitionWith.isGeomRegularPartition
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) : IsGeomRegularPartition F T :=
  ⟨rMin, rMax, c, h.dSep_eq_separationDim ▸ h⟩

/-- Characterization of `IsGeomRegularPartition` allowing an arbitrary `dSep` witness. -/
theorem isGeomRegularPartition_iff_exists {F : Set X} {T : Set (Set X)} :
    IsGeomRegularPartition F T ↔
      ∃ rMin rMax c dSep : ℝ, IsGeomRegularPartitionWith F T rMin rMax c dSep :=
  ⟨fun ⟨rMin, rMax, c, h⟩ ↦ ⟨rMin, rMax, c, separationDim F T, h⟩,
   fun ⟨_, _, _, _, h⟩ ↦ h.isGeomRegularPartition⟩

/-- Any GRP of a compact set $F$ has finitely many tiles. -/
theorem IsGeomRegularPartitionWith.finite_tiles
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) (hF : IsCompact F) : T.Finite := by
  classical
  have htile := h.isTilePartition
  choose x hx_mem hx_ball using fun t : T ↦ h.exists_ball_subset_and_subset_ball t.2
  have hxF : ∀ t : T, x t ∈ F := fun t ↦ htile.subset t.2 (hx_mem t)
  have hx_rel : ∀ t : T, F ∩ Metric.ball (x t) rMin ⊆ relInterior F (t : Set X) :=
    fun t ↦ inter_ball_subset_relInterior (hx_ball t).1
  have hsep : ∀ t₁ t₂ : T, t₁ ≠ t₂ → rMin ≤ dist (x t₁) (x t₂) := by
    intro t₁ t₂ hne
    by_contra hlt
    push Not at hlt
    have hmem₁ : x t₂ ∈ relInterior F (t₁ : Set X) := hx_rel t₁ ⟨hxF t₂, Metric.mem_ball'.mpr hlt⟩
    have hmem₂ : x t₂ ∈ relInterior F (t₂ : Set X) :=
      hx_rel t₂ ⟨hxF t₂, Metric.mem_ball_self h.rMin_pos⟩
    have hdisj := htile.disjoint_relInterior t₁.2 t₂.2 (Subtype.coe_ne_coe.mpr hne)
    exact (Set.disjoint_left.mp hdisj) hmem₁ hmem₂
  obtain ⟨s, hs_fin, hs_cov⟩ :=
    Metric.totallyBounded_iff.mp hF.totallyBounded (rMin / 2) (half_pos h.rMin_pos)
  have hcenter_cov : ∀ t : T, ∃ y ∈ s, x t ∈ Metric.ball y (rMin / 2) := fun t ↦ by
    simpa [mem_iUnion₂] using hs_cov (hxF t)
  choose center hcenter_mem hcenter_ball using hcenter_cov
  have hinj : Function.Injective (fun t : T ↦ (⟨center t, hcenter_mem t⟩ : s)) := by
    intro t₁ t₂ heq
    have hceq : center t₁ = center t₂ := congrArg Subtype.val heq
    by_contra hne
    have hdist_le : dist (x t₁) (x t₂) < rMin := by
      have h1 : dist (x t₁) (center t₁) < rMin / 2 := Metric.mem_ball.mp (hcenter_ball t₁)
      have h2 : dist (center t₁) (x t₂) < rMin / 2 := by
        rw [hceq]
        exact Metric.mem_ball'.mp (hcenter_ball t₂)
      linarith [dist_triangle (x t₁) (center t₁) (x t₂)]
    exact (hsep t₁ t₂ hne).not_gt hdist_le
  have : Finite s := hs_fin.to_subtype
  have : Finite T := Finite.of_injective _ hinj
  exact Set.finite_coe_iff.mp this

/-- Underlying tile partition of an existential GRP. -/
theorem IsGeomRegularPartition.isTilePartition {F : Set X} {T : Set (Set X)}
    (h : IsGeomRegularPartition F T) : IsTilePartition F T :=
  let ⟨_, _, _, hw⟩ := h; hw.isTilePartition

/-- Any GRP of a compact set $F$ has finitely many tiles. -/
theorem IsGeomRegularPartition.finite_tiles {F : Set X} {T : Set (Set X)}
    (h : IsGeomRegularPartition F T) (hF : IsCompact F) : T.Finite :=
  let ⟨_, _, _, hw⟩ := h; hw.finite_tiles hF

/-- Hausdorff Ahlfors regularity of the separation set of an existential GRP. -/
theorem IsGeomRegularPartition.isHausdorffAhlforsRegular_separationSet {F : Set X}
    {T : Set (Set X)} (h : IsGeomRegularPartition F T) :
    IsHausdorffAhlforsRegular (separationDim F T) (separationSet F T) :=
  let ⟨_, _, _, hw⟩ := h; hw.isHausdorffAhlforsRegular_separationSet

end GRPProjections

omit [MeasurableSpace X] [BorelSpace X] in
/-- The *partition graph* $G_{\mathcal{T}}$ on vertex set $\mathcal{T}$: two distinct tiles
$t_1, t_2 \in \mathcal{T}$ are adjacent iff $\overline{t_1} \cap \overline{t_2}$ contains a ball
$S(\mathcal{T}) \cap B(z, c \cdot r_{\min})$ centered at some $z \in S(\mathcal{T})$. -/
def partitionGraph (F : Set X) (T : Set (Set X)) (rMin c : ℝ) : SimpleGraph T where
  Adj u v := u ≠ v ∧
    ∃ z ∈ separationSet F T,
      separationSet F T ∩ Metric.ball z (c * rMin) ⊆ closure (u : Set X) ∩ closure (v : Set X)
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by
    obtain ⟨z, hz, hsub⟩ := h.2
    exact ⟨z, hz, by simpa only [inter_comm] using hsub⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Adjacency characterization for `partitionGraph`. -/
theorem partitionGraph_adj_iff (F : Set X) (T : Set (Set X)) (rMin c : ℝ) (u v : T) :
    (partitionGraph F T rMin c).Adj u v ↔
      u ≠ v ∧ ∃ z ∈ separationSet F T,
        separationSet F T ∩ Metric.ball z (c * rMin) ⊆
          closure (u : Set X) ∩ closure (v : Set X) := by rfl

omit [MeasurableSpace X] [BorelSpace X] in
/-- The *chromatic number* $\chi(\mathcal{T})$ of the partition graph $G_{\mathcal{T}}$. -/
noncomputable def partitionChromaticNumber (F : Set X) (T : Set (Set X))
    (rMin c : ℝ) : ℕ∞ := (partitionGraph F T rMin c).chromaticNumber

omit [MeasurableSpace X] [BorelSpace X] in
/-- Definitional unfolding of `partitionChromaticNumber`. -/
theorem partitionChromaticNumber_def (F : Set X) (T : Set (Set X)) (rMin c : ℝ) :
    partitionChromaticNumber F T rMin c = (partitionGraph F T rMin c).chromaticNumber := by rfl

/-- Under a GRP, two distinct tiles are adjacent in `partitionGraph` if and only if they
have a nonempty intersection. -/
theorem partitionGraph_adj_iff_inter_nonempty
    {F : Set X} {T : Set (Set X)} {rMin rMax c dSep : ℝ}
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) (u v : T) :
    (partitionGraph F T rMin c).Adj u v ↔ u ≠ v ∧ ((u : Set X) ∩ (v : Set X)).Nonempty := by
  rw [partitionGraph_adj_iff]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz, hsub⟩
    have hcr : 0 < c * rMin := mul_pos h.c_pos h.rMin_pos
    have hz_cl : z ∈ closure (u : Set X) ∩ closure (v : Set X) :=
      hsub ⟨hz, Metric.mem_ball_self hcr⟩
    rw [(h.isTilePartition.isClosed u.2).closure_eq,
      (h.isTilePartition.isClosed v.2).closure_eq] at hz_cl
    exact ⟨z, hz_cl⟩
  · intro hint
    exact h.exists_ball_subset_closure_inter u.2 v.2 (Subtype.coe_ne_coe.mpr hne) hint

/-- For any compact $F$ and any GRP $\mathcal{T}$ of $F$, the chromatic number
$\chi(\mathcal{T})$ is finite. -/
theorem IsGeomRegularPartitionWith.chromaticNumber_lt_top
    {F : Set X} {T : Set (Set X)} {rMin rMax c dSep : ℝ}
    (h : IsGeomRegularPartitionWith F T rMin rMax c dSep) (hF : IsCompact F) :
    partitionChromaticNumber F T rMin c < ⊤ := by
  have hfin : Finite T := (h.finite_tiles hF).to_subtype
  have : Fintype T := Fintype.ofFinite T
  exact (partitionGraph F T rMin c).chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)

end GeomRegularPartition

/-! ### Minimal Separation Dimension -/

section MinimalSeparationDim

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The *minimal separation dimension* $d_{\mathrm{sep}}^{\min}(F)$ of $F$, defined as the
infimum of `separationDim F T` over all geometrically regular partitions $\mathcal{T}$ of
$F$ (returning $0$ when no GRP exists). -/
noncomputable def minimalSeparationDim (F : Set X) : ℝ :=
  sInf ((separationDim F) '' {T : Set (Set X) | IsGeomRegularPartition F T})

/-- Definitional unfolding of `minimalSeparationDim`. -/
theorem minimalSeparationDim_def (F : Set X) :
    minimalSeparationDim F =
      sInf ((separationDim F) '' {T : Set (Set X) | IsGeomRegularPartition F T}) := by rfl

/-- The *nontrivial minimal separation dimension* of $F$, restricting the infimum to
geometrically regular partitions $\mathcal{T}$ having at least two distinct tiles (`Set.Nontrivial`
$\mathcal{T}$). -/
noncomputable def nontrivialMinimalSeparationDim (F : Set X) : ℝ :=
  sInf ((separationDim F) '' {T : Set (Set X) | T.Nontrivial ∧ IsGeomRegularPartition F T})

/-- Definitional unfolding of `nontrivialMinimalSeparationDim`. -/
theorem nontrivialMinimalSeparationDim_def (F : Set X) :
    nontrivialMinimalSeparationDim F =
      sInf ((separationDim F) ''
        {T : Set (Set X) | T.Nontrivial ∧ IsGeomRegularPartition F T}) := by rfl

/-- Nonnegativity $0 \le d_{\mathrm{sep}}^{\min}(F)$. -/
theorem minimalSeparationDim_nonneg (F : Set X) : 0 ≤ minimalSeparationDim F :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _

/-- Nonnegativity of the nontrivial minimal separation dimension. -/
theorem nontrivialMinimalSeparationDim_nonneg (F : Set X) :
    0 ≤ nontrivialMinimalSeparationDim F :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _

/-- Any GRP $\mathcal{T}$ of $F$ gives an upper bound $d_{\mathrm{sep}}^{\min}(F) \le
d_{\mathrm{sep}}(\mathcal{T})$. -/
theorem minimalSeparationDim_le_of_isGeomRegularPartition {F : Set X} {T : Set (Set X)}
    (h : IsGeomRegularPartition F T) : minimalSeparationDim F ≤ separationDim F T :=
  csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _⟩ ⟨T, h, rfl⟩

/-- Any nontrivial GRP $\mathcal{T}$ of $F$ gives an upper bound on
`nontrivialMinimalSeparationDim F`. -/
theorem nontrivialMinimalSeparationDim_le_of_isGeomRegularPartition {F : Set X} {T : Set (Set X)}
    (hT : T.Nontrivial) (h : IsGeomRegularPartition F T) :
    nontrivialMinimalSeparationDim F ≤ separationDim F T :=
  csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _⟩ ⟨T, ⟨hT, h⟩, rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma sInf_separationDim_le_dimH {F : Set X} (P : Set (Set X) → Prop) (hdim : dimH F ≠ ⊤) :
    sInf ((separationDim F) '' {T : Set (Set X) | P T}) ≤ (dimH F).toReal := by
  by_cases hex : ∃ T : Set (Set X), P T
  · obtain ⟨T, hT⟩ := hex
    have hle : sInf ((separationDim F) '' {T : Set (Set X) | P T}) ≤ separationDim F T :=
      csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _⟩ ⟨T, hT, rfl⟩
    exact hle.trans (separationDim_le_dimH T hdim)
  · have hemp : (separationDim F) '' {T : Set (Set X) | P T} = ∅ := by
      ext d
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro T hT _; exact hex ⟨T, hT⟩
    rw [hemp, Real.sInf_empty]
    exact ENNReal.toReal_nonneg

/-- Whenever $\dim_{\mathrm{H}}(F) < \infty$, $d_{\mathrm{sep}}^{\min}(F) \le
(\dim_{\mathrm{H}}(F)).\mathrm{toReal}$. -/
theorem minimalSeparationDim_le_dimH {F : Set X} (hdim : dimH F ≠ ⊤) :
    minimalSeparationDim F ≤ (dimH F).toReal :=
  sInf_separationDim_le_dimH (IsGeomRegularPartition F) hdim

/-- Whenever $\dim_{\mathrm{H}}(F) < \infty$, the nontrivial minimal separation dimension is at
most $(\dim_{\mathrm{H}}(F)).\mathrm{toReal}$. -/
theorem nontrivialMinimalSeparationDim_le_dimH {F : Set X} (hdim : dimH F ≠ ⊤) :
    nontrivialMinimalSeparationDim F ≤ (dimH F).toReal :=
  sInf_separationDim_le_dimH (fun T ↦ T.Nontrivial ∧ IsGeomRegularPartition F T) hdim

/-- Upper bound $d_{\mathrm{sep}}^{\min}(F) \le d$ for a Hausdorff Ahlfors $d$-regular set $F$. -/
theorem IsHausdorffAhlforsRegular.minimalSeparationDim_le {d : ℝ} {F : Set X}
    (h : IsHausdorffAhlforsRegular d F) : minimalSeparationDim F ≤ d := by
  have hle := minimalSeparationDim_le_dimH h.dimH_ne_top; rwa [h.toReal_dimH_eq] at hle

/-- Nontrivial minimal separation dimension upper bound for a Hausdorff Ahlfors $d$-regular set. -/
theorem IsHausdorffAhlforsRegular.nontrivialMinimalSeparationDim_le {d : ℝ} {F : Set X}
    (h : IsHausdorffAhlforsRegular d F) : nontrivialMinimalSeparationDim F ≤ d := by
  have hle := nontrivialMinimalSeparationDim_le_dimH h.dimH_ne_top; rwa [h.toReal_dimH_eq] at hle

/-- Whenever a nontrivial GRP of $F$ exists, `minimalSeparationDim F ≤
nontrivialMinimalSeparationDim F`. -/
theorem minimalSeparationDim_le_nontrivialMinimalSeparationDim {F : Set X}
    (h : ∃ T : Set (Set X), T.Nontrivial ∧ IsGeomRegularPartition F T) :
    minimalSeparationDim F ≤ nontrivialMinimalSeparationDim F := by
  obtain ⟨T, hTn, hT⟩ := h
  exact csInf_le_csInf ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ separationDim_nonneg F _⟩
    ⟨separationDim F T, T, ⟨hTn, hT⟩, rfl⟩ (image_mono fun _ hS ↦ hS.2)

/-- The single-tile partition $\{F\}$ of a compact connected set $F$ is a GRP with separation
dimension $0$. -/
theorem isGeomRegularPartition_singleton {F : Set X} (hF : IsCompact F) (hFc : IsConnected F) :
    IsGeomRegularPartition F ({F} : Set (Set X)) := by
  have hsep_empty : separationSet F ({F} : Set (Set X)) = ∅ := by
    rw [separationSet_def, biUnion_singleton, relInterior_self, sdiff_self]
  have hdim0 : separationDim F ({F} : Set (Set X)) = 0 := by
    rw [separationDim_def, hsep_empty, dimH_empty, ENNReal.toReal_zero]
  refine ⟨1, Metric.diam F + 1, 1, ?_⟩
  rw [hdim0]
  refine ⟨⟨countable_singleton F, forall_eq.mpr ⟨hF, hFc⟩, sUnion_singleton F,
    pairwiseDisjoint_singleton _ _⟩, zero_lt_one, by linarith [Metric.diam_nonneg (s := F)], ?_,
    hsep_empty ▸ isHausdorffAhlforsRegular_empty, zero_lt_one, ?_⟩
  · intro t ht; rw [mem_singleton_iff.mp ht]
    obtain ⟨x, hx⟩ := hFc.nonempty
    exact ⟨x, hx, inter_subset_left, fun y hy ↦ ⟨hy, Metric.mem_ball.mpr
      ((Metric.dist_le_diam_of_mem hF.isBounded hy hx).trans_lt (lt_add_one _))⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    exact absurd ((mem_singleton_iff.mp ht₁).trans (mem_singleton_iff.mp ht₂).symm) hne

/-- For any compact connected set $F$, `minimalSeparationDim F = 0` via the singleton GRP
$\{F\}$. -/
theorem minimalSeparationDim_eq_zero_of_isConnected {F : Set X} (hF : IsCompact F)
    (hFc : IsConnected F) : minimalSeparationDim F = 0 := by
  refine le_antisymm ?_ (minimalSeparationDim_nonneg F)
  have hle := minimalSeparationDim_le_of_isGeomRegularPartition
    (isGeomRegularPartition_singleton hF hFc)
  have hsep_empty : separationSet F ({F} : Set (Set X)) = ∅ := by
    rw [separationSet_def, biUnion_singleton, relInterior_self, sdiff_self]
  rwa [separationDim_def, hsep_empty, dimH_empty, ENNReal.toReal_zero] at hle

end MinimalSeparationDim

end Papers.arxiv_2501_00892
