module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConeSectionVolume.Basic
public import PaperLib.Geometry.Convex.ConeSectionVolume.Wetterling

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stationary Hyperplanes and Minimum-Volume Cone Sections

Formalization in Lean with standard axioms of the optimization framework and stationarity
theorems for hyperplane cross-sections of salient solid proper convex cones.

Given a closed, salient, solid convex cone $K \subseteq E$ in a finite-dimensional real inner
product space $E$ with $\dim E \ge 2$ and a point $A \in E$, the cross-section minimization
problem seeks an affine hyperplane $H_b = \{x \in E \mid \langle b, x \rangle = 1\}$ through $A$
with $b \in K^{*,\circ}$ minimizing the $(n-1)$-dimensional Euclidean Hausdorff volume
$V_K(b) = \mathcal{H}^{n-1}(K \cap H_b)$.

## Main declarations

* `admissibleVectors`, `IsStationaryHyperplane`, `stationaryPointSet`, `infSectionVolume`:
  admissible dual normals, Lagrange stationarity for cross-section volume, the stationary point
  set $S$, and the infimal section volume $m_A$.
* `isStationaryHyperplane_iff_exists_hasGradientAt`,
  `eq_coneSectionVolume_mul_one_sub_finrank_of_gradient_eq_smul`,
  `isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid`: equivalence between Lagrange
  stationarity and the geometric centroid–projection equation
  $H_b - A = \dim E \cdot (c_K(b) - A)$, together with the explicit Lagrange multiplier
  $\lambda = V_K(b)(1 - \dim E)$.
* `stationaryPoint_eq_of_isStationaryHyperplane`,
  `existsUnique_stationaryPoint_of_mem_strictDualCone`: every admissible hyperplane $H_b$ is
  stationary for a unique point $A \in H_b$.
* `exists_isMinOn_coneSectionVolume_admissible`, `isStationaryHyperplane_of_isMinOn_admissible`,
  `interior_subset_stationaryPointSet`, `stationaryPointSet_subset_compl_neg`:
  existence of global minimizers for $A \in \mathrm{int}(K)$, first-order necessity, and the
  inclusion $\mathrm{int}(K) \subseteq S \subseteq (-K)^c$.
* `nonempty_admissibleVectors_of_notMem_neg`, `nonempty_admissibleVectors_iff_notMem_neg`,
  `infSectionVolume_eq_zero_of_notMem_union_neg`,
  `not_exists_isMinOn_coneSectionVolume_of_notMem_union_neg`:
  characterization of admissibility via $A \notin -K$, vanishing of $m_A$ when
  $A \notin K \cup (-K)$, and nonexistence of minimizers outside $K \cup (-K)$.
* Concrete non-vacuity and exterior witnesses on `ProperCone.nonnegOrthant (Fin 2)`.

## Source correspondence

Formalizes Section 1 and the general-cone remarks of Section 2 of:
* Oleg Mushkarov and Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_19381

open MeasureTheory Measure Metric Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Admissible vectors, stationary hyperplanes, and infimal volume -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The set of **admissible normal vectors** $b \in K^{*,\circ}$ whose affine hyperplane
$H_b = \{x \in E \mid \langle b, x \rangle = 1\}$ passes through `A`. -/
def admissibleVectors (K : ProperCone ℝ E) (A : E) : Set E :=
  {b : E | b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b}

/-- Definitional unfolding of `admissibleVectors`. -/
lemma admissibleVectors_def (K : ProperCone ℝ E) (A : E) :
    admissibleVectors K A = {b : E | b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b} :=
  rfl

/-- Membership characterization for `admissibleVectors`. -/
@[simp, grind =]
lemma mem_admissibleVectors {K : ProperCone ℝ E} {A b : E} :
    b ∈ admissibleVectors K A ↔ b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b :=
  Iff.rfl

/-- `admissibleVectors K A` equals `K.strictDualCone ∩ Convex.coneHyperplane A`. -/
theorem admissibleVectors_eq_inter (K : ProperCone ℝ E) (A : E) :
    admissibleVectors K A = K.strictDualCone ∩ Convex.coneHyperplane A := by
  ext b
  simp only [mem_admissibleVectors, Set.mem_inter_iff, Convex.mem_coneHyperplane,
    real_inner_comm]

/-- `admissibleVectors K A` is convex. -/
theorem convex_admissibleVectors (K : ProperCone ℝ E) (A : E) :
    Convex ℝ (admissibleVectors K A) := by
  rw [admissibleVectors_eq_inter]
  exact K.convex_strictDualCone.inter (Convex.convex_coneHyperplane A)

/-- If `A ∈ -(K : Set E)`, there are no admissible hyperplanes through `A`. -/
theorem admissibleVectors_eq_empty_of_mem_neg {K : ProperCone ℝ E} {A : E}
    (hA : A ∈ -(K : Set E)) : admissibleVectors K A = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hb, hhyp⟩
  have hnonneg : 0 ≤ ⟪b, -A⟫ := K.inner_nonneg_of_mem_strictDualCone hb (Set.mem_neg.mp hA)
  rw [inner_neg_right, Convex.mem_coneHyperplane.mp hhyp] at hnonneg
  linarith

end Definitions

section MeasurableDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Predicate asserting that $H_b = \{x \mid \langle b, x \rangle = 1\}$ is a **stationary
hyperplane** for `A` with respect to the cross-section volume of `K`: `b ∈ K.strictDualCone`,
`A ∈ Convex.coneHyperplane b`, and the Wetterling gradient `Convex.coneSectionVolumeGradient K b`
is a real scalar multiple of `A`. -/
def IsStationaryHyperplane (K : ProperCone ℝ E) (A b : E) : Prop :=
  b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b ∧
    ∃ l : ℝ, Convex.coneSectionVolumeGradient K b = l • A

/-- Definitional unfolding of `IsStationaryHyperplane`. -/
lemma isStationaryHyperplane_def (K : ProperCone ℝ E) (A b : E) :
    IsStationaryHyperplane K A b =
      (b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b ∧
        ∃ l : ℝ, Convex.coneSectionVolumeGradient K b = l • A) :=
  rfl

/-- Expanded equivalence for `IsStationaryHyperplane`. -/
lemma isStationaryHyperplane_iff {K : ProperCone ℝ E} {A b : E} :
    IsStationaryHyperplane K A b ↔
      b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b ∧
        ∃ l : ℝ, Convex.coneSectionVolumeGradient K b = l • A :=
  Iff.rfl

/-- If `IsStationaryHyperplane K A b`, then `b ∈ admissibleVectors K A`. -/
lemma IsStationaryHyperplane.mem_admissibleVectors {K : ProperCone ℝ E} {A b : E}
    (h : IsStationaryHyperplane K A b) : b ∈ admissibleVectors K A :=
  ⟨h.1, h.2.1⟩

/-- The **stationary point set** $S$ of `K`: all points `A : E` admitting at least one stationary
hyperplane. -/
def stationaryPointSet (K : ProperCone ℝ E) : Set E :=
  {A : E | ∃ b : E, IsStationaryHyperplane K A b}

/-- Definitional unfolding of `stationaryPointSet`. -/
lemma stationaryPointSet_def (K : ProperCone ℝ E) :
    stationaryPointSet K = {A : E | ∃ b : E, IsStationaryHyperplane K A b} :=
  rfl

/-- Membership characterization for `stationaryPointSet`. -/
@[simp, grind =]
lemma mem_stationaryPointSet {K : ProperCone ℝ E} {A : E} :
    A ∈ stationaryPointSet K ↔ ∃ b : E, IsStationaryHyperplane K A b :=
  Iff.rfl

/-- The **infimal cross-section volume** $m_A$ over all admissible hyperplanes through `A`. -/
noncomputable def infSectionVolume (K : ProperCone ℝ E) (A : E) : ℝ :=
  sInf (Convex.coneSectionVolume K '' admissibleVectors K A)

/-- Definitional unfolding of `infSectionVolume`. -/
lemma infSectionVolume_def (K : ProperCone ℝ E) (A : E) :
    infSectionVolume K A = sInf (Convex.coneSectionVolume K '' admissibleVectors K A) :=
  rfl

/-- The set of admissible cross-section volumes through `A` is bounded below by `0`. -/
lemma bddBelow_coneSectionVolume_admissibleVectors (K : ProperCone ℝ E) (A : E) :
    BddBelow (Convex.coneSectionVolume K '' admissibleVectors K A) :=
  ⟨0, by rintro _ ⟨b, _, rfl⟩; exact Convex.coneSectionVolume_nonneg K b⟩

/-- `infSectionVolume K A` is always nonnegative. -/
theorem infSectionVolume_nonneg (K : ProperCone ℝ E) (A : E) :
    0 ≤ infSectionVolume K A :=
  Real.sInf_nonneg fun _ ⟨b, _, hb⟩ ↦ hb ▸ Convex.coneSectionVolume_nonneg K b

/-- Upper bound on `infSectionVolume K A` from any admissible vector `b`. -/
theorem infSectionVolume_le_of_mem {K : ProperCone ℝ E} {A b : E}
    (hb : b ∈ admissibleVectors K A) :
    infSectionVolume K A ≤ Convex.coneSectionVolume K b :=
  csInf_le (bddBelow_coneSectionVolume_admissibleVectors K A) ⟨b, hb, rfl⟩

/-- Lower bound on `infSectionVolume K A` when `admissibleVectors K A` is nonempty. -/
theorem le_infSectionVolume_of_forall {K : ProperCone ℝ E} {A : E} {m : ℝ}
    (hne : (admissibleVectors K A).Nonempty)
    (hm : ∀ b ∈ admissibleVectors K A, m ≤ Convex.coneSectionVolume K b) :
    m ≤ infSectionVolume K A := by
  obtain ⟨b, hb⟩ := hne
  refine le_csInf ⟨Convex.coneSectionVolume K b, Set.mem_image_of_mem _ hb⟩ ?_
  rintro _ ⟨b', hb', rfl⟩
  exact hm b' hb'

/-- No point in `-K` admits a stationary hyperplane: `stationaryPointSet K ⊆ (-(K : Set E))ᶜ`. -/
theorem stationaryPointSet_subset_compl_neg (K : ProperCone ℝ E) :
    stationaryPointSet K ⊆ (-(K : Set E))ᶜ := by
  intro A ⟨b, hb⟩ hneg
  have hempty : admissibleVectors K A = ∅ := admissibleVectors_eq_empty_of_mem_neg hneg
  have hmem : b ∈ (∅ : Set E) := hempty ▸ hb.mem_admissibleVectors
  exact hmem

end MeasurableDefinitions

/-! ### Lagrange stationarity and geometric characterization -/

section StationarityCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Equivalence between `IsStationaryHyperplane K A b` and direct Lagrange multiplier
stationarity via `HasGradientAt (Convex.coneSectionVolume K)`. -/
theorem isStationaryHyperplane_iff_exists_hasGradientAt [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {A b : E} :
    IsStationaryHyperplane K A b ↔
      b ∈ K.strictDualCone ∧ A ∈ Convex.coneHyperplane b ∧
        ∃ l : ℝ, HasGradientAt (Convex.coneSectionVolume K) (l • A) b := by
  refine ⟨fun ⟨hb, hA, l, hl⟩ ↦ ⟨hb, hA, l, hl ▸ Convex.hasGradientAt_coneSectionVolume hint hb⟩,
    fun ⟨hb, hA, l, hgrad⟩ ↦ ⟨hb, hA, l, ?_⟩⟩
  have hgrad0 := Convex.hasGradientAt_coneSectionVolume hint hb
  have hfd : InnerProductSpace.toDual ℝ E (Convex.coneSectionVolumeGradient K b) =
      InnerProductSpace.toDual ℝ E (l • A) :=
    hgrad0.hasFDerivAt.unique hgrad.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ E).injective hfd

/-- Exact value of the Lagrange multiplier in `IsStationaryHyperplane K A b`: whenever
`Convex.coneSectionVolumeGradient K b = l • A` with `b ∈ K.strictDualCone` and
`A ∈ Convex.coneHyperplane b`, one has
$l = V_K(b)(1 - \dim E)$. -/
theorem eq_coneSectionVolume_mul_one_sub_finrank_of_gradient_eq_smul [Nontrivial E]
    {K : ProperCone ℝ E} (hint : (interior (K : Set E)).Nonempty) {A b : E}
    (hb : b ∈ K.strictDualCone) (hA : A ∈ Convex.coneHyperplane b) {l : ℝ}
    (hl : Convex.coneSectionVolumeGradient K b = l • A) :
    l = Convex.coneSectionVolume K b * (1 - (Module.finrank ℝ E : ℝ)) := by
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  have hinner := congrArg (fun x : E ↦ ⟪b, x⟫) hl
  rw [Convex.coneSectionVolumeGradient_def, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, Convex.orthProjOriginHyperplane_mem_coneHyperplane hb0,
    Convex.coneSectionCentroid_mem_coneHyperplane hint hb, real_inner_smul_right,
    Convex.mem_coneHyperplane.mp hA, mul_one, mul_one] at hinner
  exact hinner.symm

/-- **Geometric characterization of stationary hyperplanes**: for `b ∈ K.strictDualCone` and
`A ∈ Convex.coneHyperplane b`, `H_b` is stationary for `A` if and only if
$H - A = \dim E \cdot (c_K(b) - A)$, where $H$ is the orthogonal projection of $0$ onto $H_b$. -/
theorem isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid [Nontrivial E]
    {K : ProperCone ℝ E} (hint : (interior (K : Set E)).Nonempty) {A b : E}
    (hb : b ∈ K.strictDualCone) (hA : A ∈ Convex.coneHyperplane b) :
    IsStationaryHyperplane K A b ↔
      Convex.orthProjOriginHyperplane b - A =
        (Module.finrank ℝ E : ℝ) • (Convex.coneSectionCentroid K b - A) := by
  have hV_pos : 0 < Convex.coneSectionVolume K b := Convex.coneSectionVolume_pos hint hb
  let n : ℝ := Module.finrank ℝ E
  let H : E := Convex.orthProjOriginHyperplane b
  let G : E := Convex.coneSectionCentroid K b
  refine ⟨fun ⟨_, _, l, hl⟩ ↦ ?_, fun heq ↦ ⟨hb, hA, ?_⟩⟩
  · have hl_val : l = Convex.coneSectionVolume K b * (1 - n) :=
      eq_coneSectionVolume_mul_one_sub_finrank_of_gradient_eq_smul hint hb hA hl
    have hgrad : Convex.coneSectionVolume K b • (H - n • G) =
        Convex.coneSectionVolume K b • ((1 - n) • A) := by
      rw [← Convex.coneSectionVolumeGradient_def, hl, hl_val, mul_smul]
    have hsub : H - n • G = (1 - n) • A :=
      smul_right_injective E hV_pos.ne' hgrad
    have h1 : H - A = (H - n • G) + n • G - A := by abel
    rw [h1, hsub]
    change (1 - n) • A + n • G - A = n • (G - A)
    module
  · refine ⟨Convex.coneSectionVolume K b * (1 - n), ?_⟩
    have hsub : H - n • G = (1 - n) • A := by
      have h1 : H - n • G = (H - A) + A - n • G := by abel
      rw [h1, heq]
      change n • (G - A) + A - n • G = (1 - n) • A
      module
    rw [Convex.coneSectionVolumeGradient_def]
    change Convex.coneSectionVolume K b • (H - n • G) =
      (Convex.coneSectionVolume K b * (1 - n)) • A
    rw [hsub, mul_smul]

/-- Explicit formula for the unique stationary point on a given admissible hyperplane `H_b` when
`2 ≤ Module.finrank ℝ E`. -/
theorem stationaryPoint_eq_of_isStationaryHyperplane {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hint : (interior (K : Set E)).Nonempty) {A b : E}
    (hstat : IsStationaryHyperplane K A b) :
    A = ((Module.finrank ℝ E : ℝ) - 1)⁻¹ •
      ((Module.finrank ℝ E : ℝ) • Convex.coneSectionCentroid K b -
        Convex.orthProjOriginHyperplane b) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have heq := (isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid hint hstat.1 hstat.2.1).mp
    hstat
  let n : ℝ := Module.finrank ℝ E
  have hn1 : n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    change n - 1 ≠ 0
    linarith
  have hmul :
      (n - 1) • A = n • Convex.coneSectionCentroid K b - Convex.orthProjOriginHyperplane b := by
    have h1 : (n - 1) • A =
        (n • Convex.coneSectionCentroid K b - Convex.orthProjOriginHyperplane b) -
          (n • (Convex.coneSectionCentroid K b - A) -
            (Convex.orthProjOriginHyperplane b - A)) := by
      module
    have h2 : n • (Convex.coneSectionCentroid K b - A) - (Convex.orthProjOriginHyperplane b - A) =
        0 := by
      rw [heq, sub_self]
    rw [h2, sub_zero] at h1
    exact h1
  rw [← hmul, smul_smul, inv_mul_cancel₀ hn1, one_smul]

/-- Every admissible hyperplane `H_b` (`b ∈ K.strictDualCone`) is stationary for a unique point
`A ∈ Convex.coneHyperplane b` whenever `2 ≤ Module.finrank ℝ E`. -/
theorem existsUnique_stationaryPoint_of_mem_strictDualCone {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hint : (interior (K : Set E)).Nonempty) {b : E}
    (hb : b ∈ K.strictDualCone) :
    ∃! A : E, A ∈ Convex.coneHyperplane b ∧ IsStationaryHyperplane K A b := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hb0 : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  let n : ℝ := Module.finrank ℝ E
  have hn1 : n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    change n - 1 ≠ 0
    linarith
  let H : E := Convex.orthProjOriginHyperplane b
  let G : E := Convex.coneSectionCentroid K b
  let A₀ : E := (n - 1)⁻¹ • (n • G - H)
  have hA₀_hyp : A₀ ∈ Convex.coneHyperplane b := by
    rw [Convex.mem_coneHyperplane]
    have hG : ⟪b, G⟫ = 1 :=
      Convex.mem_coneHyperplane.mp (Convex.coneSectionCentroid_mem_coneHyperplane hint hb)
    have hH : ⟪b, H⟫ = 1 :=
      Convex.mem_coneHyperplane.mp (Convex.orthProjOriginHyperplane_mem_coneHyperplane hb0)
    simp only [A₀, real_inner_smul_right, inner_sub_right, hG, hH, mul_one]
    exact inv_mul_cancel₀ hn1
  have hA₀_stat : IsStationaryHyperplane K A₀ b := by
    rw [isStationaryHyperplane_iff_orthProj_vsub_eq_nsmul_centroid hint hb hA₀_hyp]
    have hnm1 : (n - 1) • A₀ = n • G - H := by
      simp only [A₀, smul_smul, mul_inv_cancel₀ hn1, one_smul]
    have h1 : H - A₀ - n • (G - A₀) = (n - 1) • A₀ - (n • G - H) := by module
    rw [hnm1, sub_self] at h1
    exact sub_eq_zero.mp h1
  refine ⟨A₀, ⟨hA₀_hyp, hA₀_stat⟩, fun A ⟨_, hstat⟩ ↦ ?_⟩
  exact stationaryPoint_eq_of_isStationaryHyperplane hn hint hstat

end StationarityCharacterization

/-! ### Existence of minimizers on `interior K`, first-order necessity, and `int K ⊆ S` -/

section MinimizationAndInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Boundary blow-up of truncated cone volume near `b_inf ∈ K^* \ K⁺` within any closed ball
`Metric.closedBall 0 R` (`R > 0`). -/
private lemma exists_ball_lt_volume_coneTruncated_of_notMem_strictDualCone_ball [Nontrivial E]
    {K : ProperCone ℝ E} (hint : (interior (K : Set E)).Nonempty) {R : ℝ} (hR : 0 < R)
    {b₁ b_inf : E} (hb₁_dual : b₁ ∈ K.strictDualCone)
    (hb_inf_dual : b_inf ∈ ProperCone.innerDual (K : Set E))
    (hb_inf_not : b_inf ∉ K.strictDualCone) (M : ℝ) :
    ∃ ε > 0, ∀ b ∈ Metric.closedBall (0 : E) R ∩ K.strictDualCone,
      ‖b - b_inf‖ < ε → M < volume.real (Convex.coneTruncated K b) := by
  rw [ProperCone.mem_strictDualCone_iff_forall_pos] at hb_inf_not
  push Not at hb_inf_not
  obtain ⟨x_inf, hx_inf_K, hx_inf_ne, hx_inf_nonpos⟩ := hb_inf_not
  have hx_inf_zero : ⟪b_inf, x_inf⟫ = 0 :=
    le_antisymm hx_inf_nonpos ((ProperCone.mem_innerDual.mp hb_inf_dual) hx_inf_K |>.trans_eq
      (real_inner_comm _ _))
  have hb₁x_pos : 0 < ⟪b₁, x_inf⟫ := K.inner_mem_strictDualCone_pos hb₁_dual hx_inf_K hx_inf_ne
  let x₀ : E := (⟪b₁, x_inf⟫)⁻¹ • x_inf
  have hx₀_sec : x₀ ∈ Convex.properConeSection K b₁ :=
    ⟨K.smul_mem hx_inf_K (inv_nonneg.mpr hb₁x_pos.le),
    by rw [Convex.mem_coneHyperplane, real_inner_smul_right, inv_mul_cancel₀ hb₁x_pos.ne']⟩
  have hx₀_orth : ⟪b_inf, x₀⟫ = 0 := by rw [real_inner_smul_right, hx_inf_zero, mul_zero]
  let p₁ : E := Convex.orthProjOriginHyperplane b₁
  have hb₁_ne : b₁ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₁_dual
  have hr₁ : 0 < ‖b₁‖ := norm_pos_iff.mpr hb₁_ne
  have hp₁ : p₁ ∈ Convex.coneHyperplane b₁ :=
    Convex.orthProjOriginHyperplane_mem_coneHyperplane hb₁_ne
  let y₁ : E := Convex.coneSectionCentroid K b₁
  have hy₁ := Convex.coneSectionCentroid_mem_interior_section hint hb₁_dual
  let w_inf : (ℝ ∙ b₁)ᗮ := ⟨x₀ - p₁, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx₀_sec.2, hp₁,
      sub_self]⟩
  let w₁ : (ℝ ∙ b₁)ᗮ := ⟨y₁ - p₁, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy₁.2.2, hp₁,
      sub_self]⟩
  let S₁ : Set (ℝ ∙ b₁)ᗮ := {w : (ℝ ∙ b₁)ᗮ | (w : E) + p₁ ∈ K}
  have hw₁_int : w₁ ∈ interior S₁ := by
    let f : (ℝ ∙ b₁)ᗮ → E := fun w ↦ (w : E) + p₁
    have hf_cont : Continuous f := continuous_subtype_val.add continuous_const
    have hsub : f ⁻¹' interior (K : Set E) ⊆ S₁ := fun w hw ↦ interior_subset (s := (K : Set E)) hw
    exact interior_maximal hsub (isOpen_interior.preimage hf_cont) (by simpa [f, w₁] using hy₁.2.1)
  obtain ⟨ρ, hρ, hball_S₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₁_int)
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  let C₀ : ℝ := ‖x₀‖ + (R + 1) * ‖y₁‖ + (R + 1) * ρ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hVball_pos : 0 < (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hρ⟩).ne'
      isBounded_ball.measure_lt_top.ne
  let K₀ : ℝ := ((n : ℝ) * ‖b₁‖ * C₀ ^ n)⁻¹ *
    (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ)
  have hK₀_pos : 0 < K₀ := by positivity
  let ε : ℝ := min 1 (K₀ / (2 * (|M| + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε_pos, fun b hb hdist ↦ ?_⟩
  have hb_norm : ‖b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hb.1
  let c : (ℝ ∙ b₁)ᗮ := (1 - ε) • w_inf + ε • w₁
  let B₁ : Set (ℝ ∙ b₁)ᗮ := Metric.ball c (ε * ρ)
  have hB₁_sub : B₁ ⊆ S₁ := by
    intro w hw
    have hz_norm : ‖w - c‖ < ε * ρ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hw
    let w' : (ℝ ∙ b₁)ᗮ := w₁ + ε⁻¹ • (w - c)
    have hw'_mem : w' ∈ Metric.ball w₁ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w', add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      exact (inv_mul_lt_iff₀ hε_pos).mpr hz_norm
    have hw_eq : w = (1 - ε) • w_inf + ε • w' := by
      dsimp [w', c]
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      abel
    have hw'_S₁ : w' ∈ S₁ := hball_S₁ hw'_mem
    have hw_inf_S₁ : w_inf ∈ S₁ := by simpa [S₁, w_inf] using hx₀_sec.1
    change (w : E) + p₁ ∈ K
    have hvec : (w : E) + p₁ = (1 - ε) • ((w_inf : E) + p₁) + ε • ((w' : E) + p₁) := by
      rw [hw_eq]
      simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
      rw [add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
    rw [hvec]
    exact K.convex hw_inf_S₁ hw'_S₁ (sub_nonneg.mpr hε_le_one) hε_pos.le (by ring)
  have hB₁_bound : ∀ w ∈ B₁, ⟪b, (w : E) + p₁⟫ ≤ C₀ * ε := by
    intro w hw
    have hz_norm : ‖w - c‖ < ε * ρ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hw
    let z : E := ((w - c : (ℝ ∙ b₁)ᗮ) : E)
    have hz_E : ‖z‖ ≤ ε * ρ := hz_norm.le
    have hwp : (w : E) + p₁ = (1 - ε) • x₀ + ε • y₁ + z := by
      have hcw : (w : E) = (c : E) + z := by simp [z]
      rw [hcw]
      simp only [c, Submodule.coe_add, SetLike.val_smul, w_inf, w₁, smul_sub]
      module
    rw [hwp, inner_add_right, inner_add_right, real_inner_smul_right b x₀ (1 - ε),
      real_inner_smul_right b y₁ ε]
    have h1 : ⟪b, x₀⟫ = ⟪b - b_inf, x₀⟫ := by rw [inner_sub_left, hx₀_orth, sub_zero]
    have h1_le : (1 - ε) * ⟪b, x₀⟫ ≤ ε * ‖x₀‖ := by
      rw [h1]
      have hle1 : ⟪b - b_inf, x₀⟫ ≤ ‖b - b_inf‖ * ‖x₀‖ := real_inner_le_norm _ _
      have hle2 : ‖b - b_inf‖ * ‖x₀‖ ≤ ε * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
      calc (1 - ε) * ⟪b - b_inf, x₀⟫
          ≤ (1 - ε) * (ε * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) (sub_nonneg.mpr hε_le_one)
        _ ≤ 1 * (ε * ‖x₀‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε * ‖x₀‖ := one_mul _
    have h2_le : ε * ⟪b, y₁⟫ ≤ ε * ((R + 1) * ‖y₁‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      have hby := real_inner_le_norm b y₁
      nlinarith [norm_nonneg y₁, hb_norm]
    have h3_le : ⟪b, z⟫ ≤ (R + 1) * (ε * ρ) := by
      have hbz := real_inner_le_norm b z
      calc ⟪b, z⟫ ≤ ‖b‖ * ‖z‖ := hbz
        _ ≤ (R + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (R + 1) * (ε * ρ) := mul_le_mul_of_nonneg_left hz_E (by positivity)
    calc (1 - ε) * ⟪b, x₀⟫ + ε * ⟪b, y₁⟫ + ⟪b, z⟫
        ≤ ε * ‖x₀‖ + ε * ((R + 1) * ‖y₁‖) + (R + 1) * (ε * ρ) :=
          add_le_add (add_le_add h1_le h2_le) h3_le
      _ ≤ C₀ * ε := by dsimp [C₀]; nlinarith
  let f : (ℝ ∙ b₁)ᗮ → E := fun w ↦ (w : E) + p₁
  have hf_iso : Isometry f := (isometry_add_right p₁).comp isometry_subtype_coe
  let k₁ : Set E := Convex.properConeSection K b₁
  let μy : Measure E := (μHE[n - 1] : Measure E).restrict k₁
  have hμy_fin : IsFiniteMeasure μy :=
    ⟨by simpa [μy, k₁, Measure.restrict_apply_univ] using
      Convex.measure_coneSection_lt_top hint hb₁_dual⟩
  rw [Convex.volume_coneTruncated_eq_integral_coneSection hint hb₁_dual hb.2]
  let fB : Set E := f '' B₁
  have hfB_sub : fB ⊆ k₁ := by
    rintro y ⟨w, hw, rfl⟩
    refine ⟨hB₁_sub hw, ?_⟩
    rw [Convex.mem_coneHyperplane, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, zero_add, hp₁]
  have hfB_meas : MeasurableSet fB := by
    have heq : fB = Convex.coneHyperplane b₁ ∩ Metric.ball (f c) (ε * ρ) := by
      ext y
      refine ⟨?_, fun ⟨hyH, hyB⟩ ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Convex.mem_coneHyperplane, inner_add_right,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, zero_add, hp₁]
        · simpa [hf_iso.dist_eq] using Metric.mem_ball.mp hw
      · have hw_orth : y - p₁ ∈ (ℝ ∙ b₁)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hyH, hp₁,
            sub_self]
        refine ⟨⟨y - p₁, hw_orth⟩, ?_, by simp [f]⟩
        rw [Metric.mem_ball, ← hf_iso.dist_eq]
        simpa [f] using hyB
    rw [heq]
    exact (Convex.isClosed_coneHyperplane b₁).measurableSet.inter isOpen_ball.measurableSet
  have hintegrand_int : Integrable (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) μy := by
    have hcont : ContinuousOn (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) k₁ := by
      refine ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ pow_ne_zero n (K.inner_mem_strictDualCone_pos hb.2 hy.1
          (fun h0 ↦ by have := hy.2; simp [h0] at this)).ne'
    obtain ⟨Bnd, hBnd⟩ := (Convex.isCompact_coneSection hb₁_dual).bddAbove_image hcont.norm
    refine Integrable.of_bound
      (hcont.aestronglyMeasurable (Convex.isClosed_coneSection K b₁).measurableSet) Bnd ?_
    filter_upwards [ae_restrict_mem (Convex.isClosed_coneSection K b₁).measurableSet] with y hy
    exact hBnd (Set.mem_image_of_mem _ hy)
  have hind_low : fB.indicator (fun _ ↦ ((C₀ * ε) ^ n)⁻¹) ≤ᵐ[μy]
      (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) := by
    filter_upwards [ae_restrict_mem (Convex.isClosed_coneSection K b₁).measurableSet] with y hy
    by_cases hyf : y ∈ fB
    · rw [Set.indicator_of_mem hyf]
      rcases hyf with ⟨w, hw, rfl⟩
      have hy0 : f w ≠ 0 := by
        intro h0
        have hmem := (hfB_sub ⟨w, hw, rfl⟩).2
        simp [Convex.mem_coneHyperplane, h0] at hmem
      have hby_pos : 0 < ⟪b, f w⟫ := K.inner_mem_strictDualCone_pos hb.2 (hB₁_sub hw) hy0
      exact inv_anti₀ (pow_pos hby_pos n) (pow_le_pow_left₀ hby_pos.le (hB₁_bound w hw) n)
    · rw [Set.indicator_of_notMem hyf]
      have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
      have hby_pos : 0 < ⟪b, y⟫ := K.inner_mem_strictDualCone_pos hb.2 hy.1 hy0
      positivity
  have hvol_fB : μy.real fB = ε ^ (n - 1) *
      (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
    have hrank : Module.finrank ℝ (ℝ ∙ b₁)ᗮ = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b₁)
      rw [finrank_span_singleton hb₁_ne] at hadd
      omega
    have hfB_eq : μy fB = (volume : Measure (ℝ ∙ b₁)ᗮ) B₁ := by
      dsimp only [μy]
      rw [Measure.restrict_apply hfB_meas, Set.inter_eq_left.mpr hfB_sub,
        ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (ℝ ∙ b₁)ᗮ), hrank]
      exact hf_iso.euclideanHausdorffMeasure_image B₁
    have hball_scale : (volume : Measure (ℝ ∙ b₁)ᗮ) B₁ =
        ENNReal.ofReal (ε ^ (n - 1)) *
          (volume : Measure (ℝ ∙ b₁)ᗮ) (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
      have hB₁_img : B₁ = (fun x : (ℝ ∙ b₁)ᗮ ↦ c + x) ''
          ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
        ext w
        simp only [B₁, Metric.mem_ball, dist_eq_norm, Set.mem_image, Set.mem_smul_set]
        refine ⟨fun hw ↦ ⟨w - c, ⟨ε⁻¹ • (w - c), ?_, ?_⟩, add_sub_cancel c w⟩, ?_⟩
        · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
          exact (inv_mul_lt_iff₀ hε_pos).mpr hw
        · rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
        · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
          simpa [norm_smul, Real.norm_of_nonneg hε_pos.le] using
            mul_lt_mul_of_pos_left hy hε_pos
      have hadd_eq : (fun x : (ℝ ∙ b₁)ᗮ ↦ c + x) ''
          ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) =
          (fun x : (ℝ ∙ b₁)ᗮ ↦ -c + x) ⁻¹'
            ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
        ext x
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy,
          fun hx ↦ ⟨-c + x, hx, by simp⟩⟩
      rw [hB₁_img, hadd_eq, measure_preimage_add,
        MeasureTheory.Measure.addHaar_smul_of_nonneg _ hε_pos.le, hrank]
    rw [Measure.real, hfB_eq, hball_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hε_pos.le _)]
    rfl
  have hlow_int : μy.real fB * ((C₀ * ε) ^ n)⁻¹ ≤ ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] := by
    have hmono := integral_mono_ae ((integrable_const _).indicator hfB_meas) hintegrand_int
      hind_low
    rw [integral_indicator hfB_meas, setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  have hlow_W : K₀ * ε⁻¹ ≤ ((n : ℝ) * ‖b₁‖)⁻¹ * ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] := by
    have h1 : ((n : ℝ) * ‖b₁‖)⁻¹ * (μy.real fB * ((C₀ * ε) ^ n)⁻¹) ≤
        ((n : ℝ) * ‖b₁‖)⁻¹ * ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] :=
      mul_le_mul_of_nonneg_left hlow_int (by positivity)
    refine le_trans ?_ h1
    rw [hvol_fB]
    have hpow_split : ε ^ n = ε ^ (n - 1) * ε := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
    have h_eq : ((n : ℝ) * ‖b₁‖)⁻¹ *
        (ε ^ (n - 1) * (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball 0 ρ) *
          ((C₀ * ε) ^ n)⁻¹) = K₀ * ε⁻¹ := by
      rw [mul_pow, hpow_split, mul_inv, mul_inv]
      dsimp [K₀]
      field_simp [hε_pos.ne', (pow_ne_zero (n - 1) hε_pos.ne'), hC₀_pos.ne',
        (Nat.cast_pos.mpr hn_pos).ne', hr₁.ne']
    exact h_eq.ge
  have hlt_M : M < K₀ * ε⁻¹ := by
    have hε_le : ε ≤ K₀ / (2 * (|M| + 1)) := min_le_right _ _
    have h_inv : 2 * (|M| + 1) / K₀ ≤ ε⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ hε_pos hε_le
    have hmul := mul_le_mul_of_nonneg_left h_inv hK₀_pos.le
    have hcalc : K₀ * (2 * (|M| + 1) / K₀) = 2 * (|M| + 1) := by field_simp [hK₀_pos.ne']
    rw [hcalc] at hmul
    linarith [le_abs_self M, abs_nonneg M, hmul]
  exact hlt_M.trans_le hlow_W

/-- For `A ∈ interior (K : Set E)` with `K` salient and solid and `2 ≤ Module.finrank ℝ E`, the
admissible vector set `admissibleVectors K A` is nonempty and `Convex.coneSectionVolume K`
attains a global minimum on `admissibleVectors K A`. -/
theorem exists_isMinOn_coneSectionVolume_admissible {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E} (hA : A ∈ interior (K : Set E)) :
    (admissibleVectors K A).Nonempty ∧
      ∃ b₀ ∈ admissibleVectors K A,
        IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hsharp := K.isSharpConvexCone_interior hsal hint
  have hA_K : A ∈ K := interior_subset hA
  have hA_ne : A ≠ 0 := hsharp.ne_zero hA
  have hA_norm : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  obtain ⟨b_init, hb_init⟩ := (K.nonempty_strictDualCone_iff).mpr hsal
  have hbA_pos : 0 < ⟪b_init, A⟫ := K.inner_mem_strictDualCone_pos hb_init hA_K hA_ne
  let b₁ : E := (⟪b_init, A⟫)⁻¹ • b_init
  have hb₁ : b₁ ∈ admissibleVectors K A := by
    refine ⟨K.smul_mem_strictDualCone hb_init (inv_pos.mpr hbA_pos), ?_⟩
    rw [Convex.mem_coneHyperplane, real_inner_smul_left, inv_mul_cancel₀ hbA_pos.ne']
  obtain ⟨δ, hδ, hδ_bound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (ProperCone.mem_interior_iff_forall_innerDual_pos.mp hA)
  have hadm_ball : admissibleVectors K A ⊆ Metric.closedBall (0 : E) δ⁻¹ := by
    intro b hb
    have hle : δ * ‖b‖ ≤ 1 := by
      have := hδ_bound b (K.strictDualCone_subset_innerDual hb.1)
      rwa [real_inner_comm, Convex.mem_coneHyperplane.mp hb.2] at this
    rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hδ]
    linarith
  have hadm_norm_lb : ∀ b ∈ admissibleVectors K A, ‖A‖⁻¹ ≤ ‖b‖ := by
    intro b hb
    have hcs : 1 ≤ ‖b‖ * ‖A‖ :=
      (Convex.mem_coneHyperplane.mp hb.2).symm.trans_le (real_inner_le_norm b A)
    exact (inv_le_iff_one_le_mul₀ hA_norm).mpr hcs
  let M : ℝ := Convex.coneSectionVolume K b₁ + 1
  let C : Set E := admissibleVectors K A ∩ {b : E | Convex.coneSectionVolume K b ≤ M}
  have hC_nonempty : C.Nonempty := ⟨b₁, hb₁, by dsimp [M]; linarith⟩
  have hC_closed : IsClosed C := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro b_inf hb_cl
    have hcl_sub : closure C ⊆
        (ProperCone.innerDual (K : Set E) : Set E) ∩
          Convex.coneHyperplane A ∩ Metric.closedBall (0 : E) δ⁻¹ := by
      refine closure_minimal ?_
        (((ProperCone.innerDual (K : Set E)).isClosed.inter
          (Convex.isClosed_coneHyperplane A)).inter isClosed_closedBall)
      intro b hb
      refine ⟨⟨K.strictDualCone_subset_innerDual hb.1.1, ?_⟩, hadm_ball hb.1⟩
      rw [Convex.mem_coneHyperplane, real_inner_comm]
      exact Convex.mem_coneHyperplane.mp hb.1.2
    have hb_inf_mem := hcl_sub hb_cl
    have hb_inf_dual : b_inf ∈ K.strictDualCone := by
      by_contra hnot
      let nℝ : ℝ := Module.finrank ℝ E
      have hnℝ : 0 < nℝ := Nat.cast_pos.mpr Module.finrank_pos
      let M_W : ℝ := M / (nℝ * ‖A‖⁻¹)
      obtain ⟨ε, hε_pos, hball⟩ :=
        exists_ball_lt_volume_coneTruncated_of_notMem_strictDualCone_ball hint
          (inv_pos.mpr hδ) hb₁.1 hb_inf_mem.1.1 hnot M_W
      obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl ε hε_pos
      have hb_ball : b ∈ Metric.closedBall (0 : E) δ⁻¹ ∩ K.strictDualCone :=
        ⟨hadm_ball hbC.1, hbC.1.1⟩
      have hW_lt : M_W < volume.real (Convex.coneTruncated K b) :=
        hball b hb_ball (by simpa [dist_eq_norm, norm_sub_rev] using hdb)
      have hV_eq := Convex.coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated
        hint hbC.1.1
      have hW_nonneg : 0 ≤ volume.real (Convex.coneTruncated K b) :=
        MeasureTheory.measureReal_nonneg
      have hlt_M : M < Convex.coneSectionVolume K b := by
        calc M = nℝ * ‖A‖⁻¹ * M_W := by dsimp [M_W]; field_simp [hnℝ.ne', hA_norm.ne']
          _ < nℝ * ‖A‖⁻¹ * volume.real (Convex.coneTruncated K b) :=
              mul_lt_mul_of_pos_left hW_lt (by positivity)
          _ ≤ nℝ * ‖b‖ * volume.real (Convex.coneTruncated K b) := by
              refine mul_le_mul_of_nonneg_right ?_ hW_nonneg
              exact mul_le_mul_of_nonneg_left (hadm_norm_lb b hbC.1) hnℝ.le
          _ = Convex.coneSectionVolume K b := hV_eq.symm
      exact (not_lt_of_ge hbC.2) hlt_M
    have hb_inf_hyp : A ∈ Convex.coneHyperplane b_inf := by
      rw [Convex.mem_coneHyperplane, real_inner_comm]
      exact Convex.mem_coneHyperplane.mp hb_inf_mem.1.2
    refine ⟨⟨hb_inf_dual, hb_inf_hyp⟩, ?_⟩
    change Convex.coneSectionVolume K b_inf ≤ M
    by_contra! hgt
    have hcont : ContinuousAt (Convex.coneSectionVolume K) b_inf :=
      (Convex.hasFDerivAt_coneSectionVolume hint hb_inf_dual).continuousAt
    have hnhds : {b : E | M < Convex.coneSectionVolume K b} ∈ 𝓝 b_inf :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl ε hε
    have hM_lt : M < Convex.coneSectionVolume K b := hball (by simpa [dist_comm] using hdb)
    exact (not_lt_of_ge hbC.2) hM_lt
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (0 : E) δ⁻¹).of_isClosed_subset hC_closed fun _ hb ↦ hadm_ball hb.1
  have hV_cont : ContinuousOn (Convex.coneSectionVolume K) C := fun b hb ↦
    (Convex.hasFDerivAt_coneSectionVolume hint hb.1.1).continuousAt.continuousWithinAt
  obtain ⟨b₀, hb₀_C, hb₀_min_C⟩ := hC_compact.exists_isMinOn hC_nonempty hV_cont
  refine ⟨⟨b₁, hb₁⟩, b₀, hb₀_C.1, fun b hb ↦ ?_⟩
  change Convex.coneSectionVolume K b₀ ≤ Convex.coneSectionVolume K b
  by_cases hbC : b ∈ C
  · exact hb₀_min_C hbC
  · have hgt : M < Convex.coneSectionVolume K b := not_le.mp fun hle ↦ hbC ⟨hb, hle⟩
    have hb₀_le_b₁ : Convex.coneSectionVolume K b₀ ≤ Convex.coneSectionVolume K b₁ :=
      hb₀_min_C ⟨hb₁, by dsimp [M]; linarith⟩
    have hlt_b₁ : Convex.coneSectionVolume K b₁ < M := by dsimp [M]; linarith
    linarith

/-- **First-order necessity**: any local or global minimizer `b₀ ∈ admissibleVectors K A` of
`Convex.coneSectionVolume K` on `admissibleVectors K A` yields a stationary hyperplane for `A`. -/
theorem isStationaryHyperplane_of_isMinOn_admissible [Nontrivial E] {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {A b₀ : E} (hb₀ : b₀ ∈ admissibleVectors K A)
    (hmin : IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀) :
    IsStationaryHyperplane K A b₀ := by
  let g : E := Convex.coneSectionVolumeGradient K b₀
  have hgrad := Convex.hasGradientAt_coneSectionVolume hint hb₀.1
  have h_orth : ∀ v : E, ⟪v, A⟫ = 0 → ⟪g, v⟫ = 0 := by
    intro v hv
    let γ : ℝ → E := fun t ↦ b₀ + t • v
    have hγ_hyp : ∀ t : ℝ, A ∈ Convex.coneHyperplane (γ t) := fun t ↦ by
      rw [Convex.mem_coneHyperplane, inner_add_left, real_inner_smul_left,
        Convex.mem_coneHyperplane.mp hb₀.2, hv, mul_zero, add_zero]
    have hγ_deriv : HasDerivAt γ v 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b₀).congr_deriv (one_smul ℝ v)
    have hγ0 : γ 0 = b₀ := by simp [γ]
    have hlocal : IsLocalMin (fun t ↦ Convex.coneSectionVolume K (γ t)) 0 := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ admissibleVectors K A := by
        filter_upwards [hγ_deriv.continuousAt.preimage_mem_nhds
          (by rw [hγ0]; exact K.isOpen_strictDualCone.mem_nhds hb₀.1)] with t ht
        exact ⟨ht, hγ_hyp t⟩
      refine hmem.mono fun t ht ↦ ?_
      dsimp only
      rw [hγ0]
      exact hmin ht
    have hcomp := (hγ0 ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
    have hderiv0 := hlocal.hasDerivAt_eq_zero hcomp
    rw [hγ0] at hderiv0
    simpa [g, InnerProductSpace.toDual_apply_apply] using hderiv0
  have hA0 : A ≠ 0 := by
    intro h0
    have := Convex.mem_coneHyperplane.mp hb₀.2
    simp [h0] at this
  have hAnorm : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hA0)
  let l : ℝ := ⟪g, A⟫ / ‖A‖ ^ 2
  let v_perp : E := g - l • A
  have hv_orth : ⟪v_perp, A⟫ = 0 := by
    simp only [v_perp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, l]
    field_simp [hAnorm]
    ring
  have hv_self : ⟪v_perp, v_perp⟫ = 0 := by
    have hg_perp := h_orth v_perp hv_orth
    have hAv : ⟪A, v_perp⟫ = 0 := by rw [real_inner_comm]; exact hv_orth
    calc ⟪v_perp, v_perp⟫ = ⟪g - l • A, v_perp⟫ := rfl
      _ = ⟪g, v_perp⟫ - l * ⟪A, v_perp⟫ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hg_perp, hAv, mul_zero, sub_zero]
  have hg_eq : g = l • A := sub_eq_zero.mp (inner_self_eq_zero.mp hv_self)
  exact ⟨hb₀.1, hb₀.2, l, hg_eq⟩

/-- Every interior point of a salient solid proper cone in dimension `n ≥ 2` admits a stationary
hyperplane: `interior (K : Set E) ⊆ stationaryPointSet K`. -/
theorem interior_subset_stationaryPointSet {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) :
    interior (K : Set E) ⊆ stationaryPointSet K := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  intro A hA
  obtain ⟨_, b₀, hb₀, hmin⟩ := exists_isMinOn_coneSectionVolume_admissible hn hsal hint hA
  exact ⟨b₀, isStationaryHyperplane_of_isMinOn_admissible hint hb₀ hmin⟩

end MinimizationAndInterior

/-! ### Admissibility and vanishing of the infimum outside `K ∪ (-K)` -/

section ExteriorInfimum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `K` is salient and `A ∉ -(K : Set E)`, there exists `b ∈ K.strictDualCone` with
`0 < ⟪b, A⟫`. -/
private lemma exists_mem_strictDualCone_inner_pos {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {A : E} (hA : A ∉ -(K : Set E)) :
    ∃ b ∈ K.strictDualCone, 0 < ⟪b, A⟫ := by
  have hnA : -A ∉ (K : Set E) := fun h ↦ hA (Set.mem_neg.mpr h)
  rw [← K.innerDual_innerDual] at hnA
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual] at hnA
  push Not at hnA
  obtain ⟨d, hd, hd_neg⟩ := hnA
  have hd_pos : 0 < ⟪d, A⟫ := by
    rw [inner_neg_right, neg_lt_zero] at hd_neg
    exact hd_neg
  obtain ⟨b_init, hb_init⟩ := (K.nonempty_strictDualCone_iff).mpr hsal
  let ε : ℝ := ⟪d, A⟫ / (2 * (|⟪b_init, A⟫| + 1))
  have hε : 0 < ε := by positivity
  refine ⟨d + ε • b_init, ?_, ?_⟩
  · rw [ProperCone.mem_strictDualCone_iff_forall_pos]
    intro x hx hx0
    have hdx : 0 ≤ ⟪d, x⟫ := by
      rw [real_inner_comm]
      exact (ProperCone.mem_innerDual.mp hd) hx
    have hbx : 0 < ⟪b_init, x⟫ := K.inner_mem_strictDualCone_pos hb_init hx hx0
    rw [inner_add_left, real_inner_smul_left]
    linarith [mul_pos hε hbx]
  · rw [inner_add_left, real_inner_smul_left]
    have hbound : |ε * ⟪b_init, A⟫| ≤ ⟪d, A⟫ / 2 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |⟪b_init, A⟫| ≤ ε * (|⟪b_init, A⟫| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = ⟪d, A⟫ / 2 := by dsimp [ε]; field_simp
    linarith [(abs_le.mp hbound).1]

/-- For a salient proper cone `K` in finite dimensions, `admissibleVectors K A` is nonempty
whenever `A ∉ -(K : Set E)`. -/
theorem nonempty_admissibleVectors_of_notMem_neg {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {A : E} (hA : A ∉ -(K : Set E)) :
    (admissibleVectors K A).Nonempty := by
  obtain ⟨b₀, hb₀, hb₀A⟩ := exists_mem_strictDualCone_inner_pos hsal hA
  refine ⟨(⟪b₀, A⟫)⁻¹ • b₀, K.smul_mem_strictDualCone hb₀ (inv_pos.mpr hb₀A), ?_⟩
  rw [Convex.mem_coneHyperplane, real_inner_smul_left, inv_mul_cancel₀ hb₀A.ne']

/-- For a salient proper cone `K` in finite dimensions, `admissibleVectors K A` is nonempty if and
only if `A ∉ -(K : Set E)`. -/
theorem nonempty_admissibleVectors_iff_notMem_neg {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {A : E} :
    (admissibleVectors K A).Nonempty ↔ A ∉ -(K : Set E) :=
  ⟨fun ⟨b, hb⟩ hneg ↦ Set.notMem_empty b (admissibleVectors_eq_empty_of_mem_neg hneg ▸ hb),
    nonempty_admissibleVectors_of_notMem_neg hsal⟩

/-- For a salient proper cone `K` in finite dimensions and `A ∉ (K : Set E) ∪ -(K : Set E)`,
`admissibleVectors K A` is nonempty. -/
theorem nonempty_admissibleVectors_of_notMem_union_neg {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {A : E}
    (hA : A ∉ (K : Set E) ∪ -(K : Set E)) :
    (admissibleVectors K A).Nonempty :=
  nonempty_admissibleVectors_of_notMem_neg hsal fun h ↦ hA (Or.inr h)

section InfimumZero

variable [MeasurableSpace E] [BorelSpace E]

/-- When `2 ≤ Module.finrank ℝ E`, `K` is salient and solid, and `A ∉ (K : Set E) ∪ -(K : Set E)`,
the infimum of cross-section volumes over admissible hyperplanes through `A` is zero:
`infSectionVolume K A = 0`. -/
theorem infSectionVolume_eq_zero_of_notMem_union_neg {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA : A ∉ (K : Set E) ∪ -(K : Set E)) :
    infSectionVolume K A = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hA_notK : A ∉ (K : Set E) := fun h ↦ hA (Or.inl h)
  have hA_notNegK : A ∉ -(K : Set E) := fun h ↦ hA (Or.inr h)
  obtain ⟨b₀, hb₀, hb₀_pos⟩ := exists_mem_strictDualCone_inner_pos hsal hA_notNegK
  have hnA_notNegK : -A ∉ -(K : Set E) := by simpa using hA_notK
  obtain ⟨u, hu, hu_pos⟩ := exists_mem_strictDualCone_inner_pos hsal hnA_notNegK
  have hu_neg : ⟪u, A⟫ < 0 := by rwa [inner_neg_right, neg_pos] at hu_pos
  let t₀ : ℝ := -⟪u, A⟫ / ⟪b₀, A⟫
  have ht₀_pos : 0 < t₀ := div_pos (neg_pos.mpr hu_neg) hb₀_pos
  let γ : ℝ → E := fun t ↦ u + t • b₀
  have hγ_dual : ∀ t > 0, γ t ∈ K.strictDualCone := fun t ht ↦
    K.add_mem_strictDualCone hu (K.smul_mem_strictDualCone hb₀ ht)
  have hγ_lim_dual : γ t₀ ∈ K.strictDualCone := hγ_dual t₀ ht₀_pos
  have hγ_t₀_zero : ⟪γ t₀, A⟫ = 0 := by
    simp only [γ, inner_add_left, real_inner_smul_left, t₀]
    field_simp [hb₀_pos.ne']
    ring
  let d : ℕ := Module.finrank ℝ E - 1
  have hd_ne : d ≠ 0 := by omega
  let g : ℝ → ℝ := fun t ↦ ⟪γ t, A⟫ ^ d * Convex.coneSectionVolume K (γ t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hV_cont : ContinuousAt (fun t ↦ Convex.coneSectionVolume K (γ t)) t₀ :=
    (Convex.hasFDerivAt_coneSectionVolume hint hγ_lim_dual).continuousAt.comp
      hγ_cont.continuousAt
  have hpow_cont : ContinuousAt (fun t ↦ ⟪γ t, A⟫ ^ d) t₀ :=
    ((hγ_cont.inner continuous_const).pow d).continuousAt
  have hg_tendsto : Tendsto g (𝓝[>] t₀) (𝓝 0) := by
    have hcont_g : ContinuousAt g t₀ := hpow_cont.mul hV_cont
    have hg0 : g t₀ = 0 := by simp [g, hγ_t₀_zero, zero_pow hd_ne]
    rw [← hg0]
    exact hcont_g.continuousWithinAt.tendsto
  refine le_antisymm ?_ (infSectionVolume_nonneg K A)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hev : ∀ᶠ t in 𝓝[>] t₀, g t < ε := hg_tendsto.eventually (gt_mem_nhds hε)
  obtain ⟨t, ht_lt, ht_gt⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht_pos : 0 < t := ht₀_pos.trans ht_gt
  have hα_pos : 0 < ⟪γ t, A⟫ := by
    have ht_diff : 0 < t - t₀ := sub_pos.mpr ht_gt
    have heq : ⟪γ t, A⟫ = (t - t₀) * ⟪b₀, A⟫ := by
      simp only [γ, inner_add_left, real_inner_smul_left, t₀]
      field_simp [hb₀_pos.ne']
      ring
    rw [heq]
    exact mul_pos ht_diff hb₀_pos
  let b : E := (⟪γ t, A⟫)⁻¹ • γ t
  have hb_adm : b ∈ admissibleVectors K A := by
    refine ⟨K.smul_mem_strictDualCone (hγ_dual t ht_pos) (inv_pos.mpr hα_pos), ?_⟩
    rw [Convex.mem_coneHyperplane, real_inner_smul_left, inv_mul_cancel₀ hα_pos.ne']
  have hb_vol : Convex.coneSectionVolume K b = g t := by
    dsimp only [b, g, d]
    rw [Convex.coneSectionVolume_smul_inv K (inv_pos.mpr hα_pos) (γ t), inv_inv]
  exact (infSectionVolume_le_of_mem hb_adm).trans (hb_vol ▸ ht_lt.le)

/-- When `2 ≤ Module.finrank ℝ E`, `K` is salient and solid, and `A ∉ (K : Set E) ∪ -(K : Set E)`,
the cross-section volume has no minimizer on `admissibleVectors K A`. -/
theorem not_exists_isMinOn_coneSectionVolume_of_notMem_union_neg {K : ProperCone ℝ E}
    (hn : 2 ≤ Module.finrank ℝ E) (hsal : (K : ConvexCone ℝ E).Salient)
    (hint : (interior (K : Set E)).Nonempty) {A : E}
    (hA : A ∉ (K : Set E) ∪ -(K : Set E)) :
    ¬ ∃ b₀ ∈ admissibleVectors K A,
      IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K A) b₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rintro ⟨b₀, hb₀, hmin⟩
  have hle_all : ∀ b ∈ admissibleVectors K A,
      Convex.coneSectionVolume K b₀ ≤ Convex.coneSectionVolume K b := fun _ hb ↦ hmin hb
  have hle_inf : Convex.coneSectionVolume K b₀ ≤ infSectionVolume K A :=
    le_infSectionVolume_of_forall ⟨b₀, hb₀⟩ hle_all
  rw [infSectionVolume_eq_zero_of_notMem_union_neg hn hsal hint hA] at hle_inf
  have hpos : 0 < Convex.coneSectionVolume K b₀ := Convex.coneSectionVolume_pos hint hb₀.1
  linarith

end InfimumZero

end ExteriorInfimum

/-! ### Non-vacuity and negative witnesses on the 2D nonnegative orthant -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `ProperCone.nonnegOrthant`:
- `!₂[1, 1]` lies in the interior, admits a global minimizer, and belongs to
  `stationaryPointSet`, while `!₂[1 / 2, 1 / 2]` is admissible for `!₂[1, 1]` and stationary for
  a unique point on its hyperplane;
- `!₂[-1, -1]` lies in `-K` and does not belong to `stationaryPointSet`;
- `!₂[1, -1]` lies outside `K ∪ -K`, so its admissible set is nonempty, `infSectionVolume` equals
  `0`, and no minimizer exists. -/
theorem nonnegOrthant_finTwo_stationarity_witness :
    let K := ProperCone.nonnegOrthant (Fin 2)
    (!₂[1 / 2, 1 / 2] ∈ admissibleVectors K !₂[1, 1] ∧
        (∃! A : EuclideanSpace ℝ (Fin 2),
          A ∈ Convex.coneHyperplane !₂[1 / 2, 1 / 2] ∧
            IsStationaryHyperplane K A !₂[1 / 2, 1 / 2]) ∧
        !₂[1, 1] ∈ stationaryPointSet K ∧
        ∃ b₀ ∈ admissibleVectors K !₂[1, 1],
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, 1]) b₀) ∧
      !₂[-1, -1] ∉ stationaryPointSet K ∧
      ((admissibleVectors K !₂[1, -1]).Nonempty ∧
        infSectionVolume K !₂[1, -1] = 0 ∧
        ¬ ∃ b₀ ∈ admissibleVectors K !₂[1, -1],
          IsMinOn (Convex.coneSectionVolume K) (admissibleVectors K !₂[1, -1]) b₀) := by
  let K := ProperCone.nonnegOrthant (Fin 2)
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hsal : (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient
  have hint : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSolid.interior_nonempty
  have hA1_int : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb_adm : (!₂[1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ admissibleVectors K !₂[1, 1] := by
    refine ⟨?_, ?_⟩
    · rw [ProperCone.mem_strictDualCone_iff,
        (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
        ProperCone.mem_interior_nonnegOrthant_iff]
      intro i
      fin_cases i <;> norm_num
    · rw [Convex.mem_coneHyperplane, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num
  have huniq :
      ∃! A : EuclideanSpace ℝ (Fin 2),
        A ∈ Convex.coneHyperplane !₂[1 / 2, 1 / 2] ∧
          IsStationaryHyperplane K A !₂[1 / 2, 1 / 2] :=
    existsUnique_stationaryPoint_of_mem_strictDualCone hn hint hb_adm.1
  have hA1_stat : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ stationaryPointSet K :=
    interior_subset_stationaryPointSet hn hsal hint hA1_int
  have hA1_min := (exists_isMinOn_coneSectionVolume_admissible hn hsal hint hA1_int).2
  have hneg_mem : (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) ∈ -(K : Set _) := by
    rw [Set.mem_neg, SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
    intro i
    fin_cases i <;> norm_num
  have hneg_not_stat : (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) ∉ stationaryPointSet K :=
    fun h ↦ stationaryPointSet_subset_compl_neg K h hneg_mem
  have hext_not : (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) ∉ (K : Set _) ∪ -(K : Set _) := by
    rintro (h | h)
    · have := (ProperCone.mem_nonnegOrthant_iff.mp h) 1
      norm_num at this
    · have := (ProperCone.mem_nonnegOrthant_iff.mp (Set.mem_neg.mp h)) 0
      norm_num at this
  exact ⟨⟨hb_adm, huniq, hA1_stat, hA1_min⟩, hneg_not_stat,
    nonempty_admissibleVectors_of_notMem_union_neg hsal hext_not,
    infSectionVolume_eq_zero_of_notMem_union_neg hn hsal hint hext_not,
    not_exists_isMinOn_coneSectionVolume_of_notMem_union_neg hn hsal hint hext_not⟩

end Witnesses

end Papers.arxiv_2502_19381
