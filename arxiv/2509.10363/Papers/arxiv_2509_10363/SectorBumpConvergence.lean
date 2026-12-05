module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin David Shaffer, Brooks Kinch,
   Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask, "Physics-informed sensor coverage through
   structure preserving machine learning", arXiv:2509.10363 (v1),
   https://arxiv.org/abs/2509.10363v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.VoronoiSectorCentroid
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2509_10363.SourceConvergence

/-!
# Global Source Convergence for Sector Bump Importance Densities

Smooth unit-disk sector bump functions, scaled bump-with-background importance densities,
Voronoi sector area bounds, uniform centroid contraction, and global exponential source
localization convergence under continuous Lloyd dynamics from Shaffer, Kinch, Klobusicky, Hsieh,
and Trask (`arXiv:2509.10363v1`, Section 5.8 Remark and Appendix D) under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_10363`:
* `IsSectorBump`, `isSectorBump_iff`, `canonicalSectorBump`, `isSectorBump_canonicalSectorBump`.
* `bumpWithBackground`, `bumpWithBackground_of_mem_closedBall`, `bumpWithBackground_of_mem_diff`,
  `bumpWithBackground_of_notMem_union`, `bumpWithBackground_nonneg`,
  `measurable_bumpWithBackground`, `integrable_bumpWithBackground`,
  `integrableOn_bumpWithBackground`.
* `closedCellSourceAngle`, `closedCellSensorAngle`, `voronoi_sector_area_bounds`,
  `closedCellSensorAngle_div_closedCellSourceAngle_le`,
  `setIntegral_bumpWithBackground_closedDomainVoronoiCell`,
  `outer_div_inner_mass_le_of_isSectorBump`.
* `sectorBumpBackground`, `sectorBumpBackground_pos`,
  `norm_voronoiCellCentroid_bumpWithBackground_sub_le`, `exists_background_centroid_contraction`.
* `sectorBumpImportanceMeasure`, `norm_voronoiCellCentroid_sectorBumpImportanceMeasure_sub_le`,
  `global_source_convergence_of_sector_bump`, `ball_two_sectorBump_contraction_witness`.

## Source correspondence

* `sensor_convergence.tex` (`arXiv:2509.10363v1`, Appendix D):
  - Sector bump class (`sensor_convergence.tex:85-90`): `IsSectorBump`, `canonicalSectorBump`,
    `isSectorBump_canonicalSectorBump`.
  - Translated scaled bump with background (`\label{support}`, `sensor_convergence.tex:91-100`):
    `bumpWithBackground` and its measurability and integrability API.
  - Voronoi sector area bounds (`\label{invthm}`, `sensor_convergence.tex:120-142`):
    `closedCellSourceAngle`, `closedCellSensorAngle`, `voronoi_sector_area_bounds`.
  - Mass decomposition, angle-ratio bound, and uniform background centroid contraction
    (`\label{cormin}`, `sensor_convergence.tex:149-185`):
    `setIntegral_bumpWithBackground_closedDomainVoronoiCell`,
    `closedCellSensorAngle_div_closedCellSourceAngle_le`,
    `outer_div_inner_mass_le_of_isSectorBump`, `sectorBumpBackground`,
    `norm_voronoiCellCentroid_bumpWithBackground_sub_le`,
    `exists_background_centroid_contraction`.
* `methods.tex` (`methods.tex:472-475`) and
  `sensor_convergence.tex` (`sensor_convergence.tex:82-84`):
  `sectorBumpImportanceMeasure`, `norm_voronoiCellCentroid_sectorBumpImportanceMeasure_sub_le`,
  `global_source_convergence_of_sector_bump`, `ball_two_sectorBump_contraction_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_10363

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal EuclideanGeometry InnerProductSpace Topology

/-! ### Sector Bump Functions and Canonical Smooth Witness -/

/-- Smooth nonnegative unit-disk bump function $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with unit
total integral satisfying $\int_{K_\theta} \varphi \ge \alpha \theta$ on every origin-centered
unit sector of aperture $\theta \in [0, 2\pi]$. -/
def IsSectorBump (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ w, 0 ≤ φ w) ∧ Function.support φ ⊆ Metric.closedBall 0 1 ∧
    ∫ w, φ w ∂volume = 1 ∧ 0 < α ∧ ∀ o θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
      α * θ ≤ ∫ w in EuclideanGeometry.annularSector 0 0 1 o θ, φ w ∂volume

/-- Equivalence unfolding `IsSectorBump`. -/
@[simp, grind =]
lemma isSectorBump_iff {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ} :
    IsSectorBump φ α ↔ ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ w, 0 ≤ φ w) ∧
      Function.support φ ⊆ Metric.closedBall 0 1 ∧ ∫ w, φ w ∂volume = 1 ∧ 0 < α ∧
      ∀ o θ : ℝ, 0 ≤ θ → θ ≤ 2 * Real.pi →
        α * θ ≤ ∫ w in EuclideanGeometry.annularSector 0 0 1 o θ, φ w ∂volume := Iff.rfl

private lemma sup_range_add_one_pos_and_ge {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hφ : IsSectorBump φ α) :
    0 < sSup (Set.range φ) + 1 ∧ ∀ w, φ w ≤ sSup (Set.range φ) + 1 := by
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hφ.1.continuous).bddAbove
  have hbdd : BddAbove (Set.range φ) := ⟨max B 0, by
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact (hB (Set.mem_image_of_mem φ hw)).trans (le_max_left B 0)
    · rw [Function.notMem_support.mp fun hs ↦ hw (hφ.2.2.1 hs)]; exact le_max_right B 0⟩
  have hle_sup (w : EuclideanSpace ℝ (Fin 2)) : φ w ≤ sSup (Set.range φ) :=
    le_csSup hbdd (Set.mem_range_self w)
  have h0_le : 0 ≤ sSup (Set.range φ) := (hφ.2.1 0).trans (hle_sup 0)
  exact ⟨by linarith, fun w ↦ (hle_sup w).trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Canonical $C^\infty$ unit-disk bump function on $\mathbb{R}^2$ normalized to unit Lebesgue
integral, built from `ContDiffBump 0` with inner radius $1/2$ and outer radius $1$. -/
noncomputable def canonicalSectorBump : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (ContDiffBump.mk (1 / 2) 1 (by norm_num) (by norm_num) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))).normed volume

/-- Definitional unfolding of `canonicalSectorBump`. -/
lemma canonicalSectorBump_def : canonicalSectorBump =
    (ContDiffBump.mk (1 / 2) 1 (by norm_num) (by norm_num) :
      ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))).normed volume := by rfl

/-- The canonical $C^\infty$ normalized bump function `canonicalSectorBump` satisfies
`IsSectorBump` with $\alpha = (1/8) / \int_{\mathbb{R}^2} b(w)\,dw > 0$. -/
theorem isSectorBump_canonicalSectorBump : ∃ α > 0, IsSectorBump canonicalSectorBump α := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ContDiffBump.mk (1 / 2) 1 (by norm_num) (by norm_num)
  have hb_eq : canonicalSectorBump = b.normed volume := rfl
  set α₀ : ℝ := (1 / 8 : ℝ) / ∫ w, b w ∂volume
  have hα₀_pos : 0 < α₀ := div_pos (by norm_num) b.integral_pos
  refine ⟨α₀, hα₀_pos, ?_⟩
  rw [hb_eq, isSectorBump_iff]
  refine ⟨b.contDiff_normed, b.nonneg_normed,
    b.support_normed_eq (μ := volume) ▸ Metric.ball_subset_closedBall,
    b.integral_normed, hα₀_pos, fun o θ hθ0 hθ2π ↦ ?_⟩
  set S₁ := EuclideanGeometry.annularSector (0 : EuclideanSpace ℝ (Fin 2)) 0 1 o θ
  set S_half := EuclideanGeometry.annularSector (0 : EuclideanSpace ℝ (Fin 2)) 0 (1 / 2) o θ
  have hsub : S_half ⊆ S₁ :=
    EuclideanGeometry.annularSector_mono_outerRadius 0 0 o θ (by norm_num)
  have hmono := setIntegral_mono_set (b.integrable_normed (μ := volume)).integrableOn
    (Filter.Eventually.of_forall b.nonneg_normed) (Filter.Eventually.of_forall hsub)
  have heq : EqOn (b.normed volume) (fun _ ↦ (1 : ℝ) / ∫ z, b z ∂volume) S_half := fun w hw ↦ by
    rw [b.normed_def, b.one_of_mem_closedBall
      (EuclideanGeometry.annularSector_subset_closedBall 0 0 (1 / 2) o θ hw)]
  have hconst : ∫ w in S_half, b.normed volume w ∂volume =
      volume.real S_half * (1 / ∫ z, b z ∂volume) := by
    rw [setIntegral_congr_fun (EuclideanGeometry.measurableSet_annularSector ..) heq,
      setIntegral_const, smul_eq_mul]
  rw [EuclideanGeometry.measureReal_annularSector_zero 0 (by norm_num) hθ0 hθ2π] at hconst
  have hval : θ / 2 * (1 / 2 : ℝ) ^ 2 * (1 / ∫ z, b z ∂volume) = α₀ * θ := by
    simp only [α₀]; ring
  linarith

/-! ### Scaled Bump-with-Background Importance Density -/

/-- Translated and scaled bump importance density on $\mathbb{R}^2$ with constant background level
$\beta$ on $\Omega \setminus \overline{B}(x^*, m r')$ and $0$ outside
$\overline{B}(x^*, m r') \cup \Omega$. -/
noncomputable def bumpWithBackground (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x_star : EuclideanSpace ℝ (Fin 2))
    (r' m β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist q x_star ≤ m * r' then (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star))
  else Ω.indicator (fun _ ↦ β) q

/-- Definitional unfolding of `bumpWithBackground`. -/
lemma bumpWithBackground_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x_star : EuclideanSpace ℝ (Fin 2))
    (r' m β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    bumpWithBackground Ω φ x_star r' m β q =
      if dist q x_star ≤ m * r' then (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star))
      else Ω.indicator (fun _ ↦ β) q := by rfl

/-- On $\overline{B}(x^*, m r')$, `bumpWithBackground` evaluates to the rescaled bump
$(m r')^{-2} \varphi((m r')^{-1}(q - x^*))$. -/
theorem bumpWithBackground_of_mem_closedBall {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x_star : EuclideanSpace ℝ (Fin 2)}
    {r' m β : ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Metric.closedBall x_star (m * r')) :
    bumpWithBackground Ω φ x_star r' m β q =
      (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star)) := by
  simp only [bumpWithBackground_def, Metric.mem_closedBall.mp hq, ↓reduceIte]

/-- On $\Omega \setminus \overline{B}(x^*, m r')$, `bumpWithBackground` evaluates to $\beta$. -/
theorem bumpWithBackground_of_mem_diff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x_star : EuclideanSpace ℝ (Fin 2)}
    {r' m β : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Ω \ Metric.closedBall x_star (m * r')) :
    bumpWithBackground Ω φ x_star r' m β q = β := by
  have hnot : ¬ dist q x_star ≤ m * r' := fun hle ↦ hq.2 (Metric.mem_closedBall.mpr hle)
  simp only [bumpWithBackground_def, hnot, ↓reduceIte, Set.indicator_of_mem hq.1]

/-- Outside $\overline{B}(x^*, m r') \cup \Omega$, `bumpWithBackground` vanishes. -/
theorem bumpWithBackground_of_notMem_union {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x_star : EuclideanSpace ℝ (Fin 2)}
    {r' m β : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ Metric.closedBall x_star (m * r') ∪ Ω) :
    bumpWithBackground Ω φ x_star r' m β q = 0 := by
  have hnotB : ¬ dist q x_star ≤ m * r' := fun hle ↦ hq (Or.inl (Metric.mem_closedBall.mpr hle))
  have hnotΩ : q ∉ Ω := fun h ↦ hq (Or.inr h)
  simp only [bumpWithBackground_def, hnotB, ↓reduceIte, Set.indicator_of_notMem hnotΩ]

/-- Global nonnegativity of `bumpWithBackground` when $\varphi \ge 0$ and $\beta \ge 0$. -/
theorem bumpWithBackground_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ∀ w, 0 ≤ φ w)
    {x_star : EuclideanSpace ℝ (Fin 2)} {r' m β : ℝ} (hβ : 0 ≤ β)
    (q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ bumpWithBackground Ω φ x_star r' m β q := by
  rw [bumpWithBackground_def]
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (hφ _)
  · exact Set.indicator_nonneg (fun _ _ ↦ hβ) q

/-- Borel measurability of `bumpWithBackground` when $\Omega$ and $\varphi$ are measurable. -/
theorem measurable_bumpWithBackground {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Measurable φ)
    (x_star : EuclideanSpace ℝ (Fin 2)) (r' m β : ℝ) :
    Measurable (bumpWithBackground Ω φ x_star r' m β) :=
  Measurable.ite
    (measurableSet_le (continuous_id.dist continuous_const).measurable measurable_const)
    (measurable_const.mul (hφ.comp ((measurable_id.sub_const x_star).const_smul (m * r')⁻¹)))
    (measurable_const.indicator hΩ)

/-- Global Lebesgue integrability of `bumpWithBackground` on $\mathbb{R}^2$ when $\Omega$ is
measurable and bounded and $\varphi$ is continuous. -/
theorem integrable_bumpWithBackground {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : Continuous φ)
    (x_star : EuclideanSpace ℝ (Fin 2)) (r' m β : ℝ) :
    Integrable (bumpWithBackground Ω φ x_star r' m β) volume := by
  set B := Metric.closedBall x_star (m * r')
  set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star))
  have hg_cont : Continuous g := continuous_const.mul
    (hφ_cont.comp ((continuous_id.sub continuous_const).const_smul (m * r')⁻¹))
  have hint_B : Integrable (B.indicator g) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall x_star (m * r')))
  obtain ⟨R₀, hR₀⟩ := (hΩ_bdd.subset Set.sdiff_subset).subset_closedBall x_star
  have hfin : volume (Ω \ B) < ⊤ :=
    lt_of_le_of_lt (measure_mono hR₀) (isCompact_closedBall x_star R₀).measure_lt_top
  have hint_diff : Integrable ((Ω \ B).indicator fun _ ↦ β) volume :=
    (integrable_indicator_iff (hΩ_meas.diff isClosed_closedBall.measurableSet)).mpr
      (integrableOn_const (hs := hfin.ne))
  have heq : bumpWithBackground Ω φ x_star r' m β =
      B.indicator g + (Ω \ B).indicator (fun _ ↦ β) := by
    ext q; simp only [Pi.add_apply]
    by_cases hB : dist q x_star ≤ m * r'
    · have hqB : q ∈ B := Metric.mem_closedBall.mpr hB
      have hqd : q ∉ Ω \ B := fun h ↦ h.2 hqB
      rw [bumpWithBackground_of_mem_closedBall hqB, Set.indicator_of_mem hqB,
        Set.indicator_of_notMem hqd, add_zero]
    · have hqB : q ∉ B := fun h ↦ hB (Metric.mem_closedBall.mp h)
      by_cases hqΩ : q ∈ Ω
      · have hqd : q ∈ Ω \ B := ⟨hqΩ, hqB⟩
        rw [bumpWithBackground_of_mem_diff hqd, Set.indicator_of_notMem hqB,
          Set.indicator_of_mem hqd, zero_add]
      · have hqu : q ∉ B ∪ Ω := fun h ↦ h.elim hqB hqΩ
        have hqd : q ∉ Ω \ B := fun h ↦ hqΩ h.1
        rw [bumpWithBackground_of_notMem_union hqu, Set.indicator_of_notMem hqB,
          Set.indicator_of_notMem hqd, add_zero]
  exact heq ▸ hint_B.add hint_diff

/-- Set-integrability of `bumpWithBackground` on any subset $S \subseteq \mathbb{R}^2$ when
$\Omega$ is measurable and bounded and $\varphi$ is continuous. -/
theorem integrableOn_bumpWithBackground {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cont : Continuous φ)
    (x_star : EuclideanSpace ℝ (Fin 2)) (r' m β : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IntegrableOn (bumpWithBackground Ω φ x_star r' m β) S volume :=
  (integrable_bumpWithBackground hΩ_meas hΩ_bdd hφ_cont x_star r' m β).integrableOn

/-! ### Closed-Cell Voronoi Sector Angles, Area Bounds, and Mass Ratio -/

/-- Source-centered perpendicular-chord sector angle $\theta \in (0, \pi)$ of the closed domain
Voronoi cell `closedDomainVoronoiCell Ω X i`, defined via the index-0 swap representation. -/
noncomputable def closedCellSourceAngle (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x_star : EuclideanSpace ℝ (Fin 2)) {N : ℕ} [NeZero N]
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (r' : ℝ) : ℝ :=
  EuclideanGeometry.sourceSectorAngle Ω (X i) x_star
    (X ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ r'

/-- Definitional unfolding of `closedCellSourceAngle`. -/
lemma closedCellSourceAngle_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x_star : EuclideanSpace ℝ (Fin 2)) {N : ℕ} [NeZero N]
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (r' : ℝ) :
    closedCellSourceAngle Ω x_star X i r' =
      EuclideanGeometry.sourceSectorAngle Ω (X i) x_star
        (X ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ r' := by rfl

/-- Sensor-centered perpendicular-chord sector angle $\theta^* \in (0, \pi)$ of the closed domain
Voronoi cell `closedDomainVoronoiCell Ω X i`, defined via the index-0 swap representation. -/
noncomputable def closedCellSensorAngle (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x_star : EuclideanSpace ℝ (Fin 2)) {N : ℕ} [NeZero N]
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (r' : ℝ) : ℝ :=
  EuclideanGeometry.sensorSectorAngle Ω (X i) x_star
    (X ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ r'

/-- Definitional unfolding of `closedCellSensorAngle`. -/
lemma closedCellSensorAngle_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x_star : EuclideanSpace ℝ (Fin 2)) {N : ℕ} [NeZero N]
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (r' : ℝ) :
    closedCellSensorAngle Ω x_star X i r' =
      EuclideanGeometry.sensorSectorAngle Ω (X i) x_star
        (X ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ r' := by rfl

private lemma closedCell_swap_hypotheses {x_star : EuclideanSpace ℝ (Fin 2)}
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm_pos : 0 < minSensorDist x_star X) {i : Fin N}
    (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    let s : Fin N → EuclideanSpace ℝ (Fin 2) := X ∘ Equiv.swap i₀ i
    s i₀ = X i ∧ dist (X i) x_star = minSensorDist x_star X ∧ 0 < dist (X i) x_star ∧
      (∀ j : Fin N, dist x_star (X i) ≤ dist x_star (s j)) ∧
      (∀ j : Fin N, j < i₀ → dist x_star (X i) < dist x_star (s j)) := by
  intro i₀ s
  have hdist_eq : dist (X i) x_star = minSensorDist x_star X := by rw [dist_eq_norm, hi]
  refine ⟨by simp only [s, i₀, Function.comp_apply, Equiv.swap_apply_left], hdist_eq,
    hdist_eq ▸ hm_pos, fun j ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩
  rw [dist_comm x_star (X i), hdist_eq, dist_comm x_star (s j), dist_eq_norm]
  exact minSensorDist_le x_star X (Equiv.swap i₀ i j)

/-- Planar Voronoi sector area lower and upper bounds on `closedDomainVoronoiCell Ω X i` for any
sensor $i$ achieving minimal source distance `minSensorDist x_star X > 0`: both sector angles lie
in $(0, \pi)$, $|\overline{B}(x^*, m r') \cap V_i(X)| \ge \frac{\theta}{2}(m r')^2$, and
$|V_i(X)| \le \frac{R^2}{2}(\theta^* + \theta)$. -/
theorem voronoi_sector_area_bounds {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j : Fin N, X j ∈ Ω)
    (hm_pos : 0 < minSensorDist x_star X) {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin N} (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    closedCellSourceAngle Ω x_star X i r' ∈ Set.Ioo 0 Real.pi ∧
      closedCellSensorAngle Ω x_star X i r' ∈ Set.Ioo 0 Real.pi ∧
      (closedCellSourceAngle Ω x_star X i r' / 2) * (minSensorDist x_star X * r') ^ 2 ≤
        volume.real (Metric.closedBall x_star (minSensorDist x_star X * r') ∩
          closedDomainVoronoiCell Ω X i) ∧
      volume.real (closedDomainVoronoiCell Ω X i) ≤
        (R ^ 2 / 2) *
          (closedCellSensorAngle Ω x_star X i r' + closedCellSourceAngle Ω x_star X i r') := by
  obtain ⟨hs0, hdist_eq, hdist_pos, hle, hlt⟩ := closedCell_swap_hypotheses hm_pos hi
  rw [closedCellSourceAngle_def, closedCellSensorAngle_def,
    closedDomainVoronoiCell_eq_domainVoronoiCell_swap Ω X i, ← hdist_eq]
  exact ⟨EuclideanGeometry.sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd (hX i) hx_star hs0
      hdist_pos hle hlt hr',
    EuclideanGeometry.sensorSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd (hX i) hx_star hs0
      hdist_pos hle hlt hr',
    EuclideanGeometry.sourceSectorAngle_mul_sq_le_measureReal hΩ_open hΩ_conv hΩ_bdd (hX i)
      hx_star hs0 hdist_pos hle hlt hr',
    EuclideanGeometry.measureReal_domainVoronoiCell_le hΩ_open hΩ_conv hΩ_bdd (hX i) hx_star hs0
      hdist_pos hle hlt hr' hR0 hΩ_diam⟩

/-- Uniform upper bound $\theta^* / \theta \le \max(3/2, 2 r' / (1 - r'))$ on the ratio of sensor
to source sector angles of `closedDomainVoronoiCell Ω X i`. -/
theorem closedCellSensorAngle_div_closedCellSourceAngle_le {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j : Fin N, X j ∈ Ω)
    (hm_pos : 0 < minSensorDist x_star X) {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
    {i : Fin N} (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    closedCellSensorAngle Ω x_star X i r' / closedCellSourceAngle Ω x_star X i r' ≤
      max (3 / 2 : ℝ) (2 * r' / (1 - r')) := by
  obtain ⟨hs0, _, hdist_pos, hle, hlt⟩ := closedCell_swap_hypotheses hm_pos hi
  rw [closedCellSensorAngle_def, closedCellSourceAngle_def]
  exact EuclideanGeometry.sensorSectorAngle_div_sourceSectorAngle_le hΩ_open hΩ_conv hΩ_bdd
    (hX i) hx_star hs0 hdist_pos hle hlt hr'

/-- Decomposition $M^*(X) = I_1 + I_2$ of the total cell mass of `bumpWithBackground` on
`closedDomainVoronoiCell Ω X i` into inner-disk bump mass and outer background mass. -/
theorem setIntegral_bumpWithBackground_closedDomainVoronoiCell
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cont : Continuous φ) (x_star : EuclideanSpace ℝ (Fin 2)) (r' m β : ℝ)
    {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    ∫ q in closedDomainVoronoiCell Ω X i, bumpWithBackground Ω φ x_star r' m β q ∂volume =
      (∫ q in Metric.closedBall x_star (m * r') ∩ closedDomainVoronoiCell Ω X i,
        (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star)) ∂volume) +
      β * volume.real (closedDomainVoronoiCell Ω X i \ Metric.closedBall x_star (m * r')) := by
  set C := closedDomainVoronoiCell Ω X i; set B := Metric.closedBall x_star (m * r')
  set w := bumpWithBackground Ω φ x_star r' m β
  have hC_meas : MeasurableSet C := measurableSet_closedDomainVoronoiCell hΩ_meas X i
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hw_int : IntegrableOn w C volume :=
    integrableOn_bumpWithBackground hΩ_meas hΩ_bdd hφ_cont x_star r' m β C
  have hsplit : ∫ q in C, w q ∂volume = (∫ q in B ∩ C, w q ∂volume) +
      (∫ q in C \ B, w q ∂volume) := by
    rw [Set.inter_comm B C, ← setIntegral_union
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hC_meas.diff hB_meas)
      (hw_int.mono_set Set.inter_subset_left) (hw_int.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  have hin : ∫ q in B ∩ C, w q ∂volume =
      ∫ q in B ∩ C, (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star)) ∂volume :=
    setIntegral_congr_fun (hB_meas.inter hC_meas) fun q hq ↦
      bumpWithBackground_of_mem_closedBall hq.1
  have hout : ∫ q in C \ B, w q ∂volume = β * volume.real (C \ B) := by
    have heq : EqOn w (fun _ ↦ β) (C \ B) := fun q hq ↦
      bumpWithBackground_of_mem_diff ⟨(mem_closedDomainVoronoiCell_iff.mp hq.1).1, hq.2⟩
    rw [setIntegral_congr_fun (hC_meas.diff hB_meas) heq, setIntegral_const, smul_eq_mul,
      mul_comm]
  rw [hsplit, hin, hout]

/-- Quantitative inner-mass lower bound $I_1 \ge \alpha \theta > 0$ and outer-to-inner mass ratio
bound $I_2 / I_1 \le \frac{\beta R^2}{2 \alpha}(1 + \theta^*/\theta) \le
\frac{\beta R^2}{2 \alpha}(\max(3/2, 2 r' / (1 - r')) + 1)$ on `closedDomainVoronoiCell Ω X i`. -/
theorem outer_div_inner_mass_le_of_isSectorBump {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump : ℝ} (hφ : IsSectorBump φ α_bump)
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j : Fin N, X j ∈ Ω)
    {m r' β : ℝ} (hm_pos : 0 < m) (hm_eq : minSensorDist x_star X = m)
    (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) {i : Fin N} (hi : ‖X i - x_star‖ = m) :
    let I₁ := ∫ q in Metric.closedBall x_star (m * r') ∩ closedDomainVoronoiCell Ω X i,
      (m * r')⁻¹ ^ 2 * φ ((m * r')⁻¹ • (q - x_star)) ∂volume
    let I₂ := β * volume.real
      (closedDomainVoronoiCell Ω X i \ Metric.closedBall x_star (m * r'))
    α_bump * closedCellSourceAngle Ω x_star X i r' ≤ I₁ ∧ 0 < I₁ ∧
      I₂ / I₁ ≤ (β * R ^ 2 / (2 * α_bump)) *
        (1 + closedCellSensorAngle Ω x_star X i r' / closedCellSourceAngle Ω x_star X i r') ∧
      I₂ / I₁ ≤ (β * R ^ 2 / (2 * α_bump)) * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) := by
  intro I₁ I₂
  have hm_min : 0 < minSensorDist x_star X := hm_eq ▸ hm_pos
  have hi_min : ‖X i - x_star‖ = minSensorDist x_star X := hi.trans hm_eq.symm
  obtain ⟨hs0, hdist_eq, hdist_pos, hle, hlt⟩ := closedCell_swap_hypotheses hm_min hi_min
  have hdist_m : dist (X i) x_star = m := hdist_eq.trans hm_eq
  have hI₁_ge : α_bump * closedCellSourceAngle Ω x_star X i r' ≤ I₁ := by
    dsimp only [I₁]
    rw [closedCellSourceAngle_def, closedDomainVoronoiCell_eq_domainVoronoiCell_swap Ω X i,
      ← hdist_m]
    exact EuclideanGeometry.setIntegral_scaledBump_ge hΩ_open hΩ_conv hΩ_bdd (hX i) hx_star hs0
      hdist_pos hle hlt hr' hφ.2.1
      (fun o θ h0 hπ ↦ hφ.2.2.2.2.2 o θ h0 (by linarith [Real.pi_pos]))
  obtain ⟨hθ_src, hθ_sen, _, harea_up⟩ := voronoi_sector_area_bounds hΩ_open hΩ_conv hΩ_bdd hR0
    hΩ_diam hx_star hX hm_min hr' hi_min
  have hα_pos : 0 < α_bump := hφ.2.2.2.2.1
  have hI₁_pos : 0 < I₁ := lt_of_lt_of_le (mul_pos hα_pos hθ_src.1) hI₁_ge
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall x_star
  have hC_fin : volume (closedDomainVoronoiCell Ω X i) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall x_star R₀).measure_lt_top.ne
      (measure_mono (Set.Subset.trans (fun _ hq ↦ (mem_closedDomainVoronoiCell_iff.mp hq).1) hR₀))
  have hI₂_le : I₂ ≤ β * ((R ^ 2 / 2) *
      (closedCellSensorAngle Ω x_star X i r' + closedCellSourceAngle Ω x_star X i r')) :=
    mul_le_mul_of_nonneg_left ((measureReal_mono Set.sdiff_subset hC_fin).trans harea_up) hβ
  have hcoeff_nn : 0 ≤ β * R ^ 2 / (2 * α_bump) :=
    div_nonneg (mul_nonneg hβ (sq_nonneg R)) (by positivity)
  have hrat1 : I₂ / I₁ ≤ (β * R ^ 2 / (2 * α_bump)) *
      (1 + closedCellSensorAngle Ω x_star X i r' / closedCellSourceAngle Ω x_star X i r') := by
    rw [div_le_iff₀ hI₁_pos]
    have h1 := mul_le_mul_of_nonneg_left hI₁_ge
      (mul_nonneg hcoeff_nn (add_nonneg zero_le_one (div_nonneg hθ_sen.1.le hθ_src.1.le)))
    have hid : (β * R ^ 2 / (2 * α_bump)) *
        (1 + closedCellSensorAngle Ω x_star X i r' / closedCellSourceAngle Ω x_star X i r') *
        (α_bump * closedCellSourceAngle Ω x_star X i r') =
        β * ((R ^ 2 / 2) *
          (closedCellSensorAngle Ω x_star X i r' + closedCellSourceAngle Ω x_star X i r')) := by
      field_simp [hα_pos.ne', hθ_src.1.ne']; ring
    linarith
  have hrat_ang := closedCellSensorAngle_div_closedCellSourceAngle_le hΩ_open hΩ_conv hΩ_bdd
    hx_star hX hm_min hr' hi_min
  exact ⟨hI₁_ge, hI₁_pos, hrat1, hrat1.trans (mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn)⟩

/-! ### Uniform Background Centroid Contraction and Global Source Convergence -/

/-- Canonical positive background density parameter $\beta(\varphi, \alpha, R, r', m)$ ensuring
uniform Voronoi cell centroid contraction to factor $r'$ across all configurations of minimal
source distance $m$. -/
noncomputable def sectorBumpBackground (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (α_bump R r' m : ℝ) : ℝ :=
  3 * α_bump * min (1 / 2 : ℝ) (α_bump / (4 * (sSup (Set.range φ) + 1))) * (m * r') /
    (2 * (R + 1) ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1))

/-- Definitional unfolding of `sectorBumpBackground`. -/
lemma sectorBumpBackground_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α_bump R r' m : ℝ) :
    sectorBumpBackground φ α_bump R r' m =
      3 * α_bump * min (1 / 2 : ℝ) (α_bump / (4 * (sSup (Set.range φ) + 1))) * (m * r') /
        (2 * (R + 1) ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1)) := by rfl

/-- Strict positivity of `sectorBumpBackground` for any `IsSectorBump φ α_bump`, $R \ge 0$,
$r' \in (0, 1)$, and $m > 0$. -/
theorem sectorBumpBackground_pos {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump R r' m : ℝ}
    (hφ : IsSectorBump φ α_bump) (hR0 : 0 ≤ R) (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) :
    0 < sectorBumpBackground φ α_bump R r' m := by
  obtain ⟨hM_pos, _⟩ := sup_range_add_one_pos_and_ge hφ
  have hα_pos : 0 < α_bump := hφ.2.2.2.2.1
  have hδ_pos : 0 < min (1 / 2 : ℝ) (α_bump / (4 * (sSup (Set.range φ) + 1))) :=
    lt_min (by norm_num) (div_pos hα_pos (by positivity))
  have hK_pos : 0 < max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1 := by
    linarith [le_max_left (3 / 2 : ℝ) (2 * r' / (1 - r'))]
  have hR1_pos : 0 < R + 1 := by linarith
  rw [sectorBumpBackground_def]
  exact div_pos (mul_pos (mul_pos (by positivity) hδ_pos) (mul_pos hm hr'.1))
    (mul_pos (mul_pos zero_lt_two (pow_pos hR1_pos 3)) hK_pos)

/-- Exact-$r'$ centroid contraction bound: for any $0 \le \beta \le
\mathrm{sectorBumpBackground}(\varphi, \alpha, R, r', m)$ and any sensor configuration $X$ in
$\Omega^N$ with `minSensorDist x_star X = m > 0` achieved at sensor $i$, the cell centroid of
`bumpWithBackground` lies within distance $r' m$ of $x^*$. -/
theorem norm_voronoiCellCentroid_bumpWithBackground_sub_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump : ℝ} (hφ : IsSectorBump φ α_bump)
    {m r' β : ℝ} (hm : 0 < m) (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
    (hβ0 : 0 ≤ β) (hβ_le : β ≤ sectorBumpBackground φ α_bump R r' m)
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j : Fin N, X j ∈ Ω)
    (hm_eq : minSensorDist x_star X = m) {i : Fin N} (hi : ‖X i - x_star‖ = m) :
    ‖voronoiCellCentroid Ω
        (volume.withDensity
          (fun q ↦ ENNReal.ofReal (bumpWithBackground Ω φ x_star r' m β q))) X i - x_star‖ ≤
      r' * m := by
  have hm_min : 0 < minSensorDist x_star X := hm_eq ▸ hm
  have hi_min : ‖X i - x_star‖ = minSensorDist x_star X := hi.trans hm_eq.symm
  obtain ⟨hs0, hdist_eq, hdist_pos, hle, hlt⟩ := closedCell_swap_hypotheses hm_min hi_min
  have hdist_m : dist (X i) x_star = m := hdist_eq.trans hm_eq
  set i₀ : Fin N := ⟨0, NeZero.pos N⟩
  set s : Fin N → EuclideanSpace ℝ (Fin 2) := X ∘ Equiv.swap i₀ i
  set C := Metric.domainVoronoiCell Ω s i₀; set w := bumpWithBackground Ω φ x_star r' m β
  have hC_eq : closedDomainVoronoiCell Ω X i = C :=
    closedDomainVoronoiCell_eq_domainVoronoiCell_swap Ω X i
  have hw_meas : Measurable w :=
    measurable_bumpWithBackground hΩ_open.measurableSet hφ.1.continuous.measurable x_star r' m β
  have hw_nn : ∀ q, 0 ≤ w q := bumpWithBackground_nonneg hφ.2.1 hβ0
  have hw_int : IntegrableOn w C volume :=
    integrableOn_bumpWithBackground hΩ_open.measurableSet hΩ_bdd hφ.1.continuous x_star r' m β C
  rw [voronoiCellCentroid_def, hC_eq, ← hdist_m]
  obtain ⟨hM_pos, hφ_bdd⟩ := sup_range_add_one_pos_and_ge hφ
  refine EuclideanGeometry.norm_cellCentroid_withDensity_sub_le_mul_of_bdd hΩ_open hΩ_conv hΩ_bdd
    (hX i) hx_star hs0 hdist_pos hle hlt hr' hR0 hΩ_diam hφ.1.continuous.measurable hφ.2.1
    hφ.2.2.2.2.1 (fun o θ h0 hπ ↦ hφ.2.2.2.2.2 o θ h0 (by linarith [Real.pi_pos]))
    hw_meas hw_int hw_nn (fun q hq ↦ ?_) hβ0 (fun q hq ↦ ?_) hM_pos hφ_bdd ?_
  · rw [hdist_m] at hq ⊢; exact (bumpWithBackground_of_mem_closedBall hq.1).ge
  · rw [hdist_m] at hq
    exact (bumpWithBackground_of_mem_diff
      ⟨Metric.domainVoronoiCell_subset_domain Ω s i₀ hq.1, hq.2⟩).le
  · rw [hdist_m, ← sectorBumpBackground_def]; exact hβ_le

/-- Uniform background selection for Voronoi centroid contraction: given an open bounded convex
domain $\Omega \subseteq \mathbb{R}^2$ of diameter at most $R$, $x^* \in \Omega$, a sector bump
$(\varphi, \alpha)$, $m > 0$, and $r' \in (0, 1)$, there exists $\beta > 0$ depending only on
$(\varphi, \alpha, R, r', m)$ such that for every $N \ge 1$, every $X \in \Omega^N$ with
`minSensorDist x_star X = m`, every minimizing sensor $i$, and every $r \in (r', 1)$, the
weighted cell centroid satisfies $\|c_i - x^*\| \le r m$. -/
theorem exists_background_centroid_contraction
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump : ℝ} (hφ : IsSectorBump φ α_bump)
    {m r' : ℝ} (hm : 0 < m) (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ β > 0, ∀ (N : ℕ) [NeZero N] (X : Fin N → EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin N, X j ∈ Ω) → minSensorDist x_star X = m →
      ∀ i : Fin N, ‖X i - x_star‖ = m → ∀ r ∈ Set.Ioo r' 1,
        ‖voronoiCellCentroid Ω
            (volume.withDensity
              (fun q ↦ ENNReal.ofReal (bumpWithBackground Ω φ x_star r' m β q)))
            X i - x_star‖ ≤ r * m :=
  ⟨sectorBumpBackground φ α_bump R r' m, sectorBumpBackground_pos hφ hR0 hr' hm,
    fun _ _ _ hX hm_eq _ hi _ hr ↦
      (norm_voronoiCellCentroid_bumpWithBackground_sub_le hΩ_open hΩ_conv hΩ_bdd hR0 hΩ_diam
        hx_star hφ hm hr' (sectorBumpBackground_pos hφ hR0 hr' hm).le le_rfl hX hm_eq hi).trans
        (mul_le_mul_of_nonneg_right hr.1.le hm.le)⟩

/-- Configuration-dependent sector-bump importance measure $\rho(X)$ on $\mathbb{R}^2$, equal to
$\delta_{x^*}$ when `minSensorDist x_star X = 0` and to the Lebesgue density `bumpWithBackground`
with canonical background parameter `sectorBumpBackground` when `minSensorDist x_star X > 0`. -/
noncomputable def sectorBumpImportanceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α_bump : ℝ) (x_star : EuclideanSpace ℝ (Fin 2))
    (R r' : ℝ) {N : ℕ} [NeZero N] (X : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  if minSensorDist x_star X = 0 then Measure.dirac x_star
  else volume.withDensity (fun q ↦ ENNReal.ofReal
    (bumpWithBackground Ω φ x_star r' (minSensorDist x_star X)
      (sectorBumpBackground φ α_bump R r' (minSensorDist x_star X)) q))

/-- Definitional unfolding of `sectorBumpImportanceMeasure`. -/
lemma sectorBumpImportanceMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (α_bump : ℝ) (x_star : EuclideanSpace ℝ (Fin 2))
    (R r' : ℝ) {N : ℕ} [NeZero N] (X : Fin N → EuclideanSpace ℝ (Fin 2)) :
    sectorBumpImportanceMeasure Ω φ α_bump x_star R r' X =
      if minSensorDist x_star X = 0 then Measure.dirac x_star
      else volume.withDensity (fun q ↦ ENNReal.ofReal
        (bumpWithBackground Ω φ x_star r' (minSensorDist x_star X)
          (sectorBumpBackground φ α_bump R r' (minSensorDist x_star X)) q)) := by rfl

/-- When `minSensorDist x_star X = 0`, `sectorBumpImportanceMeasure` collapses to
`Measure.dirac x_star`. -/
@[simp, grind =]
theorem sectorBumpImportanceMeasure_of_minSensorDist_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α_bump : ℝ} {x_star : EuclideanSpace ℝ (Fin 2)} {R r' : ℝ}
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm : minSensorDist x_star X = 0) :
    sectorBumpImportanceMeasure Ω φ α_bump x_star R r' X = Measure.dirac x_star := by
  simp only [sectorBumpImportanceMeasure_def, hm, ↓reduceIte]

/-- When `0 < minSensorDist x_star X`, `sectorBumpImportanceMeasure` is the Lebesgue density
measure associated with `bumpWithBackground` and `sectorBumpBackground`. -/
theorem sectorBumpImportanceMeasure_of_minSensorDist_pos
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {α_bump : ℝ} {x_star : EuclideanSpace ℝ (Fin 2)} {R r' : ℝ}
    {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < minSensorDist x_star X) :
    sectorBumpImportanceMeasure Ω φ α_bump x_star R r' X =
      volume.withDensity (fun q ↦ ENNReal.ofReal
        (bumpWithBackground Ω φ x_star r' (minSensorDist x_star X)
          (sectorBumpBackground φ α_bump R r' (minSensorDist x_star X)) q)) := by
  simp only [sectorBumpImportanceMeasure_def, hm.ne', ↓reduceIte]

/-- Global centroid contraction on $\Omega^N$: for every sensor configuration $X \in \Omega^N$ and
every minimizing sensor $i$ achieving `‖X i - x_star‖ = minSensorDist x_star X`, the centroid of
`sectorBumpImportanceMeasure` satisfies $\|c_i(\rho(X)) - x^*\| \le r' m(X)$. -/
theorem norm_voronoiCellCentroid_sectorBumpImportanceMeasure_sub_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump r' : ℝ} (hφ : IsSectorBump φ α_bump)
    (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} [NeZero N]
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j : Fin N, X j ∈ Ω)
    {i : Fin N} (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    ‖voronoiCellCentroid Ω (sectorBumpImportanceMeasure Ω φ α_bump x_star R r' X) X i -
        x_star‖ ≤ r' * minSensorDist x_star X := by
  rcases (minSensorDist_nonneg x_star X).eq_or_lt with hm0 | hm_pos
  · rw [sectorBumpImportanceMeasure_of_minSensorDist_eq_zero hm0.symm,
      voronoiCellCentroid_dirac_of_mem hΩ_open.measurableSet
        (mem_closedDomainVoronoiCell_of_norm_sub_eq_minSensorDist hx_star hi),
      ← hm0, mul_zero, sub_self, norm_zero]
  · rw [sectorBumpImportanceMeasure_of_minSensorDist_pos hm_pos]
    exact norm_voronoiCellCentroid_bumpWithBackground_sub_le hΩ_open hΩ_conv hΩ_bdd hR0 hΩ_diam
      hx_star hφ hm_pos hr' (sectorBumpBackground_pos hφ hR0 hr' hm_pos).le le_rfl hX rfl hi

/-- Global exponential source-localization convergence for sector bump families: for any open
bounded convex domain $\Omega \subseteq \mathbb{R}^2$ of diameter at most $R$, $x^* \in \Omega$,
`IsSectorBump φ α_bump`, $r' \in (0, 1)$, relaxation rate $\alpha_{\mathrm{lloyd}} \in (0, 1]$,
and any continuous Lloyd trajectory evolving in $\Omega^N$ under `sectorBumpImportanceMeasure`
(from an arbitrary initial configuration in $\Omega^N$ with no critical-distance restriction),
the minimal sensor distance decays exponentially at rate $\alpha_{\mathrm{lloyd}}(r' - 1)$ (hence
also $\alpha_{\mathrm{lloyd}}(r - 1)$ for every $r \in (r', 1)$) and converges to $0$ as
$t \to \infty$. -/
theorem global_source_convergence_of_sector_bump
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
    {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {α_bump r' α_lloyd : ℝ} (hφ : IsSectorBump φ α_bump)
    (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) (hα_lloyd : α_lloyd ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} [NeZero N] {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)}
    (hx : IsContinuousLloydTrajectory Ω
      (sectorBumpImportanceMeasure Ω φ α_bump x_star R r') α_lloyd x) :
    (∀ t, 0 ≤ t →
      minSensorDist x_star (x t) ≤
        Real.exp (α_lloyd * (r' - 1) * t) * minSensorDist x_star (x 0)) ∧
      (∀ r ∈ Set.Ioo r' 1, ∀ t, 0 ≤ t →
        minSensorDist x_star (x t) ≤
          Real.exp (α_lloyd * (r - 1) * t) * minSensorDist x_star (x 0)) ∧
      Filter.Tendsto (fun t ↦ minSensorDist x_star (x t)) Filter.atTop (nhds 0) := by
  obtain ⟨hx_mem, hx_deriv⟩ := isContinuousLloydTrajectory_iff.mp hx
  obtain ⟨hexp, htend⟩ := minSensorDist_le_exp_mul_of_global_centroid_contraction
    (c_traj := fun t i ↦ voronoiCellCentroid Ω
      (sectorBumpImportanceMeasure Ω φ α_bump x_star R r' (x t)) (x t) i)
    hα_lloyd.1 hr'.2 hx_deriv fun t i ht _ hi ↦
      norm_voronoiCellCentroid_sectorBumpImportanceMeasure_sub_le hΩ_open hΩ_conv hΩ_bdd hR0
        hΩ_diam hx_star hφ hr' (hx_mem t ht) hi
  refine ⟨hexp, fun r hr t ht ↦ (hexp t ht).trans ?_, htend⟩
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (minSensorDist_nonneg x_star (x 0))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hα_lloyd.1.le) ht

/-! ### Concrete Two-Sensor Planar Disk Witness -/

private lemma norm_planarPoint_zero_eq_abs (a : ℝ) :
    ‖EuclideanGeometry.planarPoint a 0‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    Real.norm_eq_abs, sq_abs]
  norm_num [Real.sqrt_sq_eq_abs]

/-- Joint two-sensor non-vacuity witness on $\Omega = B(0, 2) \subseteq \mathbb{R}^2$ with
$x^* = 0$, distinct sensors $X_0 = (1/2, 0)$ and $X_1 = (-1, 0)$, and `canonicalSectorBump`,
instantiating the Voronoi sector area bounds and uniform centroid contraction simultaneously. -/
theorem ball_two_sectorBump_contraction_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanGeometry.planarPoint (1 / 2) 0, EuclideanGeometry.planarPoint (-1) 0]
    (∀ j : Fin 2, X j ∈ Ω) ∧ X 0 ≠ X 1 ∧ minSensorDist 0 X = 1 / 2 ∧
      closedCellSourceAngle Ω 0 X 0 (1 / 2) ∈ Set.Ioo 0 Real.pi ∧
      (closedCellSourceAngle Ω 0 X 0 (1 / 2) / 2) * (1 / 4 : ℝ) ^ 2 ≤
        volume.real (Metric.closedBall 0 (1 / 4) ∩ closedDomainVoronoiCell Ω X 0) ∧
      volume.real (closedDomainVoronoiCell Ω X 0) ≤
        8 * (closedCellSensorAngle Ω 0 X 0 (1 / 2) + closedCellSourceAngle Ω 0 X 0 (1 / 2)) ∧
      ∃ α_bump > 0, IsSectorBump canonicalSectorBump α_bump ∧
        (∃ β > 0, ‖voronoiCellCentroid Ω
            (volume.withDensity (fun q ↦ ENNReal.ofReal
              (bumpWithBackground Ω canonicalSectorBump 0 (1 / 2) (1 / 2) β q))) X 0 - 0‖ ≤
          3 / 8) ∧
        ‖voronoiCellCentroid Ω
            (sectorBumpImportanceMeasure Ω canonicalSectorBump α_bump 0 4 (1 / 2) X) X 0 - 0‖ ≤
          1 / 4 := by
  intro Ω X
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hnorm0 : ‖X 0 - 0‖ = 1 / 2 := by
    simp only [X, Matrix.cons_val_zero, sub_zero, norm_planarPoint_zero_eq_abs]; norm_num
  have hnorm1 : ‖X 1 - 0‖ = 1 := by
    simp only [X, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      norm_planarPoint_zero_eq_abs]; norm_num
  have hX_mem : ∀ j : Fin 2, X j ∈ Ω := fun j ↦ by
    fin_cases j
    · rw [Fin.zero_eta, Metric.mem_ball, dist_eq_norm]; linarith
    · rw [Fin.mk_one, Metric.mem_ball, dist_eq_norm]; linarith
  have hX_ne : X 0 ≠ X 1 := fun heq ↦ by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      EuclideanGeometry.planarPoint_apply_zero] at h
    norm_num at h
  have hm_eq : minSensorDist 0 X = 1 / 2 :=
    le_antisymm ((minSensorDist_le 0 X 0).trans_eq hnorm0)
      (le_minSensorDist_iff.mpr fun j ↦ by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hnorm0, hnorm1] <;> norm_num)
  have hΩ_diam : Metric.diam Ω ≤ 4 :=
    (Metric.diam_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (by norm_num)).trans (by norm_num)
  obtain ⟨hθ_src, _, harea_lo, harea_hi⟩ := voronoi_sector_area_bounds Metric.isOpen_ball
    (convex_ball 0 2) Metric.isBounded_ball (by norm_num : (0 : ℝ) ≤ 4) hΩ_diam h0_mem hX_mem
    (by rw [hm_eq]; norm_num) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    (hnorm0.trans hm_eq.symm)
  rw [hm_eq, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at harea_lo
  rw [show (4 : ℝ) ^ 2 / 2 = 8 by norm_num] at harea_hi
  obtain ⟨α_bump, hα_pos, hφ⟩ := isSectorBump_canonicalSectorBump
  obtain ⟨β, hβ_pos, hβ_contr⟩ := exists_background_centroid_contraction Metric.isOpen_ball
    (convex_ball 0 2) Metric.isBounded_ball (by norm_num : (0 : ℝ) ≤ 4) hΩ_diam h0_mem hφ
    (by norm_num : (0 : ℝ) < 1 / 2) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have hβ_inst := hβ_contr 2 X hX_mem hm_eq 0 hnorm0 (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [show (3 / 4 : ℝ) * (1 / 2) = 3 / 8 by norm_num] at hβ_inst
  have hcent := norm_voronoiCellCentroid_sectorBumpImportanceMeasure_sub_le Metric.isOpen_ball
    (convex_ball 0 2) Metric.isBounded_ball (by norm_num : (0 : ℝ) ≤ 4) hΩ_diam h0_mem hφ
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hX_mem (hnorm0.trans hm_eq.symm)
  rw [hm_eq, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hcent
  exact ⟨hX_mem, hX_ne, hm_eq, hθ_src, harea_lo, harea_hi, α_bump, hα_pos, hφ,
    ⟨β, hβ_pos, hβ_inst⟩, hcent⟩

end Papers.arxiv_2509_10363

end
