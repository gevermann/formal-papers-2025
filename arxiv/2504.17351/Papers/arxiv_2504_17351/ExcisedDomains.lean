module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2504_17351.MainTheorem

/-!
# Excised Contour Domains, Zero Extension, and Unit-Kernel Bounds

This module defines the open and compact excised unit-circle contours `excisedContourOpen`,
`excisedContourCompact`, and the zero-extension operator `excisedZeroExt` supporting
**Remark 2** (`main.tex:1799`) of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for
solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351v1`), together with unified unit-density bounds for `kernelOmega1` and
`kernelOmega2`.

## Main declarations

* `excisedContourOpen`, `excisedContourCompact`, `excisedZeroExt`: open excised contour
  `sphere 0 1 \ cornerNbhd (sphere 0 1) δ X`, compact excised contour
  `sphere 0 1 \ ⋃ j, ball (X j) δ`, and zero-extension to `ℂ → ℝ`.
* `aestronglyMeasurable_excisedZeroExt_circleMap`, `circleIntegrable_excisedZeroExt`:
  measurability and circle integrability of `excisedZeroExt f`.
* `exists_unit_kernel_bounds`: uniform unit-density global and difference bounds for
  `kernelOmega1 (fun _ ↦ 1)` and `kernelOmega2 (fun _ ↦ 1)` on `sphere 0 1 \ cornerSet X`.

## Source correspondence

Supports Remark 2 (`main.tex:1799`) of `main.tex`
(`arXiv:2504.17351v1`), using Lemma 10 (`BikhIntToInequaliS`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real BoundedContinuousFunction

/-! ### Section 1: Excised Contours and Zero Extension -/

section ExcisedDomains

/-- The open excised unit-circle contour `Γ \ Γ_δ⟨X⟩` used in Remark 2 (`main.tex:1799`). -/
def excisedContourOpen {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) : Set ℂ :=
  sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) δ X

/-- Definitional unfolding of `excisedContourOpen`. -/
theorem excisedContourOpen_def {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    excisedContourOpen X δ = sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) δ X := by rfl

@[simp, grind =]
theorem mem_excisedContourOpen_iff {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} {T : ℂ} :
    T ∈ excisedContourOpen X δ ↔ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) δ X :=
  Iff.rfl

/-- The compact excised unit-circle contour `sphere 0 1 \ ⋃ j, ball (X j) δ`. -/
def excisedContourCompact {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) : Set ℂ :=
  sphere (0 : ℂ) 1 \ ⋃ j : Fin m, ball (X j) δ

/-- Definitional unfolding of `excisedContourCompact`. -/
theorem excisedContourCompact_def {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    excisedContourCompact X δ = sphere (0 : ℂ) 1 \ ⋃ j : Fin m, ball (X j) δ := by rfl

@[simp, grind =]
theorem mem_excisedContourCompact_iff {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} {T : ℂ} :
    T ∈ excisedContourCompact X δ ↔ T ∈ sphere (0 : ℂ) 1 ∧ ∀ j : Fin m, δ ≤ ‖T - X j‖ := by
  simp only [excisedContourCompact, Set.mem_sdiff, mem_iUnion, mem_ball_iff_norm, not_exists,
    not_lt]

/-- Zero extension of a bounded continuous function on `excisedContourOpen X δ` to `ℂ → ℝ`. -/
def excisedZeroExt {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} (f : ↥(excisedContourOpen X δ) →ᵇ ℝ)
    (S : ℂ) : ℝ := by
  classical
  exact if h : S ∈ excisedContourOpen X δ then f ⟨S, h⟩ else 0

theorem excisedZeroExt_def {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) :
    excisedZeroExt f = fun S ↦ by
      classical
      exact if h : S ∈ excisedContourOpen X δ then f ⟨S, h⟩ else 0 := by rfl

theorem excisedZeroExt_eq_of_mem {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) {S : ℂ} (hS : S ∈ excisedContourOpen X δ) :
    excisedZeroExt f S = f ⟨S, hS⟩ := by
  rw [excisedZeroExt_def]
  exact dite_eq_left hS

theorem excisedZeroExt_eq_zero_of_notMem {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) {S : ℂ} (hS : S ∉ excisedContourOpen X δ) :
    excisedZeroExt f S = 0 := by
  rw [excisedZeroExt_def]
  exact dite_eq_right hS

theorem abs_excisedZeroExt_le_norm {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S : ℂ) :
    |excisedZeroExt f S| ≤ ‖f‖ := by
  by_cases hS : S ∈ excisedContourOpen X δ
  · rw [excisedZeroExt_eq_of_mem f hS]
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨S, hS⟩
  · rw [excisedZeroExt_eq_zero_of_notMem f hS, abs_zero]
    exact norm_nonneg f

theorem excisedZeroExt_add {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f g : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S : ℂ) :
    excisedZeroExt (f + g) S = excisedZeroExt f S + excisedZeroExt g S := by
  by_cases hS : S ∈ excisedContourOpen X δ
  · simp [excisedZeroExt_eq_of_mem, hS]
  · simp [excisedZeroExt_eq_zero_of_notMem, hS]

theorem excisedZeroExt_smul {m : ℕ} {X : Fin m → ℂ} {δ : ℝ} (c : ℝ)
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) (S : ℂ) :
    excisedZeroExt (c • f) S = c * excisedZeroExt f S := by
  by_cases hS : S ∈ excisedContourOpen X δ
  · simp [excisedZeroExt_eq_of_mem, hS, smul_eq_mul]
  · simp [excisedZeroExt_eq_zero_of_notMem, hS]

theorem excisedContourOpen_subset_sdiff_cornerSet {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 < δ) :
    excisedContourOpen X δ ⊆ sphere (0 : ℂ) 1 \ cornerSet X := by
  intro T hT
  refine ⟨hT.1, fun ⟨j, hj⟩ ↦ hT.2 ?_⟩
  exact mem_cornerNbhd_iff.mpr ⟨j, hT.1, by rw [← hj, sub_self, norm_zero]; exact hδ.le⟩

theorem excisedContourOpen_subset_compact_half {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 < δ) :
    excisedContourOpen X δ ⊆ excisedContourCompact X (δ / 2) := by
  intro T hT
  rw [mem_excisedContourCompact_iff]
  refine ⟨hT.1, fun j ↦ ?_⟩
  by_contra! hlt
  exact hT.2 (mem_cornerNbhd_iff.mpr ⟨j, hT.1, by linarith⟩)

theorem excisedContourCompact_subset_sdiff_cornerSet {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 < δ) :
    excisedContourCompact X δ ⊆ sphere (0 : ℂ) 1 \ cornerSet X := by
  intro T hT
  rw [mem_excisedContourCompact_iff] at hT
  refine ⟨hT.1, fun ⟨j, hj⟩ ↦ ?_⟩
  have hle := hT.2 j
  rw [← hj, sub_self, norm_zero] at hle
  linarith

theorem compactSpace_excisedContourCompact {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    CompactSpace ↥(excisedContourCompact X δ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed (excisedContourCompact X δ) :=
    isClosed_sphere.sdiff (isOpen_iUnion fun _ ↦ isOpen_ball)
  exact (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset hclosed (fun _ h ↦ h.1)

private lemma isOpen_preimage_circleMap_excisedContourOpen {m : ℕ} (X : Fin m → ℂ) (δ : ℝ) :
    IsOpen (circleMap 0 1 ⁻¹' excisedContourOpen X δ) := by
  let U : Set ℝ := ⋂ j : Fin m, {θ : ℝ | δ < ‖circleMap 0 1 θ - X j‖}
  have heq : circleMap 0 1 ⁻¹' excisedContourOpen X δ = U := by
    ext θ
    simp only [mem_preimage, mem_excisedContourOpen_iff, Set.mem_sdiff, mem_iInter,
      Set.mem_ofPred_eq, cornerNbhd_def, mem_iUnion, closedDiskAt_def, not_exists, not_and,
      not_le, U]
    constructor
    · intro ⟨_, hnot⟩ j; exact hnot j (circleMap_mem_sphere 0 zero_le_one θ)
    · intro h; refine ⟨circleMap_mem_sphere 0 zero_le_one θ, fun j _ ↦ h j⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const ((continuous_circleMap 0 1).sub continuous_const).norm

theorem aestronglyMeasurable_excisedZeroExt_circleMap {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) :
    AEStronglyMeasurable (fun θ ↦ excisedZeroExt f (circleMap 0 1 θ)) volume := by
  classical
  let U : Set ℝ := circleMap 0 1 ⁻¹' excisedContourOpen X δ
  have hU_open : IsOpen U := isOpen_preimage_circleMap_excisedContourOpen X δ
  let g : ℝ → ℝ := fun θ ↦ if h : θ ∈ U then f ⟨circleMap 0 1 θ, h⟩ else 0
  have hcont_on : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let mapU : C(↥U, ↥(excisedContourOpen X δ)) :=
      ⟨fun θ ↦ ⟨circleMap 0 1 θ.1, θ.2⟩,
        ((continuous_circleMap 0 1).comp continuous_subtype_val).subtype_mk _⟩
    have hcomp : Continuous (fun θ : ↥U ↦ f (mapU θ)) := f.continuous.comp mapU.continuous
    refine hcomp.congr fun θ ↦ ?_
    simp only [Set.domRestrict_apply, g, θ.2, ↓reduceDIte]
    rfl
  have hmU : AEStronglyMeasurable g (volume.restrict U) :=
    hcont_on.aestronglyMeasurable hU_open.measurableSet
  have hm_ind : AEStronglyMeasurable (U.indicator g) volume :=
    (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr hmU
  refine hm_ind.congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  by_cases hθ : θ ∈ U
  · rw [Set.indicator_of_mem hθ, excisedZeroExt_eq_of_mem f hθ]
    simp only [g, hθ, ↓reduceDIte]
  · rw [Set.indicator_of_notMem hθ, excisedZeroExt_eq_zero_of_notMem f hθ]

theorem circleIntegrable_excisedZeroExt {m : ℕ} {X : Fin m → ℂ} {δ : ℝ}
    (f : ↥(excisedContourOpen X δ) →ᵇ ℝ) :
    CircleIntegrable (fun S ↦ excisedZeroExt f S) 0 1 := by
  rw [circleIntegrable_def]
  exact (intervalIntegrable_const (c := ‖f‖)).mono_fun'
    (aestronglyMeasurable_excisedZeroExt_circleMap f).restrict
    (ae_of_all _ fun θ ↦ by simpa only [Real.norm_eq_abs] using
      abs_excisedZeroExt_le_norm f (circleMap 0 1 θ))

theorem excised_le_mathcalR_of_mem {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {δ : ℝ} {T : ℂ}
    (hT : T ∈ excisedContourCompact X (δ / 2)) : δ / 2 ≤ mathcalR X T := by
  by_contra! hlt
  have hr : (mathcalR X T + δ / 2) / 2 < δ / 2 := by linarith
  have hgt := lt_mathcalR_of_mem_sdiff_cornerNbhd hm (X := X) (E := univ)
    (r := (mathcalR X T + δ / 2) / 2) ⟨mem_univ T, fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := mem_cornerNbhd_iff.mp hmem
      linarith [(mem_excisedContourCompact_iff.mp hT).2 j]⟩
  linarith

theorem excised_cm_lb {m : ℕ} {X : Fin m → ℂ} {r₀ r₁ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hr₁_pos : 0 < r₁) (hω₁_pos : ∀ η > 0, 0 < ω₁ η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) {δ : ℝ} (hδ_le : r₁ ≤ δ / 4)
    {Z : ℂ} (hZ : δ / 2 ≤ mathcalR X Z) :
    ω₁' r₁ ≤ cornerModulus X r₀ ω₁ ω₁' Z (mathcalR X Z / 2) := by
  have hZ2 : 0 < mathcalR X Z / 2 := by linarith
  have h_le_Z2 : r₁ ≤ mathcalR X Z / 2 := hδ_le.trans (by linarith)
  by_cases hle : mathcalR X Z ≤ r₀ / 2
  · rw [cornerModulus_of_le X r₀ ω₁ ω₁' hle]
    exact hω₁'_mono hr₁_pos hZ2 h_le_Z2
  · rw [cornerModulus_of_gt X r₀ ω₁ ω₁' (lt_of_not_ge hle)]
    exact (hω₁'_mono hr₁_pos hZ2 h_le_Z2).trans (by linarith [hω₁_pos (mathcalR X Z / 2) hZ2])

theorem excised_cm_ub {m : ℕ} {X : Fin m → ℂ} {r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (Z : ℂ) {η : ℝ} (hη : 0 < η) :
    cornerModulus X r₀ ω₁ ω₁' Z η ≤ (if 0 < η then ω₁ η + ω₁' η else 0) := by
  simp only [hη, ↓reduceIte]
  by_cases hle : mathcalR X Z ≤ r₀ / 2
  · rw [cornerModulus_of_le X r₀ ω₁ ω₁' hle]; linarith [hω₁_pos η hη]
  · rw [cornerModulus_of_gt X r₀ ω₁ ω₁' (lt_of_not_ge hle)]

end ExcisedDomains

/-! ### Section 2: Unified Unit-Density Kernel Bounds on `Γ \ X` -/

section UnitKernelBounds

/-- Unified unit-density global and boundary two-point difference bounds for `kernelOmega1` and
`kernelOmega2` on `sphere 0 1 \ cornerSet X`. -/
theorem exists_unit_kernel_bounds {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {σ σ'Γ : ℂ → ℂ} {β : Fin m → ℝ} {r₀ c₁ c₂ : ℝ} {ω₁ ω₁' : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (closedBall (0 : ℂ) 1))
    (hσ_diff : DifferentiableOn ℂ σ (ball (0 : ℂ) 1))
    (hσ_inj : Set.InjOn σ (closedBall (0 : ℂ) 1))
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt σ (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_cont : ContinuousOn σ'Γ (sphere (0 : ℂ) 1 \ cornerSet X))
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hβ : ∀ j, β j ∈ Ioc (-1 : ℝ) 1)
    (h_deriv_bound : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt σ σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j))
    (hc₂ : 0 < c₂)
    (h_loc_low : ∀ j : Fin m, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot σ S Z‖)
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_sub : IsSubadditiveOnPos ω₁) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    (hω₁'_mono : MonotoneOn ω₁' (Ioi 0)) (hω₁'_sub : IsSubadditiveOnPos ω₁')
    (h_mod_near : NearModBound X σ σ'Γ β r₀ c₁ ω₁')
    (h_mod_far : FarModBound X σ σ'Γ β r₀ c₁ ω₁) :
    let β₀ := lemma10BetaZero hm β
    0 ≤ β₀ ∧ β₀ < 1 ∧
      ∃ C ≥ 0,
        (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
          ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T‖ ≤ (C / (mathcalR X S) ^ β₀) *
            min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
              cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) ∧
        (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
          ‖kernelOmega1 (fun _ ↦ 1) σ σ'Γ S T - kernelOmega1 (fun _ ↦ 1) σ σ'Γ S Z₀‖ ≤
            (C / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
              (‖T - Z₀‖ / ‖S - Z₀‖)) ∧
        (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, S ≠ T →
          ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T‖ ≤ (C / (mathcalR X S) ^ β₀) *
            min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
              cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1) ∧
        (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
          2 * ‖T - Z₀‖ ≤ ‖S - Z₀‖ → S ≠ Z₀ →
          ‖kernelOmega2 (fun _ ↦ 1) σ σ'Γ S T - kernelOmega2 (fun _ ↦ 1) σ σ'Γ S Z₀‖ ≤
            (C / ((mathcalR X S) ^ β₀ * (mathcalR X Z₀) ^ β₀)) *
              min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
                cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 *
              (‖T - Z₀‖ / ‖S - Z₀‖)) := by
  intro β₀
  let j₀ : Fin m := ⟨0, hm⟩
  have hγ'_max : ∀ j, lemma10GammaPrime β j = max 0 (-β j) := fun j ↦ by
    rw [lemma10GammaPrime_apply]
    split_ifs with h
    · exact (max_eq_right (by linarith)).symm
    · exact (max_eq_left (by linarith [not_lt.mp h])).symm
  have hβ₀_le : ∀ j, max 0 (-β j) ≤ β₀ := fun j ↦ by
    dsimp only [β₀]
    rw [← hγ'_max j, lemma10BetaZero_def]
    exact Finset.le_sup' (lemma10GammaPrime β) (Finset.mem_univ j)
  have hβ₀_nn : 0 ≤ β₀ := (le_max_left 0 (-β j₀)).trans (hβ₀_le j₀)
  have hβ₀_lt : β₀ < 1 := by
    dsimp only [β₀]
    rw [lemma10BetaZero_def, Finset.sup'_lt_iff]
    intro j _
    rw [hγ'_max j]
    exact max_lt zero_lt_one (by linarith [(hβ j).1])
  have hψ_bd : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      |(1 : ℝ)| ≤ 1 * ∏ k : Fin m, ‖S - X k‖ ^ (-(0 : ℝ)) := fun S _ ↦ by simp
  obtain ⟨C₁, hC₁_nn, h₁_pt, h₁_diff⟩ := exists_bound_kernelOmega1_global (γ := fun _ ↦ 0)
    (c_ψ := 1) (β_top := β₀) (β₀ := β₀) hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
    hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁'_pos
    hω₁'_mono hω₁'_sub h_mod_near h_mod_far (fun _ ↦ le_rfl) (fun k ↦ by
      simpa only [zero_add] using hβ₀_le k) hβ₀_le hψ_bd
  obtain ⟨C₂, hC₂_nn, h₂_pt, h₂_diff⟩ := exists_bound_kernelOmega2_bdry (γ := fun _ ↦ 0)
    (c_ψ := 1) (β_top := β₀) (β₀ := β₀) hm hX hX_inj hσ_cont hσ_diff hσ_inj hσ'Γ_deriv hσ'Γ_cont
    hσ'Γ_ne hr₀_pos hr₀_lt hβ h_deriv_bound hc₂ h_loc_low hω₁_pos hω₁_mono hω₁_sub hω₁'_pos
    hω₁'_mono hω₁'_sub h_mod_near h_mod_far (fun _ ↦ le_rfl) (fun k ↦ by
      simpa only [zero_add] using hβ₀_le k) hβ₀_le hψ_bd
  refine ⟨hβ₀_nn, hβ₀_lt, max C₁ C₂, le_max_of_le_left hC₁_nn, ?_, ?_, ?_, ?_⟩
  · intro S hS T hT hST
    have hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
        cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 :=
      le_min (div_nonneg ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
        ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ T).1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hST))).le
        ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
          ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ T).1 _
          (half_pos ((mathcalR_pos_iff hm T).mpr hT.2))).le) zero_le_one
    exact (h₁_pt T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS hST).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left C₁ C₂)
        (Real.rpow_nonneg (mathcalR_nonneg X S) _)) hK_nn)
  · intro Z₀ hZ₀ T hT S hS h2 hSZ₀
    have hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 :=
      le_min (div_nonneg ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
        ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ Z₀).1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
        ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
          ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ Z₀).1 _
          (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2))).le) zero_le_one
    exact (h₁_diff Z₀ hZ₀ T ⟨sphere_subset_closedBall hT.1, hT.2⟩ S hS h2 hSZ₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_max_left C₁ C₂) (mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
          (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _))) hK_nn) (by positivity))
  · intro S hS T hT hST
    have hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' T ‖S - T‖ /
        cornerModulus X r₀ ω₁ ω₁' T (mathcalR X T / 2)) 1 :=
      le_min (div_nonneg ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
        ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ T).1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hST))).le
        ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
          ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ T).1 _
          (half_pos ((mathcalR_pos_iff hm T).mpr hT.2))).le) zero_le_one
    exact (h₂_pt S hS T hT hST).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right C₁ C₂)
        (Real.rpow_nonneg (mathcalR_nonneg X S) _)) hK_nn)
  · intro Z₀ hZ₀ T hT S hS h2 hSZ₀
    have hK_nn : 0 ≤ min (cornerModulus X r₀ ω₁ ω₁' Z₀ ‖S - Z₀‖ /
        cornerModulus X r₀ ω₁ ω₁' Z₀ (mathcalR X Z₀ / 2)) 1 :=
      le_min (div_nonneg ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
        ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ Z₀).1 _ (norm_pos_iff.mpr (sub_ne_zero.mpr hSZ₀))).le
        ((cornerModulus_props X r₀ ⟨hω₁_pos, hω₁_mono, hω₁_sub⟩
          ⟨hω₁'_pos, hω₁'_mono, hω₁'_sub⟩ Z₀).1 _
          (half_pos ((mathcalR_pos_iff hm Z₀).mpr hZ₀.2))).le) zero_le_one
    exact (h₂_diff Z₀ hZ₀ T hT S hS h2 hSZ₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_max_right C₁ C₂) (mul_nonneg (Real.rpow_nonneg (mathcalR_nonneg X S) _)
          (Real.rpow_nonneg (mathcalR_nonneg X Z₀) _))) hK_nn) (by positivity))

end UnitKernelBounds

end Papers.arxiv_2504_17351
