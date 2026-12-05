module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09958.RotationChord

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Section 10 Catalog of Rotation Systems and Chord Diagrams

Formalization of Section 10 of Alexandr Prishlyak, *"Algorithms and topological invariants for
dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional Surfaces"*
(`arXiv:2502.09958v1`, `atids3.tex:554-675`), under standard Lean axioms.

## Main declarations

1. **Rotation system catalog `R₁..R₃₈` (`atids3.tex:556-674`)**: `mkOrientableRotationSystem`,
   `mkSignedRotationSystem`, `rotR1`–`rotR38`, partitioned into `sphereCatalogRotationSystems`
   (`20` entries on `S²`), `torusCatalogRotationSystems` (`7` entries on `T²`),
   `doubleTorusCatalogRotationSystems` (`4` entries on `T² # T²`),
   `projectivePlaneCatalogRotationSystems` (`5` entries on `ℝP²`), and
   `kleinBottleCatalogRotationSystems` (`2` entries on `Kl`), concatenated in
   `allCatalogRotationSystems` (`38` entries).
2. **Surface invariant classification**: `allCatalogRotationSystems_isClosedSurface`,
   `allCatalogRotationSystems_isConnected`, `sphereCatalogRotationSystems_classified`,
   `torusCatalogRotationSystems_classified`, `doubleTorusCatalogRotationSystems_classified`,
   `projectivePlaneCatalogRotationSystems_classified`,
   `kleinBottleCatalogRotationSystems_classified`, and `TauCeti.RibbonGraph` agreement for all `31`
   orientable entries (`orientableCatalogRotationSystems_toRibbonGraph`).
3. **Chord diagram catalog `Ch₁..Ch₁₇` (`atids3.tex:559-674`)**: `chordCh1`–`chordCh17`,
   `allCatalogChordCodes`, `allCatalogChordCodes_isValid`,
   `allCatalogChordCodes_tauCeti_isChordCode`, exact 1-vertex rotation system correspondence
   (`oneVertexCatalogCorrespondence_matching`), and sphere planarity (`IsNoncrossingMatching`) for
   `Ch₁..Ch₄` vs. crossingness for `Ch₅..Ch₁₂` via
   `RotationSystem.oneVertex_sphere_iff_isNoncrossingMatching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09958

open Equiv Equiv.Perm TauCeti

/-! ### 1. Section 10 Rotation Systems `R₁..R₃₈` (`atids3.tex:556-674`) -/

section RotationCatalogDefs

/-- Construct a rotation system whose edge signs are all `+` (`true`). -/
def mkOrientableRotationSystem (m : ℕ) (R : List (List ℕ)) : RotationSystem where
  edgeCount := m
  vertexRotations := R
  edgeSigns := fun _ ↦ true

/-- Construct a signed rotation system from an explicit list of `+` (`true`) / `-` (`false`)
signs for edges `1, ..., m`. -/
def mkSignedRotationSystem (m : ℕ) (R : List (List ℕ)) (signs : List Bool) : RotationSystem where
  edgeCount := m
  vertexRotations := R
  edgeSigns e := signs.getD (e - 1) true

theorem mkOrientableRotationSystem_allPositiveSigns (m : ℕ) (R : List (List ℕ)) :
    (mkOrientableRotationSystem m R).AllPositiveSigns :=
  (RotationSystem.allPositiveSigns_iff _).mpr fun _ _ _ ↦ rfl

/-! #### 1a. Rotation Systems on the Sphere `S²` (`R₁..R₂₀`, `atids3.tex:556-600`) -/

/-- Section 10 rotation system `R₁ = Ch₁ = {11}` on `S²` (`atids3.tex:559`). -/
def rotR1 : RotationSystem := mkOrientableRotationSystem 1 [[1, 1]]
/-- Section 10 rotation system `R₂ = {1, 1}` on `S²` (`atids3.tex:561`). -/
def rotR2 : RotationSystem := mkOrientableRotationSystem 1 [[1], [1]]
/-- Section 10 rotation system `R₃ = {12, 12}` on `S²` (`atids3.tex:563`). -/
def rotR3 : RotationSystem := mkOrientableRotationSystem 2 [[1, 2], [1, 2]]
/-- Section 10 rotation system `R₄ = Ch₂ = {1122}` on `S²` (`atids3.tex:565`). -/
def rotR4 : RotationSystem := mkOrientableRotationSystem 2 [[1, 1, 2, 2]]
/-- Section 10 rotation system `R₅ = {1, 12, 2}` on `S²` (`atids3.tex:567`). -/
def rotR5 : RotationSystem := mkOrientableRotationSystem 2 [[1], [1, 2], [2]]
/-- Section 10 rotation system `R₆ = {1, 122}` on `S²` (`atids3.tex:569`). -/
def rotR6 : RotationSystem := mkOrientableRotationSystem 2 [[1], [1, 2, 2]]
/-- Section 10 rotation system `R₇ = {123, 132}` on `S²` (`atids3.tex:571`). -/
def rotR7 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3], [1, 3, 2]]
/-- Section 10 rotation system `R₈ = {12, 13, 23}` on `S²` (`atids3.tex:573`). -/
def rotR8 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2], [1, 3], [2, 3]]
/-- Section 10 rotation system `R₉ = {1123, 23}` on `S²` (`atids3.tex:575`). -/
def rotR9 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 3], [2, 3]]
/-- Section 10 rotation system `R₁₀ = {12, 132, 3}` on `S²` (`atids3.tex:577`). -/
def rotR10 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2], [1, 3, 2], [3]]
/-- Section 10 rotation system `R₁₁ = Ch₃ = {123321}` on `S²` (`atids3.tex:581`). -/
def rotR11 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3, 3, 2, 1]]
/-- Section 10 rotation system `R₁₂ = {1, 12, 23, 3}` on `S²` (`atids3.tex:583`). -/
def rotR12 : RotationSystem := mkOrientableRotationSystem 3 [[1], [1, 2], [2, 3], [3]]
/-- Section 10 rotation system `R₁₃ = {11232, 3}` on `S²` (`atids3.tex:585`). -/
def rotR13 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 3, 2], [3]]
/-- Section 10 rotation system `R₁₄ = {112, 23, 3}` on `S²` (`atids3.tex:587`). -/
def rotR14 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2], [2, 3], [3]]
/-- Section 10 rotation system `R₁₅ = {112, 233}` on `S²` (`atids3.tex:589`). -/
def rotR15 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2], [2, 3, 3]]
/-- Section 10 rotation system `R₁₆ = {1213, 2, 3}` on `S²` (`atids3.tex:591`). -/
def rotR16 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 1, 3], [2], [3]]
/-- Section 10 rotation system `R₁₇ = Ch₄ = {112233}` on `S²` (`atids3.tex:593`). -/
def rotR17 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 2, 3, 3]]
/-- Section 10 rotation system `R₁₈ = {123, 1, 2, 3}` on `S²` (`atids3.tex:595`). -/
def rotR18 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3], [1], [2], [3]]
/-- Section 10 rotation system `R₁₉ = {11223, 3}` on `S²` (`atids3.tex:597`). -/
def rotR19 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 2, 3], [3]]
/-- Section 10 rotation system `R₂₀ = {1123, 2, 3}` on `S²` (`atids3.tex:599`). -/
def rotR20 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 3], [2], [3]]

/-! #### 1b. Rotation Systems on the Torus `T²` (`R₂₁..R₂₇`, `atids3.tex:606-624`) -/

/-- Section 10 rotation system `R₂₁ = Ch₅ = {1212}` on `T²` (`atids3.tex:609`). -/
def rotR21 : RotationSystem := mkOrientableRotationSystem 2 [[1, 2, 1, 2]]
/-- Section 10 rotation system `R₂₂ = Ch₆ = {123123}` on `T²` (`atids3.tex:611`). -/
def rotR22 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3, 1, 2, 3]]
/-- Section 10 rotation system `R₂₃ = {123, 123}` on `T²` (`atids3.tex:613`). -/
def rotR23 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3], [1, 2, 3]]
/-- Section 10 rotation system `R₂₄ = Ch₇ = {123132}` on `T²` (`atids3.tex:615`). -/
def rotR24 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 3, 1, 3, 2]]
/-- Section 10 rotation system `R₂₅ = {1213, 23}` on `T²` (`atids3.tex:619`). -/
def rotR25 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 1, 3], [2, 3]]
/-- Section 10 rotation system `R₂₆ = Ch₈ = {112323}` on `T²` (`atids3.tex:621`). -/
def rotR26 : RotationSystem := mkOrientableRotationSystem 3 [[1, 1, 2, 3, 2, 3]]
/-- Section 10 rotation system `R₂₇ = {12123, 3}` on `T²` (`atids3.tex:623`). -/
def rotR27 : RotationSystem := mkOrientableRotationSystem 3 [[1, 2, 1, 2, 3], [3]]

/-! #### 1c. Rotation Systems on `T² # T²` (`R₂₈..R₃₁`, `atids3.tex:630-641`) -/

/-- Section 10 rotation system `R₂₈ = Ch₉ = {12341234}` on `T² # T²` (`atids3.tex:633`). -/
def rotR28 : RotationSystem := mkOrientableRotationSystem 4 [[1, 2, 3, 4, 1, 2, 3, 4]]
/-- Section 10 rotation system `R₂₉ = Ch₁₀ = {12312434}` on `T² # T²` (`atids3.tex:635`). -/
def rotR29 : RotationSystem := mkOrientableRotationSystem 4 [[1, 2, 3, 1, 2, 4, 3, 4]]
/-- Section 10 rotation system `R₃₀ = Ch₁₁ = {12132434}` on `T² # T²` (`atids3.tex:639`). -/
def rotR30 : RotationSystem := mkOrientableRotationSystem 4 [[1, 2, 1, 3, 2, 4, 3, 4]]
/-- Section 10 rotation system `R₃₁ = Ch₁₂ = {12123434}` on `T² # T²` (`atids3.tex:641`). -/
def rotR31 : RotationSystem := mkOrientableRotationSystem 4 [[1, 2, 1, 2, 3, 4, 3, 4]]

/-! #### 1d. Rotation Systems on `ℝP²` and `Kl` (`R₃₂..R₃₈`, `atids3.tex:656-674`) -/

/-- Section 10 rotation system `R₃₂ = Ch₁₃ = {11}`, `u = {-}` on `ℝP²` (`atids3.tex:659`). -/
def rotR32 : RotationSystem := mkSignedRotationSystem 1 [[1, 1]] [false]
/-- Section 10 rotation system `R₃₃ = Ch₁₄ = {1212}`, `u = {- -}` on `ℝP²` (`atids3.tex:661`). -/
def rotR33 : RotationSystem := mkSignedRotationSystem 2 [[1, 2, 1, 2]] [false, false]
/-- Section 10 rotation system `R₃₄ = {12, 12}`, `u = {- +}` on `ℝP²` (`atids3.tex:663`). -/
def rotR34 : RotationSystem := mkSignedRotationSystem 2 [[1, 2], [1, 2]] [false, true]
/-- Section 10 rotation system `R₃₅ = Ch₁₅ = {1122}`, `u = {+ -}` on `ℝP²` (`atids3.tex:665`). -/
def rotR35 : RotationSystem := mkSignedRotationSystem 2 [[1, 1, 2, 2]] [true, false]
/-- Section 10 rotation system `R₃₆ = {112, 2}`, `u = {- +}` on `ℝP²` (`atids3.tex:667`). -/
def rotR36 : RotationSystem := mkSignedRotationSystem 2 [[1, 1, 2], [2]] [false, true]
/-- Section 10 rotation system `R₃₇ = Ch₁₆ = {1212}`, `u = {- +}` on `Kl` (`atids3.tex:672`). -/
def rotR37 : RotationSystem := mkSignedRotationSystem 2 [[1, 2, 1, 2]] [false, true]
/-- Section 10 rotation system `R₃₈ = Ch₁₇ = {1122}`, `u = {- -}` on `Kl` (`atids3.tex:674`). -/
def rotR38 : RotationSystem := mkSignedRotationSystem 2 [[1, 1, 2, 2]] [false, false]

/-- All `20` Section 10 rotation systems `R₁..R₂₀` on the sphere `S²`. -/
def sphereCatalogRotationSystems : List RotationSystem :=
  [rotR1, rotR2, rotR3, rotR4, rotR5, rotR6, rotR7, rotR8, rotR9, rotR10,
   rotR11, rotR12, rotR13, rotR14, rotR15, rotR16, rotR17, rotR18, rotR19, rotR20]

/-- All `7` Section 10 rotation systems `R₂₁..R₂₇` on the torus `T²`. -/
def torusCatalogRotationSystems : List RotationSystem :=
  [rotR21, rotR22, rotR23, rotR24, rotR25, rotR26, rotR27]

/-- All `4` Section 10 rotation systems `R₂₈..R₃₁` on the double torus `T² # T²`. -/
def doubleTorusCatalogRotationSystems : List RotationSystem :=
  [rotR28, rotR29, rotR30, rotR31]

/-- All `5` Section 10 rotation systems `R₃₂..R₃₆` on the projective plane `ℝP²`. -/
def projectivePlaneCatalogRotationSystems : List RotationSystem :=
  [rotR32, rotR33, rotR34, rotR35, rotR36]

/-- All `2` Section 10 rotation systems `R₃₇..R₃₈` on the Klein bottle `Kl`. -/
def kleinBottleCatalogRotationSystems : List RotationSystem :=
  [rotR37, rotR38]

/-- All `31` orientable Section 10 rotation systems `R₁..R₃₁` (`S²`, `T²`, `T² # T²`). -/
def orientableCatalogRotationSystems : List RotationSystem :=
  sphereCatalogRotationSystems ++ torusCatalogRotationSystems ++
    doubleTorusCatalogRotationSystems

/-- All `38` Section 10 rotation systems `R₁..R₃₈` (`atids3.tex:556-674`). -/
def allCatalogRotationSystems : List RotationSystem :=
  sphereCatalogRotationSystems ++ torusCatalogRotationSystems ++
    doubleTorusCatalogRotationSystems ++ projectivePlaneCatalogRotationSystems ++
    kleinBottleCatalogRotationSystems

theorem sphereCatalogRotationSystems_length : sphereCatalogRotationSystems.length = 20 := by rfl
theorem torusCatalogRotationSystems_length : torusCatalogRotationSystems.length = 7 := by rfl
theorem doubleTorusCatalogRotationSystems_length :
    doubleTorusCatalogRotationSystems.length = 4 := by rfl
theorem projectivePlaneCatalogRotationSystems_length :
    projectivePlaneCatalogRotationSystems.length = 5 := by rfl
theorem kleinBottleCatalogRotationSystems_length :
    kleinBottleCatalogRotationSystems.length = 2 := by rfl
theorem orientableCatalogRotationSystems_length :
    orientableCatalogRotationSystems.length = 31 := by rfl
theorem allCatalogRotationSystems_length : allCatalogRotationSystems.length = 38 := by rfl

end RotationCatalogDefs

/-! ### 2. Full Surface Classification Invariants for `R₁..R₃₈` -/

section SurfaceClassification

private def checkSurfaceClass (R : RotationSystem) (ori : Bool) (χ : ℤ) (g : ℕ) : Bool :=
  R.checkClosedSurface && R.checkConnected && (R.checkOrientable == ori) &&
    ((R.vertexCount : ℤ) - (R.edgeCount : ℤ) + (R.computeFaceCount : ℤ) == χ) &&
    ((if ori then ((2 - χ) / 2).toNat else (2 - χ).toNat) == g)

private theorem classified_of_checkSurfaceClass {R : RotationSystem} {ori : Bool} {χ : ℤ} {g : ℕ}
    (hc : checkSurfaceClass R ori χ g = true) :
    R.IsClosedSurface ∧
      ∀ (hR : R.IsClosedSurface),
        R.IsConnected hR ∧ (R.IsOrientable ↔ ori = true) ∧
          R.eulerChar hR = χ ∧ R.genus hR = g := by
  simp only [checkSurfaceClass, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨hcs, hconn⟩, hori⟩, hχ⟩, hg⟩
  have hclosed : R.IsClosedSurface := R.isClosedSurface_iff_checkClosedSurface.mpr hcs
  refine ⟨hclosed, fun hR ↦ ?_⟩
  have hori_iff : R.IsOrientable ↔ ori = true := by
    rw [R.isOrientable_iff_checkOrientable, hori]
  have heuler : R.eulerChar hR = χ := by
    rw [R.eulerChar_def, R.faceCount_eq_computeFaceCount]; exact hχ
  have hgenus : R.genus hR = g := by
    rw [R.genus_def, heuler]
    cases ori with
    | false =>
      have hn : ¬ R.IsOrientable := by simp [hori_iff]
      simpa [hn] using hg
    | true =>
      have hy : R.IsOrientable := hori_iff.mpr rfl
      simpa [hy] using hg
  exact ⟨R.isConnected_of_checkConnected hR hconn, hori_iff, heuler, hgenus⟩

private theorem sphereCatalogRotationSystems_check :
    sphereCatalogRotationSystems.all (fun R ↦ checkSurfaceClass R true 2 0) = true := by decide

private theorem torusCatalogRotationSystems_check :
    torusCatalogRotationSystems.all (fun R ↦ checkSurfaceClass R true 0 1) = true := by decide

private theorem doubleTorusCatalogRotationSystems_check :
    doubleTorusCatalogRotationSystems.all (fun R ↦ checkSurfaceClass R true (-2) 2) = true := by
  decide

private theorem projectivePlaneCatalogRotationSystems_check :
    projectivePlaneCatalogRotationSystems.all (fun R ↦ checkSurfaceClass R false 1 1) = true := by
  decide

private theorem kleinBottleCatalogRotationSystems_check :
    kleinBottleCatalogRotationSystems.all (fun R ↦ checkSurfaceClass R false 0 2) = true := by
  decide

/-- Every rotation system `R₁..R₂₀` in the `S²` catalog is a closed connected orientable surface
with Euler characteristic `χ = 2` and genus `g = 0` (`atids3.tex:556-600`). -/
theorem sphereCatalogRotationSystems_classified :
    ∀ R ∈ sphereCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      R.IsConnected hR ∧ R.IsOrientable ∧ R.eulerChar hR = 2 ∧ R.genus hR = 0 := fun R hmem hR ↦ by
  have h := (classified_of_checkSurfaceClass
    (List.all_eq_true.mp sphereCatalogRotationSystems_check R hmem)).2 hR
  exact ⟨h.1, h.2.1.mpr rfl, h.2.2.1, h.2.2.2⟩

/-- Existential classification for `R₁..R₂₀`: each entry satisfies `IsClosedSurface` together with
connectedness, orientability, `χ = 2`, and `g = 0`. -/
theorem sphereCatalogRotationSystems_exists_classified :
    ∀ R ∈ sphereCatalogRotationSystems, ∃ hR : R.IsClosedSurface,
      R.IsConnected hR ∧ R.IsOrientable ∧ R.eulerChar hR = 2 ∧ R.genus hR = 0 := fun R hmem ↦ by
  have h := classified_of_checkSurfaceClass
    (List.all_eq_true.mp sphereCatalogRotationSystems_check R hmem)
  exact ⟨h.1, sphereCatalogRotationSystems_classified R hmem h.1⟩

/-- Every rotation system `R₂₁..R₂₇` in the `T²` catalog is a closed connected orientable surface
with Euler characteristic `χ = 0` and genus `g = 1` (`atids3.tex:606-624`). -/
theorem torusCatalogRotationSystems_classified :
    ∀ R ∈ torusCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      R.IsConnected hR ∧ R.IsOrientable ∧ R.eulerChar hR = 0 ∧ R.genus hR = 1 := fun R hmem hR ↦ by
  have h := (classified_of_checkSurfaceClass
    (List.all_eq_true.mp torusCatalogRotationSystems_check R hmem)).2 hR
  exact ⟨h.1, h.2.1.mpr rfl, h.2.2.1, h.2.2.2⟩

/-- Every rotation system `R₂₈..R₃₁` in the `T² # T²` catalog is a closed connected orientable
surface with Euler characteristic `χ = -2` and genus `g = 2` (`atids3.tex:630-641`). -/
theorem doubleTorusCatalogRotationSystems_classified :
    ∀ R ∈ doubleTorusCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      R.IsConnected hR ∧ R.IsOrientable ∧ R.eulerChar hR = -2 ∧ R.genus hR = 2 :=
  fun R hmem hR ↦ by
    have h := (classified_of_checkSurfaceClass
      (List.all_eq_true.mp doubleTorusCatalogRotationSystems_check R hmem)).2 hR
    exact ⟨h.1, h.2.1.mpr rfl, h.2.2.1, h.2.2.2⟩

/-- Every rotation system `R₃₂..R₃₆` in the `ℝP²` catalog is a closed connected non-orientable
surface with Euler characteristic `χ = 1` and genus `g = 1` (`atids3.tex:656-667`). -/
theorem projectivePlaneCatalogRotationSystems_classified :
    ∀ R ∈ projectivePlaneCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      R.IsConnected hR ∧ ¬ R.IsOrientable ∧ R.eulerChar hR = 1 ∧ R.genus hR = 1 :=
  fun R hmem hR ↦ by
    have h := (classified_of_checkSurfaceClass
      (List.all_eq_true.mp projectivePlaneCatalogRotationSystems_check R hmem)).2 hR
    exact ⟨h.1, by simp [h.2.1], h.2.2.1, h.2.2.2⟩

/-- Every rotation system `R₃₇..R₃₈` in the `Kl` catalog is a closed connected non-orientable
surface with Euler characteristic `χ = 0` and genus `g = 2` (`atids3.tex:669-674`). -/
theorem kleinBottleCatalogRotationSystems_classified :
    ∀ R ∈ kleinBottleCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      R.IsConnected hR ∧ ¬ R.IsOrientable ∧ R.eulerChar hR = 0 ∧ R.genus hR = 2 :=
  fun R hmem hR ↦ by
    have h := (classified_of_checkSurfaceClass
      (List.all_eq_true.mp kleinBottleCatalogRotationSystems_check R hmem)).2 hR
    exact ⟨h.1, by simp [h.2.1], h.2.2.1, h.2.2.2⟩

/-- All `38` Section 10 rotation systems `R₁..R₃₈` satisfy `RotationSystem.IsClosedSurface`. -/
theorem allCatalogRotationSystems_isClosedSurface :
    ∀ R ∈ allCatalogRotationSystems, R.IsClosedSurface := by
  intro R hR
  simp only [allCatalogRotationSystems, List.mem_append] at hR
  rcases hR with (((h | h) | h) | h) | h
  · exact (classified_of_checkSurfaceClass
      (List.all_eq_true.mp sphereCatalogRotationSystems_check R h)).1
  · exact (classified_of_checkSurfaceClass
      (List.all_eq_true.mp torusCatalogRotationSystems_check R h)).1
  · exact (classified_of_checkSurfaceClass
      (List.all_eq_true.mp doubleTorusCatalogRotationSystems_check R h)).1
  · exact (classified_of_checkSurfaceClass
      (List.all_eq_true.mp projectivePlaneCatalogRotationSystems_check R h)).1
  · exact (classified_of_checkSurfaceClass
      (List.all_eq_true.mp kleinBottleCatalogRotationSystems_check R h)).1

/-- All `38` Section 10 rotation systems `R₁..R₃₈` are connected (`RotationSystem.IsConnected`). -/
theorem allCatalogRotationSystems_isConnected :
    ∀ R ∈ allCatalogRotationSystems, ∀ (hR : R.IsClosedSurface), R.IsConnected hR := by
  intro R hmem hR
  simp only [allCatalogRotationSystems, List.mem_append] at hmem
  rcases hmem with (((h | h) | h) | h) | h
  · exact (sphereCatalogRotationSystems_classified R h hR).1
  · exact (torusCatalogRotationSystems_classified R h hR).1
  · exact (doubleTorusCatalogRotationSystems_classified R h hR).1
  · exact (projectivePlaneCatalogRotationSystems_classified R h hR).1
  · exact (kleinBottleCatalogRotationSystems_classified R h hR).1

/-- All `31` orientable catalog rotation systems `R₁..R₃₁` have all-positive edge signs. -/
theorem orientableCatalogRotationSystems_allPositiveSigns :
    ∀ R ∈ orientableCatalogRotationSystems, R.AllPositiveSigns := by
  intro R hR
  simp only [orientableCatalogRotationSystems, sphereCatalogRotationSystems,
    torusCatalogRotationSystems, doubleTorusCatalogRotationSystems, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with ((h | h) | h)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mkOrientableRotationSystem_allPositiveSigns _ _
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mkOrientableRotationSystem_allPositiveSigns _ _
  · rcases h with rfl | rfl | rfl | rfl <;>
      exact mkOrientableRotationSystem_allPositiveSigns _ _

/-- The first `31` catalog rotation systems (`R₁..R₃₁`) are orientable. -/
theorem orientableCatalogRotationSystems_isOrientable :
    ∀ R ∈ orientableCatalogRotationSystems, R.IsOrientable := fun R hR ↦
  RotationSystem.isOrientable_of_allPositiveSigns
    (orientableCatalogRotationSystems_allPositiveSigns R hR)

/-- The last `7` catalog rotation systems (`R₃₂..R₃₈`) are non-orientable. -/
theorem nonOrientableCatalogRotationSystems_not_isOrientable :
    ∀ R ∈ projectivePlaneCatalogRotationSystems ++ kleinBottleCatalogRotationSystems,
      ¬ R.IsOrientable := by
  intro R hR
  rcases List.mem_append.mp hR with h | h
  · exact (projectivePlaneCatalogRotationSystems_classified R h
      ((classified_of_checkSurfaceClass
        (List.all_eq_true.mp projectivePlaneCatalogRotationSystems_check R h)).1)).2.1
  · exact (kleinBottleCatalogRotationSystems_classified R h
      ((classified_of_checkSurfaceClass
        (List.all_eq_true.mp kleinBottleCatalogRotationSystems_check R h)).1)).2.1

/-- Canonical `TauCeti.RibbonGraph` agreement for all `31` orientable entries `R₁..R₃₁`:
connectedness, Euler characteristic, and orientable genus match `RotationSystem` identically. -/
theorem orientableCatalogRotationSystems_toRibbonGraph :
    ∀ R ∈ orientableCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      (R.toRibbonGraph hR).IsConnected ∧
        (R.toRibbonGraph hR).eulerChar = R.eulerChar hR ∧
        (R.toRibbonGraph hR).genus = R.genus hR := fun R hmem hR ↦ by
  have hpos := orientableCatalogRotationSystems_allPositiveSigns R hmem
  have hmemAll : R ∈ allCatalogRotationSystems := by
    simp only [allCatalogRotationSystems, orientableCatalogRotationSystems,
      List.mem_append] at hmem ⊢
    tauto
  exact ⟨(R.toRibbonGraph_isConnected_iff hR).mpr
      (allCatalogRotationSystems_isConnected R hmemAll hR),
    R.toRibbonGraph_eulerChar hR hpos, R.toRibbonGraph_genus hR hpos⟩

/-- Every `S²` catalog entry `R₁..R₂₀` induces a connected `TauCeti.RibbonGraph` with `χ = 2`
and `g = 0`. -/
theorem sphereCatalogRotationSystems_toRibbonGraph :
    ∀ R ∈ sphereCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      (R.toRibbonGraph hR).IsConnected ∧ (R.toRibbonGraph hR).eulerChar = 2 ∧
        (R.toRibbonGraph hR).genus = 0 := fun R hmem hR ↦ by
  have hrg := orientableCatalogRotationSystems_toRibbonGraph R
    (List.mem_append_left _ (List.mem_append_left _ hmem)) hR
  have hcl := sphereCatalogRotationSystems_classified R hmem hR
  exact ⟨hrg.1, hrg.2.1.trans hcl.2.2.1, hrg.2.2.trans hcl.2.2.2⟩

/-- Every `T²` catalog entry `R₂₁..R₂₇` induces a connected `TauCeti.RibbonGraph` with `χ = 0`
and `g = 1`. -/
theorem torusCatalogRotationSystems_toRibbonGraph :
    ∀ R ∈ torusCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      (R.toRibbonGraph hR).IsConnected ∧ (R.toRibbonGraph hR).eulerChar = 0 ∧
        (R.toRibbonGraph hR).genus = 1 := fun R hmem hR ↦ by
  have hrg := orientableCatalogRotationSystems_toRibbonGraph R
    (List.mem_append_left _ (List.mem_append_right _ hmem)) hR
  have hcl := torusCatalogRotationSystems_classified R hmem hR
  exact ⟨hrg.1, hrg.2.1.trans hcl.2.2.1, hrg.2.2.trans hcl.2.2.2⟩

/-- Every `T² # T²` catalog entry `R₂₈..R₃₁` induces a connected `TauCeti.RibbonGraph` with
`χ = -2` and `g = 2`. -/
theorem doubleTorusCatalogRotationSystems_toRibbonGraph :
    ∀ R ∈ doubleTorusCatalogRotationSystems, ∀ (hR : R.IsClosedSurface),
      (R.toRibbonGraph hR).IsConnected ∧ (R.toRibbonGraph hR).eulerChar = -2 ∧
        (R.toRibbonGraph hR).genus = 2 := fun R hmem hR ↦ by
  have hrg := orientableCatalogRotationSystems_toRibbonGraph R
    (List.mem_append_right _ hmem) hR
  have hcl := doubleTorusCatalogRotationSystems_classified R hmem hR
  exact ⟨hrg.1, hrg.2.1.trans hcl.2.2.1, hrg.2.2.trans hcl.2.2.2⟩

end SurfaceClassification

/-! ### 3. Section 10 Chord Diagram Codes `Ch₁..Ch₁₇` & Bridges (`atids3.tex:559-674`) -/

section ChordCatalog

/-- Section 10 chord diagram code `Ch₁ = {11}` (`R₁`, `S²`, `atids3.tex:559`). -/
def chordCh1 : List ℕ := [1, 1]
/-- Section 10 chord diagram code `Ch₂ = {1122}` (`R₄`, `S²`, `atids3.tex:565`). -/
def chordCh2 : List ℕ := [1, 1, 2, 2]
/-- Section 10 chord diagram code `Ch₃ = {123321}` (`R₁₁`, `S²`, `atids3.tex:581`). -/
def chordCh3 : List ℕ := [1, 2, 3, 3, 2, 1]
/-- Section 10 chord diagram code `Ch₄ = {112233}` (`R₁₇`, `S²`, `atids3.tex:593`). -/
def chordCh4 : List ℕ := [1, 1, 2, 2, 3, 3]
/-- Section 10 chord diagram code `Ch₅ = {1212}` (`R₂₁`, `T²`, `atids3.tex:609`). -/
def chordCh5 : List ℕ := [1, 2, 1, 2]
/-- Section 10 chord diagram code `Ch₆ = {123123}` (`R₂₂`, `T²`, `atids3.tex:611`). -/
def chordCh6 : List ℕ := [1, 2, 3, 1, 2, 3]
/-- Section 10 chord diagram code `Ch₇ = {123132}` (`R₂₄`, `T²`, `atids3.tex:615`). -/
def chordCh7 : List ℕ := [1, 2, 3, 1, 3, 2]
/-- Section 10 chord diagram code `Ch₈ = {112323}` (`R₂₆`, `T²`, `atids3.tex:621`). -/
def chordCh8 : List ℕ := [1, 1, 2, 3, 2, 3]
/-- Section 10 chord diagram code `Ch₉ = {12341234}` (`R₂₈`, `T² # T²`, `atids3.tex:633`). -/
def chordCh9 : List ℕ := [1, 2, 3, 4, 1, 2, 3, 4]
/-- Section 10 chord diagram code `Ch₁₀ = {12312434}` (`R₂₉`, `T² # T²`, `atids3.tex:635`). -/
def chordCh10 : List ℕ := [1, 2, 3, 1, 2, 4, 3, 4]
/-- Section 10 chord diagram code `Ch₁₁ = {12132434}` (`R₃₀`, `T² # T²`, `atids3.tex:639`). -/
def chordCh11 : List ℕ := [1, 2, 1, 3, 2, 4, 3, 4]
/-- Section 10 chord diagram code `Ch₁₂ = {12123434}` (`R₃₁`, `T² # T²`, `atids3.tex:641`). -/
def chordCh12 : List ℕ := [1, 2, 1, 2, 3, 4, 3, 4]
/-- Section 10 chord diagram code `Ch₁₃ = {11}` (`R₃₂`, `ℝP²`, `atids3.tex:659`). -/
def chordCh13 : List ℕ := [1, 1]
/-- Section 10 chord diagram code `Ch₁₄ = {1212}` (`R₃₃`, `ℝP²`, `atids3.tex:661`). -/
def chordCh14 : List ℕ := [1, 2, 1, 2]
/-- Section 10 chord diagram code `Ch₁₅ = {1122}` (`R₃₅`, `ℝP²`, `atids3.tex:665`). -/
def chordCh15 : List ℕ := [1, 1, 2, 2]
/-- Section 10 chord diagram code `Ch₁₆ = {1212}` (`R₃₇`, `Kl`, `atids3.tex:672`). -/
def chordCh16 : List ℕ := [1, 2, 1, 2]
/-- Section 10 chord diagram code `Ch₁₇ = {1122}` (`R₃₈`, `Kl`, `atids3.tex:674`). -/
def chordCh17 : List ℕ := [1, 1, 2, 2]

/-- The `4` sphere chord diagram codes `Ch₁..Ch₄` (`R₁, R₄, R₁₁, R₁₇`). -/
def sphereCatalogChordCodes : List (ℕ × List ℕ) :=
  [(1, chordCh1), (2, chordCh2), (3, chordCh3), (3, chordCh4)]

/-- All `17` Section 10 chord diagram codes `(n, Ch_k)` (`k = 1..17`, `atids3.tex:559-674`). -/
def allCatalogChordCodes : List (ℕ × List ℕ) :=
  [(1, chordCh1), (2, chordCh2), (3, chordCh3), (3, chordCh4),
   (2, chordCh5), (3, chordCh6), (3, chordCh7), (3, chordCh8),
   (4, chordCh9), (4, chordCh10), (4, chordCh11), (4, chordCh12),
   (1, chordCh13), (2, chordCh14), (2, chordCh15), (2, chordCh16), (2, chordCh17)]

theorem allCatalogChordCodes_length : allCatalogChordCodes.length = 17 := by rfl

private theorem isValidChordCode_of_check (n : ℕ) (code : List ℕ)
    (hlen : code.length = 2 * n)
    (hall : (List.range n).all (fun k ↦ (code.filter (· = k + 1)).length == 2) = true) :
    IsValidChordCode n code := by
  refine (isValidChordCode_iff n code).mpr ⟨hlen, fun c hc1 hc2 ↦ ?_⟩
  have hcheck := List.all_eq_true.mp hall (c - 1) (List.mem_range.mpr (by omega))
  simpa only [beq_iff_eq, Nat.sub_add_cancel hc1] using hcheck

/-- Every Section 10 chord diagram code `Ch₁..Ch₁₇` satisfies `IsValidChordCode`. -/
theorem allCatalogChordCodes_isValid :
    ∀ p ∈ allCatalogChordCodes, IsValidChordCode p.1 p.2 := by
  intro p hp
  have hchk : p.2.length = 2 * p.1 ∧
      (List.range p.1).all (fun k ↦ (p.2.filter (· = k + 1)).length == 2) = true := by
    revert p hp; decide
  exact isValidChordCode_of_check p.1 p.2 hchk.1 hchk.2

/-- Every Section 10 chord diagram code `Ch₁..Ch₁₇` satisfies canonical `TauCeti.IsChordCode`. -/
theorem allCatalogChordCodes_tauCeti_isChordCode :
    ∀ p ∈ allCatalogChordCodes,
      ∃ (hlen : p.2.length = 2 * p.1) (hbnd : ∀ x ∈ p.2, 1 ≤ x ∧ x ≤ p.1),
        TauCeti.IsChordCode (chordCodeToFin p.2 hlen hbnd) := fun p hp ↦
  let hvalid := allCatalogChordCodes_isValid p hp
  ⟨((isValidChordCode_iff p.1 p.2).mp hvalid).1, mem_bounds_of_isValidChordCode hvalid,
    isChordCode_of_isValidChordCode hvalid⟩

/-- Exact pairing of the `17` one-vertex rotation systems (`R₁, R₄, R₁₁, R₁₇, R₂₁, R₂₂, R₂₄, R₂₆,
R₂₈..R₃₃, R₃₅, R₃₇, R₃₈`) with the `17` chord diagram codes `Ch₁..Ch₁₇` (`atids3.tex:403,
559-674`). -/
def oneVertexCatalogCorrespondence : List (RotationSystem × (ℕ × List ℕ)) :=
  [(rotR1, (1, chordCh1)), (rotR4, (2, chordCh2)), (rotR11, (3, chordCh3)),
   (rotR17, (3, chordCh4)), (rotR21, (2, chordCh5)), (rotR22, (3, chordCh6)),
   (rotR24, (3, chordCh7)), (rotR26, (3, chordCh8)), (rotR28, (4, chordCh9)),
   (rotR29, (4, chordCh10)), (rotR30, (4, chordCh11)), (rotR31, (4, chordCh12)),
   (rotR32, (1, chordCh13)), (rotR33, (2, chordCh14)), (rotR35, (2, chordCh15)),
   (rotR37, (2, chordCh16)), (rotR38, (2, chordCh17))]

theorem oneVertexCatalogCorrespondence_length :
    oneVertexCatalogCorrespondence.length = 17 := by rfl

theorem oneVertexCatalogCorrespondence_map_snd :
    oneVertexCatalogCorrespondence.map Prod.snd = allCatalogChordCodes := by rfl

/-- Each of the `17` catalog chord diagrams `Ch₁..Ch₁₇` is the unique vertex rotation list of its
matching 1-vertex catalog rotation system (`atids3.tex:403, 559-674`). -/
theorem oneVertexCatalogCorrespondence_spec :
    ∀ x ∈ oneVertexCatalogCorrespondence,
      x.1 ∈ allCatalogRotationSystems ∧ x.1.edgeCount = x.2.1 ∧
        x.1.vertexRotations = [x.2.2] := by
  intro x hx
  simp only [oneVertexCatalogCorrespondence, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, rfl, rfl⟩ <;>
    simp [allCatalogRotationSystems, sphereCatalogRotationSystems, torusCatalogRotationSystems,
      doubleTorusCatalogRotationSystems, projectivePlaneCatalogRotationSystems,
      kleinBottleCatalogRotationSystems]

/-- For every paired entry `(R, (n, code))` in `oneVertexCatalogCorrespondence`, the chord matching
of `R.toSignedChordDiagram` equals `matchingOfValidChordCode code`. -/
theorem oneVertexCatalogCorrespondence_matching :
    ∀ x ∈ oneVertexCatalogCorrespondence,
      ∀ (hR : x.1.IsClosedSurface) (h1 : x.1.vertexRotations.length = 1)
        (hcode : IsValidChordCode x.1.edgeCount x.2.2),
        (x.1.toSignedChordDiagram hR h1).matching = matchingOfValidChordCode x.2.2 hcode :=
  fun x hx hR _ _ ↦ by
    have hw := (oneVertexCatalogCorrespondence_spec x hx).2.2
    simpa only using x.1.toSignedChordDiagram_matching_eq_matchingOfValidChordCode hw hR

private theorem boundaryCycleCount_eq_orbitCount_of_orientable {k : ℕ} (hk : 0 < k)
    (D : SignedChordDiagram k) (hD : D.IsOrientable) :
    D.boundaryCycleCount = orbitCount (finRotate (2 * k) * D.matching.val) := by
  have hsign : ∀ p, D.sign p = true := (SignedChordDiagram.isOrientable_iff D).mp hD
  let e : (Fin (2 * k) × Bool) ≃ Fin (2 * k) ⊕ Fin (2 * k) :=
    { toFun := fun ⟨p, b⟩ ↦ if b then .inl p else .inr p
      invFun := Sum.elim (fun p ↦ (p, true)) (fun p ↦ (p, false))
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hconj : e.permCongr D.stepPerm =
      Equiv.Perm.sumCongr (D.matching.val * finRotate (2 * k))
        (D.matching.val * (finRotate (2 * k))⁻¹) := by
    ext x
    cases x <;> simp [e, Equiv.permCongr_apply, SignedChordDiagram.stepPerm_def,
      SignedChordDiagram.flagChordFlip_apply, flagArcFlip_apply, hsign, Equiv.Perm.inv_def]
  have horb : orbitCount D.stepPerm =
      orbitCount (D.matching.val * finRotate (2 * k)) +
        orbitCount (D.matching.val * (finRotate (2 * k))⁻¹) := by
    rw [← Equiv.orbitCount_permCongr e, hconj, Equiv.Perm.orbitCount_sumCongr]
  have hminv : D.matching.val⁻¹ = D.matching.val :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext D.matching.apply_apply)
  have hinv : orbitCount (D.matching.val * (finRotate (2 * k))⁻¹) =
      orbitCount (D.matching.val * finRotate (2 * k)) := by
    conv_lhs => rw [orbitCount_mul_comm, ← hminv, ← mul_inv_rev, Equiv.Perm.orbitCount_inv]
  rw [SignedChordDiagram.boundaryCycleCount_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hk)), horb, hinv, orbitCount_mul_comm]
  omega

/-- **One-Vertex Sphere Planarity Criterion (`atids3.tex:403`)**: An all-positive 1-vertex closed
rotation system `R` with `0 < R.edgeCount` and rotation word `code` defines `S²` (`χ = 2`) iff its
associated chord matching is noncrossing (`IsNoncrossingMatching`). -/
theorem RotationSystem.oneVertex_sphere_iff_isNoncrossingMatching (R : RotationSystem)
    {code : List ℕ} (hw : R.vertexRotations = [code]) (hR : R.IsClosedSurface)
    (hpos : R.AllPositiveSigns) (hm : 0 < R.edgeCount) :
    R.eulerChar hR = 2 ↔
      (matchingOfValidChordCode code
        ((R.oneVertex_isClosedSurface_iff_isValidChordCode hw hm).mp hR)).val.IsNoncrossingMatching
      := by
  have h1 : R.vertexRotations.length = 1 := by simp [hw]
  have : NeZero R.edgeCount := ⟨Nat.ne_of_gt hm⟩
  set D := R.toSignedChordDiagram hR h1
  have hDori : D.IsOrientable :=
    (R.toSignedChordDiagram_isOrientable_iff hR h1).mpr
      (R.isOrientable_of_allPositiveSigns hpos)
  have hmatch : D.matching =
      matchingOfValidChordCode code
        ((R.oneVertex_isClosedSurface_iff_isValidChordCode hw hm).mp hR) :=
    R.toSignedChordDiagram_matching_eq_matchingOfValidChordCode hw hR
  have hface : R.faceCount hR = orbitCount (finRotate (2 * R.edgeCount) * D.matching.val) := by
    rw [← R.toSignedChordDiagram_boundaryCycleCount hR h1]
    exact boundaryCycleCount_eq_orbitCount_of_orientable hm D hDori
  have hvc : R.vertexCount = 1 := h1
  rw [← hmatch, R.eulerChar_def, hvc, hface, ← niceChordDiagram_sphere_boundary_iff
    ((isNiceChordDiagram_iff D.matching.val).mpr D.matching.prop)]
  omega

private theorem noncrossing_of_sphere_oneVertex (R : RotationSystem) (code : List ℕ)
    (hw : R.vertexRotations = [code]) (hmem : R ∈ sphereCatalogRotationSystems)
    (hpos : R.AllPositiveSigns) (hm : 0 < R.edgeCount)
    (hvalid : IsValidChordCode R.edgeCount code) :
    (matchingOfValidChordCode code hvalid).val.IsNoncrossingMatching := by
  have hR : R.IsClosedSurface := allCatalogRotationSystems_isClosedSurface R (by
    simp only [allCatalogRotationSystems, List.mem_append]; tauto)
  exact (R.oneVertex_sphere_iff_isNoncrossingMatching hw hR hpos hm).mp
    (sphereCatalogRotationSystems_classified R hmem hR).2.2.1

/-- Sphere chord diagram `Ch₁ = {11}` (`R₁`) is a noncrossing matching. -/
theorem chordCh1_isNoncrossingMatching (h : IsValidChordCode 1 chordCh1) :
    (matchingOfValidChordCode chordCh1 h).val.IsNoncrossingMatching :=
  noncrossing_of_sphere_oneVertex rotR1 chordCh1 rfl (by simp [sphereCatalogRotationSystems])
    (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) h

/-- Sphere chord diagram `Ch₂ = {1122}` (`R₄`) is a noncrossing matching. -/
theorem chordCh2_isNoncrossingMatching (h : IsValidChordCode 2 chordCh2) :
    (matchingOfValidChordCode chordCh2 h).val.IsNoncrossingMatching :=
  noncrossing_of_sphere_oneVertex rotR4 chordCh2 rfl (by simp [sphereCatalogRotationSystems])
    (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) h

/-- Sphere chord diagram `Ch₃ = {123321}` (`R₁₁`) is a noncrossing matching. -/
theorem chordCh3_isNoncrossingMatching (h : IsValidChordCode 3 chordCh3) :
    (matchingOfValidChordCode chordCh3 h).val.IsNoncrossingMatching :=
  noncrossing_of_sphere_oneVertex rotR11 chordCh3 rfl (by simp [sphereCatalogRotationSystems])
    (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) h

/-- Sphere chord diagram `Ch₄ = {112233}` (`R₁₇`) is a noncrossing matching. -/
theorem chordCh4_isNoncrossingMatching (h : IsValidChordCode 3 chordCh4) :
    (matchingOfValidChordCode chordCh4 h).val.IsNoncrossingMatching :=
  noncrossing_of_sphere_oneVertex rotR17 chordCh4 rfl (by simp [sphereCatalogRotationSystems])
    (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) h

/-- All `4` sphere chord diagram codes `Ch₁..Ch₄` (`R₁, R₄, R₁₁, R₁₇`) yield noncrossing perfect
matchings (`Equiv.Perm.IsNoncrossingMatching`). -/
theorem sphereCatalogChordCodes_isNoncrossingMatching :
    ∀ p ∈ sphereCatalogChordCodes, ∀ (hp : IsValidChordCode p.1 p.2),
      (matchingOfValidChordCode p.2 hp).val.IsNoncrossingMatching := by
  intro p hp hvalid
  simp only [sphereCatalogChordCodes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact chordCh1_isNoncrossingMatching hvalid
  · exact chordCh2_isNoncrossingMatching hvalid
  · exact chordCh3_isNoncrossingMatching hvalid
  · exact chordCh4_isNoncrossingMatching hvalid

private theorem not_noncrossing_of_higherGenus_oneVertex (R : RotationSystem) (code : List ℕ)
    (hw : R.vertexRotations = [code])
    (hmem : R ∈ torusCatalogRotationSystems ∨ R ∈ doubleTorusCatalogRotationSystems)
    (hpos : R.AllPositiveSigns) (hm : 0 < R.edgeCount)
    (hvalid : IsValidChordCode R.edgeCount code) :
    ¬ (matchingOfValidChordCode code hvalid).val.IsNoncrossingMatching := by
  have hR : R.IsClosedSurface := allCatalogRotationSystems_isClosedSurface R (by
    simp only [allCatalogRotationSystems, List.mem_append]; tauto)
  have hχ : R.eulerChar hR ≠ 2 := by
    rcases hmem with ht | hd
    · have h0 := (torusCatalogRotationSystems_classified R ht hR).2.2.1; omega
    · have h2 := (doubleTorusCatalogRotationSystems_classified R hd hR).2.2.1; omega
  exact fun hnc ↦ hχ ((R.oneVertex_sphere_iff_isNoncrossingMatching hw hR hpos hm).mpr hnc)

/-- Contrast: none of the `8` higher-genus orientable chord diagrams `Ch₅..Ch₁₂` (`T²` and
`T² # T²`) is noncrossing. -/
theorem higherGenusOrientableChordCodes_not_isNoncrossingMatching :
    ∀ p ∈ [(2, chordCh5), (3, chordCh6), (3, chordCh7), (3, chordCh8),
           (4, chordCh9), (4, chordCh10), (4, chordCh11), (4, chordCh12)],
      ∀ (hp : IsValidChordCode p.1 p.2),
        ¬ (matchingOfValidChordCode p.2 hp).val.IsNoncrossingMatching := by
  intro p hp hvalid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_noncrossing_of_higherGenus_oneVertex rotR21 chordCh5 rfl
      (Or.inl (by simp [torusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR22 chordCh6 rfl
      (Or.inl (by simp [torusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR24 chordCh7 rfl
      (Or.inl (by simp [torusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR26 chordCh8 rfl
      (Or.inl (by simp [torusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR28 chordCh9 rfl
      (Or.inr (by simp [doubleTorusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR29 chordCh10 rfl
      (Or.inr (by simp [doubleTorusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR30 chordCh11 rfl
      (Or.inr (by simp [doubleTorusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid
  · exact not_noncrossing_of_higherGenus_oneVertex rotR31 chordCh12 rfl
      (Or.inr (by simp [doubleTorusCatalogRotationSystems]))
      (mkOrientableRotationSystem_allPositiveSigns _ _) (by decide) hvalid

end ChordCatalog

end Papers.arxiv_2502_09958
