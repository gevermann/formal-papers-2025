module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2502_14284.ContinuumMechanics

/-!
# Mechanical Energy, Modal Amplification Matrices, and Routh-Hurwitz Framework (Section 4.2)

Formalizes the discrete energy stability criterion (Eq. `\ref{EnergyCondtion}`), total mechanical
energy density (Eq. `\ref{Energy}`), linearized two-step system (Eqs. 341, 427), `4 × 4` companion
block recurrence `A₁ Y^{n+1} = A₀ Y^n` (Eq. `\ref{difference_system}`), scalar modal amplification
matrices for `MSBDF2` (Eq. 393) and `FEBDF2` (Eq. 433), their exact quartic characteristic
polynomials over `ℂ` and `ℝ`, the Möbius Cayley transform `ω = (z + 1) / (z - 1)`, and the general
quartic Routh-Hurwitz root-location theorem used in Section 4.2 of Terrell and Griffith
(`arXiv:2502.14284v1`).

## Formalization Notes

- Eqs. 341 and 427 (`terrell_MSBDF2_FEBDF2.tex`, lines 341, 427) print an extra `ρ₀` factor on the
  left-hand side `ρ₀ M_v V^{n+1}` only (`ρ₀` is already absorbed into `M_v`, cf. Eqs. 357, 369, and
  453); Eq. 427 also prints `K^{dev}(U^n + Δt V^{n-1})` instead of `K^{dev}(U^n + Δt V^n)` (cf.
  Eqs. 261 and 440).
- Eq. 369 omits `Δt` in block `(1, 3)` of `A₀`, and Eq. 400 prints `-2/3` instead of `-1/3` in
  entry `(1, 2)` of the scalar `MSBDF2` modal matrix. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_14284

open Complex Matrix Filter Topology

/-! ### 1. Total Mechanical Energy and Discrete Energy Stability -/

/-- Discrete energy stability criterion `E^{n+1} ≤ E^n` (Eq. `EnergyCondtion`). -/
def IsEnergyStable (E : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, E (n + 1) ≤ E n

theorem IsEnergyStable.le_initial {E : ℕ → ℝ} (hE : IsEnergyStable E) (n : ℕ) :
    E n ≤ E 0 := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact (hE k).trans ih

/-- Total mechanical energy integrand `(ρ₀ / 2)(V · V) + W^{dev}(F) + (1/2) p (J - 1)`
of Eq. (`Energy`). -/
noncomputable def mechanicalEnergyDensity (ρ₀ : ℝ) (Wdev : ℝ) (p J : ℝ) (vNormSq : ℝ) : ℝ :=
  (ρ₀ / 2) * vNormSq + Wdev + (1 / 2 : ℝ) * p * (J - 1)

/-- In the compressible quadratic model `p = κ (J - 1)`, the volumetric pressure term
`(1/2) p (J - 1)` equals the quadratic volumetric strain energy `W^{vol,q}(J; κ)` (line 331). -/
theorem half_pressure_vol_eq_quadVolEnergy (κ J : ℝ) :
    (1 / 2 : ℝ) * quadVolEnergyDeriv κ J * (J - 1) = quadVolEnergy κ J := by
  simp only [quadVolEnergyDeriv_apply, quadVolEnergy_apply]
  ring

/-- In the fully incompressible limit `J = 1`, the volumetric energy contribution vanishes
and `E ≥ 0` whenever `ρ₀ ≥ 0` and `W^{dev} ≥ 0` (Eq. `Energy`). -/
theorem mechanicalEnergyDensity_incompressible_nonneg {ρ₀ Wdev vNormSq : ℝ} (p : ℝ)
    (hρ : 0 ≤ ρ₀) (hW : 0 ≤ Wdev) (hv : 0 ≤ vNormSq) :
    0 ≤ mechanicalEnergyDensity ρ₀ Wdev p 1 vNormSq := by
  unfold mechanicalEnergyDensity
  have hkin : 0 ≤ (ρ₀ / 2) * vNormSq := mul_nonneg (div_nonneg hρ (by norm_num)) hv
  linarith

/-! ### 2. Linearized Two-Step System and `4 × 4` Companion Matrix (`\ref{difference_system}`) -/

/-- Linearized two-step `MSBDF2` recurrence (Eq. 341, omitting the typographical extra `ρ₀` factor
on the left-hand side `ρ₀ M_v V^{n+1}` since `ρ₀` is absorbed into `M_v` in Eqs. 357, 369, 453):
- `M_v V^{n+1} = (4/3) M_v V^n - (1/3) M_v V^{n-1}`
  `              - (2/3) Δt (K^{dev}(2 U^n - U^{n-1}) + K^{vol} U^{n+1})`
- `M_v U^{n+1} = (4/3) M_v U^n - (1/3) M_v U^{n-1} + (2/3) Δt M_v V^{n+1}` -/
def IsLinearMSBDF2Recurrence {m : ℕ} (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) : Prop :=
  Mv *ᵥ VNext =
    (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
      ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ ((2 : ℝ) • UCurr - UPrev) + Kvol *ᵥ UNext) ∧
  Mv *ᵥ UNext =
    (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
      ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext)

@[simp]
lemma isLinearMSBDF2Recurrence_iff {m : ℕ} (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) :
    IsLinearMSBDF2Recurrence Mv Kdev Kvol Δt VNext VCurr VPrev UNext UCurr UPrev ↔
      Mv *ᵥ VNext =
        (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
          ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ ((2 : ℝ) • UCurr - UPrev) + Kvol *ᵥ UNext) ∧
      Mv *ᵥ UNext =
        (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
          ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by
  unfold IsLinearMSBDF2Recurrence; rfl

/-- Equivalence of the linearized two-step `MSBDF2` recurrence with the `4 × 4` block matrix
system `A₁ Y^{n+1} = A₀ Y^n` of Eq. (`difference_system`) with `Y^n = [V^n, V^{n-1}, U^n, U^{n-1}]ᵀ`
(and corrected `- (4/3) Δt K^{dev}` in block `(1,3)` of `A₀`). -/
theorem linearMSBDF2_iff_companionBlockSystem {m : ℕ}
    (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) :
    IsLinearMSBDF2Recurrence Mv Kdev Kvol Δt VNext VCurr VPrev UNext UCurr UPrev ↔
      (Mv *ᵥ VNext + ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) =
        (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
          ((4 / 3 : ℝ) * Δt) • (Kdev *ᵥ UCurr) + ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ UPrev) ∧
       Mv *ᵥ VCurr = Mv *ᵥ VCurr ∧
       -((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) + Mv *ᵥ UNext =
        (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) ∧
       Mv *ᵥ UCurr = Mv *ᵥ UCurr) := by
  unfold IsLinearMSBDF2Recurrence
  simp only [and_true, true_and, Matrix.mulVec_sub, Matrix.mulVec_smul]
  constructor
  · rintro ⟨hV, hU⟩
    refine ⟨?_, ?_⟩
    · rw [hV]
      module
    · rw [hU]
      module
  · rintro ⟨hV, hU⟩
    refine ⟨?_, ?_⟩
    · calc
        Mv *ᵥ VNext =
            (Mv *ᵥ VNext + ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext)) -
              ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) := by module
        _ = ((4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
              ((4 / 3 : ℝ) * Δt) • (Kdev *ᵥ UCurr) + ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ UPrev)) -
              ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) := by rw [hV]
        _ = (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
              ((2 / 3 : ℝ) * Δt) •
                ((2 : ℝ) • (Kdev *ᵥ UCurr) - Kdev *ᵥ UPrev + Kvol *ᵥ UNext) := by
            module
    · calc
        Mv *ᵥ UNext =
            (-((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) + Mv *ᵥ UNext) +
              ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by module
        _ = (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
              ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by rw [hU]

/-- Linearized two-step `FEBDF2` recurrence (Eq. 427, omitting the typographical extra `ρ₀` on
`ρ₀ M_v V^{n+1}` and repairing `U^n + Δt V^{n-1}` to the Forward Euler predictor `U^n + Δt V^n`
of Eqs. 261 and 440; see `README.md#formalization-notes`):
- `M_v V^{n+1} = (4/3) M_v V^n - (1/3) M_v V^{n-1}`
  `              - (2/3) Δt (K^{dev}(U^n + Δt V^n) + K^{vol} U^{n+1})`
- `M_v U^{n+1} = (4/3) M_v U^n - (1/3) M_v U^{n-1} + (2/3) Δt M_v V^{n+1}` -/
def IsLinearFEBDF2Recurrence {m : ℕ} (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) : Prop :=
  Mv *ᵥ VNext =
    (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
      ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ (UCurr + Δt • VCurr) + Kvol *ᵥ UNext) ∧
  Mv *ᵥ UNext =
    (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
      ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext)

@[simp]
lemma isLinearFEBDF2Recurrence_iff {m : ℕ} (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ)
    (Δt : ℝ) (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) :
    IsLinearFEBDF2Recurrence Mv Kdev Kvol Δt VNext VCurr VPrev UNext UCurr UPrev ↔
      Mv *ᵥ VNext =
        (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
          ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ (UCurr + Δt • VCurr) + Kvol *ᵥ UNext) ∧
      Mv *ᵥ UNext =
        (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
          ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by
  unfold IsLinearFEBDF2Recurrence; rfl

/-- Equivalence of the linearized two-step `FEBDF2` recurrence with its `4 × 4` companion
block system (Section 4.2.2, Eqs. 427 & 433). -/
theorem linearFEBDF2_iff_companionBlockSystem {m : ℕ}
    (Mv Kdev Kvol : Matrix (Fin m) (Fin m) ℝ) (Δt : ℝ)
    (VNext VCurr VPrev UNext UCurr UPrev : Fin m → ℝ) :
    IsLinearFEBDF2Recurrence Mv Kdev Kvol Δt VNext VCurr VPrev UNext UCurr UPrev ↔
      (Mv *ᵥ VNext + ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) =
        ((4 / 3 : ℝ) • (Mv *ᵥ VCurr) - ((2 / 3 : ℝ) * Δt ^ 2) • (Kdev *ᵥ VCurr)) -
          (1 / 3 : ℝ) • (Mv *ᵥ VPrev) - ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ UCurr) ∧
       Mv *ᵥ VCurr = Mv *ᵥ VCurr ∧
       -((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) + Mv *ᵥ UNext =
        (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) ∧
       Mv *ᵥ UCurr = Mv *ᵥ UCurr) := by
  unfold IsLinearFEBDF2Recurrence
  simp only [and_true, true_and, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdt2 : ((2 / 3 : ℝ) * Δt) * Δt = (2 / 3 : ℝ) * Δt ^ 2 := by ring
  constructor
  · rintro ⟨hV, hU⟩
    refine ⟨?_, ?_⟩
    · rw [hV, smul_add, smul_add, smul_smul, hdt2]
      module
    · rw [hU]
      module
  · rintro ⟨hV, hU⟩
    refine ⟨?_, ?_⟩
    · calc
        Mv *ᵥ VNext =
            (Mv *ᵥ VNext + ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext)) -
              ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) := by module
        _ = (((4 / 3 : ℝ) • (Mv *ᵥ VCurr) - ((2 / 3 : ℝ) * Δt ^ 2) • (Kdev *ᵥ VCurr)) -
              (1 / 3 : ℝ) • (Mv *ᵥ VPrev) - ((2 / 3 : ℝ) * Δt) • (Kdev *ᵥ UCurr)) -
              ((2 / 3 : ℝ) * Δt) • (Kvol *ᵥ UNext) := by rw [hV]
        _ = (4 / 3 : ℝ) • (Mv *ᵥ VCurr) - (1 / 3 : ℝ) • (Mv *ᵥ VPrev) -
              ((2 / 3 : ℝ) * Δt) •
                (Kdev *ᵥ UCurr + Δt • (Kdev *ᵥ VCurr) + Kvol *ᵥ UNext) := by
            rw [smul_add, smul_add, smul_smul, hdt2]
            module
    · calc
        Mv *ᵥ UNext =
            (-((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) + Mv *ᵥ UNext) +
              ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by module
        _ = (4 / 3 : ℝ) • (Mv *ᵥ UCurr) - (1 / 3 : ℝ) • (Mv *ᵥ UPrev) +
              ((2 / 3 : ℝ) * Δt) • (Mv *ᵥ VNext) := by rw [hU]

/-! ### 3. Scalar Modal Amplification Matrices and Characteristic Polynomials -/

/-- Explicit `4 × 4` determinant expansion in terms of the 16 matrix entries. -/
lemma det_fin_four_entries {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    hs0, hs1, hs2, hv0, hv1, hv2, hv3]
  ring

/-- Left-hand `4 × 4` scalar modal matrix `M₁(Δt, c)` (Eqs. 394, 434). -/
noncomputable def scalarModalM1 (Δt c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, (2 / 3 : ℝ) * Δt * c, 0;
     0, 1, 0, 0;
     -((2 / 3 : ℝ) * Δt), 0, 1, 0;
     0, 0, 0, 1]

/-- Unscaled adjugate-like inverse factor `M₁^{adj}(Δt, c)` satisfying
`scalarModalM1 Δt c * scalarModalM1Adj Δt c = (1 + (4/9) Δt² c) • 1`. -/
noncomputable def scalarModalM1Adj (Δt c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, -((2 / 3 : ℝ) * Δt * c), 0;
     0, 1 + (4 / 9 : ℝ) * Δt ^ 2 * c, 0, 0;
     (2 / 3 : ℝ) * Δt, 0, 1, 0;
     0, 0, 0, 1 + (4 / 9 : ℝ) * Δt ^ 2 * c]

/-- Explicit inverse `M₁(Δt, c)⁻¹ = (1 + (4/9) Δt² c)⁻¹ • M₁^{adj}(Δt, c)`
for `1 + (4/9) Δt² c ≠ 0`. -/
noncomputable def scalarModalM1Inv (Δt c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 + (4 / 9 : ℝ) * Δt ^ 2 * c)⁻¹ • scalarModalM1Adj Δt c

/-- Right-hand `4 × 4` scalar modal matrix `M₀^{MS}(Δt, λ)` for `MSBDF2` (Eq. 400, with
corrected BDF2 velocity coefficient `-1/3` in entry `(1,2)`). -/
noncomputable def msbdf2ModalM0 (Δt lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(4 / 3 : ℝ), -(1 / 3 : ℝ), -(4 / 3 : ℝ) * Δt * lam, (2 / 3 : ℝ) * Δt * lam;
     1, 0, 0, 0;
     0, 0, (4 / 3 : ℝ), -(1 / 3 : ℝ);
     0, 0, 1, 0]

@[simp]
lemma msbdf2ModalM0_apply (Δt lam : ℝ) :
    msbdf2ModalM0 Δt lam =
      !![(4 / 3 : ℝ), -(1 / 3 : ℝ), -(4 / 3 : ℝ) * Δt * lam, (2 / 3 : ℝ) * Δt * lam;
         1, 0, 0, 0;
         0, 0, (4 / 3 : ℝ), -(1 / 3 : ℝ);
         0, 0, 1, 0] := by
  unfold msbdf2ModalM0; rfl

/-- Right-hand `4 × 4` scalar modal matrix `M₀^{FE}(Δt, λ)` for `FEBDF2` (Eq. 440). -/
noncomputable def febdf2ModalM0 (Δt lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 / 3 : ℝ) * (2 - Δt ^ 2 * lam), -(1 / 3 : ℝ), -(2 / 3 : ℝ) * Δt * lam, 0;
     1, 0, 0, 0;
     0, 0, (4 / 3 : ℝ), -(1 / 3 : ℝ);
     0, 0, 1, 0]

@[simp]
lemma febdf2ModalM0_apply (Δt lam : ℝ) :
    febdf2ModalM0 Δt lam =
      !![(2 / 3 : ℝ) * (2 - Δt ^ 2 * lam), -(1 / 3 : ℝ), -(2 / 3 : ℝ) * Δt * lam, 0;
         1, 0, 0, 0;
         0, 0, (4 / 3 : ℝ), -(1 / 3 : ℝ);
         0, 0, 1, 0] := by
  unfold febdf2ModalM0; rfl

/-- Scalar modal amplification matrix `G_{MS}(Δt, λ, c) = M₁(Δt, c)⁻¹ M₀^{MS}(Δt, λ)`. -/
noncomputable def msbdf2ModalAmp (Δt lam c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarModalM1Inv Δt c * msbdf2ModalM0 Δt lam

/-- Scalar modal amplification matrix `G_{FE}(Δt, λ, c) = M₁(Δt, c)⁻¹ M₀^{FE}(Δt, λ)`. -/
noncomputable def febdf2ModalAmp (Δt lam c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarModalM1Inv Δt c * febdf2ModalM0 Δt lam

/-- Determinant `det M₁(Δt, c) = 1 + (4/9) Δt² c`. -/
theorem det_scalarModalM1 (Δt c : ℝ) :
    (scalarModalM1 Δt c).det = 1 + (4 / 9 : ℝ) * Δt ^ 2 * c := by
  rw [det_fin_four_entries]
  simp [scalarModalM1]
  ring

private lemma scalarModalM1_mul_adj (Δt c : ℝ) :
    scalarModalM1 Δt c * scalarModalM1Adj Δt c =
      (1 + (4 / 9 : ℝ) * Δt ^ 2 * c) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarModalM1, scalarModalM1Adj, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

/-- `M₁(Δt, c) * M₁(Δt, c)⁻¹ = 1` whenever `1 + (4/9) Δt² c ≠ 0` (in particular for all `c ≥ 0`). -/
theorem scalarModalM1_mul_inv (Δt c : ℝ) (hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0) :
    scalarModalM1 Δt c * scalarModalM1Inv Δt c = 1 := by
  unfold scalarModalM1Inv
  rw [Matrix.mul_smul, scalarModalM1_mul_adj, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Quartic characteristic numerator polynomial of `MSBDF2` over `ℂ`:
`P_{MSBDF2}(Δt, λ, c; ω) = (ω² - (4/3)ω + 1/3)² + (4/9) Δt² ω² (c ω² + 2λ ω - λ)`. -/
noncomputable def msbdf2CharPoly (Δt lam c : ℝ) (ω : ℂ) : ℂ :=
  (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ)) ^ 2 +
    (4 / 9 : ℂ) * (Δt : ℂ) ^ 2 * ω ^ 2 * ((c : ℂ) * ω ^ 2 + 2 * (lam : ℂ) * ω - (lam : ℂ))

@[simp]
lemma msbdf2CharPoly_apply (Δt lam c : ℝ) (ω : ℂ) :
    msbdf2CharPoly Δt lam c ω =
      (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ)) ^ 2 +
        (4 / 9 : ℂ) * (Δt : ℂ) ^ 2 * ω ^ 2 *
          ((c : ℂ) * ω ^ 2 + 2 * (lam : ℂ) * ω - (lam : ℂ)) := by
  unfold msbdf2CharPoly; rfl

/-- Real-valued quartic characteristic polynomial of `MSBDF2`:
`P_{MSBDF2,ℝ}(Δt, λ, c; ω) = (ω² - (4/3)ω + 1/3)² + (4/9) Δt² ω² (c ω² + 2λ ω - λ)`. -/
noncomputable def msbdf2CharPolyReal (Δt lam c ω : ℝ) : ℝ :=
  (ω ^ 2 - (4 / 3 : ℝ) * ω + (1 / 3 : ℝ)) ^ 2 +
    (4 / 9 : ℝ) * Δt ^ 2 * ω ^ 2 * (c * ω ^ 2 + 2 * lam * ω - lam)

@[simp]
lemma msbdf2CharPolyReal_apply (Δt lam c ω : ℝ) :
    msbdf2CharPolyReal Δt lam c ω =
      (ω ^ 2 - (4 / 3 : ℝ) * ω + (1 / 3 : ℝ)) ^ 2 +
        (4 / 9 : ℝ) * Δt ^ 2 * ω ^ 2 * (c * ω ^ 2 + 2 * lam * ω - lam) := by
  unfold msbdf2CharPolyReal; rfl

/-- Quartic characteristic numerator polynomial of `FEBDF2` over `ℂ`:
`P_{FEBDF2}(Δt, λ, c; ω) = (ω² - (4/3)ω + 1/3)(ω² - (4/3)ω + 1/3 + (2/3) Δt² λ ω)`
`                          + (4/9) Δt² ω³ (c ω + λ)`. -/
noncomputable def febdf2CharPoly (Δt lam c : ℝ) (ω : ℂ) : ℂ :=
  (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ)) *
      (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ) + (2 / 3 : ℂ) * (Δt : ℂ) ^ 2 * (lam : ℂ) * ω) +
    (4 / 9 : ℂ) * (Δt : ℂ) ^ 2 * ω ^ 3 * ((c : ℂ) * ω + (lam : ℂ))

@[simp]
lemma febdf2CharPoly_apply (Δt lam c : ℝ) (ω : ℂ) :
    febdf2CharPoly Δt lam c ω =
      (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ)) *
          (ω ^ 2 - (4 / 3 : ℂ) * ω + (1 / 3 : ℂ) +
            (2 / 3 : ℂ) * (Δt : ℂ) ^ 2 * (lam : ℂ) * ω) +
        (4 / 9 : ℂ) * (Δt : ℂ) ^ 2 * ω ^ 3 * ((c : ℂ) * ω + (lam : ℂ)) := by
  unfold febdf2CharPoly; rfl

/-- Real determinant identity for `G_{MS}(Δt, λ, c)`:
`det(ω I - G_{MS}) = 0 ↔ P_{MSBDF2,ℝ}(Δt, λ, c; ω) = 0`. -/
theorem det_sub_msbdf2ModalAmp_real_eq_zero_iff (Δt lam c : ℝ)
    (hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0) (ω : ℝ) :
    (ω • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp Δt lam c).det = 0 ↔
      msbdf2CharPolyReal Δt lam c ω = 0 := by
  have hM1_mul :
      scalarModalM1 Δt c * (ω • (1 : Matrix (Fin 4) (Fin 4) ℝ) - msbdf2ModalAmp Δt lam c) =
        ω • scalarModalM1 Δt c - msbdf2ModalM0 Δt lam := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    unfold msbdf2ModalAmp
    rw [← Matrix.mul_assoc, scalarModalM1_mul_inv Δt c hd, Matrix.one_mul]
  have hdet_mul := congrArg Matrix.det hM1_mul
  rw [Matrix.det_mul, det_scalarModalM1] at hdet_mul
  have hpencil :
      (ω • scalarModalM1 Δt c - msbdf2ModalM0 Δt lam).det = msbdf2CharPolyReal Δt lam c ω := by
    rw [det_fin_four_entries]
    simp [scalarModalM1, msbdf2ModalM0, msbdf2CharPolyReal]
    ring
  rw [hpencil] at hdet_mul
  rw [← hdet_mul, mul_eq_zero, or_iff_right hd]

/-- Exact eigenvalue characteristic equation for `G_{MS}(Δt, λ, c)` over `ℂ`:
`det(ω I - G_{MS}) = 0 ↔ P_{MSBDF2}(Δt, λ, c; ω) = 0`. -/
theorem det_sub_msbdf2ModalAmp_eq_zero_iff (Δt lam c : ℝ)
    (hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0) (ω : ℂ) :
    (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 ↔
      msbdf2CharPoly Δt lam c ω = 0 := by
  have hdC : ((1 + (4 / 9 : ℝ) * Δt ^ 2 * c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hd
  have hM1_invC :
      (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) *
          (scalarModalM1Inv Δt c).map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, scalarModalM1_mul_inv Δt c hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hM1_mul :
      (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) *
          (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (msbdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)) =
        ω • (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) -
          (msbdf2ModalM0 Δt lam).map (algebraMap ℝ ℂ) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    unfold msbdf2ModalAmp
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hM1_invC, Matrix.one_mul]
  have hdet_mul := congrArg Matrix.det hM1_mul
  have hdetM1C :
      ((scalarModalM1 Δt c).map (algebraMap ℝ ℂ)).det =
        ((1 + (4 / 9 : ℝ) * Δt ^ 2 * c : ℝ) : ℂ) := by
    rw [det_fin_four_entries]
    simp [scalarModalM1]
    ring
  rw [Matrix.det_mul, hdetM1C] at hdet_mul
  have hpencil :
      (ω • (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) -
          (msbdf2ModalM0 Δt lam).map (algebraMap ℝ ℂ)).det =
        msbdf2CharPoly Δt lam c ω := by
    rw [det_fin_four_entries]
    simp [scalarModalM1, msbdf2ModalM0, msbdf2CharPoly]
    ring
  rw [hpencil] at hdet_mul
  rw [← hdet_mul, mul_eq_zero, or_iff_right hdC]

/-- Exact eigenvalue characteristic equation for `G_{FE}(Δt, λ, c)` over `ℂ`:
`det(ω I - G_{FE}) = 0 ↔ P_{FEBDF2}(Δt, λ, c; ω) = 0`. -/
theorem det_sub_febdf2ModalAmp_eq_zero_iff (Δt lam c : ℝ)
    (hd : 1 + (4 / 9 : ℝ) * Δt ^ 2 * c ≠ 0) (ω : ℂ) :
    (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (febdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)).det = 0 ↔
      febdf2CharPoly Δt lam c ω = 0 := by
  have hdC : ((1 + (4 / 9 : ℝ) * Δt ^ 2 * c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hd
  have hM1_invC :
      (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) *
          (scalarModalM1Inv Δt c).map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, scalarModalM1_mul_inv Δt c hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hM1_mul :
      (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) *
          (ω • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
            (febdf2ModalAmp Δt lam c).map (algebraMap ℝ ℂ)) =
        ω • (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) -
          (febdf2ModalM0 Δt lam).map (algebraMap ℝ ℂ) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    unfold febdf2ModalAmp
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hM1_invC, Matrix.one_mul]
  have hdet_mul := congrArg Matrix.det hM1_mul
  have hdetM1C :
      ((scalarModalM1 Δt c).map (algebraMap ℝ ℂ)).det =
        ((1 + (4 / 9 : ℝ) * Δt ^ 2 * c : ℝ) : ℂ) := by
    rw [det_fin_four_entries]
    simp [scalarModalM1]
    ring
  rw [Matrix.det_mul, hdetM1C] at hdet_mul
  have hpencil :
      (ω • (scalarModalM1 Δt c).map (algebraMap ℝ ℂ) -
          (febdf2ModalM0 Δt lam).map (algebraMap ℝ ℂ)).det =
        febdf2CharPoly Δt lam c ω := by
    rw [det_fin_four_entries]
    simp [scalarModalM1, febdf2ModalM0, febdf2CharPoly]
    ring
  rw [hpencil] at hdet_mul
  rw [← hdet_mul, mul_eq_zero, or_iff_right hdC]

/-! ### 4. Möbius Cayley Transform `ω = (z + 1) / (z - 1)` and Routh-Hurwitz Polynomials -/

/-- Cayley transform `ω = (z + 1) / (z - 1)` maps `{Re(z) < 0}` onto `{‖ω‖ < 1}` and
`{Re(z) > 0}` onto `{‖ω‖ > 1}`. -/
lemma norm_cayley_lt_one_iff {z : ℂ} (hz : z ≠ 1) :
    ‖(z + 1) / (z - 1)‖ < 1 ↔ z.re < 0 := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hsub), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> nlinarith

lemma one_lt_norm_cayley_iff {z : ℂ} (hz : z ≠ 1) :
    1 < ‖(z + 1) / (z - 1)‖ ↔ 0 < z.re := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [norm_div, one_lt_div (norm_pos_iff.mpr hsub), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> nlinarith

/-- Quartic Routh-Hurwitz polynomial `q(z) = A z⁴ + 4 A z³ + a₂ z² + a₁ z + a₀` over `ℂ`. -/
def hurwitzQuartic (A a₂ a₁ a₀ : ℝ) (z : ℂ) : ℂ :=
  (A : ℂ) * z ^ 4 + 4 * (A : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ)

@[simp]
lemma hurwitzQuartic_apply (A a₂ a₁ a₀ : ℝ) (z : ℂ) :
    hurwitzQuartic A a₂ a₁ a₀ z =
      (A : ℂ) * z ^ 4 + 4 * (A : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
  unfold hurwitzQuartic; rfl

lemma hurwitzQuartic_re (A a₂ a₁ a₀ : ℝ) (z : ℂ) :
    (hurwitzQuartic A a₂ a₁ a₀ z).re =
      A * (z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4) +
        4 * A * (z.re ^ 3 - 3 * z.re * z.im ^ 2) +
        a₂ * (z.re ^ 2 - z.im ^ 2) + a₁ * z.re + a₀ := by
  unfold hurwitzQuartic
  have hz2 : z ^ 2 = z * z := sq z
  have hz3 : z ^ 3 = z * (z * z) := by ring
  have hz4 : z ^ 4 = (z * z) * (z * z) := by ring
  rw [hz2, hz3, hz4]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

lemma hurwitzQuartic_im (A a₂ a₁ a₀ : ℝ) (z : ℂ) :
    (hurwitzQuartic A a₂ a₁ a₀ z).im =
      z.im * (4 * A * z.re ^ 3 + 12 * A * z.re ^ 2 + 2 * a₂ * z.re + a₁ -
        4 * A * (z.re + 1) * z.im ^ 2) := by
  unfold hurwitzQuartic
  have hz2 : z ^ 2 = z * z := sq z
  have hz3 : z ^ 3 = z * (z * z) := by ring
  have hz4 : z ^ 4 = (z * z) * (z * z) := by ring
  rw [hz2, hz3, hz4]
  simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Real-part Routh-Hurwitz polynomial `R(x)` obtained by eliminating `y²` from
`Re(q(x + i y)) = 0` when `Im(q(x + i y)) = 0` (`y ≠ 0`) for
`q(z) = A z⁴ + 4 A z³ + a₂ z² + a₁ z + a₀`. -/
def hurwitzElimPoly (A a₂ a₁ a₀ x : ℝ) : ℝ :=
  16 * A ^ 2 * (x + 1) ^ 2 * (A * x ^ 4 + 4 * A * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) -
    4 * A * (x + 1) * (6 * A * x ^ 2 + 12 * A * x + a₂) *
      (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) +
    A * (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) ^ 2

@[simp]
lemma hurwitzElimPoly_apply (A a₂ a₁ a₀ x : ℝ) :
    hurwitzElimPoly A a₂ a₁ a₀ x =
      16 * A ^ 2 * (x + 1) ^ 2 * (A * x ^ 4 + 4 * A * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀) -
        4 * A * (x + 1) * (6 * A * x ^ 2 + 12 * A * x + a₂) *
          (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) +
        A * (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁) ^ 2 := by
  unfold hurwitzElimPoly; rfl

lemma hurwitzElimPoly_zero (A a₂ a₁ a₀ : ℝ) :
    hurwitzElimPoly A a₂ a₁ a₀ 0 = -(A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀)) := by
  unfold hurwitzElimPoly
  ring

/-- Key Routh-Hurwitz root-location theorem for `q(z) = A z⁴ + 4 A z³ + a₂ z² + a₁ z + a₀`:
if `A > 0`, `a₀ > 0`, `a₁ > 0`, `a₂ > 4 A`, and `H₃ = A (4 a₂ a₁ - a₁² - 16 A a₀) > 0`,
then every complex root `z` of `q` has strictly negative real part `Re(z) < 0`. -/
theorem hurwitzQuartic_root_re_neg {A a₂ a₁ a₀ : ℝ}
    (hA : 0 < A) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 4 * A < a₂)
    (hH₃ : 0 < A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀))
    {z : ℂ} (hz : hurwitzQuartic A a₂ a₁ a₀ z = 0) :
    z.re < 0 := by
  by_contra hlt
  have hnonneg : 0 ≤ z.re := le_of_not_gt hlt
  set x := z.re
  set y := z.im
  have hre_eq :
      A * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
        4 * A * (x ^ 3 - 3 * x * y ^ 2) +
        a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀ = 0 := by
    have hre := congrArg Complex.re hz
    rw [hurwitzQuartic_re, Complex.zero_re] at hre
    exact hre
  have him_eq :
      y * (4 * A * (x + 1) * y ^ 2 -
        (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁)) = 0 := by
    have him := congrArg Complex.im hz
    rw [hurwitzQuartic_im, Complex.zero_im] at him
    linarith
  rcases mul_eq_zero.mp him_eq with hy0 | hu_eq
  · have hre_real : A * x ^ 4 + 4 * A * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
      rw [hy0] at hre_eq
      linarith
    have hx4 : 0 ≤ A * x ^ 4 := mul_nonneg hA.le (pow_nonneg hnonneg 4)
    have hx3 : 0 ≤ 4 * A * x ^ 3 := mul_nonneg (by positivity) (pow_nonneg hnonneg 3)
    have hx2 : 0 ≤ a₂ * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have hx1 : 0 ≤ a₁ * x := mul_nonneg ha₁.le hnonneg
    linarith
  · have hR0 : hurwitzElimPoly A a₂ a₁ a₀ x = 0 := by
      unfold hurwitzElimPoly
      linear_combination
        (16 * A ^ 2 * (x + 1) ^ 2) * hre_eq +
        (4 * A * (x + 1) * (6 * A * x ^ 2 + 12 * A * x + a₂) -
          A * (4 * A * (x + 1) * y ^ 2 + (4 * A * x ^ 3 + 12 * A * x ^ 2 + 2 * a₂ * x + a₁))) *
          hu_eq
    have hcoeff_expand :
        hurwitzElimPoly A a₂ a₁ a₀ x =
          -(64 * A ^ 3 * x ^ 6 + 384 * A ^ 3 * x ^ 5 +
            (768 * A ^ 3 + 32 * A ^ 2 * a₂) * x ^ 4 +
            (512 * A ^ 3 + 128 * A ^ 2 * a₂) * x ^ 3 +
            (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀) * x ^ 2 +
            (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀) * x +
            A * (4 * a₂ * a₁ - a₁ ^ 2 - 16 * A * a₀)) := by
      unfold hurwitzElimPoly
      ring
    have ha0_ub : 16 * A * a₀ < 4 * a₂ * a₁ - a₁ ^ 2 := by
      have hpos := (mul_pos_iff_of_pos_left hA).mp hH₃
      linarith
    have hc2 : 0 < 4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀ := by
      nlinarith [sq_nonneg (a₁ - 2 * a₂), sq_nonneg A, sq_nonneg a₂]
    have hc1 : 0 < 8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀ := by
      nlinarith [sq_nonneg (a₁ - 2 * a₂), sq_nonneg A, sq_nonneg a₂]
    have ht6 : 0 ≤ 64 * A ^ 3 * x ^ 6 := mul_nonneg (by positivity) (pow_nonneg hnonneg 6)
    have ht5 : 0 ≤ 384 * A ^ 3 * x ^ 5 := mul_nonneg (by positivity) (pow_nonneg hnonneg 5)
    have ht4 : 0 ≤ (768 * A ^ 3 + 32 * A ^ 2 * a₂) * x ^ 4 :=
      mul_nonneg (by nlinarith [sq_nonneg A]) (pow_nonneg hnonneg 4)
    have ht3 : 0 ≤ (512 * A ^ 3 + 128 * A ^ 2 * a₂) * x ^ 3 :=
      mul_nonneg (by nlinarith [sq_nonneg A]) (pow_nonneg hnonneg 3)
    have ht2 :
        0 ≤ (4 * A * a₂ ^ 2 + 128 * A ^ 2 * a₂ + 16 * A ^ 2 * a₁ - 16 * A ^ 2 * a₀) * x ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg x)
    have ht1 : 0 ≤ (8 * A * a₂ ^ 2 + 32 * A ^ 2 * a₁ - 32 * A ^ 2 * a₀) * x :=
      mul_nonneg hc1.le hnonneg
    linarith

end Papers.arxiv_2502_14284
