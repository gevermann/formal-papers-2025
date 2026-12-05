module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.MedianFilter.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FinCases

/-!
# Definitions for Structured Subsampled 2D Fourier Image Reconstruction

Core definitions and definitional API lemmas for `arXiv:2510.18045` (*Image reconstruction from
structured subsampled 2D Fourier data*, Gerlind Plonka and Anahita Riahi, *J. Fourier Anal.
Appl.*, 2026):

1. Centered index sets (`centeredIdx`, `stridedTwoIdx`, `samplingRowIdx`, `samplingRealRowIdx`,
   `stridedThreeIdx`, `stridedFourIdx`) and centered coordinate bijections (`centerShift`,
   `uncenterIdx`, `negModIdx`, `halfRowPartner`, `halfColPartner`).
2. Centered unitary 1D/2D DFT (`centeredRoot`, `centeredDFT`, `dft2D`, `idft2D`), real/imaginary
   matrix maps (`ofRealMatrix`, `rePartMatrix`, `imPartMatrix`), projection masks (`rowMaskVec`,
   `rowMaskMatrix`, `mask2DMatrix`), zero refilling (`zeroRefill`), Dirichlet kernel, Hamming
   window, and PSNR.
3. GRAPPA patterns/interpolation (`grappaWindow`, `grappaPattern`, `grappaInterp`, `grappaError`)
   and periodic SPIRiT block Toeplitz operator (`spiritMatrix`, `spiritObjective`).
4. Section 3 discrete gradient (`diffMatrix`, `tvGrad`), true and paper-stated adjoints (`tvAdj`,
   `paperClaimedTVAdj`), isotropic `ℓ₁`/`ℓ_∞` norms (`tvNorm1`, `tvNormInf`), data fidelity
   (`tvDataFidelity`), and proximal closed-form formulas (`tvProjBall`, `tvFourierProx`).
5. Section 4/5 smoothing filter (`smoothColStep`, `smoothColIter`, `smooth2DStep`), local TV
   (`localTV`, `localTV2D`), median local TV (`multisetMedian`, `mtv`, `mtv2D`), paired hybrid
   weights (`pairHybridWeight`, `unguardedPairHybridWeight`), and the hybrid iteration
   (`hybridResidual`, `hybridStep`, `hybridIter`).

## Main declarations

- `Papers.arxiv_2510_18045.centeredIdx`, `stridedTwoIdx`, `samplingRowIdx`, `centerShift`,
  `uncenterIdx`, `negModIdx`.
- `Papers.arxiv_2510_18045.centeredDFT`, `dft2D`, `idft2D`, `rowMaskVec`, `rowMaskMatrix`,
  `mask2DMatrix`, `zeroRefill`, `dirichletKernel`, `hammingWindowVec`, `psnr`.
- `Papers.arxiv_2510_18045.grappaWindow`, `grappaPattern`, `grappaInterp`, `spiritMatrix`,
  `spiritObjective`.
- `Papers.arxiv_2510_18045.diffMatrix`, `tvGrad`, `tvAdj`, `paperClaimedTVAdj`, `tvNorm1`,
  `tvNormInf`, `tvDataFidelity`, `tvProjBall`, `tvFourierProx`.
- `Papers.arxiv_2510_18045.smoothColStep`, `smoothColIter`, `localTV`, `multisetMedian`, `mtv`,
  `pairHybridWeight`, `hybridResidual`, `hybridStep`, `hybridIter`.

## Source correspondence

`IncompleteFourier_revision.tex` (`arXiv:2510.18045`):
- Section 1: index sets, (\ref{set}), (\ref{PL}), (\ref{aufgabe}), PSNR.
- Section 2: (\ref{setK}), (\ref{refill}), (\ref{interpol1})–(\ref{spiritopt}).
- Section 3: (\ref{DN}), (\ref{inf})–(\ref{FB}).
- Section 4: (\ref{lTV})–(\ref{ww}), Algorithm `\label{alghyp}`.
- Section 5: `\Lambda^{(3)}`, `\Lambda^{(4)}`, (\ref{set2}).

## Formalization Notes

See `README.md#formalization-notes`. In `Defs.lean`, `tvAdj` implements the true adjoint
`D_Nᵀ X₁ + X₂ D_M` (while `paperClaimedTVAdj` preserves the paper's `D_N X₁ + X₂ D_Mᵀ` for
refutation), and `pairHybridWeight` adds a `1 / 2` guard on `0 / 0` (while
`unguardedPairHybridWeight` preserves the unguarded division formula).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_18045

/-! ### 1. Centered Index Sets and Coordinate Bijections -/

section IndexSets

/-- One-dimensional centered index set `Λ_N`: `{-N/2, ..., N/2 - 1}` for even `N`,
`{-(N-1)/2, ..., (N-1)/2}` for odd `N`, and `∅` for `N = 0`. -/
def centeredIdx (N : ℕ) : Finset ℤ :=
  if N = 0 then ∅ else Finset.Icc (-((N / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ)

/-- Definitional expansion of `centeredIdx`. -/
theorem centeredIdx_def (N : ℕ) :
    centeredIdx N =
      if N = 0 then ∅ else Finset.Icc (-((N / 2 : ℕ) : ℤ)) (((N - 1) / 2 : ℕ) : ℤ) :=
  (rfl)

/-- Membership characterization for `centeredIdx N` when `N ≠ 0`. -/
@[simp]
theorem mem_centeredIdx_iff {N : ℕ} (hN : N ≠ 0) {k : ℤ} :
    k ∈ centeredIdx N ↔ (-((N / 2 : ℕ) : ℤ)) ≤ k ∧ k ≤ (((N - 1) / 2 : ℕ) : ℤ) := by
  simp [centeredIdx_def, hN, Finset.mem_Icc]

/-- Strided every-second index set `Λ_K^(2) = {-K + 1, -K + 3, ..., K - 1}`. -/
def stridedTwoIdx (K : ℕ) : Finset ℤ :=
  (Finset.range K).image fun i : ℕ ↦ 2 * (i : ℤ) - (K : ℤ) + 1

/-- Definitional expansion of `stridedTwoIdx`. -/
theorem stridedTwoIdx_def (K : ℕ) :
    stridedTwoIdx K = (Finset.range K).image fun i : ℕ ↦ 2 * (i : ℤ) - (K : ℤ) + 1 :=
  (rfl)

/-- Structured row sampling index set `Λ = Λ_L ∪ Λ_K^(2)`. -/
def samplingRowIdx (L K : ℕ) : Finset ℤ :=
  centeredIdx L ∪ stridedTwoIdx K

/-- Definitional expansion of `samplingRowIdx`. -/
theorem samplingRowIdx_def (L K : ℕ) :
    samplingRowIdx L K = centeredIdx L ∪ stridedTwoIdx K :=
  (rfl)

/-- Membership characterization for `samplingRowIdx`. -/
@[simp]
theorem mem_samplingRowIdx_iff {L K : ℕ} {k : ℤ} :
    k ∈ samplingRowIdx L K ↔ k ∈ centeredIdx L ∨ k ∈ stridedTwoIdx K :=
  Finset.mem_union

/-- Half-spectrum row index set `Λ' = {0, ..., (L - 1) / 2} ∪ {1, 3, ..., K - 1}`. -/
def samplingRealRowIdx (L K : ℕ) : Finset ℤ :=
  (if L = 0 then ∅ else Finset.Icc 0 (((L - 1) / 2 : ℕ) : ℤ)) ∪
    ((Finset.range (K / 2)).image fun i : ℕ ↦ 2 * (i : ℤ) + 1)

/-- Definitional expansion of `samplingRealRowIdx`. -/
theorem samplingRealRowIdx_def (L K : ℕ) :
    samplingRealRowIdx L K =
      (if L = 0 then ∅ else Finset.Icc 0 (((L - 1) / 2 : ℕ) : ℤ)) ∪
        ((Finset.range (K / 2)).image fun i : ℕ ↦ 2 * (i : ℤ) + 1) :=
  (rfl)

/-- Every-third index set `Λ_K^(3) = {-3κ + 2, ..., -1, 2, ..., 3κ - 1}` with `K = 2κ`. -/
def stridedThreeIdx (κ : ℕ) : Finset ℤ :=
  (Finset.Ico (-(κ : ℤ)) (κ : ℤ)).image fun i ↦ 3 * i + 2

/-- Definitional expansion of `stridedThreeIdx`. -/
theorem stridedThreeIdx_def (κ : ℕ) :
    stridedThreeIdx κ = (Finset.Ico (-(κ : ℤ)) (κ : ℤ)).image fun i ↦ 3 * i + 2 :=
  (rfl)

/-- Generalized step-3 sampling row index set `Λ^(3) = Λ_L ∪ Λ_K^(3)`. -/
def samplingRowIdxThree (L κ : ℕ) : Finset ℤ :=
  centeredIdx L ∪ stridedThreeIdx κ

/-- Definitional expansion of `samplingRowIdxThree`. -/
theorem samplingRowIdxThree_def (L κ : ℕ) :
    samplingRowIdxThree L κ = centeredIdx L ∪ stridedThreeIdx κ :=
  (rfl)

/-- Every-fourth index set `Λ_K^(4) = {-4κ - 1, ..., -1, 3, ..., 4κ - 1}` with `K = 2κ + 1`. -/
def stridedFourIdx (κ : ℕ) : Finset ℤ :=
  (Finset.Ico (-(κ : ℤ) - 1) (κ : ℤ)).image fun i ↦ 4 * i + 3

/-- Definitional expansion of `stridedFourIdx`. -/
theorem stridedFourIdx_def (κ : ℕ) :
    stridedFourIdx κ = (Finset.Ico (-(κ : ℤ) - 1) (κ : ℤ)).image fun i ↦ 4 * i + 3 :=
  (rfl)

/-- Generalized step-4 sampling row index set `Λ^(4) = Λ_L ∪ Λ_K^(4)`. -/
def samplingRowIdxFour (L κ : ℕ) : Finset ℤ :=
  centeredIdx L ∪ stridedFourIdx κ

/-- Definitional expansion of `samplingRowIdxFour`. -/
theorem samplingRowIdxFour_def (L κ : ℕ) :
    samplingRowIdxFour L κ = centeredIdx L ∪ stridedFourIdx κ :=
  (rfl)

/-- Map `i : Fin N` to its centered integer coordinate `i - ⌊N / 2⌋ ∈ Λ_N`. -/
def centerShift (N : ℕ) (i : Fin N) : ℤ :=
  (i : ℤ) - ((N / 2 : ℕ) : ℤ)

/-- Definitional expansion of `centerShift`. -/
theorem centerShift_def (N : ℕ) (i : Fin N) :
    centerShift N i = (i : ℤ) - ((N / 2 : ℕ) : ℤ) :=
  (rfl)

/-- Evaluation formula for `centerShift`. -/
theorem centerShift_apply (N : ℕ) (i : Fin N) :
    centerShift N i = (i : ℤ) - ((N / 2 : ℕ) : ℤ) :=
  (rfl)

/-- Every `centerShift N i` belongs to `centeredIdx N`. -/
@[simp]
theorem centerShift_mem_centeredIdx {N : ℕ} (i : Fin N) :
    centerShift N i ∈ centeredIdx N := by
  have hN : N ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
  rw [mem_centeredIdx_iff hN, centerShift_apply]
  have hi := i.isLt
  omega

/-- `centerShift N` is injective on `Fin N`. -/
theorem centerShift_injective (N : ℕ) : Function.Injective (centerShift N) := by
  intro i j hij
  simp only [centerShift_apply] at hij
  exact Fin.ext (by omega)

/-- Fold an arbitrary integer coordinate modulo `N` back into `Fin N` around the centered shift. -/
def uncenterIdx (N : ℕ) [NeZero N] (k : ℤ) : Fin N :=
  ⟨((k + ((N / 2 : ℕ) : ℤ)) % (N : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
    have hlt := Int.emod_lt_of_pos (k + ((N / 2 : ℕ) : ℤ)) hpos
    have hnn := Int.emod_nonneg (k + ((N / 2 : ℕ) : ℤ)) hpos.ne'
    omega⟩

/-- Definitional expansion of `uncenterIdx`. -/
theorem uncenterIdx_def (N : ℕ) [NeZero N] (k : ℤ) :
    (uncenterIdx N k : ℕ) = ((k + ((N / 2 : ℕ) : ℤ)) % (N : ℤ)).toNat :=
  (rfl)

/-- `uncenterIdx N` is left-inverse to `centerShift N`. -/
@[simp]
theorem uncenterIdx_centerShift (N : ℕ) [NeZero N] (i : Fin N) :
    uncenterIdx N (centerShift N i) = i := by
  ext
  simp only [uncenterIdx_def, centerShift_apply, sub_add_cancel]
  have hi := i.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- `centerShift N` is left-inverse to `uncenterIdx N` on `centeredIdx N`. -/
theorem centerShift_uncenterIdx_of_mem {N : ℕ} [NeZero N] {k : ℤ} (hk : k ∈ centeredIdx N) :
    centerShift N (uncenterIdx N k) = k := by
  rw [mem_centeredIdx_iff (NeZero.ne N)] at hk
  have hdiv : N / 2 + (N - 1) / 2 + 1 = N := by
    have := NeZero.pos N
    omega
  simp only [centerShift_apply, uncenterIdx_def]
  have hlt1 : 0 ≤ k + ((N / 2 : ℕ) : ℤ) := by omega
  have hlt2 : k + ((N / 2 : ℕ) : ℤ) < (N : ℤ) := by omega
  rw [Int.emod_eq_of_lt hlt1 hlt2, Int.toNat_of_nonneg hlt1]
  omega

/-- Negation modulo `N` in centered coordinates on `Fin N`. -/
def negModIdx (N : ℕ) [NeZero N] (i : Fin N) : Fin N :=
  uncenterIdx N (-centerShift N i)

/-- Definitional expansion of `negModIdx`. -/
theorem negModIdx_def (N : ℕ) [NeZero N] (i : Fin N) :
    negModIdx N i = uncenterIdx N (-centerShift N i) :=
  (rfl)

/-- `negModIdx N` is an involution on `Fin N`. -/
@[simp]
theorem negModIdx_negModIdx (N : ℕ) [NeZero N] (i : Fin N) :
    negModIdx N (negModIdx N i) = i := by
  ext
  have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  simp only [negModIdx_def, uncenterIdx_def, centerShift_apply]
  set c : ℤ := ((N / 2 : ℕ) : ℤ)
  set x : ℤ := -((i : ℤ) - c) + c
  have h0 : ((x % (N : ℤ)).toNat : ℤ) = x % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x hpos.ne')
  rw [h0]
  have hneg : (-(x % (N : ℤ) - c) + c) % (N : ℤ) = (-(x - c) + c) % (N : ℤ) :=
    ((Int.mod_modEq x (N : ℤ)).sub_right c).neg.add_right c
  have hring : -(x - c) + c = (i : ℤ) := by dsimp [x]; ring
  have hi := i.isLt
  rw [hneg, hring, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Row-half partner `(k₁ ± n, k₂)` for `N = 2 * n`. -/
def halfRowPartner (n M : ℕ) (p : Fin (2 * n) × Fin M) : Fin (2 * n) × Fin M :=
  (⟨if p.1.1 < n then p.1.1 + n else p.1.1 - n, by
    have hp := p.1.isLt; split_ifs <;> omega⟩, p.2)

/-- Definitional expansion of `halfRowPartner`. -/
theorem halfRowPartner_def (n M : ℕ) (p : Fin (2 * n) × Fin M) :
    halfRowPartner n M p =
      (⟨if p.1.1 < n then p.1.1 + n else p.1.1 - n, by
        have hp := p.1.isLt; split_ifs <;> omega⟩, p.2) :=
  (rfl)

/-- Column-half partner `(k₁, k₂ ± m)` for `M = 2 * m`. -/
def halfColPartner (N m : ℕ) (p : Fin N × Fin (2 * m)) : Fin N × Fin (2 * m) :=
  (p.1, ⟨if p.2.1 < m then p.2.1 + m else p.2.1 - m, by
    have hp := p.2.isLt; split_ifs <;> omega⟩)

/-- Definitional expansion of `halfColPartner`. -/
theorem halfColPartner_def (N m : ℕ) (p : Fin N × Fin (2 * m)) :
    halfColPartner N m p =
      (p.1, ⟨if p.2.1 < m then p.2.1 + m else p.2.1 - m, by
        have hp := p.2.isLt; split_ifs <;> omega⟩) :=
  (rfl)

end IndexSets

/-! ### 2. Centered Unitary 2D DFT, Masks, Zero Refilling, and PSNR -/

section FourierAndMasks

/-- Primitive root of unity `ω_N = exp (-2πi / N)`. -/
noncomputable def centeredRoot (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional expansion of `centeredRoot`. -/
theorem centeredRoot_def (N : ℕ) :
    centeredRoot N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) :=
  (rfl)

/-- Centered unitary DFT matrix `F_N ∈ ℂ^{N × N}` with `(j, k)` entry
`(√N)⁻¹ exp(-2πi (centerShift N j)(centerShift N k) / N)`. -/
noncomputable def centeredDFT (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k : Fin N ↦
    ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (centerShift N j : ℂ) *
        (centerShift N k : ℂ) / (N : ℂ))

/-- Definitional expansion of `centeredDFT`. -/
theorem centeredDFT_def (N : ℕ) :
    centeredDFT N = Matrix.of fun j k : Fin N ↦
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (centerShift N j : ℂ) *
          (centerShift N k : ℂ) / (N : ℂ)) :=
  (rfl)

/-- Entry formula for `centeredDFT`. -/
@[simp]
theorem centeredDFT_apply (N : ℕ) (j k : Fin N) :
    centeredDFT N j k =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (centerShift N j : ℂ) *
          (centerShift N k : ℂ) / (N : ℂ)) :=
  (rfl)

/-- Centered 2D discrete Fourier transform `Â = F_N A F_M`. -/
noncomputable def dft2D {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  centeredDFT N * A * centeredDFT M

/-- Definitional expansion of `dft2D`. -/
theorem dft2D_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    dft2D A = centeredDFT N * A * centeredDFT M :=
  (rfl)

/-- Centered 2D inverse discrete Fourier transform `F_Nᴴ B F_Mᴴ`. -/
noncomputable def idft2D {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  (centeredDFT N)ᴴ * B * (centeredDFT M)ᴴ

/-- Definitional expansion of `idft2D`. -/
theorem idft2D_def {N M : ℕ} (B : Matrix (Fin N) (Fin M) ℂ) :
    idft2D B = (centeredDFT N)ᴴ * B * (centeredDFT M)ᴴ :=
  (rfl)

/-- Embed a real matrix into `Matrix (Fin N) (Fin M) ℂ`. -/
def ofRealMatrix {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℂ :=
  A.map Complex.ofReal

/-- Definitional expansion of `ofRealMatrix`. -/
theorem ofRealMatrix_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ofRealMatrix A = A.map Complex.ofReal :=
  (rfl)

/-- Entry formula for `ofRealMatrix`. -/
@[simp]
theorem ofRealMatrix_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    ofRealMatrix A i j = (A i j : ℂ) :=
  (rfl)

/-- Entrywise real part of a complex matrix. -/
def rePartMatrix {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℝ :=
  A.map Complex.re

/-- Entry formula for `rePartMatrix`. -/
@[simp]
theorem rePartMatrix_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) (i : Fin N) (j : Fin M) :
    rePartMatrix A i j = (A i j).re :=
  (rfl)

/-- Entrywise imaginary part of a complex matrix. -/
def imPartMatrix {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℝ :=
  A.map Complex.im

/-- Entry formula for `imPartMatrix`. -/
@[simp]
theorem imPartMatrix_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) (i : Fin N) (j : Fin M) :
    imPartMatrix A i j = (A i j).im :=
  (rfl)

/-- Indicator vector `p^(S) ∈ ℝ^N` for centered row coordinates belonging to `S : Finset ℤ`. -/
def rowMaskVec {N : ℕ} (S : Finset ℤ) : Fin N → ℝ :=
  fun i ↦ if centerShift N i ∈ S then 1 else 0

/-- Definitional expansion of `rowMaskVec`. -/
theorem rowMaskVec_def {N : ℕ} (S : Finset ℤ) :
    rowMaskVec (N := N) S = fun i ↦ if centerShift N i ∈ S then 1 else 0 :=
  (rfl)

/-- Entry formula for `rowMaskVec`. -/
@[simp]
theorem rowMaskVec_apply {N : ℕ} (S : Finset ℤ) (i : Fin N) :
    rowMaskVec S i = if centerShift N i ∈ S then 1 else 0 :=
  (rfl)

/-- Row projection mask matrix `P^(S) = p^(S) 1ᵀ ∈ ℝ^{N × M}`. -/
def rowMaskMatrix {N M : ℕ} (S : Finset ℤ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i _ ↦ rowMaskVec S i

/-- Definitional expansion of `rowMaskMatrix`. -/
theorem rowMaskMatrix_def {N M : ℕ} (S : Finset ℤ) :
    rowMaskMatrix (N := N) (M := M) S = Matrix.of fun i _ ↦ rowMaskVec S i :=
  (rfl)

/-- Entry formula for `rowMaskMatrix`. -/
@[simp]
theorem rowMaskMatrix_apply {N M : ℕ} (S : Finset ℤ) (i : Fin N) (j : Fin M) :
    rowMaskMatrix S i j = rowMaskVec S i :=
  (rfl)

/-- Separable 2D sampling mask matrix `P^(S₁ × S₂) ∈ ℝ^{N × M}`. -/
def mask2DMatrix {N M : ℕ} (S₁ S₂ : Finset ℤ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if centerShift N i ∈ S₁ ∧ centerShift M j ∈ S₂ then 1 else 0

/-- Definitional expansion of `mask2DMatrix`. -/
theorem mask2DMatrix_def {N M : ℕ} (S₁ S₂ : Finset ℤ) :
    mask2DMatrix (N := N) (M := M) S₁ S₂ =
      Matrix.of fun i j ↦ if centerShift N i ∈ S₁ ∧ centerShift M j ∈ S₂ then 1 else 0 :=
  (rfl)

/-- Entry formula for `mask2DMatrix`. -/
@[simp]
theorem mask2DMatrix_apply {N M : ℕ} (S₁ S₂ : Finset ℤ) (i : Fin N) (j : Fin M) :
    mask2DMatrix S₁ S₂ i j = if centerShift N i ∈ S₁ ∧ centerShift M j ∈ S₂ then 1 else 0 :=
  (rfl)

/-- Zero-refilling reconstruction `A_tilde^(z) = F_N⁻¹ (P^(S) ⊙ Â) F_M⁻¹`. -/
noncomputable def zeroRefill {N M : ℕ} (S : Finset ℤ) (A : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  idft2D (ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A)

/-- Definitional expansion of `zeroRefill`. -/
theorem zeroRefill_def {N M : ℕ} (S : Finset ℤ) (A : Matrix (Fin N) (Fin M) ℂ) :
    zeroRefill S A = idft2D (ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A) :=
  (rfl)

/-- Dirichlet kernel `D_l(ω) = ∑_{j = -l}^l exp(i ω j)`. -/
noncomputable def dirichletKernel (l : ℕ) (ω : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), Complex.exp (Complex.I * (ω : ℂ) * (j : ℂ))

/-- Definitional expansion of `dirichletKernel`. -/
theorem dirichletKernel_def (l : ℕ) (ω : ℝ) :
    dirichletKernel l ω =
      ∑ j ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), Complex.exp (Complex.I * (ω : ℂ) * (j : ℂ)) :=
  (rfl)

/-- Centered Hamming window `p^(Ham)` supported on `{-l, ..., l}`. -/
noncomputable def hammingWindowVec (N l : ℕ) : Fin N → ℝ :=
  fun i ↦
    if (centerShift N i).natAbs ≤ l then
      if l = 0 then 1
      else 0.54 + 0.46 * Real.cos (2 * Real.pi * (centerShift N i : ℝ) / (2 * (l : ℝ)))
    else 0

/-- Definitional expansion of `hammingWindowVec`. -/
theorem hammingWindowVec_def (N l : ℕ) :
    hammingWindowVec N l = fun i ↦
      if (centerShift N i).natAbs ≤ l then
        if l = 0 then 1
        else 0.54 + 0.46 * Real.cos (2 * Real.pi * (centerShift N i : ℝ) / (2 * (l : ℝ)))
      else 0 :=
  (rfl)

/-- Peak signal-to-noise ratio `PSNR = 10 log₁₀ (N M / ‖A_tilde - A‖_2^2)` (guarded at `0`). -/
noncomputable def psnr {N M : ℕ} (A_tilde A : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  let errSq := ∑ i : Fin N, ∑ j : Fin M, ‖A_tilde i j - A i j‖ ^ 2
  if errSq = 0 then 0 else 10 * Real.logb 10 (((N : ℝ) * (M : ℝ)) / errSq)

/-- Definitional expansion of `psnr`. -/
theorem psnr_def {N M : ℕ} (A_tilde A : Matrix (Fin N) (Fin M) ℂ) :
    psnr A_tilde A =
      let errSq := ∑ i : Fin N, ∑ j : Fin M, ‖A_tilde i j - A i j‖ ^ 2
      if errSq = 0 then 0 else 10 * Real.logb 10 (((N : ℝ) * (M : ℝ)) / errSq) :=
  (rfl)

end FourierAndMasks

/-! ### 3. GRAPPA and SPIRiT Interpolation Operators -/

section GrappaAndSpirit

/-- Centered GRAPPA local window `N = {-p₁, ..., p₁} × {-p₂, ..., p₂}`. -/
def grappaWindow (p₁ p₂ : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(p₁ : ℤ)) (p₁ : ℤ) ×ˢ Finset.Icc (-(p₂ : ℤ)) (p₂ : ℤ)

/-- Definitional expansion of `grappaWindow`. -/
theorem grappaWindow_def (p₁ p₂ : ℕ) :
    grappaWindow p₁ p₂ =
      Finset.Icc (-(p₁ : ℤ)) (p₁ : ℤ) ×ˢ Finset.Icc (-(p₂ : ℤ)) (p₂ : ℤ) :=
  (rfl)

/-- Location-dependent acquired neighborhood pattern `P(ν) = {j ∈ N | ν + j ∈ S × Λ_M}`. -/
def grappaPattern (S : Finset ℤ) (M p₁ p₂ : ℕ) (ν : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (grappaWindow p₁ p₂).filter fun j ↦ ν.1 + j.1 ∈ S ∧ ν.2 + j.2 ∈ centeredIdx M

/-- Definitional expansion of `grappaPattern`. -/
theorem grappaPattern_def (S : Finset ℤ) (M p₁ p₂ : ℕ) (ν : ℤ × ℤ) :
    grappaPattern S M p₁ p₂ ν =
      (grappaWindow p₁ p₂).filter fun j ↦ ν.1 + j.1 ∈ S ∧ ν.2 + j.2 ∈ centeredIdx M :=
  (rfl)

/-- Local GRAPPA interpolation value `∑_{j ∈ P} g_j Â_{ν + j}` at `ν` (for `ν + P ⊆ Λ_{N,M}`). -/
def grappaInterp {N M : ℕ} [NeZero N] [NeZero M] (P : Finset (ℤ × ℤ))
    (g : ℤ × ℤ → ℂ) (Ahat : Matrix (Fin N) (Fin M) ℂ) (ν : ℤ × ℤ) : ℂ :=
  ∑ j ∈ P,
    if ν.1 + j.1 ∈ centeredIdx N ∧ ν.2 + j.2 ∈ centeredIdx M then
      g j * Ahat (uncenterIdx N (ν.1 + j.1)) (uncenterIdx M (ν.2 + j.2))
    else 0

/-- Definitional expansion of `grappaInterp`. -/
theorem grappaInterp_def {N M : ℕ} [NeZero N] [NeZero M] (P : Finset (ℤ × ℤ))
    (g : ℤ × ℤ → ℂ) (Ahat : Matrix (Fin N) (Fin M) ℂ) (ν : ℤ × ℤ) :
    grappaInterp P g Ahat ν =
      ∑ j ∈ P,
        if ν.1 + j.1 ∈ centeredIdx N ∧ ν.2 + j.2 ∈ centeredIdx M then
          g j * Ahat (uncenterIdx N (ν.1 + j.1)) (uncenterIdx M (ν.2 + j.2))
        else 0 :=
  (rfl)

/-- Calibration least-squares error over low-pass windows `ν + P ⊆ Λ_L × Λ_M`. -/
noncomputable def grappaCalibError {N M : ℕ} [NeZero N] [NeZero M] (L : ℕ)
    (P : Finset (ℤ × ℤ)) (Ahat : Matrix (Fin N) (Fin M) ℂ) (g : ℤ × ℤ → ℂ) : ℝ :=
  ∑ ν ∈ (centeredIdx L ×ˢ centeredIdx M).filter (fun ν ↦
      (∀ j ∈ P, ν.1 + j.1 ∈ centeredIdx L ∧ ν.2 + j.2 ∈ centeredIdx M) ∧
      ν.1 ∈ centeredIdx N ∧ ν.2 ∈ centeredIdx M),
    ‖Ahat (uncenterIdx N ν.1) (uncenterIdx M ν.2) - grappaInterp P g Ahat ν‖ ^ 2

/-- Definitional expansion of `grappaCalibError`. -/
theorem grappaCalibError_def {N M : ℕ} [NeZero N] [NeZero M] (L : ℕ)
    (P : Finset (ℤ × ℤ)) (Ahat : Matrix (Fin N) (Fin M) ℂ) (g : ℤ × ℤ → ℂ) :
    grappaCalibError L P Ahat g =
      ∑ ν ∈ (centeredIdx L ×ˢ centeredIdx M).filter (fun ν ↦
          (∀ j ∈ P, ν.1 + j.1 ∈ centeredIdx L ∧ ν.2 + j.2 ∈ centeredIdx M) ∧
          ν.1 ∈ centeredIdx N ∧ ν.2 ∈ centeredIdx M),
        ‖Ahat (uncenterIdx N ν.1) (uncenterIdx M ν.2) - grappaInterp P g Ahat ν‖ ^ 2 :=
  (rfl)

/-- Centered integer representative modulo `N` in `centeredIdx N`. -/
def centeredMod (N : ℕ) [NeZero N] (k : ℤ) : ℤ :=
  centerShift N (uncenterIdx N k)

/-- Definitional expansion of `centeredMod`. -/
theorem centeredMod_def (N : ℕ) [NeZero N] (k : ℤ) :
    centeredMod N k = centerShift N (uncenterIdx N k) :=
  (rfl)

/-- Periodic SPIRiT block circulant/Toeplitz matrix `G ∈ ℂ^{(M × N) × (M × N)}` matching
`Matrix.vec` column-major indexing `(col, row)`. -/
def spiritMatrix (N M : ℕ) [NeZero N] [NeZero M] (g : ℤ × ℤ → ℂ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.of fun ν j ↦
    g (centeredMod N (centerShift N j.2 - centerShift N ν.2),
       centeredMod M (centerShift M j.1 - centerShift M ν.1))

/-- Definitional expansion of `spiritMatrix`. -/
theorem spiritMatrix_def (N M : ℕ) [NeZero N] [NeZero M] (g : ℤ × ℤ → ℂ) :
    spiritMatrix N M g = Matrix.of fun ν j ↦
      g (centeredMod N (centerShift N j.2 - centerShift N ν.2),
         centeredMod M (centerShift M j.1 - centerShift M ν.1)) :=
  (rfl)

/-- Entry formula for `spiritMatrix`. -/
@[simp]
theorem spiritMatrix_apply (N M : ℕ) [NeZero N] [NeZero M] (g : ℤ × ℤ → ℂ)
    (ν j : Fin M × Fin N) :
    spiritMatrix N M g ν j =
      g (centeredMod N (centerShift N j.2 - centerShift N ν.2),
         centeredMod M (centerShift M j.1 - centerShift M ν.1)) :=
  (rfl)

/-- SPIRiT objective `‖P ⊙ (Xhat - Â)‖_F^2 + λ ‖(G - I) vec(Xhat)‖_2^2`. -/
noncomputable def spiritObjective {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Ahat Xhat : Matrix (Fin N) (Fin M) ℂ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin M, ‖(P i j : ℂ) * (Xhat i j - Ahat i j)‖ ^ 2) +
    lam * ∑ idx : Fin M × Fin N, ‖((G - 1) *ᵥ Xhat.vec) idx‖ ^ 2

/-- Definitional expansion of `spiritObjective`. -/
theorem spiritObjective_def {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (G : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (Ahat Xhat : Matrix (Fin N) (Fin M) ℂ) :
    spiritObjective lam P G Ahat Xhat =
      (∑ i : Fin N, ∑ j : Fin M, ‖(P i j : ℂ) * (Xhat i j - Ahat i j)‖ ^ 2) +
        lam * ∑ idx : Fin M × Fin N, ‖((G - 1) *ᵥ Xhat.vec) idx‖ ^ 2 :=
  (rfl)

end GrappaAndSpirit

/-! ### 4. Section 3 Discrete Gradient, True Adjoint, TV Norms, and Proximal Operators -/

section TotalVariationDefs

/-- Forward difference matrix `D_N ∈ ℝ^{N × N}` with `-1` on diagonal `0..N-2`, `+1` on the
superdiagonal, and a zero last row. -/
def diffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) + 1 < N then
      if j = i then -1 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
    else 0

/-- Definitional expansion of `diffMatrix`. -/
theorem diffMatrix_def (N : ℕ) :
    diffMatrix N = Matrix.of fun i j : Fin N ↦
      if (i : ℕ) + 1 < N then
        if j = i then -1 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
      else 0 :=
  (rfl)

/-- Entry formula for `diffMatrix`. -/
@[simp]
theorem diffMatrix_apply (N : ℕ) (i j : Fin N) :
    diffMatrix N i j =
      if (i : ℕ) + 1 < N then
        if j = i then -1 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
      else 0 :=
  (rfl)

/-- Discrete gradient `∇(A) = (D_N A, A D_Mᵀ)`. -/
def tvGrad {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ :=
  (diffMatrix N * A, A * (diffMatrix M)ᵀ)

/-- Definitional expansion of `tvGrad`. -/
theorem tvGrad_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    tvGrad A = (diffMatrix N * A, A * (diffMatrix M)ᵀ) :=
  (rfl)

/-- First block `(∇A)₁ = D_N A` of `tvGrad`. -/
@[simp]
theorem tvGrad_fst {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    (tvGrad A).1 = diffMatrix N * A :=
  (rfl)

/-- Second block `(∇A)₂ = A D_Mᵀ` of `tvGrad`. -/
@[simp]
theorem tvGrad_snd {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    (tvGrad A).2 = A * (diffMatrix M)ᵀ :=
  (rfl)

/-- True Frobenius adjoint `∇*(X₁, X₂) = D_Nᵀ X₁ + X₂ D_M` of `tvGrad`. -/
def tvAdj {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  (diffMatrix N)ᵀ * X₁ + X₂ * diffMatrix M

/-- Definitional expansion of `tvAdj`. -/
theorem tvAdj_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvAdj X₁ X₂ = (diffMatrix N)ᵀ * X₁ + X₂ * diffMatrix M :=
  (rfl)

/-- Paper's stated formula `D_N X₁ + X₂ D_Mᵀ` (documents the erratum at L751/L839). -/
def paperClaimedTVAdj {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  diffMatrix N * X₁ + X₂ * (diffMatrix M)ᵀ

/-- Definitional expansion of `paperClaimedTVAdj`. -/
theorem paperClaimedTVAdj_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    paperClaimedTVAdj X₁ X₂ = diffMatrix N * X₁ + X₂ * (diffMatrix M)ᵀ :=
  (rfl)

/-- Isotropic discrete total-variation `ℓ₁` norm `∑_{k} √(X₁(k)^2 + X₂(k)^2)`. -/
noncomputable def tvNorm1 {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2)

/-- Definitional expansion of `tvNorm1`. -/
theorem tvNorm1_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvNorm1 X₁ X₂ = ∑ i : Fin N, ∑ j : Fin M, Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2) :=
  (rfl)

/-- Dual isotropic `ℓ_∞` norm `max_{k} √(X₁(k)^2 + X₂(k)^2)` (returning `0` on empty grids). -/
noncomputable def tvNormInf {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  if h : 0 < N ∧ 0 < M then
    Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
      fun p : Fin N × Fin M ↦ Real.sqrt ((X₁ p.1 p.2) ^ 2 + (X₂ p.1 p.2) ^ 2)
  else 0

/-- Definitional expansion of `tvNormInf`. -/
theorem tvNormInf_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvNormInf X₁ X₂ =
      if h : 0 < N ∧ 0 < M then
        Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
          fun p : Fin N × Fin M ↦ Real.sqrt ((X₁ p.1 p.2) ^ 2 + (X₂ p.1 p.2) ^ 2)
      else 0 :=
  (rfl)

/-- Fourier data-fidelity functional `G(Z) = (λ / 2) ∑_{i,j} ‖P_{i,j} (Ẑ_{i,j} - Â_{i,j})‖^2`. -/
noncomputable def tvDataFidelity {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  (lam / 2) * ∑ i : Fin N, ∑ j : Fin M,
    ‖(P i j : ℂ) * (dft2D (ofRealMatrix Z) i j - Ahat i j)‖ ^ 2

/-- Definitional expansion of `tvDataFidelity`. -/
theorem tvDataFidelity_def {N M : ℕ} (lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℝ) :
    tvDataFidelity lam P Ahat Z =
      (lam / 2) * ∑ i : Fin N, ∑ j : Fin M,
        ‖(P i j : ℂ) * (dft2D (ofRealMatrix Z) i j - Ahat i j)‖ ^ 2 :=
  (rfl)

/-- Pixelwise projection onto the isotropic `ℓ_∞` unit ball `{Y | tvNormInf Y₁ Y₂ ≤ 1}`. -/
noncomputable def tvProjBall {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ × Matrix (Fin N) (Fin M) ℝ :=
  (Matrix.of fun i j ↦ X₁ i j / max 1 (Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2)),
   Matrix.of fun i j ↦ X₂ i j / max 1 (Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2)))

/-- Definitional expansion of `tvProjBall`. -/
theorem tvProjBall_def {N M : ℕ} (X₁ X₂ : Matrix (Fin N) (Fin M) ℝ) :
    tvProjBall X₁ X₂ =
      (Matrix.of fun i j ↦ X₁ i j / max 1 (Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2)),
       Matrix.of fun i j ↦ X₂ i j / max 1 (Real.sqrt ((X₁ i j) ^ 2 + (X₂ i j) ^ 2))) :=
  (rfl)

/-- Fourier-domain closed-form proximal step `F_N⁻¹ ((Z_hat + τλ P ⊙ A_hat) / (1 + τλ P)) F_M⁻¹`. -/
noncomputable def tvFourierProx {N M : ℕ} (τ lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  let Zhat := dft2D (ofRealMatrix Z)
  let Q := Matrix.of fun i j ↦
    (Zhat i j + ((τ * lam * P i j : ℝ) : ℂ) * Ahat i j) /
      ((1 + τ * lam * P i j : ℝ) : ℂ)
  rePartMatrix (idft2D Q)

/-- Definitional expansion of `tvFourierProx`. -/
theorem tvFourierProx_def {N M : ℕ} (τ lam : ℝ) (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat : Matrix (Fin N) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℝ) :
    tvFourierProx τ lam P Ahat Z =
      rePartMatrix (idft2D (Matrix.of fun i j ↦
        (dft2D (ofRealMatrix Z) i j + ((τ * lam * P i j : ℝ) : ℂ) * Ahat i j) /
          ((1 + τ * lam * P i j : ℝ) : ℂ))) :=
  (rfl)

end TotalVariationDefs

/-! ### 5. Section 4 and 5 Smoothing, Local TV, MTV, Weights, and Hybrid Iteration -/

section HybridDefs

/-- One columnwise 1D `[1, 2, 1]/4` smoothing step with Neumann boundary `[3, 1]/4`. -/
noncomputable def smoothColStep {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if hN : N ≤ 1 then A i j
    else if h0 : (i : ℕ) = 0 then
      (3 * A i j + A ⟨1, by omega⟩ j) / 4
    else if hlast : (i : ℕ) + 1 = N then
      (A ⟨(i : ℕ) - 1, by omega⟩ j + 3 * A i j) / 4
    else
      (A ⟨(i : ℕ) - 1, by omega⟩ j + 2 * A i j + A ⟨(i : ℕ) + 1, by omega⟩ j) / 4

/-- Definitional expansion of `smoothColStep`. -/
theorem smoothColStep_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    smoothColStep A = Matrix.of fun i j ↦
      if hN : N ≤ 1 then A i j
      else if h0 : (i : ℕ) = 0 then
        (3 * A i j + A ⟨1, by omega⟩ j) / 4
      else if hlast : (i : ℕ) + 1 = N then
        (A ⟨(i : ℕ) - 1, by omega⟩ j + 3 * A i j) / 4
      else
        (A ⟨(i : ℕ) - 1, by omega⟩ j + 2 * A i j + A ⟨(i : ℕ) + 1, by omega⟩ j) / 4 :=
  (rfl)

/-- Iterated columnwise smoothing `N_s` times. -/
noncomputable def smoothColIter {N M : ℕ} (Ns : ℕ) (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  smoothColStep^[Ns] A

/-- Definitional expansion of `smoothColIter`. -/
theorem smoothColIter_def {N M : ℕ} (Ns : ℕ) (A : Matrix (Fin N) (Fin M) ℝ) :
    smoothColIter Ns A = smoothColStep^[Ns] A :=
  (rfl)

/-- Symmetric 2D smoothing step applying column smoothing followed by row smoothing. -/
noncomputable def smooth2DStep {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  (smoothColStep (smoothColStep A)ᵀ)ᵀ

/-- Definitional expansion of `smooth2DStep`. -/
theorem smooth2DStep_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    smooth2DStep A = (smoothColStep (smoothColStep A)ᵀ)ᵀ :=
  (rfl)

/-- Zero-padded integer-coordinate lookup on a matrix `A : Matrix (Fin N) (Fin M) ℝ`. -/
def gridVal {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (r c : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < (N : ℤ) then
    if hc : 0 ≤ c ∧ c < (M : ℤ) then
      A ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
    else 0
  else 0

/-- Definitional expansion of `gridVal`. -/
theorem gridVal_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (r c : ℤ) :
    gridVal A r c =
      if hr : 0 ≤ r ∧ r < (N : ℤ) then
        if hc : 0 ≤ c ∧ c < (M : ℤ) then
          A ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
        else 0
      else 0 :=
  (rfl)

/-- Local total variation `TV^(loc)(i, j)` with boundary clipping to valid grid neighbors. -/
noncomputable def localTV {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) : ℝ :=
  let hTerm := ∑ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
    if 0 ≤ (j : ℤ) - d₂ ∧ (j : ℤ) - d₂ < (M : ℤ) then
      |A i j - gridVal A (i : ℤ) ((j : ℤ) - d₂)|
    else 0
  let vTerm := ∑ d₁ ∈ Finset.Icc (-1 : ℤ) 2, ∑ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
    if (0 ≤ (i : ℤ) - d₁ ∧ (i : ℤ) - d₁ < (N : ℤ)) ∧
        (0 ≤ (i : ℤ) - d₁ + 1 ∧ (i : ℤ) - d₁ + 1 < (N : ℤ)) ∧
        (0 ≤ (j : ℤ) - d₂ ∧ (j : ℤ) - d₂ < (M : ℤ)) then
      |gridVal A ((i : ℤ) - d₁ + 1) ((j : ℤ) - d₂) -
        gridVal A ((i : ℤ) - d₁) ((j : ℤ) - d₂)|
    else 0
  hTerm + vTerm

/-- Definitional expansion of `localTV`. -/
theorem localTV_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    localTV A i j =
      (∑ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
        if 0 ≤ (j : ℤ) - d₂ ∧ (j : ℤ) - d₂ < (M : ℤ) then
          |A i j - gridVal A (i : ℤ) ((j : ℤ) - d₂)|
        else 0) +
      (∑ d₁ ∈ Finset.Icc (-1 : ℤ) 2, ∑ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
        if (0 ≤ (i : ℤ) - d₁ ∧ (i : ℤ) - d₁ < (N : ℤ)) ∧
            (0 ≤ (i : ℤ) - d₁ + 1 ∧ (i : ℤ) - d₁ + 1 < (N : ℤ)) ∧
            (0 ≤ (j : ℤ) - d₂ ∧ (j : ℤ) - d₂ < (M : ℤ)) then
          |gridVal A ((i : ℤ) - d₁ + 1) ((j : ℤ) - d₂) -
            gridVal A ((i : ℤ) - d₁) ((j : ℤ) - d₂)|
        else 0) :=
  (rfl)

/-- Symmetric 2D local total variation `TV^(loc)(i, j) + TV^(loc)(j, i)` on `Aᵀ`. -/
noncomputable def localTV2D {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    ℝ :=
  localTV A i j + localTV Aᵀ j i

/-- Definitional expansion of `localTV2D`. -/
theorem localTV2D_def {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    localTV2D A i j = localTV A i j + localTV Aᵀ j i :=
  (rfl)

/-- Sample median of a real multiset `m`, averaging the two middle sorted entries when nonempty. -/
noncomputable def multisetMedian (m : Multiset ℝ) : ℝ :=
  let s := m.sort (· ≤ ·)
  if h : s.length = 0 then 0
  else
    let h1 : (s.length - 1) / 2 < s.length := by omega
    let h2 : s.length / 2 < s.length := by omega
    (s[(s.length - 1) / 2]'h1 + s[s.length / 2]'h2) / 2

/-- Definitional expansion of `multisetMedian`. -/
theorem multisetMedian_def (m : Multiset ℝ) :
    multisetMedian m =
      let s := m.sort (· ≤ ·)
      if h : s.length = 0 then 0
      else
        let h1 : (s.length - 1) / 2 < s.length := by omega
        let h2 : s.length / 2 < s.length := by omega
        (s[(s.length - 1) / 2]'h1 + s[s.length / 2]'h2) / 2 :=
  (rfl)

/-- Clipped grid window `[-(γ₁), γ₁] × [-(γ₂), γ₂]` shifted to `(i, j)`. -/
def clippedWindow (N M γ₁ γ₂ : ℕ) (i : Fin N) (j : Fin M) : Finset (Fin N × Fin M) :=
  Finset.univ.filter fun q : Fin N × Fin M ↦
    |(q.1 : ℤ) - (i : ℤ)| ≤ (γ₁ : ℤ) ∧ |(q.2 : ℤ) - (j : ℤ)| ≤ (γ₂ : ℤ)

/-- Definitional expansion of `clippedWindow`. -/
theorem clippedWindow_def (N M γ₁ γ₂ : ℕ) (i : Fin N) (j : Fin M) :
    clippedWindow N M γ₁ γ₂ i j =
      Finset.univ.filter fun q : Fin N × Fin M ↦
        |(q.1 : ℤ) - (i : ℤ)| ≤ (γ₁ : ℤ) ∧ |(q.2 : ℤ) - (j : ℤ)| ≤ (γ₂ : ℤ) :=
  (rfl)

/-- Median local total variation `MTV(i, j)` over `clippedWindow N M γ₁ γ₂ i j`. -/
noncomputable def mtv {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : ℝ :=
  multisetMedian ((clippedWindow N M γ₁ γ₂ i j).val.map fun q ↦ localTV A q.1 q.2)

/-- Definitional expansion of `mtv`. -/
theorem mtv_def {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    mtv γ₁ γ₂ A i j =
      multisetMedian ((clippedWindow N M γ₁ γ₂ i j).val.map fun q ↦ localTV A q.1 q.2) :=
  (rfl)

/-- Symmetric 2D median local total variation over `clippedWindow`. -/
noncomputable def mtv2D {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : ℝ :=
  multisetMedian ((clippedWindow N M γ₁ γ₂ i j).val.map fun q ↦ localTV2D A q.1 q.2)

/-- Definitional expansion of `mtv2D`. -/
theorem mtv2D_def {N M : ℕ} (γ₁ γ₂ : ℕ) (A : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    mtv2D γ₁ γ₂ A i j =
      multisetMedian ((clippedWindow N M γ₁ γ₂ i j).val.map fun q ↦ localTV2D A q.1 q.2) :=
  (rfl)

/-- Guarded hybrid weight matrix `W` comparing `Mval(p)` with `Mval(partner p)`, returning `1 / 2`
when both vanish. -/
noncomputable def pairHybridWeight {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M) (ε : ℝ)
    (Mval : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    let a := Mval i j
    let b := Mval (partner (i, j)).1 (partner (i, j)).2
    if (3 / 2 : ℝ) * |b| < |a| then 1 - ε
    else if (3 / 2 : ℝ) * |a| < |b| then ε
    else if a + b = 0 then (1 / 2 : ℝ) else a / (a + b)

/-- Definitional expansion of `pairHybridWeight`. -/
theorem pairHybridWeight_def {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M) (ε : ℝ)
    (Mval : Matrix (Fin N) (Fin M) ℝ) :
    pairHybridWeight partner ε Mval = Matrix.of fun i j ↦
      let a := Mval i j
      let b := Mval (partner (i, j)).1 (partner (i, j)).2
      if (3 / 2 : ℝ) * |b| < |a| then 1 - ε
      else if (3 / 2 : ℝ) * |a| < |b| then ε
      else if a + b = 0 then (1 / 2 : ℝ) else a / (a + b) :=
  (rfl)

/-- Entry formula for `pairHybridWeight`. -/
@[simp]
theorem pairHybridWeight_apply {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M) (ε : ℝ)
    (Mval : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (j : Fin M) :
    pairHybridWeight partner ε Mval i j =
      let a := Mval i j
      let b := Mval (partner (i, j)).1 (partner (i, j)).2
      if (3 / 2 : ℝ) * |b| < |a| then 1 - ε
      else if (3 / 2 : ℝ) * |a| < |b| then ε
      else if a + b = 0 then (1 / 2 : ℝ) else a / (a + b) :=
  (rfl)

/-- Paper's unguarded hybrid weight formula (for recording the `0 / 0 = 0` discrepancy at L907). -/
noncomputable def unguardedPairHybridWeight {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M)
    (ε : ℝ) (Mval : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    let a := Mval i j
    let b := Mval (partner (i, j)).1 (partner (i, j)).2
    if (3 / 2 : ℝ) * |b| < |a| then 1 - ε
    else if (3 / 2 : ℝ) * |a| < |b| then ε
    else a / (a + b)

/-- Definitional expansion of `unguardedPairHybridWeight`. -/
theorem unguardedPairHybridWeight_def {N M : ℕ} (partner : Fin N × Fin M → Fin N × Fin M)
    (ε : ℝ) (Mval : Matrix (Fin N) (Fin M) ℝ) :
    unguardedPairHybridWeight partner ε Mval = Matrix.of fun i j ↦
      let a := Mval i j
      let b := Mval (partner (i, j)).1 (partner (i, j)).2
      if (3 / 2 : ℝ) * |b| < |a| then 1 - ε
      else if (3 / 2 : ℝ) * |a| < |b| then ε
      else a / (a + b) :=
  (rfl)

/-- Spatial-domain Fourier residual `R = F_N⁻¹ (P ⊙ (Â - F_N X F_M)) F_M⁻¹`. -/
noncomputable def hybridResidual {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat X : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  idft2D (ofRealMatrix P ⊙ (Ahat - dft2D X))

/-- Definitional expansion of `hybridResidual`. -/
theorem hybridResidual_def {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (Ahat X : Matrix (Fin N) (Fin M) ℂ) :
    hybridResidual P Ahat X = idft2D (ofRealMatrix P ⊙ (Ahat - dft2D X)) :=
  (rfl)

/-- Single iteration step `X ↦ X + μ W ⊙ R(X)` of the hybrid algorithm. -/
noncomputable def hybridStep {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  X + (μ : ℂ) • (ofRealMatrix W ⊙ hybridResidual P Ahat X)

/-- Definitional expansion of `hybridStep`. -/
theorem hybridStep_def {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X : Matrix (Fin N) (Fin M) ℂ) :
    hybridStep P W μ Ahat X = X + (μ : ℂ) • (ofRealMatrix W ⊙ hybridResidual P Ahat X) :=
  (rfl)

/-- Hybrid iteration sequence `A_tilde^(k)` starting from `X₀`. -/
noncomputable def hybridIter {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (k : ℕ) : Matrix (Fin N) (Fin M) ℂ :=
  (hybridStep P W μ Ahat)^[k] X₀

/-- Definitional expansion of `hybridIter`. -/
theorem hybridIter_def {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (k : ℕ) :
    hybridIter P W μ Ahat X₀ k = (hybridStep P W μ Ahat)^[k] X₀ :=
  (rfl)

/-- Zero-step evaluation of `hybridIter`. -/
@[simp]
theorem hybridIter_zero {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) :
    hybridIter P W μ Ahat X₀ 0 = X₀ :=
  (rfl)

/-- Step recurrence for `hybridIter`. -/
theorem hybridIter_succ {N M : ℕ} (P W : Matrix (Fin N) (Fin M) ℝ) (μ : ℝ)
    (Ahat X₀ : Matrix (Fin N) (Fin M) ℂ) (k : ℕ) :
    hybridIter P W μ Ahat X₀ (k + 1) =
      hybridStep P W μ Ahat (hybridIter P W μ Ahat X₀ k) :=
  Function.iterate_succ_apply' _ k X₀

end HybridDefs

end Papers.arxiv_2510_18045
