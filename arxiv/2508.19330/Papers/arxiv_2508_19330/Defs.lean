module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Definitions for Thermodynamics of a Boundary Impurity in a 1D Superconductor

This module defines the mathematical structures and functions for the chiral Gross–Neveu
boundary-impurity model and its Thermodynamic Bethe Ansatz (TBA) across all four impurity phases
(Kondo, YSR I, YSR II, and unscreened local moment), as well as the fixed-particle-number sector.

## Main declarations

- Couplings, RG-invariant parameters, phases, mass gap, and YSR bound-state energy:
  `runningBulkParam`, `runningBoundaryParam`, `rgInvariantSq`, `ImpurityPhase`, `IsKondoParam`,
  `IsYSRIPhase`, `IsYSRIIPhase`, `IsUnscreenedPhase`, `massGapAtan`, `massGapSinh`, `ysrEnergy`.
- Bethe Ansatz Equations (BAE), boundary roots/strings, Takahashi strings, and tower fractions:
  `baeRatio`, `baePair`, `baeScatteringPair`, `SatisfiesChargeBAE`, `SatisfiesSpinBAE`,
  `SatisfiesSpinBAETower2`, `SatisfiesSpinBAETower3`, `totalSpinZ`, `fermionicParity`,
  `boundaryRoot`, `boundaryRootPos`, `boundaryString`, `boundaryStringLength`,
  `takahashiStringRoot`, `SatisfiesStringHypothesis`,
  `towerFraction1`, `towerFraction2`, `towerFraction3`.
- Fourier-space root densities and two-hole spinon dispersion:
  `fourierRhoKondo`, `fourierRhoU`, `fourierRhoB`, `fourierRhoUTilde`, `twoHoleEnergy`,
  `spinonDispersion`.
- TBA kernels, integral operators, Yang–Yang functionals, and TBA equations:
  `phaseShift`, `stringPhaseShift`, `cauchyKernel`, `bracketOp`, `takahashiKernel`,
  `takahashiKernelComplex`, `takahashiOp`, `yangYangKernel`, `takahashiOpAKernel`,
  `stringStringKernel`, `takahashiOpA`, `SatisfiesPreTBA`, `SatisfiesTBA`,
  `SatisfiesTBABoundaryCond`, `yangYangEntropyTerm`, `yangYangEntropy`, `yangYangFreeEnergy`.
- Tower impurity free energies, partition-sum impurity free energy, impurity entropy, and
  Kondo low-temperature scales:
  `shiftedSechKernel`, `kondoImpurityFreeEnergyReal`, `kondoImpurityFreeEnergyImag`,
  `ysrITower1FreeEnergy`, `ysrITower2FreeEnergy`, `splitTower1FreeEnergy`,
  `splitTower2FreeEnergy`, `splitTower3FreeEnergy`, `fixedNYsrITower1FreeEnergy`,
  `fixedNYsrITower2FreeEnergy`, `fixedNYsrIITower1FreeEnergy`, `fixedNYsrIITower2FreeEnergy`,
  `fixedNYsrIITower3FreeEnergy`, `multiTowerFreeEnergy`, `impurityEntropy`, `kondoTemp`,
  `kondoAsympIntegral`, `kondoCorrectionFreeEnergy`, `impuritySpecificHeat`.

## Source correspondence

- `main.tex`, Eqs. (2)--(14) and Sections S.1--S.4.

## Formalization notes

- Literal equation discrepancies in `main.tex` are proved via counterexamples and paired
  with sharp repaired identities in downstream modules (`BetheRoots`, `TBAEquations`,
  `ErrataProofs`), documented in `Papers/arxiv_2508_19330/README.md`.
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2508_19330

/-! ### Couplings, RG Invariant, Phases, and Bound-State Scales -/

/-- Bulk running parameter $b(g) = (4 - g^2)/(8g)$ in the chiral Gross–Neveu model. -/
def runningBulkParam (g : ℝ) : ℝ :=
  (4 - g ^ 2) / (8 * g)

theorem runningBulkParam_def (g : ℝ) :
    runningBulkParam g = (4 - g ^ 2) / (8 * g) := by rfl

/-- Boundary running parameter $c(J) = 2J / (1 - 3J^2/4)$. -/
def runningBoundaryParam (J : ℝ) : ℝ :=
  2 * J / (1 - 3 * J ^ 2 / 4)

theorem runningBoundaryParam_def (J : ℝ) :
    runningBoundaryParam J = 2 * J / (1 - 3 * J ^ 2 / 4) := by rfl

/-- Squared RG-invariant boundary parameter $d^2 = b^2 - 2b/c - 1$. -/
def rgInvariantSq (b c : ℝ) : ℝ :=
  b ^ 2 - 2 * b / c - 1

theorem rgInvariantSq_def (b c : ℝ) :
    rgInvariantSq b c = b ^ 2 - 2 * b / c - 1 := by rfl

/-- The four boundary impurity phases of the one-dimensional superconductor model. -/
inductive ImpurityPhase : Type
  | kondo
  | ysrI
  | ysrII
  | unscreened
  deriving DecidableEq, Repr

/-- Predicate for the Kondo phase: $d \in \mathbb{R}$ or $d = i\delta$ with $\delta \in [0, 1/2)$.
-/
def IsKondoParam (d : ℂ) : Prop :=
  d.im = 0 ∨ (d.re = 0 ∧ 0 ≤ d.im ∧ d.im < 1 / 2)

@[simp]
theorem isKondoParam_iff (d : ℂ) :
    IsKondoParam d ↔ d.im = 0 ∨ (d.re = 0 ∧ 0 ≤ d.im ∧ d.im < 1 / 2) := Iff.rfl

/-- Predicate for YSR phase I: $1/2 < \delta < 1$. -/
def IsYSRIPhase (δ : ℝ) : Prop :=
  1 / 2 < δ ∧ δ < 1

@[simp]
theorem isYSRIPhase_iff (δ : ℝ) : IsYSRIPhase δ ↔ 1 / 2 < δ ∧ δ < 1 := Iff.rfl

/-- Predicate for YSR phase II: $1 < \delta < 3/2$. -/
def IsYSRIIPhase (δ : ℝ) : Prop :=
  1 < δ ∧ δ < 3 / 2

@[simp]
theorem isYSRIIPhase_iff (δ : ℝ) : IsYSRIIPhase δ ↔ 1 < δ ∧ δ < 3 / 2 := Iff.rfl

/-- Predicate for the unscreened local-moment phase: $3/2 < \delta$. -/
def IsUnscreenedPhase (δ : ℝ) : Prop :=
  3 / 2 < δ

@[simp]
theorem isUnscreenedPhase_iff (δ : ℝ) : IsUnscreenedPhase δ ↔ 3 / 2 < δ := Iff.rfl

/-- Mass gap formula $m = D \arctan(1 / \sinh(\pi b))$ from the inline formula at `main.tex:469`. -/
def massGapAtan (D b : ℝ) : ℝ :=
  D * Real.arctan (1 / Real.sinh (Real.pi * b))

theorem massGapAtan_def (D b : ℝ) :
    massGapAtan D b = D * Real.arctan (1 / Real.sinh (Real.pi * b)) := by rfl

/-- Mass gap formula $m = D \sinh(1 / \sinh(\pi b))$ from `main.tex:137`. -/
def massGapSinh (D b : ℝ) : ℝ :=
  D * Real.sinh (1 / Real.sinh (Real.pi * b))

theorem massGapSinh_def (D b : ℝ) :
    massGapSinh D b = D * Real.sinh (1 / Real.sinh (Real.pi * b)) := by rfl

/-- Energy of the single-particle Yu–Shiba–Rusinov bound mode $E_\delta = -m \sin(\pi \delta)$. -/
def ysrEnergy (m δ : ℝ) : ℝ :=
  -m * Real.sin (Real.pi * δ)

theorem ysrEnergy_def (m δ : ℝ) :
    ysrEnergy m δ = -m * Real.sin (Real.pi * δ) := by rfl

/-- Fundamental imaginary boundary root $\lambda_\delta = i(1/2 - \delta)$ (`main.tex:431`). -/
def boundaryRoot (δ : ℝ) : ℂ :=
  Complex.I * ((1 / 2 : ℂ) - (δ : ℂ))

theorem boundaryRoot_def (δ : ℝ) :
    boundaryRoot δ = Complex.I * ((1 / 2 : ℂ) - (δ : ℂ)) := by rfl

/-- Opposite-sign convention for the boundary root $\lambda_\delta^+ = i(\delta - 1/2)$
(`main.tex:153`). -/
def boundaryRootPos (δ : ℝ) : ℂ :=
  Complex.I * ((δ : ℂ) - (1 / 2 : ℂ))

theorem boundaryRootPos_def (δ : ℝ) :
    boundaryRootPos δ = Complex.I * ((δ : ℂ) - (1 / 2 : ℂ)) := by rfl

/-- Higher-order boundary string $\lambda_{\delta,\ell} = \lambda_\delta + i\ell$ (`main.tex:429`).
-/
def boundaryString (δ : ℝ) (l : ℕ) : ℂ :=
  boundaryRoot δ + Complex.I * (l : ℂ)

theorem boundaryString_def (δ : ℝ) (l : ℕ) :
    boundaryString δ l = boundaryRoot δ + Complex.I * (l : ℂ) := by rfl

/-- Length $p = \lfloor \delta + 1/2 \rfloor$ of the boundary string (`main.tex:153`). -/
def boundaryStringLength (δ : ℝ) : ℤ :=
  Int.floor (δ + 1 / 2)

theorem boundaryStringLength_def (δ : ℝ) :
    boundaryStringLength δ = Int.floor (δ + 1 / 2) := by rfl

/-! ### Bethe Ansatz Equations, Takahashi Strings, and Tower Fractions -/

/-- Fundamental rational scattering factor $(z + i a)/(z - i a)$. -/
def baeRatio (z a : ℂ) : ℂ :=
  (z + Complex.I * a) / (z - Complex.I * a)

theorem baeRatio_def (z a : ℂ) :
    baeRatio z a = (z + Complex.I * a) / (z - Complex.I * a) := by rfl

/-- Doubled open-boundary scattering factor
$\prod_{\upsilon = \pm} \frac{z + \upsilon a + i/2}{z + \upsilon a - i/2}$. -/
def baePair (z a : ℂ) : ℂ :=
  baeRatio (z + a) (1 / 2) * baeRatio (z - a) (1 / 2)

theorem baePair_def (z a : ℂ) :
    baePair z a = baeRatio (z + a) (1 / 2) * baeRatio (z - a) (1 / 2) := by rfl

/-- Doubled spin-spin scattering factor
$\prod_{\upsilon = \pm} \frac{z + \upsilon w + i}{z + \upsilon w - i}$. -/
def baeScatteringPair (z w : ℂ) : ℂ :=
  baeRatio (z + w) 1 * baeRatio (z - w) 1

theorem baeScatteringPair_def (z w : ℂ) :
    baeScatteringPair z w = baeRatio (z + w) 1 * baeRatio (z - w) 1 := by rfl

/-- Charge Bethe Ansatz equations Eq. (2) / Eq. (S.2) (`main.tex:117,401`):
$e^{-2i k_j L} = \prod_{\alpha=1}^M \prod_{\upsilon=\pm}
\frac{b + \upsilon\lambda_\alpha + i/2}{b + \upsilon\lambda_\alpha - i/2}$. -/
def SatisfiesChargeBAE (N M : ℕ) (L : ℝ) (b : ℂ) (k : Fin N → ℝ) (lam : Fin M → ℂ) : Prop :=
  ∀ j : Fin N, Complex.exp (-2 * Complex.I * (k j : ℂ) * (L : ℂ)) =
    ∏ α : Fin M, baePair b (lam α)

@[simp]
theorem satisfiesChargeBAE_iff (N M : ℕ) (L : ℝ) (b : ℂ) (k : Fin N → ℝ) (lam : Fin M → ℂ) :
    SatisfiesChargeBAE N M L b k lam ↔
      ∀ j : Fin N, Complex.exp (-2 * Complex.I * (k j : ℂ) * (L : ℂ)) =
        ∏ α : Fin M, baePair b (lam α) := Iff.rfl

/-- Spin Bethe Ansatz equations Eq. (3) / Eq. (S.3) (`main.tex:129,416`):
$(\text{bulk})^N (\text{impurity}) = \prod_{\beta \neq \alpha} \text{scattering}$. -/
def SatisfiesSpinBAE (N M : ℕ) (b d : ℂ) (lam : Fin M → ℂ) : Prop :=
  ∀ α : Fin M, (baePair (lam α) b) ^ N * baePair (lam α) d =
    ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β)

@[simp]
theorem satisfiesSpinBAE_iff (N M : ℕ) (b d : ℂ) (lam : Fin M → ℂ) :
    SatisfiesSpinBAE N M b d lam ↔
      ∀ α : Fin M, (baePair (lam α) b) ^ N * baePair (lam α) d =
        ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β) := Iff.rfl

/-- Reduced spin Bethe Ansatz equations for the $|B\rangle$ tower after extracting the
fundamental boundary root $\lambda_\delta$, Eq. (S.14) (`main.tex:506--519`). -/
def SatisfiesSpinBAETower2 (N M : ℕ) (b : ℂ) (δ : ℝ) (lam : Fin M → ℂ) : Prop :=
  ∀ α : Fin M,
    baeRatio (lam α) (-((3 / 2 : ℂ) - (δ : ℂ))) *
      baeRatio (lam α) (-((δ : ℂ) - 1 / 2)) *
      (baePair (lam α) b) ^ N =
    ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β)

@[simp]
theorem satisfiesSpinBAETower2_iff (N M : ℕ) (b : ℂ) (δ : ℝ) (lam : Fin M → ℂ) :
    SatisfiesSpinBAETower2 N M b δ lam ↔
      ∀ α : Fin M,
        baeRatio (lam α) (-((3 / 2 : ℂ) - (δ : ℂ))) *
          baeRatio (lam α) (-((δ : ℂ) - 1 / 2)) *
          (baePair (lam α) b) ^ N =
        ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β) := Iff.rfl

/-- Reduced spin Bethe Ansatz equations for the $|\tilde{U}\rangle$ tower after extracting both
$\lambda_\delta$ and $\lambda_{\delta,1} = \lambda_\delta + i$, Eq. (S.17) (`main.tex:549--564`).
-/
def SatisfiesSpinBAETower3 (N M : ℕ) (b : ℂ) (δ : ℝ) (lam : Fin M → ℂ) : Prop :=
  ∀ α : Fin M,
    baeRatio (lam α) (-((5 / 2 : ℂ) - (δ : ℂ))) *
      baeRatio (lam α) (-((3 / 2 : ℂ) - (δ : ℂ))) *
      (baeRatio (lam α) (-((δ : ℂ) - 1 / 2))) ^ 2 *
      (baePair (lam α) b) ^ N =
    ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β)

@[simp]
theorem satisfiesSpinBAETower3_iff (N M : ℕ) (b : ℂ) (δ : ℝ) (lam : Fin M → ℂ) :
    SatisfiesSpinBAETower3 N M b δ lam ↔
      ∀ α : Fin M,
        baeRatio (lam α) (-((5 / 2 : ℂ) - (δ : ℂ))) *
          baeRatio (lam α) (-((3 / 2 : ℂ) - (δ : ℂ))) *
          (baeRatio (lam α) (-((δ : ℂ) - 1 / 2))) ^ 2 *
          (baePair (lam α) b) ^ N =
        ∏ β ∈ Finset.univ.erase α, baeScatteringPair (lam α) (lam β) := Iff.rfl

/-- Total spin $z$-projection $S^z = (N + 1)/2 - M$ (`main.tex:131,418`). -/
def totalSpinZ (N M : ℕ) : ℝ :=
  ((N : ℝ) + 1) / 2 - (M : ℝ)

theorem totalSpinZ_def (N M : ℕ) :
    totalSpinZ N M = ((N : ℝ) + 1) / 2 - (M : ℝ) := by rfl

/-- Fermionic parity eigenvalue $\mathcal{P} = (-1)^N$ (`main.tex:459`). -/
def fermionicParity (N : ℕ) : ℤ :=
  (-1 : ℤ) ^ N

theorem fermionicParity_def (N : ℕ) :
    fermionicParity N = (-1 : ℤ) ^ N := by rfl

/-- Takahashi $n$-string rapidity $\Lambda + \frac{i}{2}(n + 1 - 2(j + 1))$
for $j \in \mathrm{Fin}\,n$, Eq. (4) / Eq. (S.4) (`main.tex:151,422`). -/
def takahashiStringRoot (Λ : ℝ) (n : ℕ) (j : Fin n) : ℂ :=
  (Λ : ℂ) + (Complex.I / 2) * (((n : ℂ) + 1 - 2 * ((j.val : ℂ) + 1)))

theorem takahashiStringRoot_def (Λ : ℝ) (n : ℕ) (j : Fin n) :
    takahashiStringRoot Λ n j =
      (Λ : ℂ) + (Complex.I / 2) * (((n : ℂ) + 1 - 2 * ((j.val : ℂ) + 1))) := by rfl

/-- A rapidity tuple satisfies the string hypothesis if every rapidity lies in either a
Takahashi bulk string with real center or in the boundary root/boundary-string family. -/
def SatisfiesStringHypothesis {M : ℕ} (δ : ℝ) (lam : Fin M → ℂ) : Prop :=
  ∀ α : Fin M,
    (∃ (n : ℕ) (Λ : ℝ) (j : Fin n), lam α = takahashiStringRoot Λ n j) ∨
    (∃ l : ℕ, lam α = boundaryString δ l)

@[simp]
theorem satisfiesStringHypothesis_iff {M : ℕ} (δ : ℝ) (lam : Fin M → ℂ) :
    SatisfiesStringHypothesis δ lam ↔
      ∀ α : Fin M,
        (∃ (n : ℕ) (Λ : ℝ) (j : Fin n), lam α = takahashiStringRoot Λ n j) ∨
        (∃ l : ℕ, lam α = boundaryString δ l) := Iff.rfl

/-- Hilbert-space fraction of tower $\mathcal{T}_1$ in the regime $\delta > 1$:
$(k + 2)/(2(k + 1))$ where $k = \lfloor 2\delta \rfloor$ (`main.tex:153`). -/
def towerFraction1 (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))

theorem towerFraction1_def (k : ℕ) :
    towerFraction1 k = ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by rfl

/-- Hilbert-space fraction of tower $\mathcal{T}_2$ in the regime $\delta > 1$:
$(k - 1)/(2k)$ where $k = \lfloor 2\delta \rfloor$ (`main.tex:153`). -/
def towerFraction2 (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / (2 * (k : ℝ))

theorem towerFraction2_def (k : ℕ) :
    towerFraction2 k = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by rfl

/-- Hilbert-space fraction of tower $\mathcal{T}_3$ in the regime $\delta > 1$:
$1/(2k(k + 1))$ where $k = \lfloor 2\delta \rfloor$ (`main.tex:153`). -/
def towerFraction3 (k : ℕ) : ℝ :=
  1 / (2 * (k : ℝ) * ((k : ℝ) + 1))

theorem towerFraction3_def (k : ℕ) :
    towerFraction3 k = 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by rfl

/-! ### Fourier-Space Root Densities and Spinon Dispersion (Section S.1) -/

/-- Fourier transform $\tilde{\rho}_{|K\rangle}(\omega)$ of the Kondo ground-state root density,
Eq. (S.9) (`main.tex:454`). -/
def fourierRhoKondo (N : ℕ) (b d ω : ℝ) : ℝ :=
  (1 / (4 * Real.cosh (ω / 2))) *
    (2 * (N : ℝ) * Real.cos (b * ω) + 2 * Real.cos (d * ω) + 1 - Real.exp (|ω| / 2))

theorem fourierRhoKondo_def (N : ℕ) (b d ω : ℝ) :
    fourierRhoKondo N b d ω =
      (1 / (4 * Real.cosh (ω / 2))) *
        (2 * (N : ℝ) * Real.cos (b * ω) + 2 * Real.cos (d * ω) + 1 - Real.exp (|ω| / 2)) := by
  rfl

/-- Fourier transform $\tilde{\rho}_{|U\rangle}(\omega)$ of the unscreened doublet base state,
Eq. (S.13) (`main.tex:497`). -/
def fourierRhoU (N : ℕ) (b δ ω : ℝ) : ℝ :=
  (1 / (4 * Real.cosh (ω / 2))) *
    (2 * (N : ℝ) * Real.cos (b * ω) + (1 - Real.exp |ω|) * Real.exp (-δ * |ω|) +
      1 - Real.exp (|ω| / 2))

theorem fourierRhoU_def (N : ℕ) (b δ ω : ℝ) :
    fourierRhoU N b δ ω =
      (1 / (4 * Real.cosh (ω / 2))) *
        (2 * (N : ℝ) * Real.cos (b * ω) + (1 - Real.exp |ω|) * Real.exp (-δ * |ω|) +
          1 - Real.exp (|ω| / 2)) := by
  rfl

/-- Corrected Fourier transform $\tilde{\rho}_{|B\rangle}(\omega)$ of the bound-state singlet
(`main.tex:523` with $\cos(b\omega)$ repairing the $\cosh(b\omega)$ typo). -/
def fourierRhoB (N : ℕ) (b δ ω : ℝ) : ℝ :=
  (1 / (4 * Real.cosh (ω / 2))) *
    (2 * (N : ℝ) * Real.cos (b * ω) - 2 * Real.cosh ((δ - 1) * ω) + 1 - Real.exp (|ω| / 2))

theorem fourierRhoB_def (N : ℕ) (b δ ω : ℝ) :
    fourierRhoB N b δ ω =
      (1 / (4 * Real.cosh (ω / 2))) *
        (2 * (N : ℝ) * Real.cos (b * ω) - 2 * Real.cosh ((δ - 1) * ω) + 1 - Real.exp (|ω| / 2)) :=
  by rfl

/-- Corrected Fourier transform $\tilde{\rho}_{|\tilde{U}\rangle}(\omega)$ (`main.tex:568--573`
with $\mathrm{sech}(\omega/2)$ and $\cos(b\omega)$ repairing $\mathrm{sech}(\omega/4)$
and $\cosh(b\omega)$). -/
def fourierRhoUTilde (N : ℕ) (b δ ω : ℝ) : ℝ :=
  (1 / (4 * Real.cosh (ω / 2))) *
    (2 * (N : ℝ) * Real.cos (b * ω) - Real.exp ((δ - 5 / 2) * |ω|) -
      Real.exp ((δ - 3 / 2) * |ω|) - 2 * Real.exp (-((δ - 1 / 2) * |ω|)) -
      Real.exp (|ω| / 2) + 1)

theorem fourierRhoUTilde_def (N : ℕ) (b δ ω : ℝ) :
    fourierRhoUTilde N b δ ω =
      (1 / (4 * Real.cosh (ω / 2))) *
        (2 * (N : ℝ) * Real.cos (b * ω) - Real.exp ((δ - 5 / 2) * |ω|) -
          Real.exp ((δ - 3 / 2) * |ω|) - 2 * Real.exp (-((δ - 1 / 2) * |ω|)) -
          Real.exp (|ω| / 2) + 1) := by
  rfl

/-- Finite-cutoff two-hole spinon excitation energy, Eq. (S.11) (`main.tex:467`). -/
def twoHoleEnergy (D b θ₁ θ₂ : ℝ) : ℝ :=
  D * (Real.arctan (Real.cosh (Real.pi * θ₁) / Real.sinh (Real.pi * b)) +
    Real.arctan (Real.cosh (Real.pi * θ₂) / Real.sinh (Real.pi * b)))

theorem twoHoleEnergy_def (D b θ₁ θ₂ : ℝ) :
    twoHoleEnergy D b θ₁ θ₂ =
      D * (Real.arctan (Real.cosh (Real.pi * θ₁) / Real.sinh (Real.pi * b)) +
        Real.arctan (Real.cosh (Real.pi * θ₂) / Real.sinh (Real.pi * b))) := by
  rfl

/-- Relativistic two-spinon excitation energy $E_{\theta_1,\theta_2} = m\cosh(\pi\theta_1) +
m\cosh(\pi\theta_2)$, Eq. (S.12) (`main.tex:471`). -/
def spinonDispersion (m θ₁ θ₂ : ℝ) : ℝ :=
  m * Real.cosh (Real.pi * θ₁) + m * Real.cosh (Real.pi * θ₂)

theorem spinonDispersion_def (m θ₁ θ₂ : ℝ) :
    spinonDispersion m θ₁ θ₂ = m * Real.cosh (Real.pi * θ₁) + m * Real.cosh (Real.pi * θ₂) := by
  rfl

/-! ### TBA Kernels, Integral Operators, and TBA Equations (Section S.2) -/

/-- Phase-shift function $\Theta_\alpha(x) = -2\arctan(2x/\alpha)$ (`main.tex:603`), extended to
real parameter $\alpha$ (returning `0` at $\alpha = 0$). -/
def phaseShift (α x : ℝ) : ℝ :=
  if α = 0 then 0 else -2 * Real.arctan (2 * x / α)

theorem phaseShift_def (α x : ℝ) :
    phaseShift α x = if α = 0 then 0 else -2 * Real.arctan (2 * x / α) := by rfl

@[simp]
theorem phaseShift_apply_ne {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    phaseShift α x = -2 * Real.arctan (2 * x / α) := by
  simp [phaseShift, hα]

/-- Composite string-string phase shift $\Theta_{m,n}(x)$ (`main.tex:609`). -/
def stringPhaseShift (m n : ℕ) (x : ℝ) : ℝ :=
  if m = n then
    (2 * ∑ j ∈ Finset.Ico 1 n, phaseShift (2 * (j : ℝ)) x) + phaseShift (2 * (n : ℝ)) x
  else
    let a := Int.natAbs ((m : ℤ) - (n : ℤ))
    phaseShift (a : ℝ) x +
      (2 * ∑ j ∈ Finset.Ico 1 (min m n), phaseShift ((a + 2 * j : ℕ) : ℝ) x) +
      phaseShift ((m + n : ℕ) : ℝ) x

theorem stringPhaseShift_def (m n : ℕ) (x : ℝ) :
    stringPhaseShift m n x =
      if m = n then
        (2 * ∑ j ∈ Finset.Ico 1 n, phaseShift (2 * (j : ℝ)) x) + phaseShift (2 * (n : ℝ)) x
      else
        let a := Int.natAbs ((m : ℤ) - (n : ℤ))
        phaseShift (a : ℝ) x +
          (2 * ∑ j ∈ Finset.Ico 1 (min m n), phaseShift ((a + 2 * j : ℕ) : ℝ) x) +
          phaseShift ((m + n : ℕ) : ℝ) x := by
  rfl

/-- Cauchy / Lorentzian TBA kernel
$K_\alpha(\mu) = \frac{1}{\pi}\frac{\alpha/2}{(\alpha/2)^2 + \mu^2}$,
Eq. (S.27) (`main.tex:642`). -/
def cauchyKernel (α μ : ℝ) : ℝ :=
  (1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + μ ^ 2))

theorem cauchyKernel_def (α μ : ℝ) :
    cauchyKernel α μ = (1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + μ ^ 2)) := by rfl

/-- Convolution operator
$[\alpha]g(\mu) = \int_{-\infty}^\infty K_\alpha(\mu - \lambda) g(\lambda) d\lambda$,
Eq. (S.28) (`main.tex:647`). -/
def bracketOp (α : ℝ) (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∫ lam : ℝ, cauchyKernel α (μ - lam) * g lam

theorem bracketOp_def (α : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    bracketOp α g μ = ∫ lam : ℝ, cauchyKernel α (μ - lam) * g lam := by rfl

/-- Takahashi hyperbolic-secant kernel $G_{\mathrm{ker}}(\mu) = \frac{1}{2\cosh(\pi \mu)}$,
Eq. (S.36) (`main.tex:698`). -/
def takahashiKernel (μ : ℝ) : ℝ :=
  1 / (2 * Real.cosh (Real.pi * μ))

theorem takahashiKernel_def (μ : ℝ) :
    takahashiKernel μ = 1 / (2 * Real.cosh (Real.pi * μ)) := by rfl

/-- Complexified Takahashi kernel $G_{\mathrm{ker}}(z) = \frac{1}{2\cosh(\pi z)}$. -/
def takahashiKernelComplex (z : ℂ) : ℂ :=
  1 / (2 * Complex.cosh ((Real.pi : ℂ) * z))

theorem takahashiKernelComplex_def (z : ℂ) :
    takahashiKernelComplex z = 1 / (2 * Complex.cosh ((Real.pi : ℂ) * z)) := by rfl

/-- Takahashi convolution operator
$(Gf)(\lambda) = \int \frac{f(\mu)}{2\cosh(\pi(\lambda - \mu))} d\mu$,
Eq. (S.36) (`main.tex:698`). -/
def takahashiOp (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ μ : ℝ, takahashiKernel (lam - μ) * f μ

theorem takahashiOp_def (f : ℝ → ℝ) (lam : ℝ) :
    takahashiOp f lam = ∫ μ : ℝ, takahashiKernel (lam - μ) * f μ := by rfl

/-- Dual kernel $Y_{n,m}(\mu) = \sum_{l=1}^{\min(n,m)} K_{n + m + 1 - 2l}(\mu)$,
Eq. (S.39) (`main.tex:720`). -/
def yangYangKernel (n m : ℕ) (μ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (min n m), cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ

theorem yangYangKernel_def (n m : ℕ) (μ : ℝ) :
    yangYangKernel n m μ =
      ∑ l ∈ Finset.Icc 1 (min n m), cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ := by rfl

/-- Regular integral kernel of the Takahashi string-string convolution operator $A_{nm}(\mu)$
(`main.tex:636`, omitting the $\delta_{n,m}\delta(\mu)$ diagonal delta term). -/
def takahashiOpAKernel (n m : ℕ) (μ : ℝ) : ℝ :=
  if n = 0 ∨ m = 0 then 0
  else if n = m then
    (2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ) +
      cauchyKernel ((2 * n : ℕ) : ℝ) μ
  else
    let a := Int.natAbs ((n : ℤ) - (m : ℤ))
    cauchyKernel (a : ℝ) μ +
      (2 * ∑ j ∈ Finset.Ico 1 (min n m), cauchyKernel ((a + 2 * j : ℕ) : ℝ) μ) +
      cauchyKernel ((n + m : ℕ) : ℝ) μ

theorem takahashiOpAKernel_def (n m : ℕ) (μ : ℝ) :
    takahashiOpAKernel n m μ =
      if n = 0 ∨ m = 0 then 0
      else if n = m then
        (2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ) +
          cauchyKernel ((2 * n : ℕ) : ℝ) μ
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        cauchyKernel (a : ℝ) μ +
          (2 * ∑ j ∈ Finset.Ico 1 (min n m), cauchyKernel ((a + 2 * j : ℕ) : ℝ) μ) +
          cauchyKernel ((n + m : ℕ) : ℝ) μ := by
  rfl

/-- Derivative string-string kernel $a_{nm}(x) = \frac{1}{2\pi}\frac{d}{dx}\Theta_{nm}(x)$
(`main.tex:764`). -/
def stringStringKernel (n m : ℕ) (x : ℝ) : ℝ :=
  -takahashiOpAKernel n m x

theorem stringStringKernel_def (n m : ℕ) (x : ℝ) :
    stringStringKernel n m x = -takahashiOpAKernel n m x := by rfl

/-- Takahashi integral operator $A_{nm}$ acting on $f : \mathbb{R} \to \mathbb{R}$ by
$(A_{nm} f)(\mu) = [|n-m|]f + 2\sum [|n-m|+2j]f + [n+m]f$, Eq. (S.26) (`main.tex:636`),
with $[0]f = f$. -/
def takahashiOpA (n m : ℕ) (f : ℝ → ℝ) (μ : ℝ) : ℝ :=
  if n = 0 ∨ m = 0 then 0
  else if n = m then
    f μ + (2 * ∑ j ∈ Finset.Ico 1 n, bracketOp ((2 * j : ℕ) : ℝ) f μ) +
      bracketOp ((2 * n : ℕ) : ℝ) f μ
  else
    let a := Int.natAbs ((n : ℤ) - (m : ℤ))
    bracketOp (a : ℝ) f μ +
      (2 * ∑ j ∈ Finset.Ico 1 (min n m), bracketOp ((a + 2 * j : ℕ) : ℝ) f μ) +
      bracketOp ((n + m : ℕ) : ℝ) f μ

theorem takahashiOpA_def (n m : ℕ) (f : ℝ → ℝ) (μ : ℝ) :
    takahashiOpA n m f μ =
      if n = 0 ∨ m = 0 then 0
      else if n = m then
        f μ + (2 * ∑ j ∈ Finset.Ico 1 n, bracketOp ((2 * j : ℕ) : ℝ) f μ) +
          bracketOp ((2 * n : ℕ) : ℝ) f μ
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        bracketOp (a : ℝ) f μ +
          (2 * ∑ j ∈ Finset.Ico 1 (min n m), bracketOp ((a + 2 * j : ℕ) : ℝ) f μ) +
          bracketOp ((n + m : ℕ) : ℝ) f μ := by
  rfl

/-- Pre-TBA integral equation system Eq. (S.35) (`main.tex:693`):
$\ln(1 + \eta_n(\lambda)) = g_n(\lambda)/T +
\sum_{m=1}^\infty (A_{nm} \ln(1 + \eta_m^{-1}))(\lambda)$. -/
def SatisfiesPreTBA (T : ℝ) (g : ℕ → ℝ → ℝ) (η : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : ℝ,
    Real.log (1 + η n lam) = g n lam / T +
      ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n m (fun x ↦ Real.log (1 + (η m x)⁻¹)) lam

@[simp]
theorem satisfiesPreTBA_iff (T : ℝ) (g : ℕ → ℝ → ℝ) (η : ℕ → ℝ → ℝ) :
    SatisfiesPreTBA T g η ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ lam : ℝ,
        Real.log (1 + η n lam) = g n lam / T +
          ∑' m : ℕ, if m = 0 then 0 else
            takahashiOpA n m (fun x ↦ Real.log (1 + (η m x)⁻¹)) lam := Iff.rfl

/-- Tridiagonal Takahashi TBA integral equation Eq. (5) / Eq. (S.37) (`main.tex:167,703`):
$\ln \eta_n(\lambda) = -\frac{m}{T}\cosh(\pi\lambda)\delta_{n,1}
+ G\ln(1 + \eta_{n-1})(\lambda) + G\ln(1 + \eta_{n+1})(\lambda)$, with $\eta_0 = 0$. -/
def SatisfiesTBA (m T : ℝ) (η : ℕ → ℝ → ℝ) : Prop :=
  (∀ lam : ℝ, η 0 lam = 0) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ lam : ℝ,
    Real.log (η n lam) =
      (if n = 1 then -(m / T) * Real.cosh (Real.pi * lam) else 0) +
        takahashiOp (fun x ↦ Real.log (1 + η (n - 1) x)) lam +
        takahashiOp (fun x ↦ Real.log (1 + η (n + 1) x)) lam)

@[simp]
theorem satisfiesTBA_iff (m T : ℝ) (η : ℕ → ℝ → ℝ) :
    SatisfiesTBA m T η ↔
      (∀ lam : ℝ, η 0 lam = 0) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ lam : ℝ,
        Real.log (η n lam) =
          (if n = 1 then -(m / T) * Real.cosh (Real.pi * lam) else 0) +
            takahashiOp (fun x ↦ Real.log (1 + η (n - 1) x)) lam +
            takahashiOp (fun x ↦ Real.log (1 + η (n + 1) x)) lam) := Iff.rfl

/-- Asymptotic $n \to \infty$ boundary condition Eq. (6) (`main.tex:172`):
$\lim_{n\to\infty} ([n+1]\ln(1+\eta_n) - [n]\ln(1+\eta_{n+1}))(\lambda) = -\frac{\mu h}{T}$. -/
def SatisfiesTBABoundaryCond (μ h T : ℝ) (η : ℕ → ℝ → ℝ) : Prop :=
  ∀ lam : ℝ,
    Tendsto
      (fun n : ℕ ↦
        bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + η n x)) lam -
          bracketOp (n : ℝ) (fun x ↦ Real.log (1 + η (n + 1) x)) lam)
      atTop (𝓝 (-(μ * h / T)))

@[simp]
theorem satisfiesTBABoundaryCond_iff (μ h T : ℝ) (η : ℕ → ℝ → ℝ) :
    SatisfiesTBABoundaryCond μ h T η ↔
      ∀ lam : ℝ,
        Tendsto
          (fun n : ℕ ↦
            bracketOp (n + 1 : ℝ) (fun x ↦ Real.log (1 + η n x)) lam -
              bracketOp (n : ℝ) (fun x ↦ Real.log (1 + η (n + 1) x)) lam)
          atTop (𝓝 (-(μ * h / T))) := Iff.rfl

/-- Yang–Yang entropy density integrand at rapidity $\lambda$, Eq. (S.32) (`main.tex:677`). -/
def yangYangEntropyTerm (σ σh : ℝ) : ℝ :=
  (σ + σh) * Real.log (σ + σh) - σ * Real.log σ - σh * Real.log σh

theorem yangYangEntropyTerm_def (σ σh : ℝ) :
    yangYangEntropyTerm σ σh =
      (σ + σh) * Real.log (σ + σh) - σ * Real.log σ - σh * Real.log σh := by rfl

/-- Yang–Yang entropy functional $S[\sigma, \sigma^h]$, Eq. (S.32) (`main.tex:677`). -/
def yangYangEntropy (σ σh : ℕ → ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else ∫ lam : ℝ, yangYangEntropyTerm (σ n lam) (σh n lam)

theorem yangYangEntropy_def (σ σh : ℕ → ℝ → ℝ) :
    yangYangEntropy σ σh =
      ∑' n : ℕ, if n = 0 then 0 else ∫ lam : ℝ, yangYangEntropyTerm (σ n lam) (σh n lam) := by
  rfl

/-- Yang–Yang free-energy functional $F[\sigma, \sigma^h] = E + MH - T S$,
Eq. (S.34) (`main.tex:685`). -/
def yangYangFreeEnergy (g σ σh : ℕ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else
    ∫ lam : ℝ, g n lam * σ n lam - T * yangYangEntropyTerm (σ n lam) (σh n lam)

theorem yangYangFreeEnergy_def (g σ σh : ℕ → ℝ → ℝ) (T : ℝ) :
    yangYangFreeEnergy g σ σh T =
      ∑' n : ℕ, if n = 0 then 0 else
        ∫ lam : ℝ, g n lam * σ n lam - T * yangYangEntropyTerm (σ n lam) (σh n lam) := by rfl

/-! ### Impurity Free Energies, Entropy, and Kondo Low-Temperature Integral -/

/-- Shifted symmetric kernel $\sum_{\upsilon=\pm} \frac{1}{\cosh(\pi(\lambda + i\upsilon\zeta))}$
evaluated as a real number (the imaginary parts cancel identically). -/
def shiftedSechKernel (ζ lam : ℝ) : ℝ :=
  (takahashiKernelComplex ((lam : ℂ) + Complex.I * (ζ : ℂ)) +
    takahashiKernelComplex ((lam : ℂ) - Complex.I * (ζ : ℂ))).re * 2

theorem shiftedSechKernel_def (ζ lam : ℝ) :
    shiftedSechKernel ζ lam =
      (takahashiKernelComplex ((lam : ℂ) + Complex.I * (ζ : ℂ)) +
        takahashiKernelComplex ((lam : ℂ) - Complex.I * (ζ : ℂ))).re * 2 := by rfl

/-- Kondo-phase impurity free energy (relative to $F_{\mathrm{imp}}^0$) for real $d$,
Eq. (9) (`main.tex:209`). -/
def kondoImpurityFreeEnergyReal (T d : ℝ) (η₁ : ℝ → ℝ) : ℝ :=
  -(T / 4) * ∫ lam : ℝ,
    (1 / Real.cosh (Real.pi * (lam + d)) + 1 / Real.cosh (Real.pi * (lam - d))) *
      Real.log (1 + η₁ lam)

theorem kondoImpurityFreeEnergyReal_def (T d : ℝ) (η₁ : ℝ → ℝ) :
    kondoImpurityFreeEnergyReal T d η₁ =
      -(T / 4) * ∫ lam : ℝ,
        (1 / Real.cosh (Real.pi * (lam + d)) + 1 / Real.cosh (Real.pi * (lam - d))) *
          Real.log (1 + η₁ lam) := by
  rfl

/-- Kondo-phase impurity free energy for imaginary $d = i\delta$ ($\delta \in [0, 1/2)$),
Eq. (9) (`main.tex:209`). -/
def kondoImpurityFreeEnergyImag (T δ : ℝ) (η₁ : ℝ → ℝ) : ℝ :=
  -(T / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + η₁ lam)

theorem kondoImpurityFreeEnergyImag_def (T δ : ℝ) (η₁ : ℝ → ℝ) :
    kondoImpurityFreeEnergyImag T δ η₁ =
      -(T / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + η₁ lam) := by rfl

/-- YSR I tower-2 impurity free energy $F_{\mathrm{imp}}^{(\mathcal{T}_2)}$
(singlet tower $|B\rangle$), Eq. (10) / Eq. (S.47) (`main.tex:215,849`). -/
def ysrITower2FreeEnergy (T δ : ℝ) (η₁ : ℝ → ℝ) : ℝ :=
  -(T / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + η₁ lam)

theorem ysrITower2FreeEnergy_def (T δ : ℝ) (η₁ : ℝ → ℝ) :
    ysrITower2FreeEnergy T δ η₁ =
      -(T / 4) * ∫ lam : ℝ, shiftedSechKernel δ lam * Real.log (1 + η₁ lam) := by rfl

/-- YSR I tower-1 impurity free energy $F_{\mathrm{imp}}^{(\mathcal{T}_1)}$
(doublet tower $|U\rangle$), Eq. (10) / Eq. (S.46) (`main.tex:214,848`). -/
def ysrITower1FreeEnergy (m T δ : ℝ) (η₁ η₂ : ℝ → ℝ) : ℝ :=
  ysrITower2FreeEnergy T δ η₁ + |ysrEnergy m δ| -
    (T / 4) * ∫ lam : ℝ, shiftedSechKernel (δ - 1 / 2) lam * Real.log (1 + η₂ lam)

theorem ysrITower1FreeEnergy_def (m T δ : ℝ) (η₁ η₂ : ℝ → ℝ) :
    ysrITower1FreeEnergy m T δ η₁ η₂ =
      ysrITower2FreeEnergy T δ η₁ + |ysrEnergy m δ| -
        (T / 4) * ∫ lam : ℝ, shiftedSechKernel (δ - 1 / 2) lam * Real.log (1 + η₂ lam) := by rfl

/-- General three-tower impurity free energy of tower $\mathcal{T}_1$ for $\delta > 1$
(`main.tex:254--261,908,962--965`). -/
def splitTower1FreeEnergy (T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  let k := Int.toNat (Int.floor (2 * δ))
  let ζ₁ := (2 * δ - (k : ℝ)) / 2
  let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
  (-(T / 4)) * ∫ lam : ℝ,
    (shiftedSechKernel ζ₁ lam * Real.log (1 + η (k + 1) lam) -
      shiftedSechKernel ζ₂ lam * Real.log (1 + η k lam))

theorem splitTower1FreeEnergy_def (T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    splitTower1FreeEnergy T δ η =
      let k := Int.toNat (Int.floor (2 * δ))
      let ζ₁ := (2 * δ - (k : ℝ)) / 2
      let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
      (-(T / 4)) * ∫ lam : ℝ,
        (shiftedSechKernel ζ₁ lam * Real.log (1 + η (k + 1) lam) -
          shiftedSechKernel ζ₂ lam * Real.log (1 + η k lam)) := by
  rfl

/-- General three-tower impurity free energy of tower $\mathcal{T}_2$ for $\delta > 1$
(`main.tex:263--271,909,966--969`).
Note the bound-state shift $E_\delta$ in YSR II ($1 < \delta < 3/2$). -/
def splitTower2FreeEnergy (m T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  let k := Int.toNat (Int.floor (2 * δ))
  let ζ₁ := (2 * δ - (k : ℝ)) / 2
  let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
  (if δ < 3 / 2 then ysrEnergy m δ else 0) +
    (T / 4) * ∫ lam : ℝ,
      (shiftedSechKernel ζ₁ lam * Real.log (1 + η (k - 1) lam) -
        shiftedSechKernel ζ₂ lam * Real.log (1 + η (k - 2) lam))

theorem splitTower2FreeEnergy_def (m T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    splitTower2FreeEnergy m T δ η =
      let k := Int.toNat (Int.floor (2 * δ))
      let ζ₁ := (2 * δ - (k : ℝ)) / 2
      let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
      (if δ < 3 / 2 then ysrEnergy m δ else 0) +
        (T / 4) * ∫ lam : ℝ,
          (shiftedSechKernel ζ₁ lam * Real.log (1 + η (k - 1) lam) -
            shiftedSechKernel ζ₂ lam * Real.log (1 + η (k - 2) lam)) := by
  rfl

/-- General three-tower impurity free energy of tower $\mathcal{T}_3$ for $\delta > 1$
(`main.tex:272--280,910,970--972`). -/
def splitTower3FreeEnergy (T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  let k := Int.toNat (Int.floor (2 * δ))
  let ζ₁ := (2 * δ - (k : ℝ)) / 2
  let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
  (T / 4) * ∫ lam : ℝ,
    (shiftedSechKernel ζ₂ lam * Real.log (1 + η k lam) +
      shiftedSechKernel ζ₁ lam * Real.log (1 + η (k - 1) lam))

theorem splitTower3FreeEnergy_def (T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    splitTower3FreeEnergy T δ η =
      let k := Int.toNat (Int.floor (2 * δ))
      let ζ₁ := (2 * δ - (k : ℝ)) / 2
      let ζ₂ := ((k : ℝ) + 1 - 2 * δ) / 2
      (T / 4) * ∫ lam : ℝ,
        (shiftedSechKernel ζ₂ lam * Real.log (1 + η k lam) +
          shiftedSechKernel ζ₁ lam * Real.log (1 + η (k - 1) lam)) := by
  rfl

/-- Fixed odd-$N$ YSR I tower-1 (singlet $|B\rangle$) impurity free energy (`main.tex:1054`). -/
def fixedNYsrITower1FreeEnergy (T δ : ℝ) (η₁ : ℝ → ℝ) : ℝ :=
  ysrITower2FreeEnergy T δ η₁

theorem fixedNYsrITower1FreeEnergy_def (T δ : ℝ) (η₁ : ℝ → ℝ) :
    fixedNYsrITower1FreeEnergy T δ η₁ = ysrITower2FreeEnergy T δ η₁ := by rfl

/-- Fixed odd-$N$ YSR I tower-2 (doublet $|U\rangle$ + hole) impurity free energy
(`main.tex:1055`). -/
def fixedNYsrITower2FreeEnergy (m T δ : ℝ) (η₁ η₂ : ℝ → ℝ) : ℝ :=
  ysrITower1FreeEnergy m T δ η₁ η₂ + m

theorem fixedNYsrITower2FreeEnergy_def (m T δ : ℝ) (η₁ η₂ : ℝ → ℝ) :
    fixedNYsrITower2FreeEnergy m T δ η₁ η₂ = ysrITower1FreeEnergy m T δ η₁ η₂ + m := by rfl

/-- Fixed odd-$N$ YSR II tower-1 impurity free energy (`main.tex:1084`). -/
def fixedNYsrIITower1FreeEnergy (m T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  m + splitTower1FreeEnergy T δ η

theorem fixedNYsrIITower1FreeEnergy_def (m T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    fixedNYsrIITower1FreeEnergy m T δ η = m + splitTower1FreeEnergy T δ η := by rfl

/-- Fixed odd-$N$ YSR II tower-2 impurity free energy (`main.tex:1085`). -/
def fixedNYsrIITower2FreeEnergy (m T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  splitTower2FreeEnergy m T δ η

theorem fixedNYsrIITower2FreeEnergy_def (m T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    fixedNYsrIITower2FreeEnergy m T δ η = splitTower2FreeEnergy m T δ η := by rfl

/-- Fixed odd-$N$ YSR II tower-3 impurity free energy (`main.tex:1086`). -/
def fixedNYsrIITower3FreeEnergy (m T δ : ℝ) (η : ℕ → ℝ → ℝ) : ℝ :=
  m + splitTower3FreeEnergy T δ η

theorem fixedNYsrIITower3FreeEnergy_def (m T δ : ℝ) (η : ℕ → ℝ → ℝ) :
    fixedNYsrIITower3FreeEnergy m T δ η = m + splitTower3FreeEnergy T δ η := by rfl

/-- Multi-tower total impurity free energy $F_{\mathrm{imp}}(T) = -T \ln \sum_i e^{-F_i/T}$
(`main.tex:212`). -/
def multiTowerFreeEnergy {k : ℕ} (T : ℝ) (Fs : Fin k → ℝ) : ℝ :=
  -T * Real.log (∑ i : Fin k, Real.exp (-Fs i / T))

theorem multiTowerFreeEnergy_def {k : ℕ} (T : ℝ) (Fs : Fin k → ℝ) :
    multiTowerFreeEnergy T Fs = -T * Real.log (∑ i : Fin k, Real.exp (-Fs i / T)) := by rfl

/-- Impurity entropy $S_{\mathrm{imp}}(T) = -\frac{\mathrm{d} F_{\mathrm{imp}}}{\mathrm{d} T}$
(`main.tex:198,223`). -/
def impurityEntropy (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  -deriv F T

theorem impurityEntropy_def (F : ℝ → ℝ) (T : ℝ) :
    impurityEntropy F T = -deriv F T := by rfl

/-- Kondo temperature scale $T_K = \frac{m}{2} e^{\pi d}$, Eq. (S.43) (`main.tex:782`). -/
def kondoTemp (m d : ℝ) : ℝ :=
  (m / 2) * Real.exp (Real.pi * d)

theorem kondoTemp_def (m d : ℝ) :
    kondoTemp m d = (m / 2) * Real.exp (Real.pi * d) := by rfl

/-- Kondo low-temperature integral
$I(t) = \int_{-\infty}^\infty \frac{e^{-e^x/t} + e^{-e^{-x}/t}}{2\cosh x}\,dx$,
Eq. (S.46) (`main.tex:797`). -/
def kondoAsympIntegral (t : ℝ) : ℝ :=
  ∫ x : ℝ, (Real.exp (-Real.exp x / t) + Real.exp (-Real.exp (-x) / t)) / (2 * Real.cosh x)

theorem kondoAsympIntegral_def (t : ℝ) :
    kondoAsympIntegral t =
      ∫ x : ℝ, (Real.exp (-Real.exp x / t) + Real.exp (-Real.exp (-x) / t)) /
        (2 * Real.cosh x) := by
  rfl

/-- Low-temperature Kondo impurity free-energy correction
$\delta F_{\mathrm{imp}}(T) = -\frac{T}{2\pi} I(T / T_K)$, Eq. (S.48) (`main.tex:807`). -/
def kondoCorrectionFreeEnergy (m d T : ℝ) : ℝ :=
  -(T / (2 * Real.pi)) * kondoAsympIntegral (T / kondoTemp m d)

theorem kondoCorrectionFreeEnergy_def (m d T : ℝ) :
    kondoCorrectionFreeEnergy m d T =
      -(T / (2 * Real.pi)) * kondoAsympIntegral (T / kondoTemp m d) := by
  rfl

/-- Impurity specific heat $C_{\mathrm{imp}}(T) = -T \frac{\partial^2 F}{\partial T^2}$,
Eq. (S.49) (`main.tex:811`). -/
def impuritySpecificHeat (F : ℝ → ℝ) (T : ℝ) : ℝ :=
  -T * iteratedDeriv 2 F T

theorem impuritySpecificHeat_def (F : ℝ → ℝ) (T : ℝ) :
    impuritySpecificHeat F T = -T * iteratedDeriv 2 F T := by rfl

end Papers.arxiv_2508_19330

end

end
