module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pia Stammer, Niklas Wahl, Jonas Kusch,
   and Danny Lathouwers, "A high-order deterministic dynamical low-rank method for proton
   transport in heterogeneous media", arXiv:2508.04484 (2025-08-06),
   https://arxiv.org/abs/2508.04484. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, models, discretizations, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_04484.CollidedSplitAndRayTracer
public import Papers.arxiv_2508_04484.DynamicalLowRank

/-!
# Pseudo-Time Transformation, Phase-Space Discretization, and Lie-Split BUG Integrator

Formalizes Section 3.3 of Stammer, Wahl, Kusch, and Lathouwers (`arXiv:2508.04484v1`):

1. **Pseudo-time transformation $t(E) = E_{\max} - E$**: `pseudoTimeOfEnergy`,
   `energyOfPseudoTime`, derivative sign reversal `pseudoTime_deriv_reversal`, pseudo-time
   collided PDE `IsPseudoTimeCollidedSol`, and exact equivalence
   `isCollidedCSDASol_iff_pseudoTime`.
2. **Modal $P_N$ angular discretization**: degree-order index structure
   `SphericalHarmonicIndex N` with exact bijection
   `sphericalHarmonicIndexEquiv N : SphericalHarmonicIndex N ≃ Fin ((N + 1) ^ 2)`, real-valued
   spherical harmonics `realSphericalHarmonic` with real/imaginary identities, symmetric flux
   matrices `pnFluxMatrix` (`pnFluxMatrix_isSymm`), diagonal Boltzmann and Fokker–Planck
   scattering matrices `boltzmannScatteringDiag` and `fpScatteringDiag` (with
   `boltzmannScatteringDiag_zero_zero`), and the extended transport correction
   `extendedTransportCorrectionDiag`.
3. **Structured 3D spatial discretization and semi-discrete matrix ODE**: 3D cell linear
   indexing `cellIndexEquiv nx ny nz : Fin nx × Fin ny × Fin nz ≃ Fin (nx * ny * nz)`,
   second-order upwind stencils `upwindDiff1DPos` and `upwindDiff1DNeg` with exact quadratic
   polynomial consistency (`upwindDiff1DPos_quadratic`, `upwindDiff1DNeg_quadratic`), eigenvalue
   splitting `eigvalPosPart` / `eigvalNegPart`, semi-discrete streaming and scattering operators
   `semiDiscreteStreamingOp` and `semiDiscreteScatteringOp`, and the scattering-loss sign
   discrepancy witness `exists_printedSemiDiscreteScattering_sign_mismatch`.
4. **First-order Lie splitting and 4-substep BUG / projector-splitting scattering update**:
   `IsLieStreamingStep`, `IsLieScatteringStep`, `IsCollidedScatteringLStep`,
   `IsUncollidedScatteringKStep`, `IsUncollidedScatteringLStep`, `IsUncollidedScatteringSStep`,
   exact Galerkin projection for the collided $L$-step (`hasDerivAt_collidedScatteringLStep`),
   exact identification of the uncollided $K$-, $L$-, and $S$-steps with `IsBugKStepSol`,
   `IsBugLStepSol`, and `IsBugSStepSol`, and an intended-domain non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2508.04484».pseudoTimeOfEnergy`,
  `Papers.«arxiv-2508.04484».energyOfPseudoTime`,
  `Papers.«arxiv-2508.04484».pseudoTime_deriv_reversal`,
  `Papers.«arxiv-2508.04484».IsPseudoTimeCollidedSol`,
  `Papers.«arxiv-2508.04484».isCollidedCSDASol_iff_pseudoTime`.
* `Papers.«arxiv-2508.04484».SphericalHarmonicIndex`,
  `Papers.«arxiv-2508.04484».sphericalHarmonicIndexEquiv`,
  `Papers.«arxiv-2508.04484».realSphericalHarmonic`,
  `Papers.«arxiv-2508.04484».pnBasisVec`,
  `Papers.«arxiv-2508.04484».pnFluxMatrix`,
  `Papers.«arxiv-2508.04484».pnFluxMatrix_isSymm`,
  `Papers.«arxiv-2508.04484».boltzmannScatteringDiag`,
  `Papers.«arxiv-2508.04484».boltzmannScatteringDiag_zero_zero`,
  `Papers.«arxiv-2508.04484».fpScatteringDiag`,
  `Papers.«arxiv-2508.04484».extendedTransportCorrectionDiag`.
* `Papers.«arxiv-2508.04484».cellLinearIndex`,
  `Papers.«arxiv-2508.04484».cellIndexEquiv`,
  `Papers.«arxiv-2508.04484».upwindDiff1DPos`,
  `Papers.«arxiv-2508.04484».upwindDiff1DNeg`,
  `Papers.«arxiv-2508.04484».upwindDiff1DPos_quadratic`,
  `Papers.«arxiv-2508.04484».upwindDiff1DNeg_quadratic`,
  `Papers.«arxiv-2508.04484».eigvalPosPart`,
  `Papers.«arxiv-2508.04484».eigvalNegPart`,
  `Papers.«arxiv-2508.04484».spectral_flux_splitting`,
  `Papers.«arxiv-2508.04484».semiDiscreteStreamingOp`,
  `Papers.«arxiv-2508.04484».semiDiscreteScatteringOp`,
  `Papers.«arxiv-2508.04484».exists_printedSemiDiscreteScattering_sign_mismatch`.
* `Papers.«arxiv-2508.04484».IsLieStreamingStep`,
  `Papers.«arxiv-2508.04484».IsLieScatteringStep`,
  `Papers.«arxiv-2508.04484».IsCollidedScatteringLStep`,
  `Papers.«arxiv-2508.04484».IsUncollidedScatteringKStep`,
  `Papers.«arxiv-2508.04484».IsUncollidedScatteringLStep`,
  `Papers.«arxiv-2508.04484».IsUncollidedScatteringSStep`,
  `Papers.«arxiv-2508.04484».hasDerivAt_collidedScatteringLStep`,
  `Papers.«arxiv-2508.04484».isUncollidedScatteringKStep_iff_isBugKStepSol`,
  `Papers.«arxiv-2508.04484».isUncollidedScatteringLStep_iff_isBugLStepSol`,
  `Papers.«arxiv-2508.04484».isUncollidedScatteringSStep_iff_isBugSStepSol`,
  `Papers.«arxiv-2508.04484».witness_phaseSpaceDiscretization_and_lieSplit`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2508.04484v1`):
  * Section 3.3 (lines 481–488): pseudo-time change of variables $t(E) = E_{\max} - E$ and
    collided evolution equation.
  * Section 3.3.1 (`\label{sec:Pn}`, lines 491–522): real-valued spherical harmonics $m_\ell^k$,
    $P_N$ flux matrices $\mathbf{A}_1, \mathbf{A}_2, \mathbf{A}_3$, diagonal Boltzmann and
    Fokker–Planck scattering matrices $\mathbf{G}_i$, and extended transport correction.
  * Section 3.3.2 (lines 523–544): structured 3D grid indexing, second-order upwind stencils
    $\mathbf{D}_{x,y,z}^{+,-}$, eigenvalue splitting $\mathbf{A}_c = \mathbf{V}_c
    (\mathbf{\Lambda}_c^+ + \mathbf{\Lambda}_c^-)\mathbf{V}_c^\top$, and semi-discrete ODE
    `\eqref{eq:streamscattsplit}`.
  * Section 3.3.3 (lines 545–579): first-order Lie splitting
    `\eqref{eq:split-streaming}`–`\eqref{eq:split-scattering}` and 4-substep collided/uncollided
    BUG and projector-splitting scattering update.

## Formalization notes

1. **Total-cross-section sign in the semi-discrete scattering operator** (Section 3.3.2, line 541):
   the printed formula for $\mathbf{G}(t, \mathbf{u}(t))$ writes
   $+\sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t) \mathbf{u}(t)
   \boldsymbol{\Sigma}_{t;i}$ with a plus sign instead of a minus sign (compare
   `\eqref{eq:discAngle}` on line 513 and the collided $L$-step on line 558, both of which carry a
   minus sign); disproved by `exists_printedSemiDiscreteScattering_sign_mismatch` and repaired in
   `semiDiscreteScatteringOp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius Real RealInnerProductSpace Topology Kronecker

namespace Papers.arxiv_2508_04484

/-! ### Section 1: Pseudo-Time Energy Transformation -/

/-- Pseudo-time coordinate $t(E) = E_{\max} - E$ reversing the direction of decreasing energy. -/
def pseudoTimeOfEnergy (Emax E : ℝ) : ℝ := Emax - E

/-- Energy coordinate $E(t) = E_{\max} - t$ inverse to `pseudoTimeOfEnergy`. -/
def energyOfPseudoTime (Emax t : ℝ) : ℝ := Emax - t

@[simp, grind =] theorem energyOfPseudoTime_pseudoTimeOfEnergy (Emax E : ℝ) :
    energyOfPseudoTime Emax (pseudoTimeOfEnergy Emax E) = E := by
  simp [energyOfPseudoTime, pseudoTimeOfEnergy]

@[simp, grind =] theorem pseudoTimeOfEnergy_energyOfPseudoTime (Emax t : ℝ) :
    pseudoTimeOfEnergy Emax (energyOfPseudoTime Emax t) = t := by
  simp [energyOfPseudoTime, pseudoTimeOfEnergy]

/-- Chain-rule sign reversal $\partial_t (f(E_{\max} - t)) = -(\partial_E f)(E_{\max} - t)$ for
any differentiable function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem pseudoTime_deriv_reversal {f : ℝ → ℝ} {Emax t : ℝ}
    (hf : DifferentiableAt ℝ f (energyOfPseudoTime Emax t)) :
    deriv (fun τ ↦ f (energyOfPseudoTime Emax τ)) t = -deriv f (energyOfPseudoTime Emax t) := by
  have hfun : ((fun _ : ℝ ↦ Emax) - id) = (fun τ : ℝ ↦ energyOfPseudoTime Emax τ) :=
    funext fun _ ↦ rfl
  have h1 : HasDerivAt (fun τ : ℝ ↦ energyOfPseudoTime Emax τ) (-1) t := by
    simpa [hfun] using (hasDerivAt_const t Emax).sub (hasDerivAt_id t)
  have h2 := hf.hasDerivAt.comp t h1
  simpa [Function.comp_def, mul_neg, mul_one] using h2.deriv

/-- Collided rescaled transport PDE written in pseudo-time $t \in [0, E_{\max} - E_{\min}]$:
$$\partial_t \widehat{\psi}_c(t, \mathbf{r}, \Omega)
  = -\Omega \cdot \nabla_{\mathbf{r}}\frac{\widehat{\psi}_c}{\widehat{\mathcal{S}}}
    + \sum_{i \in \mathbb{A}} w_i \widehat{\Gamma}_i\frac{\widehat{\psi}_c}{\widehat{\mathcal{S}}}
    + \sum_{i \in \mathbb{A}} w_i \widehat{\Gamma}_{\mathrm{in};i}\widehat{\psi}_u.$$ -/
def IsPseudoTimeCollidedSol (Emin Emax : ℝ) (S : ℝ → SpaceVec → ℝ)
    (w : SpaceVec → TissueElement → ℝ)
    (Γ Γin : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ)
    (ψu ψTildeC : ℝ → SpaceVec → UnitSphere → ℝ) : Prop :=
  Emin < Emax ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (Emax - Emin), ∀ r : SpaceVec,
      0 < S (energyOfPseudoTime Emax t) r) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (Emax - Emin), ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      ContDiffAt ℝ 2 (fun τ ↦ ψTildeC (energyOfPseudoTime Emax τ) r Ω) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (Emax - Emin), ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      DifferentiableAt ℝ (fun x ↦ ψTildeC (energyOfPseudoTime Emax t) x Ω) r) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (Emax - Emin), ∀ r : SpaceVec, ∀ Ω : UnitSphere,
      let E := energyOfPseudoTime Emax t
      deriv (fun τ ↦ ψTildeC (energyOfPseudoTime Emax τ) r Ω) t =
        -spatialDirectionalDeriv (fun e x ω ↦ ψTildeC e x ω / S e x) E r Ω +
          (∑ i : TissueElement, w r i * Γ i E r (fun ω ↦ ψTildeC E r ω / S E r) Ω) +
          (∑ i : TissueElement, w r i * Γin i E r (ψu E r) Ω)

/-- Exact equivalence between `IsCollidedCSDASol` in energy $E \in [E_{\min}, E_{\max}]$ and
`IsPseudoTimeCollidedSol` in pseudo-time $t = E_{\max} - E \in [0, E_{\max} - E_{\min}]$. -/
theorem isCollidedCSDASol_iff_pseudoTime {Emin Emax : ℝ} {S : ℝ → SpaceVec → ℝ}
    {w : SpaceVec → TissueElement → ℝ}
    {Γ Γin : TissueElement → ℝ → SpaceVec → (UnitSphere → ℝ) → UnitSphere → ℝ}
    {ψu ψTildeC : ℝ → SpaceVec → UnitSphere → ℝ} :
    IsCollidedCSDASol Emin Emax S w Γ Γin ψu ψTildeC ↔
      IsPseudoTimeCollidedSol Emin Emax S w Γ Γin ψu ψTildeC := by
  have hmem : ∀ E, E ∈ Set.Icc Emin Emax ↔
      pseudoTimeOfEnergy Emax E ∈ Set.Icc (0 : ℝ) (Emax - Emin) := by
    intro E; simp only [Set.mem_Icc, pseudoTimeOfEnergy]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmem' : ∀ t, t ∈ Set.Icc (0 : ℝ) (Emax - Emin) ↔
      energyOfPseudoTime Emax t ∈ Set.Icc Emin Emax := by
    intro t; simp only [Set.mem_Icc, energyOfPseudoTime]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have haff : ∀ t : ℝ, ContDiff ℝ 2 (fun τ : ℝ ↦ energyOfPseudoTime Emax τ) := fun _ ↦
    contDiff_const.sub contDiff_id
  constructor
  · rintro ⟨hlt, hS, hcE, hcr, hpde⟩
    refine ⟨hlt, fun t ht r ↦ hS _ ((hmem' t).mp ht) r,
      fun t ht r Ω ↦ (hcE _ ((hmem' t).mp ht) r Ω).comp t ((haff t).contDiffAt),
      fun t ht r Ω ↦ hcr _ ((hmem' t).mp ht) r Ω, fun t ht r Ω ↦ ?_⟩
    dsimp only
    have hd := (hcE (energyOfPseudoTime Emax t) ((hmem' t).mp ht) r Ω).differentiableAt (by decide)
    rw [pseudoTime_deriv_reversal hd]
    exact hpde (energyOfPseudoTime Emax t) ((hmem' t).mp ht) r Ω
  · rintro ⟨hlt, hS, hct, hcr, hpde⟩
    refine ⟨hlt,
      fun E hE r ↦ by simpa using hS (pseudoTimeOfEnergy Emax E) ((hmem E).mp hE) r,
      fun E hE r Ω ↦ ?_,
      fun E hE r Ω ↦ by simpa using hcr (pseudoTimeOfEnergy Emax E) ((hmem E).mp hE) r Ω,
      fun E hE r Ω ↦ ?_⟩
    · have hc := (hct (pseudoTimeOfEnergy Emax E) ((hmem E).mp hE) r Ω).comp E
        ((contDiff_const.sub contDiff_id :
          ContDiff ℝ 2 fun e ↦ pseudoTimeOfEnergy Emax e).contDiffAt)
      simpa [Function.comp_def, pseudoTimeOfEnergy, energyOfPseudoTime] using hc
    · set t := pseudoTimeOfEnergy Emax E
      have ht : t ∈ Set.Icc (0 : ℝ) (Emax - Emin) := (hmem E).mp hE
      have hEt : energyOfPseudoTime Emax t = E := energyOfPseudoTime_pseudoTimeOfEnergy Emax E
      have hd_t : DifferentiableAt ℝ (fun τ ↦ ψTildeC (energyOfPseudoTime Emax τ) r Ω) t :=
        (hct t ht r Ω).differentiableAt (by decide)
      have hd_E : DifferentiableAt ℝ (fun e ↦ ψTildeC e r Ω) E := by
        have hcomp := hd_t.comp E ((differentiableAt_const Emax).sub (differentiableAt_id))
        simpa [Function.comp_def, pseudoTimeOfEnergy, energyOfPseudoTime] using hcomp
      have hrev := pseudoTime_deriv_reversal (Emax := Emax) (t := t) (by rwa [hEt])
      rw [hEt] at hrev
      have hp := hpde t ht r Ω
      dsimp only at hp
      rw [hEt, hrev] at hp
      linarith

/-! ### Section 2: Modal $P_N$ Angular Discretization -/

/-- Degree-order index pair $(\ell, k)$ with $0 \le \ell \le N$ and $-\ell \le k \le \ell$ for
the real-valued spherical harmonics basis up to degree $N$. -/
@[ext]
structure SphericalHarmonicIndex (N : ℕ) where
  /-- Spherical harmonic degree $\ell \in \{0, \dots, N\}$. -/
  l : ℕ
  /-- Degree bound $\ell \le N$. -/
  hl : l ≤ N
  /-- Spherical harmonic order $k \in \{-\ell, \dots, \ell\}$. -/
  k : ℤ
  /-- Lower order bound $-\ell \le k$. -/
  hk_lo : -(l : ℤ) ≤ k
  /-- Upper order bound $k \le \ell$. -/
  hk_hi : k ≤ l

/-- Zero-based flat index $\ell^2 + \ell + k \in \{0, \dots, (N + 1)^2 - 1\}$ of a spherical
harmonic mode $(\ell, k)$. -/
def SphericalHarmonicIndex.flatVal {N : ℕ} (idx : SphericalHarmonicIndex N) : ℕ :=
  idx.l * idx.l + (idx.k + (idx.l : ℤ)).toNat

theorem SphericalHarmonicIndex.flatVal_lt {N : ℕ} (idx : SphericalHarmonicIndex N) :
    idx.flatVal < (N + 1) ^ 2 := by
  have hl := idx.hl
  have hlo := idx.hk_lo
  have hhi := idx.hk_hi
  have hk_nat : (idx.k + (idx.l : ℤ)).toNat ≤ 2 * idx.l := by omega
  unfold SphericalHarmonicIndex.flatVal
  nlinarith

/-- Inverse map decoding a flat index $p \in \{0, \dots, (N + 1)^2 - 1\}$ to its degree-order pair
$(\ell, k)$ with $\ell = \lfloor \sqrt{p} \rfloor$ and $k = p - \ell(\ell + 1)$. -/
def sphericalHarmonicIndexOfFin (N : ℕ) (p : Fin ((N + 1) ^ 2)) :
    SphericalHarmonicIndex N where
  l := Nat.sqrt p.1
  hl := by
    have hlt : p.1 < (N + 1) ^ 2 := p.2
    have hsq : Nat.sqrt p.1 * Nat.sqrt p.1 ≤ p.1 := Nat.sqrt_le p.1
    nlinarith
  k := (p.1 : ℤ) - ((Nat.sqrt p.1 * Nat.sqrt p.1 + Nat.sqrt p.1 : ℕ) : ℤ)
  hk_lo := by
    have hsq : Nat.sqrt p.1 * Nat.sqrt p.1 ≤ p.1 := Nat.sqrt_le p.1
    omega
  hk_hi := by
    have hlt : p.1 < (Nat.sqrt p.1 + 1) * (Nat.sqrt p.1 + 1) := Nat.lt_succ_sqrt p.1
    have hlt' : p.1 < Nat.sqrt p.1 * Nat.sqrt p.1 + 2 * Nat.sqrt p.1 + 1 := by linarith
    omega

/-- Exact bijection `SphericalHarmonicIndex N ≃ Fin ((N + 1) ^ 2)` ordering real spherical
harmonics by $(m_0^0, m_1^{-1}, m_1^0, m_1^1, \dots, m_N^N)$. -/
def sphericalHarmonicIndexEquiv (N : ℕ) : SphericalHarmonicIndex N ≃ Fin ((N + 1) ^ 2) where
  toFun idx := ⟨idx.flatVal, idx.flatVal_lt⟩
  invFun := sphericalHarmonicIndexOfFin N
  left_inv idx := by
    have hlo := idx.hk_lo
    have hhi := idx.hk_hi
    have hlo_sq : idx.l * idx.l ≤ idx.flatVal := by
      unfold SphericalHarmonicIndex.flatVal; omega
    have hhi_sq : idx.flatVal < (idx.l + 1) * (idx.l + 1) := by
      have hk_nat : (idx.k + (idx.l : ℤ)).toNat ≤ 2 * idx.l := by omega
      unfold SphericalHarmonicIndex.flatVal; nlinarith
    have hsqrt : Nat.sqrt idx.flatVal = idx.l :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hhi_sq)) (Nat.le_sqrt.mpr hlo_sq)
    ext
    · exact hsqrt
    · dsimp only [sphericalHarmonicIndexOfFin]
      rw [hsqrt]
      unfold SphericalHarmonicIndex.flatVal
      omega
  right_inv p := by
    ext
    dsimp only [SphericalHarmonicIndex.flatVal, sphericalHarmonicIndexOfFin]
    have hsq : Nat.sqrt p.1 * Nat.sqrt p.1 ≤ p.1 := Nat.sqrt_le p.1
    omega

instance (N : ℕ) : Fintype (SphericalHarmonicIndex N) :=
  Fintype.ofEquiv (Fin ((N + 1) ^ 2)) (sphericalHarmonicIndexEquiv N).symm

/-- Real-valued spherical harmonic $m_\ell^k(\Omega)$ on $\mathbb{S}^2$ defined from the
complex spherical harmonics $Y_\ell^k$:
$$m_\ell^k = \begin{cases}
  \frac{(-1)^k}{\sqrt{2}}(Y_\ell^k + (-1)^k Y_\ell^{-k}), & k > 0, \\
  Y_\ell^0, & k = 0, \\
  -\frac{(-1)^k i}{\sqrt{2}}(Y_\ell^{-k} - (-1)^k Y_\ell^k), & k < 0.
\end{cases}$$ -/
def realSphericalHarmonic (l : ℕ) (k : ℤ) (Ω : UnitSphere) : ℝ :=
  let azim := sphereCoordPhi Ω
  let polar := Real.arccos (sphereCoordMu Ω)
  if 0 < k then
    ((((-1 : ℂ) ^ k) / (Real.sqrt 2 : ℂ)) *
      (SphericalHarmonic.sphericalHarmonic l k azim polar +
        (-1 : ℂ) ^ k * SphericalHarmonic.sphericalHarmonic l (-k) azim polar)).re
  else if k = 0 then
    (SphericalHarmonic.sphericalHarmonic l 0 azim polar).re
  else
    ((-((-1 : ℂ) ^ k * Complex.I) / (Real.sqrt 2 : ℂ)) *
      (SphericalHarmonic.sphericalHarmonic l (-k) azim polar -
        (-1 : ℂ) ^ k * SphericalHarmonic.sphericalHarmonic l k azim polar)).re

/-- Zonal ($k = 0$) evaluation of `realSphericalHarmonic` in terms of `Polynomial.legendre`:
$m_\ell^0(\Omega) = \sqrt{\frac{2\ell + 1}{4\pi}}\,P_\ell(\Omega_2)$. -/
theorem realSphericalHarmonic_zero_order (l : ℕ) (Ω : UnitSphere) :
    realSphericalHarmonic l 0 Ω =
      Real.sqrt ((2 * (l : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre l).eval (sphereCoordMu Ω) := by
  have hmu : sphereCoordMu Ω ∈ Set.Icc (-1 : ℝ) 1 := by
    have hle : |(Ω : SpaceVec) 2| ≤ ‖(Ω : SpaceVec)‖ :=
      PiLp.norm_apply_le (Ω : SpaceVec) 2
    rw [norm_eq_of_mem_sphere Ω] at hle
    exact abs_le.mp hle
  simp only [realSphericalHarmonic, lt_irrefl, ↓reduceIte,
    SphericalHarmonic.sphericalHarmonic_zero_right, Complex.ofReal_re,
    Real.cos_arccos hmu.1 hmu.2]

/-- Positive-order ($k > 0$) real spherical harmonic identity:
$m_\ell^k(\Omega) = (-1)^k \sqrt{2}\,\mathrm{Re}\,Y_\ell^k(\Phi, \arccos\mu)$. -/
theorem realSphericalHarmonic_pos_order (l : ℕ) {k : ℤ} (hk : 0 < k) (Ω : UnitSphere) :
    realSphericalHarmonic l k Ω =
      (-1 : ℝ) ^ k * Real.sqrt 2 *
        SphericalHarmonic.sphericalHarmonicRe l k (sphereCoordPhi Ω)
          (Real.arccos (sphereCoordMu Ω)) := by
  set azim := sphereCoordPhi Ω
  set polar := Real.arccos (sphereCoordMu Ω)
  have hstar := congrArg star (SphericalHarmonic.star_sphericalHarmonic_neg l k azim polar)
  rw [star_star, star_mul', star_zpow₀, star_neg, star_one] at hstar
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hterm : (-1 : ℂ) ^ k * SphericalHarmonic.sphericalHarmonic l (-k) azim polar =
      star (SphericalHarmonic.sphericalHarmonic l k azim polar) := by
    rw [hstar, ← mul_assoc, hsign, one_mul]
  have hsum : SphericalHarmonic.sphericalHarmonic l k azim polar +
      (-1 : ℂ) ^ k * SphericalHarmonic.sphericalHarmonic l (-k) azim polar =
      ((2 * (SphericalHarmonic.sphericalHarmonic l k azim polar).re : ℝ) : ℂ) := by
    rw [hterm, Complex.star_def, Complex.add_conj]
  have hcast : (((-1 : ℂ) ^ k) / (Real.sqrt 2 : ℂ)) =
      ((((-1 : ℝ) ^ k) / Real.sqrt 2 : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [realSphericalHarmonic, hk, ↓reduceIte]
  rw [hsum, hcast, ← Complex.ofReal_mul, Complex.ofReal_re,
    SphericalHarmonic.sphericalHarmonicRe_def]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsq_ne]
  rw [sq, hsq]

/-- Vector $\mathbf{m}(\Omega) \in \mathbb{R}^{(N + 1)^2}$ of real spherical harmonics up to
degree $N$. -/
def pnBasisVec (N : ℕ) (Ω : UnitSphere) (p : Fin ((N + 1) ^ 2)) : ℝ :=
  let idx := (sphericalHarmonicIndexEquiv N).symm p
  realSphericalHarmonic idx.l idx.k Ω

/-- Angular flux matrix $\mathbf{A}_c = \int_{\mathbb{S}^2} \mathbf{m}(\Omega)
\mathbf{m}(\Omega)^\top \Omega_c\,d\Omega \in \mathbb{R}^{(N + 1)^2 \times (N + 1)^2}$ for
coordinate $c \in \{0, 1, 2\}$. -/
def pnFluxMatrix (N : ℕ) (c : Fin 3) :
    Matrix (Fin ((N + 1) ^ 2)) (Fin ((N + 1) ^ 2)) ℝ :=
  Matrix.of fun p q ↦
    ∫ Ω : UnitSphere, pnBasisVec N Ω p * pnBasisVec N Ω q * (Ω : SpaceVec) c ∂sphereMeasure

/-- Symmetry $\mathbf{A}_c^\top = \mathbf{A}_c$ of every $P_N$ angular flux matrix. -/
theorem pnFluxMatrix_isSymm (N : ℕ) (c : Fin 3) : (pnFluxMatrix N c).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, pnFluxMatrix, Matrix.of_apply]
  refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
  ring

/-- Diagonal Boltzmann scattering matrix $\mathbf{G}_i \in \mathbb{R}^{(N + 1)^2 \times
(N + 1)^2}$ with diagonal entry $2\pi \int_{-1}^1 P_\ell(\mu_0)\,\sigma_s(\mu_0)\,d\mu_0$ for
mode $(\ell, k)$. -/
def boltzmannScatteringDiag (N : ℕ) (σs : ℝ → ℝ) :
    Matrix (Fin ((N + 1) ^ 2)) (Fin ((N + 1) ^ 2)) ℝ :=
  Matrix.diagonal fun p ↦
    let l := ((sphericalHarmonicIndexEquiv N).symm p).l
    2 * π * ∫ μ₀ in (-1 : ℝ)..1, (Polynomial.legendre l).eval μ₀ * σs μ₀

/-- The $(0, 0)$ entry of `boltzmannScatteringDiag` equals the total scattering cross section
$\Sigma_t = 2\pi \int_{-1}^1 \sigma_s(\mu_0)\,d\mu_0$. -/
theorem boltzmannScatteringDiag_zero_zero (N : ℕ) (σs : ℝ → ℝ) :
    boltzmannScatteringDiag N σs ⟨0, by positivity⟩ ⟨0, by positivity⟩ =
      boltzmannTotalXS σs := by
  have hl0 : ((sphericalHarmonicIndexEquiv N).symm ⟨0, by positivity⟩).l = 0 := by
    dsimp only [sphericalHarmonicIndexEquiv, sphericalHarmonicIndexOfFin]
    exact Nat.sqrt_zero
  simp only [boltzmannScatteringDiag, Matrix.diagonal_apply_eq, hl0,
    Polynomial.legendre_zero, Polynomial.eval_one, one_mul, boltzmannTotalXS_def]

/-- Diagonal Fokker–Planck scattering matrix $\mathbf{G}_i \in \mathbb{R}^{(N + 1)^2 \times
(N + 1)^2}$ with diagonal entry $-\frac{\xi_1}{2}\ell(\ell + 1)$ for mode $(\ell, k)$. -/
def fpScatteringDiag (N : ℕ) (σs : ℝ → ℝ) :
    Matrix (Fin ((N + 1) ^ 2)) (Fin ((N + 1) ^ 2)) ℝ :=
  Matrix.diagonal fun p ↦
    let l := ((sphericalHarmonicIndexEquiv N).symm p).l;
    -(fpTransportCoeff σs / 2) * ((l : ℝ) * ((l : ℝ) + 1))

/-- Extended transport-corrected Boltzmann scattering matrix subtracting
$2\pi \int_{-1}^1 P_{N + 1}(\mu_0)\,\sigma_s(\mu_0)\,d\mu_0$ from every diagonal entry so
moments $0$ through $N + 1$ match the delta-corrected expansion. -/
def extendedTransportCorrectionDiag (N : ℕ) (σs : ℝ → ℝ) :
    Matrix (Fin ((N + 1) ^ 2)) (Fin ((N + 1) ^ 2)) ℝ :=
  let corr := 2 * π * ∫ μ₀ in (-1 : ℝ)..1, (Polynomial.legendre (N + 1)).eval μ₀ * σs μ₀
  boltzmannScatteringDiag N σs - corr • (1 : Matrix (Fin ((N + 1) ^ 2)) (Fin ((N + 1) ^ 2)) ℝ)

/-! ### Section 3: Structured 3D Spatial Discretization and Semi-Discrete Matrix ODE -/

/-- Zero-based linear cell index $(k \cdot n_y + j) \cdot n_x + i \in \{0, \dots, n_x n_y n_z - 1\}$
on a structured rectangular 3D grid. -/
def cellLinearIndex {nx ny nz : ℕ} (i : Fin nx) (j : Fin ny) (k : Fin nz) :
    Fin (nx * ny * nz) :=
  ⟨(k.1 * ny + j.1) * nx + i.1, by
    have hi := i.2
    have hj := j.2
    have hk := k.2
    have h1 : k.1 * ny + j.1 < nz * ny := by nlinarith
    have h2 : (k.1 * ny + j.1) * nx + i.1 < (nz * ny) * nx := by nlinarith
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2⟩

/-- Exact bijection `Fin nx × Fin ny × Fin nz ≃ Fin (nx * ny * nz)` for the structured 3D grid. -/
def cellIndexEquiv (nx ny nz : ℕ) : Fin nx × Fin ny × Fin nz ≃ Fin (nx * ny * nz) where
  toFun c := cellLinearIndex c.1 c.2.1 c.2.2
  invFun p :=
    have hpos : 0 < nx * ny * nz := lt_of_le_of_lt (Nat.zero_le _) p.2
    have hnx : 0 < nx := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)
    have hny : 0 < ny := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
    have hnz : 0 < nz := Nat.pos_of_mul_pos_left hpos
    (⟨p.1 % nx, Nat.mod_lt _ hnx⟩,
     ⟨(p.1 / nx) % ny, Nat.mod_lt _ hny⟩,
     ⟨p.1 / (nx * ny), Nat.div_lt_of_lt_mul (by
       simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using p.2)⟩)
  left_inv := by
    rintro ⟨i, j, k⟩
    have hnx : 0 < nx := lt_of_le_of_lt (Nat.zero_le _) i.2
    have hny : 0 < ny := lt_of_le_of_lt (Nat.zero_le _) j.2
    have hdiv1 : ((k.1 * ny + j.1) * nx + i.1) / nx = k.1 * ny + j.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnx, Nat.div_eq_of_lt i.2, Nat.zero_add]
    have hdiv2 : ((k.1 * ny + j.1) * nx + i.1) / (nx * ny) = k.1 := by
      rw [← Nat.div_div_eq_div_mul, hdiv1, Nat.add_comm, Nat.add_mul_div_right _ _ hny,
        Nat.div_eq_of_lt j.2, Nat.zero_add]
    ext
    · dsimp only [cellLinearIndex]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    · dsimp only [cellLinearIndex]
      rw [hdiv1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    · dsimp only [cellLinearIndex]
      exact hdiv2
  right_inv p := by
    have hpos : 0 < nx * ny * nz := lt_of_le_of_lt (Nat.zero_le _) p.2
    have hnx : 0 < nx := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)
    have hny : 0 < ny := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
    ext
    dsimp only [cellLinearIndex]
    have h1 : (p.1 / (nx * ny)) * ny + (p.1 / nx) % ny = p.1 / nx := by
      rw [← Nat.div_div_eq_div_mul, mul_comm (p.1 / nx / ny) ny, Nat.div_add_mod]
    rw [h1, mul_comm (p.1 / nx) nx, Nat.div_add_mod]

/-- One-dimensional second-order backward upwind stencil $\mathbf{D}^+$ with weights
$(\frac{3}{2\Delta}, \frac{-4}{2\Delta}, \frac{1}{2\Delta})$. -/
def upwindDiff1DPos (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 then 3 / (2 * dx)
    else if j.1 + 1 = i.1 then -4 / (2 * dx)
    else if j.1 + 2 = i.1 then 1 / (2 * dx)
    else 0

/-- One-dimensional second-order forward upwind stencil $\mathbf{D}^-$ with weights
$(\frac{-3}{2\Delta}, \frac{4}{2\Delta}, \frac{-1}{2\Delta})$. -/
def upwindDiff1DNeg (n : ℕ) (dx : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 = i.1 then -3 / (2 * dx)
    else if i.1 + 1 = j.1 then 4 / (2 * dx)
    else if i.1 + 2 = j.1 then -1 / (2 * dx)
    else 0

/-- **Second-order polynomial exactness of $\mathbf{D}^+$**: on any uniform grid
$x_m = x_0 + m\Delta x$ ($\Delta x \ne 0$) and interior cell $i \ge 2$, `upwindDiff1DPos`
differentiates every quadratic polynomial $p(x) = a_0 + a_1 x + a_2 x^2$ identically. -/
theorem upwindDiff1DPos_quadratic {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (x₀ a₀ a₁ a₂ : ℝ)
    {i : Fin n} (hi : 2 ≤ i.1) :
    (upwindDiff1DPos n dx).mulVec
      (fun m : Fin n ↦ a₀ + a₁ * (x₀ + (m.1 : ℝ) * dx) + a₂ * (x₀ + (m.1 : ℝ) * dx) ^ 2) i =
      a₁ + 2 * a₂ * (x₀ + (i.1 : ℝ) * dx) := by
  let j₀ : Fin n := ⟨i.1, i.2⟩
  let j₁ : Fin n := ⟨i.1 - 1, by omega⟩
  let j₂ : Fin n := ⟨i.1 - 2, by omega⟩
  let f : Fin n → ℝ := fun j ↦
    upwindDiff1DPos n dx i j *
      (a₀ + a₁ * (x₀ + (j.1 : ℝ) * dx) + a₂ * (x₀ + (j.1 : ℝ) * dx) ^ 2)
  have hsum : ∑ j : Fin n, f j = f j₀ + f j₁ + f j₂ := by
    have hj01 : j₁ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
    have hj02 : j₂ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₂] at this; omega
    have hj12 : j₂ ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) f
        (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j₁⟩),
      ← Finset.add_sum_erase ((Finset.univ.erase j₀).erase j₁) f
        (Finset.mem_erase.mpr ⟨hj12, Finset.mem_erase.mpr ⟨hj02, Finset.mem_univ j₂⟩⟩)]
    have hrest : ∑ j ∈ ((Finset.univ.erase j₀).erase j₁).erase j₂, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h2 : j.1 ≠ i.1 - 2 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have h1 : j.1 ≠ i.1 - 1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      have h0 : j.1 ≠ i.1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1 (Fin.ext h)
      have hn0 : ¬ j.1 = i.1 := h0
      have hn1 : ¬ j.1 + 1 = i.1 := by omega
      have hn2 : ¬ j.1 + 2 = i.1 := by omega
      simp [f, upwindDiff1DPos, hn0, hn1, hn2]
    rw [hrest, add_zero, add_assoc]
  have hval1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega)
  have hval2 : ((i.1 - 2 : ℕ) : ℝ) = (i.1 : ℝ) - 2 := by exact_mod_cast Int.ofNat_sub hi
  change ∑ j : Fin n, f j = _
  rw [hsum]
  dsimp only [f, j₀, j₁, j₂, upwindDiff1DPos, Matrix.of_apply]
  have hc1a : ¬ i.1 - 1 = i.1 := by omega
  have hc1b : i.1 - 1 + 1 = i.1 := by omega
  have hc2a : ¬ i.1 - 2 = i.1 := by omega
  have hc2b : ¬ i.1 - 2 + 1 = i.1 := by omega
  have hc2c : i.1 - 2 + 2 = i.1 := by omega
  simp only [↓reduceIte, hc1a, hc1b, hc2a, hc2b, hc2c]
  rw [hval1, hval2]
  field_simp [hdx]
  ring

/-- **Second-order polynomial exactness of $\mathbf{D}^-$**: on any uniform grid
$x_m = x_0 + m\Delta x$ ($\Delta x \ne 0$) and interior cell $i + 2 < n$, `upwindDiff1DNeg`
differentiates every quadratic polynomial $p(x) = a_0 + a_1 x + a_2 x^2$ identically. -/
theorem upwindDiff1DNeg_quadratic {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (x₀ a₀ a₁ a₂ : ℝ)
    {i : Fin n} (hi : i.1 + 2 < n) :
    (upwindDiff1DNeg n dx).mulVec
      (fun m : Fin n ↦ a₀ + a₁ * (x₀ + (m.1 : ℝ) * dx) + a₂ * (x₀ + (m.1 : ℝ) * dx) ^ 2) i =
      a₁ + 2 * a₂ * (x₀ + (i.1 : ℝ) * dx) := by
  let j₀ : Fin n := ⟨i.1, i.2⟩
  let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let j₂ : Fin n := ⟨i.1 + 2, hi⟩
  let f : Fin n → ℝ := fun j ↦
    upwindDiff1DNeg n dx i j *
      (a₀ + a₁ * (x₀ + (j.1 : ℝ) * dx) + a₂ * (x₀ + (j.1 : ℝ) * dx) ^ 2)
  have hsum : ∑ j : Fin n, f j = f j₀ + f j₁ + f j₂ := by
    have hj01 : j₁ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
    have hj02 : j₂ ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₂] at this; omega
    have hj12 : j₂ ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) f
        (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j₁⟩),
      ← Finset.add_sum_erase ((Finset.univ.erase j₀).erase j₁) f
        (Finset.mem_erase.mpr ⟨hj12, Finset.mem_erase.mpr ⟨hj02, Finset.mem_univ j₂⟩⟩)]
    have hrest : ∑ j ∈ ((Finset.univ.erase j₀).erase j₁).erase j₂, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h2 : j.1 ≠ i.1 + 2 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have h1 : j.1 ≠ i.1 + 1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      have h0 : j.1 ≠ i.1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1 (Fin.ext h)
      have hn0 : ¬ j.1 = i.1 := h0
      have hn1 : ¬ i.1 + 1 = j.1 := by omega
      have hn2 : ¬ i.1 + 2 = j.1 := by omega
      simp [f, upwindDiff1DNeg, hn0, hn1, hn2]
    rw [hrest, add_zero, add_assoc]
  change ∑ j : Fin n, f j = _
  rw [hsum]
  dsimp only [f, j₀, j₁, j₂, upwindDiff1DNeg, Matrix.of_apply]
  have hc1a : ¬ i.1 + 1 = i.1 := by omega
  have hc2a : ¬ i.1 + 2 = i.1 := by omega
  have hc2b : ¬ i.1 + 1 = i.1 + 2 := by omega
  simp only [↓reduceIte, hc1a, hc2a, hc2b]
  push_cast
  field_simp [hdx]
  ring

/-- Three-dimensional second-order upwind operators $\mathbf{D}_{x,y,z}^{+,-}$ on
$\mathbb{R}^{(n_x n_y n_z) \times (n_x n_y n_z)}$ built by Kronecker product on the 3D grid. -/
def upwindDiff3D (nx ny nz : ℕ) (dx dy dz : ℝ) :
    (Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ ×
      Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ) ×
    (Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ ×
      Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ) ×
    (Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ ×
      Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ) :=
  let e := cellIndexEquiv nx ny nz
  let lift (Dx : Matrix (Fin nx) (Fin nx) ℝ) (Dy : Matrix (Fin ny) (Fin ny) ℝ)
      (Dz : Matrix (Fin nz) (Fin nz) ℝ) :
      Matrix (Fin (nx * ny * nz)) (Fin (nx * ny * nz)) ℝ :=
    ((Dx ⊗ₖ Dy) ⊗ₖ Dz).submatrix
      (fun p ↦ (((e.symm p).1, (e.symm p).2.1), (e.symm p).2.2))
      (fun q ↦ (((e.symm q).1, (e.symm q).2.1), (e.symm q).2.2))
  ((lift (upwindDiff1DPos nx dx) 1 1, lift (upwindDiff1DNeg nx dx) 1 1),
   (lift 1 (upwindDiff1DPos ny dy) 1, lift 1 (upwindDiff1DNeg ny dy) 1),
   (lift 1 1 (upwindDiff1DPos nz dz), lift 1 1 (upwindDiff1DNeg nz dz)))

/-- Positive eigenvalue part $\lambda^+_p = \max(0, \lambda_p)$ of a diagonal spectrum. -/
def eigvalPosPart {m : ℕ} (lam : Fin m → ℝ) (p : Fin m) : ℝ := max 0 (lam p)

/-- Negative eigenvalue part $\lambda^-_p = \min(0, \lambda_p)$ of a diagonal spectrum. -/
def eigvalNegPart {m : ℕ} (lam : Fin m → ℝ) (p : Fin m) : ℝ := min 0 (lam p)

@[simp, grind =] theorem eigvalPosPart_add_eigvalNegPart {m : ℕ} (lam : Fin m → ℝ) (p : Fin m) :
    eigvalPosPart lam p + eigvalNegPart lam p = lam p := by
  simp [eigvalPosPart, eigvalNegPart]

/-- Exact upwind spectral splitting of a diagonalizable flux matrix:
$$\mathbf{V}\mathbf{\Lambda}\mathbf{V}^\top
  = \mathbf{V}\mathbf{\Lambda}^+\mathbf{V}^\top + \mathbf{V}\mathbf{\Lambda}^-\mathbf{V}^\top.$$ -/
theorem spectral_flux_splitting {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    V * Matrix.diagonal lam * Vᵀ =
      V * Matrix.diagonal (eigvalPosPart lam) * Vᵀ +
        V * Matrix.diagonal (eigvalNegPart lam) * Vᵀ := by
  have hdiag : Matrix.diagonal lam =
      Matrix.diagonal (eigvalPosPart lam) + Matrix.diagonal (eigvalNegPart lam) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [eigvalPosPart_add_eigvalNegPart]
    · simp [hpq]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]

/-- Semi-discrete spatial streaming operator $\mathbf{F}_S(t, \mathbf{u})$ combining the
directional upwind operators $\mathbf{D}_{x,y,z}^{+,-}$ with the spectral splittings
$(\mathbf{V}_c, \mathbf{\Lambda}_c^{+,-})$ and inverse stopping power
$\boldsymbol{\mathcal{S}}^{-1}(t)$:
$$\mathbf{F}_S(t, \mathbf{u}) = \sum_{c \in \{x,y,z\}}
  \left(\mathbf{D}_c^+ (\mathbf{V}_c \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u})\mathbf{\Lambda}_c^+
  + \mathbf{D}_c^- (\mathbf{V}_c \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u})\mathbf{\Lambda}_c^-
  \right)\mathbf{V}_c^\top.$$ -/
def semiDiscreteStreamingOp {n m : ℕ}
    (DxPos DxNeg DyPos DyNeg DzPos DzNeg : Matrix (Fin n) (Fin n) ℝ)
    (Vx Vy Vz : Matrix (Fin m) (Fin m) ℝ)
    (lamX lamY lamZ : Fin m → ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (u : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  let dirTerm (Dp Dm : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
      (lam : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
    (Dp * (Sinv t * u * V) * Matrix.diagonal (eigvalPosPart lam) +
     Dm * (Sinv t * u * V) * Matrix.diagonal (eigvalNegPart lam)) * Vᵀ
  dirTerm DxPos DxNeg Vx lamX + dirTerm DyPos DyNeg Vy lamY + dirTerm DzPos DzNeg Vz lamZ

/-- Repaired semi-discrete scattering and first-collision source operator
$\mathbf{G}(t, \mathbf{u})$ with total-cross-section outscattering loss $-\sum_{i \in \mathbb{A}}
\mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}\Sigma_{t;i}$:
$$\mathbf{G}(t, \mathbf{u})
  = -\sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}
      (\Sigma_{t;i}(t) \cdot \mathbf{I})
    + \sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}\mathbf{G}_i(t)
    + \sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\psi}_u(t)\mathbf{T}_M\mathbf{G}_i(t).$$ -/
def semiDiscreteScatteringOp {n m : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (sigmaT : TissueElement → ℝ → ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (t : ℝ) (u : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  -(∑ i : TissueElement, W i * Sinv t * u * (sigmaT i t • (1 : Matrix (Fin m) (Fin m) ℝ))) +
    (∑ i : TissueElement, W i * Sinv t * u * Gmat i t) +
    (∑ i : TissueElement, W i * psiU t * TM * Gmat i t)

/-- Printed semi-discrete scattering operator with $+\sum_{i \in \mathbb{A}} \mathbf{w}_i
\boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}\Sigma_{t;i}$ instead of a minus sign. -/
def printedSemiDiscreteScatteringOp {n m : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (sigmaT : TissueElement → ℝ → ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (t : ℝ) (u : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (∑ i : TissueElement, W i * Sinv t * u * (sigmaT i t • (1 : Matrix (Fin m) (Fin m) ℝ))) +
    (∑ i : TissueElement, W i * Sinv t * u * Gmat i t) +
    (∑ i : TissueElement, W i * psiU t * TM * Gmat i t)

/-- **Erratum 4 counterexample**: for pure hydrogen with $W_{\mathrm{H}} = \mathbf{I}_1$,
$\mathcal{S}^{-1} = \mathbf{I}_1$, $\Sigma_{t;\mathrm{H}} = 1$, $\mathbf{G}_{\mathrm{H}} = 0$,
$\boldsymbol{\psi}_u = 0$, and $\mathbf{u} = \mathbf{I}_1$, the repaired operator
`semiDiscreteScatteringOp` gives damping $-\mathbf{I}_1$ (matching `\eqref{eq:discAngle}` and the
collided $L$-step), whereas `printedSemiDiscreteScatteringOp` gives $+\mathbf{I}_1 \neq
-\mathbf{I}_1$. -/
theorem exists_printedSemiDiscreteScattering_sign_mismatch :
    let W : TissueElement → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = .H then 1 else 0
    let Sinv : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let sigmaT : TissueElement → ℝ → ℝ := fun i _ ↦ if i = .H then 1 else 0
    let Gmat : TissueElement → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let psiU : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let TM : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u : Matrix (Fin 1) (Fin 1) ℝ := 1
    semiDiscreteScatteringOp W Sinv sigmaT Gmat psiU TM 0 u = -1 ∧
      printedSemiDiscreteScatteringOp W Sinv sigmaT Gmat psiU TM 0 u = 1 ∧
      semiDiscreteScatteringOp W Sinv sigmaT Gmat psiU TM 0 u ≠
        printedSemiDiscreteScatteringOp W Sinv sigmaT Gmat psiU TM 0 u := by
  dsimp only
  have huniv : (Finset.univ : Finset TissueElement) =
      {.H, .C, .N, .O, .Na, .Mg, .P, .S, .Cl, .Ar, .K, .Ca} := by
    ext x; cases x <;> simp
  have hrep : semiDiscreteScatteringOp
      (fun i ↦ if i = .H then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0)
      (fun _ ↦ 1) (fun i _ ↦ if i = .H then 1 else 0) (fun _ _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    simp only [semiDiscreteScatteringOp, huniv]
    ext i j; fin_cases i; fin_cases j; simp
  have hprt : printedSemiDiscreteScatteringOp
      (fun i ↦ if i = .H then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0)
      (fun _ ↦ 1) (fun i _ ↦ if i = .H then 1 else 0) (fun _ _ ↦ 0)
      (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simp only [printedSemiDiscreteScatteringOp, huniv]
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨hrep, hprt, fun h ↦ ?_⟩
  rw [hrep, hprt] at h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  norm_num at h00

/-! ### Section 4: First-Order Lie Splitting and 4-Substep Scattering Update -/

/-- First-order Lie streaming substep $\dot{\mathbf{u}}_{\mathrm{I}}(t) =
\mathbf{F}_S(t, \mathbf{u}_{\mathrm{I}}(t))$ on $[t_0, t_1]$. -/
def IsLieStreamingStep {n m : ℕ}
    (FS : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u₀ : Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ)
    (uI : ℝ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  uI t₀ = u₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt uI (FS t (uI t)) t

/-- First-order Lie scattering substep $\dot{\mathbf{u}}_{\mathrm{II}}(t) =
\mathbf{G}(t, \mathbf{u}_{\mathrm{II}}(t))$ starting from $\mathbf{u}_{\mathrm{I}}(t_1)$. -/
def IsLieScatteringStep {n m : ℕ}
    (G : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (uI_end : Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ)
    (uII : ℝ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  uII t₀ = uI_end ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt uII (G t (uII t)) t

/-- Collided scattering homogeneous operator
$\mathbf{G}_{\mathrm{coll}}(t, \mathbf{u}) = -\sum_{i \in \mathbb{A}} \mathbf{w}_i
\boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}(\Sigma_{t;i}(t)\mathbf{I})
+ \sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}\mathbf{G}_i$. -/
def collidedScatteringOp {n m : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (sigmaT : TissueElement → ℝ → ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (u : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  -(∑ i : TissueElement, W i * Sinv t * u * (sigmaT i t • (1 : Matrix (Fin m) (Fin m) ℝ))) +
    (∑ i : TissueElement, W i * Sinv t * u * Gmat i t)

/-- Uncollided first-collision source operator
$\mathbf{F}_{\mathrm{src}}(t) = \sum_{i \in \mathbb{A}} \mathbf{w}_i
\boldsymbol{\psi}_u(t)\mathbf{T}_M\mathbf{G}_i(t)$. -/
def uncollidedSourceOp {n m : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ∑ i : TissueElement, W i * psiU t * TM * Gmat i t

/-- Exact decomposition `semiDiscreteScatteringOp = collidedScatteringOp + uncollidedSourceOp`. -/
theorem semiDiscreteScatteringOp_eq_collided_add_source {n m : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (sigmaT : TissueElement → ℝ → ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (t : ℝ) (u : Matrix (Fin n) (Fin m) ℝ) :
    semiDiscreteScatteringOp W Sinv sigmaT Gmat psiU TM t u =
      collidedScatteringOp W Sinv sigmaT Gmat t u + uncollidedSourceOp W Gmat psiU TM t := rfl

private lemma hasDerivAt_const_mul_matrix {n r m : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    {L : ℝ → Matrix (Fin r) (Fin m) ℝ} {L' : Matrix (Fin r) (Fin m) ℝ} {t : ℝ}
    (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ A * L s) (A * L') t := by
  let φ : Matrix (Fin r) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ A * X
      map_add' := fun X Y ↦ Matrix.mul_add A X Y
      map_smul' := fun c X ↦ by simp only [Matrix.mul_smul, RingHom.id_apply] }
  exact φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hL

private lemma hasDerivAt_matrix_transpose {r m : ℕ}
    {L : ℝ → Matrix (Fin r) (Fin m) ℝ} {L' : Matrix (Fin r) (Fin m) ℝ} {t : ℝ}
    (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ (L s)ᵀ) L'ᵀ t := by
  let tr : Matrix (Fin r) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ by simp only [Matrix.transpose_smul, RingHom.id_apply] }
  exact tr.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hL

private lemma hasDerivAt_smul_const_matrix {r m : ℕ} {f : ℝ → ℝ} {f' : ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (C : Matrix (Fin r) (Fin m) ℝ) :
    HasDerivAt (fun s ↦ f s • C) (f' • C) t :=
  hf.smul_const C

/-- Substep 1 of the scattering update (`L`-step, collided):
$$\dot{\mathbf{L}}(t) = -\sum_{i \in \mathbb{A}} (\mathbf{U}^{1/2,\top}\mathbf{w}_i
  \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{U}^{1/2})\Sigma_{t;i}(t)\mathbf{L}(t)
  + \sum_{i \in \mathbb{A}} (\mathbf{U}^{1/2,\top}\mathbf{w}_i
  \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{U}^{1/2})\mathbf{L}(t)\mathbf{G}_i(t),$$
with initial value $\mathbf{L}(t_0) = \mathbf{S}^{1/2}\mathbf{V}^{1/2,\top}$. -/
def IsCollidedScatteringLStep {n m r : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (sigmaT : TissueElement → ℝ → ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Shalf : Matrix (Fin r) (Fin r) ℝ)
    (Vhalf : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (L : ℝ → Matrix (Fin r) (Fin m) ℝ) : Prop :=
  L t₀ = Shalf * Vhalfᵀ ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt L
        (-(∑ i : TissueElement, (Uhalfᵀ * W i * Sinv t * Uhalf) * (sigmaT i t • L t)) +
         (∑ i : TissueElement, (Uhalfᵀ * W i * Sinv t * Uhalf) * L t * Gmat i t)) t

/-- **Galerkin-projected collided scattering consistency**: along any `IsCollidedScatteringLStep`,
the reconstructed rank-$r$ matrix $\mathbf{U}^{1/2}\mathbf{L}(t)$ satisfies the left-projected
collided scattering ODE $\partial_t(\mathbf{U}^{1/2}\mathbf{L}(t)) = (\mathbf{U}^{1/2}
\mathbf{U}^{1/2,\top})\,\mathbf{G}_{\mathrm{coll}}(t, \mathbf{U}^{1/2}\mathbf{L}(t))$. -/
theorem hasDerivAt_collidedScatteringLStep {n m r : ℕ}
    {W : TissueElement → Matrix (Fin n) (Fin n) ℝ}
    {Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {sigmaT : TissueElement → ℝ → ℝ}
    {Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {Uhalf : Matrix (Fin n) (Fin r) ℝ} {Shalf : Matrix (Fin r) (Fin r) ℝ}
    {Vhalf : Matrix (Fin m) (Fin r) ℝ} {t₀ t₁ : ℝ}
    {L : ℝ → Matrix (Fin r) (Fin m) ℝ}
    (hL : IsCollidedScatteringLStep W Sinv sigmaT Gmat Uhalf Shalf Vhalf t₀ t₁ L) :
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ Uhalf * L s)
        ((Uhalf * Uhalfᵀ) * collidedScatteringOp W Sinv sigmaT Gmat t (Uhalf * L t)) t := by
  intro t ht
  refine (hasDerivAt_const_mul_matrix Uhalf (hL.2 t ht)).congr_deriv ?_
  simp only [collidedScatteringOp, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]

/-- Substep 2 of the scattering update (`K`-step, uncollided):
$\dot{\mathbf{K}}(t) = \sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)
\boldsymbol{\psi}_u(t) \mathbf{T}_M \mathbf{G}_i(t) \mathbf{V}^{1/2}$ with
$\mathbf{K}(t_0) = \mathbf{U}^{1/2}\mathbf{S}^{1/2}$. -/
def IsUncollidedScatteringKStep {n m r : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Shalf : Matrix (Fin r) (Fin r) ℝ)
    (Vhalf : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  K t₀ = Uhalf * Shalf ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt K (uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t * Vhalf) t

/-- Substep 3 of the scattering update (`L`-step, uncollided):
$\dot{\mathbf{L}}(t) = \mathbf{U}^{1/2,\top}\sum_{i \in \mathbb{A}} \mathbf{w}_i
\boldsymbol{\mathcal{S}}^{-1}(t)\boldsymbol{\psi}_u(t)\mathbf{T}_M\mathbf{G}_i(t)$ with
$\mathbf{L}(t_0) = \widetilde{\mathbf{S}}^{1/2}\widetilde{\mathbf{V}}^{1/2,\top}$. -/
def IsUncollidedScatteringLStep {n m r : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Stilde : Matrix (Fin r) (Fin r) ℝ)
    (Vtilde : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (L : ℝ → Matrix (Fin r) (Fin m) ℝ) : Prop :=
  L t₀ = Stilde * Vtildeᵀ ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt L (Uhalfᵀ * uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t) t

/-- Substep 4 of the scattering update (`S`-step, uncollided):
$\dot{\mathbf{S}}(t) = \widehat{\mathbf{U}}^\top \sum_{i \in \mathbb{A}} \mathbf{w}_i
\boldsymbol{\mathcal{S}}^{-1}\boldsymbol{\psi}_u\mathbf{T}_M\mathbf{G}_i\widehat{\mathbf{V}}$
with $\mathbf{S}(t_0) = (\widehat{\mathbf{U}}^\top \mathbf{U}^{1/2})\mathbf{S}^{1/2}
(\widetilde{\mathbf{V}}^{1/2,\top}\widehat{\mathbf{V}})$. -/
def IsUncollidedScatteringSStep {n m r rHat : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Shalf : Matrix (Fin r) (Fin r) ℝ)
    (Vtilde : Matrix (Fin m) (Fin r) ℝ)
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (t₀ t₁ : ℝ) (S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ) : Prop :=
  S t₀ = (Uhatᵀ * Uhalf) * Shalf * (Vtildeᵀ * Vhat) ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt S (Uhatᵀ * uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t * Vhat) t

/-- Exact equivalence between `IsUncollidedScatteringKStep` and `IsBugKStepSol` applied to the
state-independent uncollided source vector field. -/
theorem isUncollidedScatteringKStep_iff_isBugKStepSol {n m r : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Shalf : Matrix (Fin r) (Fin r) ℝ)
    (Vhalf : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin r) ℝ) :
    IsUncollidedScatteringKStep W Sinv Gmat psiU TM Uhalf Shalf Vhalf t₀ t₁ K ↔
      IsBugKStepSol (fun t _ ↦ uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t)
        Uhalf Shalf Vhalf t₀ t₁ K := Iff.rfl

/-- Exact equivalence between `IsUncollidedScatteringLStep` and `IsBugLStepSol` (via transpose
$\mathbf{L}_{\mathrm{BUG}}(t) = \mathbf{L}(t)^\top$) for the uncollided source field. -/
theorem isUncollidedScatteringLStep_iff_isBugLStepSol {n m r : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Stilde : Matrix (Fin r) (Fin r) ℝ)
    (Vtilde : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (L : ℝ → Matrix (Fin r) (Fin m) ℝ) :
    IsUncollidedScatteringLStep W Sinv Gmat psiU TM Uhalf Stilde Vtilde t₀ t₁ L ↔
      IsBugLStepSol (fun t _ ↦ uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t)
        Uhalf Stilde Vtilde t₀ t₁ (fun t ↦ (L t)ᵀ) := by
  have hinit : L t₀ = Stilde * Vtildeᵀ ↔ (L t₀)ᵀ = Vtilde * Stildeᵀ := by
    constructor
    · intro h; rw [h, Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro h; have ht := congrArg Matrix.transpose h
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
  refine and_congr hinit (forall₂_congr fun t _ ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩)
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      hasDerivAt_matrix_transpose hd
  · have htr := hasDerivAt_matrix_transpose hd
    simpa only [Matrix.transpose_transpose, Matrix.transpose_mul] using htr

/-- Exact equivalence between `IsUncollidedScatteringSStep` and `IsBugSStepSol` applied to the
uncollided source vector field. -/
theorem isUncollidedScatteringSStep_iff_isBugSStepSol {n m r rHat : ℕ}
    (W : TissueElement → Matrix (Fin n) (Fin n) ℝ)
    (Sinv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Gmat : TissueElement → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (psiU : ℝ → Matrix (Fin n) (Fin 1) ℝ)
    (TM : Matrix (Fin 1) (Fin m) ℝ)
    (Uhalf : Matrix (Fin n) (Fin r) ℝ) (Shalf : Matrix (Fin r) (Fin r) ℝ)
    (Vtilde : Matrix (Fin m) (Fin r) ℝ)
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (t₀ t₁ : ℝ) (S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ) :
    IsUncollidedScatteringSStep W Sinv Gmat psiU TM Uhalf Shalf Vtilde Uhat Vhat t₀ t₁ S ↔
      IsBugSStepSol (fun t _ ↦ uncollidedSourceOp W Gmat (fun s ↦ Sinv s * psiU s) TM t)
        Uhalf Shalf Vtilde Uhat Vhat t₀ t₁ S := Iff.rfl

/-- **Intended-domain non-vacuity witness for Section 3.3**: constructs a 3D structured grid
`2 × 2 × 2` (`8` cells), $P_1$ angular basis (`4` modes), exact bijection checks, second-order
upwind differentiation of $p(x) = 1 + 2x + 3x^2$, and an exponential collided $L$-step on
`[0, 1]`. -/
theorem witness_phaseSpaceDiscretization_and_lieSplit :
    let eGrid := cellIndexEquiv 2 2 2
    let quadVec : Fin 3 → ℝ := fun m ↦ 1 + 2 * (m.1 : ℝ) + 3 * (m.1 : ℝ) ^ 2
    Fintype.card (SphericalHarmonicIndex 1) = 4 ∧
      eGrid (1, 1, 1) = ⟨7, by decide⟩ ∧
      (upwindDiff1DPos 3 1).mulVec quadVec ⟨2, by decide⟩ = 14 ∧
      (upwindDiff1DNeg 3 1).mulVec quadVec ⟨0, by decide⟩ = 2 ∧
      ∃ (L : ℝ → Matrix (Fin 1) (Fin 4) ℝ),
        IsCollidedScatteringLStep
          (fun i ↦ if i = .H then (1 : Matrix (Fin 8) (Fin 8) ℝ) else 0)
          (fun _ ↦ 1)
          (fun i _ ↦ if i = .H then 1 else 0)
          (fun _ _ ↦ 0)
          (Matrix.of fun (_ : Fin 8) (_ : Fin 1) ↦ (1 : ℝ))
          (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (2 : ℝ))
          (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ))
          0 1 L := by
  dsimp only
  have hcard : Fintype.card (SphericalHarmonicIndex 1) = 4 := by
    rw [Fintype.card_congr (sphericalHarmonicIndexEquiv 1), Fintype.card_fin]
    norm_num
  have hgrid : cellIndexEquiv 2 2 2 (1, 1, 1) = ⟨7, by decide⟩ := by
    ext; rfl
  have hupPos : (upwindDiff1DPos 3 1).mulVec
      (fun m : Fin 3 ↦ 1 + 2 * (m.1 : ℝ) + 3 * (m.1 : ℝ) ^ 2) ⟨2, by decide⟩ = 14 := by
    have hq := upwindDiff1DPos_quadratic (n := 3) (dx := 1) one_ne_zero 0 1 2 3
      (i := ⟨2, by decide⟩) (by decide)
    simpa [zero_add, mul_one] using hq.trans (by norm_num)
  have hupNeg : (upwindDiff1DNeg 3 1).mulVec
      (fun m : Fin 3 ↦ 1 + 2 * (m.1 : ℝ) + 3 * (m.1 : ℝ) ^ 2) ⟨0, by decide⟩ = 2 := by
    have hq := upwindDiff1DNeg_quadratic (n := 3) (dx := 1) one_ne_zero 0 1 2 3
      (i := ⟨0, by decide⟩) (by decide)
    simpa [zero_add, mul_one] using hq.trans (by norm_num)
  refine ⟨hcard, hgrid, hupPos, hupNeg, ?_⟩
  let Uhalf : Matrix (Fin 8) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Shalf : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let Vhalf : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let L : ℝ → Matrix (Fin 1) (Fin 4) ℝ := fun t ↦ Real.exp (-8 * t) • (Shalf * Vhalfᵀ)
  refine ⟨L, by dsimp only [L, Shalf, Vhalf]; simp, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-8 * s)) (-8 * Real.exp (-8 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -8 * s) (-8) t := by
      simpa using (hasDerivAt_id t).const_mul (-8 : ℝ)
    have h2 := (Real.hasDerivAt_exp (-8 * t)).comp t h1
    simpa [Function.comp_def, mul_comm] using h2
  refine (hasDerivAt_smul_const_matrix hexp (Shalf * Vhalfᵀ)).congr_deriv ?_
  have huniv : (Finset.univ : Finset TissueElement) =
      {.H, .C, .N, .O, .Na, .Mg, .P, .S, .Cl, .Ar, .K, .Ca} := by
    ext x; cases x <;> simp
  rw [huniv]
  ext i j
  fin_cases i; fin_cases j <;>
    (dsimp only [L]; simp [Shalf, Vhalf, Matrix.mul_apply]; ring)

end Papers.arxiv_2508_04484
