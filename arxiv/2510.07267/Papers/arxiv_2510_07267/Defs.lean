module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Definitions for Quantum-to-Classical Comparison of Davies Generators

This module provides the core definitions for `arXiv:2510.07267v1` inside
`namespace Papers.arxiv_2510_07267`, built on canonical `Mathlib` and `TauCeti` carriers:
spectral projectors $\Pi_\lambda$, Bohr-frequency decompositions $f(\omega)$ and invariant
subspaces $V_\omega$ (`def:V omega`), Davies generators $\mathcal{L}$ (`def:davies generator`),
KMS inner product $\langle \cdot, \cdot \rangle_\rho$ and Gibbs powers $\rho^m$, quantum variance,
Dirichlet form, $\mathbb{R}_{\ge 0}^\infty$-valued Rayleigh quotients and spectral gaps,
associated classical Markov generators (`def:classical Markov generator`), and multiset / proper
arithmetic progressions.
-/

public section

noncomputable section

open scoped ENNReal Matrix

namespace Papers.arxiv_2510_07267

section SpectralAndSubspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite set of distinct real eigenvalues of a Hermitian matrix `H` (empty if `H` is not
Hermitian). -/
def specFinset (H : Matrix ι ι ℂ) : Finset ℝ :=
  if hH : H.IsHermitian then Finset.univ.image hH.eigenvalues else ∅

lemma specFinset_def (H : Matrix ι ι ℂ) :
    specFinset H = if hH : H.IsHermitian then Finset.univ.image hH.eigenvalues else ∅ := by
  rfl

lemma specFinset_eq_image {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    specFinset H = Finset.univ.image hH.eigenvalues := by
  simp [specFinset_def, hH]

lemma mem_specFinset_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    μ ∈ specFinset H ↔ ∃ i : ι, hH.eigenvalues i = μ := by
  simp [specFinset_eq_image hH]

/-- Multiset of eigenvalues of a Hermitian matrix `H` with algebraic/geometric multiplicities. -/
def specMultiset (H : Matrix ι ι ℂ) : Multiset ℝ :=
  if hH : H.IsHermitian then Finset.univ.val.map hH.eigenvalues else 0

lemma specMultiset_def (H : Matrix ι ι ℂ) :
    specMultiset H = if hH : H.IsHermitian then Finset.univ.val.map hH.eigenvalues else 0 := by
  rfl

lemma specMultiset_eq_map {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    specMultiset H = Finset.univ.val.map hH.eigenvalues := by
  simp [specMultiset_def, hH]

/-- Finite set of Bohr frequencies `e₁ - e₂` of `H`. -/
def bohrFreqs (H : Matrix ι ι ℂ) : Finset ℝ :=
  (specFinset H).biUnion fun e₁ ↦ (specFinset H).image fun e₂ ↦ e₁ - e₂

lemma bohrFreqs_def (H : Matrix ι ι ℂ) :
    bohrFreqs H = (specFinset H).biUnion fun e₁ ↦ (specFinset H).image fun e₂ ↦ e₁ - e₂ := by
  rfl

lemma mem_bohrFreqs_iff (H : Matrix ι ι ℂ) (ω : ℝ) :
    ω ∈ bohrFreqs H ↔ ∃ e₁ ∈ specFinset H, ∃ e₂ ∈ specFinset H, e₁ - e₂ = ω := by
  simp [bohrFreqs_def]

/-- Orthogonal projector $\Pi_\mu$ onto the $\mu$-eigenspace of `H`, defined canonically via the
continuous functional calculus on `Matrix ι ι ℂ`. -/
def eigenspaceProj (H : Matrix ι ι ℂ) (μ : ℝ) : Matrix ι ι ℂ :=
  _root_.cfc (({μ} : Set ℝ).indicator (1 : ℝ → ℝ)) H

lemma eigenspaceProj_def (H : Matrix ι ι ℂ) (μ : ℝ) :
    eigenspaceProj H μ = _root_.cfc (({μ} : Set ℝ).indicator (1 : ℝ → ℝ)) H := by
  rfl

/-- Frequency-$\omega$ projection $f(\omega) = \sum_{e_1 - e_2 = \omega}
\Pi_{e_1} f \Pi_{e_2}$ (`def:V omega`). -/
def bohrProj (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ e₁ ∈ specFinset H, ∑ e₂ ∈ specFinset H,
    if e₁ - e₂ = ω then eigenspaceProj H e₁ * f * eigenspaceProj H e₂ else 0

lemma bohrProj_def (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    bohrProj H ω f = ∑ e₁ ∈ specFinset H, ∑ e₂ ∈ specFinset H,
      if e₁ - e₂ = ω then eigenspaceProj H e₁ * f * eigenspaceProj H e₂ else 0 := by
  rfl

/-- `bohrProj H ω` as a `ℂ`-linear endomorphism of `Matrix ι ι ℂ`. -/
def bohrProjLin (H : Matrix ι ι ℂ) (ω : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := bohrProj H ω
  map_add' f g := by
    simp only [bohrProj_def]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h : e₁ - e₂ = ω <;> simp [h, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by
    simp only [bohrProj_def, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h : e₁ - e₂ = ω <;> simp [h]

@[simp]
lemma bohrProjLin_apply (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    bohrProjLin H ω f = bohrProj H ω f := by
  rfl

/-- Bohr-frequency subspace $V_\omega$ (`def:V omega`), defined as the range of `f ↦ f(ω)`. -/
def subspaceV (H : Matrix ι ι ℂ) (ω : ℝ) : Submodule ℂ (Matrix ι ι ℂ) :=
  LinearMap.range (bohrProjLin H ω)

lemma subspaceV_def (H : Matrix ι ι ℂ) (ω : ℝ) :
    subspaceV H ω = LinearMap.range (bohrProjLin H ω) := by
  rfl

lemma mem_subspaceV_iff (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    f ∈ subspaceV H ω ↔ ∃ g : Matrix ι ι ℂ, bohrProj H ω g = f := by
  rfl

end SpectralAndSubspaces

section DaviesAndGibbs

/-- Self-adjointness of a jump-operator set: $\mathcal{S}^\dag = \mathcal{S}$. -/
def HasJumpSelfAdjoint {ι : Type*} (S_set : Finset (Matrix ι ι ℂ)) : Prop :=
  ∀ S ∈ S_set, Sᴴ ∈ S_set

lemma hasJumpSelfAdjoint_iff {ι : Type*} (S_set : Finset (Matrix ι ι ℂ)) :
    HasJumpSelfAdjoint S_set ↔ ∀ S ∈ S_set, Sᴴ ∈ S_set := by
  rfl

/-- Detailed-balance condition for a transition-rate function: $G(\omega) = G(-\omega) e^{-\beta
\omega}$. -/
def IsDetailedBalance (G : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ ω : ℝ, G ω = G (-ω) * Real.exp (-β * ω)

lemma isDetailedBalance_iff (G : ℝ → ℝ) (β : ℝ) :
    IsDetailedBalance G β ↔ ∀ ω : ℝ, G ω = G (-ω) * Real.exp (-β * ω) := by
  rfl

/-- Nonnegativity of transition rates: $G(\omega) \ge 0$ for all $\omega$. -/
def HasNonnegRates (G : ℝ → ℝ) : Prop :=
  ∀ ω : ℝ, 0 ≤ G ω

lemma hasNonnegRates_iff (G : ℝ → ℝ) :
    HasNonnegRates G ↔ ∀ ω : ℝ, 0 ≤ G ω := by
  rfl

/-- Symmetrized detailed-balance transition rate $\tilde{G}(\omega) = G(\omega) e^{\beta\omega/2}$.
-/
def symmRate (G : ℝ → ℝ) (β ω : ℝ) : ℝ :=
  G ω * Real.exp (β * ω / 2)

lemma symmRate_def (G : ℝ → ℝ) (β ω : ℝ) :
    symmRate G β ω = G ω * Real.exp (β * ω / 2) := by
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standing Davies generator setup: Hermitian Hamiltonian, self-adjoint jump set, detailed
balance at inverse temperature $\beta$, and nonnegative transition rates. -/
structure IsDaviesSetup (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) : Prop where
  isHermitian : H.IsHermitian
  jumpSelfAdjoint : HasJumpSelfAdjoint S_set
  detailedBalance : IsDetailedBalance G β
  nonnegRates : HasNonnegRates G

/-- Single-mode Davies Lindbladian summand
$\mathcal{L}_{\omega, S}(f) = G(\omega)\bigl(S(\omega)^\dag f S(\omega) -
\tfrac{1}{2}\{S(\omega)^\dag S(\omega), f\}\bigr)$ (`def:davies generator`). -/
def daviesTerm (H : Matrix ι ι ℂ) (G : ℝ → ℝ) (ω : ℝ) (S f : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  let Sω := bohrProj H ω S
  (G ω : ℂ) • (Sωᴴ * f * Sω - (1 / 2 : ℂ) • (Sωᴴ * Sω * f + f * (Sωᴴ * Sω)))

lemma daviesTerm_def (H : Matrix ι ι ℂ) (G : ℝ → ℝ) (ω : ℝ) (S f : Matrix ι ι ℂ) :
    daviesTerm H G ω S f =
      let Sω := bohrProj H ω S
      (G ω : ℂ) • (Sωᴴ * f * Sω - (1 / 2 : ℂ) • (Sωᴴ * Sω * f + f * (Sωᴴ * Sω))) := by
  rfl

/-- Davies Lindbladian generator $\mathcal{L}(f) = \sum_{\omega, S \in \mathcal{S}}
\mathcal{L}_{\omega, S}(f)$ (`def:davies dissipative part`). -/
def daviesGen (H : Matrix ι ι ℂ) (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ))
    (f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, daviesTerm H G ω S f

lemma daviesGen_def (H : Matrix ι ι ℂ) (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ))
    (f : Matrix ι ι ℂ) :
    daviesGen H G S_set f = ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, daviesTerm H G ω S f := by
  rfl

/-- Partition function trace $\mathrm{tr}(\exp(-\beta H))$ as a real number. -/
def gibbsPartition (H : Matrix ι ι ℂ) (β : ℝ) : ℝ :=
  (NormedSpace.exp (-(β • H))).trace.re

lemma gibbsPartition_def (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbsPartition H β = (NormedSpace.exp (-(β • H))).trace.re := by
  rfl

/-- Quantum Gibbs state $\rho_\beta = \exp(-\beta H) / \mathrm{tr}(\exp(-\beta H))$. -/
def gibbsMat (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (gibbsPartition H β)⁻¹ • NormedSpace.exp (-(β • H))

lemma gibbsMat_def (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbsMat H β = (gibbsPartition H β)⁻¹ • NormedSpace.exp (-(β • H)) := by
  rfl

/-- Real power $\rho_\beta^m$ of the quantum Gibbs state for $m \in \mathbb{R}$. -/
def gibbsPow (H : Matrix ι ι ℂ) (β m : ℝ) : Matrix ι ι ℂ :=
  (gibbsPartition H β ^ (-m)) • NormedSpace.exp (-((m * β) • H))

lemma gibbsPow_def (H : Matrix ι ι ℂ) (β m : ℝ) :
    gibbsPow H β m = (gibbsPartition H β ^ (-m)) • NormedSpace.exp (-((m * β) • H)) := by
  rfl

/-- Kubo--Martin--Schwinger (KMS) inner product
$\langle A, B \rangle_\rho = \mathrm{tr}(\rho^{1/2} A \rho^{1/2} B^\dag)$. -/
def kmsInner (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) : ℂ :=
  (gibbsPow H β (1 / 2) * A * gibbsPow H β (1 / 2) * Bᴴ).trace

lemma kmsInner_def (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) :
    kmsInner H β A B = (gibbsPow H β (1 / 2) * A * gibbsPow H β (1 / 2) * Bᴴ).trace := by
  rfl

/-- Squared KMS norm $\|A\|_\rho^2 = \mathrm{Re}\langle A, A \rangle_\rho$. -/
def kmsNormSq (H : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  (kmsInner H β A A).re

lemma kmsNormSq_def (H : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ) :
    kmsNormSq H β A = (kmsInner H β A A).re := by
  rfl

/-- Quantum variance $\mathrm{Var}_\rho(f) = \mathrm{Re}(\langle f, f \rangle_\rho -
\mathrm{tr}(\rho f)\,\mathrm{tr}(\rho f^\dag))$. -/
def qVar (H : Matrix ι ι ℂ) (β : ℝ) (f : Matrix ι ι ℂ) : ℝ :=
  (kmsInner H β f f - (gibbsMat H β * f).trace * (gibbsMat H β * fᴴ).trace).re

lemma qVar_def (H : Matrix ι ι ℂ) (β : ℝ) (f : Matrix ι ι ℂ) :
    qVar H β f =
      (kmsInner H β f f - (gibbsMat H β * f).trace * (gibbsMat H β * fᴴ).trace).re := by
  rfl

/-- Complex-valued Dirichlet form $-\langle \mathcal{L}(f), f \rangle_\rho$. -/
def dirichletFormC (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) : ℂ :=
  -kmsInner H β (daviesGen H G S_set f) f

lemma dirichletFormC_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) :
    dirichletFormC H β G S_set f = -kmsInner H β (daviesGen H G S_set f) f := by
  rfl

/-- Real-part Dirichlet form $\mathcal{E}_{\mathcal{L}}(f) =
\mathrm{Re}(-\langle \mathcal{L}(f), f \rangle_\rho)$ (equals
$-\langle \mathcal{L}(f), f \rangle_\rho$ under Davies detailed balance). -/
def dirichletForm (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) : ℝ :=
  (dirichletFormC H β G S_set f).re

lemma dirichletForm_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set f = (dirichletFormC H β G S_set f).re := by
  rfl

/-- Lindbladian Rayleigh quotient $\lambda_{\mathcal{L}}(f) =
\mathcal{E}_{\mathcal{L}}(f) / \mathrm{Var}_\rho(f)$ with the paper's convention
$\lambda_{\mathcal{L}}(f) = +\infty$ when $\mathrm{Var}_\rho(f) = 0$. -/
def rayleighQuotient (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) : ℝ≥0∞ :=
  if 0 < qVar H β f then ENNReal.ofReal (dirichletForm H β G S_set f / qVar H β f) else ⊤

lemma rayleighQuotient_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) :
    rayleighQuotient H β G S_set f =
      if 0 < qVar H β f then ENNReal.ofReal (dirichletForm H β G S_set f / qVar H β f) else ⊤ := by
  rfl

/-- Full Lindbladian spectral gap $\lambda_{\mathcal{L}} = \inf_f \lambda_{\mathcal{L}}(f)$
(`eq:spectral gap`). -/
def spectralGap (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) : ℝ≥0∞ :=
  ⨅ f : Matrix ι ι ℂ, rayleighQuotient H β G S_set f

lemma spectralGap_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) :
    spectralGap H β G S_set = ⨅ f : Matrix ι ι ℂ, rayleighQuotient H β G S_set f := by
  rfl

/-- Invariant-subspace spectral gap $\lambda_{\mathcal{L},\omega} = \inf_{f \in V_\omega}
\lambda_{\mathcal{L}}(f)$ (`eq:spectral gap on subspace`). -/
def subspaceSpectralGap (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (ω : ℝ) : ℝ≥0∞ :=
  ⨅ f : subspaceV H ω, rayleighQuotient H β G S_set f.1

lemma subspaceSpectralGap_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (ω : ℝ) :
    subspaceSpectralGap H β G S_set ω =
      ⨅ f : subspaceV H ω, rayleighQuotient H β G S_set f.1 := by
  rfl

/-- Hermitian-observable spectral gap $\lambda_{\mathcal{L}}^{\mathrm{H}} =
\inf_{f = f^\dag} \lambda_{\mathcal{L}}(f)$ (`eq:spectral gap hermitian`). -/
def hermSpectralGap (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) : ℝ≥0∞ :=
  ⨅ f : {f : Matrix ι ι ℂ // f.IsHermitian}, rayleighQuotient H β G S_set f.1

lemma hermSpectralGap_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) :
    hermSpectralGap H β G S_set =
      ⨅ f : {f : Matrix ι ι ℂ // f.IsHermitian}, rayleighQuotient H β G S_set f.1 := by
  rfl

/-- Hermitian-$V_0$ spectral gap $\lambda_{\mathcal{L},0}^{\mathrm{H}} =
\inf_{f \in V_0,\, f = f^\dag} \lambda_{\mathcal{L}}(f)$ (`eq:spectral gap hermitian`). -/
def subspaceHermSpectralGap (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) : ℝ≥0∞ :=
  ⨅ f : {f : Matrix ι ι ℂ // f ∈ subspaceV H 0 ∧ f.IsHermitian},
    rayleighQuotient H β G S_set f.1

lemma subspaceHermSpectralGap_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) :
    subspaceHermSpectralGap H β G S_set =
      ⨅ f : {f : Matrix ι ι ℂ // f ∈ subspaceV H 0 ∧ f.IsHermitian},
        rayleighQuotient H β G S_set f.1 := by
  rfl

end DaviesAndGibbs

section ClassicalChainAndAP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate that a unitary matrix `U ∈ unitaryGroup ι ℂ` is an orthonormal eigenbasis of `H`
with corresponding real eigenvalue function `E : ι → ℝ`. -/
def IsEigenbasisOf (H : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) : Prop :=
  (U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ (E i : ℂ))

lemma isEigenbasisOf_iff (H : Matrix ι ι ℂ) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) :
    IsEigenbasisOf H U E ↔
      (U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ) = Matrix.diagonal (fun i ↦ (E i : ℂ)) := by
  rfl

/-- Stationary probability weight $\pi(u_i) = \langle u_i | \rho | u_i \rangle$
(`def:classical Markov generator`). -/
def classicalPi (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix.unitaryGroup ι ℂ) (i : ι) : ℝ :=
  (((U : Matrix ι ι ℂ)ᴴ * gibbsMat H β * (U : Matrix ι ι ℂ)) i i).re

lemma classicalPi_def (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    classicalPi H β U i =
      (((U : Matrix ι ι ℂ)ᴴ * gibbsMat H β * (U : Matrix ι ι ℂ)) i i).re := by
  rfl

/-- Transition rate $P_{\mathcal{L},U}[u_i \to u_j] = G(E_j - E_i)
\sum_{S \in \mathcal{S}} |\langle u_i | S | u_j \rangle|^2$
(`def:classical Markov generator`). -/
def classicalRate (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ))
    (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) (i j : ι) : ℝ :=
  G (E j - E i) * ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j‖ ^ 2

lemma classicalRate_def (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ))
    (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) (i j : ι) :
    classicalRate G S_set U E i j =
      G (E j - E i) * ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j‖ ^ 2 := by
  rfl

/-- Classical Dirichlet form $\mathcal{E}_{\mathcal{L},U,\mathrm{cl}}(F)$
(`def:classical Markov generator`). -/
def classicalDirichlet (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ)
    (F : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
    (F i - F j) ^ 2 * classicalPi H β U i * classicalRate G S_set U E i j

lemma classicalDirichlet_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ)
    (F : ι → ℝ) :
    classicalDirichlet H β G S_set U E F =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (F i - F j) ^ 2 * classicalPi H β U i * classicalRate G S_set U E i j := by
  rfl

/-- Classical variance $\mathrm{Var}_\pi(F) = \mathbb{E}_\pi[F^2] - \mathbb{E}_\pi[F]^2$. -/
def classicalVar (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix.unitaryGroup ι ℂ)
    (F : ι → ℝ) : ℝ :=
  (∑ i : ι, classicalPi H β U i * F i ^ 2) - (∑ i : ι, classicalPi H β U i * F i) ^ 2

lemma classicalVar_def (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix.unitaryGroup ι ℂ)
    (F : ι → ℝ) :
    classicalVar H β U F =
      (∑ i : ι, classicalPi H β U i * F i ^ 2) - (∑ i : ι, classicalPi H β U i * F i) ^ 2 := by
  rfl

/-- Classical Markov Rayleigh quotient $\mathcal{E}_{\mathcal{L},U,\mathrm{cl}}(F) /
\mathrm{Var}_\pi(F)$ (`+\infty` if variance vanishes). -/
def classicalRayleigh (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ)
    (F : ι → ℝ) : ℝ≥0∞ :=
  if 0 < classicalVar H β U F then
    ENNReal.ofReal (classicalDirichlet H β G S_set U E F / classicalVar H β U F)
  else ⊤

lemma classicalRayleigh_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ)
    (F : ι → ℝ) :
    classicalRayleigh H β G S_set U E F =
      if 0 < classicalVar H β U F then
        ENNReal.ofReal (classicalDirichlet H β G S_set U E F / classicalVar H β U F)
      else ⊤ := by
  rfl

/-- Classical Markov generator spectral gap $\lambda_{\mathcal{L},U,\mathrm{cl}}$
(`def:classical Markov generator`). -/
def classicalSpectralGap (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) : ℝ≥0∞ :=
  ⨅ F : ι → ℝ, classicalRayleigh H β G S_set U E F

lemma classicalSpectralGap_def (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) :
    classicalSpectralGap H β G S_set U E = ⨅ F : ι → ℝ, classicalRayleigh H β G S_set U E F := by
  rfl

/-- Simple-spectrum predicate: all eigenvalues of `H` are distinct (no repeated eigenvalues). -/
def HasSimpleSpectrum (H : Matrix ι ι ℂ) : Prop :=
  (specMultiset H).Nodup

lemma hasSimpleSpectrum_iff (H : Matrix ι ι ℂ) :
    HasSimpleSpectrum H ↔ (specMultiset H).Nodup := by
  rfl

/-- Simple Bohr-spectrum predicate (`intro.tex` footnote 2): distinct eigenvalue pairs yield
distinct nonzero energy differences $E_j - E_k \ne E_{j'} - E_{k'}$ whenever $(j, k) \ne (j', k')$
for $j \ne k$ and $j' \ne k'$. -/
def HasSimpleBohrSpectrum (H : Matrix ι ι ℂ) : Prop :=
  ∃ hH : H.IsHermitian, Function.Injective hH.eigenvalues ∧
    ∀ i j i' j' : ι, i ≠ j → i' ≠ j' →
      hH.eigenvalues i - hH.eigenvalues j = hH.eigenvalues i' - hH.eigenvalues j' →
      i = i' ∧ j = j'

lemma hasSimpleBohrSpectrum_iff (H : Matrix ι ι ℂ) :
    HasSimpleBohrSpectrum H ↔
      ∃ hH : H.IsHermitian, Function.Injective hH.eigenvalues ∧
        ∀ i j i' j' : ι, i ≠ j → i' ≠ j' →
          hH.eigenvalues i - hH.eigenvalues j = hH.eigenvalues i' - hH.eigenvalues j' →
          i = i' ∧ j = j' := by
  rfl

end ClassicalChainAndAP

section ArithmeticProgressions

/-- Multiset arithmetic progression of length `D`: there exist `a, b : ℝ` such that
`{a, a + b, ..., a + (D - 1)b} ⊆ M` as multisets. -/
def HasMultisetAP (M : Multiset ℝ) (D : ℕ) : Prop :=
  ∃ a b : ℝ, Multiset.ofList (List.ofFn fun k : Fin D ↦ a + (k : ℝ) * b) ≤ M

lemma hasMultisetAP_iff (M : Multiset ℝ) (D : ℕ) :
    HasMultisetAP M D ↔
      ∃ a b : ℝ, Multiset.ofList (List.ofFn fun k : Fin D ↦ a + (k : ℝ) * b) ≤ M := by
  rfl

/-- Proper arithmetic progression of length `D` with nonzero common difference `b ≠ 0`. -/
def HasProperAP (S : Set ℝ) (D : ℕ) : Prop :=
  ∃ a b : ℝ, b ≠ 0 ∧ ∀ k : Fin D, a + (k : ℝ) * b ∈ S

lemma hasProperAP_iff (S : Set ℝ) (D : ℕ) :
    HasProperAP S D ↔ ∃ a b : ℝ, b ≠ 0 ∧ ∀ k : Fin D, a + (k : ℝ) * b ∈ S := by
  rfl

/-- Arithmetic progression of length `D` with prescribed step `b = ω`. -/
def HasAPWithStep (S : Set ℝ) (D : ℕ) (ω : ℝ) : Prop :=
  ∃ a : ℝ, ∀ k : Fin D, a + (k : ℝ) * ω ∈ S

lemma hasAPWithStep_iff (S : Set ℝ) (D : ℕ) (ω : ℝ) :
    HasAPWithStep S D ω ↔ ∃ a : ℝ, ∀ k : Fin D, a + (k : ℝ) * ω ∈ S := by
  rfl

end ArithmeticProgressions

end Papers.arxiv_2510_07267
