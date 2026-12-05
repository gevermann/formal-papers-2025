module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

/-!
# Lindblad Effective-Hamiltonian Rewrite and Exact Two-Time Duhamel Principle

This module formalizes the analytical foundations in Section 1 and Section 2.0 of
Hu, Appelö, and Cheng (`arXiv:2511.12012v1`) for finite-dimensional Lindblad master equations with
time-dependent Hamiltonians:

1. **Drift-control Hamiltonians, Kraus maps, trace renormalization, and closed-system reduction**:
   we define `driftControlHamiltonian`, `krausJumpMap`, `adjointKrausMap`, `traceRenormalize`, and
   `vonNeumannTrajectory`, establish Choi's complete positivity characterization in the adjoint
   Kraus convention (`isCompletelyPositive_iff_exists_adjointKraus`), prove density-matrix
   normalization for nonzero positive semidefinite states (`isDensityMatrix_traceRenormalize`), and
   prove unitary evolution, density-matrix preservation, and rank invariance (in particular rank-one
   preservation) for the closed-system von Neumann reduction.
2. **Steinbach effective-Hamiltonian rewrite**: we define `effectiveHamiltonian`
   ($H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} \sum_\alpha L_\alpha^* L_\alpha$) and
   `effectiveGenerator` ($J = -\mathrm{i} H_{\mathrm{eff}}$), and prove the exact algebraic
   identity `gklsGenerator_eq_effectiveGenerator_add_krausJumpMap` rewriting the GKLS generator as
   $J \rho + \rho J^* + \mathcal{L}_L \rho$ whenever $H$ is Hermitian.
3. **Homogeneous factor ODE and two-parameter flow conjugation**: we prove product-rule transfer
   from rectangular factor trajectories $V'(t) = J(t) V(t)$ to positive semidefinite trajectories
   $\rho(t) = V(t) V(t)^*$ (`hasDerivAt_mul_conjTranspose_of_factor`,
   `hasDerivWithinAt_mul_conjTranspose_of_factor`), together with forward differentiation and
   uniqueness of the flow-operator conjugation $\rho(t) = U(t, s) \rho(s) U(t, s)^*$ both globally
   on $\mathbb{R}$ and on compact intervals $[a, b]$ via `TauCeti.extendIcc`.
4. **Exact two-time Duhamel principle and Lindblad trajectory properties**: we prove the two-way
   equivalence `hasDerivAt_gklsGenerator_iff_duhamel` between the differential Lindblad master
   equation and the two-time Duhamel integral equation, compact-interval Duhamel formulas on
   $[a, b]$ (`duhamel_of_hasDerivWithinAt_gklsGenerator`,
   `duhamel_of_hasDerivWithinAt_gklsGenerator_of_continuous`), the Kraus-factored integral
   identity `integral_linearPropagator_krausJumpMap_conj`, exact trace conservation
   `trace_eq_of_hasDerivAt_gklsGenerator`, global existence and uniqueness
   (`eq_of_hasDerivAt_gklsGenerator`, `existsUnique_hasDerivAt_gklsGenerator`), forward positive
   semidefiniteness and density-matrix preservation via continuous-time Duhamel Picard iteration
   (`posSemidef_of_hasDerivAt_gklsGenerator`, `isDensityMatrix_of_hasDerivAt_gklsGenerator`), and
   a concrete `Fin 2` single-qubit trajectory witness
   (`exists_fin_two_lindblad_duhamel_trajectory`).

## Main declarations

- `driftControlHamiltonian`, `isHermitian_driftControlHamiltonian`
- `krausJumpMap`, `isCompletelyPositive_krausJumpMap`, `posSemidef_krausJumpMap`
- `adjointKrausMap`, `adjointKrausMap_eq_krausJumpMap`,
  `isCompletelyPositive_adjointKrausMap`, `isCompletelyPositive_iff_exists_adjointKraus`
- `traceRenormalize`, `trace_ne_zero_of_posSemidef_ne_zero`,
  `isDensityMatrix_traceRenormalize`
- `gklsGenerator_zero_jumps`, `vonNeumannTrajectory`, `hasDerivAt_vonNeumannTrajectory`,
  `isDensityMatrix_vonNeumannTrajectory`, `rank_vonNeumannTrajectory`,
  `rank_vonNeumannTrajectory_eq_one`
- `effectiveHamiltonian`, `effectiveGenerator`, `conjTranspose_effectiveGenerator`,
  `gklsGenerator_eq_effectiveGenerator_add_krausJumpMap`
- `hasDerivAt_mul_conjTranspose_of_factor`, `hasDerivWithinAt_mul_conjTranspose_of_factor`,
  `hasDerivAt_linearPropagator_conj`, `eq_linearPropagator_conj_of_hasDerivAt_homogeneous`,
  `eq_linearPropagator_extendIcc_conj_of_hasDerivWithinAt_homogeneous`
- `hasDerivAt_gklsGenerator_iff_duhamel`, `duhamel_of_hasDerivAt_gklsGenerator`,
  `duhamel_of_hasDerivWithinAt_gklsGenerator`,
  `duhamel_of_hasDerivWithinAt_gklsGenerator_of_continuous`,
  `integral_linearPropagator_krausJumpMap_conj`, `trace_eq_of_hasDerivAt_gklsGenerator`,
  `eq_of_hasDerivAt_gklsGenerator`, `existsUnique_hasDerivAt_gklsGenerator`,
  `posSemidef_of_hasDerivAt_gklsGenerator`, `isDensityMatrix_of_hasDerivAt_gklsGenerator`,
  `exists_fin_two_lindblad_duhamel_trajectory`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 1 (`\label{eqn_master}`, lines 41–64): `driftControlHamiltonian`, `krausJumpMap`,
  `adjointKrausMap`, `isCompletelyPositive_iff_exists_adjointKraus`, `traceRenormalize`,
  `isDensityMatrix_traceRenormalize`, `gklsGenerator_zero_jumps`, `vonNeumannTrajectory`,
  `hasDerivAt_vonNeumannTrajectory`, `isDensityMatrix_vonNeumannTrajectory`,
  `rank_vonNeumannTrajectory`.
- Section 2.0 (`\label{sec: scheme}`, `\label{eqn: master_rewrite}`, lines 74–79):
  `effectiveHamiltonian`, `effectiveGenerator`, `effectiveGenerator_eq`,
  `conjTranspose_effectiveGenerator`, `gklsGenerator_eq_effectiveGenerator_add_krausJumpMap`.
- Section 2.0 (`\label{model: rho_homogene}`, `\label{eqn: homogeneous}`, `\label{eqn: rho}`,
  lines 80–95): `hasDerivAt_mul_conjTranspose_of_factor`,
  `hasDerivWithinAt_mul_conjTranspose_of_factor`, `hasDerivAt_linearPropagator_conj`,
  `eq_linearPropagator_conj_of_hasDerivAt_homogeneous`,
  `eq_linearPropagator_extendIcc_conj_of_hasDerivWithinAt_homogeneous`,
  `factor_mul_conjTranspose_eq_linearPropagator_conj`.
- Section 2.0–2.1 (`\label{eqn: rho_n+1}`, lines 97–110): `hasDerivAt_gklsGenerator_iff_duhamel`,
  `duhamel_of_hasDerivWithinAt_gklsGenerator`,
  `duhamel_of_hasDerivWithinAt_gklsGenerator_of_continuous`,
  `integral_linearPropagator_krausJumpMap_conj`, `trace_eq_of_hasDerivAt_gklsGenerator`,
  `eq_of_hasDerivAt_gklsGenerator`, `posSemidef_of_hasDerivAt_gklsGenerator`,
  `isDensityMatrix_of_hasDerivAt_gklsGenerator`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set intervalIntegral
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12012

/-! ### Section 1: Drift-Control Hamiltonians, Kraus Jump Maps, and Trace Renormalization -/

section AlgebraicFoundations

/-- System Hamiltonian $H(t) = H_d + H_c(t)$ combining a time-independent drift Hamiltonian $H_d$
and a time-dependent control Hamiltonian $H_c(t)$. -/
def driftControlHamiltonian {n : Type*} (Hd : Matrix n n ℂ) (Hc : ℝ → Matrix n n ℂ)
    (t : ℝ) : Matrix n n ℂ :=
  Hd + Hc t

theorem driftControlHamiltonian_def {n : Type*} (Hd : Matrix n n ℂ) (Hc : ℝ → Matrix n n ℂ) :
    driftControlHamiltonian Hd Hc = fun t ↦ Hd + Hc t := rfl

@[simp, grind =]
theorem driftControlHamiltonian_apply {n : Type*} (Hd : Matrix n n ℂ) (Hc : ℝ → Matrix n n ℂ)
    (t : ℝ) :
    driftControlHamiltonian Hd Hc t = Hd + Hc t := rfl

/-- When both the drift Hamiltonian $H_d$ and the control value $H_c(t)$ are Hermitian, the total
Hamiltonian `driftControlHamiltonian Hd Hc t` is Hermitian. -/
theorem isHermitian_driftControlHamiltonian {n : Type*} {Hd : Matrix n n ℂ}
    {Hc : ℝ → Matrix n n ℂ} (hHd : Hd.IsHermitian) {t : ℝ} (hHc : (Hc t).IsHermitian) :
    (driftControlHamiltonian Hd Hc t).IsHermitian :=
  hHd.add hHc

/-- The Kraus jump superoperator $\mathcal{L}_L(\rho) = \sum_{\alpha} L_\alpha \rho L_\alpha^*$
associated with a finite family of jump operators $L : \iota \to M_n(\mathbb{C})$. -/
def krausJumpMap {n ι : Type*} [Fintype n] [Fintype ι] (L : ι → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := ∑ α : ι, L α * ρ * (L α)ᴴ
  map_add' ρ₁ ρ₂ := by simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem krausJumpMap_def {n ι : Type*} [Fintype n] [Fintype ι] (L : ι → Matrix n n ℂ) :
    ⇑(krausJumpMap L) = fun ρ ↦ ∑ α : ι, L α * ρ * (L α)ᴴ := rfl

@[simp, grind =]
theorem krausJumpMap_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    krausJumpMap L ρ = ∑ α : ι, L α * ρ * (L α)ᴴ := rfl

@[simp]
theorem krausJumpMap_zero {n ι : Type*} [Fintype n] [Fintype ι] :
    krausJumpMap (0 : ι → Matrix n n ℂ) = 0 := by
  ext ρ i j
  simp

/-- Every Kraus jump superoperator $\rho \mapsto \sum_\alpha L_\alpha \rho L_\alpha^*$ is
completely positive. -/
theorem isCompletelyPositive_krausJumpMap {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) :
    IsCompletelyPositive (krausJumpMap L) :=
  isCompletelyPositive_of_eq_sum_mul_conjTranspose L (krausJumpMap_apply L)

/-- Applying `krausJumpMap L` to a positive semidefinite matrix preserves positive
semidefiniteness. -/
theorem posSemidef_krausJumpMap {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (krausJumpMap L ρ).PosSemidef :=
  (isCompletelyPositive_krausJumpMap L).posSemidef hρ

/-- Adjoint-convention Kraus map $\mathcal{G}(\rho) = \sum_l G_l^* \rho G_l$ associated with a
finite operator family $G : \iota \to M_n(\mathbb{C})$. -/
def adjointKrausMap {n ι : Type*} [Fintype n] [Fintype ι] (G : ι → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := ∑ l : ι, (G l)ᴴ * ρ * G l
  map_add' ρ₁ ρ₂ := by simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem adjointKrausMap_def {n ι : Type*} [Fintype n] [Fintype ι] (G : ι → Matrix n n ℂ) :
    ⇑(adjointKrausMap G) = fun ρ ↦ ∑ l : ι, (G l)ᴴ * ρ * G l := rfl

@[simp, grind =]
theorem adjointKrausMap_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (G : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    adjointKrausMap G ρ = ∑ l : ι, (G l)ᴴ * ρ * G l := rfl

/-- `adjointKrausMap G` coincides with `krausJumpMap` applied to the family `l ↦ (G l)ᴴ`. -/
theorem adjointKrausMap_eq_krausJumpMap {n ι : Type*} [Fintype n] [Fintype ι]
    (G : ι → Matrix n n ℂ) :
    adjointKrausMap G = krausJumpMap (fun l ↦ (G l)ᴴ) := by
  ext ρ i j
  simp [conjTranspose_conjTranspose]

/-- Every adjoint-convention Kraus map $\rho \mapsto \sum_l G_l^* \rho G_l$ is completely
positive. -/
theorem isCompletelyPositive_adjointKrausMap {n ι : Type*} [Fintype n] [Fintype ι]
    (G : ι → Matrix n n ℂ) :
    IsCompletelyPositive (adjointKrausMap G) := by
  rw [adjointKrausMap_eq_krausJumpMap]
  exact isCompletelyPositive_krausJumpMap _

/-- Applying `adjointKrausMap G` to a positive semidefinite matrix preserves positive
semidefiniteness. -/
theorem posSemidef_adjointKrausMap {n ι : Type*} [Fintype n] [Fintype ι]
    (G : ι → Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (adjointKrausMap G ρ).PosSemidef :=
  (isCompletelyPositive_adjointKrausMap G).posSemidef hρ

/-- **Choi's Theorem (adjoint Kraus convention)**: a linear map
$\Phi \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$ is completely positive if and only if it is
represented as `adjointKrausMap G` ($\rho \mapsto \sum_l G_l^* \rho G_l$) for an operator family
$G : (n \times n) \to M_n(\mathbb{C})$. -/
theorem isCompletelyPositive_iff_exists_adjointKraus {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    IsCompletelyPositive Φ ↔
      ∃ G : (n × n) → Matrix n n ℂ, Φ = adjointKrausMap G := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨G, hG⟩ ↦ hG ▸ isCompletelyPositive_adjointKrausMap G⟩
  obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  refine ⟨fun l ↦ (L l)ᴴ, LinearMap.ext fun ρ ↦ ?_⟩
  rw [hL ρ, adjointKrausMap_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [conjTranspose_conjTranspose]

/-- Nonlinear trace renormalization $\rho \mapsto \mathrm{Tr}(\rho)^{-1} \rho$ normalizing any
nonzero positive semidefinite matrix to unit trace. -/
def traceRenormalize {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (ρ.trace)⁻¹ • ρ

theorem traceRenormalize_def {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) :
    traceRenormalize ρ = (ρ.trace)⁻¹ • ρ := rfl

@[simp]
theorem traceRenormalize_of_trace_eq_one {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : ρ.trace = 1) :
    traceRenormalize ρ = ρ := by
  rw [traceRenormalize_def, hρ, inv_one, one_smul]

/-- Every nonzero positive semidefinite complex matrix has nonzero trace. -/
theorem trace_ne_zero_of_posSemidef_ne_zero {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hne : ρ ≠ 0) :
    ρ.trace ≠ 0 := by
  have hpos := hρ.re_trace_pos_of_ne_zero hne
  intro htr
  rw [htr, RCLike.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Trace renormalization maps every nonzero positive semidefinite matrix to a quantum density
matrix. -/
theorem isDensityMatrix_traceRenormalize {n : Type*} [Fintype n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hne : ρ ≠ 0) :
    (traceRenormalize ρ).IsDensityMatrix := by
  have hpos : 0 < ρ.trace.re := hρ.re_trace_pos_of_ne_zero hne
  have htr_real : (ρ.trace.re : ℂ) = ρ.trace := by
    apply Complex.conj_eq_iff_re.mp
    change star ρ.trace = ρ.trace
    rw [← trace_conjTranspose, hρ.isHermitian.eq]
  have hsmul : traceRenormalize ρ = (ρ.trace.re)⁻¹ • ρ := by
    ext i j
    simp only [traceRenormalize_def, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_inv, htr_real]
  refine isDensityMatrix_iff.mpr ⟨hsmul ▸ hρ.smul (inv_nonneg.mpr hpos.le), ?_⟩
  rw [traceRenormalize_def, trace_smul, smul_eq_mul,
    inv_mul_cancel₀ (trace_ne_zero_of_posSemidef_ne_zero hρ hne)]

/-- When the jump operators vanish (`L = 0`), the GKLS generator reduces to the closed-system
von Neumann commutator $-\mathrm{i}(H \rho - \rho H)$. -/
theorem gklsGenerator_zero_jumps {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    gklsGenerator H (0 : ι → Matrix n n ℂ) ρ = (-Complex.I) • (H * ρ - ρ * H) := by
  simp [gklsGenerator_apply]

/-! ### Section 2.0: Steinbach Effective-Hamiltonian Rewrite -/

/-- The non-Hermitian effective Hamiltonian
$H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} \sum_\alpha L_\alpha^* L_\alpha$ from the Steinbach
reformulation of the Lindblad equation. -/
def effectiveHamiltonian {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  H + (1 / (2 * Complex.I)) • ∑ α : ι, (L α)ᴴ * L α

theorem effectiveHamiltonian_def {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    effectiveHamiltonian H L =
      H + (1 / (2 * Complex.I)) • ∑ α : ι, (L α)ᴴ * L α := rfl

/-- Effective homogeneous generator $J = -\mathrm{i} H_{\mathrm{eff}} = -\mathrm{i} H - \frac{1}{2}
\sum_\alpha L_\alpha^* L_\alpha$ governing the coherent-damping flow operator. -/
def effectiveGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • effectiveHamiltonian H L

theorem effectiveGenerator_def {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    effectiveGenerator H L = (-Complex.I) • effectiveHamiltonian H L := rfl

@[simp, grind =]
theorem effectiveGenerator_eq {n ι : Type*} [Fintype n] [Fintype ι]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    effectiveGenerator H L =
      (-Complex.I) • H - (1 / 2 : ℂ) • ∑ α : ι, (L α)ᴴ * L α := by
  have hI : (-Complex.I) * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  rw [effectiveGenerator_def, effectiveHamiltonian_def, smul_add, smul_smul, hI,
    neg_smul (1 / 2 : ℂ), ← sub_eq_add_neg]

/-- Conjugate transpose of `effectiveGenerator H L` for Hermitian $H$:
$J^* = \mathrm{i} H - \frac{1}{2} \sum_\alpha L_\alpha^* L_\alpha$. -/
theorem conjTranspose_effectiveGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    (effectiveGenerator H L)ᴴ =
      Complex.I • H - (1 / 2 : ℂ) • ∑ α : ι, (L α)ᴴ * L α := by
  simp only [effectiveGenerator_eq, conjTranspose_sub, conjTranspose_smul, conjTranspose_sum,
    conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, RCLike.star_def, map_neg,
    Complex.conj_I, neg_neg, map_div₀, map_one, map_ofNat]

/-- **Steinbach Effective-Hamiltonian Rewrite**: for Hermitian $H$, the GKLS generator decomposes as
$\mathcal{L}_{H,L}(\rho) = J \rho + \rho J^* + \mathcal{L}_L(\rho)$, where
$J = \mathrm{effectiveGenerator}(H, L)$ and $\mathcal{L}_L = \mathrm{krausJumpMap}(L)$. -/
theorem gklsGenerator_eq_effectiveGenerator_add_krausJumpMap {n ι : Type*}
    [Fintype n] [Fintype ι] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    gklsGenerator H L ρ =
      effectiveGenerator H L * ρ + ρ * (effectiveGenerator H L)ᴴ + krausJumpMap L ρ := by
  rw [conjTranspose_effectiveGenerator hH L, effectiveGenerator_eq, krausJumpMap_apply,
    gklsGenerator_apply]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    neg_mul]
  have hsum : (-(1 / 2 : ℂ) * ∑ α : ι, ((L α)ᴴ * (L α * ρ)) i j) +
      (-(1 / 2 : ℂ) * ∑ α : ι, (ρ * ((L α)ᴴ * L α)) i j) +
        ∑ α : ι, (L α * (ρ * (L α)ᴴ)) i j =
      ∑ α : ι, ((L α * (ρ * (L α)ᴴ)) i j -
        (1 / 2 : ℂ) * (((L α)ᴴ * (L α * ρ)) i j + (ρ * ((L α)ᴴ * L α)) i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hsum

end AlgebraicFoundations

/-! ### Operator-Norm Calculus, Closed-System Evolution, Homogeneous Flows, and Duhamel Principle -/

section OperatorNormDynamics

open scoped Matrix.Norms.Operator Topology
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! #### Private continuous-linear-map and integral helpers under `Matrix.Norms.Operator` -/

private def conjTransposeCLM (n m : Type*) [Fintype n] [Fintype m] :
    Matrix n m ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }

private def matrixMulCLM (n m k : Type*) [Fintype n] [Fintype m] [Fintype k] :
    Matrix n m ℂ →L[ℝ] Matrix m k ℂ →L[ℝ] Matrix n k ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := fun r B ↦ Matrix.mul_smul A r B }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun r A ↦ by ext B i j; simp [Matrix.smul_mul] }
    1 (fun A B ↦ by dsimp; simpa only [one_mul] using linfty_opNorm_mul A B)

private lemma hasDerivAt_conjTranspose {n m : Type*} [Fintype n] [Fintype m]
    {f : ℝ → Matrix n m ℂ} {f' : Matrix n m ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᴴ) (f'ᴴ) t :=
  (conjTransposeCLM n m).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivWithinAt_conjTranspose {n m : Type*} [Fintype n] [Fintype m]
    {f : ℝ → Matrix n m ℂ} {f' : Matrix n m ℂ} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' S t) :
    HasDerivWithinAt (fun s ↦ (f s)ᴴ) (f'ᴴ) S t :=
  (conjTransposeCLM n m).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivAt_matrix_mul {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    {f : ℝ → Matrix n m ℂ} {g : ℝ → Matrix m k ℂ} {f' : Matrix n m ℂ} {g' : Matrix m k ℂ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  have hb := (((matrixMulCLM n m k).isBoundedBilinearMap.hasFDerivAt
    (f t, g t)).comp t (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt
  refine hb.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply]
  exact add_comm (f t * g') (f' * g t)

private lemma hasDerivWithinAt_matrix_mul {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    {f : ℝ → Matrix n m ℂ} {g : ℝ → Matrix m k ℂ} {f' : Matrix n m ℂ} {g' : Matrix m k ℂ}
    {S : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' S t) (hg : HasDerivWithinAt g g' S t) :
    HasDerivWithinAt (fun s ↦ f s * g s) (f' * g t + f t * g') S t := by
  have hb := (((matrixMulCLM n m k).isBoundedBilinearMap.hasFDerivAt
    (f t, g t)).comp_hasFDerivWithinAt t
      (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt)).hasDerivWithinAt
  refine hb.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply]
  exact add_comm (f t * g') (f' * g t)

private lemma continuous_conjTranspose_comp {X n m : Type*} [TopologicalSpace X]
    [Fintype n] [Fintype m] {f : X → Matrix n m ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ (f x)ᴴ) :=
  (conjTransposeCLM n m).continuous.comp hf

private lemma continuousOn_conjTranspose_comp {X n m : Type*} [TopologicalSpace X]
    [Fintype n] [Fintype m] {S : Set X} {f : X → Matrix n m ℂ} (hf : ContinuousOn f S) :
    ContinuousOn (fun x ↦ (f x)ᴴ) S :=
  (conjTransposeCLM n m).continuous.comp_continuousOn hf

private lemma continuous_mul_mul_conjTranspose {X n : Type*} [TopologicalSpace X] [Fintype n]
    {A B C : X → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous (fun x ↦ A x * B x * (C x)ᴴ) :=
  (matrixMulCLM n n n).isBoundedBilinearMap.continuous.comp
    (((matrixMulCLM n n n).isBoundedBilinearMap.continuous.comp (hA.prodMk hB)).prodMk
      (continuous_conjTranspose_comp hC))

private lemma continuousOn_mul_mul_conjTranspose {X n : Type*} [TopologicalSpace X] [Fintype n]
    {S : Set X} {A B C : X → Matrix n n ℂ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) (hC : ContinuousOn C S) :
    ContinuousOn (fun x ↦ A x * B x * (C x)ᴴ) S :=
  (matrixMulCLM n n n).isBoundedBilinearMap.continuous.comp_continuousOn
    (((matrixMulCLM n n n).isBoundedBilinearMap.continuous.comp_continuousOn (hA.prodMk hB)).prodMk
      (continuousOn_conjTranspose_comp hC))

private lemma continuous_effectiveGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (L : ι → Matrix n n ℂ) :
    Continuous (fun s ↦ effectiveGenerator (H s) L) := by
  simp_rw [effectiveGenerator_eq]
  exact (hH.const_smul (-Complex.I)).sub continuous_const

private def traceCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)

private def krausJumpMapCLM {n ι : Type*} [Fintype n] [Fintype ι] (L : ι → Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap ((krausJumpMap L).restrictScalars ℝ)

private def gklsGeneratorMapCLM {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) (H : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  let commMap : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        ((gklsGenerator A (0 : ι → Matrix n n ℂ)).restrictScalars ℝ)
      map_add' := fun A₁ A₂ ↦ by
        ext ρ i j
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.restrictScalars_apply, gklsGenerator_zero_jumps, add_mul, mul_add, smul_sub,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r A ↦ by
        ext ρ i j
        simp only [RingHom.id_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.restrictScalars_apply, gklsGenerator_zero_jumps, Matrix.smul_mul,
          Matrix.mul_smul, smul_sub, Complex.real_smul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring }
  LinearMap.toContinuousLinearMap commMap H +
    LinearMap.toContinuousLinearMap ((gklsGenerator 0 L).restrictScalars ℝ)

private lemma gklsGeneratorMapCLM_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (L : ι → Matrix n n ℂ) (H ρ : Matrix n n ℂ) :
    gklsGeneratorMapCLM L H ρ = gklsGenerator H L ρ := by
  simp [gklsGeneratorMapCLM, LinearMap.coe_toContinuousLinearMap', gklsGenerator_apply]

private lemma continuous_gklsGeneratorMapCLM {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (L : ι → Matrix n n ℂ) :
    Continuous (fun t ↦ gklsGeneratorMapCLM L (H t)) := by
  unfold gklsGeneratorMapCLM
  exact ((LinearMap.toContinuousLinearMap _).continuous.comp hH).add continuous_const

/-! #### Closed-system von Neumann trajectory, unitarity, and rank preservation -/

/-- Closed-system von Neumann trajectory $\rho(t) = U(t, 0) \rho_0 U(t, 0)^*$, where
$U = \mathrm{linearPropagator}(s \mapsto -\mathrm{i} H(s))$ is the unitary propagator generated by
the time-dependent Hamiltonian $H$. -/
def vonNeumannTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → Matrix n n ℂ) (ρ0 : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0 * ρ0 *
    (TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0)ᴴ

theorem vonNeumannTrajectory_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → Matrix n n ℂ) (ρ0 : Matrix n n ℂ) (t : ℝ) :
    vonNeumannTrajectory H ρ0 t =
      TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0 * ρ0 *
        (TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0)ᴴ := rfl

@[simp]
theorem vonNeumannTrajectory_zero {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → Matrix n n ℂ) (ρ0 : Matrix n n ℂ) :
    vonNeumannTrajectory H ρ0 0 = ρ0 := by
  simp [vonNeumannTrajectory_def, TauCeti.linearPropagator_def]

/-- **Time derivative of the von Neumann trajectory**: for continuous $H$ with $H(t)$ Hermitian,
`vonNeumannTrajectory H ρ0` solves the von Neumann equation
$\rho'(t) = -\mathrm{i}(H(t)\rho(t) - \rho(t)H(t))$. -/
theorem hasDerivAt_vonNeumannTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) {t : ℝ} (hHerm : (H t).IsHermitian)
    (ρ0 : Matrix n n ℂ) :
    HasDerivAt (vonNeumannTrajectory H ρ0)
      ((-Complex.I) • (H t * vonNeumannTrajectory H ρ0 t -
        vonNeumannTrajectory H ρ0 t * H t)) t := by
  have hM : Continuous (fun s ↦ (-Complex.I) • H s) := hH.const_smul (-Complex.I)
  set U : ℝ → Matrix n n ℂ := fun τ ↦ TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) τ 0
  have hU : HasDerivAt U ((-Complex.I) • H t * U t) t :=
    TauCeti.hasDerivAt_linearPropagator_left hM t 0
  have hUρ : HasDerivAt (fun τ ↦ U τ * ρ0) (((-Complex.I) • H t * U t) * ρ0) t := by
    simpa only [mul_zero, add_zero] using hasDerivAt_matrix_mul hU (hasDerivAt_const t ρ0)
  refine (hasDerivAt_matrix_mul hUρ (hasDerivAt_conjTranspose hU)).congr_deriv ?_
  simp only [vonNeumannTrajectory_def, U, conjTranspose_mul, conjTranspose_smul, hHerm.eq,
    RCLike.star_def, map_neg, Complex.conj_I, neg_neg, smul_mul_assoc, mul_smul_comm, smul_sub,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
  ring

/-- For a continuous Hermitian Hamiltonian path $H$, `vonNeumannTrajectory H ρ0` preserves
density-matrix membership at every time $t \in \mathbb{R}$. -/
theorem isDensityMatrix_vonNeumannTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ s, (H s).IsHermitian)
    {ρ0 : Matrix n n ℂ} (hρ0 : ρ0.IsDensityMatrix) (t : ℝ) :
    (vonNeumannTrajectory H ρ0 t).IsDensityMatrix := by
  have hM : Continuous (fun s ↦ (-Complex.I) • H s) := hH.const_smul (-Complex.I)
  have hskew : ∀ s, ((-Complex.I) • H s)ᴴ = -((-Complex.I) • H s) := fun s ↦ by
    rw [conjTranspose_smul, (hHerm s).eq]
    simp [RCLike.star_def]
  have hU : star (TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0) *
      TauCeti.linearPropagator (fun s ↦ (-Complex.I) • H s) t 0 = 1 :=
    mem_unitaryGroup_iff'.mp (linearPropagator_mem_unitaryGroup hM hskew t 0)
  rw [star_eq_conjTranspose] at hU
  exact hρ0.conj_of_conjTranspose_mul_self hU

private lemma rank_conj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : IsUnit U) (ρ : Matrix n n ℂ) :
    (U * ρ * Uᴴ).rank = ρ.rank := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hdetH : IsUnit (Uᴴ).det := by rw [det_conjTranspose]; exact hdet.star
  rw [rank_mul_eq_left_of_isUnit_det Uᴴ (U * ρ) hdetH,
    rank_mul_eq_right_of_isUnit_det U ρ hdet]

/-- Closed-system von Neumann evolution preserves matrix rank at all times $t \in \mathbb{R}$. -/
@[simp]
theorem rank_vonNeumannTrajectory {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (ρ0 : Matrix n n ℂ) (t : ℝ) :
    (vonNeumannTrajectory H ρ0 t).rank = ρ0.rank :=
  rank_conj_of_isUnit (TauCeti.isUnit_linearPropagator (hH.const_smul (-Complex.I)) t 0) ρ0

/-- When the initial state $\rho_0$ has rank $1$, the closed-system von Neumann trajectory has
rank $1$ at every time $t \in \mathbb{R}$. -/
theorem rank_vonNeumannTrajectory_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) {ρ0 : Matrix n n ℂ} (hρ0 : ρ0.rank = 1)
    (t : ℝ) :
    (vonNeumannTrajectory H ρ0 t).rank = 1 := by
  rw [rank_vonNeumannTrajectory hH ρ0 t, hρ0]

/-! #### Section 2.0: Homogeneous Factor ODE and Flow-Operator Conjugation -/

/-- **Homogeneous factor differentiation (`HasDerivAt`)**: if a rectangular factor path
$V : \mathbb{R} \to M_{n \times m}(\mathbb{C})$ satisfies $V'(t) = J(t) V(t)$ at $t$, then the
positive semidefinite product $\rho(s) = V(s) V(s)^*$ satisfies
$\rho'(t) = J(t) \rho(t) + \rho(t) J(t)^*$ at $t$. -/
theorem hasDerivAt_mul_conjTranspose_of_factor {n m : Type*} [Fintype n] [Fintype m]
    {J : ℝ → Matrix n n ℂ} {V : ℝ → Matrix n m ℂ} {t : ℝ}
    (hV : HasDerivAt V (J t * V t) t) :
    HasDerivAt (fun s ↦ V s * (V s)ᴴ)
      (J t * (V t * (V t)ᴴ) + (V t * (V t)ᴴ) * (J t)ᴴ) t := by
  refine (hasDerivAt_matrix_mul hV (hasDerivAt_conjTranspose hV)).congr_deriv ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Homogeneous factor differentiation (`HasDerivWithinAt`)**: if $V$ has derivative
$J(t) V(t)$ within $S$ at $t$, then $s \mapsto V(s) V(s)^*$ has derivative
$J(t) (V(t) V(t)^*) + (V(t) V(t)^*) J(t)^*$ within $S$ at $t$. -/
theorem hasDerivWithinAt_mul_conjTranspose_of_factor {n m : Type*} [Fintype n] [Fintype m]
    {J : ℝ → Matrix n n ℂ} {V : ℝ → Matrix n m ℂ} {S : Set ℝ} {t : ℝ}
    (hV : HasDerivWithinAt V (J t * V t) S t) :
    HasDerivWithinAt (fun s ↦ V s * (V s)ᴴ)
      (J t * (V t * (V t)ᴴ) + (V t * (V t)ᴴ) * (J t)ᴴ) S t := by
  refine (hasDerivWithinAt_matrix_mul hV (hasDerivWithinAt_conjTranspose hV)).congr_deriv ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Forward time derivative of the flow-operator conjugation $\tau \mapsto U(\tau, s) \rho_0
U(\tau, s)^*$ for a continuous generator path $J : \mathbb{R} \to M_n(\mathbb{C})$. -/
theorem hasDerivAt_linearPropagator_conj {n : Type*} [Fintype n] [DecidableEq n]
    {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (ρ₀ : Matrix n n ℂ) (t s : ℝ) :
    HasDerivAt
      (fun τ ↦ TauCeti.linearPropagator J τ s * ρ₀ * (TauCeti.linearPropagator J τ s)ᴴ)
      (J t * (TauCeti.linearPropagator J t s * ρ₀ * (TauCeti.linearPropagator J t s)ᴴ) +
        (TauCeti.linearPropagator J t s * ρ₀ * (TauCeti.linearPropagator J t s)ᴴ) * (J t)ᴴ) t := by
  set U : ℝ → Matrix n n ℂ := fun τ ↦ TauCeti.linearPropagator J τ s
  have hU : HasDerivAt U (J t * U t) t := TauCeti.hasDerivAt_linearPropagator_left hJ t s
  have hUρ : HasDerivAt (fun τ ↦ U τ * ρ₀) ((J t * U t) * ρ₀) t := by
    simpa only [mul_zero, add_zero] using hasDerivAt_matrix_mul hU (hasDerivAt_const t ρ₀)
  refine (hasDerivAt_matrix_mul hUρ (hasDerivAt_conjTranspose hU)).congr_deriv ?_
  simp only [U, conjTranspose_mul, Matrix.mul_assoc]

/-- Compact-interval forward derivative of flow-operator conjugation via `TauCeti.extendIcc` for
$J$ continuous on $[a, b]$. -/
theorem hasDerivWithinAt_linearPropagator_extendIcc_conj {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {J : ℝ → Matrix n n ℂ} (hJ : ContinuousOn J (Icc a b))
    (ρ₀ : Matrix n n ℂ) {t : ℝ} (ht : t ∈ Icc a b) (s : ℝ) :
    HasDerivWithinAt
      (fun τ ↦ TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) τ s * ρ₀ *
        (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) τ s)ᴴ)
      (J t * (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s * ρ₀ *
          (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s)ᴴ) +
        (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s * ρ₀ *
          (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s)ᴴ) * (J t)ᴴ)
      (Icc a b) t := by
  have hd := hasDerivAt_linearPropagator_conj
    (TauCeti.continuous_extendIcc_of_continuousOn hab hJ) ρ₀ t s
  rw [TauCeti.extendIcc_of_mem hab J ht] at hd
  exact hd.hasDerivWithinAt

/-- Flow-operator conjugation preserves and reflects positive semidefiniteness for any continuous
generator path $J$. -/
@[simp]
theorem posSemidef_linearPropagator_conj_iff {n : Type*} [Fintype n] [DecidableEq n]
    {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (t s : ℝ) {ρ : Matrix n n ℂ} :
    (TauCeti.linearPropagator J t s * ρ * (TauCeti.linearPropagator J t s)ᴴ).PosSemidef ↔
      ρ.PosSemidef := by
  simpa only [star_eq_conjTranspose] using
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (TauCeti.isUnit_linearPropagator hJ t s)
      (x := ρ)

private lemma hasDerivWithinAt_pullback_conj {n : Type*} [Fintype n] [DecidableEq n]
    {J ρ K : ℝ → Matrix n n ℂ} (hJ : Continuous J) {S : Set ℝ} (t : ℝ) {σ : ℝ}
    (hρ : HasDerivWithinAt ρ (J σ * ρ σ + ρ σ * (J σ)ᴴ + K σ) S σ) :
    HasDerivWithinAt
      (fun u ↦ TauCeti.linearPropagator J t u * ρ u * (TauCeti.linearPropagator J t u)ᴴ)
      (TauCeti.linearPropagator J t σ * K σ * (TauCeti.linearPropagator J t σ)ᴴ) S σ := by
  set U : ℝ → Matrix n n ℂ := fun u ↦ TauCeti.linearPropagator J t u
  have hU : HasDerivWithinAt U (-(U σ * J σ)) S σ :=
    (TauCeti.hasDerivAt_linearPropagator_right hJ t σ).hasDerivWithinAt
  have htot := hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_mul hU hρ)
    (hasDerivWithinAt_conjTranspose hU)
  refine htot.congr_deriv ?_
  simp only [U, conjTranspose_neg, conjTranspose_mul, neg_mul, mul_neg, add_mul, mul_add,
    Matrix.mul_assoc]
  abel

/-- **Compact-interval uniqueness for the homogeneous matrix ODE**: if $J$ is continuous on
$[a, b]$ and $\rho$ solves $\rho'(\tau) = J(\tau) \rho(\tau) + \rho(\tau) J(\tau)^*$ within $[a, b]$
at every $\tau \in [a, b]$, then $\rho(t) = U(t, s) \rho(s) U(t, s)^*$ for all $t, s \in [a, b]$
with $U = \mathrm{linearPropagator}(\mathrm{extendIcc}(a, b, J))$. -/
theorem eq_linearPropagator_extendIcc_conj_of_hasDerivWithinAt_homogeneous {n : Type*}
    [Fintype n] [DecidableEq n] {a b : ℝ} (hab : a ≤ b) {J ρ : ℝ → Matrix n n ℂ}
    (hJ : ContinuousOn J (Icc a b))
    (hρ : ∀ τ ∈ Icc a b, HasDerivWithinAt ρ (J τ * ρ τ + ρ τ * (J τ)ᴴ) (Icc a b) τ)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ρ t = TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s * ρ s *
      (TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s)ᴴ := by
  set J_ext := TauCeti.extendIcc a b hab J
  have hJ_ext : Continuous J_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hJ
  set F : ℝ → Matrix n n ℂ :=
    fun u ↦ TauCeti.linearPropagator J_ext t u * ρ u * (TauCeti.linearPropagator J_ext t u)ᴴ
  have hF_within : ∀ u ∈ Icc a b, HasDerivWithinAt F 0 (Icc a b) u := fun u hu ↦ by
    have hρu : HasDerivWithinAt ρ (J_ext u * ρ u + ρ u * (J_ext u)ᴴ + (0 : ℝ → Matrix n n ℂ) u)
        (Icc a b) u := by
      simpa only [J_ext, TauCeti.extendIcc_of_mem hab J hu, Pi.zero_apply, add_zero] using hρ u hu
    simpa only [Pi.zero_apply, mul_zero, zero_mul] using
      hasDerivWithinAt_pullback_conj hJ_ext t hρu
  have hF_cont : ContinuousOn F (uIcc s t) :=
    (show ContinuousOn F (Icc a b) from fun u hu ↦ (hF_within u hu).continuousWithinAt).mono
      (uIcc_subset_Icc hs ht)
  have hF_oo : ∀ u ∈ Ioo (min s t) (max s t), HasDerivWithinAt F 0 (Ioi u) u := fun u hu ↦ by
    have hu_oo : u ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_min hs.1 ht.1) hu.1, lt_of_lt_of_le hu.2 (max_le hs.2 ht.2)⟩
    exact ((hF_within u (Ioo_subset_Icc_self hu_oo)).hasDerivAt
      (Icc_mem_nhds hu_oo.1 hu_oo.2)).hasDerivWithinAt
  have hint := integral_eq_sub_of_hasDeriv_right hF_cont hF_oo intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hint
  simpa only [F, TauCeti.linearPropagator_self hJ_ext t, one_mul, conjTranspose_one, mul_one]
    using hint

/-- **Global uniqueness for the homogeneous matrix ODE** $\rho'(t) = J(t) \rho(t) + \rho(t) J(t)^*$:
every global solution satisfies $\rho(t) = U(t, s) \rho(s) U(t, s)^*$ for all $t, s \in \mathbb{R}$,
where $U = \mathrm{linearPropagator}(J)$. -/
theorem eq_linearPropagator_conj_of_hasDerivAt_homogeneous {n : Type*} [Fintype n]
    [DecidableEq n] {J ρ : ℝ → Matrix n n ℂ} (hJ : Continuous J)
    (hρ : ∀ t, HasDerivAt ρ (J t * ρ t + ρ t * (J t)ᴴ) t) (t s : ℝ) :
    ρ t = TauCeti.linearPropagator J t s * ρ s * (TauCeti.linearPropagator J t s)ᴴ := by
  have ht : t ∈ Icc (min t s) (max t s) := ⟨min_le_left t s, le_max_left t s⟩
  have hs : s ∈ Icc (min t s) (max t s) := ⟨min_le_right t s, le_max_right t s⟩
  have hloc := eq_linearPropagator_extendIcc_conj_of_hasDerivWithinAt_homogeneous min_le_max
    hJ.continuousOn (fun τ _ ↦ (hρ τ).hasDerivWithinAt) ht hs
  have heq := TauCeti.linearPropagator_eq_linearPropagator_extendIcc_of_eqOn hJ min_le_max
    hJ.continuousOn (fun _ _ ↦ rfl) ht hs
  rwa [← heq] at hloc

/-- For any global factor trajectory $V : \mathbb{R} \to M_{n \times m}(\mathbb{C})$ solving
$V'(t) = J(t) V(t)$ with continuous $J$, the product $\rho(t) = V(t) V(t)^*$ is positive
semidefinite and evolves via $\rho(t) = U(t, s) (V(s) V(s)^*) U(t, s)^*$. -/
theorem factor_mul_conjTranspose_eq_linearPropagator_conj {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {J : ℝ → Matrix n n ℂ} (hJ : Continuous J)
    {V : ℝ → Matrix n m ℂ} (hV : ∀ t, HasDerivAt V (J t * V t) t) (t s : ℝ) :
    (V t * (V t)ᴴ).PosSemidef ∧
      V t * (V t)ᴴ =
        TauCeti.linearPropagator J t s * (V s * (V s)ᴴ) * (TauCeti.linearPropagator J t s)ᴴ :=
  ⟨posSemidef_self_mul_conjTranspose (V t),
    eq_linearPropagator_conj_of_hasDerivAt_homogeneous hJ
      (fun τ ↦ hasDerivAt_mul_conjTranspose_of_factor (hV τ)) t s⟩

/-! #### Section 2.0–2.1: Exact Two-Time Duhamel Principle and Lindblad Trajectory Properties -/

private def conjByUnitCLE {n : Type*} [Fintype n] [DecidableEq n] (u : (Matrix n n ℂ)ˣ) :
    Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ :=
  let e : Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ (u : Matrix n n ℂ) * X * (u : Matrix n n ℂ)ᴴ
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      invFun := fun Y ↦ (↑u⁻¹ : Matrix n n ℂ) * Y * (↑u⁻¹ : Matrix n n ℂ)ᴴ
      left_inv := fun X ↦ by
        calc (↑u⁻¹ : Matrix n n ℂ) * ((u : Matrix n n ℂ) * X * (u : Matrix n n ℂ)ᴴ) *
              (↑u⁻¹ : Matrix n n ℂ)ᴴ
            = ((↑u⁻¹ : Matrix n n ℂ) * (u : Matrix n n ℂ)) * X *
                ((↑u⁻¹ : Matrix n n ℂ) * (u : Matrix n n ℂ))ᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = X := by simp
      right_inv := fun Y ↦ by
        calc (u : Matrix n n ℂ) * ((↑u⁻¹ : Matrix n n ℂ) * Y * (↑u⁻¹ : Matrix n n ℂ)ᴴ) *
              (u : Matrix n n ℂ)ᴴ
            = ((u : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)) * Y *
                ((u : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ))ᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = Y := by simp }
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma conjByUnitCLE_intervalIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (u : (Matrix n n ℂ)ˣ) (f : ℝ → Matrix n n ℂ) (a b : ℝ) :
    (∫ s in a..b, (u : Matrix n n ℂ) * f s * (u : Matrix n n ℂ)ᴴ) =
      (u : Matrix n n ℂ) * (∫ s in a..b, f s) * (u : Matrix n n ℂ)ᴴ := by
  let e := conjByUnitCLE u
  change (∫ s in a..b, e (f s)) = e (∫ s in a..b, f s)
  rw [intervalIntegral, intervalIntegral, map_sub, e.integral_comp_comm f, e.integral_comp_comm f]

private lemma continuous_of_sub_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w g : ℝ → E} (h : ∀ t τ : ℝ, w t - w τ = ∫ s in τ..t, g s) :
    Continuous w := by
  by_cases hall : ∀ a b : ℝ, a < b → ∫ s in a..b, g s = 0
  · have hconst : w = fun _ ↦ w 0 := funext fun t ↦ by
      rcases lt_trichotomy 0 t with hpos | rfl | hneg
      · exact sub_eq_zero.mp ((h t 0).trans (hall 0 t hpos))
      · rfl
      · exact (sub_eq_zero.mp ((h 0 t).trans (hall t 0 hneg))).symm
    exact hconst ▸ continuous_const
  · push Not at hall
    obtain ⟨a₀, b₀, hab₀, hI₀⟩ := hall
    have hint_base : MeasureTheory.IntegrableOn g (Ioc a₀ b₀) := by
      by_contra hnot
      apply hI₀
      rw [intervalIntegral.integral_of_le hab₀.le]
      exact MeasureTheory.integral_undef hnot
    have hint_right : ∀ R : ℝ, b₀ ≤ R → MeasureTheory.IntegrableOn g (Ioc a₀ R) := by
      intro R hbR
      have hb₀R : MeasureTheory.IntegrableOn g (Ioc b₀ R) := by
        by_contra hnot
        have hnot_big : ¬ MeasureTheory.IntegrableOn g (Ioc a₀ R) := fun hbig ↦
          hnot (hbig.mono_set (Ioc_subset_Ioc_left hab₀.le))
        have hz1 : ∫ s in b₀..R, g s = 0 :=
          (intervalIntegral.integral_of_le hbR).trans (MeasureTheory.integral_undef hnot)
        have hz2 : ∫ s in a₀..R, g s = 0 :=
          (intervalIntegral.integral_of_le (hab₀.le.trans hbR)).trans
            (MeasureTheory.integral_undef hnot_big)
        have hrel : (w R - w b₀) + (w b₀ - w a₀) = w R - w a₀ := by abel
        rw [h R b₀, h b₀ a₀, h R a₀, hz1, hz2, zero_add] at hrel
        exact hI₀ hrel
      rw [← Ioc_union_Ioc_eq_Ioc hab₀.le hbR]
      exact hint_base.union hb₀R
    have hint_left : ∀ L : ℝ, L ≤ a₀ → MeasureTheory.IntegrableOn g (Ioc L a₀) := by
      intro L hLa
      by_contra hnot
      have hnot_big : ¬ MeasureTheory.IntegrableOn g (Ioc L b₀) := fun hbig ↦
        hnot (hbig.mono_set (Ioc_subset_Ioc_right hab₀.le))
      have hz1 : ∫ s in L..a₀, g s = 0 :=
        (intervalIntegral.integral_of_le hLa).trans (MeasureTheory.integral_undef hnot)
      have hz2 : ∫ s in L..b₀, g s = 0 :=
        (intervalIntegral.integral_of_le (hLa.trans hab₀.le)).trans
          (MeasureTheory.integral_undef hnot_big)
      have hrel : (w b₀ - w a₀) + (w a₀ - w L) = w b₀ - w L := by abel
      rw [h b₀ a₀, h a₀ L, h b₀ L, hz1, hz2, add_zero] at hrel
      exact hI₀ hrel
    have hint_Ioc : ∀ u v : ℝ, MeasureTheory.IntegrableOn g (Ioc u v) := by
      intro u v
      rcases lt_or_ge v u with hvu | huv
      · rw [Set.Ioc_eq_empty (not_lt.mpr hvu.le)]
        exact MeasureTheory.integrableOn_empty
      · have hLR : MeasureTheory.IntegrableOn g (Ioc (min u a₀) (max b₀ v)) := by
          rw [← Ioc_union_Ioc_eq_Ioc (min_le_right u a₀) (hab₀.le.trans (le_max_left b₀ v))]
          exact (hint_left _ (min_le_right u a₀)).union (hint_right _ (le_max_left b₀ v))
        exact hLR.mono_set (Ioc_subset_Ioc (min_le_left u a₀) (le_max_right b₀ v))
    have hint_all : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v :=
      fun u v ↦ ⟨hint_Ioc u v, hint_Ioc v u⟩
    have hw_eq : w = fun t ↦ w 0 + ∫ s in (0 : ℝ)..t, g s :=
      funext fun t ↦ eq_add_of_sub_eq' (h t 0)
    rw [hw_eq]
    exact continuous_const.add (intervalIntegral.continuous_primitive hint_all 0)

/-- **Compact-interval Duhamel principle on $[a, b]$**: if $a \le b$, $H$ is continuous and
Hermitian on $[a, b]$, and $\rho$ solves $\rho'(s) = \mathcal{L}_{H(s), L}(\rho(s))$ within
$[a, b]$ at every $s \in [a, b]$, then $\rho$ satisfies the two-time Duhamel formula on $[a, b]$
using the clamped effective-generator flow operator `TauCeti.extendIcc`. -/
theorem duhamel_of_hasDerivWithinAt_gklsGenerator {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {a b : ℝ} (hab : a ≤ b) {H : ℝ → Matrix n n ℂ}
    (hH : ContinuousOn H (Icc a b)) (hHerm : ∀ s ∈ Icc a b, (H s).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ s ∈ Icc a b, HasDerivWithinAt ρ (gklsGenerator (H s) L (ρ s)) (Icc a b) s)
    {t τ : ℝ} (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    ρ t =
      TauCeti.linearPropagator
          (TauCeti.extendIcc a b hab (fun s ↦ effectiveGenerator (H s) L)) t τ *
        ρ τ *
        (TauCeti.linearPropagator
          (TauCeti.extendIcc a b hab (fun s ↦ effectiveGenerator (H s) L)) t τ)ᴴ +
      ∫ s in τ..t,
        TauCeti.linearPropagator
            (TauCeti.extendIcc a b hab (fun u ↦ effectiveGenerator (H u) L)) t s *
          krausJumpMap L (ρ s) *
          (TauCeti.linearPropagator
            (TauCeti.extendIcc a b hab (fun u ↦ effectiveGenerator (H u) L)) t s)ᴴ := by
  set J₀ : ℝ → Matrix n n ℂ := fun s ↦ effectiveGenerator (H s) L
  have hJ₀ : ContinuousOn J₀ (Icc a b) := by
    simp_rw [J₀, effectiveGenerator_eq]
    exact (hH.const_smul (-Complex.I)).sub continuousOn_const
  set J_ext := TauCeti.extendIcc a b hab J₀
  have hJ_ext : Continuous J_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hJ₀
  set K : ℝ → Matrix n n ℂ := fun s ↦ krausJumpMap L (ρ s)
  set F : ℝ → Matrix n n ℂ :=
    fun u ↦ TauCeti.linearPropagator J_ext t u * ρ u * (TauCeti.linearPropagator J_ext t u)ᴴ
  have hF_within : ∀ u ∈ Icc a b,
      HasDerivWithinAt F
        (TauCeti.linearPropagator J_ext t u * K u * (TauCeti.linearPropagator J_ext t u)ᴴ)
        (Icc a b) u := fun u hu ↦ by
    refine hasDerivWithinAt_pullback_conj hJ_ext t ?_
    rw [show J_ext u = J₀ u from TauCeti.extendIcc_of_mem hab J₀ hu]
    simpa only [J₀, K, ← gklsGenerator_eq_effectiveGenerator_add_krausJumpMap (hHerm u hu) L (ρ u)]
      using hρ u hu
  have hsub : uIcc τ t ⊆ Icc a b := uIcc_subset_Icc hτ ht
  have hF_cont : ContinuousOn F (uIcc τ t) :=
    (show ContinuousOn F (Icc a b) from fun u hu ↦ (hF_within u hu).continuousWithinAt).mono hsub
  have hF_oo : ∀ u ∈ Ioo (min τ t) (max τ t),
      HasDerivWithinAt F
        (TauCeti.linearPropagator J_ext t u * K u * (TauCeti.linearPropagator J_ext t u)ᴴ)
        (Ioi u) u := fun u hu ↦ by
    have hu_oo : u ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (le_min hτ.1 ht.1) hu.1, lt_of_lt_of_le hu.2 (max_le hτ.2 ht.2)⟩
    exact ((hF_within u (Ioo_subset_Icc_self hu_oo)).hasDerivAt
      (Icc_mem_nhds hu_oo.1 hu_oo.2)).hasDerivWithinAt
  have hρ_cont : ContinuousOn ρ (Icc a b) := fun u hu ↦ (hρ u hu).continuousWithinAt
  have hK_cont : ContinuousOn K (uIcc τ t) :=
    ((krausJumpMapCLM L).continuous.comp_continuousOn hρ_cont).mono hsub
  have hU_cont : Continuous (fun s ↦ TauCeti.linearPropagator J_ext t s) :=
    (TauCeti.continuous_linearPropagator hJ_ext).comp (continuous_const.prodMk continuous_id)
  have hint_cont :=
    continuousOn_mul_mul_conjTranspose hU_cont.continuousOn hK_cont hU_cont.continuousOn
  have hftc := integral_eq_sub_of_hasDeriv_right hF_cont hF_oo hint_cont.intervalIntegrable
  simp only [F, TauCeti.linearPropagator_self hJ_ext t, one_mul, conjTranspose_one, mul_one] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Compact-interval Duhamel principle on $[a, b]$ specialized to a globally continuous Hamiltonian
$H : \mathbb{R} \to M_n(\mathbb{C})$, using the unclamped propagator
`TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L)`. -/
theorem duhamel_of_hasDerivWithinAt_gklsGenerator_of_continuous {n ι : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] {a b : ℝ} (hab : a ≤ b) {H : ℝ → Matrix n n ℂ}
    (hH : Continuous H) (hHerm : ∀ s ∈ Icc a b, (H s).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ s ∈ Icc a b, HasDerivWithinAt ρ (gklsGenerator (H s) L (ρ s)) (Icc a b) s)
    {t τ : ℝ} (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    ρ t =
      TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ * ρ τ *
        (TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ)ᴴ +
      ∫ s in τ..t,
        TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s *
          krausJumpMap L (ρ s) *
          (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s)ᴴ := by
  set J : ℝ → Matrix n n ℂ := fun s ↦ effectiveGenerator (H s) L
  have hJ : Continuous J := continuous_effectiveGenerator hH L
  have hclamped := duhamel_of_hasDerivWithinAt_gklsGenerator hab hH.continuousOn hHerm L hρ ht hτ
  have heq (s : ℝ) (hs : s ∈ Icc a b) :
      TauCeti.linearPropagator (TauCeti.extendIcc a b hab J) t s =
        TauCeti.linearPropagator J t s :=
    (TauCeti.linearPropagator_eq_linearPropagator_extendIcc_of_eqOn hJ hab hJ.continuousOn
      (fun _ _ ↦ rfl) ht hs).symm
  rw [hclamped, heq τ hτ]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [heq s (uIcc_subset_Icc hτ ht hs)]

/-- **Forward global Duhamel principle for the Lindblad equation**: if $H$ is continuous and
Hermitian at every time and $\rho$ solves $\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$ on
$\mathbb{R}$, then $\rho$ satisfies the two-time Duhamel integral formula for all
$t, \tau \in \mathbb{R}$. -/
theorem duhamel_of_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t) (t τ : ℝ) :
    ρ t = TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ * ρ τ *
        (TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ)ᴴ +
      ∫ s in τ..t,
        TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s *
          krausJumpMap L (ρ s) *
          (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s)ᴴ :=
  duhamel_of_hasDerivWithinAt_gklsGenerator_of_continuous min_le_max hH (fun s _ ↦ hHerm s) L
    (fun s _ ↦ (hρ s).hasDerivWithinAt) ⟨min_le_left t τ, le_max_left t τ⟩
    ⟨min_le_right t τ, le_max_right t τ⟩

/-- **Exact two-way Duhamel equivalence for the time-dependent Lindblad master equation**:
for a continuous Hermitian Hamiltonian path $H : \mathbb{R} \to M_n(\mathbb{C})$ and jump family
$L : \iota \to M_n(\mathbb{C})$, a matrix trajectory $\rho : \mathbb{R} \to M_n(\mathbb{C})$
satisfies $\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$ for all $t \in \mathbb{R}$ if and only if
it satisfies the two-time Duhamel representation for all $t, \tau \in \mathbb{R}$. -/
theorem hasDerivAt_gklsGenerator_iff_duhamel {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ} :
    (∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t) ↔
      ∀ t τ : ℝ,
        ρ t = TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ * ρ τ *
            (TauCeti.linearPropagator (fun s ↦ effectiveGenerator (H s) L) t τ)ᴴ +
          ∫ s in τ..t,
            TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s *
              krausJumpMap L (ρ s) *
              (TauCeti.linearPropagator (fun u ↦ effectiveGenerator (H u) L) t s)ᴴ := by
  refine ⟨fun hρ t τ ↦ duhamel_of_hasDerivAt_gklsGenerator hH hHerm L hρ t τ, fun hduh ↦ ?_⟩
  set J : ℝ → Matrix n n ℂ := fun s ↦ effectiveGenerator (H s) L
  have hJ : Continuous J := continuous_effectiveGenerator hH L
  set W : ℝ → Matrix n n ℂ := TauCeti.dysonSeriesLeft J
  set V : ℝ → Matrix n n ℂ := TauCeti.dysonSeries (-J)
  let uW (t : ℝ) : (Matrix n n ℂ)ˣ :=
    ⟨W t, V t, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hJ t,
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hJ t⟩
  set w : ℝ → Matrix n n ℂ := fun t ↦ V t * ρ t * (V t)ᴴ
  set g : ℝ → Matrix n n ℂ := fun s ↦ V s * krausJumpMap L (ρ s) * (V s)ᴴ
  have hU_conj (t s : ℝ) (X : Matrix n n ℂ) :
      TauCeti.linearPropagator J t s * X * (TauCeti.linearPropagator J t s)ᴴ =
        W t * (V s * X * (V s)ᴴ) * (W t)ᴴ := by
    simp only [TauCeti.linearPropagator_def, W, V, conjTranspose_mul, Matrix.mul_assoc]
  have hw_pull (t : ℝ) (Y : Matrix n n ℂ) :
      V t * (W t * Y * (W t)ᴴ) * (V t)ᴴ = Y := by
    calc V t * (W t * Y * (W t)ᴴ) * (V t)ᴴ
        = (V t * W t) * Y * (V t * W t)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Y := by
          rw [TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hJ t, one_mul, conjTranspose_one, mul_one]
  have hw_sub : ∀ t τ : ℝ, w t - w τ = ∫ s in τ..t, g s := by
    intro t τ
    have hd := hduh t τ
    simp_rw [hU_conj] at hd
    change ρ t = (uW t : Matrix n n ℂ) * w τ * (uW t : Matrix n n ℂ)ᴴ +
      ∫ s in τ..t, (uW t : Matrix n n ℂ) * g s * (uW t : Matrix n n ℂ)ᴴ at hd
    rw [conjByUnitCLE_intervalIntegral (uW t) g τ t] at hd
    have hmul : V t * ρ t * (V t)ᴴ = w τ + ∫ s in τ..t, g s := by
      rw [hd]
      change V t * (W t * w τ * (W t)ᴴ + W t * (∫ s in τ..t, g s) * (W t)ᴴ) * (V t)ᴴ = _
      rw [← Matrix.add_mul, ← Matrix.mul_add, hw_pull]
    exact sub_eq_of_eq_add' hmul
  have hw_cont : Continuous w := continuous_of_sub_eq_intervalIntegral hw_sub
  have hρ_eq_Ww : ∀ t, ρ t = W t * w t * (W t)ᴴ := fun t ↦ by
    calc ρ t = (W t * V t) * ρ t * (W t * V t)ᴴ := by
          rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hJ t, one_mul, conjTranspose_one, mul_one]
      _ = W t * w t * (W t)ᴴ := by simp only [w, conjTranspose_mul, Matrix.mul_assoc]
  have hW_cont : Continuous W := TauCeti.continuous_dysonSeriesLeft hJ
  have hV_cont : Continuous V := TauCeti.continuous_dysonSeries hJ.neg
  have hρ_cont : Continuous ρ :=
    (funext hρ_eq_Ww) ▸ continuous_mul_mul_conjTranspose hW_cont hw_cont hW_cont
  have hg_cont : Continuous g :=
    continuous_mul_mul_conjTranspose hV_cont ((krausJumpMapCLM L).continuous.comp hρ_cont) hV_cont
  intro t
  have hw_deriv : HasDerivAt w (g t) t := by
    have hw_prim : w = fun u ↦ w 0 + ∫ s in (0 : ℝ)..u, g s :=
      funext fun u ↦ eq_add_of_sub_eq' (hw_sub u 0)
    rw [hw_prim]
    exact ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (w 0)
  have hW_deriv : HasDerivAt W (J t * W t) t := TauCeti.hasDerivAt_dysonSeriesLeft hJ t
  have htot := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hW_deriv hw_deriv)
    (hasDerivAt_conjTranspose hW_deriv)
  rw [← funext hρ_eq_Ww] at htot
  refine htot.congr_deriv ?_
  have hWVW : W t * g t * (W t)ᴴ = krausJumpMap L (ρ t) := by
    calc W t * (V t * krausJumpMap L (ρ t) * (V t)ᴴ) * (W t)ᴴ
        = (W t * V t) * krausJumpMap L (ρ t) * (W t * V t)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = krausJumpMap L (ρ t) := by
          rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hJ t, one_mul, conjTranspose_one, mul_one]
  rw [gklsGenerator_eq_effectiveGenerator_add_krausJumpMap (hHerm t) L (ρ t)]
  change (J t * W t * w t + W t * g t) * (W t)ᴴ + W t * w t * (J t * W t)ᴴ =
    J t * ρ t + ρ t * (J t)ᴴ + krausJumpMap L (ρ t)
  rw [add_mul, conjTranspose_mul, Matrix.mul_assoc (J t) (W t) (w t),
    Matrix.mul_assoc (J t) (W t * w t) (W t)ᴴ, ← Matrix.mul_assoc (W t * w t) (W t)ᴴ (J t)ᴴ,
    ← hρ_eq_Ww t, hWVW]
  abel

/-- **Kraus-factored Duhamel integral identity (compact-interval version)**: for continuous $J$ and
$\rho$ continuous on $\mathrm{uIcc}\,\tau\,t$, the Duhamel jump integral splits into individual
time-evolved Kraus conjugates $(U(t, s) L_\alpha) \rho(s) (U(t, s) L_\alpha)^*$. -/
theorem integral_linearPropagator_krausJumpMap_conj_of_continuousOn {n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] {J : ℝ → Matrix n n ℂ} (hJ : Continuous J)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ} {t τ : ℝ}
    (hρ : ContinuousOn ρ (uIcc τ t)) :
    ∫ s in τ..t,
      TauCeti.linearPropagator J t s * krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator J t s)ᴴ =
      ∑ α : ι, ∫ s in τ..t,
        (TauCeti.linearPropagator J t s * L α) * ρ s *
          (TauCeti.linearPropagator J t s * L α)ᴴ := by
  have hU : Continuous (fun s ↦ TauCeti.linearPropagator J t s) :=
    (TauCeti.continuous_linearPropagator hJ).comp (continuous_const.prodMk continuous_id)
  have hpt (s : ℝ) :
      TauCeti.linearPropagator J t s * krausJumpMap L (ρ s) *
          (TauCeti.linearPropagator J t s)ᴴ =
        ∑ α : ι, (TauCeti.linearPropagator J t s * L α) * ρ s *
          (TauCeti.linearPropagator J t s * L α)ᴴ := by
    rw [krausJumpMap_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [intervalIntegral.integral_congr fun s _ ↦ hpt s]
  refine intervalIntegral.integral_finsetSum fun α _ ↦ ?_
  have hUL : Continuous (fun s ↦ TauCeti.linearPropagator J t s * L α) :=
    (matrixMulCLM n n n).isBoundedBilinearMap.continuous.comp (hU.prodMk continuous_const)
  exact (continuousOn_mul_mul_conjTranspose hUL.continuousOn hρ
    hUL.continuousOn).intervalIntegrable

/-- **Kraus-factored Duhamel integral identity**: for continuous $J$ and $\rho$,
$\int_\tau^t U(t, s) \mathcal{L}_L(\rho(s)) U(t, s)^*\,\mathrm{d}s =
\sum_\alpha \int_\tau^t (U(t, s) L_\alpha) \rho(s) (U(t, s) L_\alpha)^*\,\mathrm{d}s$. -/
theorem integral_linearPropagator_krausJumpMap_conj {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (L : ι → Matrix n n ℂ)
    {ρ : ℝ → Matrix n n ℂ} (hρ : Continuous ρ) (t τ : ℝ) :
    ∫ s in τ..t,
      TauCeti.linearPropagator J t s * krausJumpMap L (ρ s) *
        (TauCeti.linearPropagator J t s)ᴴ =
      ∑ α : ι, ∫ s in τ..t,
        (TauCeti.linearPropagator J t s * L α) * ρ s *
          (TauCeti.linearPropagator J t s * L α)ᴴ :=
  integral_linearPropagator_krausJumpMap_conj_of_continuousOn hJ L hρ.continuousOn

/-- **Exact trace conservation** along any global solution of the time-dependent Lindblad master
equation $\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$. -/
theorem trace_eq_of_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} {L : ι → Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t) (t τ : ℝ) :
    (ρ t).trace = (ρ τ).trace := by
  have htr : ∀ s, HasDerivAt (fun u ↦ (ρ u).trace) 0 s := fun s ↦ by
    have hd := (traceCLM n).hasFDerivAt.comp_hasDerivAt s (hρ s)
    change HasDerivAt (fun u ↦ (ρ u).trace) (gklsGenerator (H s) L (ρ s)).trace s at hd
    rwa [trace_gklsGenerator_apply] at hd
  exact is_const_of_deriv_eq_zero (fun s ↦ (htr s).differentiableAt)
    (fun s ↦ (htr s).deriv) t τ

/-- **Global uniqueness for the time-dependent Lindblad master equation**: two global solutions of
$\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$ with continuous $H$ that agree at one time $t_0$ agree
everywhere on $\mathbb{R}$. -/
theorem eq_of_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) {L : ι → Matrix n n ℂ}
    {ρ₁ ρ₂ : ℝ → Matrix n n ℂ}
    (hρ₁ : ∀ t, HasDerivAt ρ₁ (gklsGenerator (H t) L (ρ₁ t)) t)
    (hρ₂ : ∀ t, HasDerivAt ρ₂ (gklsGenerator (H t) L (ρ₂ t)) t)
    {t₀ : ℝ} (h₀ : ρ₁ t₀ = ρ₂ t₀) :
    ρ₁ = ρ₂ :=
  (continuous_gklsGeneratorMapCLM hH L).eq_of_hasDerivAt_clm_apply
    (fun t ↦ by rw [gklsGeneratorMapCLM_apply]; exact hρ₁ t)
    (fun t ↦ by rw [gklsGeneratorMapCLM_apply]; exact hρ₂ t) h₀

/-- **Global existence and uniqueness for the time-dependent Lindblad Cauchy problem**
$\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$, $\rho(t_0) = \rho_0$ for any continuous Hamiltonian
path $H : \mathbb{R} \to M_n(\mathbb{C})$. -/
theorem existsUnique_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (L : ι → Matrix n n ℂ)
    (t₀ : ℝ) (ρ₀ : Matrix n n ℂ) :
    ∃! ρ : ℝ → Matrix n n ℂ,
      ρ t₀ = ρ₀ ∧ ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t := by
  have hB := continuous_gklsGeneratorMapCLM hH L
  refine ⟨fun t ↦ TauCeti.linearPropagator (fun s ↦ gklsGeneratorMapCLM L (H s)) t t₀ ρ₀,
    ⟨by simp [TauCeti.linearPropagator_self hB t₀], fun t ↦ ?_⟩, fun ρ ⟨h₀, hρ⟩ ↦ ?_⟩
  · rw [← gklsGeneratorMapCLM_apply]
    exact TauCeti.hasDerivAt_linearPropagator_apply hB t₀ ρ₀ t
  · refine eq_of_hasDerivAt_gklsGenerator hH hρ (fun t ↦ ?_)
      (h₀.trans (by simp [TauCeti.linearPropagator_self hB t₀]))
    rw [← gklsGeneratorMapCLM_apply]
    exact TauCeti.hasDerivAt_linearPropagator_apply hB t₀ ρ₀ t

/-! #### Positivity and density-matrix preservation via continuous-time Duhamel Picard iteration -/

private def quadFormCLM {n : Type*} [Fintype n] (v : n → ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }

private lemma quadFormCLM_apply {n : Type*} [Fintype n] (v : n → ℂ) (M : Matrix n n ℂ) :
    quadFormCLM v M = star v ⬝ᵥ (M *ᵥ v) := by
  simp [quadFormCLM, LinearMap.coe_toContinuousLinearMap']

private lemma posSemidef_intervalIntegral_of_le {n : Type*} [Fintype n]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Matrix n n ℂ} (hF_cont : ContinuousOn F (Icc a b))
    (hF_psd : ∀ s ∈ Icc a b, (F s).PosSemidef) :
    (∫ s in a..b, F s).PosSemidef := by
  have hint : IntervalIntegrable F MeasureTheory.volume a b :=
    (uIcc_of_le hab ▸ hF_cont).intervalIntegrable
  have hHerm : (∫ s in a..b, F s).IsHermitian := by
    change conjTransposeCLM n n (∫ s in a..b, F s) = ∫ s in a..b, F s
    rw [← (conjTransposeCLM n n).intervalIntegral_comp_comm hint]
    exact intervalIntegral.integral_congr fun s hs ↦
      (hF_psd s (uIcc_of_le hab ▸ hs)).isHermitian.eq
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hq : star v ⬝ᵥ ((∫ s in a..b, F s) *ᵥ v) = ∫ s in a..b, quadFormCLM v (F s) := by
    rw [← quadFormCLM_apply, ← (quadFormCLM v).intervalIntegral_comp_comm hint]
  have hq_int : IntervalIntegrable (fun s ↦ quadFormCLM v (F s)) MeasureTheory.volume a b :=
    ((quadFormCLM v).continuous.comp_continuousOn (uIcc_of_le hab ▸ hF_cont)).intervalIntegrable
  have hre : (∫ s in a..b, quadFormCLM v (F s)).re = ∫ s in a..b, (quadFormCLM v (F s)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hq_int).symm
  have him : (∫ s in a..b, quadFormCLM v (F s)).im = ∫ s in a..b, (quadFormCLM v (F s)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hq_int).symm
  rw [hq, Complex.nonneg_iff, hre, him]
  refine ⟨intervalIntegral.integral_nonneg hab fun s hs ↦ ?_, ?_⟩
  · simpa [quadFormCLM_apply] using
      (Complex.nonneg_iff.mp ((hF_psd s hs).dotProduct_mulVec_nonneg v)).1
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    simpa [quadFormCLM_apply, eq_comm] using
      (Complex.nonneg_iff.mp ((hF_psd s (uIcc_of_le hab ▸ hs)).dotProduct_mulVec_nonneg v)).2

private def duhamelPicardIter {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (J : ℝ → Matrix n n ℂ) (L : ι → Matrix n n ℂ) (t₀ : ℝ) (ρ₀ : Matrix n n ℂ) :
    ℕ → ℝ → Matrix n n ℂ
  | 0, t => TauCeti.linearPropagator J t t₀ * ρ₀ * (TauCeti.linearPropagator J t t₀)ᴴ
  | k + 1, t =>
      TauCeti.linearPropagator J t t₀ * ρ₀ * (TauCeti.linearPropagator J t t₀)ᴴ +
        ∫ s in t₀..t,
          TauCeti.linearPropagator J t s * krausJumpMap L (duhamelPicardIter J L t₀ ρ₀ k s) *
            (TauCeti.linearPropagator J t s)ᴴ

private lemma continuous_duhamelPicardIter {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (L : ι → Matrix n n ℂ)
    (t₀ : ℝ) (ρ₀ : Matrix n n ℂ) :
    ∀ k : ℕ, Continuous (duhamelPicardIter J L t₀ ρ₀ k)
  | 0 => by
      have hU : Continuous (fun t ↦ TauCeti.linearPropagator J t t₀) :=
        (TauCeti.continuous_linearPropagator hJ).comp (continuous_id.prodMk continuous_const)
      exact continuous_mul_mul_conjTranspose hU continuous_const hU
  | k + 1 => by
      have ih := continuous_duhamelPicardIter hJ L t₀ ρ₀ k
      have h0 := continuous_duhamelPicardIter hJ L t₀ ρ₀ 0
      set W := TauCeti.dysonSeriesLeft J
      set V := TauCeti.dysonSeries (-J)
      let uW (t : ℝ) : (Matrix n n ℂ)ˣ :=
        ⟨W t, V t, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hJ t,
          TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hJ t⟩
      have hW : Continuous W := TauCeti.continuous_dysonSeriesLeft hJ
      have hV : Continuous V := TauCeti.continuous_dysonSeries hJ.neg
      set g : ℝ → Matrix n n ℂ :=
        fun s ↦ V s * krausJumpMap L (duhamelPicardIter J L t₀ ρ₀ k s) * (V s)ᴴ
      have hg : Continuous g :=
        continuous_mul_mul_conjTranspose hV ((krausJumpMapCLM L).continuous.comp ih) hV
      have hprim : Continuous (fun t ↦ ∫ s in t₀..t, g s) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) t₀
      have heq : duhamelPicardIter J L t₀ ρ₀ (k + 1) =
          fun t ↦ duhamelPicardIter J L t₀ ρ₀ 0 t + W t * (∫ s in t₀..t, g s) * (W t)ᴴ := by
        ext t i j
        have hfactor :
            (∫ s in t₀..t, TauCeti.linearPropagator J t s *
                krausJumpMap L (duhamelPicardIter J L t₀ ρ₀ k s) *
                (TauCeti.linearPropagator J t s)ᴴ) =
              W t * (∫ s in t₀..t, g s) * (W t)ᴴ := by
          rw [← conjByUnitCLE_intervalIntegral (uW t) g t₀ t]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            simp only [TauCeti.linearPropagator_def, uW, W, V, g, conjTranspose_mul,
              Matrix.mul_assoc]
        change (duhamelPicardIter J L t₀ ρ₀ 0 t +
          ∫ s in t₀..t, TauCeti.linearPropagator J t s *
            krausJumpMap L (duhamelPicardIter J L t₀ ρ₀ k s) *
            (TauCeti.linearPropagator J t s)ᴴ) i j = _
        rw [hfactor]
      rw [heq]
      exact h0.add (continuous_mul_mul_conjTranspose hW hprim hW)

private lemma posSemidef_duhamelPicardIter {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {J : ℝ → Matrix n n ℂ} (hJ : Continuous J) (L : ι → Matrix n n ℂ)
    {t₀ : ℝ} {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef) :
    ∀ (k : ℕ) {t : ℝ}, t₀ ≤ t → (duhamelPicardIter J L t₀ ρ₀ k t).PosSemidef
  | 0, _, _ => hρ₀.mul_mul_conjTranspose_same _
  | k + 1, t, ht => by
      have ih_cont := continuous_duhamelPicardIter hJ L t₀ ρ₀ k
      have hU : Continuous (fun s ↦ TauCeti.linearPropagator J t s) :=
        (TauCeti.continuous_linearPropagator hJ).comp (continuous_const.prodMk continuous_id)
      have hF_cont :=
        continuous_mul_mul_conjTranspose hU ((krausJumpMapCLM L).continuous.comp ih_cont) hU
      refine (hρ₀.mul_mul_conjTranspose_same _).add
        (posSemidef_intervalIntegral_of_le ht hF_cont.continuousOn fun s hs ↦ ?_)
      exact (posSemidef_krausJumpMap L
        (posSemidef_duhamelPicardIter hJ L hρ₀ k hs.1)).mul_mul_conjTranspose_same _

private lemma posSemidef_of_tendsto_atTop {n : Type*} [Fintype n]
    {A : ℕ → Matrix n n ℂ} {B : Matrix n n ℂ} (hA : ∀ k, (A k).PosSemidef)
    (htend : Filter.Tendsto A Filter.atTop (𝓝 B)) :
    B.PosSemidef := by
  have hHerm : B.IsHermitian := by
    have hBH : Filter.Tendsto (fun k ↦ (A k)ᴴ) Filter.atTop (𝓝 (Bᴴ)) :=
      ((conjTransposeCLM n n).continuous.tendsto B).comp htend
    have heq : (fun k ↦ (A k)ᴴ) = A := funext fun k ↦ (hA k).isHermitian.eq
    rw [heq] at hBH
    exact tendsto_nhds_unique hBH htend
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hqt : Filter.Tendsto (fun k ↦ quadFormCLM v (A k)) Filter.atTop (𝓝 (quadFormCLM v B)) :=
    ((quadFormCLM v).continuous.tendsto B).comp htend
  rw [← quadFormCLM_apply, Complex.nonneg_iff]
  refine ⟨ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hqt)
      (Filter.Eventually.of_forall fun k ↦ ?_),
    (tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hqt) ?_).symm⟩
  · simpa [quadFormCLM_apply] using
      (Complex.nonneg_iff.mp ((hA k).dotProduct_mulVec_nonneg v)).1
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    simpa [quadFormCLM_apply] using
      (Complex.nonneg_iff.mp ((hA k).dotProduct_mulVec_nonneg v)).2

/-- **Forward positivity preservation for the time-dependent Lindblad equation**: if $H$ is
continuous and Hermitian at all times, $\rho$ solves $\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$
on $\mathbb{R}$, and $\rho(t_0)$ is positive semidefinite, then $\rho(t)$ is positive semidefinite
for every $t \ge t_0$. -/
theorem posSemidef_of_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (hρ₀ : (ρ t₀).PosSemidef) :
    (ρ t).PosSemidef := by
  classical
  set J : ℝ → Matrix n n ℂ := fun s ↦ effectiveGenerator (H s) L
  have hJ : Continuous J := continuous_effectiveGenerator hH L
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun s ↦ (hρ s).continuousAt
  set P := duhamelPicardIter J L t₀ (ρ t₀)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_duhamelPicardIter hJ L t₀ (ρ t₀) 0).sub hρ_cont).continuousOn (s := Icc t₀ t))
  set D : ℝ := max C₁ 0
  have hU_prod : Continuous
      (fun p : ℝ × ℝ ↦ ‖TauCeti.linearPropagator J p.1 p.2‖ *
        ‖(TauCeti.linearPropagator J p.1 p.2)ᴴ‖ * ‖krausJumpMapCLM L‖) :=
    (((TauCeti.continuous_linearPropagator hJ).norm.mul
      (continuous_conjTranspose_comp (TauCeti.continuous_linearPropagator hJ)).norm).mul
        continuous_const)
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hU_prod.continuousOn (s := Icc t₀ t ×ˢ Icc t₀ t))
  set M : ℝ := max C₂ 0
  have hM0 : 0 ≤ M := le_max_right C₂ 0
  have hker_le : ∀ u ∈ Icc t₀ t, ∀ s ∈ Icc t₀ t, ∀ X : Matrix n n ℂ,
      ‖TauCeti.linearPropagator J u s * krausJumpMap L X *
          (TauCeti.linearPropagator J u s)ᴴ‖ ≤ M * ‖X‖ := by
    intro u hu s hs X
    have hprod_le : ‖TauCeti.linearPropagator J u s‖ *
        ‖(TauCeti.linearPropagator J u s)ᴴ‖ * ‖krausJumpMapCLM L‖ ≤ M := by
      have hm := hC₂ (u, s) ⟨hu, hs⟩
      rw [Real.norm_eq_abs] at hm
      exact (le_abs_self _).trans (hm.trans (le_max_left C₂ 0))
    have hKX : krausJumpMap L X = krausJumpMapCLM L X := by
      simp [krausJumpMapCLM, LinearMap.coe_toContinuousLinearMap']
    calc ‖TauCeti.linearPropagator J u s * krausJumpMap L X *
            (TauCeti.linearPropagator J u s)ᴴ‖
        ≤ ‖TauCeti.linearPropagator J u s‖ * ‖krausJumpMap L X‖ *
            ‖(TauCeti.linearPropagator J u s)ᴴ‖ :=
          (linfty_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (linfty_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖TauCeti.linearPropagator J u s‖ * (‖krausJumpMapCLM L‖ * ‖X‖) *
            ‖(TauCeti.linearPropagator J u s)ᴴ‖ := by
          gcongr
          rw [hKX]
          exact (krausJumpMapCLM L).le_opNorm X
      _ = (‖TauCeti.linearPropagator J u s‖ *
            ‖(TauCeti.linearPropagator J u s)ᴴ‖ * ‖krausJumpMapCLM L‖) * ‖X‖ := by ring
      _ ≤ M * ‖X‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg X)
  have herr : ∀ (k : ℕ) {u : ℝ}, u ∈ Icc t₀ t →
      ‖P k u - ρ u‖ ≤ D * ((M * (u - t₀)) ^ k / (k.factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have h0 : ‖P 0 u - ρ u‖ ≤ C₁ := hC₁ u hu
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
        h0.trans (le_max_left C₁ 0)
    | succ k ih =>
      intro u hu
      have hduh_u := duhamel_of_hasDerivAt_gklsGenerator hH hHerm L hρ u t₀
      have hsub_eq : P (k + 1) u - ρ u =
          ∫ s in t₀..u,
            TauCeti.linearPropagator J u s * krausJumpMap L (P k s - ρ s) *
              (TauCeti.linearPropagator J u s)ᴴ := by
        dsimp only [P, duhamelPicardIter]
        rw [hduh_u, add_sub_add_left_eq_sub]
        have hPk := continuous_duhamelPicardIter hJ L t₀ (ρ t₀) k
        have hU_u : Continuous (fun s ↦ TauCeti.linearPropagator J u s) :=
          (TauCeti.continuous_linearPropagator hJ).comp (continuous_const.prodMk continuous_id)
        have hint_mk (f : ℝ → Matrix n n ℂ) (hf : Continuous f) :
            IntervalIntegrable
              (fun s ↦ TauCeti.linearPropagator J u s * krausJumpMap L (f s) *
                (TauCeti.linearPropagator J u s)ᴴ) MeasureTheory.volume t₀ u :=
          (continuous_mul_mul_conjTranspose hU_u
            ((krausJumpMapCLM L).continuous.comp hf) hU_u).intervalIntegrable t₀ u
        rw [← intervalIntegral.integral_sub (hint_mk (P k) hPk) (hint_mk ρ hρ_cont)]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [map_sub, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub_eq]
      have hnorm_int :
          ‖∫ s in t₀..u,
              TauCeti.linearPropagator J u s * krausJumpMap L (P k s - ρ s) *
                (TauCeti.linearPropagator J u s)ᴴ‖ ≤
            ∫ s in t₀..u, M * (D * ((M * (s - t₀)) ^ k / (k.factorial : ℝ))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1 ?_
          ((by fun_prop : Continuous fun s : ℝ ↦
            M * (D * ((M * (s - t₀)) ^ k / (k.factorial : ℝ)))).intervalIntegrable t₀ u)
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hs_mem : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2.trans hu.2⟩
        exact (hker_le u hu s hs_mem (P k s - ρ s)).trans
          (mul_le_mul_of_nonneg_left (ih hs_mem) hM0)
      have heval :
          (∫ s in t₀..u, M * (D * ((M * (s - t₀)) ^ k / (k.factorial : ℝ)))) =
            D * ((M * (u - t₀)) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        have hpull :
            (∫ s in t₀..u, M * (D * ((M * (s - t₀)) ^ k / (k.factorial : ℝ)))) =
              (D * M ^ (k + 1) / (k.factorial : ℝ)) * ∫ s in t₀..u, (s - t₀) ^ k := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [mul_pow, pow_succ]
          ring
        rw [hpull, intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ k), integral_pow,
          sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, mul_pow]
        push_cast
        field_simp
      exact hnorm_int.trans_eq heval
  have htend_zero : Filter.Tendsto
      (fun k : ℕ ↦ D * ((M * (t - t₀)) ^ k / (k.factorial : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (M * (t - t₀))).tendsto_atTop_zero.const_mul D
  have htend_P : Filter.Tendsto (fun k ↦ P k t) Filter.atTop (𝓝 (ρ t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ herr k ⟨ht, le_rfl⟩) htend_zero
  exact posSemidef_of_tendsto_atTop (fun k ↦ posSemidef_duhamelPicardIter hJ L hρ₀ k ht) htend_P

/-- **Forward density-matrix preservation for the time-dependent Lindblad equation**: if $H$ is
continuous and Hermitian at all times, $\rho$ solves $\rho'(t) = \mathcal{L}_{H(t), L}(\rho(t))$
on $\mathbb{R}$, and $\rho(t_0)$ is a density matrix, then $\rho(t)$ is a density matrix for every
$t \ge t_0$. -/
theorem isDensityMatrix_of_hasDerivAt_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {H : ℝ → Matrix n n ℂ} (hH : Continuous H) (hHerm : ∀ t, (H t).IsHermitian)
    (L : ι → Matrix n n ℂ) {ρ : ℝ → Matrix n n ℂ}
    (hρ : ∀ t, HasDerivAt ρ (gklsGenerator (H t) L (ρ t)) t)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (hρ₀ : (ρ t₀).IsDensityMatrix) :
    (ρ t).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨posSemidef_of_hasDerivAt_gklsGenerator hH hHerm L hρ ht hρ₀.posSemidef,
      (trace_eq_of_hasDerivAt_gklsGenerator hρ t t₀).trans hρ₀.trace⟩

/-! ### Single-Qubit (`Fin 2`) Intended-Domain Non-Vacuity Witness -/

/-- Single-qubit (`Fin 2`) non-vacuity sanity check: for a drift-control Hamiltonian
$H(t) = H_d + \cos(t)\,H_c$ with nonzero amplitude-damping jump operator $L = |0\rangle\langle 1|$
and rank-one excited initial density matrix $\rho_0 = |1\rangle\langle 1|$, there exists a unique
global Lindblad trajectory $\rho : \mathbb{R} \to M_2(\mathbb{C})$ satisfying the two-time Duhamel
identity and preserving density-matrix membership for all $t \ge 0$, while the closed-system
von Neumann trajectory maintains rank $1$ and unit-trace density structure for all $t \in
\mathbb{R}$. -/
theorem exists_fin_two_lindblad_duhamel_trajectory :
    ∃ (Hd : Matrix (Fin 2) (Fin 2) ℂ) (Hc : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      L ≠ 0 ∧ ρ₀.IsDensityMatrix ∧ ρ₀.rank = 1 ∧
      Continuous (driftControlHamiltonian Hd Hc) ∧
      (∀ t, (driftControlHamiltonian Hd Hc t).IsHermitian) ∧
      (∀ t, (vonNeumannTrajectory (driftControlHamiltonian Hd Hc) ρ₀ t).IsDensityMatrix ∧
        (vonNeumannTrajectory (driftControlHamiltonian Hd Hc) ρ₀ t).rank = 1) ∧
      ρ 0 = ρ₀ ∧
      (∀ t, HasDerivAt ρ (gklsGenerator (driftControlHamiltonian Hd Hc t) L (ρ t)) t) ∧
      (∀ t ≥ 0, (ρ t).IsDensityMatrix) ∧
      (∀ t τ,
        ρ t =
          TauCeti.linearPropagator
              (fun s ↦ effectiveGenerator (driftControlHamiltonian Hd Hc s) L) t τ *
            ρ τ *
            (TauCeti.linearPropagator
              (fun s ↦ effectiveGenerator (driftControlHamiltonian Hd Hc s) L) t τ)ᴴ +
          ∑ α : Fin 1, ∫ s in τ..t,
            (TauCeti.linearPropagator
                (fun u ↦ effectiveGenerator (driftControlHamiltonian Hd Hc u) L) t s * L α) *
              ρ s *
              (TauCeti.linearPropagator
                (fun u ↦ effectiveGenerator (driftControlHamiltonian Hd Hc u) L) t s * L α)ᴴ) := by
  let Hd : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let σx : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let Hc : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ Real.cos t • σx
  let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Hd
  have hHd : Hd.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hd]
  have hσx : σx.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx]
  have hHc_cont : Continuous Hc := Real.continuous_cos.smul continuous_const
  have hH_cont : Continuous (driftControlHamiltonian Hd Hc) :=
    continuous_const.add hHc_cont
  have hH_herm : ∀ t, (driftControlHamiltonian Hd Hc t).IsHermitian :=
    fun t ↦ isHermitian_driftControlHamiltonian hHd (hσx.smul (IsSelfAdjoint.all (Real.cos t)))
  have hL_ne : L ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun (congrFun h0 0) 0) 1
    simp [L] at h01
  have hρ₀_psd : ρ₀.PosSemidef := by
    have hsq : ρ₀ = ρ₀ * ρ₀ᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ₀, Hd, Matrix.mul_apply]
    rw [hsq]
    exact posSemidef_self_mul_conjTranspose ρ₀
  have hρ₀_dens : ρ₀.IsDensityMatrix :=
    isDensityMatrix_iff.mpr ⟨hρ₀_psd, by simp [ρ₀, Hd, Matrix.trace]⟩
  have hρ₀_rank : ρ₀.rank = 1 := by
    have hle : ρ₀.rank ≤ 1 := by
      have hvec : ρ₀ = vecMulVec (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0)
          (fun j : Fin 2 ↦ if j = 1 then (1 : ℂ) else 0) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ρ₀, Hd, vecMulVec_apply]
      rw [hvec]
      exact rank_vecMulVec_le _ _
    have hne : ρ₀.rank ≠ 0 := by
      intro hr0
      rw [rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
      have hv := congrArg (fun f ↦ f (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) 1) hr0
      simp [ρ₀, Hd, mulVec, dotProduct] at hv
    omega
  obtain ⟨ρ, ⟨hρ0, hρ_deriv⟩, _⟩ :=
    existsUnique_hasDerivAt_gklsGenerator hH_cont L 0 ρ₀
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun t ↦ (hρ_deriv t).continuousAt
  have hJ_cont : Continuous
      (fun s ↦ effectiveGenerator (driftControlHamiltonian Hd Hc s) L) :=
    continuous_effectiveGenerator hH_cont L
  refine ⟨Hd, Hc, L, ρ₀, ρ, hL_ne, hρ₀_dens, hρ₀_rank, hH_cont, hH_herm,
    fun t ↦ ⟨isDensityMatrix_vonNeumannTrajectory hH_cont hH_herm hρ₀_dens t,
      rank_vonNeumannTrajectory_eq_one hH_cont hρ₀_rank t⟩,
    hρ0, hρ_deriv,
    fun t ht ↦ isDensityMatrix_of_hasDerivAt_gklsGenerator hH_cont hH_herm L hρ_deriv ht
      (hρ0.symm ▸ hρ₀_dens),
    fun t τ ↦ ?_⟩
  rw [duhamel_of_hasDerivAt_gklsGenerator hH_cont hH_herm L hρ_deriv t τ,
    integral_linearPropagator_krausJumpMap_conj hJ_cont L hρ_cont t τ]

end OperatorNormDynamics

end Papers.arxiv_2511_12012
