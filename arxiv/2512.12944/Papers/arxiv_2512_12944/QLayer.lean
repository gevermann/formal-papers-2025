module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.TraceNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Q-Layer: Quantum Channel Semigroups and Sensitivity Bounds (`arXiv:2512.12944v1`, §3)

Formalizes Section 3 of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A
Riemannian-Style Framework for Quantum Channels* (`arXiv:2512.12944v1`):

- **NQS channel semigroups, primitivity, and Doeblin minorization** (`NQSChannelSemigroup`,
  `IsPrimitiveChannel`, `HasDoeblinMinorization`): CPTP (`Matrix.IsQuantumChannel`) one-parameter
  semigroups with a unique faithful stationary density matrix `ρ₀` and GKLS generator `L`.
- **Spectral gap and contraction from Doeblin minorization** (`doeblin_one_step_contraction`,
  `doeblin_discrete_contraction`, `doeblin_spectral_gap_bound`, `doeblin_implies_primitive`):
  sharp Doeblin–Dobrushin contraction `(1 - ε)` at step `t₀`, exponential decay at rate `g > 0`
  with prefactor `M ≥ 1` (see `README.md` `## Formalization Notes` for `0 < t < t₀`), and
  primitivity.
- **Poisson equation and gap-controlled sensitivity bounds** (`IsPoissonPair`,
  `gap_sensitivity_bound`, `gap_sensitivity_bound_unit`, `gap_sensitivity_operator_bound`,
  `gap_sensitivity_operator_bound_unit`, `doeblin_gap_sensitivity_bound`): Laplace-integral
  solution of `L(δρ) = -δL(ρ₀)` yielding both eq. (3.4) (`‖δρ‖₁ ≤ (M / g) ‖δL(ρ₀)‖₁`) and
  eq. (3.5) (`‖δρ‖₁ ≤ (M / g) ‖δL‖_{1 → 1}`) directly from the single-state gap estimate (3.2).

## Main declarations

- `NQSChannelSemigroup`, `IsPrimitiveChannel`, `HasDoeblinMinorization`: Q-layer structures.
- `doeblin_one_step_contraction`, `doeblin_discrete_contraction`, `doeblin_spectral_gap_bound`,
  `doeblin_implies_primitive`: Doeblin–Dobrushin spectral gap and mixing theorems (Prop. 3.4).
- `IsPoissonPair`, `gap_sensitivity_bound`, `gap_sensitivity_bound_unit`,
  `gap_sensitivity_operator_bound`, `gap_sensitivity_operator_bound_unit`,
  `doeblin_gap_sensitivity_bound`: Poisson sensitivity estimates (Def. 3.6 & Prop. 3.7).

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`, Section 3):
- Definitions 3.1–3.3 (`\label{eq:doeblin}`): `NQSChannelSemigroup`, `IsPrimitiveChannel`,
  `HasDoeblinMinorization`.
- Proposition 3.4 (`\label{eq:gap-bound}`, eq. (3.2)): `doeblin_one_step_contraction`,
  `doeblin_discrete_contraction`, `doeblin_spectral_gap_bound`, `doeblin_implies_primitive`.
- Definition 3.6 & Proposition 3.7 (`\label{eq:poisson-Q}`–`\label{eq:operator-sensitivity}`,
  eqs. (3.3)–(3.5)): `IsPoissonPair`, `gap_sensitivity_bound`, `gap_sensitivity_bound_unit`,
  `gap_sensitivity_operator_bound`, `gap_sensitivity_operator_bound_unit`.

## Formalization notes

- Proposition 3.4 (`\label{eq:gap-bound}`): For a continuous-time semigroup satisfying Doeblin
  minorization at `t₀ > 0` with `0 < ε < 1`, the continuous-time trace-norm bound holds with a
  prefactor `M = (1 - ε)⁻¹ ≥ 1` (and with `M = 1` at integer multiples `t = k t₀`); see
  `Papers/arxiv-2512.12944/Errata.lean` for a 4-state CPTP cyclic Markov semigroup counterexample
  on `0 < t < t₀` when `M = 1`.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Definitions 3.1–3.3 and Proposition 3.4: Doeblin Spectral Gap & Mixing -/

section QLayerDynamics

/-- One-parameter completely positive trace-preserving (CPTP) quantum channel semigroup
`(Φ_t)_{t ≥ 0}` with GKLS generator `L` and unique faithful stationary density matrix `ρ₀`
(Definition 3.1). -/
structure NQSChannelSemigroup (n : Type*) [Fintype n] where
  /-- One-parameter family of dynamical maps `Φ_t`. -/
  channel : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  /-- GKLS generator `L = d/dt|_{t=0} Φ_t`. -/
  generator : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  /-- Unique faithful stationary density matrix `ρ₀`. -/
  stationaryState : Matrix n n ℂ
  /-- Identity at `t = 0`. -/
  channel_zero : channel 0 = LinearMap.id
  /-- Semigroup composition law `Φ_{t + s} = Φ_t ∘ Φ_s` for `t, s ≥ 0`. -/
  channel_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → channel (t + s) = channel t ∘ₗ channel s
  /-- Each `Φ_t` (`t ≥ 0`) is completely positive and trace-preserving. -/
  channel_cptp : ∀ t : ℝ, 0 ≤ t → Matrix.IsQuantumChannel (channel t)
  /-- `ρ₀` is a density matrix (`ρ₀ ≥ 0`, `Tr ρ₀ = 1`). -/
  stationary_isDensity : stationaryState.IsDensityMatrix
  /-- `ρ₀` is faithful (`ρ₀ > 0`). -/
  stationary_posDef : stationaryState.PosDef
  /-- Stationarity `Φ_t(ρ₀) = ρ₀` for all `t ≥ 0`. -/
  stationary_fixed : ∀ t : ℝ, 0 ≤ t → channel t stationaryState = stationaryState
  /-- Uniqueness of the stationary density matrix. -/
  stationary_unique : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix →
    (∀ t : ℝ, 0 ≤ t → channel t ρ = ρ) → ρ = stationaryState
  /-- Differentiability `d/dt Φ_t(A) = Φ_t(L A)` for all `t ≥ 0`. -/
  hasDerivAt_channel : ∀ t : ℝ, 0 ≤ t → ∀ A : Matrix n n ℂ,
    HasDerivAt (fun s : ℝ ↦ channel s A) (channel t (generator A)) t
  /-- Commutation `Φ_t ∘ L = L ∘ Φ_t` for `t ≥ 0`. -/
  generator_commute : ∀ t : ℝ, 0 ≤ t → channel t ∘ₗ generator = generator ∘ₗ channel t

variable {n : Type*} [Fintype n]

/-- Stationarity at the generator level: `L(ρ₀) = 0`. -/
theorem NQSChannelSemigroup.generator_stationary (S : NQSChannelSemigroup n) :
    S.generator S.stationaryState = 0 := by
  open scoped Matrix.Norms.Elementwise in
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ S.channel s S.stationaryState)
      (S.channel 0 (S.generator S.stationaryState)) (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (S.hasDerivAt_channel 0 le_rfl S.stationaryState).hasDerivWithinAt
  open scoped Matrix.Norms.Elementwise in
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ S.channel s S.stationaryState) 0
      (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) S.stationaryState).congr
      (fun s hs ↦ S.stationary_fixed s hs) (S.stationary_fixed 0 le_rfl)
  open scoped Matrix.Norms.Elementwise in
  have heq : S.channel 0 (S.generator S.stationaryState) = 0 :=
    (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  simpa [S.channel_zero] using heq

/-- Trace annihilation by the generator: `Tr(L A) = 0` for all `A`. -/
theorem NQSChannelSemigroup.generator_trace_zero (S : NQSChannelSemigroup n)
    (A : Matrix n n ℂ) : (S.generator A).trace = 0 := by
  open scoped Matrix.Norms.Elementwise in
  let trLin : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ M.trace
      map_add' := fun M N ↦ Matrix.trace_add M N
      map_smul' := fun r M ↦ by
        have hrc : r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
        rw [hrc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, Complex.real_smul] }
  open scoped Matrix.Norms.Elementwise in
  let trCLM : Matrix n n ℂ →L[ℝ] ℂ := trLin.toContinuousLinearMap
  open scoped Matrix.Norms.Elementwise in
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ (S.channel s A).trace)
      (S.channel 0 (S.generator A)).trace (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (trCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (S.hasDerivAt_channel 0 le_rfl A)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ (S.channel s A).trace) (0 : ℂ)
      (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) A.trace).congr
      (fun s hs ↦ (S.channel_cptp s hs).isTracePreservingMap A)
      ((S.channel_cptp 0 le_rfl).isTracePreservingMap A)
  have heq : (S.channel 0 (S.generator A)).trace = 0 :=
    (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  simpa [S.channel_zero] using heq

/-- Hermiticity preservation by the generator: if `Xᴴ = X`, then `(L X)ᴴ = L X`. -/
theorem NQSChannelSemigroup.generator_isHermitian (S : NQSChannelSemigroup n)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) : (S.generator X).IsHermitian := by
  open scoped Matrix.Norms.Elementwise in
  let conjTrLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun M ↦ Mᴴ
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun r M ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  open scoped Matrix.Norms.Elementwise in
  let conjTrCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := conjTrLin.toContinuousLinearMap
  open scoped Matrix.Norms.Elementwise in
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ (S.channel s X)ᴴ)
      (S.channel 0 (S.generator X))ᴴ (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (conjTrCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (S.hasDerivAt_channel 0 le_rfl X)).hasDerivWithinAt
  open scoped Matrix.Norms.Elementwise in
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ (S.channel s X)ᴴ)
      (S.channel 0 (S.generator X)) (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (S.hasDerivAt_channel 0 le_rfl X).hasDerivWithinAt.congr
      (fun s hs ↦ ((S.channel_cptp s hs).isHermitian hX).eq)
      (((S.channel_cptp 0 le_rfl).isHermitian hX).eq)
  open scoped Matrix.Norms.Elementwise in
  have heq : (S.channel 0 (S.generator X))ᴴ = S.channel 0 (S.generator X) :=
    (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  rw [S.channel_zero, LinearMap.id_apply] at heq
  exact heq

/-- Primitivity of a channel family `(Φ_t)_{t ≥ 0}` with stationary state `ρ₀` (Definition 3.2):
`ρ₀` is faithful and `‖Φ_t(ρ) - Φ_t(σ)‖₁ → 0` as `t → ∞` for all states `ρ, σ`. -/
def IsPrimitiveChannel (Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (ρ₀ : Matrix n n ℂ) : Prop :=
  ρ₀.PosDef ∧
    ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
      Tendsto (fun t : ℝ ↦ (Φ t ρ - Φ t σ).traceNorm) atTop (nhds 0)

theorem isPrimitiveChannel_def (Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (ρ₀ : Matrix n n ℂ) :
    IsPrimitiveChannel Φ ρ₀ =
      (ρ₀.PosDef ∧
        ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
          Tendsto (fun t : ℝ ↦ (Φ t ρ - Φ t σ).traceNorm) atTop (nhds 0)) := by rfl

@[simp]
theorem isPrimitiveChannel_iff {Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)} {ρ₀ : Matrix n n ℂ} :
    IsPrimitiveChannel Φ ρ₀ ↔
      ρ₀.PosDef ∧
        ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
          Tendsto (fun t : ℝ ↦ (Φ t ρ - Φ t σ).traceNorm) atTop (nhds 0) := by exact Iff.rfl

/-- Doeblin-type minorization condition (`\label{eq:doeblin}`, Definition 3.3):
there exist `t₀ > 0` and `ε > 0` such that `Φ_{t₀}(ρ) ≥ ε ρ₀` for every density matrix `ρ`. -/
def HasDoeblinMinorization (Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (ρ₀ : Matrix n n ℂ) : Prop :=
  ∃ t₀ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ t₀ ρ - ε • ρ₀).PosSemidef

theorem hasDoeblinMinorization_def (Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) (ρ₀ : Matrix n n ℂ) :
    HasDoeblinMinorization Φ ρ₀ =
      (∃ t₀ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ t₀ ρ - ε • ρ₀).PosSemidef) := by rfl

@[simp]
theorem hasDoeblinMinorization_iff {Φ : ℝ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)} {ρ₀ : Matrix n n ℂ} :
    HasDoeblinMinorization Φ ρ₀ ↔
      ∃ t₀ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ t₀ ρ - ε • ρ₀).PosSemidef := by exact Iff.rfl

/-- Any Doeblin minorization constant satisfies `ε ≤ 1` when `Φ_{t₀}` is trace-preserving and
`ρ₀` is a density matrix. -/
theorem doeblin_eps_le_one {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (htp : Matrix.IsTracePreservingMap Ψ) {ρ₀ ρ : Matrix n n ℂ}
    (hρ₀ : ρ₀.IsDensityMatrix) (hρ : ρ.IsDensityMatrix) {ε : ℝ}
    (hminor : (Ψ ρ - ε • ρ₀).PosSemidef) :
    ε ≤ 1 := by
  have htr0 : 0 ≤ RCLike.re (Ψ ρ - ε • ρ₀).trace :=
    (Complex.nonneg_iff.mp hminor.trace_nonneg).1
  have hsmul : (ε • ρ₀).trace = (ε : ℂ) * ρ₀.trace := by
    have hrc : ε • ρ₀ = (ε : ℂ) • ρ₀ := by
      ext i j
      simp [Complex.real_smul]
    rw [hrc, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_sub, htp ρ, hρ.trace, hsmul, hρ₀.trace, mul_one, map_sub] at htr0
  simp only [RCLike.one_re, RCLike.re_to_complex, Complex.ofReal_re] at htr0
  linarith

/-- Every nonzero traceless Hermitian matrix `X` (`Xᴴ = X`, `Tr X = 0`) decomposes as
`X = c • (ρ_pos - ρ_neg)` for two density matrices `ρ_pos, ρ_neg` with `c = (1 / 2) * ‖X‖₁ > 0`. -/
theorem traceless_hermitian_decomp {X : Matrix n n ℂ} (hX : X.IsHermitian) (htr : X.trace = 0)
    (hX0 : X ≠ 0) :
    ∃ ρ_pos ρ_neg : Matrix n n ℂ,
      ρ_pos.IsDensityMatrix ∧ ρ_neg.IsDensityMatrix ∧
        X = ((1 / 2 : ℝ) * X.traceNorm) • (ρ_pos - ρ_neg) := by
  classical
  have htr_re : RCLike.re (posPart X).trace = RCLike.re (negPart X).trace := by
    have h0 : RCLike.re X.trace = 0 := by simp [htr]
    rw [← posPart_sub_negPart hX, Matrix.trace_sub, map_sub] at h0
    linarith
  have hnorm_pos : 0 < X.traceNorm := Matrix.traceNorm_pos_iff_ne_zero.mpr hX0
  set c : ℝ := (1 / 2 : ℝ) * X.traceNorm
  have hc_pos : 0 < c := by positivity
  have hsum : RCLike.re (posPart X).trace + RCLike.re (negPart X).trace = X.traceNorm :=
    re_trace_posPart_add_negPart hX
  have htr_pos : RCLike.re (posPart X).trace = c := by
    have hc_def : c = (1 / 2 : ℝ) * X.traceNorm := rfl
    linarith
  have htr_neg : RCLike.re (negPart X).trace = c := by linarith
  have hpos_herm : (posPart X).IsHermitian := (posSemidef_posPart X).isHermitian
  have hneg_herm : (negPart X).IsHermitian := (posSemidef_negPart X).isHermitian
  have him_zero : ∀ {M : Matrix n n ℂ}, M.IsHermitian → M.trace = (RCLike.re M.trace : ℂ) := by
    intro M hM
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, RCLike.re_to_complex, Matrix.trace, Matrix.diag]
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congr_fun (congr_fun hM.eq i) i
      simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using hi
  refine ⟨c⁻¹ • posPart X, c⁻¹ • negPart X, ?_, ?_, ?_⟩
  · refine Matrix.isDensityMatrix_iff.mpr
      ⟨(posSemidef_posPart X).smul (inv_nonneg.mpr hc_pos.le), ?_⟩
    have hrc : c⁻¹ • posPart X = (c⁻¹ : ℂ) • posPart X := by
      ext i j; simp [Complex.real_smul]
    rw [hrc, Matrix.trace_smul, him_zero hpos_herm, htr_pos, smul_eq_mul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  · refine Matrix.isDensityMatrix_iff.mpr
      ⟨(posSemidef_negPart X).smul (inv_nonneg.mpr hc_pos.le), ?_⟩
    have hrc : c⁻¹ • negPart X = (c⁻¹ : ℂ) • negPart X := by
      ext i j; simp [Complex.real_smul]
    rw [hrc, Matrix.trace_smul, him_zero hneg_herm, htr_neg, smul_eq_mul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  · rw [← smul_sub, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, posPart_sub_negPart hX]

/-- **One-step Doeblin–Dobrushin contraction**: if `Ψ` is positive and trace-preserving and
`Ψ(ρ) ≥ ε ρ₀` for all density matrices `ρ`, then for any two density matrices `ρ, σ`,
`‖Ψ(ρ) - Ψ(σ)‖₁ ≤ (1 - ε) ‖ρ - σ‖₁`. -/
theorem doeblin_one_step_contraction {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (htp : Matrix.IsTracePreservingMap Ψ) {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.IsDensityMatrix)
    {ε : ℝ} (hminor : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Ψ ρ - ε • ρ₀).PosSemidef)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (Ψ ρ - Ψ σ).traceNorm ≤ (1 - ε) * (ρ - σ).traceNorm := by
  by_cases heq : ρ = σ
  · subst heq
    simp
  · have hX : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    have htr : (ρ - σ).trace = 0 := by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self]
    obtain ⟨ρ_pos, ρ_neg, hρ_pos, hρ_neg, hdecomp⟩ :=
      traceless_hermitian_decomp hX htr (sub_ne_zero.mpr heq)
    set c : ℝ := (1 / 2 : ℝ) * (ρ - σ).traceNorm
    have hc_nonneg : 0 ≤ c := mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
    have hΨ_real_smul : ∀ (r : ℝ) (M : Matrix n n ℂ), Ψ (r • M) = r • Ψ M := by
      intro r M
      have hrc1 : r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
      have hrc2 : r • Ψ M = (r : ℂ) • Ψ M := by ext i j; simp [Complex.real_smul]
      rw [hrc1, hrc2, Ψ.map_smul]
    have hmap : Ψ ρ - Ψ σ = c • (Ψ ρ_pos - Ψ ρ_neg) := by
      calc
        Ψ ρ - Ψ σ = Ψ (ρ - σ) := (map_sub Ψ ρ σ).symm
        _ = Ψ (c • (ρ_pos - ρ_neg)) := by rw [hdecomp]
        _ = c • (Ψ ρ_pos - Ψ ρ_neg) := by rw [hΨ_real_smul, map_sub]
    have hsub_eq : Ψ ρ_pos - Ψ ρ_neg = (Ψ ρ_pos - ε • ρ₀) - (Ψ ρ_neg - ε • ρ₀) := by abel
    have hA : (Ψ ρ_pos - ε • ρ₀).PosSemidef := hminor ρ_pos hρ_pos
    have hB : (Ψ ρ_neg - ε • ρ₀).PosSemidef := hminor ρ_neg hρ_neg
    have htrA : RCLike.re (Ψ ρ_pos - ε • ρ₀).trace = 1 - ε := by
      have hsmul : (ε • ρ₀).trace = (ε : ℂ) * ρ₀.trace := by
        have hrc : ε • ρ₀ = (ε : ℂ) • ρ₀ := by ext i j; simp [Complex.real_smul]
        rw [hrc, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_sub, htp ρ_pos, hρ_pos.trace, hsmul, hρ₀.trace, mul_one, map_sub]
      simp [Complex.ofReal_re]
    have htrB : RCLike.re (Ψ ρ_neg - ε • ρ₀).trace = 1 - ε := by
      have hsmul : (ε • ρ₀).trace = (ε : ℂ) * ρ₀.trace := by
        have hrc : ε • ρ₀ = (ε : ℂ) • ρ₀ := by ext i j; simp [Complex.real_smul]
        rw [hrc, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_sub, htp ρ_neg, hρ_neg.trace, hsmul, hρ₀.trace, mul_one, map_sub]
      simp [Complex.ofReal_re]
    have hnorm_diff : (Ψ ρ_pos - Ψ ρ_neg).traceNorm ≤ 2 * (1 - ε) := by
      rw [hsub_eq]
      linarith [traceNorm_sub_le_of_posSemidef hA hB]
    rw [hmap, traceNorm_real_smul, abs_of_nonneg hc_nonneg]
    calc
      c * (Ψ ρ_pos - Ψ ρ_neg).traceNorm
        ≤ c * (2 * (1 - ε)) := mul_le_mul_of_nonneg_left hnorm_diff hc_nonneg
      _ = (1 - ε) * (ρ - σ).traceNorm := by dsimp [c]; ring

/-- Every `Φ_t` (`t ≥ 0`) in an `NQSChannelSemigroup` maps density matrices to density matrices. -/
theorem NQSChannelSemigroup.isDensityMatrix_channel (S : NQSChannelSemigroup n)
    {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    (S.channel t ρ).IsDensityMatrix :=
  (S.channel_cptp t ht).isDensityMatrix hρ

/-- Discrete-step exponential contraction `‖Φ_{k t₀}(ρ) - ρ₀‖₁ ≤ (1 - ε)^k ‖ρ - ρ₀‖₁`
for all `k : ℕ`. -/
theorem doeblin_discrete_contraction (S : NQSChannelSemigroup n)
    {t₀ ε : ℝ} (ht₀ : 0 < t₀)
    (hminor : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix →
      (S.channel t₀ ρ - ε • S.stationaryState).PosSemidef)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (k : ℕ) :
    (S.channel (k * t₀) ρ - S.stationaryState).traceNorm ≤
      (1 - ε) ^ k * (ρ - S.stationaryState).traceNorm := by
  have hε1 : ε ≤ 1 :=
    doeblin_eps_le_one (S.channel_cptp t₀ ht₀.le).isTracePreservingMap S.stationary_isDensity hρ
      (hminor ρ hρ)
  induction k with
  | zero =>
    simp [S.channel_zero]
  | succ k ih =>
    have hk_nonneg : 0 ≤ (k : ℝ) * t₀ := by positivity
    have hstep_time : ((k + 1 : ℕ) : ℝ) * t₀ = t₀ + (k : ℝ) * t₀ := by push_cast; ring
    rw [hstep_time, S.channel_add t₀ ((k : ℝ) * t₀) ht₀.le hk_nonneg, LinearMap.comp_apply]
    have hfix : S.channel t₀ S.stationaryState = S.stationaryState :=
      S.stationary_fixed t₀ ht₀.le
    nth_rw 1 [← hfix]
    have hstep := doeblin_one_step_contraction (S.channel_cptp t₀ ht₀.le).isTracePreservingMap
      S.stationary_isDensity hminor (S.isDensityMatrix_channel hk_nonneg hρ) S.stationary_isDensity
    calc
      (S.channel t₀ (S.channel ((k : ℝ) * t₀) ρ) - S.channel t₀ S.stationaryState).traceNorm
        ≤ (1 - ε) * (S.channel ((k : ℝ) * t₀) ρ - S.stationaryState).traceNorm := hstep
      _ ≤ (1 - ε) * ((1 - ε) ^ k * (ρ - S.stationaryState).traceNorm) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε1)
      _ = (1 - ε) ^ (k + 1) * (ρ - S.stationaryState).traceNorm := by ring

/-- **Spectral gap from Doeblin-type minorization** (Proposition 3.4, repaired continuous-time
form): if `S` satisfies Doeblin minorization at `t₀ > 0` with `ε > 0`, then there exist a spectral
gap `g > 0` and prefactor `M ≥ 1` such that for all density matrices `ρ` and all `t ≥ 0`,
`‖Φ_t(ρ) - ρ₀‖₁ ≤ M e^{-g t} ‖ρ - ρ₀‖₁`. -/
theorem doeblin_spectral_gap_bound (S : NQSChannelSemigroup n)
    (hdoeblin : HasDoeblinMinorization S.channel S.stationaryState) :
    ∃ g > (0 : ℝ), ∃ M ≥ (1 : ℝ),
      ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
        (S.channel t ρ - S.stationaryState).traceNorm ≤
          M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm := by
  obtain ⟨t₀, ht₀, ε, hε, hminor⟩ := hdoeblin
  have hε1 : ε ≤ 1 := doeblin_eps_le_one (S.channel_cptp t₀ ht₀.le).isTracePreservingMap
    S.stationary_isDensity S.stationary_isDensity (hminor S.stationaryState S.stationary_isDensity)
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · -- Case `ε = 1`: `Φ_t(ρ) = ρ₀` for all `t ≥ t₀`.
    refine ⟨1 / t₀, by positivity, Real.exp 1, Real.one_le_exp zero_le_one, ?_⟩
    intro ρ hρ t ht
    have hdiff_herm : (ρ - S.stationaryState).IsHermitian :=
      hρ.posSemidef.isHermitian.sub S.stationary_isDensity.posSemidef.isHermitian
    by_cases htt₀ : t < t₀
    · have hnonexp : (S.channel t ρ - S.stationaryState).traceNorm ≤
          (ρ - S.stationaryState).traceNorm := by
        have h1 := traceNorm_map_le_of_isQuantumChannel (S.channel_cptp t ht) hdiff_herm
        rwa [map_sub, S.stationary_fixed t ht] at h1
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / t₀) * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
          have : (1 / t₀) * t ≤ 1 := by
            rw [one_div, inv_mul_eq_div, div_le_one ht₀]
            exact htt₀.le
          linarith)
      calc
        (S.channel t ρ - S.stationaryState).traceNorm
          ≤ 1 * (ρ - S.stationaryState).traceNorm := by linarith
        _ ≤ (Real.exp 1 * Real.exp (-(1 / t₀) * t)) * (ρ - S.stationaryState).traceNorm :=
            mul_le_mul_of_nonneg_right hexp1 (Matrix.traceNorm_nonneg _)
    · push Not at htt₀
      have hdecomp : t = (t - t₀) + (1 : ℕ) * t₀ := by ring
      have hzero : (S.channel t ρ - S.stationaryState).traceNorm = 0 := by
        rw [hdecomp, S.channel_add (t - t₀) ((1 : ℕ) * t₀) (sub_nonneg.mpr htt₀) (by positivity),
          LinearMap.comp_apply, ← S.stationary_fixed (t - t₀) (sub_nonneg.mpr htt₀), ← map_sub]
        have hstep1 := doeblin_discrete_contraction S ht₀ hminor hρ 1
        simp only [sub_self, pow_one, zero_mul] at hstep1
        have hdiff1_herm :
            (S.channel ((1 : ℕ) * t₀) ρ - S.stationaryState).IsHermitian :=
          (S.isDensityMatrix_channel (by positivity) hρ).posSemidef.isHermitian.sub
            S.stationary_isDensity.posSemidef.isHermitian
        have hstep1_eq : (S.channel ((1 : ℕ) * t₀) ρ - S.stationaryState).traceNorm = 0 :=
          le_antisymm hstep1 (Matrix.traceNorm_nonneg _)
        have hnonexp := traceNorm_map_le_of_isQuantumChannel
          (S.channel_cptp (t - t₀) (sub_nonneg.mpr htt₀)) hdiff1_herm
        linarith [Matrix.traceNorm_nonneg
          (S.channel (t - t₀) (S.channel ((1 : ℕ) * t₀) ρ - S.stationaryState))]
      rw [hzero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos _).le)
        (Matrix.traceNorm_nonneg _)
  · -- Case `0 < ε < 1`: `g = -log(1 - ε) / t₀ > 0` and `M = (1 - ε)⁻¹ > 1`.
    set α : ℝ := 1 - ε
    have hα_pos : 0 < α := sub_pos.mpr hε_lt
    have hα_lt : α < 1 := sub_lt_self 1 hε
    set g : ℝ := -Real.log α / t₀
    have hg_pos : 0 < g := div_pos (neg_pos.mpr (Real.log_neg hα_pos hα_lt)) ht₀
    set M : ℝ := α⁻¹
    have hM_ge : 1 ≤ M := (one_le_inv₀ hα_pos).mpr hα_lt.le
    refine ⟨g, hg_pos, M, hM_ge, ?_⟩
    intro ρ hρ t ht
    set k : ℕ := Nat.floor (t / t₀)
    have hk_le : (k : ℝ) * t₀ ≤ t := by
      have hfl : (⌊t / t₀⌋₊ : ℝ) ≤ t / t₀ := Nat.floor_le (div_nonneg ht ht₀.le)
      exact (le_div_iff₀ ht₀).mp hfl
    have ht_lt : t < ((k : ℝ) + 1) * t₀ := by
      have hlt : t / t₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
      exact (div_lt_iff₀ ht₀).mp hlt
    set r : ℝ := t - (k : ℝ) * t₀
    have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hk_le
    have hsplit : t = r + (k : ℝ) * t₀ := by ring
    have hstep1 :
        (S.channel t ρ - S.stationaryState).traceNorm ≤
          (S.channel ((k : ℝ) * t₀) ρ - S.stationaryState).traceNorm := by
      rw [hsplit, S.channel_add r ((k : ℝ) * t₀) hr_nonneg (by positivity), LinearMap.comp_apply]
      nth_rw 1 [← S.stationary_fixed r hr_nonneg]
      rw [← map_sub]
      have hdiff_k : (S.channel ((k : ℝ) * t₀) ρ - S.stationaryState).IsHermitian :=
        (S.isDensityMatrix_channel (by positivity : 0 ≤ (k : ℝ) * t₀) hρ).posSemidef.isHermitian.sub
          S.stationary_isDensity.posSemidef.isHermitian
      exact traceNorm_map_le_of_isQuantumChannel (S.channel_cptp r hr_nonneg) hdiff_k
    have hdisc := doeblin_discrete_contraction S ht₀ hminor hρ k
    have hα_pow : α ^ k ≤ M * Real.exp (-g * t) := by
      have hpow_exp : α ^ k = Real.exp ((k : ℝ) * Real.log α) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα_pos, mul_comm]
      have hM_exp : M = Real.exp (-Real.log α) := by
        rw [Real.exp_neg, Real.exp_log hα_pos]
      rw [hpow_exp, hM_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hgt : -g * t = (t / t₀) * Real.log α := by
        dsimp [g]
        field_simp [ht₀.ne']
      rw [hgt]
      have hlog_neg : Real.log α ≤ 0 := (Real.log_neg hα_pos hα_lt).le
      have hdiv_lt : t / t₀ ≤ (k : ℝ) + 1 := (div_le_iff₀ ht₀).mpr ht_lt.le
      nlinarith
    calc
      (S.channel t ρ - S.stationaryState).traceNorm
        ≤ (S.channel ((k : ℝ) * t₀) ρ - S.stationaryState).traceNorm := hstep1
      _ ≤ α ^ k * (ρ - S.stationaryState).traceNorm := hdisc
      _ ≤ (M * Real.exp (-g * t)) * (ρ - S.stationaryState).traceNorm :=
          mul_le_mul_of_nonneg_right hα_pow (Matrix.traceNorm_nonneg _)

/-- Doeblin-type minorization implies primitivity of the channel semigroup. -/
theorem doeblin_implies_primitive (S : NQSChannelSemigroup n)
    (hdoeblin : HasDoeblinMinorization S.channel S.stationaryState) :
    IsPrimitiveChannel S.channel S.stationaryState := by
  refine ⟨S.stationary_posDef, fun ρ σ hρ hσ ↦ ?_⟩
  obtain ⟨g, hg, M, _, hbound⟩ := doeblin_spectral_gap_bound S hdoeblin
  set C : ℝ := M * ((ρ - S.stationaryState).traceNorm + (σ - S.stationaryState).traceNorm)
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-g * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -g * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hg) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ Matrix.traceNorm_nonneg _⟩
  · refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    have h1 := hbound ρ hρ t ht
    have h2 := hbound σ hσ t ht
    have hsplit : S.channel t ρ - S.channel t σ =
        (S.channel t ρ - S.stationaryState) - (S.channel t σ - S.stationaryState) := by abel
    rw [hsplit]
    calc
      ((S.channel t ρ - S.stationaryState) - (S.channel t σ - S.stationaryState)).traceNorm
        ≤ (S.channel t ρ - S.stationaryState).traceNorm +
            (S.channel t σ - S.stationaryState).traceNorm := traceNorm_sub_le _ _
      _ ≤ M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm +
            M * Real.exp (-g * t) * (σ - S.stationaryState).traceNorm := add_le_add h1 h2
      _ = C * Real.exp (-g * t) := by dsimp [C]; ring

end QLayerDynamics

/-! ### Definition 3.6 and Proposition 3.7: Poisson Equation and Sensitivity Bounds -/

section PoissonSensitivity

variable {n : Type*} [Fintype n]

/-- A pair `(δL, δρ)` solves the *Poisson-type sensitivity equation* (`\label{eq:poisson-Q}`,
Definition 3.6) at `(L, ρ₀)` if `L(δρ) = -δL(ρ₀)`, `Tr(δρ) = 0`, and `δρ` is Hermitian. -/
def IsPoissonPair (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (δρ : Matrix n n ℂ) : Prop :=
  L δρ = -(δL ρ₀) ∧ δρ.trace = 0 ∧ δρ.IsHermitian

theorem isPoissonPair_def (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (δρ : Matrix n n ℂ) :
    IsPoissonPair L ρ₀ δL δρ = (L δρ = -(δL ρ₀) ∧ δρ.trace = 0 ∧ δρ.IsHermitian) := by rfl

@[simp]
theorem isPoissonPair_iff {L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ₀ : Matrix n n ℂ}
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ} :
    IsPoissonPair L ρ₀ δL δρ ↔ L δρ = -(δL ρ₀) ∧ δρ.trace = 0 ∧ δρ.IsHermitian := by
  exact Iff.rfl

/-- Single-state exponential trace-norm contraction (`\label{eq:gap-bound}`) against a faithful
stationary state `ρ₀ > 0` extends linearly to all traceless Hermitian matrices `X`
(`Tr X = 0`, `Xᴴ = X`). -/
theorem gap_contraction_traceless (S : NQSChannelSemigroup n) {g M : ℝ}
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (htr : X.trace = 0) {t : ℝ} (ht : 0 ≤ t) :
    (S.channel t X).traceNorm ≤ M * Real.exp (-g * t) * X.traceNorm := by
  classical
  by_cases hX0 : X = 0
  · subst hX0
    simp
  · have hne : Nonempty n := S.stationary_isDensity.nonempty
    let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty
      S.stationary_posDef.isHermitian.eigenvalues
    have hlmin_pos : 0 < lmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        S.stationary_posDef.eigenvalues_pos i
    have hnorm_pos : 0 < X.traceNorm := Matrix.traceNorm_pos_iff_ne_zero.mpr hX0
    set α : ℝ := lmin / X.traceNorm
    have hα_pos : 0 < α := div_pos hlmin_pos hnorm_pos
    have hρ₀_ge : (S.stationaryState - lmin • (1 : Matrix n n ℂ)).PosSemidef := by
      open scoped MatrixOrder in
      have hcfc_eq : S.stationaryState - lmin • (1 : Matrix n n ℂ) =
          cfc (fun x : ℝ ↦ x - lmin) S.stationaryState := by
        have hsa := S.stationary_posDef.isHermitian.isSelfAdjoint
        have hid := cfc_id' ℝ S.stationaryState hsa
        have hconst := cfc_const (R := ℝ) lmin S.stationaryState (ha := hsa)
        rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ lmin) S.stationaryState
          (S.stationaryState.finite_real_spectrum.continuousOn _)
          (S.stationaryState.finite_real_spectrum.continuousOn _), hid, hconst,
          Algebra.algebraMap_eq_smul_one]
      open scoped MatrixOrder in
      rw [hcfc_eq]
      open scoped MatrixOrder in
      refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
      rw [S.stationary_posDef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    have hX_ge : (X.traceNorm • (1 : Matrix n n ℂ) + X).PosSemidef := by
      open scoped MatrixOrder in
      have hcfc_eq : X.traceNorm • (1 : Matrix n n ℂ) + X =
          cfc (fun x : ℝ ↦ X.traceNorm + x) X := by
        have hsa := hX.isSelfAdjoint
        have hid := cfc_id' ℝ X hsa
        have hconst := cfc_const (R := ℝ) X.traceNorm X (ha := hsa)
        rw [cfc_add (f := fun _ : ℝ ↦ X.traceNorm) (g := fun x : ℝ ↦ x) (a := X)
          (hf := X.finite_real_spectrum.continuousOn _)
          (hg := X.finite_real_spectrum.continuousOn _), hid, hconst,
          Algebra.algebraMap_eq_smul_one]
      open scoped MatrixOrder in
      rw [hcfc_eq]
      open scoped MatrixOrder in
      refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
      rw [hX.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      have habs : |hX.eigenvalues i| ≤ X.traceNorm := by
        rw [hX.traceNorm_eq_sum_abs_eigenvalues]
        exact Finset.single_le_sum (f := fun j : n ↦ |hX.eigenvalues j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (hX.eigenvalues i)]
    set ρ : Matrix n n ℂ := S.stationaryState + α • X
    have hρ_split : ρ = (S.stationaryState - lmin • (1 : Matrix n n ℂ)) +
        α • (X.traceNorm • (1 : Matrix n n ℂ) + X) := by
      ext i j
      simp only [ρ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul]
      have hcancel : α * X.traceNorm = lmin := div_mul_cancel₀ lmin hnorm_pos.ne'
      split_ifs
      · have hc : (α : ℂ) * (X.traceNorm : ℂ) = (lmin : ℂ) := by exact_mod_cast hcancel
        linear_combination -(hc)
      · ring
    have hρ_dens : ρ.IsDensityMatrix := by
      refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
      · rw [hρ_split]
        exact hρ₀_ge.add (hX_ge.smul hα_pos.le)
      · have hrc : α • X = (α : ℂ) • X := by ext i j; simp [Complex.real_smul]
        change (S.stationaryState + α • X).trace = 1
        rw [Matrix.trace_add, hrc, Matrix.trace_smul, S.stationary_isDensity.trace, htr]
        simp
    have hgap_ρ := hgap ρ hρ_dens t ht
    have hΦ_real_smul : S.channel t (α • X) = α • S.channel t X := by
      have hrc1 : α • X = (α : ℂ) • X := by ext i j; simp [Complex.real_smul]
      have hrc2 : α • S.channel t X = (α : ℂ) • S.channel t X := by
        ext i j; simp [Complex.real_smul]
      rw [hrc1, hrc2, (S.channel t).map_smul]
    have hch : S.channel t ρ - S.stationaryState = α • S.channel t X := by
      rw [show ρ = S.stationaryState + α • X from rfl, map_add, S.stationary_fixed t ht,
        hΦ_real_smul, add_sub_cancel_left]
    have hdiff : ρ - S.stationaryState = α • X := by simp [ρ]
    rw [hch, hdiff, traceNorm_real_smul, traceNorm_real_smul, abs_of_pos hα_pos] at hgap_ρ
    nlinarith

section GapSensitivity

open scoped Matrix.Norms.Elementwise InnerProductSpace

/-- **Gap-controlled sensitivity bound** (Proposition 3.7, `\label{eq:basic-sensitivity}`,
eq. (3.4)): if `(δL, δρ)` solves the Poisson equation `L(δρ) = -δL(ρ₀)` with `Tr(δρ) = 0` and
`δρᴴ = δρ`, and `Φ_t` satisfies the single-state gap estimate
`‖Φ_t(ρ) - ρ₀‖₁ ≤ M e^{-g t} ‖ρ - ρ₀‖₁` (`g > 0`, `M ≥ 0`), then
`‖δρ‖₁ ≤ (M / g) ‖δL(ρ₀)‖₁`. -/
theorem gap_sensitivity_bound (S : NQSChannelSemigroup n)
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ) :
    δρ.traceNorm ≤ (M / g) * (δL S.stationaryState).traceNorm := by
  classical
  rcases hpoisson with ⟨hLδρ, htrδρ, hδρ_herm⟩
  set Y := δL S.stationaryState
  have hY_herm : Y.IsHermitian := by
    have hL_herm : (S.generator δρ).IsHermitian := S.generator_isHermitian hδρ_herm
    rw [hLδρ] at hL_herm
    have hneg : (-Y)ᴴ = -Y := hL_herm
    rw [Matrix.conjTranspose_neg, neg_inj] at hneg
    exact hneg
  have hY_tr : Y.trace = 0 := by
    have h1 : (S.generator δρ).trace = (-(δL S.stationaryState)).trace :=
      congr_arg Matrix.trace hLδρ
    rw [S.generator_trace_zero δρ, Matrix.trace_neg] at h1
    exact neg_eq_zero.mp h1.symm
  -- Bound `‖δρ - Φ_T(δρ)‖₁ ≤ (M / g) ‖Y‖₁` for every `T ≥ 0` via scalar FTC on
  -- `t ↦ Re Tr(W Φ_t(δρ))`.
  have hdiff_bound : ∀ T : ℝ, 0 ≤ T →
      (δρ - S.channel T δρ).traceNorm ≤ (M / g) * Y.traceNorm := by
    intro T hT
    set Z := δρ - S.channel T δρ
    have hZ_herm : Z.IsHermitian :=
      hδρ_herm.sub ((S.channel_cptp T hT).isHermitian hδρ_herm)
    set sgn : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else -1
    set W : Matrix n n ℂ := cfc sgn Z
    have hZ_pair : RCLike.re (W * Z).trace = Z.traceNorm := by
      have hWZ : W * Z = cfc (fun x : ℝ ↦ sgn x * x) Z := by
        have hid : Z = cfc (fun x : ℝ ↦ x) Z := (cfc_id' ℝ Z hZ_herm.isSelfAdjoint).symm
        conv_lhs => rw [hid]
        exact (cfc_mul sgn (fun x : ℝ ↦ x) Z
          (Z.finite_real_spectrum.continuousOn _) (Z.finite_real_spectrum.continuousOn _)).symm
      rw [hWZ, hZ_herm.trace_cfc (fun x : ℝ ↦ sgn x * x),
        hZ_herm.traceNorm_eq_sum_abs_eigenvalues]
      simp only [map_sum, RCLike.ofReal_re, sgn]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · simp [abs_of_nonneg hi]
      · push Not at hi
        simp [abs_of_neg hi]
    have hA_pair : ∀ A : Matrix n n ℂ, A.IsHermitian →
        RCLike.re (W * A).trace ≤ A.traceNorm := by
      intro A hA
      have hidA : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
      have hWA :
          RCLike.re (W * A).trace =
            ∑ i : n, ∑ j : n,
              sgn (Matrix.IsHermitian.eigenvalues hZ_herm i) *
                Matrix.IsHermitian.eigenvalues hA j *
                  ‖@inner ℂ _ _ (Matrix.IsHermitian.eigenvectorBasis hZ_herm i)
                      (Matrix.IsHermitian.eigenvectorBasis hA j)‖ ^ 2 := by
        conv_lhs => rw [hidA]
        exact hZ_herm.re_trace_cfc_mul_cfc hA sgn (fun x : ℝ ↦ x)
      rw [hWA, hA.traceNorm_eq_sum_abs_eigenvalues, Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc
        ∑ i : n,
            sgn (Matrix.IsHermitian.eigenvalues hZ_herm i) *
              Matrix.IsHermitian.eigenvalues hA j *
                ‖@inner ℂ _ _ (Matrix.IsHermitian.eigenvectorBasis hZ_herm i)
                    (Matrix.IsHermitian.eigenvectorBasis hA j)‖ ^ 2
          ≤ ∑ i : n,
              |Matrix.IsHermitian.eigenvalues hA j| *
                ‖@inner ℂ _ _ (Matrix.IsHermitian.eigenvectorBasis hZ_herm i)
                    (Matrix.IsHermitian.eigenvectorBasis hA j)‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hs_le :
                sgn (Matrix.IsHermitian.eigenvalues hZ_herm i) *
                  Matrix.IsHermitian.eigenvalues hA j ≤
                    |Matrix.IsHermitian.eigenvalues hA j| := by
              dsimp [sgn]
              split_ifs
              · simpa using le_abs_self (Matrix.IsHermitian.eigenvalues hA j)
              · simpa using neg_le_abs (Matrix.IsHermitian.eigenvalues hA j)
            exact mul_le_mul_of_nonneg_right hs_le (sq_nonneg _)
        _ = |Matrix.IsHermitian.eigenvalues hA j| *
              ∑ i : n,
                ‖@inner ℂ _ _ (Matrix.IsHermitian.eigenvectorBasis hZ_herm i)
                    (Matrix.IsHermitian.eigenvectorBasis hA j)‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ = |Matrix.IsHermitian.eigenvalues hA j| := by
            rw [(Matrix.IsHermitian.eigenvectorBasis hZ_herm).sum_sq_norm_inner_right
              (Matrix.IsHermitian.eigenvectorBasis hA j),
              (Matrix.IsHermitian.eigenvectorBasis hA).norm_eq_one j, one_pow, mul_one]
    let pairLin : Matrix n n ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ RCLike.re (W * A).trace
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A ↦ by
          have hrc : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
          rw [hrc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex,
            Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]
          rfl }
    let pairCLM : Matrix n n ℂ →L[ℝ] ℝ := pairLin.toContinuousLinearMap
    have hderiv_phi : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ -(pairCLM (S.channel s δρ)))
          (RCLike.re (W * S.channel t Y).trace) t := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have hd2 : HasDerivAt (fun s : ℝ ↦ -(pairCLM (S.channel s δρ)))
          (-(pairCLM (S.channel t (S.generator δρ)))) t :=
        (pairCLM.hasFDerivAt.comp_hasDerivAt t (S.hasDerivAt_channel t ht.1 δρ)).neg
      have hval : -(pairCLM (S.channel t (S.generator δρ))) =
          RCLike.re (W * S.channel t Y).trace := by
        change -(RCLike.re (W * S.channel t (S.generator δρ)).trace) =
          RCLike.re (W * S.channel t Y).trace
        rw [hLδρ, map_neg, Matrix.mul_neg, Matrix.trace_neg, map_neg, neg_neg]
      rwa [hval] at hd2
    have hint_lhs : IntervalIntegrable
        (fun t : ℝ ↦ RCLike.re (W * S.channel t Y).trace) volume 0 T := by
      have hcont : ContinuousOn (fun t : ℝ ↦ pairCLM (S.channel t Y)) (Set.uIcc 0 T) := by
        rw [Set.uIcc_of_le hT]
        intro t ht
        exact (pairCLM.hasFDerivAt.comp_hasDerivAt t
          (S.hasDerivAt_channel t ht.1 Y)).continuousAt.continuousWithinAt
      exact hcont.intervalIntegrable
    have hftc_scalar := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_phi hint_lhs
    have hZ_eq_int : Z.traceNorm =
        ∫ t in (0 : ℝ)..T, RCLike.re (W * S.channel t Y).trace := by
      rw [← hZ_pair, hftc_scalar, S.channel_zero, LinearMap.id_apply]
      have hsub_val : -(pairCLM (S.channel T δρ)) - -(pairCLM δρ) =
          RCLike.re (W * Z).trace := by
        change -(RCLike.re (W * S.channel T δρ).trace) - -(RCLike.re (W * δρ).trace) =
          RCLike.re (W * (δρ - S.channel T δρ)).trace
        rw [Matrix.mul_sub, Matrix.trace_sub, map_sub]
        ring
      exact hsub_val.symm
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ M * Real.exp (-g * t) * Y.traceNorm) volume 0 T := by
      refine Continuous.intervalIntegrable ?_ 0 T
      fun_prop
    have hint_le1 :
        ∫ t in (0 : ℝ)..T, RCLike.re (W * S.channel t Y).trace ≤
          ∫ t in (0 : ℝ)..T, M * Real.exp (-g * t) * Y.traceNorm := by
      refine intervalIntegral.integral_mono_on hT hint_lhs hint_rhs fun t ht ↦ ?_
      have hAt_herm : (S.channel t Y).IsHermitian := (S.channel_cptp t ht.1).isHermitian hY_herm
      exact (hA_pair (S.channel t Y) hAt_herm).trans
        (gap_contraction_traceless S hgap hY_herm hY_tr ht.1)
    have hderiv_exp : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ ↦ -(M / g) * Y.traceNorm * Real.exp (-g * s))
          (M * Real.exp (-g * t) * Y.traceNorm) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ -g * s) (-g) t := by
        simpa using (hasDerivAt_id t).const_mul (-g)
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-g * s)) (Real.exp (-g * t) * (-g)) t :=
        (Real.hasDerivAt_exp (-g * t)).comp t hd1
      have hd3 := hd2.const_mul (-(M / g) * Y.traceNorm)
      convert hd3 using 1
      field_simp [hg.ne']
    have hint_le2 :
        ∫ t in (0 : ℝ)..T, M * Real.exp (-g * t) * Y.traceNorm ≤ (M / g) * Y.traceNorm := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp hint_rhs]
      have hexp_nonneg : 0 ≤ (M / g) * Y.traceNorm * Real.exp (-g * T) :=
        mul_nonneg (mul_nonneg (div_nonneg hM hg.le) (Matrix.traceNorm_nonneg _))
          (Real.exp_pos _).le
      have hzero_term : -(M / g) * Y.traceNorm * Real.exp (-g * 0) = -((M / g) * Y.traceNorm) := by
        simp
      rw [hzero_term]
      linarith
    linarith [hZ_eq_int]
  -- Combine `‖δρ‖₁ ≤ ‖δρ - Φ_T(δρ)‖₁ + ‖Φ_T(δρ)‖₁` and pass to the limit `T → ∞`.
  have hT_bound : ∀ T : ℝ, 0 ≤ T →
      δρ.traceNorm ≤ (M / g) * Y.traceNorm + M * Real.exp (-g * T) * δρ.traceNorm := by
    intro T hT
    have hsplit : δρ = (δρ - S.channel T δρ) + S.channel T δρ := by abel
    have htri : δρ.traceNorm ≤ (δρ - S.channel T δρ).traceNorm + (S.channel T δρ).traceNorm := by
      conv_lhs => rw [hsplit]
      exact Matrix.traceNorm_add_le _ _
    have h1 : (δρ - S.channel T δρ).traceNorm ≤ (M / g) * Y.traceNorm := hdiff_bound T hT
    have h2 : (S.channel T δρ).traceNorm ≤ M * Real.exp (-g * T) * δρ.traceNorm :=
      gap_contraction_traceless S hgap hδρ_herm htrδρ hT
    linarith
  have hlim : Tendsto
      (fun T : ℝ ↦ (M / g) * Y.traceNorm + M * Real.exp (-g * T) * δρ.traceNorm)
      atTop (nhds ((M / g) * Y.traceNorm)) := by
    have h1 : Tendsto (fun T : ℝ ↦ -g * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hg) tendsto_id
    have h2 : Tendsto (fun T : ℝ ↦ M * Real.exp (-g * T) * δρ.traceNorm) atTop (nhds 0) := by
      have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-g * T)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using (hexp0.const_mul M).mul_const δρ.traceNorm
    simpa using tendsto_const_nhds.add h2
  have hev : ∀ᶠ T : ℝ in atTop,
      δρ.traceNorm ≤ (M / g) * Y.traceNorm + M * Real.exp (-g * T) * δρ.traceNorm :=
    Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ hT_bound T hT⟩
  exact ge_of_tendsto hlim hev

end GapSensitivity

/-- Unit-prefactor specialization (`M = 1`, Proposition 3.7, `\label{eq:basic-sensitivity}`):
`‖δρ‖₁ ≤ (1 / g) ‖δL(ρ₀)‖₁`. -/
theorem gap_sensitivity_bound_unit (S : NQSChannelSemigroup n)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ) :
    δρ.traceNorm ≤ (1 / g) * (δL S.stationaryState).traceNorm :=
  gap_sensitivity_bound S hg zero_le_one (fun ρ hρ t ht ↦ by simpa using hgap ρ hρ t ht)
    hpoisson

/-- **Operator-norm sensitivity bound** (Proposition 3.7, `\label{eq:operator-sensitivity}`):
`‖δρ‖₁ ≤ (M / g) ‖δL‖_{1 → 1}`. -/
theorem gap_sensitivity_operator_bound (S : NQSChannelSemigroup n)
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        M * Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ) :
    δρ.traceNorm ≤ (M / g) * Matrix.inducedTraceNorm δL := by
  have h1 := gap_sensitivity_bound S hg hM hgap hpoisson
  have hρ₀_norm : S.stationaryState.traceNorm = 1 := by
    rw [S.stationary_isDensity.posSemidef.traceNorm_eq_re_trace, S.stationary_isDensity.re_trace]
  have h2 : (δL S.stationaryState).traceNorm ≤ Matrix.inducedTraceNorm δL := by
    simpa [hρ₀_norm] using
      Matrix.apply_traceNorm_le_inducedTraceNorm_mul_traceNorm δL S.stationaryState
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hM hg.le))

/-- Unit-prefactor operator-norm sensitivity bound (`M = 1`, exact eq. (3.5),
`\label{eq:operator-sensitivity}`): `‖δρ‖₁ ≤ (1 / g) ‖δL‖_{1 → 1}`. -/
theorem gap_sensitivity_operator_bound_unit (S : NQSChannelSemigroup n)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → ∀ t ≥ (0 : ℝ),
      (S.channel t ρ - S.stationaryState).traceNorm ≤
        Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm)
    {δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δρ : Matrix n n ℂ}
    (hpoisson : IsPoissonPair S.generator S.stationaryState δL δρ) :
    δρ.traceNorm ≤ (1 / g) * Matrix.inducedTraceNorm δL :=
  gap_sensitivity_operator_bound S hg zero_le_one (fun ρ hρ t ht ↦ by simpa using hgap ρ hρ t ht)
    hpoisson

/-- End-to-end Doeblin-to-sensitivity theorem combining Proposition 3.4 and Proposition 3.7:
Doeblin minorization yields constants `g > 0`, `M ≥ 1` controlling every Poisson sensitivity pair
in both state-action norm (3.4) and `1 → 1` operator norm (3.5). -/
theorem doeblin_gap_sensitivity_bound (S : NQSChannelSemigroup n)
    (hdoeblin : HasDoeblinMinorization S.channel S.stationaryState) :
    ∃ g > (0 : ℝ), ∃ M ≥ (1 : ℝ),
      ∀ (δL : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (δρ : Matrix n n ℂ),
        IsPoissonPair S.generator S.stationaryState δL δρ →
        δρ.traceNorm ≤ (M / g) * (δL S.stationaryState).traceNorm ∧
        δρ.traceNorm ≤ (M / g) * Matrix.inducedTraceNorm δL := by
  obtain ⟨g, hg, M, hM, hgap⟩ := doeblin_spectral_gap_bound S hdoeblin
  refine ⟨g, hg, M, hM, fun δL δρ hpoisson ↦
    ⟨gap_sensitivity_bound S hg (by linarith) hgap hpoisson,
     gap_sensitivity_operator_bound S hg (by linarith) hgap hpoisson⟩⟩

end PoissonSensitivity

end Papers.arxiv_2512_12944
