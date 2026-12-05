module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.RotatingPulsating
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Time-Reversal Symmetry, Cauchy Uniqueness, and Periodic Shooting (ERTBP)

This module formalizes the dynamical symmetries, Cauchy uniqueness, planar invariance, shooting
mismatch geometry, periodic orbit criteria, and instantaneous Jacobi function used for numerical
validation and initial-condition refinement in the elliptic restricted three-body problem (ERTBP)
from Celletti, Lhotka, and Pucacco, *The dynamics around the collinear points of the elliptic
three-body problem: A normal form approach* (`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `ertbpHamiltonianVectorField_solution_unique`, `solvesErtbpODE_unique`,
  `exists_ertbpState_solution_Ioo`: Cauchy–Lipschitz uniqueness on open preconnected collisionless
  true-anomaly sets and local existence for the rotating-pulsating ERTBP initial value problem.
- `IsPlanarPhase`, `ertbp_planar_invariance`: exact invariance of the primary orbital plane
  `Z = p_Z = 0` via vertical reflection symmetry `(X, Y, Z) ↦ (X, Y, -Z)`.
- `timeReversePhase`, `timeReverseEvenZPhase`, `timeReverseState`,
  `hasDerivAt_timeReverse_ertbp`, `hasDerivAt_shift_two_pi_mul_ertbp`: odd-`Z` and even-`Z`
  time-reversal symmetries under `f ↦ -f` and `2π m`-shift invariance of the ERTBP equations.
- `StateVector`, `stateToPhase`, `phaseToState`, `ertbpStateVectorField`, `IsSymmetricPlanarIC`,
  `symmetricPlanarIC`, `symmetric_planar_orbit_parity`: six-dimensional state vector
  `S = (X, Y, Z, X', Y', Z')`, perpendicular crossing initial conditions, and even/odd parity on
  symmetric intervals `(-a, a)`.
- `HasPeriodP1`, `HasSymmetricEndpointP2`, `midpointMismatch`, `errorFnF`, `MeetsErrorThreshold`,
  `crossingErrorG`, `midpointMismatch_symmetric_planar`, `errorFnF_eq_zero_iff_crossing`,
  `hasSymmetricEndpointP2_iff_periodic`, `hasSymmetricEndpointP2_iff_hasPeriodP1`: shooting
  mismatch `δS₀ = S(-T/2) - S(T/2)`, vanishing of 4 of 6 components for symmetric planar orbits,
  joint vanishing of the half-period crossing errors, and global equivalence `P2 ↔ Periodic ↔ P1`
  for `T = 2π m`.
- `jacobiFunction`, `jacobiFunction_phaseToState`, `jacobiFunction_const_of_ecc_zero`,
  `hasDerivAt_jacobiFunction`, `jacobiFunction_symmetricPlanarIC`, `jacobiReducedIC`:
  instantaneous Jacobi function `C_J`, conservation in the circular problem (`e = 0`), explicit
  true-anomaly derivative in the elliptic problem, and scalar initial-condition reduction via
  `C_J(0)`.

## Source correspondence

- `\label{sec:numerical}`,
  `\label{err6}` (`E_HALO_v15_C.tex`, lines 1012–1178): state vector `S = (X, Y, Z, X', Y', Z')`,
  periodicity properties `P1` (`S(T) = S(0)`) and `P2` (`S(-T/2) = S(T/2)`), midpoint error
  `δS₀ = S(-T/2) - S(T/2)`, threshold `|δS₀| < ε`, symmetric planar initial conditions
  `Y₀ = Z₀ = X₀' = Z₀' = 0`, Jacobi relation `C_J(0)`, scalar error functions `F_k` and `G_k`, and
  resonant periodic orbit characterization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

open Set Filter
open scoped Topology NNReal

/-! ### Eccentricity denominator bounds and Cauchy uniqueness -/

/-- For elliptic eccentricity `|e| < 1`, `1 + e cos f > 0` for every true anomaly `f`. -/
theorem one_add_ecc_mul_cos_pos {e : ℝ} (he : |e| < 1) (f : ℝ) :
    0 < 1 + e * Real.cos f := by
  have hmul : |e * Real.cos f| < 1 := by
    calc
      |e * Real.cos f| = |e| * |Real.cos f| := abs_mul e (Real.cos f)
      _ ≤ |e| * 1 := by gcongr; exact Real.abs_cos_le_one f
      _ < 1 := by linarith
  linarith [neg_lt_of_abs_lt hmul]

/-- For elliptic eccentricity `|e| < 1`, the Keplerian denominator `1 + e cos f` never vanishes. -/
theorem one_add_ecc_mul_cos_ne_zero {e : ℝ} (he : |e| < 1) (f : ℝ) :
    1 + e * Real.cos f ≠ 0 :=
  (one_add_ecc_mul_cos_pos he f).ne'

private lemma eventuallyEq_ertbp_of_eq_at {e μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0) {z₁ z₂ : ℝ → PhaseSpace3}
    (hz₁ : ∀ f ∈ I, z₁ f ∈ collisionlessManifold μ ∧
      HasDerivAt z₁ (ertbpHamiltonianVectorField e μ f (z₁ f)) f)
    (hz₂ : ∀ f ∈ I, z₂ f ∈ collisionlessManifold μ ∧
      HasDerivAt z₂ (ertbpHamiltonianVectorField e μ f (z₂ f)) f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (heq : z₁ t₀ = z₂ t₀) : z₁ =ᶠ[𝓝 t₀] z₂ := by
  obtain ⟨K, W, hW, hlipW⟩ :=
    (contDiffAt_uncurry_ertbpHamiltonianVectorField (n := 1) (hcos t₀ ht₀)
      (hz₁ t₀ ht₀).1).exists_lipschitzOnWith
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hv : ∀ᶠ t in 𝓝 t₀,
      LipschitzOnWith K (ertbpHamiltonianVectorField e μ t) (Metric.ball (z₁ t₀) r) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht x hx y hy
    have htx : (t, x) ∈ W := hrW (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt ht hx)
    have hty : (t, y) ∈ W := hrW (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt ht hy)
    simpa only [Function.uncurry_apply_pair, Prod.edist_eq, edist_self, zero_max] using
      hlipW htx hty
  have hf : ∀ᶠ t in 𝓝 t₀, HasDerivAt z₁ (ertbpHamiltonianVectorField e μ t (z₁ t)) t ∧
      z₁ t ∈ Metric.ball (z₁ t₀) r := by
    filter_upwards [hI_open.mem_nhds ht₀,
      (hz₁ t₀ ht₀).2.continuousAt.eventually (Metric.ball_mem_nhds (z₁ t₀) hr)] with t ht hb
    exact ⟨(hz₁ t ht).2, hb⟩
  have hg : ∀ᶠ t in 𝓝 t₀, HasDerivAt z₂ (ertbpHamiltonianVectorField e μ t (z₂ t)) t ∧
      z₂ t ∈ Metric.ball (z₁ t₀) r := by
    have hb₀ : Metric.ball (z₁ t₀) r ∈ 𝓝 (z₂ t₀) := heq ▸ Metric.ball_mem_nhds (z₁ t₀) hr
    filter_upwards [hI_open.mem_nhds ht₀,
      (hz₂ t₀ ht₀).2.continuousAt.eventually hb₀] with t ht hb
    exact ⟨(hz₂ t ht).2, hb⟩
  exact ODE_solution_unique_of_eventually hv hf hg heq

/-- Cauchy–Lipschitz uniqueness on any open preconnected true-anomaly set `I` for collisionless
solutions of `ertbpHamiltonianVectorField` with `1 + e cos f ≠ 0`. -/
theorem ertbpHamiltonianVectorField_solution_unique {e μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0)
    {z₁ z₂ : ℝ → PhaseSpace3}
    (hz₁ : ∀ f ∈ I, z₁ f ∈ collisionlessManifold μ ∧
      HasDerivAt z₁ (ertbpHamiltonianVectorField e μ f (z₁ f)) f)
    (hz₂ : ∀ f ∈ I, z₂ f ∈ collisionlessManifold μ ∧
      HasDerivAt z₂ (ertbpHamiltonianVectorField e μ f (z₂ f)) f)
    {f₀ : ℝ} (hf₀ : f₀ ∈ I) (hinit : z₁ f₀ = z₂ f₀) : ∀ f ∈ I, z₁ f = z₂ f := by
  let U : Set ℝ := {t ∈ I | z₁ t = z₂ t}
  let V : Set ℝ := {t ∈ I | z₁ t ≠ z₂ t}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun t₀ ⟨ht₀, heq⟩ ↦
    inter_mem (hI_open.mem_nhds ht₀)
      (eventuallyEq_ertbp_of_eq_at hI_open hcos hz₁ hz₂ ht₀ heq)
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun t₀ ⟨ht₀, hne⟩ ↦ by
    have hcont := (hz₁ t₀ ht₀).2.continuousAt.dist (hz₂ t₀ ht₀).2.continuousAt
    filter_upwards [hI_open.mem_nhds ht₀,
      hcont.eventually (Ioi_mem_nhds (dist_pos.2 hne))] with t ht hpos
    exact ⟨ht, dist_pos.1 hpos⟩
  have hcov : I ⊆ U ∪ V := fun t ht ↦
    if h : z₁ t = z₂ t then Or.inl ⟨ht, h⟩ else Or.inr ⟨ht, h⟩
  intro f hf
  by_contra hf_ne
  obtain ⟨x, -, hxU, hxV⟩ :=
    hI_conn U V hU hV hcov ⟨f₀, hf₀, hf₀, hinit⟩ ⟨f, hf, hf, hf_ne⟩
  exact hxV.2 hxU.2

/-! ### Six-dimensional state vector `S = (q, q')` and second-order uniqueness -/

/-- Six-dimensional rotating-pulsating state vector `S = (q, q') = (X, Y, Z, X', Y', Z')`. -/
abbrev StateVector : Type := V3 × V3

/-- Conversion `(q, q') ↦ (q, p)` from state coordinates `(X, Y, Z, X', Y', Z')` to canonical
phase-space coordinates `(X, Y, Z, X' - Y, Y' + X, Z')`. -/
noncomputable def stateToPhase (S : StateVector) : PhaseSpace3 :=
  (S.1, S.2 + !₂[-S.1 1, S.1 0, 0])

/-- Unapplied unfolding equation for `stateToPhase`. -/
theorem stateToPhase_def :
    stateToPhase = fun S : StateVector ↦ (S.1, S.2 + !₂[-S.1 1, S.1 0, 0]) := by rfl

@[simp]
theorem stateToPhase_apply (S : StateVector) :
    stateToPhase S = (S.1, S.2 + !₂[-S.1 1, S.1 0, 0]) := by rfl

/-- Inverse conversion `(q, p) ↦ (q, q')` from canonical phase space to state coordinates. -/
noncomputable def phaseToState (z : PhaseSpace3) : StateVector :=
  (z.1, z.2 + !₂[z.1 1, -z.1 0, 0])

/-- Unapplied unfolding equation for `phaseToState`. -/
theorem phaseToState_def :
    phaseToState = fun z : PhaseSpace3 ↦ (z.1, z.2 + !₂[z.1 1, -z.1 0, 0]) := by rfl

@[simp]
theorem phaseToState_apply (z : PhaseSpace3) :
    phaseToState z = (z.1, z.2 + !₂[z.1 1, -z.1 0, 0]) := by rfl

/-- Left inverse `phaseToState (stateToPhase S) = S`. -/
theorem phaseToState_stateToPhase (S : StateVector) : phaseToState (stateToPhase S) = S := by
  rcases S with ⟨q, v⟩; ext i <;> fin_cases i <;> simp

/-- Right inverse `stateToPhase (phaseToState z) = z`. -/
theorem stateToPhase_phaseToState (z : PhaseSpace3) : stateToPhase (phaseToState z) = z := by
  rcases z with ⟨q, p⟩; ext i <;> fin_cases i <;> simp

/-- Collisionless membership for `stateToPhase S` depends only on the position `S.1`. -/
theorem stateToPhase_mem_collisionlessManifold_iff (μ : ℝ) (S : StateVector) :
    stateToPhase S ∈ collisionlessManifold μ ↔
      dist S.1 !₂[μ, 0, 0] ≠ 0 ∧ dist S.1 !₂[-1 + μ, 0, 0] ≠ 0 := by
  simp

/-- First-order vector field `(q', (2Y' + ∂_X Ω, -2X' + ∂_Y Ω, -Z + ∂_Z Ω))` on `StateVector`
equivalent to the rotating-pulsating ERTBP equations of motion. -/
noncomputable def ertbpStateVectorField (e μ f : ℝ) (S : StateVector) : StateVector :=
  (S.2, !₂[2 * S.2 1, -2 * S.2 0, -S.1 2] + ertbpPotentialGrad e μ S.1 f)

/-- Unapplied unfolding equation for `ertbpStateVectorField`. -/
theorem ertbpStateVectorField_def :
    ertbpStateVectorField = fun e μ f S ↦
      (S.2, !₂[2 * S.2 1, -2 * S.2 0, -S.1 2] + ertbpPotentialGrad e μ S.1 f) := by rfl

@[simp]
theorem ertbpStateVectorField_apply (e μ f : ℝ) (S : StateVector) :
    ertbpStateVectorField e μ f S =
      (S.2, !₂[2 * S.2 1, -2 * S.2 0, -S.1 2] + ertbpPotentialGrad e μ S.1 f) := by rfl

private lemma hasDerivAt_prod_v3_iff {z : ℝ → V3 × V3} {w : V3 × V3} {f : ℝ} :
    HasDerivAt z w f ↔ HasDerivAt (fun s ↦ (z s).1) w.1 f ∧ HasDerivAt (fun s ↦ (z s).2) w.2 f :=
  ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt.comp_hasDerivAt f h,
    (ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt.comp_hasDerivAt f h⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- Pointwise equivalence between solving the state-vector ODE `S' = ertbpStateVectorField` and
solving the Hamiltonian ODE `(stateToPhase ∘ S)' = ertbpHamiltonianVectorField`. -/
theorem hasDerivAt_ertbpStateVectorField_iff {e μ f : ℝ} {S : ℝ → StateVector} :
    HasDerivAt S (ertbpStateVectorField e μ f (S f)) f ↔
      HasDerivAt (fun s ↦ stateToPhase (S s))
        (ertbpHamiltonianVectorField e μ f (stateToPhase (S f))) f := by
  rw [hasDerivAt_prod_v3_iff, hasDerivAt_prod_v3_iff, hasDerivAt_v3_iff, hasDerivAt_v3_iff,
    hasDerivAt_v3_iff, hasDerivAt_v3_iff, ertbpStateVectorField_apply,
    ertbpHamiltonianVectorField_eq]
  simp only [stateToPhase_apply, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]
  constructor
  · rintro ⟨⟨hq0, hq1, hq2⟩, ⟨hv0, hv1, hv2⟩⟩
    refine ⟨⟨hq0.congr_deriv (by ring), hq1.congr_deriv (by ring), hq2⟩, ?_, ?_, hv2⟩
    · exact (hv0.fun_sub hq1).congr_of_eventuallyEq (.of_forall fun s ↦ by ring)
        |>.congr_deriv (by ring)
    · exact (hv1.fun_add hq0).congr_deriv (by ring)
  · rintro ⟨⟨hq0, hq1, hq2⟩, ⟨hp0, hp1, hp2⟩⟩
    have hq0' : HasDerivAt (fun s ↦ (S s).1 0) ((S f).2 0) f := hq0.congr_deriv (by ring)
    have hq1' : HasDerivAt (fun s ↦ (S s).1 1) ((S f).2 1) f := hq1.congr_deriv (by ring)
    refine ⟨⟨hq0', hq1', hq2⟩, ?_, ?_, hp2⟩
    · exact (hp0.fun_add hq1').congr_of_eventuallyEq (.of_forall fun s ↦ by ring)
        |>.congr_deriv (by ring)
    · exact (hp1.fun_sub hq0').congr_of_eventuallyEq (.of_forall fun s ↦ by ring)
        |>.congr_deriv (by ring)

/-- Cauchy–Lipschitz uniqueness for `ertbpStateVectorField` on any open preconnected collisionless
true-anomaly set `I` with `1 + e cos f ≠ 0`. -/
theorem ertbpStateVectorField_solution_unique {e μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0)
    {S₁ S₂ : ℝ → StateVector}
    (hS₁ : ∀ f ∈ I, stateToPhase (S₁ f) ∈ collisionlessManifold μ ∧
      HasDerivAt S₁ (ertbpStateVectorField e μ f (S₁ f)) f)
    (hS₂ : ∀ f ∈ I, stateToPhase (S₂ f) ∈ collisionlessManifold μ ∧
      HasDerivAt S₂ (ertbpStateVectorField e μ f (S₂ f)) f)
    {f₀ : ℝ} (hf₀ : f₀ ∈ I) (hinit : S₁ f₀ = S₂ f₀) : ∀ f ∈ I, S₁ f = S₂ f := by
  intro f hf
  have hz := ertbpHamiltonianVectorField_solution_unique hI_open hI_conn hcos
    (fun s hs ↦ ⟨(hS₁ s hs).1, hasDerivAt_ertbpStateVectorField_iff.1 (hS₁ s hs).2⟩)
    (fun s hs ↦ ⟨(hS₂ s hs).1, hasDerivAt_ertbpStateVectorField_iff.1 (hS₂ s hs).2⟩)
    hf₀ (congrArg stateToPhase hinit) f hf
  rw [← phaseToState_stateToPhase (S₁ f), ← phaseToState_stateToPhase (S₂ f), hz]

/-- Cauchy–Lipschitz uniqueness for the second-order rotating-pulsating ERTBP equations
`SolvesErtbpODE` given matching initial position `q₁ f₀ = q₂ f₀` and velocity
`deriv q₁ f₀ = deriv q₂ f₀`. -/
theorem solvesErtbpODE_unique {e μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0)
    {q₁ q₂ : ℝ → V3}
    (hcol₁ : ∀ f ∈ I, distPrimary₁ μ (q₁ f) ≠ 0 ∧ distPrimary₂ μ (q₁ f) ≠ 0)
    (hq₁ : SolvesErtbpODE e μ q₁ I)
    (hcol₂ : ∀ f ∈ I, distPrimary₁ μ (q₂ f) ≠ 0 ∧ distPrimary₂ μ (q₂ f) ≠ 0)
    (hq₂ : SolvesErtbpODE e μ q₂ I)
    {f₀ : ℝ} (hf₀ : f₀ ∈ I) (hq₀ : q₁ f₀ = q₂ f₀) (hdq₀ : deriv q₁ f₀ = deriv q₂ f₀) :
    ∀ f ∈ I, q₁ f = q₂ f := by
  have hc₁ : ∀ f ∈ I, (q₁ f, canonicalMomentum q₁ f) ∈ collisionlessManifold μ := fun f hf ↦ by
    rw [collisionlessManifold_def, mem_ofPred_eq]; exact hcol₁ f hf
  have hc₂ : ∀ f ∈ I, (q₂ f, canonicalMomentum q₂ f) ∈ collisionlessManifold μ := fun f hf ↦ by
    rw [collisionlessManifold_def, mem_ofPred_eq]; exact hcol₂ f hf
  have hz₁_s := (hasDerivAt_ertbpHamiltonian_iff_ode hI_open hc₁).2 ⟨fun _ _ ↦ rfl, hq₁⟩
  have hz₂_s := (hasDerivAt_ertbpHamiltonian_iff_ode hI_open hc₂).2 ⟨fun _ _ ↦ rfl, hq₂⟩
  have hz₁ : ∀ f ∈ I, (q₁ f, canonicalMomentum q₁ f) ∈ collisionlessManifold μ ∧
      HasDerivAt (fun s ↦ (q₁ s, canonicalMomentum q₁ s))
        (ertbpHamiltonianVectorField e μ f (q₁ f, canonicalMomentum q₁ f)) f :=
    fun f hf ↦ ⟨hc₁ f hf, by
      simpa only [stdSymplecticForm_hamiltonianVectorField_ertbp (hc₁ f hf)] using hz₁_s f hf⟩
  have hz₂ : ∀ f ∈ I, (q₂ f, canonicalMomentum q₂ f) ∈ collisionlessManifold μ ∧
      HasDerivAt (fun s ↦ (q₂ s, canonicalMomentum q₂ s))
        (ertbpHamiltonianVectorField e μ f (q₂ f, canonicalMomentum q₂ f)) f :=
    fun f hf ↦ ⟨hc₂ f hf, by
      simpa only [stdSymplecticForm_hamiltonianVectorField_ertbp (hc₂ f hf)] using hz₂_s f hf⟩
  have hinit : (q₁ f₀, canonicalMomentum q₁ f₀) = (q₂ f₀, canonicalMomentum q₂ f₀) := by
    have hd₁ : DifferentiableAt ℝ q₁ f₀ := ((solvesErtbpODE_iff e μ q₁ I).1 hq₁ f₀ hf₀).1
    have hd₂ : DifferentiableAt ℝ q₂ f₀ := ((solvesErtbpODE_iff e μ q₂ I).1 hq₂ f₀ hf₀).1
    refine Prod.ext hq₀ ?_
    rw [v3_ext_iff]
    simp only [canonicalMomentum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ← deriv_v3_apply hd₁, ← deriv_v3_apply hd₂, hq₀, hdq₀, and_self]
  exact fun f hf ↦ congrArg Prod.fst
    (ertbpHamiltonianVectorField_solution_unique hI_open hI_conn hcos hz₁ hz₂ hf₀ hinit f hf)

/-- Local Cauchy–Lipschitz existence for the ERTBP state-vector initial value problem around any
initial true anomaly `f₀` and collisionless initial state `S₀` with `1 + e cos f₀ ≠ 0`. -/
theorem exists_ertbpState_solution_Ioo {e μ f₀ : ℝ} {S₀ : StateVector}
    (hc₀ : 1 + e * Real.cos f₀ ≠ 0) (hcol₀ : stateToPhase S₀ ∈ collisionlessManifold μ) :
    ∃ (S : ℝ → StateVector) (a : ℝ), 0 < a ∧ S f₀ = S₀ ∧
      ∀ f ∈ Ioo (f₀ - a) (f₀ + a),
        1 + e * Real.cos f ≠ 0 ∧
        stateToPhase (S f) ∈ collisionlessManifold μ ∧
        HasDerivAt S (ertbpStateVectorField e μ f (S f)) f := by
  let G : ℝ × PhaseSpace3 → ℝ × PhaseSpace3 :=
    fun y ↦ (1, ertbpHamiltonianVectorField e μ y.1 y.2)
  have hG : ContDiffAt ℝ 1 G (f₀, stateToPhase S₀) :=
    contDiffAt_const.prodMk (contDiffAt_uncurry_ertbpHamiltonianVectorField hc₀ hcol₀)
  obtain ⟨α, hα₀, ε, hε, hα⟩ :=
    hG.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ f₀
  have hf₀_mem : f₀ ∈ Ioo (f₀ - ε) (f₀ + ε) := ⟨by linarith, by linarith⟩
  have hα_fst : ∀ f ∈ Ioo (f₀ - ε) (f₀ + ε), (α f).1 = f := by
    have hd : DifferentiableOn ℝ (fun f ↦ (α f).1 - f) (Ioo (f₀ - ε) (f₀ + ε)) := fun f hf ↦
      (((ContinuousLinearMap.fst ℝ ℝ PhaseSpace3).hasFDerivAt.comp_hasDerivAt f (hα f hf)).fun_sub
        (hasDerivAt_id f)).differentiableAt.differentiableWithinAt
    have hd0 : EqOn (deriv (fun f ↦ (α f).1 - f)) 0 (Ioo (f₀ - ε) (f₀ + ε)) := fun f hf ↦ by
      have hf₁ : HasDerivAt (fun s ↦ (α s).1) 1 f :=
        (ContinuousLinearMap.fst ℝ ℝ PhaseSpace3).hasFDerivAt.comp_hasDerivAt f (hα f hf)
      simpa using (hf₁.fun_sub (hasDerivAt_id f)).deriv
    intro f hf
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd hd0 hf hf₀_mem
    have h0 : (α f₀).1 - f₀ = 0 := by simp [hα₀]
    linarith
  have hcont_α : ContinuousAt (fun f ↦ (α f).2) f₀ :=
    ((ContinuousLinearMap.snd ℝ ℝ PhaseSpace3).hasFDerivAt.comp_hasDerivAt f₀
      (hα f₀ hf₀_mem)).continuousAt
  have hcont_cos : ContinuousAt (fun f ↦ 1 + e * Real.cos f) f₀ :=
    continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt)
  have hcol_nhds : {f | (α f).2 ∈ collisionlessManifold μ} ∈ 𝓝 f₀ :=
    hcont_α.eventually ((isOpen_collisionlessManifold μ).mem_nhds (by simpa [hα₀] using hcol₀))
  have hcos_nhds : {f | 1 + e * Real.cos f ≠ 0} ∈ 𝓝 f₀ :=
    hcont_cos.eventually (isOpen_ne.mem_nhds hc₀)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds (by linarith : f₀ - ε < f₀) (by linarith : f₀ < f₀ + ε))
      (inter_mem hcos_nhds hcol_nhds))
  refine ⟨fun f ↦ phaseToState (α f).2, δ, hδ,
    by dsimp only; rw [hα₀, phaseToState_stateToPhase], fun f hf ↦ ?_⟩
  obtain ⟨hf_ε, hf_cos, hf_col⟩ := hδ_sub (by rwa [Metric.mem_ball, Real.dist_eq, abs_lt,
    sub_lt_iff_lt_add', lt_sub_iff_add_lt'])
  have hz_deriv : HasDerivAt (fun s ↦ (α s).2) (ertbpHamiltonianVectorField e μ f (α f).2) f := by
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ PhaseSpace3).hasFDerivAt.comp_hasDerivAt f
      (hα f hf_ε)
    simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, G, hα_fst f hf_ε] using hsnd
  refine ⟨hf_cos, ?_, hasDerivAt_ertbpStateVectorField_iff.2 ?_⟩
  · rw [stateToPhase_phaseToState]; exact hf_col
  · exact (hz_deriv.congr_of_eventuallyEq
      (.of_forall fun s ↦ stateToPhase_phaseToState (α s).2)).congr_deriv
      (congrArg (ertbpHamiltonianVectorField e μ f) (stateToPhase_phaseToState (α f).2)).symm

/-! ### Planar invariance (`Z ≡ 0`) via vertical reflection symmetry -/

/-- Predicate characterizing phase-space states `(q, p)` lying in the primary orbital plane
`Z = 0` and `p_Z = 0`. -/
def IsPlanarPhase (z : PhaseSpace3) : Prop := z.1 2 = 0 ∧ z.2 2 = 0

/-- Unapplied unfolding equation for `IsPlanarPhase`. -/
theorem isPlanarPhase_def :
    IsPlanarPhase = fun z : PhaseSpace3 ↦ z.1 2 = 0 ∧ z.2 2 = 0 := by rfl

@[simp]
theorem isPlanarPhase_iff (z : PhaseSpace3) :
    IsPlanarPhase z ↔ z.1 2 = 0 ∧ z.2 2 = 0 := by rfl

/-- Planarity of `stateToPhase S` is equivalent to `S.1 2 = 0 ∧ S.2 2 = 0`. -/
theorem isPlanarPhase_stateToPhase (S : StateVector) :
    IsPlanarPhase (stateToPhase S) ↔ S.1 2 = 0 ∧ S.2 2 = 0 := by simp

private lemma distPrimary₁_nonneg (μ : ℝ) (q : V3) : 0 ≤ distPrimary₁ μ q := by
  rw [distPrimary₁_apply]; exact dist_nonneg

private lemma distPrimary₂_nonneg (μ : ℝ) (q : V3) : 0 ≤ distPrimary₂ μ q := by
  rw [distPrimary₂_apply]; exact dist_nonneg

private lemma distPrimary_neg_yz (μ : ℝ) (q : V3) {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) :
    distPrimary₁ μ !₂[q 0, s₁ * q 1, s₂ * q 2] = distPrimary₁ μ q ∧
      distPrimary₂ μ !₂[q 0, s₁ * q 1, s₂ * q 2] = distPrimary₂ μ q := by
  refine ⟨(sq_eq_sq₀ (distPrimary₁_nonneg _ _) (distPrimary₁_nonneg _ _)).1 ?_,
    (sq_eq_sq₀ (distPrimary₂_nonneg _ _) (distPrimary₂_nonneg _ _)).1 ?_⟩
  · rw [distPrimary₁_sq, distPrimary₁_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (q 1 ^ 2) * hs₁ + (q 2 ^ 2) * hs₂
  · rw [distPrimary₂_sq, distPrimary₂_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (q 1 ^ 2) * hs₁ + (q 2 ^ 2) * hs₂

private noncomputable def reflectVerticalPhase (z : PhaseSpace3) : PhaseSpace3 :=
  (!₂[z.1 0, z.1 1, -z.1 2], !₂[z.2 0, z.2 1, -z.2 2])

private lemma distPrimary_reflectVertical (μ : ℝ) (q : V3) :
    distPrimary₁ μ !₂[q 0, q 1, -q 2] = distPrimary₁ μ q ∧
      distPrimary₂ μ !₂[q 0, q 1, -q 2] = distPrimary₂ μ q := by
  simpa using distPrimary_neg_yz μ q (s₁ := 1) (s₂ := -1) (by norm_num) (by norm_num)

private lemma hasDerivAt_reflectVertical_ertbp {e μ f : ℝ} {z : ℝ → PhaseSpace3}
    (hz : HasDerivAt z (ertbpHamiltonianVectorField e μ f (z f)) f) :
    HasDerivAt (fun s ↦ reflectVerticalPhase (z s))
      (ertbpHamiltonianVectorField e μ f (reflectVerticalPhase (z f))) f := by
  obtain ⟨h1, h2⟩ := distPrimary_reflectVertical μ (z f).1
  obtain ⟨⟨hq0, hq1, hq2⟩, ⟨hp0, hp1, hp2⟩⟩ :=
    (hasDerivAt_prod_v3_iff.1 hz).imp hasDerivAt_v3_iff.1 hasDerivAt_v3_iff.1
  rw [hasDerivAt_prod_v3_iff, hasDerivAt_v3_iff, hasDerivAt_v3_iff,
    ertbpHamiltonianVectorField_eq, ertbpPotentialGrad_def, effectivePotentialGrad_def]
  simp only [ertbpHamiltonianVectorField_eq, ertbpPotentialGrad_def, effectivePotentialGrad_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, primaryPos₁_apply, primaryPos₂_apply] at hq0 hq1 hq2 hp0 hp1 hp2
  simp only [reflectVerticalPhase, h1, h2, primaryPos₁_apply, primaryPos₂_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨⟨hq0, hq1, hq2.neg.congr_deriv (by ring)⟩,
    hp0, hp1, hp2.neg.congr_deriv (by ring)⟩

/-- Planar invariance of the ERTBP: if a collisionless Hamiltonian trajectory `z` on an open
preconnected true-anomaly set `I` (`1 + e cos f ≠ 0`) lies in the orbital plane `Z = p_Z = 0` at a
single epoch `f₀ ∈ I`, then `IsPlanarPhase (z f)` holds for every `f ∈ I`. -/
theorem ertbp_planar_invariance {e μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0)
    {z : ℝ → PhaseSpace3}
    (hz : ∀ f ∈ I, z f ∈ collisionlessManifold μ ∧
      HasDerivAt z (ertbpHamiltonianVectorField e μ f (z f)) f)
    {f₀ : ℝ} (hf₀ : f₀ ∈ I) (hplan : IsPlanarPhase (z f₀)) : ∀ f ∈ I, IsPlanarPhase (z f) := by
  have href : ∀ f ∈ I, reflectVerticalPhase (z f) ∈ collisionlessManifold μ ∧
      HasDerivAt (fun s ↦ reflectVerticalPhase (z s))
        (ertbpHamiltonianVectorField e μ f (reflectVerticalPhase (z f))) f := fun f hf ↦ by
    obtain ⟨h1, h2⟩ := distPrimary_reflectVertical μ (z f).1
    have hcol := (hz f hf).1
    rw [collisionlessManifold_def, mem_ofPred_eq] at hcol
    exact ⟨by rw [collisionlessManifold_def, mem_ofPred_eq]; simpa only [reflectVerticalPhase,
      h1, h2] using hcol, hasDerivAt_reflectVertical_ertbp (hz f hf).2⟩
  have hinit : reflectVerticalPhase (z f₀) = z f₀ := by
    rcases hplan with ⟨hq2, hp2⟩
    rcases hzf₀ : z f₀ with ⟨q₀, p₀⟩
    simp only [hzf₀] at hq2 hp2
    ext i <;> fin_cases i <;> simp [reflectVerticalPhase, hq2, hp2]
  intro f hf
  have heq := ertbpHamiltonianVectorField_solution_unique hI_open hI_conn hcos href hz hf₀ hinit
    f hf
  have hq : -(z f).1 2 = (z f).1 2 := by
    simpa [reflectVerticalPhase] using congrArg (fun w : PhaseSpace3 ↦ w.1 2) heq
  have hp : -(z f).2 2 = (z f).2 2 := by
    simpa [reflectVerticalPhase] using congrArg (fun w : PhaseSpace3 ↦ w.2 2) heq
  exact ⟨by linarith, by linarith⟩

/-! ### Time-reversal symmetries (`f ↦ -f`) and `2π m`-shift invariance -/

/-- Phase-space time-reversal involution `(X, Y, Z, p_X, p_Y, p_Z) ↦ (X, -Y, -Z, -p_X, p_Y, p_Z)`
fixing the `X`-axis (`Y = Z = p_X = 0`) under `f ↦ -f`. -/
noncomputable def timeReversePhase (z : PhaseSpace3) : PhaseSpace3 :=
  (!₂[z.1 0, -z.1 1, -z.1 2], !₂[-z.2 0, z.2 1, z.2 2])

/-- Unapplied unfolding equation for `timeReversePhase`. -/
theorem timeReversePhase_def :
    timeReversePhase = fun z : PhaseSpace3 ↦
      (!₂[z.1 0, -z.1 1, -z.1 2], !₂[-z.2 0, z.2 1, z.2 2]) := by rfl

@[simp]
theorem timeReversePhase_apply (z : PhaseSpace3) :
    timeReversePhase z = (!₂[z.1 0, -z.1 1, -z.1 2], !₂[-z.2 0, z.2 1, z.2 2]) := by rfl

/-- Involution `timeReversePhase (timeReversePhase z) = z`. -/
theorem timeReversePhase_involutive (z : PhaseSpace3) :
    timeReversePhase (timeReversePhase z) = z := by
  rcases z with ⟨q, p⟩; ext i <;> fin_cases i <;> simp

/-- Even-`Z` phase-space time-reversal involution
`(X, Y, Z, p_X, p_Y, p_Z) ↦ (X, -Y, Z, -p_X, p_Y, -p_Z)` fixing the `XZ`-plane under `f ↦ -f`. -/
noncomputable def timeReverseEvenZPhase (z : PhaseSpace3) : PhaseSpace3 :=
  (!₂[z.1 0, -z.1 1, z.1 2], !₂[-z.2 0, z.2 1, -z.2 2])

/-- Unapplied unfolding equation for `timeReverseEvenZPhase`. -/
theorem timeReverseEvenZPhase_def :
    timeReverseEvenZPhase = fun z : PhaseSpace3 ↦
      (!₂[z.1 0, -z.1 1, z.1 2], !₂[-z.2 0, z.2 1, -z.2 2]) := by rfl

@[simp]
theorem timeReverseEvenZPhase_apply (z : PhaseSpace3) :
    timeReverseEvenZPhase z = (!₂[z.1 0, -z.1 1, z.1 2], !₂[-z.2 0, z.2 1, -z.2 2]) := by rfl

/-- State-vector time-reversal involution `(X, Y, Z, X', Y', Z') ↦ (X, -Y, -Z, -X', Y', Z')`
associated to `f ↦ -f`. -/
noncomputable def timeReverseState (S : StateVector) : StateVector :=
  (!₂[S.1 0, -S.1 1, -S.1 2], !₂[-S.2 0, S.2 1, S.2 2])

/-- Unapplied unfolding equation for `timeReverseState`. -/
theorem timeReverseState_def :
    timeReverseState = fun S : StateVector ↦
      (!₂[S.1 0, -S.1 1, -S.1 2], !₂[-S.2 0, S.2 1, S.2 2]) := by rfl

@[simp]
theorem timeReverseState_apply (S : StateVector) :
    timeReverseState S = (!₂[S.1 0, -S.1 1, -S.1 2], !₂[-S.2 0, S.2 1, S.2 2]) := by rfl

/-- Involution `timeReverseState (timeReverseState S) = S`. -/
theorem timeReverseState_involutive (S : StateVector) :
    timeReverseState (timeReverseState S) = S := by
  rcases S with ⟨q, v⟩; ext i <;> fin_cases i <;> simp

/-- Compatibility `stateToPhase (timeReverseState S) = timeReversePhase (stateToPhase S)` between
state-space and phase-space time reversal. -/
theorem stateToPhase_timeReverseState (S : StateVector) :
    stateToPhase (timeReverseState S) = timeReversePhase (stateToPhase S) := by
  rcases S with ⟨q, v⟩
  rw [stateToPhase_apply, timeReverseState_apply, timeReversePhase_apply, stateToPhase_apply,
    Prod.ext_iff, v3_ext_iff, v3_ext_iff]
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, true_and, and_true]
  ring

private lemma distPrimary_timeReverse (μ : ℝ) (q : V3) :
    distPrimary₁ μ !₂[q 0, -q 1, -q 2] = distPrimary₁ μ q ∧
      distPrimary₂ μ !₂[q 0, -q 1, -q 2] = distPrimary₂ μ q := by
  simpa using distPrimary_neg_yz μ q (s₁ := -1) (s₂ := -1) (by norm_num) (by norm_num)

/-- Time reversal preserves `collisionlessManifold μ`. -/
theorem timeReversePhase_mem_collisionlessManifold (μ : ℝ) (z : PhaseSpace3) :
    timeReversePhase z ∈ collisionlessManifold μ ↔ z ∈ collisionlessManifold μ := by
  obtain ⟨h1, h2⟩ := distPrimary_timeReverse μ z.1
  simp only [collisionlessManifold_def, mem_ofPred_eq, timeReversePhase_apply, h1, h2]

/-- Time-reversal symmetry of the ERTBP Hamiltonian ODE: if `z` solves Hamilton's equations on `I`,
then `s ↦ timeReversePhase (z (-s))` solves Hamilton's equations at every `f` with `-f ∈ I`. -/
theorem hasDerivAt_timeReverse_ertbp {e μ : ℝ} {z : ℝ → PhaseSpace3} {I : Set ℝ}
    (hz : ∀ s ∈ I, HasDerivAt z (ertbpHamiltonianVectorField e μ s (z s)) s)
    {f : ℝ} (hf : -f ∈ I) :
    HasDerivAt (fun s ↦ timeReversePhase (z (-s)))
      (ertbpHamiltonianVectorField e μ f (timeReversePhase (z (-f)))) f := by
  obtain ⟨h1, h2⟩ := distPrimary_timeReverse μ (z (-f)).1
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) f := (hasDerivAt_id f).neg
  have hz_neg : HasDerivAt (fun s ↦ z (-s))
      (-ertbpHamiltonianVectorField e μ (-f) (z (-f))) f :=
    ((hz (-f) hf).scomp f hneg).congr_deriv (neg_one_smul ℝ _)
  obtain ⟨⟨hq0, hq1, hq2⟩, ⟨hp0, hp1, hp2⟩⟩ :=
    (hasDerivAt_prod_v3_iff.1 hz_neg).imp hasDerivAt_v3_iff.1 hasDerivAt_v3_iff.1
  rw [hasDerivAt_prod_v3_iff, hasDerivAt_v3_iff, hasDerivAt_v3_iff,
    ertbpHamiltonianVectorField_eq, ertbpPotentialGrad_def, effectivePotentialGrad_def]
  simp only [Prod.fst_neg, Prod.snd_neg, ertbpHamiltonianVectorField_eq, ertbpPotentialGrad_def,
    effectivePotentialGrad_def, Real.cos_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, primaryPos₁_apply,
    primaryPos₂_apply] at hq0 hq1 hq2 hp0 hp1 hp2
  simp only [timeReversePhase_apply, h1, h2, primaryPos₁_apply, primaryPos₂_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨⟨hq0.congr_deriv (by ring), hq1.neg.congr_deriv (by ring), hq2.neg.congr_deriv (by ring)⟩,
    hp0.neg.congr_deriv (by ring), hp1.congr_deriv (by ring), hp2.congr_deriv (by ring)⟩

/-- Even-`Z` time-reversal symmetry `(X(-f), -Y(-f), Z(-f), -p_X(-f), p_Y(-f), -p_Z(-f))` of the
3D ERTBP Hamiltonian ODE. -/
theorem hasDerivAt_timeReverseEvenZ_ertbp {e μ : ℝ} {z : ℝ → PhaseSpace3} {I : Set ℝ}
    (hz : ∀ s ∈ I, HasDerivAt z (ertbpHamiltonianVectorField e μ s (z s)) s)
    {f : ℝ} (hf : -f ∈ I) :
    HasDerivAt (fun s ↦ timeReverseEvenZPhase (z (-s)))
      (ertbpHamiltonianVectorField e μ f (timeReverseEvenZPhase (z (-f)))) f := by
  have heq : ∀ w : PhaseSpace3, timeReverseEvenZPhase w =
      reflectVerticalPhase (timeReversePhase w) := by
    rintro ⟨q, p⟩; ext i <;> fin_cases i <;> simp [reflectVerticalPhase]
  have href := hasDerivAt_reflectVertical_ertbp (hasDerivAt_timeReverse_ertbp hz hf)
  exact (href.congr_of_eventuallyEq (.of_forall fun s ↦ heq (z (-s)))).congr_deriv
    (congrArg _ (heq (z (-f))).symm)

/-- State-vector time-reversal symmetry: if `S` solves `ertbpStateVectorField` on `I`, then
`s ↦ timeReverseState (S (-s))` solves `ertbpStateVectorField` at every `f` with `-f ∈ I`. -/
theorem hasDerivAt_timeReverse_ertbpState {e μ : ℝ} {S : ℝ → StateVector} {I : Set ℝ}
    (hS : ∀ s ∈ I, HasDerivAt S (ertbpStateVectorField e μ s (S s)) s)
    {f : ℝ} (hf : -f ∈ I) :
    HasDerivAt (fun s ↦ timeReverseState (S (-s)))
      (ertbpStateVectorField e μ f (timeReverseState (S (-f)))) f := by
  rw [hasDerivAt_ertbpStateVectorField_iff]
  have htr := hasDerivAt_timeReverse_ertbp
    (fun s hs ↦ hasDerivAt_ertbpStateVectorField_iff.1 (hS s hs)) hf
  exact (htr.congr_of_eventuallyEq (.of_forall fun s ↦ stateToPhase_timeReverseState (S (-s))))
    |>.congr_deriv (congrArg _ (stateToPhase_timeReverseState (S (-f))).symm)

/-- Periodicity of `ertbpHamiltonianVectorField` under integer multiples `2π m` (`m : ℤ`) of the
synodic primary period. -/
theorem ertbpHamiltonianVectorField_add_two_pi_mul_int (e μ f : ℝ) (m : ℤ) (z : PhaseSpace3) :
    ertbpHamiltonianVectorField e μ (f + 2 * Real.pi * (m : ℝ)) z =
      ertbpHamiltonianVectorField e μ f z := by
  have hcos : Real.cos (f + 2 * Real.pi * (m : ℝ)) = Real.cos f := by
    simpa only [mul_comm (2 * Real.pi) (m : ℝ)] using Real.cos_add_int_mul_two_pi f m
  simp only [ertbpHamiltonianVectorField_eq, ertbpPotentialGrad_def, hcos]

/-- Shift invariance of the ERTBP Hamiltonian ODE under `f ↦ f + 2π m` (`m : ℤ`). -/
theorem hasDerivAt_shift_two_pi_mul_ertbp {e μ : ℝ} {z : ℝ → PhaseSpace3} {I : Set ℝ} (m : ℤ)
    (hz : ∀ s ∈ I, HasDerivAt z (ertbpHamiltonianVectorField e μ s (z s)) s)
    {f : ℝ} (hf : f + 2 * Real.pi * (m : ℝ) ∈ I) :
    HasDerivAt (fun s ↦ z (s + 2 * Real.pi * (m : ℝ)))
      (ertbpHamiltonianVectorField e μ f (z (f + 2 * Real.pi * (m : ℝ)))) f := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + 2 * Real.pi * (m : ℝ)) 1 f :=
    (hasDerivAt_id f).add_const (2 * Real.pi * (m : ℝ))
  exact ((hz (f + 2 * Real.pi * (m : ℝ)) hf).scomp f hshift).congr_deriv
    (by rw [one_smul, ertbpHamiltonianVectorField_add_two_pi_mul_int])

/-- Shift invariance of the ERTBP state-vector ODE under `f ↦ f + 2π m` (`m : ℤ`). -/
theorem hasDerivAt_shift_two_pi_mul_ertbpState {e μ : ℝ} {S : ℝ → StateVector} {I : Set ℝ} (m : ℤ)
    (hS : ∀ s ∈ I, HasDerivAt S (ertbpStateVectorField e μ s (S s)) s)
    {f : ℝ} (hf : f + 2 * Real.pi * (m : ℝ) ∈ I) :
    HasDerivAt (fun s ↦ S (s + 2 * Real.pi * (m : ℝ)))
      (ertbpStateVectorField e μ f (S (f + 2 * Real.pi * (m : ℝ)))) f := by
  rw [hasDerivAt_ertbpStateVectorField_iff]
  exact hasDerivAt_shift_two_pi_mul_ertbp m
    (fun s hs ↦ hasDerivAt_ertbpStateVectorField_iff.1 (hS s hs)) hf

/-! ### Perpendicular crossing initial conditions, parity, and periodic shooting -/

/-- Perpendicular crossing planar initial condition `Y₀ = Z₀ = X₀' = Z₀' = 0` (`4` of `6` state
components vanishing identically at `f = 0`). -/
def IsSymmetricPlanarIC (S₀ : StateVector) : Prop :=
  S₀.1 1 = 0 ∧ S₀.1 2 = 0 ∧ S₀.2 0 = 0 ∧ S₀.2 2 = 0

/-- Unapplied unfolding equation for `IsSymmetricPlanarIC`. -/
theorem isSymmetricPlanarIC_def :
    IsSymmetricPlanarIC = fun S₀ : StateVector ↦
      S₀.1 1 = 0 ∧ S₀.1 2 = 0 ∧ S₀.2 0 = 0 ∧ S₀.2 2 = 0 := by rfl

@[simp]
theorem isSymmetricPlanarIC_iff (S₀ : StateVector) :
    IsSymmetricPlanarIC S₀ ↔ S₀.1 1 = 0 ∧ S₀.1 2 = 0 ∧ S₀.2 0 = 0 ∧ S₀.2 2 = 0 := by rfl

/-- Parameterized symmetric planar initial state `(X₀, 0, 0, 0, Y₀', 0)`. -/
noncomputable def symmetricPlanarIC (X₀ Y₀' : ℝ) : StateVector :=
  (!₂[X₀, 0, 0], !₂[0, Y₀', 0])

/-- Unapplied unfolding equation for `symmetricPlanarIC`. -/
theorem symmetricPlanarIC_def :
    symmetricPlanarIC = fun X₀ Y₀' : ℝ ↦ ((!₂[X₀, 0, 0], !₂[0, Y₀', 0]) : StateVector) := by rfl

@[simp]
theorem symmetricPlanarIC_apply (X₀ Y₀' : ℝ) :
    symmetricPlanarIC X₀ Y₀' = (!₂[X₀, 0, 0], !₂[0, Y₀', 0]) := by rfl

/-- Every state built via `symmetricPlanarIC X₀ Y₀'` satisfies `IsSymmetricPlanarIC`. -/
theorem isSymmetricPlanarIC_symmetricPlanarIC (X₀ Y₀' : ℝ) :
    IsSymmetricPlanarIC (symmetricPlanarIC X₀ Y₀') := by simp

/-- A state `S₀` satisfies `IsSymmetricPlanarIC` iff it is planar (`Z₀ = Z₀' = 0`) and fixed by
`timeReverseState`. -/
theorem timeReverseState_eq_self_and_planar_iff (S₀ : StateVector) :
    timeReverseState S₀ = S₀ ∧ IsPlanarPhase (stateToPhase S₀) ↔ IsSymmetricPlanarIC S₀ := by
  rcases S₀ with ⟨q, v⟩
  rw [timeReverseState_apply, Prod.mk.injEq, v3_ext_iff, v3_ext_iff,
    isPlanarPhase_stateToPhase, isSymmetricPlanarIC_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, true_and, and_true]
  exact ⟨fun ⟨⟨⟨hq1, _⟩, hv0⟩, hq2, hv2⟩ ↦ ⟨by linarith, hq2, by linarith, hv2⟩,
    fun ⟨hq1, hq2, hv0, hv2⟩ ↦ ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, hq2, hv2⟩⟩

/-- Even/odd reflection symmetry of any collisionless ERTBP trajectory `S` on a symmetric open
interval `(-a, a)` (`0 < a`) starting from a perpendicular planar crossing `IsSymmetricPlanarIC
(S 0)`: `X(-f) = X(f)`, `Y(-f) = -Y(f)`, `Z(f) = 0`, `X'(-f) = -X'(f)`, `Y'(-f) = Y'(f)`, and
`Z'(f) = 0`. -/
theorem symmetric_planar_orbit_parity {e μ a : ℝ} (ha : 0 < a)
    (hcos : ∀ f ∈ Ioo (-a) a, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f ∈ Ioo (-a) a, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f)
    (hIC : IsSymmetricPlanarIC (S 0)) :
    ∀ f ∈ Ioo (-a) a,
      S (-f) = (!₂[(S f).1 0, -(S f).1 1, 0], !₂[-(S f).2 0, (S f).2 1, 0]) ∧
        (S f).1 2 = 0 ∧ (S f).2 2 = 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  obtain ⟨hfix₀, hplan₀⟩ := (timeReverseState_eq_self_and_planar_iff (S 0)).2 hIC
  have hz : ∀ f ∈ Ioo (-a) a, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt (fun s ↦ stateToPhase (S s))
        (ertbpHamiltonianVectorField e μ f (stateToPhase (S f))) f :=
    fun f hf ↦ ⟨(hS f hf).1, hasDerivAt_ertbpStateVectorField_iff.1 (hS f hf).2⟩
  have hplan : ∀ f ∈ Ioo (-a) a, (S f).1 2 = 0 ∧ (S f).2 2 = 0 := fun f hf ↦ by
    simpa using ertbp_planar_invariance isOpen_Ioo isPreconnected_Ioo hcos hz h0_mem hplan₀ f hf
  have hS_rev : ∀ f ∈ Ioo (-a) a,
      stateToPhase (timeReverseState (S (-f))) ∈ collisionlessManifold μ ∧
        HasDerivAt (fun s ↦ timeReverseState (S (-s)))
          (ertbpStateVectorField e μ f (timeReverseState (S (-f)))) f := by
    intro f hf
    have hnf : -f ∈ Ioo (-a) a := ⟨by linarith [hf.2], by linarith [hf.1]⟩
    refine ⟨?_, hasDerivAt_timeReverse_ertbpState (fun s hs ↦ (hS s hs).2) hnf⟩
    rw [stateToPhase_timeReverseState, timeReversePhase_mem_collisionlessManifold]
    exact (hS (-f) hnf).1
  have hinit : timeReverseState (S (-0)) = S 0 := by simpa using hfix₀
  have heq := ertbpStateVectorField_solution_unique isOpen_Ioo isPreconnected_Ioo hcos
    hS_rev hS h0_mem hinit
  intro f hf
  obtain ⟨hz1, hz2⟩ := hplan f hf
  have htr : S (-f) = timeReverseState (S f) := by rw [← heq f hf, timeReverseState_involutive]
  refine ⟨?_, hz1, hz2⟩
  rw [htr, timeReverseState_apply, hz1, hz2, neg_zero]

/-- Property `P1`: endpoint periodicity `S(T) = S(0)` at period `T`. -/
def HasPeriodP1 (S : ℝ → StateVector) (T : ℝ) : Prop := S T = S 0

/-- Unapplied unfolding equation for `HasPeriodP1`. -/
theorem hasPeriodP1_def :
    HasPeriodP1 = fun (S : ℝ → StateVector) (T : ℝ) ↦ S T = S 0 := by rfl

@[simp]
theorem hasPeriodP1_iff (S : ℝ → StateVector) (T : ℝ) :
    HasPeriodP1 S T ↔ S T = S 0 := by rfl

/-- Property `P2`: symmetric half-period endpoint matching `S(-T/2) = S(T/2)`. -/
def HasSymmetricEndpointP2 (S : ℝ → StateVector) (T : ℝ) : Prop := S (-T / 2) = S (T / 2)

/-- Unapplied unfolding equation for `HasSymmetricEndpointP2`. -/
theorem hasSymmetricEndpointP2_def :
    HasSymmetricEndpointP2 =
      fun (S : ℝ → StateVector) (T : ℝ) ↦ S (-T / 2) = S (T / 2) := by rfl

@[simp]
theorem hasSymmetricEndpointP2_iff (S : ℝ → StateVector) (T : ℝ) :
    HasSymmetricEndpointP2 S T ↔ S (-T / 2) = S (T / 2) := by rfl

/-- Any globally `T`-periodic curve `S` satisfies both `HasPeriodP1 S T` and
`HasSymmetricEndpointP2 S T`. -/
theorem periodic_imp_hasPeriodP1_and_P2 {S : ℝ → StateVector} {T : ℝ}
    (hper : Function.Periodic S T) : HasPeriodP1 S T ∧ HasSymmetricEndpointP2 S T := by
  refine ⟨by simpa [hasPeriodP1_iff] using hper 0, ?_⟩
  have h := hper (-T / 2)
  have harg : -T / 2 + T = T / 2 := by ring
  rw [hasSymmetricEndpointP2_iff, ← harg]
  exact h.symm

/-- Midpoint shooting mismatch `δS₀ = S(-T/2) - S(T/2)` over `[-T/2, T/2]`. -/
noncomputable def midpointMismatch (S : ℝ → StateVector) (T : ℝ) : StateVector :=
  S (-T / 2) - S (T / 2)

/-- Unapplied unfolding equation for `midpointMismatch`. -/
theorem midpointMismatch_def :
    midpointMismatch = fun (S : ℝ → StateVector) (T : ℝ) ↦ S (-T / 2) - S (T / 2) := by rfl

@[simp]
theorem midpointMismatch_apply (S : ℝ → StateVector) (T : ℝ) :
    midpointMismatch S T = S (-T / 2) - S (T / 2) := by rfl

/-- Scalar shooting error `F(S, T) = ‖δS₀‖ = ‖S(-T/2) - S(T/2)‖`. -/
noncomputable def errorFnF (S : ℝ → StateVector) (T : ℝ) : ℝ := ‖midpointMismatch S T‖

/-- Unapplied unfolding equation for `errorFnF`. -/
theorem errorFnF_def :
    errorFnF = fun (S : ℝ → StateVector) (T : ℝ) ↦ ‖midpointMismatch S T‖ := by rfl

/-- Norm form `errorFnF S T = ‖midpointMismatch S T‖` keeping `midpointMismatch` folded. -/
theorem errorFnF_eq_norm (S : ℝ → StateVector) (T : ℝ) :
    errorFnF S T = ‖midpointMismatch S T‖ := by rfl

@[simp]
theorem errorFnF_apply (S : ℝ → StateVector) (T : ℝ) :
    errorFnF S T = ‖S (-T / 2) - S (T / 2)‖ := by rfl

/-- Numerical refinement threshold criterion `|δS₀| < ε` (`errorFnF S T < ε`). -/
def MeetsErrorThreshold (S : ℝ → StateVector) (T ε : ℝ) : Prop := errorFnF S T < ε

/-- Unapplied unfolding equation for `MeetsErrorThreshold`. -/
theorem meetsErrorThreshold_def :
    MeetsErrorThreshold = fun (S : ℝ → StateVector) (T ε : ℝ) ↦ errorFnF S T < ε := by rfl

@[simp]
theorem meetsErrorThreshold_iff (S : ℝ → StateVector) (T ε : ℝ) :
    MeetsErrorThreshold S T ε ↔ errorFnF S T < ε := by rfl

/-- Under `MeetsErrorThreshold S T ε`, every position and velocity coordinate mismatch between
`S(-T/2)` and `S(T/2)` is strictly bounded by `ε`. -/
theorem abs_coord_sub_lt_of_meetsErrorThreshold {S : ℝ → StateVector} {T ε : ℝ}
    (hε : MeetsErrorThreshold S T ε) (i : Fin 3) :
    |(S (-T / 2)).1 i - (S (T / 2)).1 i| < ε ∧
      |(S (-T / 2)).2 i - (S (T / 2)).2 i| < ε := by
  rw [meetsErrorThreshold_iff, errorFnF_apply, Prod.norm_def] at hε
  have hle1 : |(S (-T / 2)).1 i - (S (T / 2)).1 i| ≤ ‖(S (-T / 2) - S (T / 2)).1‖ := by
    simpa only [Real.norm_eq_abs, Prod.fst_sub, PiLp.sub_apply] using
      PiLp.norm_apply_le ((S (-T / 2) - S (T / 2)).1) i
  have hle2 : |(S (-T / 2)).2 i - (S (T / 2)).2 i| ≤ ‖(S (-T / 2) - S (T / 2)).2‖ := by
    simpa only [Real.norm_eq_abs, Prod.snd_sub, PiLp.sub_apply] using
      PiLp.norm_apply_le ((S (-T / 2) - S (T / 2)).2) i
  exact ⟨lt_of_le_of_lt hle1 (lt_of_le_of_lt (le_max_left _ _) hε),
    lt_of_le_of_lt hle2 (lt_of_le_of_lt (le_max_right _ _) hε)⟩

/-- Second crossing error `G(S_half) = |X'(T_{1/2})|` evaluated when `Y(T_{1/2}) = 0`. -/
noncomputable def crossingErrorG (S_half : StateVector) : ℝ := |S_half.2 0|

/-- Unapplied unfolding equation for `crossingErrorG`. -/
theorem crossingErrorG_def : crossingErrorG = fun S_half : StateVector ↦ |S_half.2 0| := by rfl

@[simp]
theorem crossingErrorG_apply (S_half : StateVector) : crossingErrorG S_half = |S_half.2 0| := by
  rfl

/-- Exact midpoint mismatch formula for symmetric planar ERTBP trajectories: `4` of `6` components
of `δS₀ = S(-T/2) - S(T/2)` vanish identically by time-reversal symmetry, leaving
`δS₀ = ((0, -2 Y(T/2), 0), (-2 X'(T/2), 0, 0))`. -/
theorem midpointMismatch_symmetric_planar {e μ a T : ℝ} (ha : 0 < a)
    (hcos : ∀ f ∈ Ioo (-a) a, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f ∈ Ioo (-a) a, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f)
    (hIC : IsSymmetricPlanarIC (S 0)) (hT : T / 2 ∈ Ioo (-a) a) :
    midpointMismatch S T =
      (!₂[0, -2 * (S (T / 2)).1 1, 0], !₂[-2 * (S (T / 2)).2 0, 0, 0]) := by
  obtain ⟨hpar, hz1, hz2⟩ := symmetric_planar_orbit_parity ha hcos hS hIC (T / 2) hT
  have hneg : -T / 2 = -(T / 2) := by ring
  rw [midpointMismatch_apply, hneg, hpar, Prod.ext_iff, v3_ext_iff, v3_ext_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hz1, hz2]
  exact ⟨⟨by ring, by ring, by ring⟩, by ring, by ring, by ring⟩

private lemma norm_single_v3_zero (c : ℝ) : ‖(!₂[c, 0, 0] : V3)‖ = |c| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).1 ?_
  rw [v3_norm_sq, sq_abs]; simp

private lemma norm_single_v3_one (c : ℝ) : ‖(!₂[0, c, 0] : V3)‖ = |c| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).1 ?_
  rw [v3_norm_sq, sq_abs]; simp

/-- Along a symmetric planar ERTBP trajectory, when `T / 2` is chosen at a `Y = 0` crossing,
`errorFnF S T = 2 * crossingErrorG (S (T / 2))`. -/
theorem errorFnF_eq_two_mul_crossingErrorG_of_y_zero {e μ a T : ℝ} (ha : 0 < a)
    (hcos : ∀ f ∈ Ioo (-a) a, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f ∈ Ioo (-a) a, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f)
    (hIC : IsSymmetricPlanarIC (S 0)) (hT : T / 2 ∈ Ioo (-a) a) (hy : (S (T / 2)).1 1 = 0) :
    errorFnF S T = 2 * crossingErrorG (S (T / 2)) := by
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [errorFnF_eq_norm, midpointMismatch_symmetric_planar ha hcos hS hIC hT, hy, mul_zero,
    Prod.norm_def, norm_single_v3_one, norm_single_v3_zero, abs_zero, abs_mul, h2,
    crossingErrorG_apply]
  exact max_eq_right (by positivity)

/-- Along a symmetric planar ERTBP trajectory, `errorFnF S T = 0` holds iff both the half-period
crossing condition `Y(T/2) = 0` and `crossingErrorG (S (T / 2)) = 0` vanish together. -/
theorem errorFnF_eq_zero_iff_crossing {e μ a T : ℝ} (ha : 0 < a)
    (hcos : ∀ f ∈ Ioo (-a) a, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f ∈ Ioo (-a) a, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f)
    (hIC : IsSymmetricPlanarIC (S 0)) (hT : T / 2 ∈ Ioo (-a) a) :
    errorFnF S T = 0 ↔ (S (T / 2)).1 1 = 0 ∧ crossingErrorG (S (T / 2)) = 0 := by
  rw [errorFnF_eq_norm, norm_eq_zero, midpointMismatch_symmetric_planar ha hcos hS hIC hT,
    Prod.mk_eq_zero, v3_ext_iff, v3_ext_iff, crossingErrorG_apply, abs_eq_zero]
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, true_and, and_true]
  exact ⟨fun ⟨hy, hvx⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hy, hvx⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Epoch-independence of `2π m`-periodicity: for any global collisionless ERTBP trajectory and any
reference epoch `f₀ : ℝ`, `S(f₀ + 2π m) = S(f₀)` holds iff `Function.Periodic S (2π m)`. -/
theorem periodic_iff_eq_at_two_pi_mul_int {e μ : ℝ} (m : ℤ) (f₀ : ℝ)
    (hcos : ∀ f : ℝ, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    S (f₀ + 2 * Real.pi * (m : ℝ)) = S f₀ ↔ Function.Periodic S (2 * Real.pi * (m : ℝ)) := by
  set T : ℝ := 2 * Real.pi * (m : ℝ)
  refine ⟨fun hinit f ↦ ?_, fun hper ↦ hper f₀⟩
  have hS_shift : ∀ s ∈ (univ : Set ℝ), stateToPhase (S (s + T)) ∈ collisionlessManifold μ ∧
      HasDerivAt (fun u ↦ S (u + T)) (ertbpStateVectorField e μ s (S (s + T))) s := fun s _ ↦
    ⟨(hS (s + T)).1,
      hasDerivAt_shift_two_pi_mul_ertbpState (I := univ) m (fun u _ ↦ (hS u).2) (mem_univ _)⟩
  exact ertbpStateVectorField_solution_unique isOpen_univ isPreconnected_univ
    (fun s _ ↦ hcos s) hS_shift (fun s _ ↦ hS s) (mem_univ f₀) hinit f (mem_univ f)

/-- For any global collisionless ERTBP trajectory (`1 + e cos f ≠ 0` on `ℝ`) and period
`T = 2π m` (`m : ℤ`), `HasSymmetricEndpointP2 S T` is equivalent to `Function.Periodic S T`. -/
theorem hasSymmetricEndpointP2_iff_periodic {e μ : ℝ} (m : ℤ)
    (hcos : ∀ f : ℝ, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    HasSymmetricEndpointP2 S (2 * Real.pi * (m : ℝ)) ↔
      Function.Periodic S (2 * Real.pi * (m : ℝ)) := by
  set T : ℝ := 2 * Real.pi * (m : ℝ)
  have harg : -T / 2 + T = T / 2 := by ring
  rw [hasSymmetricEndpointP2_iff, eq_comm, ← harg]
  exact periodic_iff_eq_at_two_pi_mul_int m (-T / 2) hcos hS

/-- For any global collisionless ERTBP trajectory and period `T = 2π m` (`m : ℤ`), endpoint
periodicity `HasPeriodP1 S T` (`S(T) = S(0)`) is equivalent to `Function.Periodic S T`. -/
theorem hasPeriodP1_iff_periodic {e μ : ℝ} (m : ℤ)
    (hcos : ∀ f : ℝ, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    HasPeriodP1 S (2 * Real.pi * (m : ℝ)) ↔ Function.Periodic S (2 * Real.pi * (m : ℝ)) := by
  have h := periodic_iff_eq_at_two_pi_mul_int m 0 hcos hS
  rwa [zero_add, ← hasPeriodP1_iff] at h

/-- Global equivalence `P2 ↔ P1` (`S(-T/2) = S(T/2) ↔ S(T) = S(0)`) for any global collisionless
ERTBP trajectory at synodic resonant period `T = 2π m` (`m : ℤ`). -/
theorem hasSymmetricEndpointP2_iff_hasPeriodP1 {e μ : ℝ} (m : ℤ)
    (hcos : ∀ f : ℝ, 1 + e * Real.cos f ≠ 0) {S : ℝ → StateVector}
    (hS : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    HasSymmetricEndpointP2 S (2 * Real.pi * (m : ℝ)) ↔
      HasPeriodP1 S (2 * Real.pi * (m : ℝ)) :=
  (hasSymmetricEndpointP2_iff_periodic m hcos hS).trans
    (hasPeriodP1_iff_periodic m hcos hS).symm

/-- Perpendicular half-period crossing criterion for global periodicity of symmetric planar ERTBP
orbits: for `|e| < 1`, `IsSymmetricPlanarIC (S 0)`, and `T = 2π m` (`m : ℤ`), `S` is globally
`T`-periodic iff `Y(π m) = 0` and `crossingErrorG (S (π m)) = 0`. -/
theorem periodic_iff_halfPeriod_crossing {e μ : ℝ} (he : |e| < 1) (m : ℤ)
    {S : ℝ → StateVector}
    (hS : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField e μ f (S f)) f)
    (hIC : IsSymmetricPlanarIC (S 0)) :
    Function.Periodic S (2 * Real.pi * (m : ℝ)) ↔
      (S (Real.pi * (m : ℝ))).1 1 = 0 ∧ crossingErrorG (S (Real.pi * (m : ℝ))) = 0 := by
  set T : ℝ := 2 * Real.pi * (m : ℝ)
  have hThalf : T / 2 = Real.pi * (m : ℝ) := by dsimp [T]; ring
  rw [← hasSymmetricEndpointP2_iff_periodic m (one_add_ecc_mul_cos_ne_zero he) hS,
    hasSymmetricEndpointP2_iff, ← sub_eq_zero, ← midpointMismatch_apply, ← norm_eq_zero,
    ← errorFnF_eq_norm]
  let a : ℝ := |T / 2| + 1
  have ha : 0 < a := by positivity
  have hT_mem : T / 2 ∈ Ioo (-a) a :=
    ⟨by dsimp [a]; linarith [neg_abs_le (T / 2)], by dsimp [a]; linarith [le_abs_self (T / 2)]⟩
  rw [errorFnF_eq_zero_iff_crossing ha (fun f _ ↦ one_add_ecc_mul_cos_ne_zero he f)
    (fun f _ ↦ hS f) hIC hT_mem, hThalf]

/-! ### Instantaneous Jacobi function `C_J` and scalar initial-condition reduction -/

/-- Instantaneous 3D rotating-pulsating Jacobi function
`C_J(f, S) = 2 Ω(q, f) - Z² - ‖q'‖² = -2 H(f, stateToPhase S)`. -/
noncomputable def jacobiFunction (e μ f : ℝ) (S : StateVector) : ℝ :=
  2 * ertbpPotential e μ S.1 f - S.1 2 ^ 2 - ‖S.2‖ ^ 2

/-- Unapplied unfolding equation for `jacobiFunction`. -/
theorem jacobiFunction_def :
    jacobiFunction = fun e μ f (S : StateVector) ↦
      2 * ertbpPotential e μ S.1 f - S.1 2 ^ 2 - ‖S.2‖ ^ 2 := by rfl

@[simp]
theorem jacobiFunction_apply (e μ f : ℝ) (S : StateVector) :
    jacobiFunction e μ f S = 2 * ertbpPotential e μ S.1 f - S.1 2 ^ 2 - ‖S.2‖ ^ 2 := by rfl

/-- Exact identity `C_J(f, phaseToState z) = -2 H(f, z)` relating the Jacobi function on state
vectors to the non-autonomous ERTBP Hamiltonian on phase space. -/
theorem jacobiFunction_phaseToState (e μ f : ℝ) (z : PhaseSpace3) :
    jacobiFunction e μ f (phaseToState z) = -2 * ertbpHamiltonian e μ f z := by
  rcases z with ⟨q, p⟩
  have hH : ertbpHamiltonian e μ f (q, p) =
      ‖p‖ ^ 2 / 2 + q 1 * p 0 - q 0 * p 1 + ‖q‖ ^ 2 / 2 - ertbpPotential e μ q f := by
    rw [ertbpHamiltonian_def]
  rw [jacobiFunction_apply, phaseToState_apply, hH, v3_norm_sq, v3_norm_sq, v3_norm_sq]
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- State-space Hamiltonian identity `-2 H(f, stateToPhase S) = C_J(f, S)`. -/
theorem jacobiFunction_stateToPhase (e μ f : ℝ) (S : StateVector) :
    -2 * ertbpHamiltonian e μ f (stateToPhase S) = jacobiFunction e μ f S := by
  rw [← jacobiFunction_phaseToState e μ f (stateToPhase S), phaseToState_stateToPhase]

/-- On planar configurations (`Z = 0`), `jacobiFunction` simplifies to `2 Ω(q, f) - ‖q'‖²`. -/
theorem jacobiFunction_of_planar {e μ f : ℝ} {S : StateVector} (hZ : S.1 2 = 0) :
    jacobiFunction e μ f S = 2 * ertbpPotential e μ S.1 f - ‖S.2‖ ^ 2 := by simp [hZ]

/-- Strict positivity of `effectivePotentialW μ q` for `μ ∈ [0, 1]` and collisionless `q`. -/
theorem effectivePotentialW_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {q : V3}
    (hq₁ : distPrimary₁ μ q ≠ 0) (hq₂ : distPrimary₂ μ q ≠ 0) :
    0 < effectivePotentialW μ q := by
  rw [effectivePotentialW_def]
  have hd₁ : 0 < distPrimary₁ μ q := lt_of_le_of_ne (distPrimary₁_nonneg μ q) hq₁.symm
  have hd₂ : 0 < distPrimary₂ μ q := lt_of_le_of_ne (distPrimary₂_nonneg μ q) hq₂.symm
  have hq_nn : 0 ≤ ‖q‖ ^ 2 / 2 := by positivity
  have hc_nn : 0 ≤ μ * (1 - μ) / 2 := div_nonneg (mul_nonneg hμ0 (sub_nonneg.2 hμ1)) (by norm_num)
  by_cases hhalf : μ ≤ 1 / 2
  · linarith [div_pos (by linarith : 0 < 1 - μ) hd₁, div_nonneg hμ0 hd₂.le]
  · push Not at hhalf
    linarith [div_nonneg (sub_nonneg.2 hμ1) hd₁.le, div_pos (by linarith : 0 < μ) hd₂]

/-- Explicit true-anomaly derivative of the instantaneous Jacobi function along any collisionless
3D ERTBP trajectory: `d/df C_J(f, S(f)) = (2 e sin f / (1 + e cos f)²) W(q(f))`. -/
theorem hasDerivAt_jacobiFunction {e μ f : ℝ} {S : ℝ → StateVector}
    (hc : 1 + e * Real.cos f ≠ 0) (hcol : stateToPhase (S f) ∈ collisionlessManifold μ)
    (hS : HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    HasDerivAt (fun s ↦ jacobiFunction e μ s (S s))
      ((2 * e * Real.sin f / (1 + e * Real.cos f) ^ 2) * effectivePotentialW μ (S f).1) f := by
  have hz : HasDerivAt (fun s ↦ stateToPhase (S s))
      ((TauCeti.stdSymplecticForm (V := V3)).hamiltonianVectorField
        (ertbpHamiltonian e μ f) (stateToPhase (S f))) f := by
    rw [stdSymplecticForm_hamiltonianVectorField_ertbp hcol]
    exact hasDerivAt_ertbpStateVectorField_iff.1 hS
  have hlift := (hasDerivAt_lift_ertbpExtendedHamiltonian (e := e) (μ := μ)
    (z := fun u ↦ stateToPhase (S u)) (I := {f})
    (fun s hs ↦ by rwa [mem_singleton_iff.1 hs])
    (fun s hs ↦ by rwa [mem_singleton_iff.1 hs])
    (fun s hs ↦ by rwa [mem_singleton_iff.1 hs]) f (mem_singleton f)).1
  rw [hamiltonianVectorField_ertbpExtendedHamiltonian hc hcol] at hlift
  let projF : (PhaseSpace3 × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PhaseSpace3 (ℝ × ℝ))
  have hF := projF.hasFDerivAt.comp_hasDerivAt f hlift
  refine ((hF.const_mul 2).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [← jacobiFunction_stateToPhase]
    dsimp only [projF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Function.comp_def]
    ring
  · dsimp only [projF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    rw [stateToPhase_apply]
    ring

/-- In the circular problem (`e = 0`), `jacobiFunction` is strictly conserved along every
collisionless 3D trajectory on any open preconnected interval `I`. -/
theorem jacobiFunction_const_of_ecc_zero {μ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {S : ℝ → StateVector}
    (hS : ∀ f ∈ I, stateToPhase (S f) ∈ collisionlessManifold μ ∧
      HasDerivAt S (ertbpStateVectorField 0 μ f (S f)) f)
    {f₀ f : ℝ} (hf₀ : f₀ ∈ I) (hf : f ∈ I) :
    jacobiFunction 0 μ f (S f) = jacobiFunction 0 μ f₀ (S f₀) := by
  have hderiv : ∀ s ∈ I, HasDerivAt (fun u ↦ jacobiFunction 0 μ u (S u)) 0 s := fun s hs ↦ by
    simpa using hasDerivAt_jacobiFunction (by norm_num : 1 + (0 : ℝ) * Real.cos s ≠ 0)
      (hS s hs).1 (hS s hs).2
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) hf hf₀

/-- In the elliptic case (`e ≠ 0`), for `μ ∈ [0, 1]`, the instantaneous Jacobi function has
strictly nonzero true-anomaly derivative at every collisionless state where `sin f ≠ 0`. -/
theorem jacobiFunction_deriv_ne_zero {e μ f : ℝ} (he : e ≠ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hc : 1 + e * Real.cos f ≠ 0) (hsin : Real.sin f ≠ 0)
    {S : ℝ → StateVector} (hcol : stateToPhase (S f) ∈ collisionlessManifold μ)
    (hS : HasDerivAt S (ertbpStateVectorField e μ f (S f)) f) :
    deriv (fun s ↦ jacobiFunction e μ s (S s)) f ≠ 0 := by
  rw [(hasDerivAt_jacobiFunction hc hcol hS).deriv]
  obtain ⟨hq₁, hq₂⟩ : distPrimary₁ μ (S f).1 ≠ 0 ∧ distPrimary₂ μ (S f).1 ≠ 0 := by
    rwa [collisionlessManifold_def, mem_ofPred_eq] at hcol
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero he) hsin) (pow_ne_zero 2 hc))
    (effectivePotentialW_pos hμ0 hμ1 hq₁ hq₂).ne'

/-- Initial-epoch relation between `(X₀, Y₀')` and `C_J(0)` for `S₀ = symmetricPlanarIC X₀ Y₀'`:
`Y₀'² = 2 Ω((X₀, 0, 0), 0) - C_J(0, S₀)`. -/
theorem jacobiFunction_symmetricPlanarIC (e μ X₀ Y₀' : ℝ) :
    Y₀' ^ 2 =
      2 * ertbpPotential e μ !₂[X₀, 0, 0] 0 -
        jacobiFunction e μ 0 (symmetricPlanarIC X₀ Y₀') := by
  rw [jacobiFunction_apply, symmetricPlanarIC_apply, v3_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- One-parameter initial condition `x ↦ (x, 0, 0, 0, √(2 Ω((x, 0, 0), 0) - C_J), 0)` reducing
symmetric planar refinement at prescribed initial Jacobi value `C_J` to scalar `x = X₀`. -/
noncomputable def jacobiReducedIC (e μ C_J x : ℝ) : StateVector :=
  symmetricPlanarIC x (Real.sqrt (2 * ertbpPotential e μ !₂[x, 0, 0] 0 - C_J))

/-- Unapplied unfolding equation for `jacobiReducedIC`. -/
theorem jacobiReducedIC_def :
    jacobiReducedIC = fun e μ C_J x ↦
      symmetricPlanarIC x (Real.sqrt (2 * ertbpPotential e μ !₂[x, 0, 0] 0 - C_J)) := by rfl

@[simp]
theorem jacobiReducedIC_apply (e μ C_J x : ℝ) :
    jacobiReducedIC e μ C_J x =
      symmetricPlanarIC x (Real.sqrt (2 * ertbpPotential e μ !₂[x, 0, 0] 0 - C_J)) := by rfl

/-- Unconditional Jacobi evaluation for `jacobiReducedIC`: for any `(e, μ, C_J, x)`, the initial
Jacobi value of `jacobiReducedIC e μ C_J x` equals `min C_J (2 Ω((x, 0, 0), 0))`, and hence equals
`C_J` throughout the Hill velocity-realizability region `C_J ≤ 2 Ω((x, 0, 0), 0)`. -/
theorem jacobiFunction_jacobiReducedIC (e μ C_J x : ℝ) :
    IsSymmetricPlanarIC (jacobiReducedIC e μ C_J x) ∧
      jacobiFunction e μ 0 (jacobiReducedIC e μ C_J x) =
        min C_J (2 * ertbpPotential e μ !₂[x, 0, 0] 0) := by
  refine ⟨isSymmetricPlanarIC_symmetricPlanarIC _ _, ?_⟩
  have hrel := jacobiFunction_symmetricPlanarIC e μ x
    (Real.sqrt (2 * ertbpPotential e μ !₂[x, 0, 0] 0 - C_J))
  rw [← jacobiReducedIC_apply] at hrel
  by_cases hHill : C_J ≤ 2 * ertbpPotential e μ !₂[x, 0, 0] 0
  · rw [Real.sq_sqrt (sub_nonneg.2 hHill)] at hrel
    rw [min_eq_left hHill]
    linarith
  · push Not at hHill
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), sq] at hrel
    rw [min_eq_right hHill.le]
    linarith

/-- Fixing `C_J = jacobiFunction e μ 0 S₀` from a reference initial state `S₀` preserves `S₀`'s
initial Jacobi value at every `x` in the Hill region `C_J(0, S₀) ≤ 2 Ω((x, 0, 0), 0)`. -/
theorem jacobiFunction_jacobiReducedIC_of_le {e μ x : ℝ} {S₀ : StateVector}
    (hHill : jacobiFunction e μ 0 S₀ ≤ 2 * ertbpPotential e μ !₂[x, 0, 0] 0) :
    jacobiFunction e μ 0 (jacobiReducedIC e μ (jacobiFunction e μ 0 S₀) x) =
      jacobiFunction e μ 0 S₀ := by
  rw [(jacobiFunction_jacobiReducedIC e μ (jacobiFunction e μ 0 S₀) x).2, min_eq_left hHill]

/-- At equal primary mass ratio `μ = 1 / 2`, the midpoint `S ≡ 0` is a global collisionless
symmetric planar ERTBP trajectory for every `|e| < 1`, satisfying `Function.Periodic`,
`HasPeriodP1`, `HasSymmetricEndpointP2`, `errorFnF = 0`, and `crossingErrorG = 0` at `T = 2π m`. -/
theorem equalMassBarycenter_global_periodic_witness {e : ℝ} (he : |e| < 1) (m : ℤ) :
    let S : ℝ → StateVector := fun _ ↦ symmetricPlanarIC 0 0
    (∀ f : ℝ, 1 + e * Real.cos f ≠ 0) ∧
      IsSymmetricPlanarIC (S 0) ∧
      (∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold (1 / 2) ∧
        HasDerivAt S (ertbpStateVectorField e (1 / 2) f (S f)) f) ∧
      Function.Periodic S (2 * Real.pi * (m : ℝ)) ∧
      HasPeriodP1 S (2 * Real.pi * (m : ℝ)) ∧
      HasSymmetricEndpointP2 S (2 * Real.pi * (m : ℝ)) ∧
      errorFnF S (2 * Real.pi * (m : ℝ)) = 0 ∧
      crossingErrorG (S (Real.pi * (m : ℝ))) = 0 := by
  intro S
  have hd1 : dist (!₂[0, 0, 0] : V3) !₂[(1 / 2 : ℝ), 0, 0] = 1 / 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [← distPrimary₁_apply, distPrimary₁_sq]; norm_num
  have hd2 : dist (!₂[0, 0, 0] : V3) !₂[-1 + (1 / 2 : ℝ), 0, 0] = 1 / 2 := by
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [← distPrimary₂_apply, distPrimary₂_sq]; norm_num
  have hgrad0 : effectivePotentialGrad (1 / 2) !₂[0, 0, 0] = 0 := by
    rw [effectivePotentialGrad_apply, hd1, hd2, v3_ext_iff]
    simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hcol : ∀ f : ℝ, stateToPhase (S f) ∈ collisionlessManifold (1 / 2) := fun f ↦ by
    rw [stateToPhase_mem_collisionlessManifold_iff]
    simp only [S, symmetricPlanarIC_apply, hd1, hd2]
    norm_num
  have hode : ∀ f : ℝ, HasDerivAt S (ertbpStateVectorField e (1 / 2) f (S f)) f := fun f ↦ by
    have hvf : ertbpStateVectorField e (1 / 2) f (S f) = 0 := by
      rw [ertbpStateVectorField_apply, ertbpPotentialGrad_def]
      simp only [S, symmetricPlanarIC_apply, hgrad0, smul_zero]
      ext i <;> fin_cases i <;> simp
    rw [hvf]; exact hasDerivAt_const f (symmetricPlanarIC 0 0)
  refine ⟨one_add_ecc_mul_cos_ne_zero he, isSymmetricPlanarIC_symmetricPlanarIC 0 0,
    fun f ↦ ⟨hcol f, hode f⟩, fun _ ↦ rfl, by simp [S], by simp [S], by simp [S], by simp [S]⟩

end Papers.arxiv_2510_21937
