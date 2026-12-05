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

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.ExtendedPhaseSpace
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Rotating-Pulsating Frame and Extended Phase Space (ERTBP)

This module formalizes the rotating-pulsating barycentric formulation and extended phase space of
the elliptic restricted three-body problem (ERTBP) from Celletti, Lhotka, and Pucacco,
*The dynamics around the collinear points of the elliptic three-body problem: a normal form
approach* (`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `keplerAngularMomentumSq`, `orbitalRadius`, `hasDerivAt_comp_trueAnomaly`: Keplerian angular
  momentum `h² = a (1 - e²)`, orbital radius `r(f) = h² / (1 + e cos f)`, and chain-rule conversion
  from physical time `t` to true anomaly `f`.
- `primaryPos₁`, `primaryPos₂`, `distPrimary₁`, `distPrimary₂`, `collisionlessManifold`:
  barycentric primary positions `(μ, 0, 0)` and `(-1 + μ, 0, 0)`, primary distances
  (`distPrimary₁_def`, `distPrimary₂_def`), and open collisionless phase space `P_c ⊂ ℝ³ × ℝ³`.
- `effectivePotentialW`, `ertbpPotential`, `ertbpHamiltonian`, `ertbpHamiltonianVectorField`,
  `SolvesErtbpODE`, `hasDerivAt_ertbpHamiltonian_iff_ode`: effective potential `W`,
  rotating-pulsating potential `Ω`, 3-DOF non-autonomous Hamiltonian `H`, explicit
  `TauCeti.stdSymplecticForm` Hamiltonian vector field, and equivalence with the second-order
  equations of motion.
- `ertbpExtendedHamiltonian`, `hamiltonianVectorField_ertbpExtendedHamiltonian`,
  `hasDerivAt_lift_ertbpExtendedHamiltonian`,
  `ertbpExtendedHamiltonian_eq_const_of_hasDerivWithinAt`: autonomous extended-phase-space null
  Hamiltonian `ℋ = H + F` via `TauCeti.extendedHamiltonian` on `TauCeti.SymplecticForm.extended`
  and conservation along integral curves.

## Source correspondence

- `\label{sec:rotpuls}`, `\label{Hin}`
  (`E_HALO_v15_C.tex`, lines 216–287): Keplerian orbital radius, true-anomaly derivative rescaling,
  rotating-pulsating equations of motion, potential `Ω`, and collisionless Hamiltonian `H`.
- `\label{sec:null}`, `\label{ham2}` (`E_HALO_v15_C.tex`, lines 372–410): extended phase space with
  conjugate dummy action `F`, equations `f' = 1` and `F' = (e sin f / (1 + e cos f)²) W`, and null
  conservation `ℋ = H + F ≡ 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21937

open scoped InnerProductSpace
open Set

/-- Three-dimensional Euclidean configuration space `ℝ³` with coordinates `(X, Y, Z)`. -/
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Six-dimensional phase space `ℝ³ × ℝ³` of positions `q = (X, Y, Z)` and momenta
`p = (p_X, p_Y, p_Z)`. -/
abbrev PhaseSpace3 : Type := V3 × V3

/-! ### Coordinate helpers on `EuclideanSpace ℝ (Fin 3)` -/

/-- Squared Euclidean norm on `V3` expanded in the three Cartesian coordinates. -/
theorem v3_norm_sq (q : V3) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Real Euclidean inner product on `V3` expanded in the three Cartesian coordinates. -/
theorem v3_inner (a b : V3) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Two vectors in `V3` are equal if and only if their three coordinates agree. -/
theorem v3_ext_iff (a b : V3) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption

/-- Componentwise characterization of `HasDerivAt` for curves in `V3`. -/
theorem hasDerivAt_v3_iff {q : ℝ → V3} {v : V3} {f : ℝ} :
    HasDerivAt q v f ↔
      HasDerivAt (fun s ↦ q s 0) (v 0) f ∧
        HasDerivAt (fun s ↦ q s 1) (v 1) f ∧
        HasDerivAt (fun s ↦ q s 2) (v 2) f := by
  let iso := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  constructor
  · intro h
    have h' := iso.hasFDerivAt.comp_hasDerivAt f h
    rw [hasDerivAt_pi] at h'
    exact ⟨h' 0, h' 1, h' 2⟩
  · rintro ⟨h0, h1, h2⟩
    have h' : HasDerivAt (iso ∘ q) (iso v) f :=
      hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
    exact (iso.symm.hasFDerivAt.comp_hasDerivAt f h').congr_of_eventuallyEq
      (.of_forall fun s ↦ iso.symm_apply_apply (q s)) |>.congr_deriv (iso.symm_apply_apply v)

/-- Evaluation of `deriv q f` on coordinate `i` equals the derivative of the `i`-th coordinate
function when `q` is differentiable at `f`. -/
theorem deriv_v3_apply {q : ℝ → V3} {f : ℝ} (hq : DifferentiableAt ℝ q f) (i : Fin 3) :
    deriv q f i = deriv (fun s ↦ q s i) f := by
  have hi : HasDerivAt (fun s ↦ q s i) (deriv q f i) f := by
    have h' := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).hasFDerivAt.comp_hasDerivAt
      f hq.hasDerivAt
    rw [hasDerivAt_pi] at h'
    exact h' i
  exact hi.deriv.symm

/-! ### Keplerian orbital radius and true-anomaly derivative conversion -/

/-- Squared Keplerian angular momentum `h² = a (1 - e²)` for semimajor axis `a` and eccentricity
`e`. -/
def keplerAngularMomentumSq (a e : ℝ) : ℝ :=
  a * (1 - e ^ 2)

/-- Unapplied unfolding equation for `keplerAngularMomentumSq`. -/
theorem keplerAngularMomentumSq_def :
    keplerAngularMomentumSq = fun a e ↦ a * (1 - e ^ 2) := by
  rfl

@[simp]
theorem keplerAngularMomentumSq_apply (a e : ℝ) :
    keplerAngularMomentumSq a e = a * (1 - e ^ 2) := by
  rfl

/-- Keplerian orbital radius `r(f) = h² / (1 + e cos f)` as a function of angular momentum `h`,
eccentricity `e`, and true anomaly `f`. -/
noncomputable def orbitalRadius (h e f : ℝ) : ℝ :=
  h ^ 2 / (1 + e * Real.cos f)

/-- Unapplied unfolding equation for `orbitalRadius`. -/
theorem orbitalRadius_def :
    orbitalRadius = fun h e f ↦ h ^ 2 / (1 + e * Real.cos f) := by
  rfl

@[simp]
theorem orbitalRadius_apply (h e f : ℝ) :
    orbitalRadius h e f = h ^ 2 / (1 + e * Real.cos f) := by
  rfl

/-- The Keplerian orbital radius is nonzero whenever `h ≠ 0` and `1 + e cos f ≠ 0`. -/
theorem orbitalRadius_ne_zero {h e f : ℝ} (hh : h ≠ 0) (hc : 1 + e * Real.cos f ≠ 0) :
    orbitalRadius h e f ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 hh) hc

/-- The Keplerian orbital radius is strictly positive when `h ≠ 0` and `1 + e cos f > 0`. -/
theorem orbitalRadius_pos {h e f : ℝ} (hh : h ≠ 0) (hc : 0 < 1 + e * Real.cos f) :
    0 < orbitalRadius h e f :=
  div_pos (sq_pos_of_ne_zero hh) hc

/-- Evenness `r(-f) = r(f)` of the Keplerian orbital radius in the true anomaly. -/
theorem orbitalRadius_neg (h e f : ℝ) :
    orbitalRadius h e (-f) = orbitalRadius h e f := by
  simp [Real.cos_neg]

/-- Periodicity `r(f + 2kπ) = r(f)` of the Keplerian orbital radius under `2π`-integer shifts. -/
theorem orbitalRadius_add_two_pi_mul_int (h e f : ℝ) (k : ℤ) :
    orbitalRadius h e (f + 2 * k * Real.pi) = orbitalRadius h e f := by
  have hcos : Real.cos (f + 2 * k * Real.pi) = Real.cos f := by
    simpa only [mul_assoc, mul_comm (k : ℝ)] using Real.cos_add_int_mul_two_pi f k
  simp [hcos]

/-- Algebraic identity `h / r(f)² = (1 + e cos f)² / h³` relating angular speed `df / dt` to the
true anomaly. -/
theorem div_orbitalRadius_sq {h e f : ℝ} (hh : h ≠ 0) (hc : 1 + e * Real.cos f ≠ 0) :
    h / orbitalRadius h e f ^ 2 = (1 + e * Real.cos f) ^ 2 / h ^ 3 := by
  rw [orbitalRadius_apply]
  field_simp

/-- Chain-rule rescaling `d/dt (g(f(t))) = ((1 + e cos f)² / h³) • g'(f(t))` when changing
independent variable from physical time `t` to true anomaly `f`. -/
theorem hasDerivAt_comp_trueAnomaly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {f : ℝ → ℝ} {h e t : ℝ}
    (hh : h ≠ 0) (hc : 1 + e * Real.cos (f t) ≠ 0)
    (hf : HasDerivAt f (h / orbitalRadius h e (f t) ^ 2) t)
    (hg : HasDerivAt g g' (f t)) :
    HasDerivAt (fun s ↦ g (f s)) (((1 + e * Real.cos (f t)) ^ 2 / h ^ 3) • g') t := by
  rw [div_orbitalRadius_sq hh hc] at hf
  exact hg.scomp t hf

/-! ### Rotating-pulsating frame, potential, and Hamiltonian -/

/-- Position `(μ, 0, 0)` of the larger primary `P₁` in the rotating-pulsating barycentric frame. -/
noncomputable def primaryPos₁ (μ : ℝ) : V3 :=
  !₂[μ, 0, 0]

/-- Unapplied unfolding equation for `primaryPos₁`. -/
theorem primaryPos₁_def : primaryPos₁ = fun μ : ℝ ↦ (!₂[μ, 0, 0] : V3) := by
  rfl

@[simp]
theorem primaryPos₁_apply (μ : ℝ) : primaryPos₁ μ = !₂[μ, 0, 0] := by
  rfl

/-- Position `(-1 + μ, 0, 0)` of the smaller primary `P₂` in the rotating-pulsating frame. -/
noncomputable def primaryPos₂ (μ : ℝ) : V3 :=
  !₂[-1 + μ, 0, 0]

/-- Unapplied unfolding equation for `primaryPos₂`. -/
theorem primaryPos₂_def : primaryPos₂ = fun μ : ℝ ↦ (!₂[-1 + μ, 0, 0] : V3) := by
  rfl

@[simp]
theorem primaryPos₂_apply (μ : ℝ) : primaryPos₂ μ = !₂[-1 + μ, 0, 0] := by
  rfl

/-- Distance `r₁(q) = ‖q - (μ, 0, 0)‖` from the satellite `q` to the larger primary `P₁`. -/
noncomputable def distPrimary₁ (μ : ℝ) (q : V3) : ℝ :=
  dist q (primaryPos₁ μ)

/-- Unapplied unfolding equation for `distPrimary₁`. -/
theorem distPrimary₁_def : distPrimary₁ = fun μ q ↦ dist q (primaryPos₁ μ) := by
  rfl

@[simp]
theorem distPrimary₁_apply (μ : ℝ) (q : V3) :
    distPrimary₁ μ q = dist q !₂[μ, 0, 0] := by
  rfl

/-- Distance `r₂(q) = ‖q - (-1 + μ, 0, 0)‖` from the satellite `q` to the smaller primary
`P₂`. -/
noncomputable def distPrimary₂ (μ : ℝ) (q : V3) : ℝ :=
  dist q (primaryPos₂ μ)

/-- Unapplied unfolding equation for `distPrimary₂`. -/
theorem distPrimary₂_def : distPrimary₂ = fun μ q ↦ dist q (primaryPos₂ μ) := by
  rfl

@[simp]
theorem distPrimary₂_apply (μ : ℝ) (q : V3) :
    distPrimary₂ μ q = dist q !₂[-1 + μ, 0, 0] := by
  rfl

/-- Squared distance `r₁² = (X - μ)² + Y² + Z²` to the larger primary `P₁`. -/
theorem distPrimary₁_sq (μ : ℝ) (q : V3) :
    distPrimary₁ μ q ^ 2 = (q 0 - μ) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [distPrimary₁_apply, dist_eq_norm, v3_norm_sq]
  simp

/-- Squared distance `r₂² = (X + 1 - μ)² + Y² + Z²` to the smaller primary `P₂`. -/
theorem distPrimary₂_sq (μ : ℝ) (q : V3) :
    distPrimary₂ μ q ^ 2 = (q 0 + 1 - μ) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [distPrimary₂_apply, dist_eq_norm, v3_norm_sq]
  simp
  ring

/-- The distance `r₁(q)` is nonzero if and only if `q` does not coincide with `P₁`. -/
theorem distPrimary₁_ne_zero_iff (μ : ℝ) (q : V3) :
    distPrimary₁ μ q ≠ 0 ↔ q ≠ primaryPos₁ μ := by
  rw [distPrimary₁_apply, primaryPos₁_apply, ne_eq, dist_eq_zero]

/-- The distance `r₂(q)` is nonzero if and only if `q` does not coincide with `P₂`. -/
theorem distPrimary₂_ne_zero_iff (μ : ℝ) (q : V3) :
    distPrimary₂ μ q ≠ 0 ↔ q ≠ primaryPos₂ μ := by
  rw [distPrimary₂_apply, primaryPos₂_apply, ne_eq, dist_eq_zero]

/-- The collisionless manifold `P_c = {(q, p) ∈ ℝ³ × ℝ³ : r₁(q) ≠ 0 ∧ r₂(q) ≠ 0}`. -/
def collisionlessManifold (μ : ℝ) : Set PhaseSpace3 :=
  {z | distPrimary₁ μ z.1 ≠ 0 ∧ distPrimary₂ μ z.1 ≠ 0}

/-- Unapplied unfolding equation for `collisionlessManifold`. -/
theorem collisionlessManifold_def :
    collisionlessManifold =
      fun μ ↦ {z : PhaseSpace3 | distPrimary₁ μ z.1 ≠ 0 ∧ distPrimary₂ μ z.1 ≠ 0} := by
  rfl

@[simp]
theorem mem_collisionlessManifold (μ : ℝ) (z : PhaseSpace3) :
    z ∈ collisionlessManifold μ ↔ dist z.1 !₂[μ, 0, 0] ≠ 0 ∧ dist z.1 !₂[-1 + μ, 0, 0] ≠ 0 := by
  rfl

/-- The collisionless phase space `collisionlessManifold μ` is an open subset of `ℝ³ × ℝ³`. -/
theorem isOpen_collisionlessManifold (μ : ℝ) : IsOpen (collisionlessManifold μ) := by
  have h1 : IsOpen {z : PhaseSpace3 | distPrimary₁ μ z.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.dist continuous_const)
  have h2 : IsOpen {z : PhaseSpace3 | distPrimary₂ μ z.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.dist continuous_const)
  exact h1.inter h2

/-- Effective gravitational-centrifugal potential
`W(q) = ‖q‖² / 2 + (1 - μ) / r₁(q) + μ / r₂(q) + μ (1 - μ) / 2`. -/
noncomputable def effectivePotentialW (μ : ℝ) (q : V3) : ℝ :=
  ‖q‖ ^ 2 / 2 + (1 - μ) / distPrimary₁ μ q + μ / distPrimary₂ μ q + μ * (1 - μ) / 2

/-- Unapplied unfolding equation for `effectivePotentialW`. -/
theorem effectivePotentialW_def :
    effectivePotentialW = fun μ q ↦
      ‖q‖ ^ 2 / 2 + (1 - μ) / distPrimary₁ μ q + μ / distPrimary₂ μ q + μ * (1 - μ) / 2 := by
  rfl

@[simp]
theorem effectivePotentialW_apply (μ : ℝ) (q : V3) :
    effectivePotentialW μ q =
      ‖q‖ ^ 2 / 2 + (1 - μ) / dist q !₂[μ, 0, 0] +
        μ / dist q !₂[-1 + μ, 0, 0] + μ * (1 - μ) / 2 := by
  rfl

/-- Time-dependent rotating-pulsating potential `Ω(q, f) = W(q) / (1 + e cos f)`. -/
noncomputable def ertbpPotential (e μ : ℝ) (q : V3) (f : ℝ) : ℝ :=
  effectivePotentialW μ q / (1 + e * Real.cos f)

/-- Unapplied unfolding equation for `ertbpPotential`. -/
theorem ertbpPotential_def :
    ertbpPotential = fun e μ q f ↦ effectivePotentialW μ q / (1 + e * Real.cos f) := by
  rfl

@[simp]
theorem ertbpPotential_apply (e μ : ℝ) (q : V3) (f : ℝ) :
    ertbpPotential e μ q f =
      (‖q‖ ^ 2 / 2 + (1 - μ) / dist q !₂[μ, 0, 0] +
        μ / dist q !₂[-1 + μ, 0, 0] + μ * (1 - μ) / 2) / (1 + e * Real.cos f) := by
  rfl

/-- Factorization `Ω(q, f) = (1 / (1 + e cos f)) * W(q)` separating true-anomaly modulation from
the spatial effective potential. -/
theorem ertbpPotential_eq_one_div_mul (e μ : ℝ) (q : V3) (f : ℝ) :
    ertbpPotential e μ q f = (1 / (1 + e * Real.cos f)) * effectivePotentialW μ q := by
  rw [ertbpPotential_apply, effectivePotentialW_apply, one_div_mul_eq_div]

/-- Non-autonomous 3D ERTBP Hamiltonian `H(q, p, f)` in the rotating-pulsating frame. -/
noncomputable def ertbpHamiltonian (e μ : ℝ) (f : ℝ) (z : PhaseSpace3) : ℝ :=
  ‖z.2‖ ^ 2 / 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 + ‖z.1‖ ^ 2 / 2 - ertbpPotential e μ z.1 f

/-- Unapplied unfolding equation for `ertbpHamiltonian`. -/
theorem ertbpHamiltonian_def :
    ertbpHamiltonian = fun e μ f z ↦
      ‖z.2‖ ^ 2 / 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 + ‖z.1‖ ^ 2 / 2 - ertbpPotential e μ z.1 f := by
  rfl

@[simp]
theorem ertbpHamiltonian_apply (e μ f : ℝ) (z : PhaseSpace3) :
    ertbpHamiltonian e μ f z =
      ‖z.2‖ ^ 2 / 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 + ‖z.1‖ ^ 2 / 2 -
        (‖z.1‖ ^ 2 / 2 + (1 - μ) / dist z.1 !₂[μ, 0, 0] +
          μ / dist z.1 !₂[-1 + μ, 0, 0] + μ * (1 - μ) / 2) / (1 + e * Real.cos f) := by
  rfl

/-- Spatial gradient `∇W(q)` of `effectivePotentialW μ` away from the two primaries. -/
noncomputable def effectivePotentialGrad (μ : ℝ) (q : V3) : V3 :=
  q - ((1 - μ) / distPrimary₁ μ q ^ 3) • (q - primaryPos₁ μ) -
    (μ / distPrimary₂ μ q ^ 3) • (q - primaryPos₂ μ)

/-- Unapplied unfolding equation for `effectivePotentialGrad`. -/
theorem effectivePotentialGrad_def :
    effectivePotentialGrad = fun μ q ↦
      q - ((1 - μ) / distPrimary₁ μ q ^ 3) • (q - primaryPos₁ μ) -
        (μ / distPrimary₂ μ q ^ 3) • (q - primaryPos₂ μ) := by
  rfl

@[simp]
theorem effectivePotentialGrad_apply (μ : ℝ) (q : V3) :
    effectivePotentialGrad μ q =
      q - ((1 - μ) / dist q !₂[μ, 0, 0] ^ 3) • (q - !₂[μ, 0, 0]) -
        (μ / dist q !₂[-1 + μ, 0, 0] ^ 3) • (q - !₂[-1 + μ, 0, 0]) := by
  rfl

/-- Spatial gradient `∇_q Ω(q, f) = (1 + e cos f)⁻¹ • ∇W(q)`. -/
noncomputable def ertbpPotentialGrad (e μ : ℝ) (q : V3) (f : ℝ) : V3 :=
  (1 + e * Real.cos f)⁻¹ • effectivePotentialGrad μ q

/-- Unapplied unfolding equation for `ertbpPotentialGrad`. -/
theorem ertbpPotentialGrad_def :
    ertbpPotentialGrad = fun e μ q f ↦ (1 + e * Real.cos f)⁻¹ • effectivePotentialGrad μ q := by
  rfl

@[simp]
theorem ertbpPotentialGrad_apply (e μ : ℝ) (q : V3) (f : ℝ) :
    ertbpPotentialGrad e μ q f =
      (1 + e * Real.cos f)⁻¹ •
        (q - ((1 - μ) / dist q !₂[μ, 0, 0] ^ 3) • (q - !₂[μ, 0, 0]) -
          (μ / dist q !₂[-1 + μ, 0, 0] ^ 3) • (q - !₂[-1 + μ, 0, 0])) := by
  rfl

private theorem hasFDerivAt_inv_dist_const (c : V3) {q : V3} (hqc : dist q c ≠ 0) :
    HasFDerivAt (fun x : V3 ↦ dist x c)
      ((dist q c)⁻¹ • innerSL ℝ (q - c)) q := by
  have hne : q - c ≠ 0 := sub_ne_zero.2 (dist_ne_zero.1 hqc)
  have hn := (TauCeti.hasFDerivAt_norm_of_ne hne).comp q
    ((hasFDerivAt_id q).sub (hasFDerivAt_const c q))
  refine hn.congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
  · simp [dist_eq_norm]
  · ext v
    simp [dist_eq_norm]

private theorem hasFDerivAt_div_dist_const (α : ℝ) (c : V3) {q : V3} (hqc : dist q c ≠ 0) :
    HasFDerivAt (fun x : V3 ↦ α / dist x c)
      (innerSL ℝ (-((α / dist q c ^ 3) • (q - c)))) q := by
  have hd := hasFDerivAt_inv_dist_const c hqc
  have hinv := (hasDerivAt_inv hqc).comp_hasFDerivAt q hd
  refine (hinv.const_mul α).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext v
    simp
    ring

/-- Fréchet derivative of `effectivePotentialW μ` at any collisionless configuration `q`. -/
theorem hasFDerivAt_effectivePotentialW {μ : ℝ} {q : V3}
    (hq₁ : distPrimary₁ μ q ≠ 0) (hq₂ : distPrimary₂ μ q ≠ 0) :
    HasFDerivAt (effectivePotentialW μ) (innerSL ℝ (effectivePotentialGrad μ q)) q := by
  have h0 : HasFDerivAt (fun x : V3 ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ q) q := by
    refine ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [div_eq_inv_mul]) |>.congr_fderiv ?_
    ext v
    simp
  have h1 := hasFDerivAt_div_dist_const (1 - μ) (primaryPos₁ μ) hq₁
  have h2 := hasFDerivAt_div_dist_const μ (primaryPos₂ μ) hq₂
  have h3 := hasFDerivAt_const (𝕜 := ℝ) (μ * (1 - μ) / 2) q
  have hsum := ((h0.add h1).add h2).add h3
  refine hsum.congr_of_eventuallyEq (.of_forall fun y ↦ rfl) |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [effectivePotentialGrad_def]
  ring

/-- Spatial Fréchet derivative of `ertbpPotential e μ · f` at a collisionless configuration `q`. -/
theorem hasFDerivAt_ertbpPotential {e μ : ℝ} {q : V3} {f : ℝ}
    (hq₁ : distPrimary₁ μ q ≠ 0) (hq₂ : distPrimary₂ μ q ≠ 0) :
    HasFDerivAt (fun x ↦ ertbpPotential e μ x f)
      (innerSL ℝ (ertbpPotentialGrad e μ q f)) q := by
  have hW := (hasFDerivAt_effectivePotentialW hq₁ hq₂).const_smul (1 + e * Real.cos f)⁻¹
  refine hW.congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp only [ertbpPotential_def, div_eq_inv_mul, Pi.smul_apply,
        smul_eq_mul])
    |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ertbpPotentialGrad_def]

/-- Partial derivative `∂_{q_i} Ω(q, f)` along the `i`-th basis vector equals the `i`-th coordinate
of `ertbpPotentialGrad`. -/
theorem fderiv_ertbpPotential_single {e μ : ℝ} {q : V3} {f : ℝ}
    (hq₁ : distPrimary₁ μ q ≠ 0) (hq₂ : distPrimary₂ μ q ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun x ↦ ertbpPotential e μ x f) q (EuclideanSpace.single i 1) =
      ertbpPotentialGrad e μ q f i := by
  rw [(hasFDerivAt_ertbpPotential hq₁ hq₂).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- Phase-space Fréchet derivative of `ertbpHamiltonian e μ f` on `collisionlessManifold μ`. -/
theorem hasFDerivAt_ertbpHamiltonian {e μ f : ℝ} {q p : V3}
    (hz : (q, p) ∈ collisionlessManifold μ) :
    HasFDerivAt (ertbpHamiltonian e μ f)
      ((innerSL ℝ (q + !₂[-p 1, p 0, 0] - ertbpPotentialGrad e μ q f)).coprod
        (innerSL ℝ (p + !₂[q 1, -q 0, 0]))) (q, p) := by
  have hq₁ : distPrimary₁ μ q ≠ 0 := hz.1
  have hq₂ : distPrimary₂ μ q ≠ 0 := hz.2
  have hp2 : HasFDerivAt (fun z : PhaseSpace3 ↦ ‖z.2‖ ^ 2 / 2)
      ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ V3 V3)) (q, p) := by
    refine (((ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt (x := (q, p))).norm_sq.const_smul
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (.of_forall fun z ↦ by simp [div_eq_inv_mul])
      |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dq, dp⟩
    simp
  have hq2 : HasFDerivAt (fun z : PhaseSpace3 ↦ ‖z.1‖ ^ 2 / 2)
      ((innerSL ℝ q).comp (ContinuousLinearMap.fst ℝ V3 V3)) (q, p) := by
    refine (((ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt (x := (q, p))).norm_sq.const_smul
      (2⁻¹ : ℝ)).congr_of_eventuallyEq (.of_forall fun z ↦ by simp [div_eq_inv_mul])
      |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dq, dp⟩
    simp
  let π0 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let π1 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hq0 : HasFDerivAt (fun z : PhaseSpace3 ↦ z.1 0)
      (π0.comp (ContinuousLinearMap.fst ℝ V3 V3)) (q, p) :=
    (π0.comp (ContinuousLinearMap.fst ℝ V3 V3)).hasFDerivAt
  have hq1 : HasFDerivAt (fun z : PhaseSpace3 ↦ z.1 1)
      (π1.comp (ContinuousLinearMap.fst ℝ V3 V3)) (q, p) :=
    (π1.comp (ContinuousLinearMap.fst ℝ V3 V3)).hasFDerivAt
  have hp0 : HasFDerivAt (fun z : PhaseSpace3 ↦ z.2 0)
      (π0.comp (ContinuousLinearMap.snd ℝ V3 V3)) (q, p) :=
    (π0.comp (ContinuousLinearMap.snd ℝ V3 V3)).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : PhaseSpace3 ↦ z.2 1)
      (π1.comp (ContinuousLinearMap.snd ℝ V3 V3)) (q, p) :=
    (π1.comp (ContinuousLinearMap.snd ℝ V3 V3)).hasFDerivAt
  have hcor := (hq1.mul hp0).sub (hq0.mul hp1)
  have hOm := (hasFDerivAt_ertbpPotential (e := e) (f := f) hq₁ hq₂).comp (q, p)
    ((ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt (x := (q, p)))
  have htot := (((hp2.add hcor).add hq2).sub hOm)
  refine htot.congr_of_eventuallyEq (.of_forall fun z ↦ by simp [ertbpHamiltonian_def]; ring)
    |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dq, dp⟩
  simp [π0, π1, v3_inner]
  ring

/-- Explicit Hamiltonian vector field `X_{H_f}(q, p)` of `ertbpHamiltonian e μ f`. -/
noncomputable def ertbpHamiltonianVectorField (e μ f : ℝ) (z : PhaseSpace3) : PhaseSpace3 :=
  (z.2 + !₂[z.1 1, -z.1 0, 0],
    -z.1 + !₂[z.2 1, -z.2 0, 0] + ertbpPotentialGrad e μ z.1 f)

/-- Unapplied unfolding equation for `ertbpHamiltonianVectorField`. -/
theorem ertbpHamiltonianVectorField_def :
    ertbpHamiltonianVectorField = fun e μ f z ↦
      (z.2 + !₂[z.1 1, -z.1 0, 0],
        -z.1 + !₂[z.2 1, -z.2 0, 0] + ertbpPotentialGrad e μ z.1 f) := by
  rfl

/-- Applied unfolding equation for `ertbpHamiltonianVectorField` keeping `ertbpPotentialGrad`
folded. -/
theorem ertbpHamiltonianVectorField_eq (e μ f : ℝ) (z : PhaseSpace3) :
    ertbpHamiltonianVectorField e μ f z =
      (z.2 + !₂[z.1 1, -z.1 0, 0],
        -z.1 + !₂[z.2 1, -z.2 0, 0] + ertbpPotentialGrad e μ z.1 f) := by
  rfl

@[simp]
theorem ertbpHamiltonianVectorField_apply (e μ f : ℝ) (z : PhaseSpace3) :
    ertbpHamiltonianVectorField e μ f z =
      (z.2 + !₂[z.1 1, -z.1 0, 0],
        -z.1 + !₂[z.2 1, -z.2 0, 0] +
          (1 + e * Real.cos f)⁻¹ •
            (z.1 - ((1 - μ) / dist z.1 !₂[μ, 0, 0] ^ 3) • (z.1 - !₂[μ, 0, 0]) -
              (μ / dist z.1 !₂[-1 + μ, 0, 0] ^ 3) • (z.1 - !₂[-1 + μ, 0, 0]))) := by
  rfl

/-- Agreement of the abstract symplectic `hamiltonianVectorField` of `ertbpHamiltonian` under
`TauCeti.stdSymplecticForm` with `ertbpHamiltonianVectorField`. -/
theorem stdSymplecticForm_hamiltonianVectorField_ertbp {e μ f : ℝ} {z : PhaseSpace3}
    (hz : z ∈ collisionlessManifold μ) :
    (TauCeti.stdSymplecticForm (V := V3)).hamiltonianVectorField
        (ertbpHamiltonian e μ f) z =
      ertbpHamiltonianVectorField e μ f z := by
  rcases z with ⟨q, p⟩
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_ertbpHamiltonian hz),
    ertbpHamiltonianVectorField_eq]
  ext i <;> fin_cases i <;> simp <;> ring

/-- Canonical conjugate momentum `(X' - Y, Y' + X, Z')` corresponding to a differentiable curve
`q(f) = (X(f), Y(f), Z(f))`. -/
noncomputable def canonicalMomentum (q : ℝ → V3) (f : ℝ) : V3 :=
  !₂[deriv (fun u ↦ q u 0) f - q f 1, deriv (fun u ↦ q u 1) f + q f 0, deriv (fun u ↦ q u 2) f]

/-- Unapplied unfolding equation for `canonicalMomentum`. -/
theorem canonicalMomentum_def :
    canonicalMomentum = fun q f ↦
      !₂[deriv (fun u ↦ q u 0) f - q f 1,
        deriv (fun u ↦ q u 1) f + q f 0, deriv (fun u ↦ q u 2) f] := by
  rfl

@[simp]
theorem canonicalMomentum_apply (q : ℝ → V3) (f : ℝ) :
    canonicalMomentum q f =
      !₂[deriv (fun u ↦ q u 0) f - q f 1,
        deriv (fun u ↦ q u 1) f + q f 0, deriv (fun u ↦ q u 2) f] := by
  rfl

/-- Predicate expressing that `q : ℝ → V3` solves the second-order rotating-pulsating ERTBP
equations on `I`: `X'' - 2Y' = ∂_X Ω`, `Y'' + 2X' = ∂_Y Ω`, `Z'' + Z = ∂_Z Ω`. -/
noncomputable def SolvesErtbpODE (e μ : ℝ) (q : ℝ → V3) (I : Set ℝ) : Prop :=
  ∀ f ∈ I,
    DifferentiableAt ℝ q f ∧
      DifferentiableAt ℝ (deriv q) f ∧
      deriv (fun u ↦ deriv (fun s ↦ q s 0) u) f - 2 * deriv (fun s ↦ q s 1) f =
        fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 0 1) ∧
      deriv (fun u ↦ deriv (fun s ↦ q s 1) u) f + 2 * deriv (fun s ↦ q s 0) f =
        fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 1 1) ∧
      deriv (fun u ↦ deriv (fun s ↦ q s 2) u) f + q f 2 =
        fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 2 1)

/-- Unapplied unfolding equation for `SolvesErtbpODE`. -/
theorem solvesErtbpODE_def :
    SolvesErtbpODE = fun (e μ : ℝ) (q : ℝ → V3) (I : Set ℝ) ↦
      ∀ f ∈ I,
        DifferentiableAt ℝ q f ∧
          DifferentiableAt ℝ (deriv q) f ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 0) u) f - 2 * deriv (fun s ↦ q s 1) f =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 0 1) ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 1) u) f + 2 * deriv (fun s ↦ q s 0) f =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 1 1) ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 2) u) f + q f 2 =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 2 1) := by
  rfl

/-- Unfolded characterization of `SolvesErtbpODE e μ q I`. -/
theorem solvesErtbpODE_iff (e μ : ℝ) (q : ℝ → V3) (I : Set ℝ) :
    SolvesErtbpODE e μ q I ↔
      ∀ f ∈ I,
        DifferentiableAt ℝ q f ∧
          DifferentiableAt ℝ (deriv q) f ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 0) u) f - 2 * deriv (fun s ↦ q s 1) f =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 0 1) ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 1) u) f + 2 * deriv (fun s ↦ q s 0) f =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 1 1) ∧
          deriv (fun u ↦ deriv (fun s ↦ q s 2) u) f + q f 2 =
            fderiv ℝ (fun x ↦ ertbpPotential e μ x f) (q f) (EuclideanSpace.single 2 1) := by
  rfl

/-- Equivalence on an open collisionless true-anomaly set `I` between solving Hamilton's equations
for `ertbpHamiltonian` under `TauCeti.stdSymplecticForm` and satisfying the canonical momentum
relation `p = canonicalMomentum q` together with `SolvesErtbpODE e μ q I`. -/
theorem hasDerivAt_ertbpHamiltonian_iff_ode {e μ : ℝ} {q p : ℝ → V3} {I : Set ℝ}
    (hI : IsOpen I) (hcol : ∀ f ∈ I, (q f, p f) ∈ collisionlessManifold μ) :
    (∀ f ∈ I, HasDerivAt (fun s ↦ (q s, p s))
      ((TauCeti.stdSymplecticForm (V := V3)).hamiltonianVectorField
        (ertbpHamiltonian e μ f) (q f, p f)) f) ↔
      (∀ f ∈ I, p f = canonicalMomentum q f) ∧ SolvesErtbpODE e μ q I := by
  constructor
  · intro hHam
    have hq_eq : ∀ f ∈ I, DifferentiableAt ℝ q f ∧ p f = canonicalMomentum q f ∧
        HasDerivAt p (-q f + !₂[p f 1, -p f 0, 0] + ertbpPotentialGrad e μ (q f) f) f := by
      intro f hf
      have hH := hHam f hf
      rw [stdSymplecticForm_hamiltonianVectorField_ertbp (hcol f hf),
        ertbpHamiltonianVectorField_eq] at hH
      have hq' : HasDerivAt q (p f + !₂[q f 1, -q f 0, 0]) f :=
        HasFDerivAt.comp_hasDerivAt f (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt hH
      have hp' : HasDerivAt p (-q f + !₂[p f 1, -p f 0, 0] + ertbpPotentialGrad e μ (q f) f) f :=
        HasFDerivAt.comp_hasDerivAt f (ContinuousLinearMap.snd ℝ V3 V3).hasFDerivAt hH
      refine ⟨hq'.differentiableAt, ?_, hp'⟩
      have hqd := hq'.deriv
      ext i
      fin_cases i
      · have h0 := congrArg (fun v : V3 ↦ v 0) hqd
        simp [deriv_v3_apply hq'.differentiableAt 0, canonicalMomentum_def] at h0 ⊢
        linarith
      · have h1 := congrArg (fun v : V3 ↦ v 1) hqd
        simp [deriv_v3_apply hq'.differentiableAt 1, canonicalMomentum_def] at h1 ⊢
        linarith
      · have h2 := congrArg (fun v : V3 ↦ v 2) hqd
        simp [deriv_v3_apply hq'.differentiableAt 2, canonicalMomentum_def] at h2 ⊢
        linarith
    refine ⟨fun f hf ↦ (hq_eq f hf).2.1, fun f hf ↦ ?_⟩
    have hfd := (hq_eq f hf).1
    have hp' := (hq_eq f hf).2.2
    have hev_dq : deriv q =ᶠ[nhds f] fun s ↦ p s + !₂[q s 1, -q s 0, 0] := by
      filter_upwards [hI.mem_nhds hf] with s hs
      have hsH := hHam s hs
      rw [stdSymplecticForm_hamiltonianVectorField_ertbp (hcol s hs),
        ertbpHamiltonianVectorField_eq] at hsH
      exact (HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.fst ℝ V3 V3).hasFDerivAt hsH).deriv
    have hdq1 : HasDerivAt (fun s ↦ !₂[q s 1, -q s 0, 0])
        !₂[deriv (fun u ↦ q u 1) f, -deriv (fun u ↦ q u 0) f, 0] f := by
      rw [hasDerivAt_v3_iff]
      have hc0 := (hasDerivAt_v3_iff.1 hfd.hasDerivAt).1
      have hc1 := (hasDerivAt_v3_iff.1 hfd.hasDerivAt).2.1
      rw [deriv_v3_apply hfd 0] at hc0
      rw [deriv_v3_apply hfd 1] at hc1
      exact ⟨hc1, hc0.fun_neg, hasDerivAt_const f (0 : ℝ)⟩
    have hdq : HasDerivAt (deriv q)
        ((-q f + !₂[p f 1, -p f 0, 0] + ertbpPotentialGrad e μ (q f) f) +
          !₂[deriv (fun u ↦ q u 1) f, -deriv (fun u ↦ q u 0) f, 0]) f :=
      (hp'.add hdq1).congr_of_eventuallyEq hev_dq
    have hev_coord (i : Fin 3) : (fun u ↦ deriv (fun s ↦ q s i) u) =ᶠ[nhds f]
        fun u ↦ deriv q u i := by
      filter_upwards [hI.mem_nhds hf] with u hu
      exact (deriv_v3_apply (hq_eq u hu).1 i).symm
    have hdqi (i : Fin 3) : deriv (fun u ↦ deriv (fun s ↦ q s i) u) f =
        deriv (deriv q) f i := by
      rw [(hev_coord i).deriv_eq, deriv_v3_apply hdq.differentiableAt i]
    have hgrad := fun i ↦ fderiv_ertbpPotential_single (e := e) (f := f) (q := q f)
      (hcol f hf).1 (hcol f hf).2 i
    have hpf := (hq_eq f hf).2.1
    have hp0 : p f 0 = deriv (fun u ↦ q u 0) f - q f 1 := by
      have := congrArg (fun v : V3 ↦ v 0) hpf; simpa [canonicalMomentum_def] using this
    have hp1 : p f 1 = deriv (fun u ↦ q u 1) f + q f 0 := by
      have := congrArg (fun v : V3 ↦ v 1) hpf; simpa [canonicalMomentum_def] using this
    refine ⟨hfd, hdq.differentiableAt, ?_, ?_, ?_⟩
    · rw [hdqi 0, hdq.deriv, hgrad 0]
      simp [hp1]
      ring
    · rw [hdqi 1, hdq.deriv, hgrad 1]
      simp [hp0]
      ring
    · rw [hdqi 2, hdq.deriv, hgrad 2]
      simp
  · rintro ⟨hp, hode⟩ f hf
    obtain ⟨hqd, hdqd, heq0, heq1, heq2⟩ := hode f hf
    have hpf := hp f hf
    have hq' : HasDerivAt q (p f + !₂[q f 1, -q f 0, 0]) f := by
      rw [hasDerivAt_v3_iff]
      have h0 := (hasDerivAt_v3_iff.1 hqd.hasDerivAt).1
      have h1 := (hasDerivAt_v3_iff.1 hqd.hasDerivAt).2.1
      have h2 := (hasDerivAt_v3_iff.1 hqd.hasDerivAt).2.2
      have h0' : (p f + !₂[q f 1, -q f 0, 0]) 0 = deriv q f 0 := by
        rw [hpf]; simp [canonicalMomentum_def, deriv_v3_apply hqd 0]
      have h1' : (p f + !₂[q f 1, -q f 0, 0]) 1 = deriv q f 1 := by
        rw [hpf]; simp [canonicalMomentum_def, deriv_v3_apply hqd 1]
      have h2' : (p f + !₂[q f 1, -q f 0, 0]) 2 = deriv q f 2 := by
        rw [hpf]; simp [canonicalMomentum_def, deriv_v3_apply hqd 2]
      rw [h0', h1', h2']
      exact ⟨h0, h1, h2⟩
    have hev_p : p =ᶠ[nhds f]
        fun u ↦ !₂[deriv q u 0 - q u 1, deriv q u 1 + q u 0, deriv q u 2] := by
      filter_upwards [hI.mem_nhds hf] with u hu
      have hqu := (hode u hu).1
      rw [hp u hu, canonicalMomentum_def, deriv_v3_apply hqu 0, deriv_v3_apply hqu 1,
        deriv_v3_apply hqu 2]
    have hev_coord (i : Fin 3) : (fun u ↦ deriv (fun s ↦ q s i) u) =ᶠ[nhds f]
        fun u ↦ deriv q u i := by
      filter_upwards [hI.mem_nhds hf] with u hu
      exact (deriv_v3_apply (hode u hu).1 i).symm
    have hdqi (i : Fin 3) : deriv (fun u ↦ deriv (fun s ↦ q s i) u) f =
        deriv (deriv q) f i := by
      rw [(hev_coord i).deriv_eq, deriv_v3_apply hdqd i]
    have hgrad := fun i ↦ fderiv_ertbpPotential_single (e := e) (f := f) (q := q f)
      (hcol f hf).1 (hcol f hf).2 i
    rw [hgrad 0] at heq0
    rw [hgrad 1] at heq1
    rw [hgrad 2] at heq2
    have hp' : HasDerivAt p (-q f + !₂[p f 1, -p f 0, 0] + ertbpPotentialGrad e μ (q f) f) f := by
      have hp_raw : HasDerivAt (fun u ↦ !₂[deriv q u 0 - q u 1, deriv q u 1 + q u 0, deriv q u 2])
          !₂[deriv (deriv q) f 0 - deriv q f 1,
            deriv (deriv q) f 1 + deriv q f 0, deriv (deriv q) f 2] f := by
        rw [hasDerivAt_v3_iff]
        have hd0 := (hasDerivAt_v3_iff.1 hdqd.hasDerivAt).1
        have hd1 := (hasDerivAt_v3_iff.1 hdqd.hasDerivAt).2.1
        have hd2 := (hasDerivAt_v3_iff.1 hdqd.hasDerivAt).2.2
        have h0 := (hasDerivAt_v3_iff.1 hqd.hasDerivAt).1
        have h1 := (hasDerivAt_v3_iff.1 hqd.hasDerivAt).2.1
        exact ⟨hd0.fun_sub h1, hd1.fun_add h0, hd2⟩
      refine (hp_raw.congr_of_eventuallyEq hev_p).congr_deriv ?_
      rw [← hdqi 0, ← hdqi 1, ← hdqi 2]
      have hp0 : p f 0 = deriv (fun u ↦ q u 0) f - q f 1 := by
        have := congrArg (fun v : V3 ↦ v 0) hpf; simpa [canonicalMomentum_def] using this
      have hp1 : p f 1 = deriv (fun u ↦ q u 1) f + q f 0 := by
        have := congrArg (fun v : V3 ↦ v 1) hpf; simpa [canonicalMomentum_def] using this
      rw [v3_ext_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
          hp1, deriv_v3_apply hqd 1]
        linarith
      · simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          hp0, deriv_v3_apply hqd 0]
        linarith
      · simp only [PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        linarith
    rw [stdSymplecticForm_hamiltonianVectorField_ertbp (hcol f hf),
      ertbpHamiltonianVectorField_eq]
    exact hq'.prodMk hp'

/-! ### Extended phase space and the null Hamiltonian -/

/-- Autonomous null Hamiltonian `ℋ((q, p), (f, F)) = H(q, p, f) + F` in the extended phase
space `PhaseSpace3 × (ℝ × ℝ)`. -/
noncomputable def ertbpExtendedHamiltonian (e μ : ℝ) : PhaseSpace3 × (ℝ × ℝ) → ℝ :=
  TauCeti.extendedHamiltonian (ertbpHamiltonian e μ)

/-- Unapplied unfolding equation for `ertbpExtendedHamiltonian`. -/
theorem ertbpExtendedHamiltonian_def (e μ : ℝ) :
    ertbpExtendedHamiltonian e μ = TauCeti.extendedHamiltonian (ertbpHamiltonian e μ) := by
  rfl

@[simp]
theorem ertbpExtendedHamiltonian_apply (e μ : ℝ) (z : PhaseSpace3) (f F : ℝ) :
    ertbpExtendedHamiltonian e μ (z, (f, F)) = F + ertbpHamiltonian e μ f z := by
  rw [ertbpExtendedHamiltonian_def, TauCeti.extendedHamiltonian_apply]

/-- Smoothness (`C^n` for every `n`) of the uncurried rotating-pulsating Hamiltonian
`(f, z) ↦ ertbpHamiltonian e μ f z` on the collisionless locus with `1 + e cos f ≠ 0`. -/
theorem contDiffAt_uncurry_ertbpHamiltonian {e μ f : ℝ} {z : PhaseSpace3} {n : WithTop ℕ∞}
    (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    ContDiffAt ℝ n (Function.uncurry (ertbpHamiltonian e μ)) (f, z) := by
  let π0 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let π1 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hp2 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ ‖y.2.2‖ ^ 2 / 2) (f, z) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).div_const 2 |>.contDiffAt
  have hq2 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ ‖y.2.1‖ ^ 2 / 2) (f, z) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).div_const 2 |>.contDiffAt
  have hq0 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.1 0) (f, z) :=
    (π0.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hq1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.1 1) (f, z) :=
    (π1.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hp0 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.2 0) (f, z) :=
    (π0.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hp1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.2 1) (f, z) :=
    (π1.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hd1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ dist y.2.1 (primaryPos₁ μ)) (f, z) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.dist ℝ contDiffAt_const
      ((distPrimary₁_ne_zero_iff μ z.1).1 hz.1)
  have hd2 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ dist y.2.1 (primaryPos₂ μ)) (f, z) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.dist ℝ contDiffAt_const
      ((distPrimary₂_ne_zero_iff μ z.1).1 hz.2)
  have hW : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ effectivePotentialW μ y.2.1) (f, z) :=
    ((hq2.add (contDiffAt_const.div hd1 hz.1)).add
      (contDiffAt_const.div hd2 hz.2)).add contDiffAt_const
  have hden : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ 1 + e * Real.cos y.1) (f, z) :=
    contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_cos.comp contDiff_fst).contDiffAt)
  have hOm : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ ertbpPotential e μ y.2.1 y.1) (f, z) :=
    hW.div hden hc
  exact (((hp2.add ((hq1.mul hp0).sub (hq0.mul hp1))).add hq2).sub hOm).congr_of_eventuallyEq
    (.of_forall fun ⟨s, w⟩ ↦ by simp only [Function.uncurry_apply_pair, ertbpHamiltonian_def]; ring)

/-- Smoothness (`C^n` for every `n`) of the uncurried Hamiltonian vector field
`(f, z) ↦ ertbpHamiltonianVectorField e μ f z` on the collisionless locus with `1 + e cos f ≠ 0`. -/
theorem contDiffAt_uncurry_ertbpHamiltonianVectorField {e μ f : ℝ} {z : PhaseSpace3}
    {n : WithTop ℕ∞} (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    ContDiffAt ℝ n (Function.uncurry (ertbpHamiltonianVectorField e μ)) (f, z) := by
  let π0 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0
  let π1 : V3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1
  let toV3 : (Fin 3 → ℝ) →L[ℝ] V3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hq : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.1) (f, z) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hp : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.2) (f, z) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hq0 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.1 0) (f, z) :=
    (π0.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hq1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.1 1) (f, z) :=
    (π1.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hp0 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.2 0) (f, z) :=
    (π0.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hp1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ y.2.2 1) (f, z) :=
    (π1.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hrot_q : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ (!₂[y.2.1 1, -y.2.1 0, 0] : V3))
      (f, z) := by
    refine toV3.contDiff.contDiffAt.comp (f, z) (contDiffAt_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact hq1
    · exact hq0.neg
    · exact contDiffAt_const
  have hrot_p : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ (!₂[y.2.2 1, -y.2.2 0, 0] : V3))
      (f, z) := by
    refine toV3.contDiff.contDiffAt.comp (f, z) (contDiffAt_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact hp1
    · exact hp0.neg
    · exact contDiffAt_const
  have hd1 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ dist y.2.1 (primaryPos₁ μ)) (f, z) :=
    hq.dist ℝ contDiffAt_const ((distPrimary₁_ne_zero_iff μ z.1).1 hz.1)
  have hd2 : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ dist y.2.1 (primaryPos₂ μ)) (f, z) :=
    hq.dist ℝ contDiffAt_const ((distPrimary₂_ne_zero_iff μ z.1).1 hz.2)
  have hgradW : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ effectivePotentialGrad μ y.2.1)
      (f, z) :=
    (hq.sub ((contDiffAt_const.div (hd1.pow 3) (pow_ne_zero 3 hz.1)).smul
      (hq.sub contDiffAt_const))).sub
      ((contDiffAt_const.div (hd2.pow 3) (pow_ne_zero 3 hz.2)).smul (hq.sub contDiffAt_const))
  have hden : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ 1 + e * Real.cos y.1) (f, z) :=
    contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_cos.comp contDiff_fst).contDiffAt)
  have hgradOm : ContDiffAt ℝ n (fun y : ℝ × PhaseSpace3 ↦ ertbpPotentialGrad e μ y.2.1 y.1)
      (f, z) :=
    (hden.inv hc).smul hgradW
  exact ((hp.add hrot_q).prodMk ((hq.neg.add hrot_p).add hgradOm)).congr_of_eventuallyEq
    (.of_forall fun y ↦ rfl)

/-- Joint differentiability of the uncurried rotating-pulsating Hamiltonian on the collisionless
locus with `1 + e cos f ≠ 0`. -/
theorem differentiableAt_uncurry_ertbpHamiltonian {e μ f : ℝ} {z : PhaseSpace3}
    (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    DifferentiableAt ℝ (Function.uncurry (ertbpHamiltonian e μ)) (f, z) :=
  (contDiffAt_uncurry_ertbpHamiltonian (n := 1) hc hz).differentiableAt one_ne_zero

/-- Differentiability of the extended-phase-space null Hamiltonian `ertbpExtendedHamiltonian` on
the collisionless locus with `1 + e cos f ≠ 0`. -/
theorem differentiableAt_ertbpExtendedHamiltonian {e μ f F : ℝ} {z : PhaseSpace3}
    (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    DifferentiableAt ℝ (ertbpExtendedHamiltonian e μ) (z, (f, F)) :=
  (TauCeti.hasFDerivAt_extendedHamiltonian
    (differentiableAt_uncurry_ertbpHamiltonian hc hz) F).differentiableAt

/-- Partial derivative `∂_f H = -(e sin f / (1 + e cos f)²) W(q)` of the rotating-pulsating
Hamiltonian with respect to the true anomaly. -/
theorem timeFDeriv_uncurry_ertbpHamiltonian {e μ f : ℝ} {z : PhaseSpace3}
    (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    timeFDeriv (Function.uncurry (ertbpHamiltonian e μ)) f z =
      -(e * Real.sin f / (1 + e * Real.cos f) ^ 2) * effectivePotentialW μ z.1 := by
  have hd : HasDerivAt (fun s ↦ Function.uncurry (ertbpHamiltonian e μ) (s, z))
      (-(e * Real.sin f / (1 + e * Real.cos f) ^ 2) * effectivePotentialW μ z.1) f := by
    have hden : HasDerivAt (fun s ↦ 1 + e * Real.cos s) (-(e * Real.sin f)) f := by
      refine (((Real.hasDerivAt_cos f).const_mul e).const_add 1).congr_deriv ?_
      ring
    have hinv : HasDerivAt (fun s ↦ (1 + e * Real.cos s)⁻¹)
        ((e * Real.sin f) / (1 + e * Real.cos f) ^ 2) f := by
      refine (hden.fun_inv hc).congr_deriv ?_
      ring
    have hOm : HasDerivAt (fun s ↦ ertbpPotential e μ z.1 s)
        ((e * Real.sin f / (1 + e * Real.cos f) ^ 2) * effectivePotentialW μ z.1) f := by
      have hmul := hinv.mul_const (effectivePotentialW μ z.1)
      refine hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      simp only [ertbpPotential_def, div_eq_inv_mul]
    have hsub := hOm.const_sub
      (‖z.2‖ ^ 2 / 2 + z.1 1 * z.2 0 - z.1 0 * z.2 1 + ‖z.1‖ ^ 2 / 2)
    refine (hsub.congr_of_eventuallyEq (.of_forall fun s ↦ rfl)).congr_deriv ?_
    ring
  exact (hasDerivAt_parameterCurve
    (differentiableAt_uncurry_ertbpHamiltonian hc hz)).unique hd

/-- Explicit Hamiltonian vector field of the autonomous extended-phase-space Hamiltonian
`ertbpExtendedHamiltonian`, reproducing `f' = 1` and `F' = (e sin f / (1 + e cos f)²) W(q)`. -/
theorem hamiltonianVectorField_ertbpExtendedHamiltonian {e μ f F : ℝ} {z : PhaseSpace3}
    (hc : 1 + e * Real.cos f ≠ 0) (hz : z ∈ collisionlessManifold μ) :
    (TauCeti.stdSymplecticForm (V := V3)).extended.hamiltonianVectorField
        (ertbpExtendedHamiltonian e μ) (z, (f, F)) =
      (ertbpHamiltonianVectorField e μ f z,
        (1, (e * Real.sin f / (1 + e * Real.cos f) ^ 2) * effectivePotentialW μ z.1)) := by
  rw [ertbpExtendedHamiltonian_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_extendedHamiltonian
      _ (differentiableAt_uncurry_ertbpHamiltonian hc hz) F,
    stdSymplecticForm_hamiltonianVectorField_ertbp hz,
    timeFDeriv_uncurry_ertbpHamiltonian hc hz]
  simp

/-- Lifting any non-autonomous ERTBP integral curve `z(f)` to the null level set
`ℋ(z(f), (f, -H(f, z(f)))) = 0` in the extended phase space. -/
theorem hasDerivAt_lift_ertbpExtendedHamiltonian {e μ : ℝ} {z : ℝ → PhaseSpace3} {I : Set ℝ}
    (hcos : ∀ f ∈ I, 1 + e * Real.cos f ≠ 0)
    (hcol : ∀ f ∈ I, z f ∈ collisionlessManifold μ)
    (hz : ∀ f ∈ I, HasDerivAt z
      ((TauCeti.stdSymplecticForm (V := V3)).hamiltonianVectorField
        (ertbpHamiltonian e μ f) (z f)) f) :
    ∀ f ∈ I,
      HasDerivAt (fun u ↦ (z u, (u, -ertbpHamiltonian e μ u (z u))))
        ((TauCeti.stdSymplecticForm (V := V3)).extended.hamiltonianVectorField
          (ertbpExtendedHamiltonian e μ) (z f, (f, -ertbpHamiltonian e μ f (z f)))) f ∧
      ertbpExtendedHamiltonian e μ (z f, (f, -ertbpHamiltonian e μ f (z f))) = 0 := by
  intro f hf
  refine ⟨?_, by simp [ertbpExtendedHamiltonian_apply]⟩
  simpa [ertbpExtendedHamiltonian_def] using
    TauCeti.SymplecticForm.hasDerivAt_extended_hamiltonianVectorField_of_hasDerivAt
      (TauCeti.stdSymplecticForm (V := V3))
      (differentiableAt_uncurry_ertbpHamiltonian (hcos f hf) (hcol f hf))
      (hz f hf) 0

/-- Conservation of `ertbpExtendedHamiltonian` along any integral curve on a preconnected time set
`s` inside the collisionless domain. -/
theorem ertbpExtendedHamiltonian_eq_const_of_hasDerivWithinAt {e μ : ℝ}
    {y : ℝ → PhaseSpace3 × (ℝ × ℝ)} {s : Set ℝ} (hs : IsPreconnected s)
    (hcos : ∀ τ ∈ s, 1 + e * Real.cos (y τ).2.1 ≠ 0)
    (hcol : ∀ τ ∈ s, (y τ).1 ∈ collisionlessManifold μ)
    (hy : ∀ τ ∈ s, HasDerivWithinAt y
      ((TauCeti.stdSymplecticForm (V := V3)).extended.hamiltonianVectorField
        (ertbpExtendedHamiltonian e μ) (y τ)) s τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    ertbpExtendedHamiltonian e μ (y τ) = ertbpExtendedHamiltonian e μ (y τ₀) :=
  (TauCeti.stdSymplecticForm (V := V3)).extended.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    hs hy (fun t ht ↦ differentiableAt_ertbpExtendedHamiltonian (hcos t ht) (hcol t ht)) hτ₀ hτ

end Papers.arxiv_2510_21937
