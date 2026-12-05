module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "Kinetic Theory and the
   Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar
   Equation via the Vlasov--Poisson Formalism", arXiv:2511.08814 (v1),
   https://arxiv.org/abs/2511.08814v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2511_08814.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Vlasov--Poisson Equilibria, Maxwell--Boltzmann Variational Derivation, and Emden--Chandrasekhar

Formalizes Section 3 of `arXiv:2511.08814v1` (`ISOTHERMALFINAL.tex`, L680--1155):
- Theorem 3.4 (Jeans theorem and conserved integrals: energy, angular momentum);
- Lemma 3.5 (stationary Maxwell--Boltzmann solution of the Vlasov equation);
- Theorem 3.6 (entropy maximization and Massieu functional variation, including explicit
  counterexamples to literal eq. (3.28), boundary vanishing, and the `1 / k_B` factor, together
  with the sharp repaired characterization);
- Corollary 3.7 (mean kinetic energy `3 / (2 β)` per particle);
- Lemma 3.8 (temperature identification `β = 1 / (k_B T)` and Poisson--Boltzmann equation);
- Subsection 3.1 (second variation of Boltzmann entropy and Cauchy--Schwarz reduction to the
  density-only quadratic form);
- Theorem 3.9 (derivation of the dimensionless Emden--Chandrasekhar equation and regularity at
  the origin).
-/

open MeasureTheory Real Set
open scoped Gradient Topology

namespace Papers.arxiv_2511_08814

public section

private lemma hasGradientAt_toDual (g x : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ∀ y, f y = inner ℝ g y) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt, show f = ⇑(InnerProductSpace.toDual ℝ _ g) from
    funext fun y ↦ by rw [InnerProductSpace.toDual_apply_apply, hf y]]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) g).hasFDerivAt

/-! ### Theorem 3.4: Jeans Theorem and Conserved Integrals -/

/-- Phase-space trajectory `(x, p)` solving Hamilton's equations `ẋ = p / m` and
`ṗ = -m ∇Φ(x)` on a time set `I`. -/
def IsHamiltonianTrajectory (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x ((1 / m) • p t) t ∧ HasDerivAt p (-(m • gradient Φ (x t))) t

theorem isHamiltonianTrajectory_def (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    IsHamiltonianTrajectory m Φ x p I ↔
      ∀ t ∈ I, HasDerivAt x ((1 / m) • p t) t ∧
        HasDerivAt p (-(m • gradient Φ (x t))) t := by rfl

private lemma hasDerivAt_comp_prod_pair
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 3)} {u v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : HasDerivAt x u t) (hp : HasDerivAt p v t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x t, p t)) :
    HasDerivAt (fun s ↦ F (x s) (p s))
      (inner ℝ u (gradient (fun y ↦ F y (p t)) (x t)) +
        inner ℝ v (gradient (fun q ↦ F (x t) q) (p t))) t := by
  have hfx := hF.hasFDerivAt.comp (x t)
    ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk (hasFDerivAt_const (p t) (x t)))
  have hfp := hF.hasFDerivAt.comp (p t)
    ((hasFDerivAt_const (x t) (p t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (p t)))
  have huv : (u, v) = ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) u +
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) v := by ext <;> simp
  have h1 : fderiv ℝ (Function.uncurry F) (x t, p t)
      (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) u) =
      inner ℝ u (gradient (fun y ↦ F y (p t)) (x t)) := by
    rw [real_inner_comm, inner_gradient_left]; exact (congrArg (· u) hfx.fderiv).symm
  have h2 : fderiv ℝ (Function.uncurry F) (x t, p t)
      (((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) v) =
      inner ℝ v (gradient (fun q ↦ F (x t) q) (p t)) := by
    rw [real_inner_comm, inner_gradient_left]; exact (congrArg (· v) hfp.fderiv).symm
  have hsplit : fderiv ℝ (Function.uncurry F) (x t, p t) (u, v) =
      inner ℝ u (gradient (fun y ↦ F y (p t)) (x t)) +
        inner ℝ v (gradient (fun q ↦ F (x t) q) (p t)) := by rw [huv, map_add, h1, h2]
  simpa [Function.comp_def, hsplit] using hF.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hp)

/-- Along a Hamiltonian trajectory, the time derivative of a differentiable phase-space function
`F` equals `stationaryVlasovOp m Φ F` evaluated along the trajectory. -/
theorem hasDerivAt_along_hamiltonianTrajectory {m : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hT : IsHamiltonianTrajectory m Φ x p I)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x t, p t)) :
    HasDerivAt (fun s ↦ F (x s) (p s)) (stationaryVlasovOp m Φ F (x t) (p t)) t := by
  simpa [stationaryVlasovOp_apply, inner_neg_left, sub_eq_add_neg] using
    hasDerivAt_comp_prod_pair (hT t ht).1 (hT t ht).2 hF

/-- **Jeans Theorem** (constancy along trajectories): if `F` satisfies the stationary Vlasov
equation on `Ω`, then `F` is constant along any Hamiltonian trajectory remaining in `Ω` on an
interval `I`. -/
theorem jeans_theorem_const_along_trajectories {m : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hV : SatisfiesStationaryVlasov m Ω Φ F) (hT : IsHamiltonianTrajectory m Φ x p I)
    (hI : Convex ℝ I) (hxΩ : ∀ t ∈ I, x t ∈ Ω)
    (hF : ∀ t ∈ I, DifferentiableAt ℝ (Function.uncurry F) (x t, p t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    F (x s) (p s) = F (x t) (p t) := by
  have hzero : ∀ u ∈ I, HasDerivWithinAt (fun r ↦ F (x r) (p r)) 0 I u := fun u hu ↦ by
    have h := hasDerivAt_along_hamiltonianTrajectory hu hT (hF u hu)
    rw [(satisfiesStationaryVlasov_iff m Ω Φ F).mp hV (x u) (hxΩ u hu) (p u)] at h
    exact h.hasDerivWithinAt
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hzero
    (fun _ _ ↦ by simp) ht hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

private lemma linearTrajectory_isHamiltonian (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x₀ p₀ : EuclideanSpace ℝ (Fin 3)) :
    IsHamiltonianTrajectory m Φ (fun s ↦ x₀ + s • ((1 / m) • p₀))
      (fun s ↦ p₀ - s • (m • gradient Φ x₀)) {0} := fun t ht ↦ by
  rw [mem_singleton_iff] at ht; subst ht
  exact ⟨by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 / m) • p₀)).const_add x₀,
    by simpa [sub_eq_add_neg, neg_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (m • gradient Φ x₀)).neg).const_add p₀⟩

/-- **Jeans Theorem** (infinitesimal equivalence): `stationaryVlasovOp m Φ F x₀ p₀ = 0` iff the
time derivative of `F` vanishes at `t = 0` along every Hamiltonian trajectory passing through
`(x₀, p₀)` at `t = 0`. -/
theorem jeans_theorem_iff_deriv_zero {m : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ p₀ : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₀, p₀)) :
    stationaryVlasovOp m Φ F x₀ p₀ = 0 ↔
      ∀ x p : ℝ → EuclideanSpace ℝ (Fin 3), x 0 = x₀ → p 0 = p₀ →
        IsHamiltonianTrajectory m Φ x p {0} →
        deriv (fun s ↦ F (x s) (p s)) 0 = 0 := by
  constructor
  · intro hV x p hx0 hp0 hT
    have hd := hasDerivAt_along_hamiltonianTrajectory (mem_singleton (0 : ℝ)) hT
      (by simpa [hx0, hp0] using hF)
    rw [hx0, hp0, hV] at hd; exact hd.deriv
  · intro hforall
    have hT := linearTrajectory_isHamiltonian m Φ x₀ p₀
    have hd := hasDerivAt_along_hamiltonianTrajectory (mem_singleton (0 : ℝ)) hT
      (by simpa using hF)
    simp only [zero_smul, add_zero, sub_zero] at hd
    rw [← hd.deriv]; exact hforall _ _ (by simp) (by simp) hT

/-- **Jeans Theorem** (functions of integrals of motion): any differentiable function `G` of
integrals of motion `I₁, …, I_k` satisfies the stationary Vlasov equation. -/
theorem jeans_theorem_comp_integrals {k : ℕ} {m : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (I : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (G : (Fin k → ℝ) → ℝ) {x p : EuclideanSpace ℝ (Fin 3)}
    (hIdiff : ∀ j, DifferentiableAt ℝ (Function.uncurry (I j)) (x, p))
    (hI : ∀ j, stationaryVlasovOp m Φ (I j) x p = 0)
    (hG : DifferentiableAt ℝ G (fun j ↦ I j x p)) :
    stationaryVlasovOp m Φ (fun y q ↦ G (fun j ↦ I j y q)) x p = 0 := by
  let xL : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ x + s • ((1 / m) • p)
  let pL : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p - s • (m • gradient Φ x)
  have hT := linearTrajectory_isHamiltonian m Φ x p
  have hI_curve : HasDerivAt (fun s j ↦ I j (xL s) (pL s)) (0 : Fin k → ℝ) 0 := by
    rw [hasDerivAt_pi]; intro j
    have hd := hasDerivAt_along_hamiltonianTrajectory (mem_singleton (0 : ℝ)) hT
      (by simpa using hIdiff j)
    simp only [zero_smul, add_zero, sub_zero, hI j] at hd; exact hd
  have hG_curve : HasDerivAt (fun s ↦ G (fun j ↦ I j (xL s) (pL s))) 0 0 := by
    have hG0 : DifferentiableAt ℝ G (fun j ↦ I j (xL 0) (pL 0)) := by simpa [xL, pL] using hG
    simpa [Function.comp_def] using hG0.hasFDerivAt.comp_hasDerivAt 0 hI_curve
  have hFdiff : DifferentiableAt ℝ (Function.uncurry (fun y q ↦ G (fun j ↦ I j y q))) (x, p) :=
    hG.comp (x, p) (differentiableAt_pi.mpr hIdiff)
  have hF_curve := hasDerivAt_along_hamiltonianTrajectory (mem_singleton (0 : ℝ)) hT
    (by simpa using hFdiff)
  simp only [zero_smul, add_zero, sub_zero] at hF_curve
  exact hF_curve.unique hG_curve

/-- **Jeans Theorem** (domain form): if `I₁, …, I_k` are differentiable integrals of motion
satisfying the stationary Vlasov equation on `Ω`, then any differentiable function
`F(x, p) = G(I₁(x, p), …, I_k(x, p))` satisfies `SatisfiesStationaryVlasov m Ω Φ F`
(Theorem 3.4, `ISOTHERMALFINAL.tex:692-697`). -/
theorem jeans_theorem_satisfiesStationaryVlasov_of_comp {k : ℕ} {m : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (I : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (G : (Fin k → ℝ) → ℝ)
    (hIdiff : ∀ j, ∀ x ∈ Ω, ∀ p, DifferentiableAt ℝ (Function.uncurry (I j)) (x, p))
    (hI : ∀ j, SatisfiesStationaryVlasov m Ω Φ (I j))
    (hG : ∀ x ∈ Ω, ∀ p, DifferentiableAt ℝ G (fun j ↦ I j x p)) :
    SatisfiesStationaryVlasov m Ω Φ (fun x p ↦ G (fun j ↦ I j x p)) := by
  rw [satisfiesStationaryVlasov_iff]
  intro x hx p
  exact jeans_theorem_comp_integrals I G (fun j ↦ hIdiff j x hx p)
    (fun j ↦ (satisfiesStationaryVlasov_iff m Ω Φ (I j)).mp (hI j) x hx p) (hG x hx p)

/-- Single-particle energy `E(x, p) = ‖p‖^2 / (2m) + m Φ(x)` is differentiable when `Φ` is. -/
theorem differentiableAt_singleParticleEnergy {m : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : EuclideanSpace ℝ (Fin 3)} (hΦ : DifferentiableAt ℝ Φ x) :
    DifferentiableAt ℝ (Function.uncurry (singleParticleEnergy m Φ)) (x, p) := by
  have hsnd : DifferentiableAt ℝ
      (Prod.snd : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → _) (x, p) :=
    differentiableAt_snd
  have hp0 : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖z.2‖ ^ 2) (x, p) := by
    simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq p).differentiableAt.comp (x, p) hsnd
  have hx : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ m * Φ z.1) (x, p) :=
    (hΦ.comp (x, p) differentiableAt_fst).const_mul m
  simpa [Function.uncurry_def, singleParticleEnergy_apply, div_eq_mul_inv] using
    (hp0.mul_const (2 * m)⁻¹).fun_add hx

/-- The single-particle energy `E(x, p) = ‖p‖^2 / (2m) + m Φ(x)` is an integral of motion for
any differentiable potential `Φ`. -/
theorem singleParticleEnergy_isIntegralOfMotion {m : ℝ} (_hm : m ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x p : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    stationaryVlasovOp m Φ (singleParticleEnergy m Φ) x p = 0 := by
  have hx_grad : HasGradientAt (fun y ↦ singleParticleEnergy m Φ y p) (m • gradient Φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasFDerivAt_const (‖p‖ ^ 2 / (2 * m)) x).add
      (hΦ.hasGradientAt.hasFDerivAt.const_mul m) using 1
    · ext y; simp [singleParticleEnergy_apply]
    · simp [map_smul]
  have hp_grad : HasGradientAt (fun q ↦ singleParticleEnergy m Φ x q) ((1 / m) • p) p := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (1 / m) (m * Φ x) p using 1
    ext q; simp only [singleParticleEnergy_apply]; ring
  rw [stationaryVlasovOp_apply, hx_grad.gradient, hp_grad.gradient,
    real_inner_comm ((1 / m) • p), sub_self]

/-- The `i`-th component of the angular momentum vector `L = x × p`. -/
def angularMomentumComp (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.ofLp (i + 1) * p.ofLp (i + 2) - x.ofLp (i + 2) * p.ofLp (i + 1)

theorem angularMomentumComp_def (i : Fin 3) :
    angularMomentumComp i =
      fun x p ↦ x.ofLp (i + 1) * p.ofLp (i + 2) - x.ofLp (i + 2) * p.ofLp (i + 1) := by rfl

@[simp]
theorem angularMomentumComp_apply (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) :
    angularMomentumComp i x p =
      x.ofLp (i + 1) * p.ofLp (i + 2) - x.ofLp (i + 2) * p.ofLp (i + 1) := by rfl

theorem angularMomentumComp_two (x p : EuclideanSpace ℝ (Fin 3)) :
    angularMomentumComp 2 x p = x.ofLp 0 * p.ofLp 1 - x.ofLp 1 * p.ofLp 0 := by
  simp [angularMomentumComp_apply]

/-- Each component of the angular momentum `x × p` is smooth on phase space. -/
theorem differentiableAt_angularMomentumComp (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (Function.uncurry (angularMomentumComp i)) (x, p) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun j ↦ innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
  have he : ∀ j y, e j y = y.ofLp j := fun j y ↦ by simp [e, EuclideanSpace.inner_single_left]
  have hf : DifferentiableAt ℝ Prod.fst (x, p) := differentiableAt_fst
  have hs : DifferentiableAt ℝ Prod.snd (x, p) := differentiableAt_snd
  have h1 := ((e (i + 1)).differentiableAt.comp (x, p) hf).fun_mul
    ((e (i + 2)).differentiableAt.comp (x, p) hs)
  have h2 := ((e (i + 2)).differentiableAt.comp (x, p) hf).fun_mul
    ((e (i + 1)).differentiableAt.comp (x, p) hs)
  simpa [Function.uncurry_def, angularMomentumComp_apply, he] using h1.fun_sub h2

private lemma hasGradientAt_angularMomentumComp_x (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y ↦ angularMomentumComp i y p)
      (p.ofLp (i + 2) • EuclideanSpace.single (i + 1) 1 -
        p.ofLp (i + 1) • EuclideanSpace.single (i + 2) 1) x :=
  hasGradientAt_toDual _ x _ fun y ↦ by
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_single_left, one_mul, angularMomentumComp_apply]; ring

private lemma hasGradientAt_angularMomentumComp_p (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun q ↦ angularMomentumComp i x q)
      (x.ofLp (i + 1) • EuclideanSpace.single (i + 2) 1 -
        x.ofLp (i + 2) • EuclideanSpace.single (i + 1) 1) p :=
  hasGradientAt_toDual _ p _ fun q ↦ by
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_single_left, one_mul, angularMomentumComp_apply]

private lemma stationaryVlasovOp_angularMomentumComp_eq (m : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (x p : EuclideanSpace ℝ (Fin 3)) :
    stationaryVlasovOp m Φ (angularMomentumComp i) x p =
      -m * (x.ofLp (i + 1) * (gradient Φ x).ofLp (i + 2) -
        x.ofLp (i + 2) * (gradient Φ x).ofLp (i + 1)) := by
  rw [stationaryVlasovOp_apply, (hasGradientAt_angularMomentumComp_x i x p).gradient,
    (hasGradientAt_angularMomentumComp_p i x p).gradient]
  simp only [inner_smul_left, inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul]
  ring

/-- In a spherically symmetric potential `Φ(y) = φ ‖y‖`, every component of the angular
momentum `x × p` is an integral of motion away from the origin. -/
theorem angularMomentum_isIntegralOfMotion {m : ℝ} (_hm : m ≠ 0)
    {φ : ℝ → ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : ∀ y, Φ y = φ ‖y‖)
    {x p : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hφ : DifferentiableAt ℝ φ ‖x‖)
    (i : Fin 3) :
    stationaryVlasovOp m Φ (angularMomentumComp i) x p = 0 := by
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert TauCeti.hasFDerivAt_norm_of_ne hx using 1; ext v; simp
  have hgradΦ : HasGradientAt (fun y ↦ φ ‖y‖) ((deriv φ ‖x‖ * ‖x‖⁻¹) • x) x := by
    simpa [Function.comp_def, smul_smul] using hφ.hasDerivAt.comp_hasGradientAt hnorm
  rw [stationaryVlasovOp_angularMomentumComp_eq, funext hΦ, hgradΦ.gradient]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- In any potential whose gradient at `x` has zero azimuthal component
`x₀ (∇Φ)_1 - x₁ (∇Φ)_0 = 0`, `L_z = x₀ p₁ - x₁ p₀` satisfies the stationary Vlasov equation. -/
theorem angularMomentumZ_isIntegralOfMotion_of_azimuthal_zero {m : ℝ} (_hm : m ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x p : EuclideanSpace ℝ (Fin 3)}
    (hazim : x.ofLp 0 * (gradient Φ x).ofLp 1 - x.ofLp 1 * (gradient Φ x).ofLp 0 = 0) :
    stationaryVlasovOp m Φ (angularMomentumComp 2) x p = 0 := by
  rw [stationaryVlasovOp_angularMomentumComp_eq]
  change -m * (x.ofLp 0 * (gradient Φ x).ofLp 1 - x.ofLp 1 * (gradient Φ x).ofLp 0) = 0
  rw [hazim, mul_zero]

/-- In an axisymmetric potential `Φ(y) = φ(y₀^2 + y₁^2, y₂)`, the `z`-component of angular
momentum `L_z(x, p) = x₀ p₁ - x₁ p₀` is an integral of motion. -/
theorem angularMomentumZ_isIntegralOfMotion {m : ℝ} (hm : m ≠ 0)
    {φ : ℝ → ℝ → ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : ∀ y, Φ y = φ (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) (y.ofLp 2))
    {x p : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2, x.ofLp 2)) :
    stationaryVlasovOp m Φ (angularMomentumComp 2) x p = 0 := by
  refine angularMomentumZ_isIntegralOfMotion_of_azimuthal_zero hm ?_
  let p0 := innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  let p1 := innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let p2 := innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hp_eval : ∀ y : EuclideanSpace ℝ (Fin 3),
      p0 y = y.ofLp 0 ∧ p1 y = y.ofLp 1 ∧ p2 y = y.ofLp 2 := fun y ↦ by
    simp [p0, p1, p2, EuclideanSpace.inner_single_left]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun y ↦ (p0 y ^ 2 + p1 y ^ 2, p2 y)
  have ha : HasFDerivAt (fun y ↦ p0 y ^ 2) ((2 * p0 x) • p0) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
  have hb : HasFDerivAt (fun y ↦ p1 y ^ 2) ((2 * p1 x) • p1) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (p1 x)).comp_hasFDerivAt x p1.hasFDerivAt
  have hcomp : HasFDerivAt Φ
      ((fderiv ℝ (Function.uncurry φ) (g x)).comp
        (((2 * p0 x) • p0 + (2 * p1 x) • p1).prod p2)) x := by
    rw [show Φ = Function.uncurry φ ∘ g from funext fun y ↦ by
        rw [hΦ y]; simp [g, (hp_eval y).1, (hp_eval y).2.1, (hp_eval y).2.2]]
    exact (by simpa [g, (hp_eval x).1, (hp_eval x).2.1, (hp_eval x).2.2] using hφ
      : DifferentiableAt ℝ (Function.uncurry φ) (g x)).hasFDerivAt.comp x
        ((ha.add hb).prodMk p2.hasFDerivAt)
  let v := x.ofLp 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) -
    x.ofLp 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hv0 : (((2 * p0 x) • p0 + (2 * p1 x) • p1).prod p2) v = 0 := by
    ext
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul, p0, p1,
        innerSL_apply_apply, v, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.single_apply, Fin.isValue]; norm_num; ring
    · simp [v, p2, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have hinner : inner ℝ (gradient Φ x) v = 0 := by
    rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, hv0, map_zero]
  simp only [v, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul] at hinner
  exact hinner

/-! ### Lemma 3.5: Stationary Maxwell--Boltzmann Distribution -/

/-- Spatial gradient of the Maxwell--Boltzmann distribution `∇_x F_E = (-β m F_E) ∇Φ(x)`. -/
theorem hasGradientAt_maxwellBoltzmann_x {A β m : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : EuclideanSpace ℝ (Fin 3)} (hΦ : DifferentiableAt ℝ Φ x) :
    HasGradientAt (fun y ↦ maxwellBoltzmann A β m Φ y p)
      ((-β * m * maxwellBoltzmann A β m Φ x p) • gradient Φ x) x := by
  have hlin : HasFDerivAt (fun y ↦ -β * (‖p‖ ^ 2 / (2 * m) + m * Φ y))
      (InnerProductSpace.toDual ℝ _ ((-β * m) • gradient Φ x)) x := by
    convert ((hasFDerivAt_const (‖p‖ ^ 2 / (2 * m)) x).add
      (hΦ.hasGradientAt.hasFDerivAt.const_mul m)).const_mul (-β) using 1
    ext v; simp; ring
  have hexp := ((Real.hasDerivAt_exp (-β * (‖p‖ ^ 2 / (2 * m) + m * Φ x))).const_mul A)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hexp.comp_hasFDerivAt x hlin using 1
  · ext y; simp [maxwellBoltzmann_apply, singleParticleEnergy_apply]
  · ext v; simp [maxwellBoltzmann_apply, singleParticleEnergy_apply]; ring

/-- Momentum gradient of the Maxwell--Boltzmann distribution `∇_p F_E = (-β / m) F_E p`. -/
theorem hasGradientAt_maxwellBoltzmann_p {A β m : ℝ} (_hm : m ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x p : EuclideanSpace ℝ (Fin 3)} :
    HasGradientAt (fun q ↦ maxwellBoltzmann A β m Φ x q)
      ((-β / m * maxwellBoltzmann A β m Φ x p) • p) p := by
  have hquad := (TauCeti.hasGradientAt_mul_norm_sq_add (-β / m) (-β * m * Φ x) p).hasFDerivAt
  have hexp := ((Real.hasDerivAt_exp ((-β / m) / 2 * ‖p‖ ^ 2 + (-β * m * Φ x))).const_mul A)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hexp.comp_hasFDerivAt p hquad using 1
  · ext q; simp only [Function.comp_apply, maxwellBoltzmann_apply, singleParticleEnergy_apply]
    congr 2; ring
  · ext v; simp [maxwellBoltzmann_apply, singleParticleEnergy_apply]; ring_nf

/-- **Lemma 3.5**: For `m ≠ 0` and differentiable `Φ` on `Ω`, the Maxwell--Boltzmann distribution
satisfies the stationary Vlasov equation on `Ω`. -/
theorem maxwellBoltzmann_satisfiesStationaryVlasov {A β m : ℝ} (hm : m ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : ∀ x ∈ Ω, DifferentiableAt ℝ Φ x) :
    SatisfiesStationaryVlasov m Ω Φ (maxwellBoltzmann A β m Φ) := by
  rw [satisfiesStationaryVlasov_iff]; intro x hx p
  rw [stationaryVlasovOp_apply, (hasGradientAt_maxwellBoltzmann_x (hΦ x hx)).gradient,
    (hasGradientAt_maxwellBoltzmann_p hm).gradient]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm p (gradient Φ x)]; field_simp [hm]; ring

/-! ### Theorem 3.6: Entropy Variation, Counterexamples, and Sharp Repair -/

/-- For `A > 0`, the Maxwell--Boltzmann distribution is strictly positive everywhere. -/
theorem maxwellBoltzmann_pos {A β m : ℝ} (hA : 0 < A) {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (x p : EuclideanSpace ℝ (Fin 3)) :
    0 < maxwellBoltzmann A β m Φ x p := by
  rw [maxwellBoltzmann_apply]; exact mul_pos hA (Real.exp_pos _)

/-- Counterexample to literal eq. (3.28) (`ISOTHERMALFINAL.tex:758`), which omits the particle
mass factor `m` in front of `∇_x Φ · ∇_p F_E`. -/
theorem thm_3_6_eq_3_28_missing_mass_counterexample :
    let m : ℝ := 2; let A : ℝ := 1; let β : ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x.ofLp 0
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let F := maxwellBoltzmann A β m Φ
    inner ℝ ((1 / m) • p) (gradient (fun y ↦ F y p) x) -
      inner ℝ (gradient Φ x) (gradient (fun q ↦ F x q) p) ≠ 0 := by
  intro m A β Φ x p F
  have hΦ := hasGradientAt_toDual (EuclideanSpace.single 0 1) x Φ
    (fun y ↦ by simp [Φ, EuclideanSpace.inner_single_left])
  rw [(hasGradientAt_maxwellBoltzmann_x (A := A) (β := β) (m := m) (p := p)
      hΦ.differentiableAt).gradient,
    (hasGradientAt_maxwellBoltzmann_p (A := A) (β := β) (m := m) (x := x) (p := p)
      (by norm_num)).gradient, hΦ.gradient]
  have hpp : inner ℝ p p = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0, one_pow]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_comm p (EuclideanSpace.single 0 1), m, A, β]
  rw [show inner ℝ (EuclideanSpace.single 0 1) p = 1 from hpp]
  nlinarith [maxwellBoltzmann_pos (A := (1 : ℝ)) (β := β) (m := m) (Φ := Φ) (by norm_num) x p]

/-- Counterexample to the literal boundary condition `F_E = 0` on `∂Ω`
(`ISOTHERMALFINAL.tex:760`): for `A > 0` and finite `Φ`, `F_E` is strictly positive everywhere,
so it cannot vanish on any nonempty boundary `frontier Ω`. -/
theorem thm_3_6_boundary_zero_counterexample {A β m : ℝ} (hA : 0 < A)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hne : (frontier Ω).Nonempty) :
    ¬ (∀ x ∈ frontier Ω, ∀ p, maxwellBoltzmann A β m Φ x p = 0) := fun hzero ↦
  let ⟨x, hx⟩ := hne
  (maxwellBoltzmann_pos hA (β := β) (m := m) (Φ := Φ) x 0).ne' (hzero x hx 0)

/-- Counterexample to `ISOTHERMALFINAL.tex:833` vs. `837`: solving the Euler--Lagrange equation
`-k_B (log F + 1) - α - β_L E = 0` gives `exp(-(1 + α/k_B)) * exp(-(β_L/k_B) E)`, which differs
from `exp(-(1 + α/k_B)) * exp(-β_L E)` whenever `k_B ≠ 1`, `β_L ≠ 0`, `E ≠ 0`. -/
theorem thm_3_6_multiplier_kB_counterexample {kB α βL E F : ℝ}
    (hkB : 0 < kB) (hkB1 : kB ≠ 1) (hβL : βL ≠ 0) (hE : E ≠ 0) (hF : 0 < F)
    (hEL : -kB * (Real.log F + 1) - α - βL * E = 0) :
    F = Real.exp (-(1 + α / kB)) * Real.exp (-(βL / kB) * E) ∧
      F ≠ Real.exp (-(1 + α / kB)) * Real.exp (-βL * E) := by
  have hlog : Real.log F = -(1 + α / kB) + -(βL / kB) * E := by
    have hmul : kB * (Real.log F + 1 + α / kB + (βL / kB) * E) = 0 := by
      have : kB * (Real.log F + 1 + α / kB + (βL / kB) * E) =
          -(-kB * (Real.log F + 1) - α - βL * E) := by field_simp [hkB.ne']; ring
      rw [this, hEL, neg_zero]
    linarith [(mul_eq_zero.mp hmul).resolve_left hkB.ne']
  have hFeq : F = Real.exp (-(1 + α / kB)) * Real.exp (-(βL / kB) * E) := by
    rw [← Real.exp_log hF, hlog, Real.exp_add]
  refine ⟨hFeq, fun heq ↦ ?_⟩
  have harg := Real.exp_injective (mul_left_cancel₀ (Real.exp_ne_zero _) (hFeq ▸ heq))
  have hfac : βL * E * (kB - 1) / kB = 0 := by
    calc βL * E * (kB - 1) / kB = (-(βL / kB) * E) - (-βL * E) := by field_simp [hkB.ne']; ring
      _ = 0 := sub_eq_zero.mpr harg
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hfac).resolve_right hkB.ne') with h | h
  · exact (mul_eq_zero.mp h).elim hβL hE
  · exact hkB1 (sub_eq_zero.mp h)

private lemma gibbs_ineq {f g : ℝ} (hf : 0 ≤ f) (hg : 0 < g) :
    f - g ≤ f * Real.log f - f * Real.log g := by
  rcases eq_or_lt_of_le hf with rfl | hfpos
  · simp; linarith
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hg hfpos)) hfpos.le
    rw [Real.log_div hg.ne' hfpos.ne'] at hmul
    have hfg : f * (g / f - 1) = g - f := by field_simp [hfpos.ne']
    linarith

/-- Sharp pointwise Euler--Lagrange characterization for the Massieu functional with physical
Lagrange multiplier `k_B * β`. -/
theorem massieu_eulerLagrange_iff_maxwellBoltzmann {kB α β m : ℝ} (hkB : 0 < kB)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x p : EuclideanSpace ℝ (Fin 3)} (hF : 0 < F x p) :
    -kB * (Real.log (F x p) + 1) - α - (kB * β) * singleParticleEnergy m Φ x p = 0 ↔
      F x p = maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ x p := by
  rw [maxwellBoltzmann_apply, ← Real.exp_add]
  have hEL : -kB * (Real.log (F x p) + 1) - α - (kB * β) * singleParticleEnergy m Φ x p =
      -kB * (Real.log (F x p) - (-(1 + α / kB) + -β * singleParticleEnergy m Φ x p)) := by
    field_simp [hkB.ne']; ring
  rw [hEL, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hkB.ne'), sub_eq_zero]
  exact ⟨fun h ↦ by rw [← Real.exp_log hF, h], fun h ↦ by rw [h, Real.log_exp]⟩

private lemma integrableOn_maxwellBoltzmann_mul_log {kB α β m : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hInt : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume)
    (hIntE : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2 *
        singleParticleEnergy m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2 *
        Real.log (maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2))
      (Ω ×ˢ Set.univ) volume := by
  let FE := maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ
  have heq : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      FE z.1 z.2 * Real.log (FE z.1 z.2)) = fun z ↦
      -(1 + α / kB) * FE z.1 z.2 - β * (FE z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) := by
    ext z; dsimp only [FE]
    rw [maxwellBoltzmann_apply, ← Real.exp_add, Real.log_exp]; ring
  rw [heq]; exact (hInt.const_mul _).sub (hIntE.const_mul _)

/-- Global entropy-variational characterization (sharp repaired Theorem 3.6): for `k_B > 0`,
`F_E = maxwellBoltzmann (exp(-(1 + α/k_B))) β m Φ` globally maximizes the Massieu functional
`massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ` over all nonnegative distributions on a measurable
domain `Ω` with integrable number, entropy, and energy. -/
theorem massieu_global_max_at_maxwellBoltzmann {kB α β m N₀ E₀ : ℝ} (hkB : 0 < kB)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF_nonneg : ∀ x ∈ Ω, ∀ p, 0 ≤ F x p)
    (hF_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F z.1 z.2) (Ω ×ˢ Set.univ) volume)
    (hF_ent : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F z.1 z.2 * Real.log (F z.1 z.2)) (Ω ×ˢ Set.univ) volume)
    (hF_en : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      F z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume)
    (hFE_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume)
    (hFE_en : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2 *
        singleParticleEnergy m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume) :
    massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ F ≤
      massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ
        (maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ) := by
  let FE := maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ
  have hFE_ent := integrableOn_maxwellBoltzmann_mul_log hFE_int hFE_en
  let Γ := Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
  let g : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun H z ↦ -kB * (H z.1 z.2 * Real.log (H z.1 z.2)) - α * H z.1 z.2 -
      (kB * β) * (H z.1 z.2 * singleParticleEnergy m Φ z.1 z.2)
  have hrew : ∀ H, IntegrableOn (fun z ↦ H z.1 z.2) Γ volume →
      IntegrableOn (fun z ↦ H z.1 z.2 * Real.log (H z.1 z.2)) Γ volume →
      IntegrableOn (fun z ↦ H z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) Γ volume →
      massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ H =
        (∫ z in Γ, g H z) + α * N₀ + (kB * β) * E₀ := fun H h1 h2 h3 ↦ by
    simp only [massieuFunctional_def, boltzmannEntropy_def, particleNumber_def,
      constrainedEnergy_def]
    have h4 := integral_sub ((h2.const_mul (-kB)).sub (h1.const_mul α)) (h3.const_mul (kB * β))
    have h5 := integral_sub (h2.const_mul (-kB)) (h1.const_mul α)
    simp only [Pi.sub_apply] at h4 h5; change ∫ z in Γ, g H z = _ at h4
    rw [h4, h5, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  rw [hrew F hF_int hF_ent hF_en, hrew FE hFE_int hFE_ent hFE_en]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine setIntegral_mono_on
    ((hF_ent.const_mul (-kB)).sub (hF_int.const_mul α) |>.sub (hF_en.const_mul (kB * β)))
    ((hFE_ent.const_mul (-kB)).sub (hFE_int.const_mul α) |>.sub (hFE_en.const_mul (kB * β)))
    (hΩ.prod MeasurableSet.univ) (fun z hz ↦ ?_)
  have hfe : 0 < FE z.1 z.2 := maxwellBoltzmann_pos (Real.exp_pos _) z.1 z.2
  have hEL := (massieu_eulerLagrange_iff_maxwellBoltzmann hkB (α := α) (β := β) (m := m)
    (Φ := Φ) hfe).mpr rfl
  have hdiff : g FE z - g F z = kB * (F z.1 z.2 * Real.log (F z.1 z.2) -
      F z.1 z.2 * Real.log (FE z.1 z.2) - (F z.1 z.2 - FE z.1 z.2)) := by
    have hsub : -α - (kB * β) * singleParticleEnergy m Φ z.1 z.2 =
        kB * (Real.log (FE z.1 z.2) + 1) := by linarith
    dsimp only [g]
    have h1 : -kB * (FE z.1 z.2 * Real.log (FE z.1 z.2)) - α * FE z.1 z.2 -
        (kB * β) * (FE z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) =
        -kB * (FE z.1 z.2 * Real.log (FE z.1 z.2)) +
          FE z.1 z.2 * (-α - (kB * β) * singleParticleEnergy m Φ z.1 z.2) := by ring
    have h2 : -kB * (F z.1 z.2 * Real.log (F z.1 z.2)) - α * F z.1 z.2 -
        (kB * β) * (F z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) =
        -kB * (F z.1 z.2 * Real.log (F z.1 z.2)) +
          F z.1 z.2 * (-α - (kB * β) * singleParticleEnergy m Φ z.1 z.2) := by ring
    rw [h1, h2, hsub]; ring
  linarith [mul_nonneg hkB.le (sub_nonneg.mpr (gibbs_ineq (hF_nonneg z.1 hz.1 z.2) hfe))]

/-- Combined statement of the sharp repaired Theorem 3.6: the variational extremizer
`F_E = maxwellBoltzmann (exp(-(1 + α/k_B))) β m Φ` solves the stationary Vlasov equation on `Ω`,
satisfies the Euler--Lagrange equation everywhere, and globally maximizes the Massieu functional. -/
theorem maxwellBoltzmann_stationary_and_maximizes_massieu {kB α β m N₀ E₀ : ℝ}
    (hkB : 0 < kB) (hm : m ≠ 0) {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : ∀ x ∈ Ω, DifferentiableAt ℝ Φ x)
    (hFE_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume)
    (hFE_en : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ z.1 z.2 *
        singleParticleEnergy m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume) :
    let FE := maxwellBoltzmann (Real.exp (-(1 + α / kB))) β m Φ
    SatisfiesStationaryVlasov m Ω Φ FE ∧
      (∀ x p, -kB * (Real.log (FE x p) + 1) - α -
        (kB * β) * singleParticleEnergy m Φ x p = 0) ∧
      (∀ F, (∀ x ∈ Ω, ∀ p, 0 ≤ F x p) →
        IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          F z.1 z.2) (Ω ×ˢ Set.univ) volume →
        IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          F z.1 z.2 * Real.log (F z.1 z.2)) (Ω ×ˢ Set.univ) volume →
        IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          F z.1 z.2 * singleParticleEnergy m Φ z.1 z.2) (Ω ×ˢ Set.univ) volume →
        massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ F ≤
          massieuFunctional kB α (kB * β) m N₀ E₀ Ω Φ FE) :=
  ⟨maxwellBoltzmann_satisfiesStationaryVlasov hm hΦ,
    fun x p ↦ (massieu_eulerLagrange_iff_maxwellBoltzmann hkB
      (maxwellBoltzmann_pos (Real.exp_pos _) x p)).mpr rfl,
    fun _ h1 h2 h3 h4 ↦ massieu_global_max_at_maxwellBoltzmann hkB hΩ h1 h2 h3 h4 hFE_int hFE_en⟩

/-! ### Corollary 3.7: Mean Kinetic Energy per Particle -/

/-- **Corollary 3.7**: For `A > 0`, `β > 0`, `m > 0`, the mean kinetic energy per particle in
the Maxwell--Boltzmann distribution equals `3 / (2 β)`. -/
theorem maxwellBoltzmann_meanKineticEnergy {A β m : ℝ} (hA : 0 < A) (hβ : 0 < β) (hm : 0 < m)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∫ p : EuclideanSpace ℝ (Fin 3),
        (‖p‖ ^ 2 / (2 * m)) * maxwellBoltzmann A β m Φ x p) /
      (∫ p : EuclideanSpace ℝ (Fin 3), maxwellBoltzmann A β m Φ x p) = 3 / (2 * β) := by
  let a : ℝ := β / (2 * m); have ha : 0 < a := div_pos hβ (mul_pos zero_lt_two hm)
  let c : ℝ := A * Real.exp (-β * m * Φ x); have hc : 0 < c := mul_pos hA (Real.exp_pos _)
  have hfac : ∀ p : EuclideanSpace ℝ (Fin 3),
      maxwellBoltzmann A β m Φ x p = c * Real.exp (-a * ‖p‖ ^ 2) := fun p ↦ by
    simp only [maxwellBoltzmann_apply, singleParticleEnergy_apply, c, a]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hnum : ∀ p : EuclideanSpace ℝ (Fin 3),
      (‖p‖ ^ 2 / (2 * m)) * maxwellBoltzmann A β m Φ x p =
        (c / (2 * m)) * (‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) := fun p ↦ by rw [hfac p]; ring
  simp_rw [hnum, hfac]
  rw [integral_const_mul, integral_const_mul, integral_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha,
    integral_exp_neg_mul_norm_sq_R3 ha]
  have hpi_ne : (Real.pi / a) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _).ne'
  dsimp only [a]; field_simp [hpi_ne, hc.ne', hm.ne', hβ.ne', ha.ne']

/-! ### Lemma 3.8: Temperature Identification and Poisson--Boltzmann Equation -/

/-- **Lemma 3.8 (equipartition)**: equating `3 / (2 β)` with `(3 / 2) k_B T` yields
`β = 1 / (k_B T)`. -/
theorem beta_eq_inv_kB_T {β kB T : ℝ} (hβ : 0 < β) (hkB : 0 < kB) (hT : 0 < T)
    (heq : 3 / (2 * β) = (3 / 2 : ℝ) * kB * T) : β = 1 / (kB * T) := by
  field_simp [hβ.ne', hkB.ne', hT.ne'] at heq ⊢; nlinarith

/-- **Lemma 3.8 (spatial density)**: integrating the Maxwell--Boltzmann distribution over
momentum yields `ρ(x) = A (2 π m / β)^(3/2) exp(-β m Φ(x))`. -/
theorem maxwellBoltzmann_spatialPhaseDensity_eq {A β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialPhaseDensity (maxwellBoltzmann A β m Φ) x =
      (A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2)) * Real.exp (-β * m * Φ x) := by
  let a : ℝ := β / (2 * m); have ha : 0 < a := div_pos hβ (mul_pos zero_lt_two hm)
  have hfac : ∀ p : EuclideanSpace ℝ (Fin 3), maxwellBoltzmann A β m Φ x p =
      (A * Real.exp (-β * m * Φ x)) * Real.exp (-a * ‖p‖ ^ 2) := fun p ↦ by
    simp only [maxwellBoltzmann_apply, singleParticleEnergy_apply, a]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [spatialPhaseDensity_apply, hfac, integral_const_mul, integral_exp_neg_mul_norm_sq_R3 ha]
  rw [show Real.pi / a = 2 * Real.pi * m / β from by dsimp only [a]; field_simp [hβ.ne', hm.ne']]
  ring

/-- **Lemma 3.8 (Poisson--Boltzmann equation)**: substituting `β = 1 / (k_B T)` into Poisson's
equation yields `ΔΦ(x) = 4 π G A (2 π m k_B T)^(3/2) exp(-m Φ(x) / (k_B T))`. -/
theorem poissonBoltzmann_of_maxwellBoltzmann {A kB T G m : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hP : SatisfiesPoisson G Ω
      (spatialPhaseDensity (maxwellBoltzmann A (1 / (kB * T)) m Φ)) Φ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    Laplacian.laplacian Φ x =
      4 * Real.pi * G * (A * (2 * Real.pi * m * kB * T) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(m * Φ x / (kB * T))) := by
  have hβ : 0 < 1 / (kB * T) := div_pos zero_lt_one (mul_pos hkB hT)
  rw [(satisfiesPoisson_iff _ _ _ _).mp hP x hx, maxwellBoltzmann_spatialPhaseDensity_eq hβ hm,
    show 2 * Real.pi * m / (1 / (kB * T)) = 2 * Real.pi * m * kB * T by
      field_simp [hkB.ne', hT.ne'],
    show -(1 / (kB * T)) * m * Φ x = -(m * Φ x / (kB * T)) by field_simp [hkB.ne', hT.ne']]
  ring

/-! ### Subsection 3.1: Second Variation of Boltzmann Entropy and Density-Only Reduction -/

/-- First and second derivatives of the Boltzmann entropy integrand
`ε ↦ -k_B (f + ε δ) log (f + ε δ)` at `ε = 0` for `f > 0`. -/
theorem secondDeriv_boltzmannIntegrand {kB f δ : ℝ} (hf : 0 < f) :
    HasDerivAt (fun ε ↦ -kB * (f + ε * δ) * Real.log (f + ε * δ))
      (-kB * δ * (Real.log f + 1)) 0 ∧
    HasDerivAt (fun ε ↦ deriv (fun s ↦ -kB * (f + s * δ) * Real.log (f + s * δ)) ε)
      (-kB * δ ^ 2 / f) 0 ∧
    deriv (deriv (fun s ↦ -kB * (f + s * δ) * Real.log (f + s * δ))) 0 = -kB * δ ^ 2 / f := by
  have hlin : ∀ ε : ℝ, HasDerivAt (fun s : ℝ ↦ f + s * δ) δ ε := fun ε ↦ by
    simpa using ((hasDerivAt_id ε).mul_const δ).const_add f
  have hpt : ∀ ε : ℝ, 0 < f + ε * δ →
      HasDerivAt (fun s ↦ -kB * (f + s * δ) * Real.log (f + s * δ))
        (-kB * δ * (Real.log (f + ε * δ) + 1)) ε := fun ε hpos ↦ by
    refine (((hlin ε).const_mul (-kB)).mul ((hlin ε).log hpos.ne')).congr_deriv ?_
    have : (f + ε * δ) / (f + ε * δ) = 1 := div_self hpos.ne'
    calc (-kB * δ) * Real.log (f + ε * δ) + (-kB * (f + ε * δ)) * (δ / (f + ε * δ))
        = -kB * δ * Real.log (f + ε * δ) + (-kB * δ) * ((f + ε * δ) / (f + ε * δ)) := by ring
      _ = -kB * δ * (Real.log (f + ε * δ) + 1) := by rw [this, mul_one]; ring
  have hopen : IsOpen {ε : ℝ | 0 < f + ε * δ} := isOpen_lt continuous_const (by fun_prop)
  have hev : deriv (fun s ↦ -kB * (f + s * δ) * Real.log (f + s * δ)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ -kB * δ * (Real.log (f + ε * δ) + 1) := by
    filter_upwards [hopen.mem_nhds (by simpa using hf)] with ε hε; exact (hpt ε hε).deriv
  have hsec_rhs : HasDerivAt (fun ε ↦ -kB * δ * (Real.log (f + ε * δ) + 1))
      (-kB * δ ^ 2 / f) 0 := by
    convert (((hlin 0).log (by simpa using hf.ne')).add_const 1).const_mul (-kB * δ) using 1
    simp; field_simp [hf.ne']
  have hsec := hsec_rhs.congr_of_eventuallyEq hev
  exact ⟨by simpa using hpt 0 (by simpa using hf), hsec, hsec.deriv⟩

/-- **Subsection 3.1 (Cauchy--Schwarz reduction)**: for `f > 0` integrable on `ℝ^3` and
perturbation `δf`, `(∫ δf)^2 ≤ (∫ (δf)^2 / f) (∫ f)`, with equality attained by the
density-only perturbation `δf_hat = ((∫ δf) / (∫ f)) f`. -/
theorem secondVariation_density_cauchySchwarz
    {f δf : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_pos : ∀ p, 0 < f p) (hf_int : Integrable f)
    (hδ_int : Integrable δf) (hquad_int : Integrable (fun p ↦ (δf p) ^ 2 / f p)) :
    (∫ p, δf p) ^ 2 ≤ (∫ p, (δf p) ^ 2 / f p) * (∫ p, f p) ∧
    let δf_hat : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ ((∫ q, δf q) / (∫ q, f q)) * f p
    (∫ p, δf_hat p) = (∫ p, δf p) ∧
      (∫ p, δf_hat p) ^ 2 = (∫ p, (δf_hat p) ^ 2 / f p) * (∫ p, f p) ∧
      (∫ p, (δf_hat p) ^ 2 / f p) ≤ (∫ p, (δf p) ^ 2 / f p) := by
  let A := ∫ p, (δf p) ^ 2 / f p; let B := ∫ p, δf p; let C := ∫ p, f p
  have hC_pos : 0 < C := by
    refine (integral_pos_iff_support_of_nonneg (fun p ↦ (hf_pos p).le) hf_int).mpr ?_
    rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun p ↦ (hf_pos p).ne']
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono (Set.subset_univ _))
  have hquad_t : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnonneg : ∀ p, 0 ≤ ((δf p) ^ 2 / f p - 2 * t * δf p) + t ^ 2 * f p := fun p ↦ by
      rw [show ((δf p) ^ 2 / f p - 2 * t * δf p) + t ^ 2 * f p =
          (δf p - t * f p) ^ 2 / f p by field_simp [(hf_pos p).ne']; ring]
      exact div_nonneg (sq_nonneg _) (hf_pos p).le
    have h0 : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin 3),
        ((δf p) ^ 2 / f p - 2 * t * δf p) + t ^ 2 * f p := integral_nonneg hnonneg
    have hadd := integral_add (hquad_int.sub (hδ_int.const_mul (2 * t))) (hf_int.const_mul (t ^ 2))
    have hsub := integral_sub hquad_int (hδ_int.const_mul (2 * t))
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
    simpa [A, B, C, mul_assoc] using h0
  have hCS : B ^ 2 ≤ A * C := by
    have ht := hquad_t (B / C)
    rwa [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C by
      field_simp [hC_pos.ne']; ring, sub_nonneg, div_le_iff₀ hC_pos] at ht
  refine ⟨hCS, ?_⟩; dsimp only
  let δf_hat : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ (B / C) * f p
  have hhat_int : ∫ p, δf_hat p = B := by
    simp only [δf_hat, integral_const_mul]; exact div_mul_cancel₀ B hC_pos.ne'
  have hhat_quad : ∫ p, (δf_hat p) ^ 2 / f p = (B / C) ^ 2 * C := by
    rw [show (fun p ↦ (δf_hat p) ^ 2 / f p) = fun p ↦ (B / C) ^ 2 * f p from funext fun p ↦ by
        simp only [δf_hat]; field_simp [(hf_pos p).ne'], integral_const_mul]
  have heq : (∫ p, δf_hat p) ^ 2 = (∫ p, (δf_hat p) ^ 2 / f p) * C := by
    rw [hhat_int, hhat_quad]; field_simp [hC_pos.ne']
  exact ⟨hhat_int, heq, le_of_mul_le_mul_right (by rw [← heq, hhat_int]; exact hCS) hC_pos⟩

/-- Specialization of `secondVariation_density_cauchySchwarz` to the Maxwell--Boltzmann
equilibrium `F_MB` and its spatial density `ρ(x) = ∫ F_MB(x, p) d^3p`. -/
theorem secondVariation_maxwellBoltzmann_cauchySchwarz {A β m : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hm : 0 < m)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (x : EuclideanSpace ℝ (Fin 3))
    {δF : EuclideanSpace ℝ (Fin 3) → ℝ} (hδ_int : Integrable δF)
    (hquad_int : Integrable (fun p ↦ (δF p) ^ 2 / maxwellBoltzmann A β m Φ x p)) :
    let FMB := maxwellBoltzmann A β m Φ x
    let ρx := spatialPhaseDensity (maxwellBoltzmann A β m Φ) x
    let δρx := ∫ p, δF p
    let δF_hat : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ (δρx / ρx) * FMB p
    δρx ^ 2 / ρx ≤ ∫ p, (δF p) ^ 2 / FMB p ∧
      (∫ p, δF_hat p) = δρx ∧ (∫ p, (δF_hat p) ^ 2 / FMB p) = δρx ^ 2 / ρx := by
  have ha : 0 < β / (2 * m) := div_pos hβ (mul_pos zero_lt_two hm)
  have hf_int : Integrable (maxwellBoltzmann A β m Φ x) := by
    rw [show maxwellBoltzmann A β m Φ x = fun p ↦
        (A * Real.exp (-β * m * Φ x)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) from funext fun p ↦ by
      simp only [maxwellBoltzmann_apply, singleParticleEnergy_apply]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact (integrable_exp_neg_mul_norm_sq_R3 ha).const_mul _
  have hρ_pos : 0 < spatialPhaseDensity (maxwellBoltzmann A β m Φ) x := by
    rw [maxwellBoltzmann_spatialPhaseDensity_eq hβ hm Φ x]
    exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos
      (div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hm) hβ) _)) (Real.exp_pos _)
  have hcs := secondVariation_density_cauchySchwarz
    (fun p ↦ maxwellBoltzmann_pos hA x p) hf_int hδ_int hquad_int
  dsimp only
  simp only [spatialPhaseDensity_apply] at hρ_pos ⊢
  refine ⟨(div_le_iff₀ hρ_pos).mpr hcs.1, hcs.2.1, ?_⟩
  exact eq_div_of_mul_eq hρ_pos.ne' (by rw [← hcs.2.2.1, hcs.2.1])

/-! ### Theorem 3.9: Dimensionless Emden--Chandrasekhar Equation -/

/-- If a radial function `Φ(y) = φ ‖y‖` is differentiable at the origin and `φ` is differentiable
at `0`, then `φ'(0) = 0`. -/
theorem radial_deriv_zero_of_differentiableAt_zero {φ : ℝ → ℝ}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : ∀ y, Φ y = φ ‖y‖)
    (hΦ0 : DifferentiableAt ℝ Φ 0) (hφ0 : DifferentiableAt ℝ φ 0) :
    deriv φ 0 = 0 := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
  let g : ℝ → ℝ := fun t ↦ Φ (t • v)
  have hg_line : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hΦ0' : DifferentiableAt ℝ Φ ((0 : ℝ) • v) := by simpa using hΦ0
  have hg_deriv : HasDerivAt g (fderiv ℝ Φ 0 v) 0 := by
    simpa [g, Function.comp_def] using hΦ0'.hasFDerivAt.comp_hasDerivAt 0 hg_line
  have hg_neg : HasDerivAt (fun t ↦ g (-t)) (-(fderiv ℝ Φ 0 v)) 0 := by
    have hg0 : HasDerivAt g (fderiv ℝ Φ 0 v) (-0) := by rwa [neg_zero]
    simpa [Function.comp_def] using hg0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [show (fun t ↦ g (-t)) = g from funext fun t ↦ by
    simp only [g, hΦ, norm_smul, Real.norm_eq_abs, abs_neg]] at hg_neg
  have hv0 : fderiv ℝ Φ 0 v = 0 := by have hu := hg_deriv.unique hg_neg; linarith
  rw [hv0] at hg_deriv
  have heq_Ici : Set.EqOn g φ (Set.Ici 0) := fun t ht ↦ by
    simp only [g, hΦ, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv, mul_one]
  exact ((hφ0.hasDerivAt.hasDerivWithinAt.congr heq_Ici
    (heq_Ici self_mem_Ici)).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hg_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- **Theorem 3.9**: Starting from a spherically symmetric Maxwell--Boltzmann phase-space mass
density `F_E` solving Poisson's equation `ΔΦ = 4 π G ρ` away from `0` with `Φ(x) = φ ‖x‖`
and `β = 1 / (k_B T)`, the rescaled dimensionless potential `Ψ(ξ) = β m (φ(r₀ ξ) - φ(0))`
satisfies the Emden--Chandrasekhar equation `(1 / ξ^2) d/dξ (ξ^2 dΨ/dξ) = exp(-Ψ(ξ))` for all
`ξ > 0`, with central boundary conditions `Ψ(0) = 0` and `Ψ'(0) = 0`. -/
theorem emdenChandrasekhar_of_maxwellBoltzmann_poisson {A kB T G m : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < G) (hm : 0 < m)
    {φ : ℝ → ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : ∀ x, Φ x = φ ‖x‖)
    (hφ : ContDiff ℝ 2 φ) (hΦ0 : DifferentiableAt ℝ Φ 0)
    (hP : SatisfiesPoisson G {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}
      (spatialPhaseDensity (maxwellBoltzmann A (1 / (kB * T)) m Φ)) Φ) :
    let β := 1 / (kB * T)
    let ρ := spatialPhaseDensity (maxwellBoltzmann A β m Φ)
    let ρc := ρ 0
    let r₀ := Real.sqrt (kB * T / (4 * Real.pi * G * m * ρc))
    let Ψ : ℝ → ℝ := fun ξ ↦ β * m * (φ (r₀ * ξ) - φ 0)
    (∀ ξ > 0, (1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ = Real.exp (-Ψ ξ)) ∧
      Ψ 0 = 0 ∧ deriv Ψ 0 = 0 := by
  intro β ρ ρc r₀ Ψ
  have hβ : 0 < β := div_pos zero_lt_one (mul_pos hkB hT)
  let ρ₀ := A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2)
  have hρ₀ : 0 < ρ₀ := mul_pos hA (Real.rpow_pos_of_pos
    (div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hm) hβ) _)
  have hρ_eq : ∀ x, ρ x = ρ₀ * Real.exp (-β * m * Φ x) := fun x ↦
    maxwellBoltzmann_spatialPhaseDensity_eq hβ hm Φ x
  have hρc_eq : ρc = ρ₀ * Real.exp (-β * m * φ 0) := by simp only [ρc, hρ_eq 0, hΦ 0, norm_zero]
  have hρc_pos : 0 < ρc := by rw [hρc_eq]; exact mul_pos hρ₀ (Real.exp_pos _)
  have hden_pos : 0 < 4 * Real.pi * G * m * ρc :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hG) hm) hρc_pos
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (mul_pos hkB hT) hden_pos)
  have hscale : 4 * Real.pi * G * ρc = 1 / (β * m * r₀ ^ 2) := by
    rw [Real.sq_sqrt (div_pos (mul_pos hkB hT) hden_pos).le]; dsimp only [β]
    field_simp [hkB.ne', hT.ne', hG.ne', hm.ne', hρc_pos.ne', Real.pi_pos.ne']
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.deriv'.differentiable one_ne_zero
  have hΨ_deriv : ∀ s : ℝ, deriv Ψ s = β * m * r₀ * deriv φ (r₀ * s) := fun s ↦ by
    have hs : HasDerivAt (fun u ↦ r₀ * u) r₀ s := by simpa using (hasDerivAt_id s).const_mul r₀
    have hd := (((hφ_diff (r₀ * s)).hasDerivAt.comp s hs).sub_const (φ 0)).const_mul (β * m)
    rw [show (fun s ↦ β * m * ((φ ∘ fun u ↦ r₀ * u) s - φ 0)) = Ψ from rfl] at hd
    rw [hd.deriv]; ring
  have hΨ_inner : ∀ ξ : ℝ, deriv (fun s ↦ s ^ 2 * deriv Ψ s) ξ =
      2 * ξ * (β * m * r₀ * deriv φ (r₀ * ξ)) +
        ξ ^ 2 * (β * m * r₀ ^ 2 * deriv (deriv φ) (r₀ * ξ)) := fun ξ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
    have hs : HasDerivAt (fun u ↦ r₀ * u) r₀ ξ := by simpa using (hasDerivAt_id ξ).const_mul r₀
    have h2 := ((hφ'_diff (r₀ * ξ)).hasDerivAt.comp ξ hs).const_mul (β * m * r₀)
    have hm' : HasDerivAt (fun s ↦ s ^ 2 * deriv Ψ s)
        (2 * ξ * (β * m * r₀ * deriv φ (r₀ * ξ)) +
          ξ ^ 2 * (β * m * r₀ ^ 2 * deriv (deriv φ) (r₀ * ξ))) ξ := by
      convert h1.mul h2 using 1
      · ext s; simp [hΨ_deriv s]
      · dsimp only [Function.comp_def]; ring
    exact hm'.deriv
  refine ⟨fun ξ hξ ↦ ?_, by simp [Ψ], ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 3) := (r₀ * ξ) • e₀
    have hx_norm : ‖x‖ = r₀ * ξ := by
      simp [x, e₀, norm_smul, Real.norm_of_nonneg (mul_pos hr₀_pos hξ).le,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact (mul_pos hr₀_pos hξ).ne')
    have hlap : Laplacian.laplacian Φ x =
        deriv (deriv φ) (r₀ * ξ) + 2 * deriv φ (r₀ * ξ) / (r₀ * ξ) := by
      rw [funext hΦ, (hφ.contDiffAt (x := ‖x‖)).laplacian_comp_norm hx_ne, hx_norm,
        finrank_euclideanSpace_fin]
      norm_num
    have hpoisson := (satisfiesPoisson_iff _ _ _ _).mp hP x hx_ne
    have hρx : ρ x = ρc * Real.exp (-Ψ ξ) := by
      rw [hρ_eq x, hΦ x, hx_norm, hρc_eq]; dsimp only [ρ₀]
      rw [mul_assoc (A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2)), ← Real.exp_add]
      congr 2; dsimp only [Ψ]; ring
    have hpoisson' : deriv (deriv φ) (r₀ * ξ) + 2 * deriv φ (r₀ * ξ) / (r₀ * ξ) =
        (1 / (β * m * r₀ ^ 2)) * Real.exp (-Ψ ξ) := by
      rw [← hlap, hpoisson]
      change 4 * Real.pi * G * ρ x = _
      rw [hρx, ← mul_assoc, hscale]
    rw [hΨ_inner ξ]
    calc (1 / ξ ^ 2) * (2 * ξ * (β * m * r₀ * deriv φ (r₀ * ξ)) +
            ξ ^ 2 * (β * m * r₀ ^ 2 * deriv (deriv φ) (r₀ * ξ)))
        = (β * m * r₀ ^ 2) *
            (deriv (deriv φ) (r₀ * ξ) + 2 * deriv φ (r₀ * ξ) / (r₀ * ξ)) := by
          field_simp [hξ.ne', hr₀_pos.ne']; ring
      _ = (β * m * r₀ ^ 2) * ((1 / (β * m * r₀ ^ 2)) * Real.exp (-Ψ ξ)) := by rw [hpoisson']
      _ = Real.exp (-Ψ ξ) := by field_simp [hβ.ne', hm.ne', hr₀_pos.ne']
  · rw [hΨ_deriv 0, mul_zero, radial_deriv_zero_of_differentiableAt_zero hΦ hΦ0 (hφ_diff 0),
      mul_zero]

end

end Papers.arxiv_2511_08814
