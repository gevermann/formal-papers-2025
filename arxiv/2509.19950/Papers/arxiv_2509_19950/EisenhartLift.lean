module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2509_19950.StackelLift
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Lorentzian Eisenhart Lift, Bargmann–Eisenhart Wave Metric, and Symplectic Reduction

This module formalizes the Lorentzian Eisenhart lift and Bargmann–Eisenhart wave metric together
with the Eisenhart–Lichnerowicz symplectic reduction and conservation laws for lifted polynomial
integrals under standard Lean axioms.

## Main declarations

* `magneticHamiltonian`, `lorentzianEisenhartHamiltonian`, `bargmannEisenhartMatrix`,
  `bargmannEisenhartInvMatrix`, `bargmannEisenhartMetric`: time-dependent electromagnetic
  Hamiltonian, Lorentzian Eisenhart lift, Bargmann–Eisenhart wave matrix/inverse, geodesic
  Hamiltonian identity, and smooth nondegenerate metric on `ℝⁿ⁺²`.
* `poissonBracket_lorentzianEisenhart_nullP_eq_zero`, `poissonBracket_lorLiftedPolynomialIntegral`,
  `eisenhartLichnerowicz_reduction`: conservation of `p_u`, lifted polynomial integrals in
  involution, and Eisenhart–Lichnerowicz trajectory reduction.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:3.1}` (`\ref{eq:3.1}`, `\ref{eq:Lor lift}`,
  `\ref{eq:3.3}`).
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff InnerProductSpace Gradient Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_19950

/-! ### 1. Lorentzian Eisenhart lift, Bargmann–Eisenhart wave, and reduction -/

/-- Homogeneous quadratic-in-momenta kinetic term `H^{(2)}` of a time-dependent electromagnetic
Hamiltonian on `PhaseSpace n`. -/
def magneticHamiltonianDeg2 {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : PhaseSpace n) : ℝ :=
  (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * x.2 i * x.2 j

/-- Unfolding lemma for `magneticHamiltonianDeg2`. -/
theorem magneticHamiltonianDeg2_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    magneticHamiltonianDeg2 gInv t =
      fun x ↦ (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * x.2 i * x.2 j := by rfl

/-- Pointwise evaluation of `magneticHamiltonianDeg2`. -/
@[simp]
theorem magneticHamiltonianDeg2_apply {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : PhaseSpace n) :
    magneticHamiltonianDeg2 gInv t x =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * x.2 i * x.2 j := by rfl

/-- Homogeneous linear-in-momenta magnetic term `H^{(1)}` at charge `e` and time `t`. -/
def magneticHamiltonianDeg1 {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (e t : ℝ) (x : PhaseSpace n) : ℝ :=
  -(e / 2) * ∑ i : Fin n, ∑ j : Fin n,
    gInv x.1 t i j * (x.2 i * A x.1 t j + A x.1 t i * x.2 j)

/-- Unfolding lemma for `magneticHamiltonianDeg1`. -/
theorem magneticHamiltonianDeg1_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ) (e t : ℝ) :
    magneticHamiltonianDeg1 gInv A e t = fun x ↦
      -(e / 2) * ∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i * A x.1 t j + A x.1 t i * x.2 j) := by rfl

/-- Pointwise evaluation of `magneticHamiltonianDeg1`. -/
@[simp]
theorem magneticHamiltonianDeg1_apply {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ) (e t : ℝ) (x : PhaseSpace n) :
    magneticHamiltonianDeg1 gInv A e t x =
      -(e / 2) * ∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i * A x.1 t j + A x.1 t i * x.2 j) := by rfl

/-- Momentum-independent potential term `H^{(0)}` at charge `e` and time `t`. -/
def magneticHamiltonianDeg0 {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (e t : ℝ) (x : PhaseSpace n) : ℝ :=
  (e ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * A x.1 t i * A x.1 t j) +
    e ^ 2 * V x.1 t

/-- Unfolding lemma for `magneticHamiltonianDeg0`. -/
theorem magneticHamiltonianDeg0_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (e t : ℝ) :
    magneticHamiltonianDeg0 gInv A V e t = fun x ↦
      (e ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * A x.1 t i * A x.1 t j) +
        e ^ 2 * V x.1 t := by rfl

/-- Pointwise evaluation of `magneticHamiltonianDeg0`. -/
@[simp]
theorem magneticHamiltonianDeg0_apply {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (e t : ℝ) (x : PhaseSpace n) :
    magneticHamiltonianDeg0 gInv A V e t x =
      (e ^ 2 / 2) * (∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * A x.1 t i * A x.1 t j) +
        e ^ 2 * V x.1 t := by rfl

/-- Time-dependent electromagnetic Hamiltonian with contravariant metric `gInv`, vector potential
`A`, scalar potential `V`, and coupling charge `e`. -/
def magneticHamiltonian {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (e t : ℝ) (x : PhaseSpace n) : ℝ :=
  (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
    gInv x.1 t i j * (x.2 i - e * A x.1 t i) * (x.2 j - e * A x.1 t j) + e ^ 2 * V x.1 t

/-- Unfolding lemma for `magneticHamiltonian`. -/
theorem magneticHamiltonian_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (e t : ℝ) :
    magneticHamiltonian gInv A V e t = fun x ↦
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i - e * A x.1 t i) * (x.2 j - e * A x.1 t j) +
        e ^ 2 * V x.1 t := by rfl

/-- Pointwise evaluation of `magneticHamiltonian`. -/
@[simp]
theorem magneticHamiltonian_apply {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (e t : ℝ) (x : PhaseSpace n) :
    magneticHamiltonian gInv A V e t x =
      (1 / 2) * ∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i - e * A x.1 t i) * (x.2 j - e * A x.1 t j) +
        e ^ 2 * V x.1 t := by rfl

/-- Polynomial degree decomposition `H = H^{(2)} + H^{(1)} + H^{(0)}` in the momenta. -/
theorem magneticHamiltonian_eq_deg2_add_deg1_add_deg0 {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (e t : ℝ) (x : PhaseSpace n) :
    magneticHamiltonian gInv A V e t x =
      magneticHamiltonianDeg2 gInv t x + magneticHamiltonianDeg1 gInv A e t x +
        magneticHamiltonianDeg0 gInv A V e t x := by
  simp only [magneticHamiltonian_apply, magneticHamiltonianDeg2_apply,
    magneticHamiltonianDeg1_apply, magneticHamiltonianDeg0_apply]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i - e * A x.1 t i) * (x.2 j - e * A x.1 t j)) =
      (∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * x.2 i * x.2 j) -
      e * (∑ i : Fin n, ∑ j : Fin n,
        gInv x.1 t i j * (x.2 i * A x.1 t j + A x.1 t i * x.2 j)) +
      e ^ 2 * (∑ i : Fin n, ∑ j : Fin n, gInv x.1 t i j * A x.1 t i * A x.1 t j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- Spatial coordinate index `i ↦ i` inside Lorentzian extended configuration space `Fin (n + 2)`.
-/
def lorSpatialIdx {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  i.castSucc.castSucc

/-- Time coordinate index `t` (`n`) inside Lorentzian extended configuration space `Fin (n + 2)`. -/
def lorTimeIdx (n : ℕ) : Fin (n + 2) :=
  (Fin.last n).castSucc

/-- Null coordinate index `u` (`n + 1`) inside Lorentzian extended configuration space
`Fin (n + 2)`. -/
def lorNullIdx (n : ℕ) : Fin (n + 2) :=
  Fin.last (n + 1)

/-- Base spatial configuration vector `q ∈ ℝⁿ` extracted from `q' ∈ ℝⁿ⁺²`. -/
def lorBaseQ {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ q (lorSpatialIdx i)

/-- Base phase-space point `(q, p) ∈ PhaseSpace n` extracted from `x ∈ PhaseSpace (n + 2)`. -/
def lorBasePhase {n : ℕ} (x : PhaseSpace (n + 2)) : PhaseSpace n :=
  dropLastPhase (dropLastPhase x)

/-- Embedding of `(x, t, u, p_t, p_u)` into Lorentzian extended phase space `PhaseSpace (n + 2)`.
-/
def lorExtendPhase {n : ℕ} (x : PhaseSpace n) (t u pt pu : ℝ) : PhaseSpace (n + 2) :=
  extendPhase (extendPhase x t pt) u pu

/-- Pointwise evaluation of `lorBaseQ`. -/
@[simp]
theorem lorBaseQ_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 2))) (i : Fin n) :
    lorBaseQ q i = q (lorSpatialIdx i) := by rfl

/-- First component of `lorBasePhase`. -/
@[simp]
theorem lorBasePhase_fst {n : ℕ} (x : PhaseSpace (n + 2)) :
    (lorBasePhase x).1 = lorBaseQ x.1 := by
  ext i
  simp [lorBasePhase, lorSpatialIdx]

/-- Second component of `lorBasePhase` on index `i`. -/
@[simp]
theorem lorBasePhase_snd_apply {n : ℕ} (x : PhaseSpace (n + 2)) (i : Fin n) :
    (lorBasePhase x).2 i = x.2 (lorSpatialIdx i) := by
  simp [lorBasePhase, lorSpatialIdx]

/-- Projecting `lorExtendPhase` recovers the base phase-space point. -/
@[simp]
theorem lorBasePhase_lorExtendPhase {n : ℕ} (x : PhaseSpace n) (t u pt pu : ℝ) :
    lorBasePhase (lorExtendPhase x t u pt pu) = x := by
  simp [lorBasePhase, lorExtendPhase]

private theorem sum_fin_succ_succ {n : ℕ} (F : Fin (n + 2) → ℝ) :
    (∑ μ : Fin (n + 2), F μ) =
      (∑ i : Fin n, F (lorSpatialIdx i)) + F (lorTimeIdx n) + F (lorNullIdx n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- Decomposition of the extended symplectic form `ω' = ω + dp_t ∧ dt + dp_u ∧ du` on
`PhaseSpace (n + 2)`. -/
theorem eval₂_paperOmega_lorExtended {n : ℕ} (x v w : PhaseSpace (n + 2)) :
    TauCeti.SmoothBundleForm.eval₂ (paperOmega (n + 2)) x v w =
      TauCeti.SmoothBundleForm.eval₂ (paperOmega n) (lorBasePhase x)
          (lorBasePhase v) (lorBasePhase w) +
        (v.2 (lorTimeIdx n) * w.1 (lorTimeIdx n) - w.2 (lorTimeIdx n) * v.1 (lorTimeIdx n)) +
        (v.2 (lorNullIdx n) * w.1 (lorNullIdx n) - w.2 (lorNullIdx n) * v.1 (lorNullIdx n)) := by
  have hneg : ∀ (m : ℕ) (p u z : PhaseSpace m),
      TauCeti.SmoothBundleForm.eval₂ (paperOmega m) p u z =
        -TauCeti.SmoothBundleForm.eval₂ (stdOmega m) p u z := by
    intro m p u z
    rw [paperOmega_def]
    exact TauCeti.SmoothBundleForm.eval₂_neg (stdOmega m) p u z
  rw [hneg, hneg, stdOmega_def, stdOmega_def, TauCeti.SymplecticForm.constSmooth_apply,
    TauCeti.SymplecticForm.constSmooth_apply, TauCeti.stdSymplecticForm_apply,
    TauCeti.stdSymplecticForm_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_succ_succ, sum_fin_succ_succ]
  simp only [lorBasePhase_fst, lorBaseQ_apply, lorBasePhase_snd_apply]
  ring

/-- The Lorentzian Eisenhart lifted Hamiltonian `H^L` on `PhaseSpace (n + 2)`. -/
def lorentzianEisenhartHamiltonian {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : PhaseSpace (n + 2)) : ℝ :=
  let q := lorBaseQ x.1
  let t := x.1 (lorTimeIdx n)
  let pt := x.2 (lorTimeIdx n)
  let pu := x.2 (lorNullIdx n)
  (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
    gInv q t i j * (x.2 (lorSpatialIdx i) - pu * A q t i) *
      (x.2 (lorSpatialIdx j) - pu * A q t j)) +
    pu ^ 2 * V q t + pt * pu

/-- Unfolding lemma for `lorentzianEisenhartHamiltonian`. -/
theorem lorentzianEisenhartHamiltonian_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    lorentzianEisenhartHamiltonian gInv A V = fun x ↦
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
        gInv (lorBaseQ x.1) (x.1 (lorTimeIdx n)) i j *
          (x.2 (lorSpatialIdx i) -
            x.2 (lorNullIdx n) * A (lorBaseQ x.1) (x.1 (lorTimeIdx n)) i) *
          (x.2 (lorSpatialIdx j) -
            x.2 (lorNullIdx n) * A (lorBaseQ x.1) (x.1 (lorTimeIdx n)) j)) +
        (x.2 (lorNullIdx n)) ^ 2 * V (lorBaseQ x.1) (x.1 (lorTimeIdx n)) +
        x.2 (lorTimeIdx n) * x.2 (lorNullIdx n) := by rfl

/-- Pointwise evaluation of `lorentzianEisenhartHamiltonian`. -/
@[simp]
theorem lorentzianEisenhartHamiltonian_apply {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : PhaseSpace (n + 2)) :
    lorentzianEisenhartHamiltonian gInv A V x =
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n,
        gInv (lorBaseQ x.1) (x.1 (lorTimeIdx n)) i j *
          (x.2 (lorSpatialIdx i) -
            x.2 (lorNullIdx n) * A (lorBaseQ x.1) (x.1 (lorTimeIdx n)) i) *
          (x.2 (lorSpatialIdx j) -
            x.2 (lorNullIdx n) * A (lorBaseQ x.1) (x.1 (lorTimeIdx n)) j)) +
        (x.2 (lorNullIdx n)) ^ 2 * V (lorBaseQ x.1) (x.1 (lorTimeIdx n)) +
        x.2 (lorTimeIdx n) * x.2 (lorNullIdx n) := by rfl

/-- Homogenization decomposition `H^L = H^{(2)} + p_u H^{(1)}|_{e=1} + p_u^2 H^{(0)}|_{e=1} +
p_t p_u` and relation `H^L|_{p_u = e} = H(e) + p_t e`. -/
theorem lorentzianEisenhartHamiltonian_eq_homogenized {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : PhaseSpace (n + 2)) :
    lorentzianEisenhartHamiltonian gInv A V x =
      magneticHamiltonianDeg2 gInv (x.1 (lorTimeIdx n)) (lorBasePhase x) +
        x.2 (lorNullIdx n) *
          magneticHamiltonianDeg1 gInv A 1 (x.1 (lorTimeIdx n)) (lorBasePhase x) +
        (x.2 (lorNullIdx n)) ^ 2 *
          magneticHamiltonianDeg0 gInv A V 1 (x.1 (lorTimeIdx n)) (lorBasePhase x) +
        x.2 (lorTimeIdx n) * x.2 (lorNullIdx n) := by
  have hrel :
      lorentzianEisenhartHamiltonian gInv A V x =
        magneticHamiltonian gInv A V (x.2 (lorNullIdx n)) (x.1 (lorTimeIdx n))
            (lorBasePhase x) +
          x.2 (lorTimeIdx n) * x.2 (lorNullIdx n) := by
    simp [lorentzianEisenhartHamiltonian_apply, magneticHamiltonian_apply]
  rw [hrel, magneticHamiltonian_eq_deg2_add_deg1_add_deg0]
  simp only [magneticHamiltonianDeg1_apply, magneticHamiltonianDeg0_apply]
  ring

/-- `lorentzianEisenhartHamiltonian` is homogeneous of degree `2` in all `(n + 2)` momenta. -/
theorem lorentzianEisenhartHamiltonian_smul_momenta {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q p : EuclideanSpace ℝ (Fin (n + 2))) (c : ℝ) :
    lorentzianEisenhartHamiltonian gInv A V (q, c • p) =
      c ^ 2 * lorentzianEisenhartHamiltonian gInv A V (q, p) := by
  simp only [lorentzianEisenhartHamiltonian_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        gInv (lorBaseQ q) (q (lorTimeIdx n)) i j *
          (c * p (lorSpatialIdx i) - c * p (lorNullIdx n) * A (lorBaseQ q) (q (lorTimeIdx n)) i) *
          (c * p (lorSpatialIdx j) -
            c * p (lorNullIdx n) * A (lorBaseQ q) (q (lorTimeIdx n)) j)) =
      c ^ 2 * (∑ i : Fin n, ∑ j : Fin n,
        gInv (lorBaseQ q) (q (lorTimeIdx n)) i j *
          (p (lorSpatialIdx i) - p (lorNullIdx n) * A (lorBaseQ q) (q (lorTimeIdx n)) i) *
          (p (lorSpatialIdx j) - p (lorNullIdx n) * A (lorBaseQ q) (q (lorTimeIdx n)) j)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- The covariant Bargmann–Eisenhart wave metric matrix `G_{μν}(q, t)` on `ℝⁿ⁺²`. -/
def bargmannEisenhartMatrix {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 2))) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  let q₀ := lorBaseQ q
  let t := q (lorTimeIdx n)
  Matrix.of fun μ ν ↦
    Fin.lastCases
      (Fin.lastCases 0 (Fin.lastCases 1 (fun _ ↦ 0)) ν)
      (Fin.lastCases
        (Fin.lastCases 1 (Fin.lastCases (-2 * V q₀ t) (fun j ↦ A q₀ t j)) ν)
        (fun i ↦ Fin.lastCases 0 (Fin.lastCases (A q₀ t i) (fun j ↦ g q₀ t i j)) ν))
      μ

/-- Unfolding lemma for `bargmannEisenhartMatrix`. -/
theorem bargmannEisenhartMatrix_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin (n + 2))) :
    bargmannEisenhartMatrix g A V q =
      Matrix.of fun μ ν ↦
        Fin.lastCases
          (Fin.lastCases 0 (Fin.lastCases 1 (fun _ ↦ 0)) ν)
          (Fin.lastCases
            (Fin.lastCases 1
              (Fin.lastCases (-2 * V (lorBaseQ q) (q (lorTimeIdx n)))
                (fun j ↦ A (lorBaseQ q) (q (lorTimeIdx n)) j)) ν)
            (fun i ↦ Fin.lastCases 0
              (Fin.lastCases (A (lorBaseQ q) (q (lorTimeIdx n)) i)
                (fun j ↦ g (lorBaseQ q) (q (lorTimeIdx n)) i j)) ν))
          μ := by rfl

/-- The contravariant Bargmann–Eisenhart metric matrix `G^{μν}(q, t)` on `ℝⁿ⁺²`. -/
def bargmannEisenhartInvMatrix {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 2))) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  let q₀ := lorBaseQ q
  let t := q (lorTimeIdx n)
  Matrix.of fun μ ν ↦
    Fin.lastCases
      (Fin.lastCases
        (2 * V q₀ t + ∑ k : Fin n, ∑ l : Fin n, A q₀ t k * gInv q₀ t k l * A q₀ t l)
        (Fin.lastCases 1 (fun j ↦ -∑ k : Fin n, A q₀ t k * gInv q₀ t k j)) ν)
      (Fin.lastCases
        (Fin.lastCases 1 (Fin.lastCases 0 (fun _ ↦ 0)) ν)
        (fun i ↦ Fin.lastCases (-∑ l : Fin n, gInv q₀ t i l * A q₀ t l)
          (Fin.lastCases 0 (fun j ↦ gInv q₀ t i j)) ν))
      μ

/-- Unfolding lemma for `bargmannEisenhartInvMatrix`. -/
theorem bargmannEisenhartInvMatrix_def {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin (n + 2))) :
    bargmannEisenhartInvMatrix gInv A V q =
      Matrix.of fun μ ν ↦
        Fin.lastCases
          (Fin.lastCases
            (2 * V (lorBaseQ q) (q (lorTimeIdx n)) +
              ∑ k : Fin n, ∑ l : Fin n,
                A (lorBaseQ q) (q (lorTimeIdx n)) k *
                  gInv (lorBaseQ q) (q (lorTimeIdx n)) k l *
                  A (lorBaseQ q) (q (lorTimeIdx n)) l)
            (Fin.lastCases 1
              (fun j ↦ -∑ k : Fin n,
                A (lorBaseQ q) (q (lorTimeIdx n)) k *
                  gInv (lorBaseQ q) (q (lorTimeIdx n)) k j)) ν)
          (Fin.lastCases
            (Fin.lastCases 1 (Fin.lastCases 0 (fun _ ↦ 0)) ν)
            (fun i ↦ Fin.lastCases
              (-∑ l : Fin n,
                gInv (lorBaseQ q) (q (lorTimeIdx n)) i l *
                  A (lorBaseQ q) (q (lorTimeIdx n)) l)
              (Fin.lastCases 0 (fun j ↦ gInv (lorBaseQ q) (q (lorTimeIdx n)) i j)) ν))
          μ := by rfl

/-- Symmetry of `bargmannEisenhartMatrix` whenever the spatial metric `g` is symmetric. -/
theorem isSymm_bargmannEisenhartMatrix {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin (n + 2))}
    (hg : (g (lorBaseQ q) (q (lorTimeIdx n))).IsSymm) :
    (bargmannEisenhartMatrix g A V q).IsSymm := by
  ext μ ν
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) μ <;>
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) ν <;>
    simp [bargmannEisenhartMatrix_def, hg.apply]

/-- Inverse relation `G_{μν} G^{νρ} = δ_μ^ρ` between the Bargmann–Eisenhart wave metric and its
contravariant tensor. -/
theorem bargmannEisenhartMatrix_mul_inv {n : ℕ}
    {g gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin (n + 2))}
    (hinv : g (lorBaseQ q) (q (lorTimeIdx n)) * gInv (lorBaseQ q) (q (lorTimeIdx n)) = 1) :
    bargmannEisenhartMatrix g A V q * bargmannEisenhartInvMatrix gInv A V q = 1 := by
  let q₀ := lorBaseQ q
  let t := q (lorTimeIdx n)
  have hentry : ∀ i j : Fin n,
      (∑ k : Fin n, g q₀ t i k * gInv q₀ t k j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, q₀, t] using congrFun (congrFun hinv i) j
  have hne1 : Fin.last (n + 1) ≠ (Fin.last n).castSucc :=
    Ne.symm (Fin.castSucc_ne_last (Fin.last n))
  have hne2 : (Fin.last n).castSucc ≠ Fin.last (n + 1) :=
    Fin.castSucc_ne_last (Fin.last n)
  have hne3 : ∀ j : Fin n, Fin.last (n + 1) ≠ j.castSucc.castSucc :=
    fun j ↦ Ne.symm (Fin.castSucc_ne_last j.castSucc)
  have hne4 : ∀ j : Fin n, j.castSucc.castSucc ≠ Fin.last (n + 1) :=
    fun j ↦ Fin.castSucc_ne_last j.castSucc
  have hne5 : ∀ j : Fin n, (Fin.last n).castSucc ≠ j.castSucc.castSucc :=
    fun j ↦ by simp [Fin.ext_iff, Nat.ne_of_gt j.isLt]
  have hne6 : ∀ j : Fin n, j.castSucc.castSucc ≠ (Fin.last n).castSucc :=
    fun j ↦ by simp [Fin.ext_iff, Nat.ne_of_lt j.isLt]
  have flNull : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ),
      Fin.lastCases a f (lorNullIdx n) = a := fun a f ↦ by simp [lorNullIdx]
  have flTime : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ),
      Fin.lastCases a f (lorTimeIdx n) = f (Fin.last n) :=
    fun a f ↦ by simp [lorTimeIdx]
  have flSpat : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ) (i : Fin n),
      Fin.lastCases a f (lorSpatialIdx i) = f i.castSucc :=
    fun a f i ↦ by simp [lorSpatialIdx]
  ext μ ρ
  rw [Matrix.mul_apply, sum_fin_succ_succ]
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) μ <;>
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) ρ
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx]
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx, hne1]
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx, hne3 j]
  · simp only [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
      flNull, flTime, flSpat, Fin.lastCases_last, Fin.lastCases_castSucc,
      Matrix.one_apply, hne2, ite_false]
    have hsum :
        (∑ k : Fin n, A q₀ t k * (-∑ l : Fin n, gInv q₀ t k l * A q₀ t l)) =
          -∑ k : Fin n, ∑ l : Fin n, A q₀ t k * gInv q₀ t k l * A q₀ t l := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_neg, Finset.mul_sum, mul_assoc]
    dsimp only [q₀, t] at hsum
    rw [hsum]
    ring
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx]
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx, hne5 j]
  · simp only [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
      flNull, flTime, flSpat, Fin.lastCases_last, Fin.lastCases_castSucc,
      Matrix.one_apply, hne4 i, ite_false]
    have hsum :
        (∑ k : Fin n, g q₀ t i k * (-∑ l : Fin n, gInv q₀ t k l * A q₀ t l)) = -A q₀ t i := by
      have hswap :
          (∑ k : Fin n, g q₀ t i k * (-∑ l : Fin n, gInv q₀ t k l * A q₀ t l)) =
            -∑ l : Fin n, (∑ k : Fin n, g q₀ t i k * gInv q₀ t k l) * A q₀ t l := by
        simp only [mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      rw [hswap]
      simp [hentry]
    dsimp only [q₀, t] at hsum
    rw [hsum]
    ring
  · simp [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, lorSpatialIdx, lorTimeIdx,
      lorNullIdx, hne6 i]
  · simp only [bargmannEisenhartMatrix_def, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
      flNull, flTime, flSpat, Fin.lastCases_last, Fin.lastCases_castSucc,
      Matrix.one_apply, Fin.castSucc_inj]
    dsimp only [q₀, t] at hentry
    rw [hentry i j]
    ring

/-- Determinant identity `det G = -det g` for the Bargmann–Eisenhart wave metric. -/
theorem det_bargmannEisenhartMatrix {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 2))) :
    (bargmannEisenhartMatrix g A V q).det = -(g (lorBaseQ q) (q (lorTimeIdx n))).det := by
  let q₀ := lorBaseQ q
  let t := q (lorTimeIdx n)
  let B : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i a ↦ if a = 0 then A q₀ t i else 0
  let C : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun a j ↦ if a = 0 then A q₀ t j else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 * V q₀ t), 1; 1, 0]
  let Dinv : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 2 * V q₀ t]
  have hsub : (bargmannEisenhartMatrix g A V q).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (g q₀ t) B C D := by
    ext μ ν
    cases μ with
    | inl i =>
      cases ν with
      | inl j =>
        have hi : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 2) = lorSpatialIdx i := by
          ext; simp [lorSpatialIdx]
        have hj : finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin 2) = lorSpatialIdx j := by
          ext; simp [lorSpatialIdx]
        simp [hi, hj, bargmannEisenhartMatrix_def, lorSpatialIdx, q₀, t]
      | inr b =>
        have hi : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 2) = lorSpatialIdx i := by
          ext; simp [lorSpatialIdx]
        fin_cases b
        · have hb : finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) = lorTimeIdx n := by
            ext; simp [lorTimeIdx]
          simp [hi, hb, B, bargmannEisenhartMatrix_def, lorSpatialIdx, lorTimeIdx, q₀, t]
        · have hb : finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin n ⊕ Fin 2) = lorNullIdx n := by
            ext; simp [lorNullIdx]
          simp [hi, hb, B, bargmannEisenhartMatrix_def, lorSpatialIdx, lorNullIdx]
    | inr a =>
      fin_cases a
      · have ha : finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) = lorTimeIdx n := by
          ext; simp [lorTimeIdx]
        cases ν with
        | inl j =>
          have hj : finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin 2) = lorSpatialIdx j := by
            ext; simp [lorSpatialIdx]
          simp [ha, hj, C, bargmannEisenhartMatrix_def, lorSpatialIdx, lorTimeIdx, q₀, t]
        | inr b =>
          fin_cases b
          · have hb : finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) = lorTimeIdx n := by
              ext; simp [lorTimeIdx]
            simp [ha, D, bargmannEisenhartMatrix_def, lorTimeIdx, q₀, t]
          · have hb : finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin n ⊕ Fin 2) = lorNullIdx n := by
              ext; simp [lorNullIdx]
            simp [ha, hb, D, bargmannEisenhartMatrix_def, lorTimeIdx, lorNullIdx]
      · have ha : finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin n ⊕ Fin 2) = lorNullIdx n := by
          ext; simp [lorNullIdx]
        cases ν with
        | inl j =>
          have hj : finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin 2) = lorSpatialIdx j := by
            ext; simp [lorSpatialIdx]
          simp [ha, hj, C, bargmannEisenhartMatrix_def, lorSpatialIdx, lorNullIdx]
        | inr b =>
          fin_cases b
          · have hb : finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin n ⊕ Fin 2) = lorTimeIdx n := by
              ext; simp [lorTimeIdx]
            simp [ha, hb, D, bargmannEisenhartMatrix_def, lorTimeIdx, lorNullIdx]
          · have hb : finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin n ⊕ Fin 2) = lorNullIdx n := by
              ext; simp [lorNullIdx]
            simp [ha, D, bargmannEisenhartMatrix_def, lorNullIdx]
  let iD : Invertible D :=
    ⟨Dinv, by ext a b; fin_cases a <;> fin_cases b <;> simp [D, Dinv, Matrix.mul_apply],
      by ext a b; fin_cases a <;> fin_cases b <;> simp [D, Dinv, Matrix.mul_apply]⟩
  have hBDC : B * ⅟D * C = 0 := by
    change B * Dinv * C = 0
    ext i j
    simp [B, C, Dinv, Matrix.mul_apply]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hsub, Matrix.det_fromBlocks₂₂, hBDC,
    sub_zero, Matrix.det_fin_two]
  dsimp only [q₀, t]
  simp [D]

/-- **Bargmann–Eisenhart Geodesic Hamiltonian Identity**: the quadratic geodesic Hamiltonian of
`bargmannEisenhartInvMatrix` equals `lorentzianEisenhartHamiltonian`. -/
theorem geodesicHamiltonian_bargmannEisenhartInvMatrix {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : PhaseSpace (n + 2)) :
    (1 / 2) * (∑ μ : Fin (n + 2), ∑ ν : Fin (n + 2),
      bargmannEisenhartInvMatrix gInv A V x.1 μ ν * x.2 μ * x.2 ν) =
      lorentzianEisenhartHamiltonian gInv A V x := by
  let q₀ := lorBaseQ x.1
  let t := x.1 (lorTimeIdx n)
  let pu := x.2 (lorNullIdx n)
  have flNull : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ),
      Fin.lastCases a f (lorNullIdx n) = a := fun a f ↦ by simp [lorNullIdx]
  have flTime : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ),
      Fin.lastCases a f (lorTimeIdx n) = f (Fin.last n) :=
    fun a f ↦ by simp [lorTimeIdx]
  have flSpat : ∀ (a : ℝ) (f : Fin (n + 1) → ℝ) (i : Fin n),
      Fin.lastCases a f (lorSpatialIdx i) = f i.castSucc :=
    fun a f i ↦ by simp [lorSpatialIdx]
  rw [sum_fin_succ_succ]
  simp only [sum_fin_succ_succ, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
    flNull, flTime, Fin.lastCases_last, Fin.lastCases_castSucc, lorSpatialIdx,
    zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 :
      (∑ i : Fin n,
        ((∑ j : Fin n, gInv q₀ t i j * x.2 i.castSucc.castSucc * x.2 j.castSucc.castSucc) +
          (-∑ l : Fin n, gInv q₀ t i l * A q₀ t l) * x.2 i.castSucc.castSucc * pu)) =
      (∑ i : Fin n, ∑ j : Fin n,
        gInv q₀ t i j * x.2 i.castSucc.castSucc * x.2 j.castSucc.castSucc) -
      (∑ i : Fin n, ∑ j : Fin n, gInv q₀ t i j * x.2 i.castSucc.castSucc * (pu * A q₀ t j)) := by
    rw [Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [neg_mul, Finset.sum_mul, neg_inj]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      (∑ j : Fin n, (-∑ k : Fin n, A q₀ t k * gInv q₀ t k j) * pu * x.2 j.castSucc.castSucc) =
      -∑ i : Fin n, ∑ j : Fin n,
        gInv q₀ t i j * (pu * A q₀ t i) * x.2 j.castSucc.castSucc := by
    rw [Finset.sum_comm]
    simp only [neg_mul, Finset.sum_neg_distrib, neg_inj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 :
      (∑ k : Fin n, ∑ l : Fin n, A q₀ t k * gInv q₀ t k l * A q₀ t l) * pu * pu =
      ∑ i : Fin n, ∑ j : Fin n, gInv q₀ t i j * (pu * A q₀ t i) * (pu * A q₀ t j) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only [q₀, t, pu] at h1 h2 h3
  rw [h1, h2, lorentzianEisenhartHamiltonian_apply]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n,
        gInv q₀ t i j * (x.2 (lorSpatialIdx i) - pu * A q₀ t i) *
          (x.2 (lorSpatialIdx j) - pu * A q₀ t j)) =
      (∑ i : Fin n, ∑ j : Fin n,
        gInv q₀ t i j * x.2 i.castSucc.castSucc * x.2 j.castSucc.castSucc) -
      (∑ i : Fin n, ∑ j : Fin n, gInv q₀ t i j * x.2 i.castSucc.castSucc * (pu * A q₀ t j)) -
      (∑ i : Fin n, ∑ j : Fin n, gInv q₀ t i j * (pu * A q₀ t i) * x.2 j.castSucc.castSucc) +
      (∑ k : Fin n, ∑ l : Fin n, A q₀ t k * gInv q₀ t k l * A q₀ t l) * pu * pu := by
    rw [h3]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, lorSpatialIdx]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp only [q₀, t, pu] at hquad
  rw [hquad]
  ring

private def matrixToBilinLinear (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * (u i * v j)
          map_add' := fun v w ↦ by
            simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun u w ↦ by
        ext v
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext v
        simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

private def matrixToBilinCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixToBilinLinear m
      map_add' := fun M N ↦ by
        ext u v
        simp [matrixToBilinLinear, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext u v
        simp [matrixToBilinLinear, Finset.mul_sum, mul_assoc] }

private theorem matrixToBilinCLM_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    matrixToBilinCLM m M u v = ∑ i : Fin m, ∑ j : Fin m, M i j * (u i * v j) := rfl

/-- Smooth symmetric nondegenerate matrix field on `ℝᵐ` packaged as a canonical
`TauCeti.Manifold.ContMDiffNondegenerateMetric`. -/
def euclideanMatrixMetric {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hM : ContDiff ℝ ∞ M)
    (hsymm : ∀ q, (M q).IsSymm)
    (hdet : ∀ q, (M q).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := EuclideanSpace ℝ (Fin m)) where
  toContMDiffSection :=
    ⟨fun q ↦ matrixToBilinCLM m (M q), by
      intro a
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      have hsmooth : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∞
          (fun x ↦ matrixToBilinCLM m (M x)) a :=
        ((matrixToBilinCLM m).contDiff.comp hM).contMDiff.contMDiffAt
      refine hsmooth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x →L[ℝ] ℝ :=
        matrixToBilinCLM m (M x) u
      change ((trivializationAt (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
          (fun y : EuclideanSpace ℝ (Fin m) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y →L[ℝ] ℝ) a).continuousLinearMapAt
          ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ (by simp)]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm q :=
    { eq := fun (u v : EuclideanSpace ℝ (Fin m)) ↦ by
        change matrixToBilinCLM m (M q) u v = matrixToBilinCLM m (M q) v u
        rw [matrixToBilinCLM_apply, matrixToBilinCLM_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hsymm q).apply j i]
        ring }
  nondegenerate q := by
    have hsep : ∀ u : EuclideanSpace ℝ (Fin m),
        (∀ v : EuclideanSpace ℝ (Fin m), matrixToBilinCLM m (M q) u v = 0) → u = 0 := by
      intro u hu
      have hmul : (M q)ᵀ *ᵥ u.ofLp = 0 := by
        ext j
        have hj := hu (EuclideanSpace.single j (1 : ℝ))
        rw [matrixToBilinCLM_apply] at hj
        simpa [Matrix.mulVec, dotProduct, PiLp.single_apply, mul_comm] using hj
      have hdetT : IsUnit (M q)ᵀ.det := by
        rw [Matrix.det_transpose]
        exact IsUnit.mk0 _ (hdet q)
      have hzero := congrArg ((M q)ᵀ⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hzero
      ext i
      exact congrFun hzero i
    exact ⟨fun (u : EuclideanSpace ℝ (Fin m)) hu ↦ hsep u (fun v ↦ hu v),
      fun (v : EuclideanSpace ℝ (Fin m)) hv ↦ hsep v fun u ↦ by
        have hsym : matrixToBilinCLM m (M q) v u = matrixToBilinCLM m (M q) u v := by
          rw [matrixToBilinCLM_apply, matrixToBilinCLM_apply, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hsymm q).apply j i]; ring
        rw [hsym]; exact hv u⟩

/-- Pointwise evaluation of `euclideanMatrixMetric`. -/
@[simp]
theorem euclideanMatrixMetric_apply {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (hM : ContDiff ℝ ∞ M) (hsymm : ∀ q, (M q).IsSymm) (hdet : ∀ q, (M q).det ≠ 0)
    (q u v : EuclideanSpace ℝ (Fin m)) :
    euclideanMatrixMetric M hM hsymm hdet q u v =
      ∑ i : Fin m, ∑ j : Fin m, M q i j * (u i * v j) :=
  matrixToBilinCLM_apply (M q) u v

/-- The Bargmann–Eisenhart wave metric packaged as a smooth nondegenerate metric on `ℝⁿ⁺²`. -/
def bargmannEisenhartMetric {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hsymm : ∀ q₀ t, (g q₀ t).IsSymm)
    (hdet : ∀ q₀ t, (g q₀ t).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))) (M := EuclideanSpace ℝ (Fin (n + 2))) :=
  euclideanMatrixMetric (bargmannEisenhartMatrix g A V)
    (by
      have hproj : ContDiff ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin (n + 2)) ↦ (lorBaseQ q, q (lorTimeIdx n))) := by
        refine ContDiff.prodMk ?_ (EuclideanSpace.proj (𝕜 := ℝ) (lorTimeIdx n)).contDiff
        let L : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
          { toFun := lorBaseQ
            map_add' := fun x y ↦ by ext i; rfl
            map_smul' := fun c x ↦ by ext i; rfl }
        exact L.toContinuousLinearMap.contDiff
      let evalMat : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := fun i j ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      let evalVec : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ v i
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      let ofMat : (Fin (n + 2) → Fin (n + 2) → ℝ) →L[ℝ]
          Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.of
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      have hentry : ∀ μ ν : Fin (n + 2),
          ContDiff ℝ ∞ (fun q ↦ bargmannEisenhartMatrix g A V q μ ν) := fun μ ν ↦ by
        simp only [bargmannEisenhartMatrix_def, Matrix.of_apply]
        revert ν
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) μ <;>
          refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_const.mul (hV.comp hproj)
        · exact ((evalVec j).contDiff.comp hA).comp hproj
        · exact contDiff_const
        · exact ((evalVec i).contDiff.comp hA).comp hproj
        · exact ((evalMat i j).contDiff.comp hg).comp hproj
      exact ofMat.contDiff.comp (contDiff_pi.mpr fun μ ↦ contDiff_pi.mpr fun ν ↦ hentry μ ν))
    (fun q ↦ isSymm_bargmannEisenhartMatrix A V (hsymm _ _))
    (fun q ↦ by rw [det_bargmannEisenhartMatrix]; exact neg_ne_zero.mpr (hdet _ _))

/-- Pointwise evaluation of `bargmannEisenhartMetric`. -/
@[simp]
theorem bargmannEisenhartMetric_apply {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hsymm : ∀ q₀ t, (g q₀ t).IsSymm)
    (hdet : ∀ q₀ t, (g q₀ t).det ≠ 0)
    (q u v : EuclideanSpace ℝ (Fin (n + 2))) :
    bargmannEisenhartMetric g A V hg hA hV hsymm hdet q u v =
      ∑ μ : Fin (n + 2), ∑ ν : Fin (n + 2),
        bargmannEisenhartMatrix g A V q μ ν * (u μ * v ν) :=
  euclideanMatrixMetric_apply _ _ _ _ q u v

/-- `lorentzianEisenhartHamiltonian` is independent of the null coordinate `u`, so `∂H^L/∂u = 0`.
-/
@[simp]
theorem pderivQ_lorNullIdx_lorentzianEisenhartHamiltonian {n : ℕ}
    (gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : PhaseSpace (n + 2)) :
    pderivQ (lorNullIdx n) (lorentzianEisenhartHamiltonian gInv A V) x = 0 := by
  refine pderivQ_eq_zero_of_const_along fun s ↦ ?_
  have hbase : lorBaseQ (x + s • qBasisVec (lorNullIdx n)).1 = lorBaseQ x.1 := by
    ext i
    simp [lorBaseQ, qBasisVec_def, lorSpatialIdx, lorNullIdx, Fin.castSucc_ne_last]
  have ht : (x + s • qBasisVec (lorNullIdx n)).1 (lorTimeIdx n) = x.1 (lorTimeIdx n) := by
    simp [qBasisVec_def, lorTimeIdx, lorNullIdx, Fin.castSucc_ne_last]
  rw [lorentzianEisenhartHamiltonian_apply, lorentzianEisenhartHamiltonian_apply, hbase, ht]
  simp [qBasisVec_def]

/-- Conservation of the null momentum `p_u`: `{H^L, p_u} = 0` under both `stdOmega (n + 2)` and
`paperOmega (n + 2)`. -/
theorem poissonBracket_lorentzianEisenhart_nullP_eq_zero {n : ℕ}
    {gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : PhaseSpace (n + 2)}
    (hHL : DifferentiableAt ℝ (lorentzianEisenhartHamiltonian gInv A V) x) :
    (stdOmega (n + 2)).poissonBracket (lorentzianEisenhartHamiltonian gInv A V)
        (pCoord (lorNullIdx n)) x = 0 ∧
      (paperOmega (n + 2)).poissonBracket (lorentzianEisenhartHamiltonian gInv A V)
        (pCoord (lorNullIdx n)) x = 0 := by
  have hp : DifferentiableAt ℝ (pCoord (lorNullIdx n)) x := by
    rw [pCoord_def]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (lorNullIdx n)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 2)))
        (EuclideanSpace ℝ (Fin (n + 2))))).differentiableAt
  have hstd : (stdOmega (n + 2)).poissonBracket (lorentzianEisenhartHamiltonian gInv A V)
      (pCoord (lorNullIdx n)) x = 0 := by
    rw [poissonBracket_stdOmega_eq_sum hHL hp]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [pderivQ_pCoord, mul_zero, sub_zero, pderivP_pCoord]
    by_cases hμ : lorNullIdx n = μ
    · subst hμ
      simp
    · simp [hμ]
  exact ⟨hstd, poissonBracket_paperOmega_eq_zero_iff _ _ _ |>.2 hstd⟩

/-- Homogeneous degree-`d` polynomial momentum lift `I^L = ∑_{k=0}^d p_u^{d - k} I_k(q, p)` of an
integral `I = ∑_{k=0}^d I_k` to `PhaseSpace (n + 2)`. -/
def lorLiftedPolynomialIntegral {n : ℕ} (d : ℕ)
    (I : Fin (d + 1) → PhaseSpace n → ℝ) (x : PhaseSpace (n + 2)) : ℝ :=
  ∑ k : Fin (d + 1), (x.2 (lorNullIdx n)) ^ (d - (k : ℕ)) * I k (lorBasePhase x)

/-- Unfolding lemma for `lorLiftedPolynomialIntegral`. -/
theorem lorLiftedPolynomialIntegral_def {n : ℕ} (d : ℕ) (I : Fin (d + 1) → PhaseSpace n → ℝ) :
    lorLiftedPolynomialIntegral d I = fun x ↦
      ∑ k : Fin (d + 1), (x.2 (lorNullIdx n)) ^ (d - (k : ℕ)) * I k (lorBasePhase x) := by rfl

/-- Pointwise evaluation of `lorLiftedPolynomialIntegral`. -/
@[simp]
theorem lorLiftedPolynomialIntegral_apply {n : ℕ} (d : ℕ)
    (I : Fin (d + 1) → PhaseSpace n → ℝ) (x : PhaseSpace (n + 2)) :
    lorLiftedPolynomialIntegral d I x =
      ∑ k : Fin (d + 1), (x.2 (lorNullIdx n)) ^ (d - (k : ℕ)) * I k (lorBasePhase x) := by rfl

private theorem pderiv_along_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x v : E} (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ F x v = deriv (fun s : ℝ ↦ F (x + s • v)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa using hF.hasFDerivAt
  exact (h0.comp_hasDerivAt 0 hline).deriv.symm

/-- **Conservation of Lifted Polynomial Integrals**: for an autonomous electromagnetic Hamiltonian
`H`, if `I = ∑_{k=0}^d I_k` has homogeneous degree-`k` components `I_k` in momenta and commutes
with `H|_{e=1}`, then its homogeneous degree-`d` lift `lorLiftedPolynomialIntegral d I` commutes
with `lorentzianEisenhartHamiltonian`. -/
theorem poissonBracket_lorLiftedPolynomialIntegral {n : ℕ} (d : ℕ)
    {gInv₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {V₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {I : Fin (d + 1) → PhaseSpace n → ℝ}
    (hg : ContDiff ℝ 1 gInv₀) (hA : ContDiff ℝ 1 A₀) (hV : ContDiff ℝ 1 V₀)
    (hI_diff : ∀ k, ContDiff ℝ 1 (I k))
    (hI_hom : ∀ (k : Fin (d + 1)) (q p : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      I k (q, c • p) = c ^ (k : ℕ) * I k (q, p))
    (hcomm : ∀ y : PhaseSpace n,
      (stdOmega n).poissonBracket (fun z ↦ ∑ k : Fin (d + 1), I k z)
        (magneticHamiltonian (fun q _ ↦ gInv₀ q) (fun q _ ↦ A₀ q) (fun q _ ↦ V₀ q) 1 0) y = 0)
    (x : PhaseSpace (n + 2)) :
    (stdOmega (n + 2)).poissonBracket (lorLiftedPolynomialIntegral d I)
      (lorentzianEisenhartHamiltonian (fun q _ ↦ gInv₀ q) (fun q _ ↦ A₀ q) (fun q _ ↦ V₀ q)) x =
      0 := by
  let HL := lorentzianEisenhartHamiltonian (fun q _ ↦ gInv₀ q) (fun q _ ↦ A₀ q) (fun q _ ↦ V₀ q)
  let IL := lorLiftedPolynomialIntegral d I
  let Hbase := magneticHamiltonian (fun q _ ↦ gInv₀ q) (fun q _ ↦ A₀ q) (fun q _ ↦ V₀ q) 1 0
  let Ibase : PhaseSpace n → ℝ := fun z ↦ ∑ k : Fin (d + 1), I k z
  let lorBasePhaseL : PhaseSpace (n + 2) →ₗ[ℝ] PhaseSpace n :=
    { toFun := lorBasePhase
      map_add' := fun a b ↦ by ext i <;> simp [lorBasePhase, dropLastPhase_def]
      map_smul' := fun c a ↦ by ext i <;> simp [lorBasePhase, dropLastPhase_def] }
  have hbaseProj : ContDiff ℝ 1 (lorBasePhase (n := n)) :=
    lorBasePhaseL.toContinuousLinearMap.contDiff
  have hIL_cd : ContDiff ℝ 1 IL := by
    refine ContDiff.sum fun k _ ↦ ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (lorNullIdx n)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 2)))
        (EuclideanSpace ℝ (Fin (n + 2))))).contDiff.pow _).mul ((hI_diff k).comp hbaseProj)
  let evalMat : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := fun i j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let evalVec : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun r ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hHL_cd : ContDiff ℝ 1 HL := by
    have hq0 : ContDiff ℝ 1 (fun y : PhaseSpace (n + 2) ↦ lorBaseQ y.1) := by
      have hEq : (fun y : PhaseSpace (n + 2) ↦ lorBaseQ y.1) =
          fun y ↦ (lorBasePhase y).1 := funext fun y ↦ (lorBasePhase_fst y).symm
      rw [hEq]
      exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).contDiff.comp hbaseProj
    have hp_mu : ∀ μ, ContDiff ℝ 1 (fun y : PhaseSpace (n + 2) ↦ y.2 μ) := fun μ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 2)))
          (EuclideanSpace ℝ (Fin (n + 2))))).contDiff
    have hHL_eq : HL = fun y ↦
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
          gInv₀ (lorBaseQ y.1) i j *
            (y.2 (lorSpatialIdx i) - y.2 (lorNullIdx n) * A₀ (lorBaseQ y.1) i) *
            (y.2 (lorSpatialIdx j) - y.2 (lorNullIdx n) * A₀ (lorBaseQ y.1) j)) +
          (y.2 (lorNullIdx n)) ^ 2 * V₀ (lorBaseQ y.1) + y.2 (lorTimeIdx n) * y.2 (lorNullIdx n) :=
      funext fun y ↦ lorentzianEisenhartHamiltonian_apply _ _ _ y
    rw [hHL_eq]
    refine ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)).add
      (((hp_mu (lorNullIdx n)).pow 2).mul (hV.comp hq0))).add
      ((hp_mu (lorTimeIdx n)).mul (hp_mu (lorNullIdx n)))
    have hgij : ContDiff ℝ 1 (fun y : PhaseSpace (n + 2) ↦ gInv₀ (lorBaseQ y.1) i j) :=
      ((evalMat i j).contDiff.comp hg).comp hq0
    have hAi : ∀ r, ContDiff ℝ 1 (fun y : PhaseSpace (n + 2) ↦ A₀ (lorBaseQ y.1) r) := fun r ↦
      ((evalVec r).contDiff.comp hA).comp hq0
    exact (hgij.mul ((hp_mu (lorSpatialIdx i)).sub
        ((hp_mu (lorNullIdx n)).mul (hAi i)))).mul
      ((hp_mu (lorSpatialIdx j)).sub ((hp_mu (lorNullIdx n)).mul (hAi j)))
  have hIbase_diff : Differentiable ℝ Ibase :=
    (ContDiff.sum fun k _ ↦ hI_diff k).differentiable one_ne_zero
  have hHbase_diff : Differentiable ℝ Hbase := by
    have hq : ContDiff ℝ 1 (fun z : PhaseSpace n ↦ z.1) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).contDiff
    have hp : ∀ i, ContDiff ℝ 1 (fun z : PhaseSpace n ↦ z.2 i) := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)))).contDiff
    refine ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)).add
      (contDiff_const.mul (hV.comp hq))).differentiable one_ne_zero
    have hgij : ContDiff ℝ 1 (fun z : PhaseSpace n ↦ gInv₀ z.1 i j) :=
      ((evalMat i j).contDiff.comp hg).comp hq
    have hAr : ∀ r, ContDiff ℝ 1 (fun z : PhaseSpace n ↦ A₀ z.1 r) := fun r ↦
      ((evalVec r).contDiff.comp hA).comp hq
    exact (hgij.mul ((hp i).sub (contDiff_const.mul (hAr i)))).mul
      ((hp j).sub (contDiff_const.mul (hAr j)))
  have h_open : ∀ y : PhaseSpace (n + 2), y.2 (lorNullIdx n) ≠ 0 →
      (stdOmega (n + 2)).poissonBracket IL HL y = 0 := by
    intro y hc
    set c := y.2 (lorNullIdx n)
    set z : PhaseSpace n := ((lorBasePhase y).1, c⁻¹ • (lorBasePhase y).2)
    rw [poissonBracket_stdOmega_eq_sum (hIL_cd.differentiable one_ne_zero y)
      (hHL_cd.differentiable one_ne_zero y), sum_fin_succ_succ]
    have htI : pderivQ (lorTimeIdx n) IL y = 0 :=
      pderivQ_eq_zero_of_const_along fun s ↦ by
        have hb : lorBasePhase (y + s • qBasisVec (lorTimeIdx n)) = lorBasePhase y := by
          ext i <;> simp [lorBasePhase, dropLastPhase_def, qBasisVec_def, lorTimeIdx,
            PiLp.single_apply]
        simp only [IL, lorLiftedPolynomialIntegral_apply, hb]
        simp [qBasisVec_def]
    have hptI : pderivP (lorTimeIdx n) IL y = 0 :=
      pderivP_eq_zero_of_const_along fun s ↦ by
        have hb : lorBasePhase (y + s • pBasisVec (lorTimeIdx n)) = lorBasePhase y := by
          ext i <;> simp [lorBasePhase, dropLastPhase_def, pBasisVec_def, lorTimeIdx,
            PiLp.single_apply]
        have hpu : (y + s • pBasisVec (lorTimeIdx n)).2 (lorNullIdx n) = y.2 (lorNullIdx n) := by
          simp [pBasisVec_def, lorTimeIdx, lorNullIdx, Fin.castSucc_ne_last]
        simp only [IL, lorLiftedPolynomialIntegral_apply, hb, hpu]
    have huI : pderivQ (lorNullIdx n) IL y = 0 :=
      pderivQ_eq_zero_of_const_along fun s ↦ by
        have hb : lorBasePhase (y + s • qBasisVec (lorNullIdx n)) = lorBasePhase y := by
          ext i <;> simp [lorBasePhase, dropLastPhase_def, qBasisVec_def,
            lorNullIdx, Fin.castSucc_ne_last]
        simp only [IL, lorLiftedPolynomialIntegral_apply, hb]
        simp [qBasisVec_def]
    have huH : pderivQ (lorNullIdx n) HL y = 0 :=
      pderivQ_lorNullIdx_lorentzianEisenhartHamiltonian _ _ _ y
    rw [htI, hptI, huI, huH]
    simp only [zero_mul, mul_zero, sub_self, add_zero]
    have hIL_scale : ∀ w : PhaseSpace (n + 2), w.2 (lorNullIdx n) = c →
        IL w = c ^ d * Ibase ((lorBasePhase w).1, c⁻¹ • (lorBasePhase w).2) := by
      intro w hw
      simp only [IL, Ibase, lorLiftedPolynomialIntegral_apply, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hI_hom k (lorBasePhase w).1 (lorBasePhase w).2 c⁻¹, ← mul_assoc]
      congr 1
      have hle : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
      calc c ^ (d - (k : ℕ))
          = c ^ (d - (k : ℕ)) * (c * c⁻¹) ^ (k : ℕ) := by simp [mul_inv_cancel₀ hc]
        _ = c ^ d * (c⁻¹) ^ (k : ℕ) := by
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    have hHL_scale : ∀ w : PhaseSpace (n + 2), w.2 (lorNullIdx n) = c →
        w.2 (lorTimeIdx n) = y.2 (lorTimeIdx n) →
        HL w = c ^ 2 * Hbase ((lorBasePhase w).1, c⁻¹ • (lorBasePhase w).2) +
          y.2 (lorTimeIdx n) * c := by
      intro w hw hwt
      simp only [HL, Hbase, lorentzianEisenhartHamiltonian_apply, magneticHamiltonian_apply, hw,
        hwt, lorBasePhase_fst]
      have hsum :
          (∑ i : Fin n, ∑ j : Fin n,
            gInv₀ (lorBaseQ w.1) i j * (w.2 (lorSpatialIdx i) - c * A₀ (lorBaseQ w.1) i) *
              (w.2 (lorSpatialIdx j) - c * A₀ (lorBaseQ w.1) j)) =
          c ^ 2 * (∑ i : Fin n, ∑ j : Fin n,
            gInv₀ (lorBaseQ w.1) i j * (c⁻¹ * w.2 (lorSpatialIdx i) - 1 * A₀ (lorBaseQ w.1) i) *
              (c⁻¹ * w.2 (lorSpatialIdx j) - 1 * A₀ (lorBaseQ w.1) j)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hi : c * (c⁻¹ * w.2 (lorSpatialIdx i) - 1 * A₀ (lorBaseQ w.1) i) =
            w.2 (lorSpatialIdx i) - c * A₀ (lorBaseQ w.1) i := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, one_mul]
        have hj : c * (c⁻¹ * w.2 (lorSpatialIdx j) - 1 * A₀ (lorBaseQ w.1) j) =
            w.2 (lorSpatialIdx j) - c * A₀ (lorBaseQ w.1) j := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, one_mul]
        rw [← hi, ← hj]
        ring
      rw [hsum]
      simp only [PiLp.smul_apply, lorBasePhase_snd_apply, smul_eq_mul]
      ring
    have hpQ_I : ∀ i : Fin n, pderivQ (lorSpatialIdx i) IL y = c ^ d * pderivQ i Ibase z := by
      intro i
      rw [pderivQ_def, pderiv_along_eq_deriv (hIL_cd.differentiable one_ne_zero y),
        pderivQ_def, pderiv_along_eq_deriv (hIbase_diff z)]
      have hray : (fun s : ℝ ↦ IL (y + s • qBasisVec (lorSpatialIdx i))) =
          fun s : ℝ ↦ c ^ d * Ibase (z + s • qBasisVec i) := by
        funext s
        rw [hIL_scale _ (by simp [qBasisVec_def]; rfl)]
        congr 2
        ext r
        · simp [z, qBasisVec_def, lorSpatialIdx, PiLp.single_apply]
        · simp [z, qBasisVec_def]
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • qBasisVec i) (qBasisVec i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (qBasisVec i)).const_add z
      have h0 : HasFDerivAt Ibase (fderiv ℝ Ibase z) (z + (0 : ℝ) • qBasisVec i) := by
        simpa using (hIbase_diff z).hasFDerivAt
      have hd := ((h0.comp_hasDerivAt 0 hline).const_mul (c ^ d)).deriv
      dsimp only [Function.comp_def] at hd
      have hd2 := (h0.comp_hasDerivAt 0 hline).deriv
      dsimp only [Function.comp_def] at hd2
      rw [hray, hd, hd2]
    have hpQ_H : ∀ i : Fin n, pderivQ (lorSpatialIdx i) HL y = c ^ 2 * pderivQ i Hbase z := by
      intro i
      rw [pderivQ_def, pderiv_along_eq_deriv (hHL_cd.differentiable one_ne_zero y),
        pderivQ_def, pderiv_along_eq_deriv (hHbase_diff z)]
      have hray : (fun s : ℝ ↦ HL (y + s • qBasisVec (lorSpatialIdx i))) =
          fun s : ℝ ↦ c ^ 2 * Hbase (z + s • qBasisVec i) + y.2 (lorTimeIdx n) * c := by
        funext s
        rw [hHL_scale _ (by simp [qBasisVec_def]; rfl) (by simp [qBasisVec_def])]
        congr 3
        ext r
        · simp [z, qBasisVec_def, lorSpatialIdx, PiLp.single_apply]
        · simp [z, qBasisVec_def]
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • qBasisVec i) (qBasisVec i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (qBasisVec i)).const_add z
      have h0 : HasFDerivAt Hbase (fderiv ℝ Hbase z) (z + (0 : ℝ) • qBasisVec i) := by
        simpa using (hHbase_diff z).hasFDerivAt
      have hd := (((h0.comp_hasDerivAt 0 hline).const_mul (c ^ 2)).add_const
        (y.2 (lorTimeIdx n) * c)).deriv
      dsimp only [Function.comp_def] at hd
      have hd2 := (h0.comp_hasDerivAt 0 hline).deriv
      dsimp only [Function.comp_def] at hd2
      rw [hray, hd, hd2]
    have hpP_I : ∀ i : Fin n,
        pderivP (lorSpatialIdx i) IL y = c ^ d * c⁻¹ * pderivP i Ibase z := by
      intro i
      rw [pderivP_def, pderiv_along_eq_deriv (hIL_cd.differentiable one_ne_zero y)]
      have hray : (fun s : ℝ ↦ IL (y + s • pBasisVec (lorSpatialIdx i))) =
          fun s : ℝ ↦ c ^ d * Ibase (z + (s * c⁻¹) • pBasisVec i) := by
        funext s
        rw [hIL_scale _ (by
          simp [pBasisVec_def, lorSpatialIdx, lorNullIdx, Fin.castSucc_ne_last]; rfl)]
        congr 2
        ext r
        · simp [z, pBasisVec_def]
        · simp only [Prod.snd_add, Prod.smul_snd, pBasisVec_snd, PiLp.add_apply, PiLp.smul_apply,
            lorBasePhase_snd_apply, smul_eq_mul, PiLp.single_apply, lorSpatialIdx,
            Fin.castSucc_inj, z]
          by_cases hri : r = i <;> simp [hri]
          ring
      have hline : HasDerivAt (fun s : ℝ ↦ z + (s * c⁻¹) • pBasisVec i)
          (c⁻¹ • pBasisVec i) 0 := by
        simpa [one_mul] using
          (((hasDerivAt_id (0 : ℝ)).mul_const c⁻¹).smul_const (pBasisVec i)).const_add z
      have h0 : HasFDerivAt Ibase (fderiv ℝ Ibase z) (z + ((0 : ℝ) * c⁻¹) • pBasisVec i) := by
        simpa using (hIbase_diff z).hasFDerivAt
      have hd := ((h0.comp_hasDerivAt 0 hline).const_mul (c ^ d)).deriv
      dsimp only [Function.comp_def] at hd
      rw [hray, hd, ContinuousLinearMap.map_smul, smul_eq_mul, ← pderivP_def]
      ring
    have hpP_H : ∀ i : Fin n,
        pderivP (lorSpatialIdx i) HL y = c ^ 2 * c⁻¹ * pderivP i Hbase z := by
      intro i
      rw [pderivP_def, pderiv_along_eq_deriv (hHL_cd.differentiable one_ne_zero y)]
      have hray : (fun s : ℝ ↦ HL (y + s • pBasisVec (lorSpatialIdx i))) =
          fun s : ℝ ↦ c ^ 2 * Hbase (z + (s * c⁻¹) • pBasisVec i) + y.2 (lorTimeIdx n) * c := by
        funext s
        rw [hHL_scale _
          (by simp [pBasisVec_def, lorSpatialIdx, lorNullIdx, Fin.castSucc_ne_last]; rfl)
          (by simp [pBasisVec_def, lorSpatialIdx, lorTimeIdx])]
        congr 3
        ext r
        · simp [z, pBasisVec_def]
        · simp only [Prod.snd_add, Prod.smul_snd, pBasisVec_snd, PiLp.add_apply, PiLp.smul_apply,
            lorBasePhase_snd_apply, smul_eq_mul, PiLp.single_apply, lorSpatialIdx,
            Fin.castSucc_inj, z]
          by_cases hri : r = i <;> simp [hri]
          ring
      have hline : HasDerivAt (fun s : ℝ ↦ z + (s * c⁻¹) • pBasisVec i)
          (c⁻¹ • pBasisVec i) 0 := by
        simpa [one_mul] using
          (((hasDerivAt_id (0 : ℝ)).mul_const c⁻¹).smul_const (pBasisVec i)).const_add z
      have h0 : HasFDerivAt Hbase (fderiv ℝ Hbase z) (z + ((0 : ℝ) * c⁻¹) • pBasisVec i) := by
        simpa using (hHbase_diff z).hasFDerivAt
      have hd := (((h0.comp_hasDerivAt 0 hline).const_mul (c ^ 2)).add_const
        (y.2 (lorTimeIdx n) * c)).deriv
      dsimp only [Function.comp_def] at hd
      rw [hray, hd, ContinuousLinearMap.map_smul, smul_eq_mul, ← pderivP_def]
      ring
    have hfactor :
        (∑ i : Fin n, (pderivQ (lorSpatialIdx i) IL y * pderivP (lorSpatialIdx i) HL y -
          pderivP (lorSpatialIdx i) IL y * pderivQ (lorSpatialIdx i) HL y)) =
        (c ^ d * c ^ 2 * c⁻¹) *
          (∑ i : Fin n, (pderivQ i Ibase z * pderivP i Hbase z -
            pderivP i Ibase z * pderivQ i Hbase z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpQ_I i, hpP_H i, hpP_I i, hpQ_H i]
      ring
    rw [hfactor, ← poissonBracket_stdOmega_eq_sum (hIbase_diff z) (hHbase_diff z), hcomm z,
      mul_zero]
  by_cases hx : x.2 (lorNullIdx n) ≠ 0
  · exact h_open x hx
  · push Not at hx
    have hcont : Continuous ((stdOmega (n + 2)).poissonBracket IL HL) := by
      have heq : (stdOmega (n + 2)).poissonBracket IL HL = fun y ↦
          ∑ μ : Fin (n + 2), (pderivQ μ IL y * pderivP μ HL y - pderivP μ IL y * pderivQ μ HL y) :=
        funext fun y ↦ poissonBracket_stdOmega_eq_sum (hIL_cd.differentiable one_ne_zero y)
          (hHL_cd.differentiable one_ne_zero y)
      rw [heq]
      have hterm : ∀ μ : Fin (n + 2),
          Continuous (fun y ↦
            pderivQ μ IL y * pderivP μ HL y - pderivP μ IL y * pderivQ μ HL y) := by
        intro μ
        have hcQ : ∀ {F : PhaseSpace (n + 2) → ℝ}, ContDiff ℝ 1 F →
            Continuous (pderivQ μ F) := fun {F} hF ↦ by
          have hq : pderivQ μ F = fun y ↦ (fderiv ℝ F y) (qBasisVec μ) :=
            funext fun y ↦ pderivQ_def μ F y
          rw [hq]
          exact (ContinuousLinearMap.apply ℝ ℝ (qBasisVec μ)).continuous.comp
            (hF.continuous_fderiv one_ne_zero)
        have hcP : ∀ {F : PhaseSpace (n + 2) → ℝ}, ContDiff ℝ 1 F →
            Continuous (pderivP μ F) := fun {F} hF ↦ by
          have hp : pderivP μ F = fun y ↦ (fderiv ℝ F y) (pBasisVec μ) :=
            funext fun y ↦ pderivP_def μ F y
          rw [hp]
          exact (ContinuousLinearMap.apply ℝ ℝ (pBasisVec μ)).continuous.comp
            (hF.continuous_fderiv one_ne_zero)
        exact ((hcQ hIL_cd).mul (hcP hHL_cd)).sub ((hcP hIL_cd).mul (hcQ hHL_cd))
      suffices hsum : ∀ s : Finset (Fin (n + 2)), Continuous
          (fun y ↦ ∑ μ ∈ s,
            (pderivQ μ IL y * pderivP μ HL y - pderivP μ IL y * pderivQ μ HL y)) from
        hsum Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert μ s hμ ih =>
        have heq' : (fun y ↦ ∑ μ' ∈ insert μ s,
            (pderivQ μ' IL y * pderivP μ' HL y - pderivP μ' IL y * pderivQ μ' HL y)) =
            fun y ↦ (pderivQ μ IL y * pderivP μ HL y - pderivP μ IL y * pderivQ μ HL y) +
              ∑ μ' ∈ s, (pderivQ μ' IL y * pderivP μ' HL y - pderivP μ' IL y * pderivQ μ' HL y) :=
          funext fun y ↦ Finset.sum_insert hμ
        rw [heq']
        exact (hterm μ).add ih
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ x + ((m : ℝ) + 1)⁻¹ • pBasisVec (lorNullIdx n)) Filter.atTop (nhds x) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ)))).smul_const (pBasisVec (lorNullIdx n)))
    have hseq : ∀ m : ℕ, (stdOmega (n + 2)).poissonBracket IL HL
        (x + ((m : ℝ) + 1)⁻¹ • pBasisVec (lorNullIdx n)) = 0 := fun m ↦ by
      refine h_open _ ?_
      simp only [Prod.snd_add, Prod.smul_snd, pBasisVec_snd, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, ↓reduceIte, hx, zero_add, smul_eq_mul, mul_one]
      exact inv_ne_zero (by positivity)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
      (by simp [Function.comp_def, hseq])

private theorem hamiltonianVectorField_stdOmega_apply {m : ℕ} {F : PhaseSpace m → ℝ}
    {x : PhaseSpace m} (hF : DifferentiableAt ℝ F x) :
    (stdOmega m).hamiltonianVectorField F x =
      (WithLp.toLp 2 fun μ : Fin m ↦ pderivP μ F x,
        -WithLp.toLp 2 fun μ : Fin m ↦ pderivQ μ F x) := by
  have hcop : HasFDerivAt F
      ((innerSL ℝ (WithLp.toLp 2 fun μ : Fin m ↦ pderivQ μ F x)).coprod
        (innerSL ℝ (WithLp.toLp 2 fun μ : Fin m ↦ pderivP μ F x))) x := by
    convert hF.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_rhs => rw [phaseSpace_eq_sum_basis v]
    rw [map_sum]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
      pderivQ_def, pderivP_def]
  rw [stdOmega_def, TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth]
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField hcop

/-- **Eisenhart–Lichnerowicz Symplectic Reduction**: along any integral curve `γ` of the
Hamiltonian vector field of `lorentzianEisenhartHamiltonian`, the null momentum `p_u(s)` is
constant (`e`), `t(s) = t(0) + e * s`, and the projected spatial trajectory `lorBasePhase (γ s)`
satisfies Hamilton's canonical equations for `magneticHamiltonian gInv A V e (t(s))`. -/
theorem eisenhartLichnerowicz_reduction {n : ℕ}
    {gInv : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A : EuclideanSpace ℝ (Fin n) → ℝ → Fin n → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {γ : ℝ → PhaseSpace (n + 2)}
    (hγ : IsMIntegralCurve γ
      ((stdOmega (n + 2)).hamiltonianVectorField (lorentzianEisenhartHamiltonian gInv A V)))
    (hHL : ∀ s, DifferentiableAt ℝ (lorentzianEisenhartHamiltonian gInv A V) (γ s)) :
    (∀ s, (γ s).2 (lorNullIdx n) = (γ 0).2 (lorNullIdx n)) ∧
    (∀ s, (γ s).1 (lorTimeIdx n) = (γ 0).1 (lorTimeIdx n) + (γ 0).2 (lorNullIdx n) * s) ∧
    (∀ s (i : Fin n),
      HasDerivAt (fun τ ↦ (lorBasePhase (γ τ)).1 i)
        (pderivP i
          (magneticHamiltonian gInv A V ((γ 0).2 (lorNullIdx n)) ((γ s).1 (lorTimeIdx n)))
          (lorBasePhase (γ s))) s ∧
      HasDerivAt (fun τ ↦ (lorBasePhase (γ τ)).2 i)
        (-pderivQ i
          (magneticHamiltonian gInv A V ((γ 0).2 (lorNullIdx n)) ((γ s).1 (lorTimeIdx n)))
          (lorBasePhase (γ s))) s) := by
  have hode : ∀ s, HasDerivAt γ
      ((stdOmega (n + 2)).hamiltonianVectorField
        (lorentzianEisenhartHamiltonian gInv A V) (γ s)) s := by
    intro s
    have hon := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
      (hγ.isMIntegralCurveOn Set.univ)) s (Set.mem_univ s)
    exact hasDerivWithinAt_univ.mp hon
  have hQ : ∀ s μ, HasDerivAt (fun τ ↦ (γ τ).1 μ)
      (pderivP μ (lorentzianEisenhartHamiltonian gInv A V) (γ s)) s := fun s μ ↦ by
    let L : PhaseSpace (n + 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).comp (ContinuousLinearMap.fst ℝ _ _)
    have hd := L.hasFDerivAt.comp_hasDerivAt s (hode s)
    rw [hamiltonianVectorField_stdOmega_apply (hHL s)] at hd
    exact hd
  have hP : ∀ s μ, HasDerivAt (fun τ ↦ (γ τ).2 μ)
      (-pderivQ μ (lorentzianEisenhartHamiltonian gInv A V) (γ s)) s := fun s μ ↦ by
    let L : PhaseSpace (n + 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).comp (ContinuousLinearMap.snd ℝ _ _)
    have hd := L.hasFDerivAt.comp_hasDerivAt s (hode s)
    rw [hamiltonianVectorField_stdOmega_apply (hHL s)] at hd
    exact hd
  have hpu_const : ∀ s, (γ s).2 (lorNullIdx n) = (γ 0).2 (lorNullIdx n) := by
    have hd0 : ∀ s, HasDerivAt (fun τ ↦ (γ τ).2 (lorNullIdx n)) 0 s := fun s ↦ by
      simpa using hP s (lorNullIdx n)
    exact fun s ↦ is_const_of_deriv_eq_zero (fun τ ↦ (hd0 τ).differentiableAt)
      (fun τ ↦ (hd0 τ).deriv) s 0
  set e := (γ 0).2 (lorNullIdx n)
  have ht_eq : ∀ s, (γ s).1 (lorTimeIdx n) = (γ 0).1 (lorTimeIdx n) + e * s := by
    have hpt : ∀ x : PhaseSpace (n + 2), DifferentiableAt ℝ
        (lorentzianEisenhartHamiltonian gInv A V) x →
        pderivP (lorTimeIdx n) (lorentzianEisenhartHamiltonian gInv A V) x =
          x.2 (lorNullIdx n) := by
      intro x hx
      rw [pderivP_def, pderiv_along_eq_deriv hx]
      have hray : (fun τ : ℝ ↦ lorentzianEisenhartHamiltonian gInv A V
          (x + τ • pBasisVec (lorTimeIdx n))) =
          fun τ : ℝ ↦ lorentzianEisenhartHamiltonian gInv A V x + τ * x.2 (lorNullIdx n) := by
        funext τ
        simp only [lorentzianEisenhartHamiltonian_apply, Prod.fst_add, Prod.smul_fst,
          pBasisVec_fst, add_zero, smul_zero, Prod.snd_add, Prod.smul_snd, pBasisVec_snd,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsp : ∀ i : Fin n,
            (EuclideanSpace.single (lorTimeIdx n) (1 : ℝ)) (lorSpatialIdx i) = 0 := fun i ↦ by
          simp [lorSpatialIdx, lorTimeIdx]
        have hnu : (EuclideanSpace.single (lorTimeIdx n) (1 : ℝ)) (lorNullIdx n) = 0 := by
          simp [lorTimeIdx, lorNullIdx, Fin.castSucc_ne_last]
        have hti : (EuclideanSpace.single (lorTimeIdx n) (1 : ℝ)) (lorTimeIdx n) = 1 := by
          simp
        simp only [hsp, hnu, hti, mul_zero, add_zero, mul_one]
        ring
      rw [hray]
      simp
    have hdiff0 : ∀ s, HasDerivAt
        (fun τ ↦ (γ τ).1 (lorTimeIdx n) - ((γ 0).1 (lorTimeIdx n) + e * τ)) 0 s := fun s ↦ by
      have h1 := hQ s (lorTimeIdx n)
      rw [hpt (γ s) (hHL s), hpu_const s] at h1
      have h2 : HasDerivAt (fun τ ↦ (γ 0).1 (lorTimeIdx n) + e * τ) e s := by
        simpa using ((hasDerivAt_id s).const_mul e).const_add ((γ 0).1 (lorTimeIdx n))
      convert h1.sub h2 using 1
      simp
    intro s
    have hsub := is_const_of_deriv_eq_zero (fun τ ↦ (hdiff0 τ).differentiableAt)
      (fun τ ↦ (hdiff0 τ).deriv) s 0
    linarith
  refine ⟨hpu_const, ht_eq, fun s i ↦ ?_⟩
  set t := (γ s).1 (lorTimeIdx n)
  set z := lorBasePhase (γ s)
  let embL : PhaseSpace n →ₗ[ℝ] PhaseSpace (n + 2) :=
    { toFun := fun w ↦ lorExtendPhase w 0 0 0 0
      map_add' := fun a b ↦ by
        ext μ <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) μ <;>
          simp [lorExtendPhase, extendPhase_def]
      map_smul' := fun c a ↦ by
        ext μ <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) μ <;>
          simp [lorExtendPhase, extendPhase_def] }
  let emb : PhaseSpace n →L[ℝ] PhaseSpace (n + 2) := embL.toContinuousLinearMap
  let φ : PhaseSpace n → PhaseSpace (n + 2) :=
    fun w ↦ lorExtendPhase w t ((γ s).1 (lorNullIdx n)) ((γ s).2 (lorTimeIdx n)) e
  have hpu_last : e = (γ s).2 (Fin.last (n + 1)) := (hpu_const s).symm
  have hφ_eq : ∀ w : PhaseSpace n, φ w = γ s + emb (w - z) := by
    intro w
    ext μ <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) μ
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, lorNullIdx]
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, lorTimeIdx, t]
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, lorSpatialIdx, z]
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, hpu_last]
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, lorTimeIdx, t]
    · simp [φ, emb, embL, lorExtendPhase, extendPhase_def, lorSpatialIdx, z]
  have hφz : φ z = γ s := by simp [hφ_eq]
  have hφ_fderiv : HasFDerivAt φ emb z := by
    have hfun : φ = fun w ↦ (γ s - emb z) + emb w := by
      funext w
      rw [hφ_eq w, map_sub]
      abel
    rw [hfun]
    exact emb.hasFDerivAt.const_add (γ s - emb z)
  have hHL_comp : HasFDerivAt (fun w ↦ lorentzianEisenhartHamiltonian gInv A V (φ w))
      ((fderiv ℝ (lorentzianEisenhartHamiltonian gInv A V) (γ s)).comp emb) z := by
    have h0 : HasFDerivAt (lorentzianEisenhartHamiltonian gInv A V)
        (fderiv ℝ (lorentzianEisenhartHamiltonian gInv A V) (γ s)) (φ z) := by
      rw [hφz]
      exact (hHL s).hasFDerivAt
    exact h0.comp z hφ_fderiv
  have hcomp_eq : (fun w ↦ lorentzianEisenhartHamiltonian gInv A V (φ w) -
      (γ s).2 (lorTimeIdx n) * e) = magneticHamiltonian gInv A V e t := by
    funext w
    have hbase : lorBaseQ (φ w).1 = w.1 := by
      ext j
      simp [φ, lorExtendPhase, extendPhase_def, lorSpatialIdx]
    have ht' : (φ w).1 (lorTimeIdx n) = t := by
      simp [φ, lorExtendPhase, extendPhase_def, lorTimeIdx]
    have hpt' : (φ w).2 (lorTimeIdx n) = (γ s).2 (lorTimeIdx n) := by
      simp [φ, lorExtendPhase, extendPhase_def, lorTimeIdx]
    have hpu' : (φ w).2 (lorNullIdx n) = e := by
      simp [φ, lorExtendPhase, extendPhase_def, lorNullIdx]
    have hsp' : ∀ j : Fin n, (φ w).2 (lorSpatialIdx j) = w.2 j := fun j ↦ by
      simp [φ, lorExtendPhase, extendPhase_def, lorSpatialIdx]
    rw [lorentzianEisenhartHamiltonian_apply, magneticHamiltonian_apply, hbase, ht', hpt', hpu']
    simp only [hsp']
    ring
  have hmag_fderiv : HasFDerivAt (magneticHamiltonian gInv A V e t)
      ((fderiv ℝ (lorentzianEisenhartHamiltonian gInv A V) (γ s)).comp emb) z := by
    have hconst := hHL_comp.sub_const ((γ s).2 (lorTimeIdx n) * e)
    rw [← hcomp_eq]
    exact hconst
  have hemb_q : emb (qBasisVec i) = qBasisVec (lorSpatialIdx i) := by
    ext μ <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) μ <;>
      simp [emb, embL, lorExtendPhase, extendPhase_def, qBasisVec_def, lorSpatialIdx,
        PiLp.single_apply, Fin.castSucc_inj]
  have hemb_p : emb (pBasisVec i) = pBasisVec (lorSpatialIdx i) := by
    ext μ <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) μ <;>
      simp [emb, embL, lorExtendPhase, extendPhase_def, pBasisVec_def, lorSpatialIdx,
        PiLp.single_apply, Fin.castSucc_inj]
  have hpP_eq : pderivP i (magneticHamiltonian gInv A V e t) z =
      pderivP (lorSpatialIdx i) (lorentzianEisenhartHamiltonian gInv A V) (γ s) := by
    rw [pderivP_def, hmag_fderiv.fderiv, ContinuousLinearMap.comp_apply, hemb_p, ← pderivP_def]
  have hpQ_eq : pderivQ i (magneticHamiltonian gInv A V e t) z =
      pderivQ (lorSpatialIdx i) (lorentzianEisenhartHamiltonian gInv A V) (γ s) := by
    rw [pderivQ_def, hmag_fderiv.fderiv, ContinuousLinearMap.comp_apply, hemb_q, ← pderivQ_def]
  refine ⟨?_, ?_⟩
  · simpa only [lorBasePhase_fst, lorBaseQ_apply, hpP_eq] using hQ s (lorSpatialIdx i)
  · simpa only [lorBasePhase_snd_apply, hpQ_eq] using hP s (lorSpatialIdx i)

end Papers.arxiv_2509_19950
