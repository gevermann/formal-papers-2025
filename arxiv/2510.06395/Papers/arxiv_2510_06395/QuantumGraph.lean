module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Lawrie, Oliver M. Brown, "A
   Flux-Tunable Discrete Angular Filter", arXiv:2510.06395 (v2),
   https://arxiv.org/abs/2510.06395, DOI: https://doi.org/10.12693/APhysPolA.148.S25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Magnetic Quantum Graph Model and Helical Solenoid Geometry

This module formalizes the geometric, graph-theoretic, and differential-operator setup of Section 2
of Lawrie and Brown (`arXiv:2510.06395v2`, `apssamp.tex`):

1. **Periodic metric graph $\Gamma(\mathcal{V}, \mathcal{E}, L)$**: Vertices indexed by
   $m \in \mathbb{Z}$ along the $Y$-axis with period $\ell > 0$, semi-infinite left/right leads
   $l_m, r_m$, and finite helical bonds $u_m, d_m$ of length $\ell_\mu > 0$ connecting $m$ to
   $m \pm \mu$ ($\mu \ge 1$), formalized via `MetricGraph ℤ ℤ (ℤ × Bool)` with vertex degree $4$
   and bidirectional edge coordinates $z_{m+\mu, d} = \ell_\mu - z_{m, u}$.
2. **One-dimensional magnetic Schrödinger operator & $\delta$-type vertex conditions**: The
   covariant derivative $(-i \partial_z + A)\psi$, the operator $(-i \partial_z + A)^2 \psi$,
   plane-wave Bloch solutions $\psi_{m,e}$, $\delta$-type vertex continuity and flux conditions,
   and gauge equivalence to the potential-free Kirchhoff–$\delta$ system with Aharonov–Bohm
   bond holonomy $\Phi$.
3. **Helical solenoid parameterization & magnetic flux integral**: Cylindrical-coordinate helix
   $\mathbf{r}_u : [0, \ell_\mu] \to \mathbb{R}^3$ of radius $R$ ($2\pi R \le \ell_\mu$) wound
   around a solenoid carrying flux $\Phi$, proving unit arc-length speed and line integral
   $\int_u \mathbf{A} \cdot d\mathbf{r}_u = \Phi$.

## Main declarations

- `filterMetricGraph`, `StarChannel`, `starEquivIncidHalfEdge`,
  `filterMetricGraph_vertexDegree_eq_four`, `bidirectional_coord_rel`,
  `edgeMap_reverse_endpoints`
- `magMomentumOp`, `magSchrodingerOp`, `magPlaneWave`, `magPlaneWave_is_solution`,
  `SatisfiesDeltaBC`, `gaugeTransform`, `gaugeTransform_magPlaneWave`,
  `gaugeTransform_magPlaneWave_helmholtz`, `satisfiesDeltaBC_iff_gaugeTransform`,
  `aharonovBohm_bond_gluing`, `bond_amplitude_transfer`
- `helixParam`, `helixParam_speed_sq`, `helix_vectorPotential_integral_eq_flux`,
  `helix_cylindrical_order_erratum`

## Source correspondence

- `apssamp.tex`:
  - Section 2 (`\label{sec: Modelling the Filter via Quantum Graph Theory}`, lines 209–252):
    metric graph $\Gamma(\mathcal{V}, \mathcal{E}, L)$, star
    $\mathcal{S}_m = \{l_m, r_m, d_m, u_m\}$, Eqs. (`\ref{eq:schrodinger}`),
    (`\ref{eq:schrodingersolution}`), (`\ref{eq:continuity}`), (`\ref{eq:kirchoff}`),
    (`\ref{eq:gaugetransformedcontinuity}`), (`\ref{eq:gaugetransformedkirchoff}`),
    and (`\ref{eq:aharonovbohm}`).
  - Section 2 (`\label{eq:transfer}`, lines 303–332): helical parameterization $\mathbf{r}_u$,
    vector potential $\mathbf{A}$, line integral $\int_u \mathbf{A} \cdot d\mathbf{r}_u = \Phi$,
    and bond amplitude transfer relations.
-/

public section

namespace Papers.arxiv_2510_06395

open Complex MetricGraph

/-! ### 1. Periodic Metric Graph and 4-Valent Vertex Star -/

/-- The periodic metric graph $\Gamma(\mathcal{V}, \mathcal{E}, L)$ of the discrete angular filter:
vertices are indexed by $m \in \mathbb{Z}$, each bounded edge $b_m \in \mathbb{Z}$ connects
$\mathrm{src}(b_m) = m$ to $\mathrm{tgt}(b_m) = m + \mu$ with length $\ell_\mu > 0$, and each
vertex $m$ carries two semi-infinite leads $(m, \mathrm{false}) = l_m$ and
$(m, \mathrm{true}) = r_m$. -/
@[expose] def filterMetricGraph (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) : MetricGraph ℤ ℤ (ℤ × Bool) where
  src m := m
  tgt m := m + (μ : ℤ)
  edgeLenPos _ := ⟨ℓ_μ, hℓ⟩
  rayOrigin r := r.1

@[simp]
lemma filterMetricGraph_src (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (m : ℤ) :
    (filterMetricGraph μ ℓ_μ hℓ).src m = m := rfl

@[simp]
lemma filterMetricGraph_tgt (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (m : ℤ) :
    (filterMetricGraph μ ℓ_μ hℓ).tgt m = m + (μ : ℤ) := rfl

@[simp]
lemma filterMetricGraph_edgeLen (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (m : ℤ) :
    (filterMetricGraph μ ℓ_μ hℓ).edgeLen m = ℓ_μ := rfl

@[simp]
lemma filterMetricGraph_rayOrigin (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (r : ℤ × Bool) :
    (filterMetricGraph μ ℓ_μ hℓ).rayOrigin r = r.1 := rfl

/-- The four local channels $\mathcal{S}_m = \{l_m, r_m, d_m, u_m\}$ incident to vertex $m$:
left lead `l`, right lead `r`, downward bond `d` (toward $m - \mu$), and upward bond `u`
(toward $m + \mu$). -/
inductive StarChannel : Type
  | l
  | r
  | d
  | u
  deriving DecidableEq, Repr

instance : Fintype StarChannel where
  elems := {.l, .r, .d, .u}
  complete c := by cases c <;> simp

@[simp]
lemma card_starChannel : Fintype.card StarChannel = 4 := rfl

/-- Explicit bijection between the four star channels $\mathcal{S}_m = \{l_m, r_m, d_m, u_m\}$ and
the incident half-edges of `filterMetricGraph μ ℓ_μ hℓ` at vertex $m$. -/
def starEquivIncidHalfEdge (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (m : ℤ) :
    StarChannel ≃ (filterMetricGraph μ ℓ_μ hℓ).IncidHalfEdge m where
  toFun
    | .l => .ray (m, false) rfl
    | .r => .ray (m, true) rfl
    | .d => .inEdge (m - (μ : ℤ)) (sub_add_cancel m (μ : ℤ))
    | .u => .outEdge m rfl
  invFun
    | .ray (_, false) _ => .l
    | .ray (_, true) _ => .r
    | .inEdge _ _ => .d
    | .outEdge _ _ => .u
  left_inv c := by cases c <;> rfl
  right_inv h := by
    cases h with
    | outEdge e he =>
      simp only [filterMetricGraph_src] at he
      subst he
      rfl
    | inEdge e he =>
      simp only [filterMetricGraph_tgt] at he
      have he' : e = m - (μ : ℤ) := eq_sub_of_add_eq he
      subst he'
      rfl
    | ray r hr =>
      cases r with
      | mk m' b =>
        simp only [filterMetricGraph_rayOrigin] at hr
        subst hr
        cases b <;> rfl

/-- Every vertex $m \in \mathbb{Z}$ of `filterMetricGraph μ ℓ_μ hℓ` has valency
$v = |\mathcal{S}_m| = 4$. -/
theorem filterMetricGraph_vertexDegree_eq_four (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ)
    (m : ℤ) : (filterMetricGraph μ ℓ_μ hℓ).vertexDegree m = 4 := by
  rw [MetricGraph.vertexDegree_def,
    Nat.card_congr (starEquivIncidHalfEdge μ ℓ_μ hℓ m).symm,
    Nat.card_eq_fintype_card, card_starChannel]

/-- Bidirectional edge parameterization identity $z_{m+\mu, d} = \ell_\mu - z_{m, u}$ relating the
local edge coordinates from vertex $m$ and vertex $m + \mu$. -/
lemma bidirectional_coord_rel (ℓ_μ z : ℝ) : (ℓ_μ - (ℓ_μ - z)) = z := sub_sub_cancel ℓ_μ z

/-- In `filterMetricGraph`, reversing the bond coordinate $z \mapsto \ell_\mu - z$ maps the
terminal vertex $m + \mu$ at $z = 0$ to `.vertex (m + μ)` and the initial vertex $m$ at
$z = \ell_\mu$ to `.vertex m`. -/
theorem edgeMap_reverse_endpoints (μ : ℕ) (ℓ_μ : ℝ) (hℓ : 0 < ℓ_μ) (m : ℤ) :
    (filterMetricGraph μ ℓ_μ hℓ).edgeMap m (ℓ_μ - 0) = .vertex (m + (μ : ℤ)) ∧
      (filterMetricGraph μ ℓ_μ hℓ).edgeMap m (ℓ_μ - ℓ_μ) = .vertex m := by
  constructor
  · rw [sub_zero]
    exact (filterMetricGraph μ ℓ_μ hℓ).edgeMap_of_ge_edgeLen m (by simp)
  · rw [sub_self, MetricGraph.edgeMap_zero, filterMetricGraph_src]

/-! ### 2. 1D Magnetic Schrödinger Equation and Gauge Transformation -/

/-- The one-dimensional magnetic covariant momentum operator
$(-i \partial_z + A)\psi(z) = -i \psi'(z) + A \psi(z)$ on an edge with magnetic potential
$A \in \mathbb{R}$. -/
@[expose] noncomputable def magMomentumOp (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  -I * deriv ψ z + (A : ℂ) * ψ z

lemma magMomentumOp_def (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) :
    magMomentumOp A ψ z = -I * deriv ψ z + (A : ℂ) * ψ z := rfl

/-- The one-dimensional magnetic Schrödinger operator $(-i \partial_z + A)^2 \psi(z)$. -/
@[expose] noncomputable def magSchrodingerOp (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  magMomentumOp A (magMomentumOp A ψ) z

lemma magSchrodingerOp_def (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) :
    magSchrodingerOp A ψ z = magMomentumOp A (magMomentumOp A ψ) z := rfl

/-- Plane-wave Bloch solution on edge $e$ attached to vertex $m$
(Eq. (`\ref{eq:schrodingersolution}`)):
$$\psi_{m,e}(z) = e^{i(\kappa_y m \ell - A_{m,e} z)} \left(a^{\mathrm{out}}_e e^{i k z} +
a^{\mathrm{in}}_e e^{-i k z}\right).$$ -/
@[expose] noncomputable def magPlaneWave (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) : ℂ :=
  exp (I * ((κ_y * (m : ℝ) * ℓ - A * z : ℝ) : ℂ)) *
    (aOut * exp (I * ((k * z : ℝ) : ℂ)) + aIn * exp (-I * ((k * z : ℝ) : ℂ)))

lemma magPlaneWave_def (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) :
    magPlaneWave k κ_y ℓ A m aOut aIn z =
      exp (I * ((κ_y * (m : ℝ) * ℓ - A * z : ℝ) : ℂ)) *
        (aOut * exp (I * ((k * z : ℝ) : ℂ)) + aIn * exp (-I * ((k * z : ℝ) : ℂ))) := rfl

@[simp]
lemma magPlaneWave_zero (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) :
    magPlaneWave k κ_y ℓ A m aOut aIn 0 =
      exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * (aOut + aIn) := by
  simp [magPlaneWave_def]

private lemma hasDerivAt_cexp_linear (c : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (c * (t : ℂ))) (c * exp (c * (z : ℂ))) z := by
  have h0 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z :=
    (Complex.ofRealCLM.hasFDerivAt (x := z)).hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c z := by
    simpa using h0.const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ exp (c * (t : ℂ))) (exp (c * (z : ℂ)) * c) z :=
    (Complex.hasDerivAt_exp (c * (z : ℂ))).comp z h1
  simpa [mul_comm] using h2

private lemma magPlaneWave_eq_sum_exp (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) :
    magPlaneWave k κ_y ℓ A m aOut aIn z =
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aOut) *
        exp ((I * ((k - A : ℝ) : ℂ)) * (z : ℂ)) +
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aIn) *
        exp ((I * ((-k - A : ℝ) : ℂ)) * (z : ℂ)) := by
  simp only [magPlaneWave_def, ofReal_sub, ofReal_mul, ofReal_neg]
  rw [mul_add]
  congr 1
  · calc
      exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z)) * (aOut * exp (I * (↑k * ↑z)))
        = aOut * (exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z)) * exp (I * (↑k * ↑z))) := by ring
      _ = aOut * exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z) + I * (↑k * ↑z)) := by
        rw [← Complex.exp_add]
      _ = aOut * exp (I * (↑κ_y * ↑m * ↑ℓ) + I * (↑k - ↑A) * ↑z) := by
        congr 2; ring
      _ = (exp (I * (↑κ_y * ↑m * ↑ℓ)) * aOut) * exp (I * (↑k - ↑A) * ↑z) := by
        rw [Complex.exp_add]; ring
  · calc
      exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z)) * (aIn * exp (-I * (↑k * ↑z)))
        = aIn * (exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z)) * exp (-I * (↑k * ↑z))) := by ring
      _ = aIn * exp (I * (↑κ_y * ↑m * ↑ℓ - ↑A * ↑z) + -I * (↑k * ↑z)) := by
        rw [← Complex.exp_add]
      _ = aIn * exp (I * (↑κ_y * ↑m * ↑ℓ) + I * (-↑k - ↑A) * ↑z) := by
        congr 2; ring
      _ = (exp (I * (↑κ_y * ↑m * ↑ℓ)) * aIn) * exp (I * (-↑k - ↑A) * ↑z) := by
        rw [Complex.exp_add]; ring

private lemma magMomentumOp_magPlaneWave (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) :
    magMomentumOp A (magPlaneWave k κ_y ℓ A m aOut aIn) =
      magPlaneWave k κ_y ℓ A m ((k : ℂ) * aOut) (-(k : ℂ) * aIn) := by
  ext z
  have hfn : magPlaneWave k κ_y ℓ A m aOut aIn = fun t : ℝ ↦
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aOut) *
        exp ((I * ((k - A : ℝ) : ℂ)) * (t : ℂ)) +
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aIn) *
        exp ((I * ((-k - A : ℝ) : ℂ)) * (t : ℂ)) :=
    funext (magPlaneWave_eq_sum_exp k κ_y ℓ A m aOut aIn)
  have hd1 := (hasDerivAt_cexp_linear (I * ((k - A : ℝ) : ℂ)) z).const_mul
    (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aOut)
  have hd2 := (hasDerivAt_cexp_linear (I * ((-k - A : ℝ) : ℂ)) z).const_mul
    (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aIn)
  have hderiv : deriv (magPlaneWave k κ_y ℓ A m aOut aIn) z =
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aOut) *
        ((I * ((k - A : ℝ) : ℂ)) * exp ((I * ((k - A : ℝ) : ℂ)) * (z : ℂ))) +
      (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * aIn) *
        ((I * ((-k - A : ℝ) : ℂ)) * exp ((I * ((-k - A : ℝ) : ℂ)) * (z : ℂ))) := by
    rw [hfn]
    exact (hd1.add hd2).deriv
  rw [magMomentumOp_def, hderiv, magPlaneWave_eq_sum_exp, magPlaneWave_eq_sum_exp]
  simp only [ofReal_sub, ofReal_neg]
  ring_nf
  simp only [I_sq]
  ring

/-- Verification of Eq. (`\ref{eq:schrodinger}`): every plane wave
`magPlaneWave k κ_y ℓ A m aOut aIn` solves the one-dimensional magnetic Schrödinger equation
$(-i \partial_z + A)^2 \psi = k^2 \psi$ identically on $\mathbb{R}$. -/
theorem magPlaneWave_is_solution (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) :
    magSchrodingerOp A (magPlaneWave k κ_y ℓ A m aOut aIn) z =
      (k : ℂ) ^ 2 * magPlaneWave k κ_y ℓ A m aOut aIn z := by
  rw [magSchrodingerOp_def, magMomentumOp_magPlaneWave, magMomentumOp_magPlaneWave,
    magPlaneWave_def, magPlaneWave_def]
  ring

/-- $\delta$-type vertex boundary conditions at vertex $m$ with strength parameter
$\lambda \in \mathbb{C}$ and edge magnetic potentials $A_e \in \mathbb{R}$
(Eqs. (`\ref{eq:continuity}`) and (`\ref{eq:kirchoff}`)): continuity $\psi_e(0) = \psi_{e'}(0)$
across all $e, e' \in \mathcal{S}_m$, and
$\sum_{e \in \mathcal{S}_m} (\partial_z \psi_e(0) - i A_e \psi_e(0)) = \lambda \psi_l(0)$. -/
def SatisfiesDeltaBC (lam : ℂ) (A : StarChannel → ℝ) (ψ : StarChannel → ℝ → ℂ) : Prop :=
  (∀ e e' : StarChannel, ψ e 0 = ψ e' 0) ∧
    (∑ e : StarChannel, (deriv (ψ e) 0 - I * (A e : ℂ) * ψ e 0)) = lam * ψ .l 0

lemma satisfiesDeltaBC_iff (lam : ℂ) (A : StarChannel → ℝ) (ψ : StarChannel → ℝ → ℂ) :
    SatisfiesDeltaBC lam A ψ ↔
      (∀ e e' : StarChannel, ψ e 0 = ψ e' 0) ∧
        (∑ e : StarChannel, (deriv (ψ e) 0 - I * (A e : ℂ) * ψ e 0)) = lam * ψ .l 0 := Iff.rfl

/-- Gauge transformation removing the constant magnetic potential $A$ along an edge (Section 2,
`apssamp.tex` lines 236–239):
$$\phi(z) = e^{i \int_0^z A\, ds}\,\psi(z) = e^{i A z}\,\psi(z).$$ -/
@[expose] noncomputable def gaugeTransform (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  exp (I * ((A * z : ℝ) : ℂ)) * ψ z

lemma gaugeTransform_def (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) :
    gaugeTransform A ψ z = exp (I * ((A * z : ℝ) : ℂ)) * ψ z := rfl

/-- The phase factor in `gaugeTransform` equals $\exp(i \int_0^z A\, ds)$ as written in
Section 2 (`apssamp.tex`, lines 236–239). -/
lemma gaugeTransform_eq_integral (A : ℝ) (ψ : ℝ → ℂ) (z : ℝ) :
    gaugeTransform A ψ z = exp (I * ((∫ _ in (0 : ℝ)..z, A : ℝ) : ℂ)) * ψ z := by
  simp [gaugeTransform_def, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Under `gaugeTransform A`, the magnetic plane wave $\psi_{m,e}$ transforms to the
potential-free plane wave
$\phi_{m,e}(z) = e^{i \kappa_y m \ell}(a^{\mathrm{out}}_e e^{ikz} + a^{\mathrm{in}}_e e^{-ikz})$. -/
theorem gaugeTransform_magPlaneWave (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) :
    gaugeTransform A (magPlaneWave k κ_y ℓ A m aOut aIn) z =
      magPlaneWave k κ_y ℓ 0 m aOut aIn z := by
  simp only [gaugeTransform_def, magPlaneWave_def, zero_mul, sub_zero, ofReal_sub, ofReal_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The gauge-transformed wave function $\phi_{m,e}$ solves the potential-free Helmholtz equation
$-\partial_z^2 \phi_{m,e}(z) = k^2 \phi_{m,e}(z)$. -/
theorem gaugeTransform_magPlaneWave_helmholtz (k κ_y ℓ A : ℝ) (m : ℤ) (aOut aIn : ℂ) (z : ℝ) :
    -deriv (deriv (gaugeTransform A (magPlaneWave k κ_y ℓ A m aOut aIn))) z =
      (k : ℂ) ^ 2 * gaugeTransform A (magPlaneWave k κ_y ℓ A m aOut aIn) z := by
  have hfn : gaugeTransform A (magPlaneWave k κ_y ℓ A m aOut aIn) =
      magPlaneWave k κ_y ℓ 0 m aOut aIn :=
    funext (gaugeTransform_magPlaneWave k κ_y ℓ A m aOut aIn)
  rw [hfn]
  have hsol := magPlaneWave_is_solution k κ_y ℓ 0 m aOut aIn z
  rw [magSchrodingerOp_def, magMomentumOp_magPlaneWave, magMomentumOp_magPlaneWave] at hsol
  have h1 : deriv (magPlaneWave k κ_y ℓ 0 m aOut aIn) =
      fun t ↦ I * magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn) t := by
    ext t
    have hm := congr_fun (magMomentumOp_magPlaneWave k κ_y ℓ 0 m aOut aIn) t
    simp only [magMomentumOp_def, ofReal_zero, zero_mul, add_zero] at hm
    calc
      deriv (magPlaneWave k κ_y ℓ 0 m aOut aIn) t =
          I * (-I * deriv (magPlaneWave k κ_y ℓ 0 m aOut aIn) t) := by
        rw [← mul_assoc]
        simp [I_mul_I]
      _ = I * magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn) t := by rw [hm]
  rw [h1]
  have h2 : deriv (fun t ↦ I * magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn) t) z =
      I * (I * magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * ((k : ℂ) * aOut))
        (-(k : ℂ) * (-(k : ℂ) * aIn)) z) := by
    have hd : DifferentiableAt ℝ
        (magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn)) z := by
      rw [funext (magPlaneWave_eq_sum_exp k κ_y ℓ 0 m _ _)]
      exact ((hasDerivAt_cexp_linear _ z).differentiableAt.const_mul _).add
        ((hasDerivAt_cexp_linear _ z).differentiableAt.const_mul _)
    rw [deriv_const_mul _ hd]
    congr 1
    have hm2 := congr_fun
      (magMomentumOp_magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn)) z
    simp only [magMomentumOp_def, ofReal_zero, zero_mul, add_zero] at hm2
    calc
      deriv (magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn)) z =
          I * (-I * deriv (magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * aOut) (-(k : ℂ) * aIn)) z) := by
        rw [← mul_assoc]
        simp [I_mul_I]
      _ = I * magPlaneWave k κ_y ℓ 0 m ((k : ℂ) * ((k : ℂ) * aOut))
            (-(k : ℂ) * (-(k : ℂ) * aIn)) z := by rw [hm2]
  rw [h2, ← mul_assoc, I_mul_I]
  simp only [neg_mul, one_mul, neg_neg, magPlaneWave_def]
  ring

private lemma deriv_gaugeTransform_zero {A : ℝ} {ψ : ℝ → ℂ} (hψ : DifferentiableAt ℝ ψ 0) :
    deriv (gaugeTransform A ψ) 0 = I * (A : ℂ) * ψ 0 + deriv ψ 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ exp (I * ((A * t : ℝ) : ℂ))) (I * (A : ℂ)) 0 := by
    have h1 := hasDerivAt_cexp_linear (I * (A : ℂ)) 0
    simpa [ofReal_mul, mul_assoc] using h1
  have hprod := hexp.mul hψ.hasDerivAt
  have hdef : gaugeTransform A ψ = (fun t : ℝ ↦ exp (I * ((A * t : ℝ) : ℂ))) * ψ := rfl
  rw [hdef]
  simpa using hprod.deriv

/-- Equivalence of $\delta$-type vertex boundary conditions on $\psi$ with standard potential-free
Kirchhoff–$\delta$ conditions on $\phi_e = \mathrm{gaugeTransform}(A_e, \psi_e)$ (Eqs.
(`\ref{eq:gaugetransformedcontinuity}`)–(`\ref{eq:gaugetransformedkirchoff}`)) when
$A_l = A_r = 0$ and $A_d = -A_u$. -/
theorem satisfiesDeltaBC_iff_gaugeTransform {lam : ℂ} {A : StarChannel → ℝ}
    (hAl : A .l = 0) (hAr : A .r = 0) (hAdu : A .d = -A .u)
    {ψ : StarChannel → ℝ → ℂ} (hψ : ∀ e, DifferentiableAt ℝ (ψ e) 0) :
    SatisfiesDeltaBC lam A ψ ↔
      SatisfiesDeltaBC lam 0 (fun e ↦ gaugeTransform (A e) (ψ e)) := by
  have hzero : ∀ e, gaugeTransform (A e) (ψ e) 0 = ψ e 0 := fun e ↦ by
    simp [gaugeTransform_def]
  have hsumA : A .l + A .r + A .d + A .u = 0 := by linarith
  constructor
  · rintro ⟨hcont, hflux⟩
    refine ⟨fun e e' ↦ ?_, ?_⟩
    · dsimp only
      rw [hzero, hzero]
      exact hcont e e'
    · simp only [Pi.zero_apply, ofReal_zero, mul_zero, zero_mul, sub_zero, hzero]
      have hderiv_sum :
          (∑ e : StarChannel, deriv (gaugeTransform (A e) (ψ e)) 0) =
            (∑ e : StarChannel, (deriv (ψ e) 0 - I * (A e : ℂ) * ψ e 0)) +
              2 * I * ((A .l + A .r + A .d + A .u : ℝ) : ℂ) * ψ .l 0 := by
        simp only [deriv_gaugeTransform_zero (hψ _)]
        have hr : ψ .r 0 = ψ .l 0 := hcont .r .l
        have hd : ψ .d 0 = ψ .l 0 := hcont .d .l
        have hu : ψ .u 0 = ψ .l 0 := hcont .u .l
        have hcard : (Finset.univ : Finset StarChannel) = {.l, .r, .d, .u} := rfl
        simp only [hcard, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton, ofReal_add]
        rw [hr, hd, hu]
        ring
      rw [hderiv_sum, hsumA, ofReal_zero, mul_zero, zero_mul, add_zero]
      exact hflux
  · rintro ⟨hcont, hflux⟩
    have hcont' : ∀ e e' : StarChannel, ψ e 0 = ψ e' 0 := fun e e' ↦ by
      have hce := hcont e e'
      dsimp only at hce
      rwa [hzero, hzero] at hce
    refine ⟨hcont', ?_⟩
    simp only [Pi.zero_apply, ofReal_zero, mul_zero, zero_mul, sub_zero, hzero] at hflux
    have hderiv_sum :
        (∑ e : StarChannel, deriv (gaugeTransform (A e) (ψ e)) 0) =
          (∑ e : StarChannel, (deriv (ψ e) 0 - I * (A e : ℂ) * ψ e 0)) +
            2 * I * ((A .l + A .r + A .d + A .u : ℝ) : ℂ) * ψ .l 0 := by
      simp only [deriv_gaugeTransform_zero (hψ _)]
      have hr : ψ .r 0 = ψ .l 0 := hcont' .r .l
      have hd : ψ .d 0 = ψ .l 0 := hcont' .d .l
      have hu : ψ .u 0 = ψ .l 0 := hcont' .u .l
      have hcard : (Finset.univ : Finset StarChannel) = {.l, .r, .d, .u} := rfl
      simp only [hcard, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton, ofReal_add]
      rw [hr, hd, hu]
      ring
    rw [hderiv_sum, hsumA, ofReal_zero, mul_zero, zero_mul, add_zero] at hflux
    exact hflux

/-- Aharonov–Bohm bond gluing relation (Eq. (`\ref{eq:aharonovbohm}`)): if
$\phi_u(z) = e^{i A_u z}\psi_u(z)$ and $\phi_d(0) = \psi_d(0)$ satisfy physical continuity
$\psi_u(\ell_\mu) = \psi_d(0)$ with integrated flux $\Phi = A_u \ell_\mu$, then
$\phi_u(\ell_\mu) = e^{i\Phi} \phi_d(0)$. -/
theorem aharonovBohm_bond_gluing {A_u ℓ_μ Φ : ℝ} (hΦ : A_u * ℓ_μ = Φ)
    {ψ_u ψ_d : ℝ → ℂ} (hglue : ψ_u ℓ_μ = ψ_d 0) :
    gaugeTransform A_u ψ_u ℓ_μ = exp (I * (Φ : ℂ)) * gaugeTransform (-A_u) ψ_d 0 := by
  simp only [gaugeTransform_def, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hΦ, hglue]

/-- Bond amplitude transfer relations (Eq. (`\ref{eq:transfer}`)): Bloch periodicity and
Aharonov–Bohm phase matching $e^{i\Phi}\phi_{m,u}(\ell_\mu) = \phi_{m+\mu, d}(0)$ and
$e^{-i\Phi}\phi_{m,d}(\ell_\mu) = \phi_{m-\mu, u}(0)$ yield
$a^{\mathrm{in}}_d = e^{ik\ell_\mu} e^{-i(\kappa_y \mu \ell - \Phi)} a^{\mathrm{out}}_u$ and
$a^{\mathrm{in}}_u = e^{ik\ell_\mu} e^{i(\kappa_y \mu \ell - \Phi)} a^{\mathrm{out}}_d$. -/
theorem bond_amplitude_transfer (k κ_y ℓ ℓ_μ Φ : ℝ) (μ : ℕ)
    (aOutD aOutU : ℂ) :
    let aInD := exp (I * ((k * ℓ_μ : ℝ) : ℂ)) *
      exp (-I * (((κ_y * (μ : ℝ) * ℓ - Φ : ℝ) : ℂ))) * aOutU
    let aInU := exp (I * ((k * ℓ_μ : ℝ) : ℂ)) *
      exp (I * (((κ_y * (μ : ℝ) * ℓ - Φ : ℝ) : ℂ))) * aOutD
    ∀ m : ℤ,
      exp (I * (Φ : ℂ)) * magPlaneWave k κ_y ℓ 0 m aOutU aInU ℓ_μ =
        magPlaneWave k κ_y ℓ 0 (m + (μ : ℤ)) aOutD aInD 0 ∧
      exp (-I * (Φ : ℂ)) * magPlaneWave k κ_y ℓ 0 m aOutD aInD ℓ_μ =
        magPlaneWave k κ_y ℓ 0 (m - (μ : ℤ)) aOutU aInU 0 := by
  intro aInD aInU m
  constructor
  · simp only [magPlaneWave_def, zero_mul, sub_zero, mul_zero, ofReal_zero, Complex.exp_zero,
      mul_one, Int.cast_add, Int.cast_natCast, ofReal_add, ofReal_mul, ofReal_sub,
      ofReal_intCast, ofReal_natCast, aInD, aInU]
    have h1 : exp (I * ↑Φ) *
        (exp (I * (↑κ_y * ↑m * ↑ℓ)) * (aOutU * exp (I * (↑k * ↑ℓ_μ)))) =
        exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ)) *
          (exp (I * (↑k * ↑ℓ_μ)) * exp (-I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutU) := by
      calc
        exp (I * ↑Φ) * (exp (I * (↑κ_y * ↑m * ↑ℓ)) * (aOutU * exp (I * (↑k * ↑ℓ_μ))))
          = aOutU * (exp (I * ↑Φ) * exp (I * (↑κ_y * ↑m * ↑ℓ)) * exp (I * (↑k * ↑ℓ_μ))) := by
            ring
        _ = aOutU * exp (I * ↑Φ + I * (↑κ_y * ↑m * ↑ℓ) + I * (↑k * ↑ℓ_μ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
        _ = aOutU * exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ) +
              (I * (↑k * ↑ℓ_μ) + -I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ))) := by
            congr 2; ring
        _ = exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ)) *
              (exp (I * (↑k * ↑ℓ_μ)) * exp (-I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutU) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
    have h2 : exp (I * ↑Φ) *
        (exp (I * (↑κ_y * ↑m * ↑ℓ)) *
          (exp (I * (↑k * ↑ℓ_μ)) * exp (I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutD *
            exp (-I * (↑k * ↑ℓ_μ)))) =
        exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ)) * aOutD := by
      calc
        exp (I * ↑Φ) * (exp (I * (↑κ_y * ↑m * ↑ℓ)) *
            (exp (I * (↑k * ↑ℓ_μ)) * exp (I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutD *
              exp (-I * (↑k * ↑ℓ_μ))))
          = aOutD * (exp (I * ↑Φ) * exp (I * (↑κ_y * ↑m * ↑ℓ)) *
              exp (I * (↑k * ↑ℓ_μ)) * exp (I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) *
              exp (-I * (↑k * ↑ℓ_μ))) := by ring
        _ = aOutD * exp (I * ↑Φ + I * (↑κ_y * ↑m * ↑ℓ) +
              I * (↑k * ↑ℓ_μ) + I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ) + -I * (↑k * ↑ℓ_μ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        _ = aOutD * exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ)) := by
            congr 2; ring
        _ = exp (I * (↑κ_y * (↑m + ↑μ) * ↑ℓ)) * aOutD := by ring
    rw [mul_add, mul_add, add_comm aOutD]
    rw [mul_add]
    exact congrArg₂ (· + ·) h1 h2
  · simp only [magPlaneWave_def, zero_mul, sub_zero, mul_zero, ofReal_zero, Complex.exp_zero,
      mul_one, Int.cast_sub, Int.cast_natCast, ofReal_sub, ofReal_mul,
      ofReal_intCast, ofReal_natCast, aInD, aInU]
    have h1 : exp (-I * ↑Φ) *
        (exp (I * (↑κ_y * ↑m * ↑ℓ)) * (aOutD * exp (I * (↑k * ↑ℓ_μ)))) =
        exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ)) *
          (exp (I * (↑k * ↑ℓ_μ)) * exp (I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutD) := by
      calc
        exp (-I * ↑Φ) * (exp (I * (↑κ_y * ↑m * ↑ℓ)) * (aOutD * exp (I * (↑k * ↑ℓ_μ))))
          = aOutD * (exp (-I * ↑Φ) * exp (I * (↑κ_y * ↑m * ↑ℓ)) * exp (I * (↑k * ↑ℓ_μ))) := by
            ring
        _ = aOutD * exp (-I * ↑Φ + I * (↑κ_y * ↑m * ↑ℓ) + I * (↑k * ↑ℓ_μ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
        _ = aOutD * exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ) +
              (I * (↑k * ↑ℓ_μ) + I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ))) := by
            congr 2; ring
        _ = exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ)) *
              (exp (I * (↑k * ↑ℓ_μ)) * exp (I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutD) := by
            rw [Complex.exp_add, Complex.exp_add]; ring
    have h2 : exp (-I * ↑Φ) *
        (exp (I * (↑κ_y * ↑m * ↑ℓ)) *
          (exp (I * (↑k * ↑ℓ_μ)) * exp (-I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutU *
            exp (-I * (↑k * ↑ℓ_μ)))) =
        exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ)) * aOutU := by
      calc
        exp (-I * ↑Φ) * (exp (I * (↑κ_y * ↑m * ↑ℓ)) *
            (exp (I * (↑k * ↑ℓ_μ)) * exp (-I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) * aOutU *
              exp (-I * (↑k * ↑ℓ_μ))))
          = aOutU * (exp (-I * ↑Φ) * exp (I * (↑κ_y * ↑m * ↑ℓ)) *
              exp (I * (↑k * ↑ℓ_μ)) * exp (-I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ)) *
              exp (-I * (↑k * ↑ℓ_μ))) := by ring
        _ = aOutU * exp (-I * ↑Φ + I * (↑κ_y * ↑m * ↑ℓ) +
              I * (↑k * ↑ℓ_μ) + -I * (↑κ_y * ↑μ * ↑ℓ - ↑Φ) + -I * (↑k * ↑ℓ_μ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        _ = aOutU * exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ)) := by
            congr 2; ring
        _ = exp (I * (↑κ_y * (↑m - ↑μ) * ↑ℓ)) * aOutU := by ring
    rw [mul_add, mul_add, add_comm aOutU]
    rw [mul_add]
    exact congrArg₂ (· + ·) h1 h2

/-! ### 3. Helical Solenoid Geometry and Magnetic Flux Integral -/

/-- Euclidean helix parameterization $\mathbf{r}_u : [0, \ell_\mu] \to \mathbb{R}^3$ (in
`EuclideanSpace ℝ (Fin 3)`) of an upward bond wound once around a solenoid of radius $R$ along
the $Y$-axis (Section 2, `apssamp.tex` lines 307–310):
$$X(s) = R \cos\left(\frac{2\pi s}{\ell_\mu}\right),\quad
Y(s) = s \sqrt{1 - \left(\frac{2\pi R}{\ell_\mu}\right)^2},\quad
Z(s) = R \sin\left(\frac{2\pi s}{\ell_\mu}\right).$$ -/
@[expose] noncomputable def helixParam (R ℓ_μ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[R * Real.cos (2 * Real.pi * s / ℓ_μ),
     s * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2),
     R * Real.sin (2 * Real.pi * s / ℓ_μ)]

lemma helixParam_apply_zero (R ℓ_μ s : ℝ) :
    helixParam R ℓ_μ s 0 = R * Real.cos (2 * Real.pi * s / ℓ_μ) := rfl

lemma helixParam_apply_one (R ℓ_μ s : ℝ) :
    helixParam R ℓ_μ s 1 = s * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) := rfl

lemma helixParam_apply_two (R ℓ_μ s : ℝ) :
    helixParam R ℓ_μ s 2 = R * Real.sin (2 * Real.pi * s / ℓ_μ) := rfl

/-- The tangent vector of `helixParam R ℓ_μ` at `s` has Euclidean norm squared equal to $1$
whenever $2\pi R \le \ell_\mu$, confirming that $s \in [0, \ell_\mu]$ is an arc-length
parameterization of total length $\ell_\mu$. -/
theorem helixParam_speed_sq {R ℓ_μ : ℝ} (hR : (2 * Real.pi * R / ℓ_μ) ^ 2 ≤ 1)
    (s : ℝ) :
    ‖deriv (helixParam R ℓ_μ) s‖ ^ 2 = 1 := by
  set c : ℝ := 2 * Real.pi / ℓ_μ
  set v : ℝ := Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2)
  have harg : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa [c] using (hasDerivAt_id s).const_mul c
  have h0_coord : HasDerivAt (fun t : ℝ ↦ R * Real.cos (2 * Real.pi * t / ℓ_μ))
      (-R * c * Real.sin (c * s)) s := by
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-Real.sin (c * s) * c) s :=
      harg.cos
    have hfn : (fun t : ℝ ↦ R * Real.cos (2 * Real.pi * t / ℓ_μ)) =
        (fun t : ℝ ↦ R * Real.cos (c * t)) := by
      ext t; simp [c, mul_div_assoc', mul_comm]
    rw [hfn]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcos.const_mul R
  have h1_coord : HasDerivAt (fun t : ℝ ↦ t * v) v s := by
    simpa [one_mul] using (hasDerivAt_id s).mul_const v
  have h2_coord : HasDerivAt (fun t : ℝ ↦ R * Real.sin (2 * Real.pi * t / ℓ_μ))
      (R * c * Real.cos (c * s)) s := by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * s) * c) s :=
      harg.sin
    have hfn : (fun t : ℝ ↦ R * Real.sin (2 * Real.pi * t / ℓ_μ)) =
        (fun t : ℝ ↦ R * Real.sin (c * t)) := by
      ext t; simp [c, mul_div_assoc', mul_comm]
    rw [hfn]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsin.const_mul R
  set vec : Fin 3 → ℝ := ![-R * c * Real.sin (c * s), v, R * c * Real.cos (c * s)]
  have hcoord_deriv : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 3) ℝ (helixParam R ℓ_μ t)) i)
        (vec i) s := by
    intro i
    fin_cases i
    · simpa [vec, helixParam, c] using h0_coord
    · simpa [vec, helixParam, v] using h1_coord
    · simpa [vec, helixParam, c] using h2_coord
  have hpi : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.equiv (Fin 3) ℝ (helixParam R ℓ_μ t))
      vec s := hasDerivAt_pi.mpr hcoord_deriv
  have hderiv_helix : HasDerivAt (helixParam R ℓ_μ)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm vec) s := by
    have hcomp :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
    simpa [Function.comp_def] using hcomp
  rw [hderiv_helix.deriv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hnorm_vec : ∀ i : Fin 3,
      ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm vec) i‖ ^ 2 = (vec i) ^ 2 := by
    intro i
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_vec 0, hnorm_vec 1, hnorm_vec 2]
  dsimp [vec, v]
  have hsqrt : (Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2)) ^ 2 =
      1 - (2 * Real.pi * R / ℓ_μ) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hR)
  rw [hsqrt]
  have htrig : Real.sin (c * s) ^ 2 + Real.cos (c * s) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  calc
    (-R * c * Real.sin (c * s)) ^ 2 + (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) +
        (R * c * Real.cos (c * s)) ^ 2
      = (R * c) ^ 2 * (Real.sin (c * s) ^ 2 + Real.cos (c * s) ^ 2) +
          (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) := by ring
    _ = (R * c) ^ 2 * 1 + (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) := by rw [htrig]
    _ = 1 := by
      have heq : R * c = 2 * Real.pi * R / ℓ_μ := by simp [c]; ring
      rw [heq]
      ring

/-- Verification of Section 2 (`apssamp.tex`, lines 313–315): integrating the Coulomb-gauge
solenoid vector potential
$\mathbf{A} = \frac{\Phi}{2\pi R} \hat{\Theta}$ along the helical bond $u$ of azimuthal rate
$d\Theta/ds = 2\pi / \ell_\mu$ yields the enclosed magnetic flux $\Phi$:
$$\int_0^{\ell_\mu} \frac{\Phi}{2\pi R} \cdot \frac{2\pi}{\ell_\mu} R\, ds = \Phi.$$ -/
theorem helix_vectorPotential_integral_eq_flux {Φ R ℓ_μ : ℝ} (hR : R ≠ 0) (hℓ : ℓ_μ ≠ 0) :
    (∫ _ in (0 : ℝ)..ℓ_μ, (Φ / (2 * Real.pi * R)) * ((2 * Real.pi / ℓ_μ) * R)) = Φ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hconst : (Φ / (2 * Real.pi * R)) * ((2 * Real.pi / ℓ_μ) * R) = Φ / ℓ_μ := by
    field_simp [hR, hℓ, hpi]
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hℓ]

/-- Errata check for `apssamp.tex` (lines 307–310): if the cylindrical coordinate tuple is
literally ordered $(R, Y, \Theta)$ so that $d\Theta/ds = \sqrt{1 - (2\pi R/\ell_\mu)^2}$, then the
line integral $\int_0^{\ell_\mu} \frac{\Phi}{2\pi R} R \frac{d\Theta}{ds}\, ds$ evaluates to
$\frac{\Phi \ell_\mu}{2\pi}\sqrt{1 - (2\pi R/\ell_\mu)^2}$ rather than $\Phi$ whenever
$\frac{\ell_\mu}{2\pi}\sqrt{1 - (2\pi R/\ell_\mu)^2} \ne 1$. -/
theorem helix_cylindrical_order_erratum {Φ R ℓ_μ : ℝ} (hR : R ≠ 0) :
    (∫ _ in (0 : ℝ)..ℓ_μ,
      (Φ / (2 * Real.pi * R)) * (R * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2))) =
      Φ * (ℓ_μ / (2 * Real.pi)) * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hconst : (Φ / (2 * Real.pi * R)) * (R * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2)) =
      Φ / (2 * Real.pi) * Real.sqrt (1 - (2 * Real.pi * R / ℓ_μ) ^ 2) := by
    field_simp [hR, hpi]
  simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end Papers.arxiv_2510_06395
