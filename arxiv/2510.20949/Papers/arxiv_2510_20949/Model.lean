module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Robust Synchronization of
   Time-Fractional Memristive Hopfield Neural Networks", arXiv:2510.20949v2,
   https://arxiv.org/abs/2510.20949v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.AlikhanovInequality
public import PaperLib.Analysis.FractionalCalculus.CaputoContinuation
public import PaperLib.Analysis.FractionalCalculus.CaputoODE
public import PaperLib.Analysis.FractionalCalculus.CaputoVolterra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities

/-!
# Fractional Analysis Preliminaries and Memristive Hopfield–Hebbian Network Model

Formalizes the preliminary fractional analysis lemmas and definitions of Section 2 together with
the Caputo time-fractional memristive Hopfield–Hebbian neural network (fmHHNN) model and standing
assumptions of Section 3 of Yuncheng You, *Robust Synchronization of Time-Fractional Memristive
Hopfield Neural Networks* (`arXiv:2510.20949`).

## Main declarations

- `Papers.«arxiv-2510.20949».alikhanov_quadratic_le`: Alikhanov's quadratic Caputo inequality
  $\frac{1}{2} D_c^\alpha (f^2)(t) \le f(t) D_c^\alpha f(t)$ on $(0, T)$.
- `Papers.«arxiv-2510.20949».fractional_gronwall_le`,
  `Papers.«arxiv-2510.20949».fractional_gronwall_lt`: fractional Gronwall inequality with both
  Mittag-Leffler and rational Gamma bounds.
- `Papers.«arxiv-2510.20949».caputo_global_existence_of_dissipative_bound`: global existence and
  uniqueness of solutions to autonomous Caputo initial value problems under dissipative growth
  bounds.
- `Papers.«arxiv-2510.20949».IsAbsorbingSet`, `Papers.«arxiv-2510.20949».IsGloballyDissipative`:
  absorbing sets and global dissipativity for evolutionary solution families.
- `Papers.«arxiv-2510.20949».young_inequality_scaled`,
  `Papers.«arxiv-2510.20949».young_inequality_quad`: parameter-scaled Young's inequality.
- `Papers.«arxiv-2510.20949».synchronousDegree`,
  `Papers.«arxiv-2510.20949».IsRobustSynchronizable`: synchronous degree
  $\mathrm{deg}_s(\mathcal{NW})$ and robust synchronizability.
- `Papers.«arxiv-2510.20949».NetworkState`, `Papers.«arxiv-2510.20949».FmHHNNParams`,
  `Papers.«arxiv-2510.20949».StandingAssumptions`,
  `Papers.«arxiv-2510.20949».networkVectorField`,
  `Papers.«arxiv-2510.20949».IsNetworkSolutionOn`,
  `Papers.«arxiv-2510.20949».IsGlobalNetworkSolution`: state space, parameter structure,
  dissipativity assumptions, right-hand side vector field, and Caputo solution predicates.
- `Papers.«arxiv-2510.20949».sampleTwoNeuronNetwork`,
  `Papers.«arxiv-2510.20949».sampleTwoNeuronNetwork_standingAssumptions`: non-degenerate
  heterogeneous two-neuron memristive Hopfield–Hebbian witness satisfying
  `StandingAssumptions`.

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 193–383):
  - `\label{L1}` (`\eqref{prl}`, lines 224–229): `alikhanov_quadratic_le`.
  - `\label{L2}` (`\eqref{pq}`, `\eqref{fG}`, lines 253–265): `fractional_gronwall_le`,
    `fractional_gronwall_lt`.
  - `\label{L3}` (`\eqref{dp}`, lines 314–324): `caputo_global_existence_of_dissipative_bound`.
  - `\label{Ab}` (lines 332–334): `IsAbsorbingSet`, `IsGloballyDissipative`.
  - `\label{Yg}` (eq. `(2.11)`, lines 337–340): `young_inequality_scaled`, `young_inequality_quad`.
  - `\label{Df}` (`\eqref{deg}`, lines 343–349): `synchronousDegree`, `IsRobustSynchronizable`.
  - `\eqref{Meq}`, `\eqref{inc}`, `\eqref{pb}`, `\eqref{opf}`, `\eqref{Asp}` (lines 194–211,
    354–382): `NetworkState`, `FmHHNNParams`, `StandingAssumptions`, `networkVectorField`,
    `IsNetworkSolutionOn`, `IsGlobalNetworkSolution`.

## Formalization notes

In Eq. `\eqref{opf}` (line 366), the external bias term is printed as $J_1$ rather than $J_i$ as
in Eq. `\eqref{Meq}` (line 196); `networkVectorField` follows Eq. `\eqref{Meq}` (`params.bias i`).
See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20949

/-! ### Section 2: Fractional Analysis Lemmas and Definitions -/

/-- **Alikhanov's quadratic Caputo inequality** (`\label{L1}`, `\eqref{prl}`): for $\alpha \in
(0, 1)$, $T > 0$, and $f \in AC[0, T]$, at every $t \in (0, T)$ where $(t - \cdot)^{-\alpha} f'$
is Lebesgue integrable on $(0, t)$,
$$\frac{1}{2}\, D_c^\alpha (f^2)(t) \le f(t)\, D_c^\alpha f(t).$$ -/
theorem alikhanov_quadratic_le {α T t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (ht : t ∈ Ioo 0 T)
    (hint : RiemannLiouvilleIntegrable (1 - α) 0 (deriv f) t) :
    (1 / 2 : ℝ) * caputoDeriv α 0 (fun s ↦ f s ^ 2) t ≤ f t * caputoDeriv α 0 f t :=
  caputoDeriv_sq_div_two_le hα0 hα1 hf ⟨ht.1, ht.2.le⟩ hint

/-- **Fractional Gronwall inequality (Mittag-Leffler form)** (`\label{L2}`, `\eqref{fG}` first
line): for $\alpha \in (0, 1)$, $p, q > 0$, and $x \in AC[0, T]$ satisfying
$D_c^\alpha x(t) \le p - q x(t)$ for all $t \in (0, T)$,
$$x(t) \le x(0)\, E_\alpha(-q t^\alpha) + \frac{p}{q}\,\Gamma(\alpha)\bigl(1 - E_\alpha(-q
t^\alpha)\bigr)$$
for every $t \in [0, T]$. -/
theorem fractional_gronwall_le {α p q T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : 0 < p) (hq : 0 < q)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hcap : ∀ s ∈ Ioo 0 T, caputoDeriv α 0 x s ≤ p - q * x s)
    (ht : t ∈ Icc 0 T) :
    x t ≤ x 0 * Real.mittagLefflerOne α (-q * t ^ α) +
      (p / q) * Real.Gamma α * (1 - Real.mittagLefflerOne α (-q * t ^ α)) := by
  simpa only [sub_zero] using
    caputo_gronwall_gamma_le hα0 hα1 hq hp.le hx
      (ae_restrict_of_forall_mem measurableSet_Ioo hcap) ht

/-- **Fractional Gronwall inequality (rational Gamma form)** (`\label{L2}`, `\eqref{fG}` second
line): for $\alpha \in (0, 1)$, $p, q > 0$, and $x \in AC[0, T]$ with $x(0) \ge 0$ satisfying
$D_c^\alpha x(t) \le p - q x(t)$ for all $t \in (0, T)$,
$$x(t) < x(0)\,\frac{\Gamma(1 + \alpha)}{\Gamma(1 + \alpha) + q t^\alpha} +
\frac{p}{q}\,\Gamma(\alpha)$$
for every $t \in [0, T]$. -/
theorem fractional_gronwall_lt {α p q T t : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : 0 < p) (hq : 0 < q)
    (hx : AbsolutelyContinuousOnInterval x 0 T) (hx0 : 0 ≤ x 0)
    (hcap : ∀ s ∈ Ioo 0 T, caputoDeriv α 0 x s ≤ p - q * x s)
    (ht : t ∈ Icc 0 T) :
    x t < x 0 * (Real.Gamma (1 + α) / (Real.Gamma (1 + α) + q * t ^ α)) +
      (p / q) * Real.Gamma α := by
  simpa only [sub_zero] using
    caputo_gronwall_rational_lt hα0 hα1 hq hp hx hx0
      (ae_restrict_of_forall_mem measurableSet_Ioo hcap) ht

/-- **Global existence and uniqueness under dissipative growth bounds** (`\label{L3}`,
`\eqref{dp}`): for an autonomous Caputo initial value problem $D_c^\alpha x(t) = f(x)$,
$x(0) = x_0$, of order $\alpha \in (0, 1)$ on a finite-dimensional real normed space $E$ with
locally Lipschitz vector field $f$, if every local solution on $[0, S]$ satisfies
$\|x(t)\| \le \|x_0\|\,C(t) + Q$ for a continuous non-increasing function $C : [0, \infty) \to
\mathbb{R}$ and $Q > 0$, then there exists a unique global Caputo solution on $[0, \infty)$. -/
theorem caputo_global_existence_of_dissipative_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α Q : ℝ} {C : ℝ → ℝ} {f : E → E} {x₀ : E}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hf : LocallyLipschitzOn univ f)
    (hC_anti : AntitoneOn C (Ici 0))
    (hbound : ∀ S : ℝ, 0 ≤ S → ∀ x : ℝ → E,
      IsVolterraCaputoSolutionOn α 0 (Icc 0 S) univ f x₀ x →
      ∀ t ∈ Icc 0 S, ‖x t‖ ≤ ‖x₀‖ * C t + Q) :
    ∃ x : ℝ → E, IsCaputoSolutionOn α 0 (Ici 0) univ f x₀ x ∧
      ∀ y : ℝ → E, IsCaputoSolutionOn α 0 (Ici 0) univ f x₀ y → EqOn y x (Ici 0) := by
  have hB_const : MonotoneOn (fun _ : ℝ ↦ ‖x₀‖ * C 0 + Q) (Ici 0) :=
    fun _ _ _ _ _ ↦ le_rfl
  have hbound' : ∀ S : ℝ, 0 ≤ S → ∀ x : ℝ → E,
      IsVolterraCaputoSolutionOn α 0 (Icc 0 S) univ f x₀ x →
      ∀ t ∈ Icc 0 S, ‖x t‖ ≤ ‖x₀‖ * C 0 + Q := by
    intro S hS x hx t ht
    refine (hbound S hS x hx t ht).trans ?_
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (hC_anti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.1 ht.1)
        (norm_nonneg x₀)) Q
  exact existsUnique_globalCaputoSolution_of_dissipative_bound hα0 hα1 hf hB_const hbound'

/-- **Absorbing set** (`\label{Ab}`): for a family of forward trajectories $\Phi : X \to \mathbb{R}
\to Y$ parameterized by initial states in a normed space $X$, a bounded subset $B^* \subseteq Y$
is an *absorbing set* if for every bounded set $B \subseteq X$ there exists a finite entry time
$T_B \ge 0$ such that $\Phi(g^0, t) \in B^*$ for all $g^0 \in B$ and all $t > T_B$. -/
def IsAbsorbingSet {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Φ : X → ℝ → Y) (B_star : Set Y) : Prop :=
  Bornology.IsBounded B_star ∧
    ∀ B : Set X, Bornology.IsBounded B →
      ∃ T_B ≥ 0, ∀ g₀ ∈ B, ∀ t : ℝ, T_B < t → Φ g₀ t ∈ B_star

/-- **Global dissipativity** (`\label{Ab}`): an evolutionary trajectory family
$\Phi : X \to \mathbb{R} \to Y$ is *globally dissipative* if it admits a bounded absorbing set
$B^* \subseteq Y$. -/
def IsGloballyDissipative {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (Φ : X → ℝ → Y) : Prop :=
  ∃ B_star : Set Y, IsAbsorbingSet Φ B_star

/-- **Scaled Young's inequality** (`\label{Yg}`, eq. `(2.11)`): for $x, y \ge 0$, conjugate
exponents $p, q > 1$ with $\frac{1}{p} + \frac{1}{q} = 1$, and $\varepsilon > 0$, with
$C(\varepsilon, p) = \varepsilon^{-q/p}$,
$$x y \le \frac{1}{p}\varepsilon x^p + \frac{1}{q} C(\varepsilon, p) y^q
  \le \varepsilon x^p + C(\varepsilon, p) y^q.$$ -/
theorem young_inequality_scaled {x y p q ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) (hε : 0 < ε) :
    x * y ≤ (1 / p) * ε * x ^ p + (1 / q) * (ε ^ (-q / p)) * y ^ q ∧
      (1 / p) * ε * x ^ p + (1 / q) * (ε ^ (-q / p)) * y ^ q ≤
        ε * x ^ p + (ε ^ (-q / p)) * y ^ q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have ha_nn : 0 ≤ ε ^ (1 / p) * x := mul_nonneg (Real.rpow_nonneg hε.le _) hx
  have hb_nn : 0 ≤ ε ^ (-(1 / p)) * y := mul_nonneg (Real.rpow_nonneg hε.le _) hy
  have h1 : ε ^ (1 / p) * ε ^ (-(1 / p)) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  have hpow1 : (ε ^ (1 / p) * x) ^ p = ε * x ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) hx,
      ← Real.rpow_mul hε.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hpow2 : (ε ^ (-(1 / p)) * y) ^ q = ε ^ (-q / p) * y ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) hy,
      ← Real.rpow_mul hε.le, show -(1 / p) * q = -q / p by ring]
  have hxy : x * y = (ε ^ (1 / p) * x) * (ε ^ (-(1 / p)) * y) := by
    calc x * y = 1 * (x * y) := (one_mul _).symm
      _ = (ε ^ (1 / p) * ε ^ (-(1 / p))) * (x * y) := by rw [h1]
      _ = (ε ^ (1 / p) * x) * (ε ^ (-(1 / p)) * y) := by ring
  have h_arith := Real.geom_mean_le_arith_mean2_weighted
    (one_div_nonneg.mpr hp_pos.le) (one_div_nonneg.mpr hq_pos.le)
    (Real.rpow_nonneg ha_nn p) (Real.rpow_nonneg hb_nn q) hpq
  have hrp1 : ((ε ^ (1 / p) * x) ^ p) ^ (1 / p) = ε ^ (1 / p) * x := by
    rw [← Real.rpow_mul ha_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hrp2 : ((ε ^ (-(1 / p)) * y) ^ q) ^ (1 / q) = ε ^ (-(1 / p)) * y := by
    rw [← Real.rpow_mul hb_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  rw [hrp1, hrp2, hpow1, hpow2, ← hxy] at h_arith
  have hle1 : x * y ≤ (1 / p) * ε * x ^ p + (1 / q) * (ε ^ (-q / p)) * y ^ q := by
    linarith [show (1 / p) * (ε * x ^ p) = (1 / p) * ε * x ^ p by ring,
      show (1 / q) * (ε ^ (-q / p) * y ^ q) = (1 / q) * (ε ^ (-q / p)) * y ^ q by ring]
  have hinv_p : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp.le
  have hinv_q : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq.le
  have ht1 : (1 / p) * ε * x ^ p ≤ ε * x ^ p := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hε.le (Real.rpow_nonneg hx p)) hinv_p
  have ht2 : (1 / q) * (ε ^ (-q / p)) * y ^ q ≤ (ε ^ (-q / p)) * y ^ q := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left
      (mul_nonneg (Real.rpow_nonneg hε.le (-q / p)) (Real.rpow_nonneg hy q)) hinv_q
  exact ⟨hle1, add_le_add ht1 ht2⟩

/-- Quadratic specialization of Young's inequality used in `\eqref{rt}`: for any $u, \rho, \gamma
\in \mathbb{R}$, $b > 0$, and $m \ge 1$,
$$\gamma u \rho \le \frac{m \gamma^2}{2 b} u^2 + \frac{b}{2 m} \rho^2.$$ -/
theorem young_inequality_quad {u ρ γ b : ℝ} {m : ℕ} (hb : 0 < b) (hm : 1 ≤ m) :
    γ * u * ρ ≤ (m : ℝ) * γ ^ 2 / (2 * b) * u ^ 2 + b / (2 * (m : ℝ)) * ρ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hsq : 0 ≤ ((m : ℝ) * γ * u - b * ρ) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ ((m : ℝ) * γ * u - b * ρ) ^ 2 / (2 * (m : ℝ) * b) :=
    div_nonneg hsq (by positivity)
  have hident : ((m : ℝ) * γ * u - b * ρ) ^ 2 / (2 * (m : ℝ) * b) =
      (m : ℝ) * γ ^ 2 / (2 * b) * u ^ 2 + b / (2 * (m : ℝ)) * ρ ^ 2 - γ * u * ρ := by
    field_simp [hb.ne', hm_pos.ne']
    ring
  linarith

/-- **Synchronous degree** (`\label{Df}`, `\eqref{deg}`): given a family of neuron trajectories
$u(P, g^0, t) \in \mathbb{R}^m$ parameterized by coupling strength $P \in \mathbb{R}$ and initial
state $g^0$ in a domain $\Omega$, the synchronous degree is
$$\mathrm{deg}_s(\mathcal{NW}) = \sup_{g^0 \in \Omega} \max_{i, j} \limsup_{t \to \infty}
|u_i(P, g^0, t) - u_j(P, g^0, t)|$$
(valued in $\mathbb{R}_{\ge 0}^\infty$ via `sSup` of `ENNReal.ofReal`). -/
noncomputable def synchronousDegree {X : Type*} {m : ℕ}
    (u : ℝ → X → ℝ → Fin m → ℝ) (Ω : Set X) (P : ℝ) : ℝ≥0∞ :=
  ⨆ g₀ ∈ Ω, ⨆ i : Fin m, ⨆ j : Fin m,
    ENNReal.ofReal (limsup (fun t : ℝ ↦ |u P g₀ t i - u P g₀ t j|) atTop)

/-- **Robust synchronizability** (`\label{Df}`): a neural network trajectory family $u$ over
initial-state domain $\Omega$ is *robust synchronizable* if for every prescribed gap
$\varepsilon > 0$ there exists an interneuron coupling threshold $P^*(\varepsilon) > 0$ such that
$\mathrm{deg}_s(\mathcal{NW}) < \varepsilon$ for all $P > P^*(\varepsilon)$. -/
def IsRobustSynchronizable {X : Type*} {m : ℕ}
    (u : ℝ → X → ℝ → Fin m → ℝ) (Ω : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P_star : ℝ, 0 < P_star ∧
    ∀ P : ℝ, P_star < P → synchronousDegree u Ω P < ENNReal.ofReal ε

/-! ### Section 3: Time-Fractional Memristive Hopfield–Hebbian Neural Network Model -/

/-- State space $X = \mathbb{R}^m \times \mathbb{R}^{m \times m} \times \mathbb{R} \cong
\mathbb{R}^{m(1 + m) + 1}$ of an $m$-neuron memristive Hopfield–Hebbian neural network
`\eqref{pb}`. -/
abbrev NetworkState (m : ℕ) := (Fin m → ℝ) × (Fin m → Fin m → ℝ) × ℝ

/-- Neuron potential vector $(u_1, \dots, u_m)$ extracted from a network state. -/
def NetworkState.u {m : ℕ} (g : NetworkState m) : Fin m → ℝ := g.1

/-- Synaptic weight matrix $(w_{ij})_{1 \le i, j \le m}$ extracted from a network state. -/
def NetworkState.w {m : ℕ} (g : NetworkState m) : Fin m → Fin m → ℝ := g.2.1

/-- Memristor window state variable $\rho$ extracted from a network state. -/
def NetworkState.rho {m : ℕ} (g : NetworkState m) : ℝ := g.2.2

/-- Continuous linear coordinate projection onto the $i$-th neuron potential $u_i$. -/
noncomputable def uProj {m : ℕ} (i : Fin m) : NetworkState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _)

/-- Continuous linear coordinate projection onto the $(i, j)$-th synaptic weight $w_{ij}$. -/
noncomputable def wProj {m : ℕ} (i j : Fin m) : NetworkState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → Fin m → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _)))

/-- Continuous linear coordinate projection onto the memristor variable $\rho$. -/
noncomputable def rhoProj (m : ℕ) : NetworkState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin m → Fin m → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _)

@[simp]
theorem uProj_apply {m : ℕ} (i : Fin m) (g : NetworkState m) : uProj i g = g.1 i := rfl

@[simp]
theorem wProj_apply {m : ℕ} (i j : Fin m) (g : NetworkState m) : wProj i j g = g.2.1 i j := rfl

@[simp]
theorem rhoProj_apply (m : ℕ) (g : NetworkState m) : rhoProj m g = g.2.2 := rfl

/-- Strukov–Williams memristor window function $\psi_i(s) = s(\eta_i - s)$ (`\eqref{Meq}`). -/
def memristorWindow (ηᵢ s : ℝ) : ℝ := s * (ηᵢ - s)

theorem memristorWindow_def (ηᵢ s : ℝ) : memristorWindow ηᵢ s = s * (ηᵢ - s) := rfl

/-- Parameters and activation functions defining an $m$-neuron Caputo time-fractional memristive
Hopfield–Hebbian neural network `\eqref{Meq}` of fractional order $\alpha$. -/
structure FmHHNNParams (m : ℕ) where
  /-- Fractional derivative order $\alpha \in (0, 1)$. -/
  alpha : ℝ
  /-- Neuron self-damping rates $a_i > 0$. -/
  decay : Fin m → ℝ
  /-- Memristor window decay rate $b > 0$. -/
  memDecay : ℝ
  /-- Memductance coupling gain $k \ge 0$. -/
  memGain : ℝ
  /-- Memristor window saturation parameters $\eta_i > 0$. -/
  windowCap : Fin m → ℝ
  /-- Hebbian weight decay rates $c_{ij} > 0$. -/
  weightDecay : Fin m → Fin m → ℝ
  /-- External neuron bias inputs $J_i \in \mathbb{R}$. -/
  bias : Fin m → ℝ
  /-- Hebbian learning rates $\lambda_{ij} \in \mathbb{R}$. -/
  hebbian : Fin m → Fin m → ℝ
  /-- Neuron-to-memristor coupling weights $\gamma_i \in \mathbb{R}$. -/
  memCoupling : Fin m → ℝ
  /-- Heterogeneous neuron activation functions $f_i : \mathbb{R} \to \mathbb{R}$. -/
  activation : Fin m → ℝ → ℝ
  /-- Uniform bound $\beta \ge 0$ on $|f_i(s)|$. -/
  actBound : ℝ

/-! Derived network constants from Assumption (3.3) (`\label{Asp}`, lines 376–382) and Section 4
(lines 530–533) for an $m$-neuron network with $m \ge 1$. -/
section DerivedConstants

variable {m : ℕ} [NeZero m] (p : FmHHNNParams m)

/-- Minimum neuron damping $a = \min_i a_i$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.aMin : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p.decay

theorem FmHHNNParams.aMin_def : p.aMin = Finset.univ.inf' Finset.univ_nonempty p.decay := rfl

/-- Minimum Hebbian weight decay $c = \min_{i, j} c_{ij}$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.cMin : ℝ :=
  (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ p.weightDecay ij.1 ij.2

theorem FmHHNNParams.cMin_def :
    p.cMin = (Finset.univ ×ˢ Finset.univ).inf' (Finset.univ_nonempty.product Finset.univ_nonempty)
      fun ij ↦ p.weightDecay ij.1 ij.2 := rfl

/-- Maximum bias magnitude $J = \max_i |J_i|$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.jMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.bias i|

theorem FmHHNNParams.jMax_def :
    p.jMax = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.bias i| := rfl

/-- Maximum memristor window parameter $\eta = \max_i \eta_i$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.etaMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p.windowCap

theorem FmHHNNParams.etaMax_def :
    p.etaMax = Finset.univ.sup' Finset.univ_nonempty p.windowCap := rfl

/-- Maximum neuron-to-memristor coupling $\gamma = \max_i |\gamma_i|$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.gammaMax : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.memCoupling i|

theorem FmHHNNParams.gammaMax_def :
    p.gammaMax = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.memCoupling i| := rfl

/-- Maximum Hebbian coefficient $\lambda = \max_{i, j} |\lambda_{ij}|$ (`\eqref{Asp}`). -/
noncomputable def FmHHNNParams.lamMax : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ |p.hebbian ij.1 ij.2|

theorem FmHHNNParams.lamMax_def :
    p.lamMax = (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
      fun ij ↦ |p.hebbian ij.1 ij.2| := rfl

/-- Maximum pairwise damping mismatch $a^* = \max_{i, j} |a_i - a_j|$ (line 531). -/
noncomputable def FmHHNNParams.aDiffMax : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ |p.decay ij.1 - p.decay ij.2|

theorem FmHHNNParams.aDiffMax_def :
    p.aDiffMax =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun ij ↦ |p.decay ij.1 - p.decay ij.2| := rfl

/-- Maximum pairwise window mismatch $\eta^* = \max_{i, j} |\eta_i - \eta_j|$ (line 532). -/
noncomputable def FmHHNNParams.etaDiffMax : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ |p.windowCap ij.1 - p.windowCap ij.2|

theorem FmHHNNParams.etaDiffMax_def :
    p.etaDiffMax =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun ij ↦ |p.windowCap ij.1 - p.windowCap ij.2| := rfl

/-- Maximum pairwise bias mismatch $J^* = \max_{i, j} |J_i - J_j|$ (line 532). -/
noncomputable def FmHHNNParams.jDiffMax : ℝ :=
  (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
    fun ij ↦ |p.bias ij.1 - p.bias ij.2|

theorem FmHHNNParams.jDiffMax_def :
    p.jDiffMax =
      (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun ij ↦ |p.bias ij.1 - p.bias ij.2| := rfl

/-- Initial row-Euclidean synaptic weight bound
$W_0 = \bigl(\max_i \sum_{j=1}^m (w_{ij}^0)^2\bigr)^{1/2}$ (line 403). -/
noncomputable def initialWeightNorm (w₀ : Fin m → Fin m → ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin m, w₀ i j ^ 2)

theorem initialWeightNorm_def (w₀ : Fin m → Fin m → ℝ) :
    initialWeightNorm w₀ =
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin m, w₀ i j ^ 2) := rfl

/-- Rational algebraic decay profile
$G_\alpha(t) = \frac{\Gamma(1 + \alpha)}{\Gamma(1 + \alpha) + c t^\alpha}$ (`\eqref{Gt}`). -/
noncomputable def FmHHNNParams.decayProfile (t : ℝ) : ℝ :=
  Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.cMin * t ^ p.alpha)

theorem FmHHNNParams.decayProfile_def (t : ℝ) :
    p.decayProfile t =
      Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.cMin * t ^ p.alpha) := rfl

/-- Lyapunov neuron scaling weight
$C_1 = \frac{m \gamma^2 / b + b}{a - \frac{1}{2} k \eta^2}$ (`\eqref{C1}`). -/
noncomputable def FmHHNNParams.lyapunovWeight : ℝ :=
  ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
    (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)

theorem FmHHNNParams.lyapunovWeight_def :
    p.lyapunovWeight =
      ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := rfl

/-- Combined Lyapunov decay rate $\delta = b \min\{C_1^{-1}, 1\}$ (`\eqref{dr}`). -/
noncomputable def FmHHNNParams.lyapunovDecay : ℝ :=
  p.memDecay * min (1 / p.lyapunovWeight) 1

theorem FmHHNNParams.lyapunovDecay_def :
    p.lyapunovDecay = p.memDecay * min (1 / p.lyapunovWeight) 1 := rfl

/-- Dissipative Lyapunov right-hand side constant $C_2(W_0)$ (`\eqref{C2}`, with Cauchy–Schwarz
factor $\sqrt{m}$ on $\sum_{j=1}^m f_j(u_j)^2 \le m\beta^2$). -/
noncomputable def FmHHNNParams.lyapunovRhs (W₀ : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
    (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₀ + (1 / p.cMin) *
      Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2 *
    (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ))

theorem FmHHNNParams.lyapunovRhs_def (W₀ : ℝ) :
    p.lyapunovRhs W₀ =
      (m : ℝ) * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
        (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (W₀ + (1 / p.cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2 *
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) := rfl

/-- Squared radius $M(\alpha)$ of the neuron-memristor absorbing ball $B_\alpha^*$ (`\eqref{M}`,
with Cauchy–Schwarz factor $\sqrt{m}$ on $\sum_{j=1}^m f_j(u_j)^2 \le m\beta^2$). -/
noncomputable def FmHHNNParams.absorbingRadiusSq : ℝ :=
  1 + ((m : ℝ) * Real.Gamma p.alpha * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
    (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
      Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2) /
    (p.lyapunovDecay *
      min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) *
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2))

theorem FmHHNNParams.absorbingRadiusSq_def :
    p.absorbingRadiusSq =
      1 + ((m : ℝ) * Real.Gamma p.alpha * ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) *
        (p.jMax + Real.sqrt (m : ℝ) * p.actBound * (1 + (1 / p.cMin) *
          Real.sqrt ((m : ℝ) * Real.Gamma p.alpha) * p.lamMax * p.actBound ^ 2)) ^ 2) /
        (p.lyapunovDecay *
          min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
            (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) *
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) := rfl

end DerivedConstants

/-- **Standing assumptions and Assumption (3.3)** (`\label{Asp}`, lines 211 & 376–382):
$m \ge 1$, $\alpha \in (0, 1)$, positive damping and window parameters, locally Lipschitz and
uniformly bounded activation functions $|f_i(s)| \le \beta$, and the memristive dissipativity
condition $a = \min_i a_i > \frac{1}{2} k \eta^2$. -/
structure StandingAssumptions {m : ℕ} [NeZero m] (p : FmHHNNParams m) : Prop where
  alpha_pos : 0 < p.alpha
  alpha_lt_one : p.alpha < 1
  decay_pos : ∀ i : Fin m, 0 < p.decay i
  memDecay_pos : 0 < p.memDecay
  memGain_nonneg : 0 ≤ p.memGain
  windowCap_pos : ∀ i : Fin m, 0 < p.windowCap i
  weightDecay_pos : ∀ i j : Fin m, 0 < p.weightDecay i j
  actBound_nonneg : 0 ≤ p.actBound
  activation_locallyLipschitz : ∀ i : Fin m, LocallyLipschitz (p.activation i)
  activation_bounded : ∀ (i : Fin m) (s : ℝ), |p.activation i s| ≤ p.actBound
  dissipativity_cond : (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 < p.aMin

/-- Right-hand side vector field $F(g)$ of the autonomous Caputo evolution system `\eqref{pb}` /
`\eqref{Meq}` on `NetworkState m` with interneuron coupling strength $P \in \mathbb{R}$. -/
noncomputable def networkVectorField {m : ℕ} (p : FmHHNNParams m) (P : ℝ)
    (g : NetworkState m) : NetworkState m :=
  ( fun i ↦ -p.decay i * g.1 i + ∑ j : Fin m, g.2.1 i j * p.activation j (g.1 j) +
      p.memGain * memristorWindow (p.windowCap i) g.2.2 * g.1 i + p.bias i -
      P * ∑ j : Fin m, (g.1 i - g.1 j),
    fun i j ↦ -p.weightDecay i j * g.2.1 i j +
      p.hebbian i j * p.activation i (g.1 i) * p.activation j (g.1 j),
    ∑ i : Fin m, p.memCoupling i * g.1 i - p.memDecay * g.2.2 )

theorem networkVectorField_def {m : ℕ} (p : FmHHNNParams m) (P : ℝ) (g : NetworkState m) :
    networkVectorField p P g =
      ( fun i ↦ -p.decay i * g.1 i + ∑ j : Fin m, g.2.1 i j * p.activation j (g.1 j) +
          p.memGain * memristorWindow (p.windowCap i) g.2.2 * g.1 i + p.bias i -
          P * ∑ j : Fin m, (g.1 i - g.1 j),
        fun i j ↦ -p.weightDecay i j * g.2.1 i j +
          p.hebbian i j * p.activation i (g.1 i) * p.activation j (g.1 j),
        ∑ i : Fin m, p.memCoupling i * g.1 i - p.memDecay * g.2.2 ) := rfl

/-- A curve $g : \mathbb{R} \to \mathrm{NetworkState}\; m$ is a Caputo solution of the fmHHNN
initial value problem `\eqref{pb}` on an interval $I \subseteq [0, \infty)$ starting from $g^0$. -/
def IsNetworkSolutionOn {m : ℕ} (p : FmHHNNParams m) (P : ℝ) (I : Set ℝ)
    (g₀ : NetworkState m) (g : ℝ → NetworkState m) : Prop :=
  IsCaputoSolutionOn p.alpha 0 I univ (networkVectorField p P) g₀ g

/-- A curve $g : \mathbb{R} \to \mathrm{NetworkState}\; m$ is a global Caputo solution of
`\eqref{pb}` on $[0, \infty)$ starting from $g^0$. -/
def IsGlobalNetworkSolution {m : ℕ} (p : FmHHNNParams m) (P : ℝ)
    (g₀ : NetworkState m) (g : ℝ → NetworkState m) : Prop :=
  IsNetworkSolutionOn p P (Ici 0) g₀ g

/-- Componentwise scalar Caputo equations `\eqref{Meq}` satisfied by any network solution $g$ at
every $t \in I$ with $t > 0$. -/
theorem IsNetworkSolutionOn.component_caputoDeriv {m : ℕ} {p : FmHHNNParams m} {P : ℝ}
    {I : Set ℝ} {g₀ : NetworkState m} {g : ℝ → NetworkState m}
    (hg : IsNetworkSolutionOn p P I g₀ g) {t : ℝ} (ht : t ∈ I) (ht0 : 0 < t) :
    (∀ i : Fin m,
      caputoDeriv p.alpha 0 (fun s ↦ (g s).1 i) t =
        -p.decay i * (g t).1 i + ∑ j : Fin m, (g t).2.1 i j * p.activation j ((g t).1 j) +
          p.memGain * memristorWindow (p.windowCap i) (g t).2.2 * (g t).1 i + p.bias i -
          P * ∑ j : Fin m, ((g t).1 i - (g t).1 j)) ∧
    (∀ i j : Fin m,
      caputoDeriv p.alpha 0 (fun s ↦ (g s).2.1 i j) t =
        -p.weightDecay i j * (g t).2.1 i j +
          p.hebbian i j * p.activation i ((g t).1 i) * p.activation j ((g t).1 j)) ∧
    caputoDeriv p.alpha 0 (fun s ↦ (g s).2.2) t =
      ∑ i : Fin m, p.memCoupling i * (g t).1 i - p.memDecay * (g t).2.2 := by
  have hcap := hg.caputoDeriv_eq t ht ht0
  have hac := hg.ac_on t ht ht0.le
  have hint := hg.rlIntegrable_deriv t ht ht0
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · have hproj := (caputoDeriv_comp_continuousLinearMap (uProj i) hac ⟨ht0, le_rfl⟩ hint).2
    simp only [Function.comp_def, uProj_apply, hcap] at hproj
    exact hproj
  · have hproj := (caputoDeriv_comp_continuousLinearMap (wProj i j) hac ⟨ht0, le_rfl⟩ hint).2
    simp only [Function.comp_def, wProj_apply, hcap] at hproj
    exact hproj
  · have hproj := (caputoDeriv_comp_continuousLinearMap (rhoProj m) hac ⟨ht0, le_rfl⟩ hint).2
    simp only [Function.comp_def, rhoProj_apply, hcap] at hproj
    exact hproj

/-! ### Non-Vacuity: Concrete Heterogeneous Two-Neuron Memristive Network Witness -/

/-- Clamped ReLU activation $\max(0, \min(1, s))$ (Remark [1], line 373). -/
def clampedRelu (s : ℝ) : ℝ := max 0 (min 1 s)

theorem abs_clampedRelu_le_one (s : ℝ) : |clampedRelu s| ≤ 1 := by
  dsimp [clampedRelu]
  rw [abs_le]
  constructor
  · linarith [le_max_left (0 : ℝ) (min 1 s)]
  · exact max_le zero_le_one (min_le_left 1 s)

theorem lipschitzWith_clampedRelu : LipschitzWith 1 clampedRelu := by
  have h1 : LipschitzWith (max 0 1) (fun s : ℝ ↦ min (1 : ℝ) s) :=
    (LipschitzWith.const 1).min LipschitzWith.id
  have h2 : LipschitzWith (max 0 (max 0 1)) (fun s : ℝ ↦ max (0 : ℝ) (min 1 s)) :=
    (LipschitzWith.const 0).max h1
  change LipschitzWith 1 (fun s : ℝ ↦ max (0 : ℝ) (min 1 s))
  simpa only [max_eq_right zero_le_one] using h2

theorem abs_tanh_le_one (s : ℝ) : |Real.tanh s| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [Real.tanh_lt_one (-s), Real.tanh_neg s], (Real.tanh_lt_one s).le⟩

private lemma hasDerivAt_tanh_local (s : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have h_eq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h_eq]
  have hd := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  convert hd using 1
  dsimp only
  have hch : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
  field_simp [(Real.cosh_pos s).ne']

theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hdiff : Differentiable ℝ Real.tanh := fun z ↦ (hasDerivAt_tanh_local z).differentiableAt
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh _ hlt
      hdiff.continuous.continuousOn (fun z _ ↦ hasDerivAt_tanh_local z)
    have hbd : |1 - Real.tanh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one c).le)]
      linarith [sq_nonneg (Real.tanh c)]
    rw [abs_sub_comm x y, abs_sub_comm (Real.tanh x), abs_of_pos (sub_pos.mpr hlt),
      ← div_mul_cancel₀ (Real.tanh y - Real.tanh x) (sub_ne_zero.mpr hlt.ne'),
      abs_mul, abs_of_pos (sub_pos.mpr hlt), ← hc]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hlt.le) hbd
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh _ hgt
      hdiff.continuous.continuousOn (fun z _ ↦ hasDerivAt_tanh_local z)
    have hbd : |1 - Real.tanh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one c).le)]
      linarith [sq_nonneg (Real.tanh c)]
    rw [abs_of_pos (sub_pos.mpr hgt),
      ← div_mul_cancel₀ (Real.tanh x - Real.tanh y) (sub_ne_zero.mpr hgt.ne'),
      abs_mul, abs_of_pos (sub_pos.mpr hgt), ← hc]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hgt.le) hbd

/-- Concrete non-degenerate heterogeneous $2$-neuron memristive Hopfield–Hebbian neural network
($\alpha = 1/2$, $a_1 = 2, a_2 = 3$, $b = 1$, $k = 1$, $\eta_1 = 1, \eta_2 = 3/2$, $c_{ij} = 1$,
$J_1 = 1/2, J_2 = -1/4$, $\lambda_{ij} = 1/2$, $\gamma_1 = 1, \gamma_2 = -1$, $f_0 = \tanh$,
$f_1 = \mathrm{clampedRelu}$, $\beta = 1$). -/
noncomputable def sampleTwoNeuronNetwork : FmHHNNParams 2 where
  alpha := 1 / 2
  decay := ![2, 3]
  memDecay := 1
  memGain := 1
  windowCap := ![1, 3 / 2]
  weightDecay := fun _ _ ↦ 1
  bias := ![1 / 2, -1 / 4]
  hebbian := fun _ _ ↦ 1 / 2
  memCoupling := ![1, -1]
  activation := ![Real.tanh, clampedRelu]
  actBound := 1

/-- Joint satisfiability of `StandingAssumptions` on the heterogeneous $2$-neuron memristive
network `sampleTwoNeuronNetwork` ($a = 2 > \frac{1}{2} \cdot 1 \cdot (3/2)^2 = 9/8$). -/
theorem sampleTwoNeuronNetwork_standingAssumptions :
    StandingAssumptions sampleTwoNeuronNetwork where
  alpha_pos := by norm_num [sampleTwoNeuronNetwork]
  alpha_lt_one := by norm_num [sampleTwoNeuronNetwork]
  decay_pos := fun i ↦ by fin_cases i <;> norm_num [sampleTwoNeuronNetwork]
  memDecay_pos := by norm_num [sampleTwoNeuronNetwork]
  memGain_nonneg := by norm_num [sampleTwoNeuronNetwork]
  windowCap_pos := fun i ↦ by fin_cases i <;> norm_num [sampleTwoNeuronNetwork]
  weightDecay_pos := fun _ _ ↦ by norm_num [sampleTwoNeuronNetwork]
  actBound_nonneg := by norm_num [sampleTwoNeuronNetwork]
  activation_locallyLipschitz := fun i ↦ by
    fin_cases i
    · exact lipschitzWith_tanh.locallyLipschitz
    · exact lipschitzWith_clampedRelu.locallyLipschitz
  activation_bounded := fun i s ↦ by
    fin_cases i
    · exact abs_tanh_le_one s
    · exact abs_clampedRelu_le_one s
  dissipativity_cond := by
    have ha : (2 : ℝ) ≤ sampleTwoNeuronNetwork.aMin := by
      dsimp [FmHHNNParams.aMin]
      rw [Finset.le_inf'_iff]
      intro i _; fin_cases i <;> norm_num [sampleTwoNeuronNetwork]
    have heta_nn : 0 ≤ sampleTwoNeuronNetwork.etaMax := by
      dsimp [FmHHNNParams.etaMax]
      exact le_trans (by norm_num [sampleTwoNeuronNetwork])
        (Finset.le_sup' sampleTwoNeuronNetwork.windowCap (Finset.mem_univ (0 : Fin 2)))
    have heta : sampleTwoNeuronNetwork.etaMax ≤ 3 / 2 := by
      dsimp [FmHHNNParams.etaMax]
      rw [Finset.sup'_le_iff]
      intro i _; fin_cases i <;> norm_num [sampleTwoNeuronNetwork]
    have hsq : sampleTwoNeuronNetwork.etaMax ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg heta_nn, abs_of_nonneg (by norm_num)]; exact heta)
    have hgain : sampleTwoNeuronNetwork.memGain = 1 := rfl
    rw [hgain]
    linarith

end Papers.arxiv_2510_20949
