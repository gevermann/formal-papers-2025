module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.NormalContraction
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2507_03426.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Nonlinear Resistance Forms, $t$-Resistances, Serial Circuits, and Graph/Hypergraph/$p$-Forms

Definitions and basic evaluation APIs for Sections 4 and 5 of *Nonlinear resistance forms* by Simon
Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved under standard Lean axioms.

## Main declarations

* **Nonlinear resistance forms, $t$-resistance & serial circuits (Section 4)**:
  `Papers.arxiv_2507_03426.tResistance`, `Papers.arxiv_2507_03426.tResistanceInfty`,
  `Papers.arxiv_2507_03426.IsNonlinearResistanceForm`,
  `Papers.arxiv_2507_03426.dirichletRestriction`,
  `Papers.arxiv_2507_03426.serialCircuitGlued`,
  `Papers.arxiv_2507_03426.serialCircuitResistor`.
* **Graph, hypergraph & $p$-resistance forms (Section 5)**:
  `Papers.arxiv_2507_03426.IsEdgeWeightFamily`, `Papers.arxiv_2507_03426.graphEnergy`,
  `Papers.arxiv_2507_03426.weightedGraphPEnergy`, `Papers.arxiv_2507_03426.weightGraph`,
  `Papers.arxiv_2507_03426.finsetOscillation`, `Papers.arxiv_2507_03426.hypergraphForm`,
  `Papers.arxiv_2507_03426.hypergraphSimpleGraph`,
  `Papers.arxiv_2507_03426.HasGenPContraction`, `Papers.arxiv_2507_03426.PFormSeminorm`,
  `Papers.arxiv_2507_03426.IsPResistanceForm`.

## Source correspondence

Read against `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`):
* Section 4 (`\label{definition:resistance}`, `\label{definition:nonlinear resistance form}`,
  `\label{theorem:additivity serial circuits}`, `\label{theorem:additivity serial circuitsII}`,
  lines 1435--1955): $t$-resistances $\mathcal{R}_t$ and $\mathcal{R}_{t,\infty}$, nonlinear
  resistance forms, Dirichlet boundary restrictions $\mathcal{E}_F$, and serial-circuit forms.
* Section 5 (`\label{example:p energy}`, `\label{proposition:hypergraph form}`,
  `\label{definition:p resistance form}`, lines 1995--2190): nonlinear graph energies, hypergraph
  forms, generalized $p$-contractions, and $p$-resistance forms.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Section 4 Carriers: $t$-Resistance, Nonlinear Resistance Forms & Serial Circuits -/

section Section4Defs

/-- The $t$-resistance
$\mathcal{R}_t(x, y) = \sup \{t(f(x) - f(y)) - \mathcal{E}(f) \mid f \in \mathcal{F}(X)\}$
(Definition 4.1). -/
def tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x y : X) : ℝ≥0∞ :=
  ⨆ f : X → ℝ, (ENNReal.ofReal (t * (f x - f y)) - ℰ f)

theorem tResistance_def {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) :
    tResistance ℰ = fun t x y ↦ ⨆ f : X → ℝ, (ENNReal.ofReal (t * (f x - f y)) - ℰ f) := by
  rfl

@[grind =]
theorem tResistance_apply {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x y : X) :
    tResistance ℰ t x y = ⨆ f : X → ℝ, (ENNReal.ofReal (t * (f x - f y)) - ℰ f) := by
  rfl

/-- The $t$-resistance to infinity
$\mathcal{R}_{t,\infty}(x) = \sup \{t f(x) - \mathcal{E}(f) \mid f \in \mathcal{F}(X)\}$
(Definition 4.1). -/
def tResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ f : X → ℝ, (ENNReal.ofReal (t * f x) - ℰ f)

theorem tResistanceInfty_def {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) :
    tResistanceInfty ℰ = fun t x ↦ ⨆ f : X → ℝ, (ENNReal.ofReal (t * f x) - ℰ f) := by
  rfl

@[grind =]
theorem tResistanceInfty_apply {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x : X) :
    tResistanceInfty ℰ t x = ⨆ f : X → ℝ, (ENNReal.ofReal (t * f x) - ℰ f) := by
  rfl

/-- A functional $\mathcal{E} : (X \to \mathbb{R}) \to [0,\infty]$ is a *nonlinear resistance form*
if it satisfies `(nRF1)` grounded convexity, `(nRF2)` pointwise lower semicontinuity, `(nRF3)`
finite elementary resistance, and `(nRF4)` compatibility with all normal contractions
(Definition 4.11). -/
structure IsNonlinearResistanceForm {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) : Prop where
  /-- `(nRF1)`: $\mathcal{E}$ is convex with $\mathcal{E}(0) = 0$. -/
  groundedConvex : Convex.IsGroundedConvex ℰ
  /-- `(nRF2)`: $\mathcal{E}$ is lower semicontinuous with respect to pointwise convergence. -/
  lowerSemicontinuous : LowerSemicontinuous ℰ
  /-- `(nRF3)`: $R_{\mathcal{E}}(x, y) < \infty$ for all $x, y \in X$. -/
  elementaryResistance_lt_top : ∀ x y : X, elementaryResistance ℰ x y < ⊤
  /-- `(nRF4)`: All normal contractions operate on $\mathcal{E}$. -/
  operatesOn : ∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C

@[simp, grind =]
theorem isNonlinearResistanceForm_iff {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) :
    IsNonlinearResistanceForm ℰ ↔
      Convex.IsGroundedConvex ℰ ∧ LowerSemicontinuous ℰ ∧
        (∀ x y : X, elementaryResistance ℰ x y < ⊤) ∧
          ∀ ⦃C : ℝ → ℝ⦄, ProbabilityTheory.IsNormalContraction C → Convex.OperatesOn ℰ C :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Dirichlet boundary restriction $\mathcal{E}_F(f) = \mathcal{E}(f)$ if $f|_F = 0$, else $\infty$
(Remark 4.12(b), line 1751). -/
def dirichletRestriction {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (F : Set X) (f : X → ℝ) : ℝ≥0∞ := by
  classical exact if ∀ x ∈ F, f x = 0 then ℰ f else ⊤

theorem dirichletRestriction_of_eq_zero {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (F : Set X)
    {f : X → ℝ} (hf : ∀ x ∈ F, f x = 0) : dirichletRestriction ℰ F f = ℰ f := by
  classical
  change (if ∀ x ∈ F, f x = 0 then ℰ f else ⊤) = ℰ f
  exact ite_eq_left hf

theorem dirichletRestriction_of_ne_zero {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (F : Set X)
    {f : X → ℝ} (hf : ¬ ∀ x ∈ F, f x = 0) : dirichletRestriction ℰ F f = ⊤ := by
  classical
  change (if ∀ x ∈ F, f x = 0 then ℰ f else ⊤) = ⊤
  exact ite_eq_right hf

/-- Serial-circuit form obtained by identifying $\xi_1 \in X_1$ and $\xi_2 \in X_2$
(Theorem 4.17): $\mathcal{E}(f) = \mathcal{E}_1(f|_{X_1}) + \mathcal{E}_2(f|_{X_2})$ when
$f(\xi_1) = f(\xi_2)$, and $\infty$ otherwise. -/
def serialCircuitGlued {X₁ X₂ : Type*} (ℰ₁ : (X₁ → ℝ) → ℝ≥0∞) (ℰ₂ : (X₂ → ℝ) → ℝ≥0∞)
    (ξ₁ : X₁) (ξ₂ : X₂) (f : X₁ ⊕ X₂ → ℝ) : ℝ≥0∞ := by
  classical
  exact if f (Sum.inl ξ₁) = f (Sum.inr ξ₂) then ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr) else ⊤

theorem serialCircuitGlued_of_eq {X₁ X₂ : Type*} (ℰ₁ : (X₁ → ℝ) → ℝ≥0∞)
    (ℰ₂ : (X₂ → ℝ) → ℝ≥0∞) (ξ₁ : X₁) (ξ₂ : X₂) {f : X₁ ⊕ X₂ → ℝ}
    (hf : f (Sum.inl ξ₁) = f (Sum.inr ξ₂)) :
    serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ f = ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr) := by
  simp [serialCircuitGlued, hf]

theorem serialCircuitGlued_of_ne {X₁ X₂ : Type*} (ℰ₁ : (X₁ → ℝ) → ℝ≥0∞)
    (ℰ₂ : (X₂ → ℝ) → ℝ≥0∞) (ξ₁ : X₁) (ξ₂ : X₂) {f : X₁ ⊕ X₂ → ℝ}
    (hf : f (Sum.inl ξ₁) ≠ f (Sum.inr ξ₂)) :
    serialCircuitGlued ℰ₁ ℰ₂ ξ₁ ξ₂ f = ⊤ := by
  simp [serialCircuitGlued, hf]

/-- Serial-circuit form connecting $\xi_1 \in X_1$ and $\xi_2 \in X_2$ via a quadratic resistor of
conductance $(4\varepsilon)^{-1}$ (Theorem 4.20):
$\mathcal{E}(f) = \mathcal{E}_1(f|_{X_1}) + \mathcal{E}_2(f|_{X_2}) +
\frac{1}{4\varepsilon}|f(\xi_1) - f(\xi_2)|^2$. -/
def serialCircuitResistor {X₁ X₂ : Type*} (ℰ₁ : (X₁ → ℝ) → ℝ≥0∞) (ℰ₂ : (X₂ → ℝ) → ℝ≥0∞)
    (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ) (f : X₁ ⊕ X₂ → ℝ) : ℝ≥0∞ :=
  ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr) +
    ENNReal.ofReal (|f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 / (4 * ε))

@[simp, grind =]
theorem serialCircuitResistor_apply {X₁ X₂ : Type*} (ℰ₁ : (X₁ → ℝ) → ℝ≥0∞)
    (ℰ₂ : (X₂ → ℝ) → ℝ≥0∞) (ξ₁ : X₁) (ξ₂ : X₂) (ε : ℝ) (f : X₁ ⊕ X₂ → ℝ) :
    serialCircuitResistor ℰ₁ ℰ₂ ξ₁ ξ₂ ε f =
      ℰ₁ (f ∘ Sum.inl) + ℰ₂ (f ∘ Sum.inr) +
        ENNReal.ofReal (|f (Sum.inl ξ₁) - f (Sum.inr ξ₂)| ^ 2 / (4 * ε)) := by
  rfl

end Section4Defs

/-! ### 2. Section 5 Carriers: Graph Forms, Hypergraph Forms & $p$-Resistance Forms -/

section Section5Defs

/-- Standing assumptions on an edge-potential family $w = \{w_{xy}\}_{x,y \in X}$ of symmetric
lower semicontinuous grounded convex functions $w_{xy} : \mathbb{R} \to [0,\infty]$ with
$w_{xy} = w_{yx}$ (Section 5.1, lines 1997--2001). -/
structure IsEdgeWeightFamily {X : Type*} (w : X → X → ℝ → ℝ≥0∞) : Prop where
  /-- Each $w_{xy}$ is grounded convex on $\mathbb{R}$ ($w_{xy}(0) = 0$ and convex). -/
  groundedConvex : ∀ x y : X, Convex.IsGroundedConvex (w x y)
  /-- Each $w_{xy}$ is symmetric ($w_{xy}(-t) = w_{xy}(t)$). -/
  even : ∀ (x y : X) (t : ℝ), w x y (-t) = w x y t
  /-- Each $w_{xy}$ is lower semicontinuous on $\mathbb{R}$. -/
  lowerSemicontinuous : ∀ x y : X, LowerSemicontinuous (w x y)
  /-- Symmetry in the vertex pair ($w_{xy} = w_{yx}$). -/
  symm : ∀ x y : X, w x y = w y x

/-- Nonlinear graph energy $\mathcal{E}_w(f) = \sum_{x,y \in X} w_{xy}(f(x) - f(y))$
(Section 5.1, line 1999). -/
def graphEnergy {X : Type*} (w : X → X → ℝ → ℝ≥0∞) (f : X → ℝ) : ℝ≥0∞ :=
  ∑' p : X × X, w p.1 p.2 (f p.1 - f p.2)

@[simp, grind =]
theorem graphEnergy_apply {X : Type*} (w : X → X → ℝ → ℝ≥0∞) (f : X → ℝ) :
    graphEnergy w f = ∑' p : X × X, w p.1 p.2 (f p.1 - f p.2) := by
  rfl

/-- Edge-potential family $w_{xy}(t) = \frac{1}{p} b(x,y) |t|^p$ inducing the $p$-energy of a
symmetric weighted graph $b : X \times X \to [0,\infty)$ (Example 5.1). -/
def weightedGraphPEnergy {X : Type*} (b : X → X → ℝ≥0) (p : ℝ) (x y : X) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((b x y : ℝ) / p * |t| ^ p)

@[simp, grind =]
theorem weightedGraphPEnergy_apply {X : Type*} (b : X → X → ℝ≥0) (p : ℝ) (x y : X) (t : ℝ) :
    weightedGraphPEnergy b p x y t = ENNReal.ofReal ((b x y : ℝ) / p * |t| ^ p) := by
  rfl

/-- Simple graph $G_w$ on $X$ in which distinct vertices $x \ne y$ are adjacent iff $w_{xy} \ne 0$
(Section 5.1, line 2043). -/
def weightGraph {X : Type*} (w : X → X → ℝ → ℝ≥0∞) (hsym : ∀ x y : X, w x y = w y x) :
    SimpleGraph X where
  Adj x y := x ≠ y ∧ w x y ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hsym _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem weightGraph_adj {X : Type*} (w : X → X → ℝ → ℝ≥0∞) (hsym : ∀ x y : X, w x y = w y x)
    (x y : X) : (weightGraph w hsym).Adj x y ↔ x ≠ y ∧ w x y ≠ 0 := by
  rfl

/-- Oscillation $\max_{x \in K} f(x) - \min_{x \in K} f(x)$ of $f$ on a finite set $K \subset X$
(vanishing when $K = \emptyset$). -/
def finsetOscillation {X : Type*} (K : Finset X) (f : X → ℝ) : ℝ :=
  if hK : K.Nonempty then K.sup' hK f - K.inf' hK f else 0

@[simp, grind =]
theorem finsetOscillation_empty {X : Type*} (f : X → ℝ) :
    finsetOscillation (∅ : Finset X) f = 0 := by
  simp [finsetOscillation]

theorem finsetOscillation_of_nonempty {X : Type*} {K : Finset X} (hK : K.Nonempty) (f : X → ℝ) :
    finsetOscillation K f = K.sup' hK f - K.inf' hK f := by
  simp [finsetOscillation, hK]

/-- Hypergraph energy $\mathcal{E}_\mu(f) = \sum_{K \in \mathcal{P}_c(X)} \mu(K)
(\max_{x \in K} f(x) - \min_{x \in K} f(x))^2$ (Section 5.2, line 2105). -/
def hypergraphForm {X : Type*} (μ : Finset X → ℝ≥0) (f : X → ℝ) : ℝ≥0∞ :=
  ∑' K : Finset X, ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K f) ^ 2)

@[simp, grind =]
theorem hypergraphForm_apply {X : Type*} (μ : Finset X → ℝ≥0) (f : X → ℝ) :
    hypergraphForm μ f =
      ∑' K : Finset X, ENNReal.ofReal ((μ K : ℝ) * (finsetOscillation K f) ^ 2) := by
  rfl

/-- Simple graph $G_\mu$ on $X$ in which $x \ne y$ are adjacent iff some finite hyperedge
$K \subset X$ with $\mu(K) > 0$ contains both $x$ and $y$ (Section 5.2, line 2109). -/
def hypergraphSimpleGraph {X : Type*} (μ : Finset X → ℝ≥0) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ K : Finset X, 0 < μ K ∧ x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨hne, K, hμ, hx, hy⟩ ↦ ⟨hne.symm, K, hμ, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem hypergraphSimpleGraph_adj {X : Type*} (μ : Finset X → ℝ≥0) (x y : X) :
    (hypergraphSimpleGraph μ).Adj x y ↔
      x ≠ y ∧ ∃ K : Finset X, 0 < μ K ∧ x ∈ K ∧ y ∈ K := by
  rfl

/-- Generalized $p$-contraction property of Kajino--Shimizu (Definition 5.7): for all
$1 \le q_1 \le p \le q_2 \le \infty$, all $d_1, d_2 \in \mathbb{N}$, and all origin-fixing
$(\ell^{q_1}, \ell^{q_2})$-contractions $T : \mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$, the pointwise
composition $T(f)$ maps $D(\mathcal{E})^{d_1}$ into $D(\mathcal{E})^{d_2}$ with
$|\mathcal{E}^{1/p}(T(f))|_{q_2} \le |\mathcal{E}^{1/p}(f)|_{q_1}$. -/
def HasGenPContraction {X : Type*} (p : ℝ) (ℰ : (X → ℝ) → ℝ≥0∞) : Prop :=
  ∀ ⦃q₁ q₂ : ℝ≥0∞⦄, 1 ≤ q₁ → q₁ ≤ ENNReal.ofReal p → ENNReal.ofReal p ≤ q₂ →
    ∀ ⦃d₁ d₂ : ℕ⦄ (T : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)),
      T 0 = 0 →
      (∀ x y : Fin d₁ → ℝ,
        ‖WithLp.toLp q₂ (T x - T y)‖ ≤ ‖WithLp.toLp q₁ (x - y)‖) →
      ∀ f : Fin d₁ → (X → ℝ), (∀ i, f i ∈ Convex.modularDomain ℰ) →
        (∀ j, (fun x ↦ T (fun i ↦ f i x) j) ∈ Convex.modularDomain ℰ) ∧
          ‖WithLp.toLp q₂ (fun j ↦ (ℰ (fun x ↦ T (fun i ↦ f i x) j)).toReal ^ (1 / p))‖ ≤
            ‖WithLp.toLp q₁ (fun i ↦ (ℰ (f i)).toReal ^ (1 / p))‖

theorem hasGenPContraction_def {X : Type*} (p : ℝ) (ℰ : (X → ℝ) → ℝ≥0∞) :
    HasGenPContraction p ℰ =
      (∀ ⦃q₁ q₂ : ℝ≥0∞⦄, 1 ≤ q₁ → q₁ ≤ ENNReal.ofReal p → ENNReal.ofReal p ≤ q₂ →
        ∀ ⦃d₁ d₂ : ℕ⦄ (T : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)),
          T 0 = 0 →
          (∀ x y : Fin d₁ → ℝ,
            ‖WithLp.toLp q₂ (T x - T y)‖ ≤ ‖WithLp.toLp q₁ (x - y)‖) →
          ∀ f : Fin d₁ → (X → ℝ), (∀ i, f i ∈ Convex.modularDomain ℰ) →
            (∀ j, (fun x ↦ T (fun i ↦ f i x) j) ∈ Convex.modularDomain ℰ) ∧
              ‖WithLp.toLp q₂ (fun j ↦ (ℰ (fun x ↦ T (fun i ↦ f i x) j)).toReal ^ (1 / p))‖ ≤
                ‖WithLp.toLp q₁ (fun i ↦ (ℰ (f i)).toReal ^ (1 / p))‖) := by
  rfl

/-- Condition $(\mathrm{RF1})_p$ of Definition 5.8:
$\ker \mathcal{E} = \mathbb{R} \cdot \mathbf{1}$, $D(\mathcal{E})$ is a linear subspace of
$\mathcal{F}(X)$, and $\mathcal{E}^{1/p}$ is a seminorm on $D(\mathcal{E})$. -/
structure PFormSeminorm {X : Type*} (p : ℝ) (ℰ : (X → ℝ) → ℝ≥0∞) : Prop where
  /-- $\ker \mathcal{E} = \mathbb{R} \cdot \mathbf{1}$. -/
  ker_eq_const : {f : X → ℝ | ℰ f = 0} = (constSubmodule X : Set (X → ℝ))
  /-- Closure of $D(\mathcal{E})$ under addition. -/
  domain_add : ∀ ⦃f g : X → ℝ⦄,
    f ∈ Convex.modularDomain ℰ → g ∈ Convex.modularDomain ℰ → f + g ∈ Convex.modularDomain ℰ
  /-- Closure of $D(\mathcal{E})$ under scalar multiplication. -/
  domain_smul : ∀ (c : ℝ) ⦃f : X → ℝ⦄,
    f ∈ Convex.modularDomain ℰ → c • f ∈ Convex.modularDomain ℰ
  /-- Subadditivity of $\mathcal{E}^{1/p}$ on $D(\mathcal{E})$. -/
  rpow_add_le : ∀ ⦃f g : X → ℝ⦄,
    f ∈ Convex.modularDomain ℰ → g ∈ Convex.modularDomain ℰ →
      (ℰ (f + g)).toReal ^ (1 / p) ≤ (ℰ f).toReal ^ (1 / p) + (ℰ g).toReal ^ (1 / p)
  /-- Absolute $1$-homogeneity of $\mathcal{E}^{1/p}$ on $D(\mathcal{E})$. -/
  rpow_smul : ∀ (c : ℝ) ⦃f : X → ℝ⦄,
    f ∈ Convex.modularDomain ℰ → (ℰ (c • f)).toReal ^ (1 / p) = |c| * (ℰ f).toReal ^ (1 / p)

/-- Under $(\mathrm{RF1})_p$ ($p > 0$), $\mathcal{E}(0) = 0$. -/
theorem PFormSeminorm.map_zero {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hs : PFormSeminorm p ℰ) : ℰ 0 = 0 := by
  have h0 : (0 : X → ℝ) ∈ (constSubmodule X : Set (X → ℝ)) := (constSubmodule X).zero_mem
  rw [← hs.ker_eq_const] at h0
  exact h0

/-- Under $(\mathrm{RF1})_p$ ($p > 0$), $\mathcal{E}$ is symmetric ($\mathcal{E}(-f) =
\mathcal{E}(f)$). -/
theorem PFormSeminorm.even {X : Type*} {p : ℝ} (hp : 0 < p) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hs : PFormSeminorm p ℰ) (f : X → ℝ) : ℰ (-f) = ℰ f := by
  by_cases hf : f ∈ Convex.modularDomain ℰ
  · have hnf : -f ∈ Convex.modularDomain ℰ := by simpa using hs.domain_smul (-1) hf
    have hf' : ℰ f < ⊤ := (Convex.mem_modularDomain_iff ℰ f).mp hf
    have hnf' : ℰ (-f) < ⊤ := (Convex.mem_modularDomain_iff ℰ (-f)).mp hnf
    have heq := hs.rpow_smul (-1) hf
    simp only [neg_one_smul, abs_neg, abs_one, one_mul] at heq
    have htr : (ℰ (-f)).toReal = (ℰ f).toReal := by
      have h1 := congrArg (fun r : ℝ ↦ r ^ p) heq
      simpa only [← Real.rpow_mul ENNReal.toReal_nonneg, one_div, inv_mul_cancel₀ hp.ne',
        Real.rpow_one] using h1
    rw [← ENNReal.ofReal_toReal hnf'.ne, ← ENNReal.ofReal_toReal hf'.ne, htr]
  · have hnf : -f ∉ Convex.modularDomain ℰ := fun h ↦ hf (by simpa using hs.domain_smul (-1) h)
    simp only [Convex.mem_modularDomain_iff, not_lt, top_le_iff] at hf hnf
    rw [hf, hnf]

/-- Under $(\mathrm{RF1})_p$ ($p > 0$), $\mathcal{E}$ is positively $p$-homogeneous. -/
theorem PFormSeminorm.isPosHomogeneous {X : Type*} {p : ℝ} (hp : 0 < p) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hs : PFormSeminorm p ℰ) : Convex.IsPosHomogeneous p ℰ := by
  rw [Convex.isPosHomogeneous_iff]
  intro f c hc
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [hs.map_zero, Real.zero_rpow hp.ne']
  · by_cases hf : f ∈ Convex.modularDomain ℰ
    · have hcf : c • f ∈ Convex.modularDomain ℰ := hs.domain_smul c hf
      have hf' : ℰ f < ⊤ := (Convex.mem_modularDomain_iff ℰ f).mp hf
      have hcf' : ℰ (c • f) < ⊤ := (Convex.mem_modularDomain_iff ℰ (c • f)).mp hcf
      have heq := congrArg (fun r : ℝ ↦ r ^ p) (hs.rpow_smul c hf)
      simp only [← Real.rpow_mul ENNReal.toReal_nonneg, one_div, inv_mul_cancel₀ hp.ne',
        Real.rpow_one, abs_of_pos hcpos] at heq
      rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hp.ne', Real.rpow_one] at heq
      rw [← ENNReal.ofReal_toReal hcf'.ne, heq,
        ENNReal.ofReal_mul (Real.rpow_nonneg hcpos.le p), ENNReal.ofReal_toReal hf'.ne]
    · have hcf : c • f ∉ Convex.modularDomain ℰ := fun h ↦
        hf (by simpa [inv_smul_smul₀ hcpos.ne'] using hs.domain_smul c⁻¹ h)
      simp only [Convex.mem_modularDomain_iff, not_lt, top_le_iff] at hf hcf
      rw [hf, hcf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hcpos p)).ne']

/-- Under $(\mathrm{RF1})_p$ ($1 \le p$), $\mathcal{E}$ is grounded convex. -/
theorem PFormSeminorm.groundedConvex {X : Type*} {p : ℝ} (hp : 1 ≤ p) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hs : PFormSeminorm p ℰ) : Convex.IsGroundedConvex ℰ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [Convex.isGroundedConvex_iff]
  refine ⟨hs.map_zero, fun f g a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · obtain rfl : a = 1 := by linarith
      simp
    · by_cases hf : f ∈ Convex.modularDomain ℰ
      · by_cases hg : g ∈ Convex.modularDomain ℰ
        · have haf : a • f ∈ Convex.modularDomain ℰ := hs.domain_smul a hf
          have hbg : b • g ∈ Convex.modularDomain ℰ := hs.domain_smul b hg
          have hsum : a • f + b • g ∈ Convex.modularDomain ℰ := hs.domain_add haf hbg
          have hf' : ℰ f < ⊤ := (Convex.mem_modularDomain_iff ℰ f).mp hf
          have hg' : ℰ g < ⊤ := (Convex.mem_modularDomain_iff ℰ g).mp hg
          have hsum' : ℰ (a • f + b • g) < ⊤ :=
            (Convex.mem_modularDomain_iff ℰ (a • f + b • g)).mp hsum
          have htri := (hs.rpow_add_le haf hbg).trans_eq
            (by rw [hs.rpow_smul a hf, hs.rpow_smul b hg, abs_of_pos hapos, abs_of_pos hbpos])
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) htri hp0.le
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div, inv_mul_cancel₀ hp0.ne',
            Real.rpow_one] at hpow
          have hconv := (convexOn_rpow hp).2 (x := (ℰ f).toReal ^ p⁻¹)
            (mem_Ici.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg p⁻¹))
            (y := (ℰ g).toReal ^ p⁻¹)
            (mem_Ici.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg p⁻¹)) hapos.le hbpos.le hab
          simp only [smul_eq_mul, ← Real.rpow_mul ENNReal.toReal_nonneg,
            inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hconv
          have htot := hpow.trans hconv
          rw [← ENNReal.ofReal_toReal hsum'.ne, ← ENNReal.ofReal_toReal hf'.ne,
            ← ENNReal.ofReal_toReal hg'.ne, ← ENNReal.ofReal_mul hapos.le,
            ← ENNReal.ofReal_mul hbpos.le,
            ← ENNReal.ofReal_add (mul_nonneg hapos.le ENNReal.toReal_nonneg)
              (mul_nonneg hbpos.le ENNReal.toReal_nonneg)]
          exact ENNReal.ofReal_le_ofReal htot
        · simp only [Convex.mem_modularDomain_iff, not_lt, top_le_iff] at hg
          rw [hg, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbpos).ne', add_top]
          exact le_top
      · simp only [Convex.mem_modularDomain_iff, not_lt, top_le_iff] at hf
        rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hapos).ne', top_add]
        exact le_top

/-- A $p$-resistance form ($1 < p < \infty$) in the sense of Kajino--Shimizu (Definition 5.8):
satisfies $(\mathrm{RF1})_p$--$(\mathrm{RF5})_p$. -/
structure IsPResistanceForm {X : Type*} (p : ℝ) (hp : 1 < p) (ℰ : (X → ℝ) → ℝ≥0∞) : Prop where
  /-- $(\mathrm{RF1})_p$: $\ker \mathcal{E} = \mathbb{R} \cdot \mathbf{1}$ and $\mathcal{E}^{1/p}$
  is a seminorm on $D(\mathcal{E})$. -/
  seminorm : PFormSeminorm p ℰ
  /-- $(\mathrm{RF2})_p$: $(D(\mathcal{E}) / \mathbb{R} \cdot \mathbf{1}, \mathcal{E}^{1/p})$ is a
  Banach space. -/
  completeQuotient :
    CompleteSpace (LuxemburgQuotient (seminorm.groundedConvex hp.le)
      (seminorm.even (zero_lt_one.trans hp)))
  /-- $(\mathrm{RF3})_p$: $D(\mathcal{E})$ separates the points of $X$. -/
  separatesPoints : ∀ ⦃x y : X⦄, x ≠ y → ∃ f ∈ Convex.modularDomain ℰ, f x ≠ f y
  /-- $(\mathrm{RF4})_p$: $R_{\mathcal{E}}(x, y) < \infty$ for all $x, y \in X$. -/
  elementaryResistance_lt_top : ∀ x y : X, elementaryResistance ℰ x y < ⊤
  /-- $(\mathrm{RF5})_p$: $\mathcal{E}$ satisfies the generalized $p$-contraction property. -/
  genPContraction : HasGenPContraction p ℰ

end Section5Defs

end Papers.arxiv_2507_03426
