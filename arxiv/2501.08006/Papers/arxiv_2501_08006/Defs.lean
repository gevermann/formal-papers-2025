module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Core Definitions for the Boundary-Informed Alone Neural Network (BIAN)

This module defines the neural network architecture, loss functionals, Hölder seminorm,
hypercube partitions, Voronoi partitions, and convergence assumptions for the Boundary-Informed
Alone Neural Network (BIAN) method of `arXiv:2501.08006v1`.

## Main declarations

* `Papers.«arxiv-2501.08006».cubicRelu`, `Papers.«arxiv-2501.08006».vecCubicRelu`:
  the cubic-ReLU activation $\sigma(x) = \max\{x^3, 0\}$ and its coordinatewise vector action.
* `Papers.«arxiv-2501.08006».ResidualBlockParams`, `Papers.«arxiv-2501.08006».BianNetParams`,
  `Papers.«arxiv-2501.08006».BianCollaborativeModel`:
  the residual network architecture and three-network collaborative optimization model.
* `Papers.«arxiv-2501.08006».holderSeminorm`:
  the Hölder seminorm $[f]_{a;U}$ on subsets of $\mathbb{R}^d$.
* `Papers.«arxiv-2501.08006».pointwiseLoss`, `Papers.«arxiv-2501.08006».empiricalLoss`,
  `Papers.«arxiv-2501.08006».expectedLoss`:
  the pointwise, empirical, and population BIAN loss functionals.
* `Papers.«arxiv-2501.08006».hypercube`, `Papers.«arxiv-2501.08006».IsEpsNet`,
  `Papers.«arxiv-2501.08006».IsMeasurableVoronoiPartition`,
  `Papers.«arxiv-2501.08006».BianConvergenceAssumptions`:
  the covering, Voronoi, and measure-density assumptions for convergence analysis.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Section 2, equations (2.12)–(2.21); Section 3, equations (3.1)–(3.3) and Assumption 1
  (referred to as Assumption 3.1 in Section 3 prose).
-/

public section

open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Metric

namespace Papers.arxiv_2501_08006

/-! ### Activation function and neural network architecture -/

/-- The cubic-ReLU activation function $\sigma(x) = \max\{x^3, 0\}$. -/
def cubicRelu (x : ℝ) : ℝ := max (x ^ 3) 0

theorem cubicRelu_def (x : ℝ) : cubicRelu x = max (x ^ 3) 0 := by
  unfold cubicRelu
  rfl

@[simp]
theorem cubicRelu_zero : cubicRelu 0 = 0 := by
  simp [cubicRelu]

theorem cubicRelu_nonneg (x : ℝ) : 0 ≤ cubicRelu x := by
  unfold cubicRelu
  exact le_max_right _ _

theorem cubicRelu_of_nonpos {x : ℝ} (hx : x ≤ 0) : cubicRelu x = 0 := by
  unfold cubicRelu
  exact max_eq_right (Odd.pow_nonpos (by decide) hx)

theorem cubicRelu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cubicRelu x = x ^ 3 := by
  unfold cubicRelu
  exact max_eq_left (pow_nonneg hx 3)

theorem continuous_cubicRelu : Continuous cubicRelu := by
  unfold cubicRelu
  exact (continuous_pow 3).max continuous_const

/-- Coordinatewise application of `cubicRelu` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecCubicRelu {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun k ↦ cubicRelu (v k)

@[simp]
theorem vecCubicRelu_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    vecCubicRelu v k = cubicRelu (v k) := by
  unfold vecCubicRelu
  rfl

/-- Parameters $(W_1, W_2, b_1, b_2)$ of a single residual block of width $m$. -/
structure ResidualBlockParams (m : ℕ) where
  /-- First linear layer weight matrix. -/
  W₁ : Matrix (Fin m) (Fin m) ℝ
  /-- Second linear layer weight matrix. -/
  W₂ : Matrix (Fin m) (Fin m) ℝ
  /-- First linear layer bias vector. -/
  b₁ : EuclideanSpace ℝ (Fin m)
  /-- Second linear layer bias vector. -/
  b₂ : EuclideanSpace ℝ (Fin m)

/-- Apply a matrix-vector affine map $x \mapsto W x + b$ in Euclidean coordinates. -/
noncomputable def affineLayer {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin q) :=
  (WithLp.equiv 2 (Fin q → ℝ)).symm fun k ↦ (∑ j : Fin p, W k j * x j) + b k

@[simp]
theorem affineLayer_apply {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) (x : EuclideanSpace ℝ (Fin p)) (k : Fin q) :
    affineLayer W b x k = (∑ j : Fin p, W k j * x j) + b k := by
  unfold affineLayer
  rfl

/-- Forward pass $f_\vartheta(x) = \sigma(W_2 \sigma(W_1 x + b_1) + b_2) + x$ of a residual
block. -/
noncomputable def ResidualBlockParams.eval {m : ℕ} (p : ResidualBlockParams m)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  vecCubicRelu (affineLayer p.W₂ p.b₂ (vecCubicRelu (affineLayer p.W₁ p.b₁ x))) + x

theorem ResidualBlockParams.eval_def {m : ℕ} (p : ResidualBlockParams m)
    (x : EuclideanSpace ℝ (Fin m)) :
    p.eval x =
      vecCubicRelu (affineLayer p.W₂ p.b₂ (vecCubicRelu (affineLayer p.W₁ p.b₁ x))) + x := by
  unfold ResidualBlockParams.eval
  rfl

/-- Parameters of a BIAN network with input layer, two residual blocks of width $m$, and
linear output layer. -/
structure BianNetParams (nIn m nOut : ℕ) where
  /-- Input layer weight matrix. -/
  WIn : Matrix (Fin m) (Fin nIn) ℝ
  /-- Input layer bias vector. -/
  bIn : EuclideanSpace ℝ (Fin m)
  /-- First residual block parameters. -/
  block₁ : ResidualBlockParams m
  /-- Second residual block parameters. -/
  block₂ : ResidualBlockParams m
  /-- Output layer weight matrix. -/
  WOut : Matrix (Fin nOut) (Fin m) ℝ
  /-- Output layer bias vector. -/
  bOut : EuclideanSpace ℝ (Fin nOut)

/-- Forward evaluation $u_{\mathrm{net}}(x; \theta) = W_{\mathrm{out}} (f_{\vartheta_2} \circ
f_{\vartheta_1})(\sigma(W_{\mathrm{in}} x + b_{\mathrm{in}})) + b_{\mathrm{out}}$. -/
noncomputable def BianNetParams.eval {nIn m nOut : ℕ} (θ : BianNetParams nIn m nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) : EuclideanSpace ℝ (Fin nOut) :=
  affineLayer θ.WOut θ.bOut
    (θ.block₂.eval (θ.block₁.eval (vecCubicRelu (affineLayer θ.WIn θ.bIn x))))

theorem BianNetParams.eval_def {nIn m nOut : ℕ} (θ : BianNetParams nIn m nOut)
    (x : EuclideanSpace ℝ (Fin nIn)) :
    θ.eval x =
      affineLayer θ.WOut θ.bOut
        (θ.block₂.eval (θ.block₁.eval (vecCubicRelu (affineLayer θ.WIn θ.bIn x)))) := by
  unfold BianNetParams.eval
  rfl

/-- Scalar evaluation of a single-output BIAN network. -/
noncomputable def BianNetParams.evalScalar {d m : ℕ} (θ : BianNetParams d m 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  θ.eval x 0

/-- The three-network collaborative optimization model of BIAN: approximator $\theta_1$,
generator $\theta_2$, and discriminator $\theta_3$. -/
structure BianCollaborativeModel (d m : ℕ) where
  /-- Approximator network estimating the equivalent source term. -/
  approximator : BianNetParams d m 1
  /-- Generator network predicting the PDE solution field. -/
  generator : BianNetParams d m 1
  /-- Discriminator network evaluating solution consistency. -/
  discriminator : BianNetParams d m 1

/-- Discrete boundary loss $\mathrm{Loss}_1(\theta_1) = \frac{1}{N_b} \sum_{i=1}^{N_b}
\|R_1(P_i, \theta_1)\|^2$. -/
noncomputable def discreteBoundaryLoss {α : Type*} {Nb : ℕ} (R₁ : α → ℝ) (P : Fin Nb → α) : ℝ :=
  (1 / (Nb : ℝ)) * ∑ i : Fin Nb, (R₁ (P i)) ^ 2

/-- Discrete interior loss $\mathrm{Loss}_2(\theta_2) = \frac{1}{N_i} \sum_{i=1}^{N_i}
\|R_2(p_i, \theta_2)\|^2$. -/
noncomputable def discreteInteriorLoss {α : Type*} {Ni : ℕ} (R₂ : α → ℝ) (p : Fin Ni → α) : ℝ :=
  (1 / (Ni : ℝ)) * ∑ i : Fin Ni, (R₂ (p i)) ^ 2

/-- Discriminator evaluation loss $\mathrm{Loss}_3 = \frac{1}{N_d} \sum_{i=1}^{N_d}
\|u_2(p_i) - u_{\mathrm{actual}}(p_i)\|^2$. -/
noncomputable def discriminatorLoss {α : Type*} {Nd : ℕ} (u₂ uActual : α → ℝ) (p : Fin Nd → α) :
    ℝ :=
  (1 / (Nd : ℝ)) * ∑ i : Fin Nd, (u₂ (p i) - uActual (p i)) ^ 2

/-! ### Hölder seminorm and BIAN loss functionals -/

/-- The Hölder seminorm $[f]_{a;U} = \sup_{x, y \in U,\, x \neq y} \frac{|f(x) - f(y)|}
{\|x - y\|^a}$ on a set $U \subseteq \mathbb{R}^d$. -/
noncomputable def holderSeminorm {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0 :=
  sSup {c : ℝ≥0 | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ c = ‖f x - f y‖₊ / ‖x - y‖₊ ^ a}

/-- A function satisfying `HolderOnWith L a f U` obeys the Euclidean distance bound
$|f(x) - f(y)| \leq L \|x - y\|^a$ for all $x, y \in U$. -/
theorem holderOnWith_dist_le {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {L a : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith L a f U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    |f x - f y| ≤ (L : ℝ) * dist x y ^ (a : ℝ) := by
  have h := hf x hx y hy
  rw [edist_dist, edist_dist] at h
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (L : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  have hrpow : ENNReal.ofReal (dist x y) ^ (a : ℝ) = ENNReal.ofReal (dist x y ^ (a : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg a)
  rw [hL, hrpow, ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hnonneg : 0 ≤ (L : ℝ) * dist x y ^ (a : ℝ) :=
    mul_nonneg (NNReal.coe_nonneg L) (Real.rpow_nonneg dist_nonneg _)
  rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal hnonneg] at hreal
  simpa [Real.dist_eq] using hreal

/-- Pointwise squared residual loss $L(x_b, x_i; h) = (F(x_b) - A[h](x_i))^2$. -/
def pointwiseLoss {d : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xb xi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (F xb - A_h xi) ^ 2

theorem pointwiseLoss_def {d : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xb xi : EuclideanSpace ℝ (Fin d)) :
    pointwiseLoss F A_h xb xi = (F xb - A_h xi) ^ 2 := by
  unfold pointwiseLoss
  rfl

theorem pointwiseLoss_nonneg {d : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (xb xi : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pointwiseLoss F A_h xb xi := by
  unfold pointwiseLoss
  exact sq_nonneg _

/-- Empirical loss $\mathrm{Loss}_{\boldsymbol{m}}(h) = \frac{1}{m_b m_i} \sum_{k=1}^{m_b}
\sum_{\ell=1}^{m_i} L(x_b^k, x_i^\ell; h)$ over boundary and interior sample sets. -/
noncomputable def empiricalLoss {d mb mi : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (Tb : Fin mb → EuclideanSpace ℝ (Fin d))
    (Ti : Fin mi → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((mb : ℝ) * (mi : ℝ))) *
    ∑ k : Fin mb, ∑ l : Fin mi, pointwiseLoss F A_h (Tb k) (Ti l)

theorem empiricalLoss_def {d mb mi : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (Tb : Fin mb → EuclideanSpace ℝ (Fin d))
    (Ti : Fin mi → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss F A_h Tb Ti =
      (1 / ((mb : ℝ) * (mi : ℝ))) *
        ∑ k : Fin mb, ∑ l : Fin mi, pointwiseLoss F A_h (Tb k) (Ti l) := by
  unfold empiricalLoss
  rfl

theorem empiricalLoss_nonneg {d mb mi : ℕ} (F A_h : EuclideanSpace ℝ (Fin d) → ℝ)
    (Tb : Fin mb → EuclideanSpace ℝ (Fin d))
    (Ti : Fin mi → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalLoss F A_h Tb Ti := by
  unfold empiricalLoss
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pointwiseLoss_nonneg _ _ _ _

/-- Expected population loss $\mathrm{Loss}(h) = \mathbb{E}_{(x_b, x_i) \sim \mu_b \otimes \mu_i}
[L(x_b, x_i; h)]$. -/
noncomputable def expectedLoss {d : ℕ} (μb μi : Measure (EuclideanSpace ℝ (Fin d)))
    (F A_h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    pointwiseLoss F A_h p.1 p.2 ∂(μb.prod μi)

theorem expectedLoss_def {d : ℕ} (μb μi : Measure (EuclideanSpace ℝ (Fin d)))
    (F A_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    expectedLoss μb μi F A_h =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        pointwiseLoss F A_h p.1 p.2 ∂(μb.prod μi) := by
  unfold expectedLoss
  rfl

/-! ### Hypercubes, $\varepsilon$-nets, Voronoi partitions, and Assumption 3.1 -/

/-- Axis-aligned closed hypercube $H_\varepsilon(z)$ of side length $\varepsilon$ centered at
$z \in \mathbb{R}^d$. -/
def hypercube {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r : Fin d, |x r - z r| ≤ ε / 2}

theorem mem_hypercube_iff {d : ℕ} {z x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    x ∈ hypercube z ε ↔ ∀ r : Fin d, |x r - z r| ≤ ε / 2 := by
  unfold hypercube
  rfl

/-- A finite point tuple $T : \mathrm{Fin}\,m \to \mathbb{R}^d$ forms an $\varepsilon$-net of
$S \subseteq \mathbb{R}^d$. -/
def IsEpsNet {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (T : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  (∀ k : Fin m, T k ∈ S) ∧ ∀ x ∈ S, ∃ k : Fin m, dist x (T k) ≤ ε

theorem isEpsNet_def {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (T : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsEpsNet S T ε ↔ (∀ k : Fin m, T k ∈ S) ∧ ∀ x ∈ S, ∃ k : Fin m, dist x (T k) ≤ ε := by
  unfold IsEpsNet
  rfl

/-- A measurable Voronoi partition $\{A_k\}_{k=1}^m$ of $S$ generated by centers
$\{T_k\}_{k=1}^m$: the cells are measurable, pairwise disjoint, cover $S$, and every
$x \in A_k$ minimizes Euclidean distance to $T_k$ among all centers. -/
structure IsMeasurableVoronoiPartition {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (T : Fin m → EuclideanSpace ℝ (Fin d))
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Each Voronoi cell is measurable. -/
  measurable_cell : ∀ k : Fin m, MeasurableSet (A k)
  /-- Distinct Voronoi cells are disjoint. -/
  pairwiseDisjoint : Pairwise fun j k ↦ Disjoint (A j) (A k)
  /-- The union of all Voronoi cells equals `S`. -/
  iUnion_eq : (⋃ k : Fin m, A k) = S
  /-- Every point in cell `k` minimizes distance to `T k`. -/
  nearest_center : ∀ (k : Fin m) {x : EuclideanSpace ℝ (Fin d)}, x ∈ A k →
    ∀ k' : Fin m, dist x (T k) ≤ dist x (T k')

/-- Hypercube partition and lower cell-measure hypothesis on `(S, μ)` with dimension exponent
`s`, constant `c > 0`, and scale threshold `ε₀ > 0`: for every `0 < ε ≤ ε₀`, `S` admits a
finite measurable partition into cells contained in side-`ε` hypercubes, each of `μ`-measure
at least `c * ε ^ s`. -/
structure CubePartitionHypothesis {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s c ε₀ : ℝ) : Prop where
  /-- Positivity of the partition scale threshold. -/
  eps0_pos : 0 < ε₀
  /-- Existence of measurable hypercube partitions with cell-mass lower bound at every
  scale `0 < ε ≤ ε₀`. -/
  exists_partition :
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (K : ℕ) (cells : Fin K → Set (EuclideanSpace ℝ (Fin d)))
        (centers : Fin K → EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin K, MeasurableSet (cells j)) ∧
        (Pairwise fun j k ↦ Disjoint (cells j) (cells k)) ∧
        (⋃ j : Fin K, cells j) = S ∧
        (∀ j : Fin K, cells j ⊆ hypercube (centers j) ε) ∧
        (∀ j : Fin K, ENNReal.ofReal (c * ε ^ s) ≤ μ (cells j))

theorem cubePartitionHypothesis_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s c ε₀ : ℝ) :
    CubePartitionHypothesis S μ s c ε₀ ↔
      0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∃ (K : ℕ) (cells : Fin K → Set (EuclideanSpace ℝ (Fin d)))
            (centers : Fin K → EuclideanSpace ℝ (Fin d)),
            (∀ j : Fin K, MeasurableSet (cells j)) ∧
            (Pairwise fun j k ↦ Disjoint (cells j) (cells k)) ∧
            (⋃ j : Fin K, cells j) = S ∧
            (∀ j : Fin K, cells j ⊆ hypercube (centers j) ε) ∧
            (∀ j : Fin K, ENNReal.ofReal (c * ε ^ s) ≤ μ (cells j)) := by
  constructor
  · intro h
    exact ⟨h.eps0_pos, h.exists_partition⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

/-- Upper closed-ball measure bound $\mu(B_\varepsilon(x) \cap S) \leq C \varepsilon^s$ for
all $x \in S$ and $\varepsilon > 0$. -/
structure BallUpperBoundHypothesis {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s C : ℝ) : Prop where
  /-- Upper closed-ball measure bound at all positive radii. -/
  measure_closedBall_inter_le :
    ∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < ε → x ∈ S →
      μ (Metric.closedBall x ε ∩ S) ≤ ENNReal.ofReal (C * ε ^ s)

theorem ballUpperBoundHypothesis_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s C : ℝ) :
    BallUpperBoundHypothesis S μ s C ↔
      ∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < ε → x ∈ S →
        μ (Metric.closedBall x ε ∩ S) ≤ ENNReal.ofReal (C * ε ^ s) := by
  constructor
  · intro h
    exact h.measure_closedBall_inter_le
  · intro h
    exact ⟨h⟩

/-- Regularity and sampling measure hypotheses of Assumption 3.1 (`\label{as_1}`). -/
structure BianConvergenceAssumptions {d : ℕ} (U Γ : Set (EuclideanSpace ℝ (Fin d)))
    (μb μi : Measure (EuclideanSpace ℝ (Fin d))) (cb Cb ci Ci εb₀ εi₀ : ℝ) : Prop where
  /-- Boundary sampling distribution is a probability measure. -/
  prob_μb : IsProbabilityMeasure μb
  /-- Interior sampling distribution is a probability measure. -/
  prob_μi : IsProbabilityMeasure μi
  /-- Boundary sampling distribution is concentrated on `Γ`. -/
  μb_set : μb Γ = 1
  /-- Interior sampling distribution is concentrated on `U`. -/
  μi_set : μi U = 1
  /-- Positivity of lower boundary density constant. -/
  cb_pos : 0 < cb
  /-- Positivity of upper boundary density constant. -/
  Cb_pos : 0 < Cb
  /-- Positivity of lower interior density constant. -/
  ci_pos : 0 < ci
  /-- Positivity of upper interior density constant. -/
  Ci_pos : 0 < Ci
  /-- Hypercube partition and lower measure bound on `Γ` with exponent `d - 1`. -/
  cube_Γ : CubePartitionHypothesis Γ μb ((d : ℝ) - 1) cb εb₀
  /-- Hypercube partition and lower measure bound on `U` with exponent `d`. -/
  cube_U : CubePartitionHypothesis U μi (d : ℝ) ci εi₀
  /-- Upper closed-ball measure bound on `Γ` with exponent `d - 1`. -/
  ball_Γ : BallUpperBoundHypothesis Γ μb ((d : ℝ) - 1) Cb
  /-- Upper closed-ball measure bound on `U` with exponent `d`. -/
  ball_U : BallUpperBoundHypothesis U μi (d : ℝ) Ci

end Papers.arxiv_2501_08006
