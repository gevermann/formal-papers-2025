module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcílio Ferreira dos Santos, Cleiton de
   Lima Ricardo, Andreza dos Santos Rodrigues de Melo, "Correlation-Weighted Communicability
   Curvature as a Structural Driver of Dengue Spread: A Bayesian Spatial Analysis of Recife
   (2015-2024)", arXiv:2512.00315 (v3), https://arxiv.org/abs/2512.00315, DOI:
   https://doi.org/10.1016/j.chaos.2026.118089. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.Communicability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Graph Communicability and Linear Diffusion Approximation

Formalization of Section 3.1 (Communicability and Multiscale Accessibility; Diffusive
Interpretation and Monotonicity) of dos Santos, Ricardo, and de Melo (`arXiv:2512.00315v3`).

## Main declarations

- `Papers.arxiv_2512_00315.communicability`: entrywise communicability
  $C_{ij}(\beta) = (e^{\beta A})_{ij}$ on a finite simple graph.
- `Papers.arxiv_2512_00315.exp_smul_adjMatrix_eq_tsum`,
  `Papers.arxiv_2512_00315.communicability_eq_tsum`, and
  `Papers.arxiv_2512_00315.communicability_eq_tsum_card_walk`: matrix exponential power
  series $e^{\beta A} = \sum_{k=0}^\infty \frac{\beta^k}{k!} A^k$ and entrywise walk-counting
  expansions $C_{ij}(\beta) = \sum_{k=0}^\infty \frac{\beta^k}{k!} (A^k)_{ij}$.
- `Papers.arxiv_2512_00315.summable_communicability_term`,
  `Papers.arxiv_2512_00315.summable_abs_communicability_term`, and
  `Papers.arxiv_2512_00315.tendsto_pow_div_factorial`: absolute convergence of the series and
  asymptotic weight decay $\beta^k / k! \to 0$.
- `Papers.arxiv_2512_00315.communicability_mono_beta` and
  `Papers.arxiv_2512_00315.communicability_mono_graph`: monotonicity of $C_{ij}(\beta)$ in
  $\beta \ge 0$ (Section 3.1, Lemma 1 `\label{lem:monotonicity}`) and in the subgraph order
  $G_1 \le G_2$.
- `Papers.arxiv_2512_00315.diffusionPropagator`: state vector $X(t) = e^{\beta t A} e_i$ of
  the linear diffusion process $\frac{dX}{dt} = \beta A X$, $X(0) = e_i$.
- `Papers.arxiv_2512_00315.hasDerivAt_diffusionPropagator` and
  `Papers.arxiv_2512_00315.eq_diffusionPropagator_of_hasDerivAt`: existence, uniqueness, and
  entrywise identification $(X(t))_j = C_{ij}(\beta t)$ (Section 3.1, Theorem 1
  `\label{thm:linear-diffusion}`).

## Source correspondence

- `arXiv:2512.00315v3` (`main.tex`, Section 3.1, lines 439–508): definition of $C_{ij}(\beta)$,
  walk-count expansion, absolute convergence and weight decay, Lemma 1 (`\label{lem:monotonicity}`,
  Monotonicity in the Diffusion Parameter, lines 466–481), and Theorem 1
  (`\label{thm:linear-diffusion}`, Communicability as Linear Diffusion, lines 487–504).

## Formalization notes

- Lemma 1 (`\label{lem:monotonicity}`, `main.tex:466-481`) is stated for $0 < \beta_1 < \beta_2$;
  `communicability_mono_beta` establishes the sharper monotonicity on $0 \le \beta_1 \le \beta_2$
  (which includes $\beta_1 = 0$ and $\beta_1 = \beta_2$).
-/

public section

namespace Papers.arxiv_2512_00315

open scoped Matrix

section Communicability

/-- Asymptotic decay $\lim_{k \to \infty} \frac{\beta^k}{k!} = 0$ of the path-length weights in the
communicability series (Section 3.1, `main.tex:457-461`). -/
theorem tendsto_pow_div_factorial (β : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ β ^ k / (Nat.factorial k : ℝ)) Filter.atTop (nhds 0) :=
  (Real.summable_pow_div_factorial β).tendsto_atTop_zero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise graph communicability $C_{ij}(\beta) = (e^{\beta A})_{ij}$ of a finite simple graph
`G` with real adjacency matrix $A = G.\mathrm{adjMatrix}\ \mathbb{R}$ at inverse-temperature scale
$\beta \in \mathbb{R}$ (Section 3.1, Eq. (1), `main.tex:443-445`). -/
noncomputable abbrev communicability (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (i j : V) : ℝ :=
  G.communicability β i j

/-- Definitional unfolding of `communicability`. -/
theorem communicability_apply (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (i j : V) :
    communicability G β i j = NormedSpace.exp (β • G.adjMatrix ℝ) i j :=
  G.communicability_apply β i j

/-- Matrix exponential power series $e^{\beta A} = \sum_{k=0}^\infty \frac{\beta^k}{k!} A^k$
for the scaled adjacency matrix of `G` (Section 3.1, Eq. (2), `main.tex:447-449`). -/
theorem exp_smul_adjMatrix_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    NormedSpace.exp (β • G.adjMatrix ℝ) =
      ∑' k : ℕ, (β ^ k / (Nat.factorial k : ℝ)) • G.adjMatrix ℝ ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul, inv_mul_eq_div]

/-- Series representation $C_{ij}(\beta) = \sum_{k=0}^\infty \frac{\beta^k}{k!} (A^k)_{ij}$ of
graph communicability (Section 3.1, `main.tex:475-478`). -/
theorem communicability_eq_tsum (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (i j : V) :
    communicability G β i j =
      ∑' k : ℕ, (β ^ k / (Nat.factorial k : ℝ)) * (G.adjMatrix ℝ ^ k) i j :=
  G.communicability_eq_tsum β i j

/-- Combinatorial walk-counting expansion
$C_{ij}(\beta) = \sum_{k=0}^\infty \frac{\beta^k}{k!} |\{p \in \mathrm{Walk}(i, j) :
\mathrm{length}(p) = k\}|$ (Section 3.1, `main.tex:451-455`). -/
theorem communicability_eq_tsum_card_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (i j : V) :
    communicability G β i j =
      ∑' k : ℕ, (β ^ k / (Nat.factorial k : ℝ)) *
        (Fintype.card { p : G.Walk i j | p.length = k } : ℝ) :=
  G.communicability_eq_tsum_card_walk β i j

/-- Summability of the entrywise power series for `communicability`. -/
theorem summable_communicability_term (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (i j : V) :
    Summable (fun k : ℕ ↦ (β ^ k / (Nat.factorial k : ℝ)) * (G.adjMatrix ℝ ^ k) i j) :=
  G.summable_communicability_term β i j

/-- Absolute convergence of the entrywise communicability series (Section 3.1, `main.tex:457-461`).
-/
theorem summable_abs_communicability_term (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (i j : V) :
    Summable (fun k : ℕ ↦ |(β ^ k / (Nat.factorial k : ℝ)) * (G.adjMatrix ℝ ^ k) i j|) :=
  G.summable_abs_communicability_term β i j

/-- At $\beta = 0$, communicability reduces to the Kronecker delta $\delta_{ij}$. -/
theorem communicability_zero (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    communicability G 0 i j = if i = j then 1 else 0 :=
  G.communicability_zero i j

/-- For $\beta \ge 0$, every communicability entry $C_{ij}(\beta)$ is nonnegative. -/
theorem communicability_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β)
    (i j : V) :
    0 ≤ communicability G β i j :=
  G.communicability_nonneg hβ i j

/-- For $\beta \ge 0$, every diagonal communicability entry satisfies $C_{ii}(\beta) \ge 1$. -/
theorem one_le_communicability_diag (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β)
    (i : V) :
    1 ≤ communicability G β i i :=
  G.one_le_communicability_diag hβ i

/-- Communicability is symmetric: $C_{ij}(\beta) = C_{ji}(\beta)$ for any undirected simple
graph `G`. -/
theorem communicability_symm (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (i j : V) :
    communicability G β i j = communicability G β j i :=
  G.communicability_symm β i j

/-- **Lemma 1 (Monotonicity in the Diffusion Parameter, Section 3.1,
`main.tex:466-481`).**
For any simple graph `G`, vertices $i, j \in V$, and diffusion parameters
$0 \le \beta_1 \le \beta_2$ (in particular $0 < \beta_1 < \beta_2$), we have
$C_{ij}(\beta_1) \le C_{ij}(\beta_2)$. -/
theorem communicability_mono_beta (G : SimpleGraph V) [DecidableRel G.Adj]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (i j : V) :
    communicability G β₁ i j ≤ communicability G β₂ i j :=
  G.communicability_mono_beta hβ₁ hβ i j

/-- Adding edges to a simple graph monotonically increases communicability for every $\beta \ge 0$:
if $G_1 \le G_2$, then $C_{ij}(G_1, \beta) \le C_{ij}(G_2, \beta)$. -/
theorem communicability_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β) (i j : V) :
    communicability G₁ β i j ≤ communicability G₂ β i j :=
  G₁.communicability_mono_graph h hβ i j

end Communicability

section Diffusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State vector $X(t) = e^{\beta t A} e_i$ of the linearized diffusion process
$\frac{dX}{dt} = \beta A X$ initialized at the unit impulse $X(0) = e_i$ on vertex $i$. -/
@[expose] noncomputable def diffusionPropagator (G : SimpleGraph V) [DecidableRel G.Adj]
    (β t : ℝ) (i : V) : V → ℝ :=
  NormedSpace.exp (t • (β • G.adjMatrix ℝ)) *ᵥ Pi.single i 1

/-- Explicit form $X(t) = e^{(\beta t) A} e_i$ of `diffusionPropagator`
(Theorem 1, `main.tex:494-496`). -/
theorem diffusionPropagator_eq_exp_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (β t : ℝ) (i : V) :
    diffusionPropagator G β t i =
      NormedSpace.exp ((β * t) • G.adjMatrix ℝ) *ᵥ Pi.single i 1 := by
  rw [diffusionPropagator, smul_smul, mul_comm t β]

/-- At time $t = 0$, the diffusion state equals the initial impulse $X(0) = e_i$. -/
@[simp]
theorem diffusionPropagator_zero (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (i : V) :
    diffusionPropagator G β 0 i = Pi.single i 1 := by
  rw [diffusionPropagator, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- **Theorem 1, entrywise identification (Section 3.1,
`main.tex:487-499`).**
The $j$-th coordinate of the diffusion propagator $X(t) = e^{\beta t A} e_i$ equals the
communicability $C_{ij}(\beta t)$. -/
theorem diffusionPropagator_apply (G : SimpleGraph V) [DecidableRel G.Adj] (β t : ℝ) (i j : V) :
    diffusionPropagator G β t i j = communicability G (β * t) i j := by
  rw [diffusionPropagator, Matrix.mulVec_single_one, Matrix.col_apply, smul_smul, mul_comm t β,
    ← communicability_apply, communicability_symm]

section OperatorNorm

open scoped Matrix.Norms.Operator

private noncomputable def entryCLM (i j : V) : Matrix V V ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ V → ℝ) i)

omit [Fintype V] [DecidableEq V] in
private lemma entryCLM_apply (i j : V) (M : Matrix V V ℝ) :
    entryCLM i j M = M i j :=
  rfl

/-- **Theorem 1, differential equation (Communicability as Linear Diffusion, Section 3.1,
`main.tex:487-504`).**
The trajectory $X(t) = e^{\beta t A} e_i$ solves $\frac{dX(t)}{dt} = \beta A X(t)$ with initial
condition $X(0) = e_i$. -/
theorem hasDerivAt_diffusionPropagator (G : SimpleGraph V) [DecidableRel G.Adj]
    (β t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ diffusionPropagator G β s i)
      ((β • G.adjMatrix ℝ) *ᵥ diffusionPropagator G β t i) t := by
  rw [hasDerivAt_pi]
  intro j
  have hexp := hasDerivAt_exp_smul_const' (β • G.adjMatrix ℝ) t
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ k : V, NormedSpace.exp (s • (β • G.adjMatrix ℝ)) j k *
        Pi.single (M := fun _ : V ↦ ℝ) i (1 : ℝ) k)
      (∑ k : V, ((β • G.adjMatrix ℝ) * NormedSpace.exp (t • (β • G.adjMatrix ℝ))) j k *
        Pi.single (M := fun _ : V ↦ ℝ) i (1 : ℝ) k) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hjk := (entryCLM j k).hasFDerivAt.comp_hasDerivAt t hexp
    dsimp only [Function.comp_def, entryCLM_apply] at hjk
    exact hjk.mul_const (Pi.single (M := fun _ : V ↦ ℝ) i (1 : ℝ) k)
  have hderiv_eq :
      (∑ k : V, ((β • G.adjMatrix ℝ) * NormedSpace.exp (t • (β • G.adjMatrix ℝ))) j k *
        Pi.single (M := fun _ : V ↦ ℝ) i (1 : ℝ) k) =
      ((β • G.adjMatrix ℝ) *ᵥ diffusionPropagator G β t i) j := by
    simp only [diffusionPropagator, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hderiv_eq] at hsum
  exact hsum

/-- Uniqueness of solutions to the linear diffusion ODE $\frac{dY}{dt} = \beta A Y$,
$Y(0) = e_i$: any differentiable trajectory satisfying the ODE and initial condition equals
$X(t) = e^{\beta t A} e_i$, and hence satisfies $Y(t)_j = C_{ij}(\beta t)$. -/
theorem eq_diffusionPropagator_of_hasDerivAt (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} {i : V} {Y : ℝ → V → ℝ}
    (hY0 : Y 0 = Pi.single i 1)
    (hYderiv : ∀ t : ℝ, HasDerivAt Y ((β • G.adjMatrix ℝ) *ᵥ Y t) t) (t : ℝ) :
    Y t = diffusionPropagator G β t i := by
  let B : Matrix V V ℝ := β • G.adjMatrix ℝ
  let Z : ℝ → V → ℝ := fun s ↦ NormedSpace.exp ((-s) • B) *ᵥ Y s
  have hZderiv : ∀ s : ℝ, HasDerivAt Z 0 s := by
    intro s
    rw [hasDerivAt_pi]
    intro j
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) s := (hasDerivAt_id s).neg
    have hsmul : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
        (NormedSpace.exp ((-s) • B) * B) (-s) := hasDerivAt_exp_smul_const B (-s)
    have h1 := hsmul.scomp s hneg
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ k : V, NormedSpace.exp ((-u) • B) j k * Y u k)
        (∑ k : V, (((-1 : ℝ) • (NormedSpace.exp ((-s) • B) * B)) j k * Y s k +
          NormedSpace.exp ((-s) • B) j k * (B *ᵥ Y s) k)) s := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hjk : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • B) j k)
          (((-1 : ℝ) • (NormedSpace.exp ((-s) • B) * B)) j k) s := by
        have hcomp := (entryCLM j k).hasFDerivAt.comp_hasDerivAt s h1
        dsimp only [Function.comp_def, entryCLM_apply, neg_smul, smul_neg,
          smul_comm (-1 : ℝ)] at hcomp ⊢
        exact hcomp
      have hyk : HasDerivAt (fun u : ℝ ↦ Y u k) ((B *ᵥ Y s) k) s :=
        (hasDerivAt_pi.mp (hYderiv s)) k
      exact hjk.mul hyk
    have hzero : (∑ k : V, (((-1 : ℝ) • (NormedSpace.exp ((-s) • B) * B)) j k * Y s k +
        NormedSpace.exp ((-s) • B) j k * (B *ᵥ Y s) k)) = 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      have hassoc :
          (∑ x : V, ∑ x_1 : V, NormedSpace.exp ((-s) • B) j x * (B x x_1 * Y s x_1)) =
          ∑ x : V, ∑ x_1 : V, NormedSpace.exp ((-s) • B) j x * B x x_1 * Y s x_1 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
        ring
      rw [hassoc, neg_add_cancel]
    rw [hzero] at hsum
    exact hsum
  have hZconst : Z t = Z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hZderiv s).differentiableAt)
      (fun s ↦ (hZderiv s).deriv) t 0
  have hZ0 : Z 0 = Pi.single i 1 := by
    simp only [Z, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hY0]
  calc
    Y t = (NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B)) *ᵥ Y t := by
      rw [← Matrix.exp_add_of_commute (t • B) ((-t) • B)
        (((Commute.refl B).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • B) *ᵥ Z t := by
      rw [Matrix.mulVec_mulVec]
    _ = diffusionPropagator G β t i := by
      rw [hZconst, hZ0, diffusionPropagator]

end OperatorNorm

end Diffusion

end Papers.arxiv_2512_00315
