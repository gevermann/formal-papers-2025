module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Nathaniel Morgan, Dmitri
   Kuzmin, Jacob Moore, "A structure-preserving Lagrangian discontinuous Galerkin method using
   flux and slope limiting", arXiv:2510.25395, https://arxiv.org/abs/2510.25395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_25395.Discretization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nodal Multidirectional Approximate Riemann Solver

Formalizes Section 4 (`\label{sec:rie}`, lines 244–321) of Joshua Vedral, Nathaniel Morgan,
Dmitri Kuzmin, and Jacob Moore, *A structure-preserving Lagrangian discontinuous Galerkin method
using flux and slope limiting* (`arXiv:2510.25395`, 2025):

- Acoustic impedance factor $\mu_{cps_f} = \varrho_{cps_f} c^+ |\hat{\mathbf{e}}_{cp} \cdot
  \mathbf{n}_{cps_f}|$ (`acousticImpedanceFactor`) and its non-negativity and positivity
  conditions.
- Multidirectional subface Riemann force
  $\mathbf{F}_{cps_f}^\ast = a_{cps_f}\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}} +
  \mu_{cps_f} a_{cps_f}(\mathbf{u}_p^\ast - \mathbf{u}_{l_{cp}})$ (`subfaceRiemannForce`,
  eq. `\label{eq:rieforce}`) and its specialization to isotropic stress
  $\boldsymbol{\sigma}_{l_{cp}} = -p_{l_{cp}}\mathbf{I}$.
- Corrected nodal Riemann velocity $\mathbf{u}_p^\ast$ (`nodalRiemannVelocity`), uniform-flow
  preservation, exact nodal momentum conservation (`nodalRiemannForce_sum_eq_zero`,
  eq. `\label{eq:momcons}`), exact nodal total-energy conservation
  (`nodalRiemannEnergy_sum_eq_zero`), and the semi-discrete entropy dissipation identity
  (`nodalRiemannDissipation_eq`, `nodalRiemannDissipation_nonneg`).

## Main declarations

- `Papers.arxiv_2510_25395.acousticImpedanceFactor`: directional acoustic impedance factor
  $\mu_{cps_f} = \varrho_{cps_f} c^+ |\hat{\mathbf{e}}_{cp} \cdot \mathbf{n}_{cps_f}|$.
- `Papers.arxiv_2510_25395.subfaceRiemannForce`: multidirectional subface Riemann force
  $\mathbf{F}_{cps_f}^\ast$.
- `Papers.arxiv_2510_25395.literalRiemannVelocity`: literal expression printed in
  eq. `\label{eq:rievel}`.
- `Papers.arxiv_2510_25395.literalRiemannVelocity_ne_uniform`: counterexample showing that the
  literal formula in eq. `\label{eq:rievel}` violates uniform-flow invariance.
- `Papers.arxiv_2510_25395.literalRiemannForce_sum_ne_zero`: counterexample showing that the
  literal formula in eq. `\label{eq:rievel}` violates nodal momentum conservation.
- `Papers.arxiv_2510_25395.nodalImpedanceWeight`: total nodal impedance weight
  $W_p = \sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \mu_{cps_f} a_{cps_f}$.
- `Papers.arxiv_2510_25395.nodalRiemannVelocity`: normalized nodal Riemann velocity
  $\mathbf{u}_p^\ast$.
- `Papers.arxiv_2510_25395.nodalRiemannForce_sum_eq_zero`: exact nodal momentum conservation
  $\sum_{\omega_c, s_f} \mathbf{F}_{cps_f}^\ast = 0$.
- `Papers.arxiv_2510_25395.nodalRiemannEnergy_sum_eq_zero`: exact nodal total-energy
  conservation $\sum_{\omega_c, s_f} \mathbf{F}_{cps_f}^\ast \cdot \mathbf{u}_p^\ast = 0$.
- `Papers.arxiv_2510_25395.nodalRiemannDissipation_eq`: quadratic semi-discrete dissipation
  identity for the multidirectional Riemann solver.

## Source correspondence

- `lanl_paper_new.tex`: Section 4 (`\label{sec:rie}`, lines 244–321).

## Formalization Notes

- Equation `\label{eq:rievel}` (`lanl_paper_new.tex:315`) writes the normalizing denominator
  $\mu_{cps_f} a_{cps_f}$ inside the double summation over $\omega_c \in \mathcal{C}(p)$ and
  $s_f \in \mathcal{SF}(c,p)$ rather than dividing the summed numerator by the total nodal
  impedance weight $\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)}
  \mu_{cps_f} a_{cps_f}$ outside the sum. Theorems `literalRiemannVelocity_ne_uniform` and
  `literalRiemannForce_sum_ne_zero` exhibit an explicit 1D two-subface vertex stencil
  ($\mu_k = 1$, $a_k = 1$, $u_k = 1$, $\sigma_k = 0$) where the literal formula gives
  $u_p^\ast = 2 \neq 1$ and net nodal force $2 \neq 0$, violating uniform-flow invariance and
  eq. `\label{eq:momcons}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_25395

section AcousticImpedanceAndForce

/-- Directional acoustic impedance factor
$\mu_{cps_f} = \varrho_{cps_f} c^+ |\hat{\mathbf{e}}_{cp} \cdot \mathbf{n}_{cps_f}|$
in $d$ spatial dimensions. -/
@[expose] def acousticImpedanceFactor {d : ℕ} (ρ cPlus : ℝ) (eHat n : Fin d → ℝ) : ℝ :=
  ρ * cPlus * |∑ k : Fin d, eHat k * n k|

@[simp]
theorem acousticImpedanceFactor_def {d : ℕ} (ρ cPlus : ℝ) (eHat n : Fin d → ℝ) :
    acousticImpedanceFactor ρ cPlus eHat n = ρ * cPlus * |∑ k : Fin d, eHat k * n k| :=
  rfl

/-- Non-negativity of the directional acoustic impedance factor whenever density $\varrho_{cps_f}$
and sound speed $c^+$ are non-negative. -/
theorem acousticImpedanceFactor_nonneg {d : ℕ} {ρ cPlus : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ cPlus)
    (eHat n : Fin d → ℝ) :
    0 ≤ acousticImpedanceFactor ρ cPlus eHat n := by
  rw [acousticImpedanceFactor_def]
  exact mul_nonneg (mul_nonneg hρ hc) (abs_nonneg _)

/-- Strict positivity of the directional acoustic impedance factor when $\varrho_{cps_f} > 0$,
$c^+ > 0$, and $\hat{\mathbf{e}}_{cp} \cdot \mathbf{n}_{cps_f} \neq 0$. -/
theorem acousticImpedanceFactor_pos {d : ℕ} {ρ cPlus : ℝ} (hρ : 0 < ρ) (hc : 0 < cPlus)
    {eHat n : Fin d → ℝ} (hdot : ∑ k : Fin d, eHat k * n k ≠ 0) :
    0 < acousticImpedanceFactor ρ cPlus eHat n := by
  rw [acousticImpedanceFactor_def]
  exact mul_pos (mul_pos hρ hc) (abs_pos.mpr hdot)

/-- Multidirectional subface Riemann force
$\mathbf{F}_{cps_f}^\ast = a_{cps_f}\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}} +
\mu_{cps_f} a_{cps_f}(\mathbf{u}_p^\ast - \mathbf{u}_{l_{cp}})$
acting on subface $s_f$ in element $\omega_c$ at node $p$. -/
@[expose] def subfaceRiemannForce {d : ℕ} (area μ : ℝ) (n : Fin d → ℝ)
    (σ : Matrix (Fin d) (Fin d) ℝ) (uStar uCorner : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ area * (∑ i : Fin d, n i * σ i j) + μ * area * (uStar j - uCorner j)

@[simp]
theorem subfaceRiemannForce_apply {d : ℕ} (area μ : ℝ) (n : Fin d → ℝ)
    (σ : Matrix (Fin d) (Fin d) ℝ) (uStar uCorner : Fin d → ℝ) (j : Fin d) :
    subfaceRiemannForce area μ n σ uStar uCorner j =
      area * (∑ i : Fin d, n i * σ i j) + μ * area * (uStar j - uCorner j) :=
  rfl

/-- For isotropic Cauchy stress $\boldsymbol{\sigma}_{l_{cp}} = -p_{l_{cp}}\mathbf{I}$, the
multidirectional subface Riemann force reduces to
$\mathbf{F}_{cps_f}^\ast = -a_{cps_f} p_{l_{cp}} \mathbf{n}_{cps_f} +
\mu_{cps_f} a_{cps_f}(\mathbf{u}_p^\ast - \mathbf{u}_{l_{cp}})$. -/
theorem subfaceRiemannForce_isotropicStress {d : ℕ} (area μ p : ℝ) (n : Fin d → ℝ)
    (uStar uCorner : Fin d → ℝ) (j : Fin d) :
    subfaceRiemannForce area μ n (isotropicStress d p) uStar uCorner j =
      -area * p * n j + μ * area * (uStar j - uCorner j) := by
  rw [subfaceRiemannForce_apply, normal_mul_isotropicStress]
  ring

end AcousticImpedanceAndForce

section LiteralRiemannVelocityErratum

/-- Literal right-hand side of the nodal Riemann velocity formula in `lanl_paper_new.tex`, where
$\mu_{cps_f} a_{cps_f}$ appears inside the double sum over $\omega_c \in \mathcal{C}(p)$ and
$s_f \in \mathcal{SF}(c,p)$ instead of dividing outside the sum. -/
@[expose] def literalRiemannVelocity {d : ℕ} {C SF : Type*}
    (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun j ↦ ∑ c ∈ cells, ∑ sf ∈ subfaces c,
    (μ c sf * area c sf * uCorner c sf j -
      area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) / (μ c sf * area c sf)

@[simp]
theorem literalRiemannVelocity_apply {d : ℕ} {C SF : Type*}
    (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    literalRiemannVelocity cells subfaces μ area n uCorner σ j =
      ∑ c ∈ cells, ∑ sf ∈ subfaces c,
        (μ c sf * area c sf * uCorner c sf j -
          area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) / (μ c sf * area c sf) :=
  rfl

/-- Counterexample on a 1D two-subface vertex stencil (`Fin 2`, $\mu_k = 1$, $a_k = 1$, $u_k = 1$,
$\sigma_k = 0$): the literal sum-over-quotients formula evaluates to $2 \neq 1$, violating
uniform-flow invariance. -/
theorem literalRiemannVelocity_ne_uniform :
    literalRiemannVelocity (Finset.univ : Finset (Fin 2))
      (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 1)))
      (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) (0 : Fin 1) ≠ 1 := by
  simp only [literalRiemannVelocity_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    mul_one, div_self one_ne_zero, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  norm_num

/-- On the same 1D two-subface vertex stencil, substituting `literalRiemannVelocity` into the
subface Riemann forces produces net nodal force $2 \neq 0$, violating nodal momentum
conservation. -/
theorem literalRiemannForce_sum_ne_zero :
    let uLit := literalRiemannVelocity (Finset.univ : Finset (Fin 2))
      (fun _ : Fin 2 ↦ (Finset.univ : Finset (Fin 1)))
      (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ 0)
    (∑ _c : Fin 2, ∑ _sf : Fin 1,
      subfaceRiemannForce 1 1 (fun _ ↦ 1) 0 uLit (fun _ ↦ 1) (0 : Fin 1)) ≠ 0 := by
  dsimp only
  simp only [subfaceRiemannForce_apply, literalRiemannVelocity_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero, mul_one, div_self one_ne_zero, Finset.sum_fin_eq_sum_range,
    Finset.sum_range_succ, zero_add]
  norm_num

end LiteralRiemannVelocityErratum

section NodalRiemannConservationAndDissipation

variable {d : ℕ} {C SF : Type*}

/-- Total nodal acoustic impedance weight
$W_p = \sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)} \mu_{cps_f} a_{cps_f}$
around node $p$. -/
@[expose] def nodalImpedanceWeight (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) : ℝ :=
  ∑ c ∈ cells, ∑ sf ∈ subfaces c, μ c sf * area c sf

@[simp]
theorem nodalImpedanceWeight_def (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) :
    nodalImpedanceWeight cells subfaces μ area =
      ∑ c ∈ cells, ∑ sf ∈ subfaces c, μ c sf * area c sf :=
  rfl

/-- Non-negativity of the total nodal impedance weight when every subface has $\mu_{cps_f} \ge 0$
and $a_{cps_f} \ge 0$. -/
theorem nodalImpedanceWeight_nonneg (cells : Finset C) (subfaces : C → Finset SF)
    {μ area : C → SF → ℝ}
    (hμ : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ μ c sf)
    (ha : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ area c sf) :
    0 ≤ nodalImpedanceWeight cells subfaces μ area := by
  rw [nodalImpedanceWeight_def]
  exact Finset.sum_nonneg fun c hc ↦ Finset.sum_nonneg fun sf hsf ↦
    mul_nonneg (hμ c hc sf hsf) (ha c hc sf hsf)

/-- Strict positivity of the total nodal impedance weight when all subface weights are
non-negative and at least one incident subface has $\mu_{c_0 p s_{f_0}} > 0$ and
$a_{c_0 p s_{f_0}} > 0$. -/
theorem nodalImpedanceWeight_pos (cells : Finset C) (subfaces : C → Finset SF)
    {μ area : C → SF → ℝ}
    (hμ : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ μ c sf)
    (ha : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ area c sf)
    {c₀ : C} (hc₀ : c₀ ∈ cells) {sf₀ : SF} (hsf₀ : sf₀ ∈ subfaces c₀)
    (hμ₀ : 0 < μ c₀ sf₀) (ha₀ : 0 < area c₀ sf₀) :
    0 < nodalImpedanceWeight cells subfaces μ area := by
  rw [nodalImpedanceWeight_def]
  refine Finset.sum_pos' (fun c hc ↦ Finset.sum_nonneg fun sf hsf ↦
    mul_nonneg (hμ c hc sf hsf) (ha c hc sf hsf)) ?_
  refine ⟨c₀, hc₀, Finset.sum_pos' (fun sf hsf ↦
    mul_nonneg (hμ c₀ hc₀ sf hsf) (ha c₀ hc₀ sf hsf)) ?_⟩
  exact ⟨sf₀, hsf₀, mul_pos hμ₀ ha₀⟩

/-- Corrected nodal Riemann velocity
$\mathbf{u}_p^\ast = W_p^{-1} \sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)}
(\mu_{cps_f} a_{cps_f}\mathbf{u}_{l_{cp}} -
a_{cps_f}\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}})$
determined by nodal momentum balance around vertex $p$. -/
@[expose] def nodalRiemannVelocity (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun j ↦ (∑ c ∈ cells, ∑ sf ∈ subfaces c,
    (μ c sf * area c sf * uCorner c sf j -
      area c sf * ∑ i : Fin d, n c sf i * σ c sf i j)) /
    nodalImpedanceWeight cells subfaces μ area

@[simp]
theorem nodalRiemannVelocity_apply (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    nodalRiemannVelocity cells subfaces μ area n uCorner σ j =
      (∑ c ∈ cells, ∑ sf ∈ subfaces c,
        (μ c sf * area c sf * uCorner c sf j -
          area c sf * ∑ i : Fin d, n c sf i * σ c sf i j)) /
        nodalImpedanceWeight cells subfaces μ area :=
  rfl

/-- Uniform-flow preservation in a stress-free medium: if every corner around node $p$ has velocity
$\mathbf{u}_{l_{cp}} = \mathbf{u}_0$ and $\boldsymbol{\sigma}_{l_{cp}} = 0$, and the total
nodal impedance weight is nonzero, then $\mathbf{u}_p^\ast = \mathbf{u}_0$. -/
theorem nodalRiemannVelocity_uniform_zeroStress (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n : C → SF → Fin d → ℝ) (u₀ : Fin d → ℝ)
    (hW : nodalImpedanceWeight cells subfaces μ area ≠ 0) :
    nodalRiemannVelocity cells subfaces μ area n (fun _ _ ↦ u₀) (fun _ _ ↦ 0) = u₀ := by
  funext j
  rw [nodalRiemannVelocity_apply]
  have hnum : (∑ c ∈ cells, ∑ sf ∈ subfaces c,
      (μ c sf * area c sf * u₀ j -
        area c sf * ∑ i : Fin d, n c sf i * (0 : Matrix (Fin d) (Fin d) ℝ) i j)) =
      nodalImpedanceWeight cells subfaces μ area * u₀ j := by
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
      ← Finset.sum_mul, nodalImpedanceWeight_def]
  rw [hnum, mul_div_cancel_left₀ _ hW]

/-- Uniform-flow preservation under constant isotropic pressure $p_0$: if every corner around node
$p$ has velocity $\mathbf{u}_0$ and stress $-p_0\mathbf{I}$, the incident subface area normals
sum to zero ($\sum_{\omega_c, s_f} a_{cps_f} \mathbf{n}_{cps_f} = 0$), and $W_p \neq 0$, then
$\mathbf{u}_p^\ast = \mathbf{u}_0$. -/
theorem nodalRiemannVelocity_uniform_isotropic (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n : C → SF → Fin d → ℝ) (u₀ : Fin d → ℝ) (p₀ : ℝ)
    (hclosed : ∀ j : Fin d, ∑ c ∈ cells, ∑ sf ∈ subfaces c, area c sf * n c sf j = 0)
    (hW : nodalImpedanceWeight cells subfaces μ area ≠ 0) :
    nodalRiemannVelocity cells subfaces μ area n (fun _ _ ↦ u₀)
      (fun _ _ ↦ isotropicStress d p₀) = u₀ := by
  funext j
  rw [nodalRiemannVelocity_apply]
  have hterm : ∀ c ∈ cells, ∀ sf ∈ subfaces c,
      μ c sf * area c sf * u₀ j -
        area c sf * ∑ i : Fin d, n c sf i * isotropicStress d p₀ i j =
      μ c sf * area c sf * u₀ j + p₀ * (area c sf * n c sf j) := by
    intro c _ sf _
    rw [normal_mul_isotropicStress]
    ring
  have hsum : (∑ c ∈ cells, ∑ sf ∈ subfaces c,
      (μ c sf * area c sf * u₀ j -
        area c sf * ∑ i : Fin d, n c sf i * isotropicStress d p₀ i j)) =
      nodalImpedanceWeight cells subfaces μ area * u₀ j := by
    calc
      (∑ c ∈ cells, ∑ sf ∈ subfaces c,
        (μ c sf * area c sf * u₀ j -
          area c sf * ∑ i : Fin d, n c sf i * isotropicStress d p₀ i j))
        = ∑ c ∈ cells, ∑ sf ∈ subfaces c,
            (μ c sf * area c sf * u₀ j + p₀ * (area c sf * n c sf j)) :=
          Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun sf hsf ↦ hterm c hc sf hsf
      _ = (∑ c ∈ cells, ∑ sf ∈ subfaces c, μ c sf * area c sf * u₀ j) +
            p₀ * (∑ c ∈ cells, ∑ sf ∈ subfaces c, area c sf * n c sf j) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = nodalImpedanceWeight cells subfaces μ area * u₀ j := by
          rw [hclosed j, mul_zero, add_zero]
          simp only [← Finset.sum_mul, nodalImpedanceWeight_def]
  rw [hsum, mul_div_cancel_left₀ _ hW]

/-- Exact nodal momentum conservation around node $p$: whenever the total nodal impedance weight
$W_p$ is nonzero and $\mathbf{u}_p^\ast$ is given by `nodalRiemannVelocity`, the multidirectional
subface Riemann forces sum to zero:
$\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)}
\mathbf{F}_{cps_f}^\ast = 0$. -/
theorem nodalRiemannForce_sum_eq_zero (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ)
    (hW : nodalImpedanceWeight cells subfaces μ area ≠ 0) :
    let uStar := nodalRiemannVelocity cells subfaces μ area n uCorner σ
    ∑ c ∈ cells, ∑ sf ∈ subfaces c,
      subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) = 0 := by
  intro uStar
  funext j
  simp only [Finset.sum_apply, Pi.zero_apply, subfaceRiemannForce_apply]
  have hdecomp : ∀ c ∈ cells, ∀ sf ∈ subfaces c,
      area c sf * (∑ i : Fin d, n c sf i * σ c sf i j) +
        μ c sf * area c sf * (uStar j - uCorner c sf j) =
      (μ c sf * area c sf) * uStar j -
        (μ c sf * area c sf * uCorner c sf j -
          area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) := by
    intro c _ sf _
    ring
  calc
    (∑ c ∈ cells, ∑ sf ∈ subfaces c,
      (area c sf * (∑ i : Fin d, n c sf i * σ c sf i j) +
        μ c sf * area c sf * (uStar j - uCorner c sf j)))
      = ∑ c ∈ cells, ∑ sf ∈ subfaces c,
          ((μ c sf * area c sf) * uStar j -
            (μ c sf * area c sf * uCorner c sf j -
              area c sf * ∑ i : Fin d, n c sf i * σ c sf i j)) :=
        Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun sf hsf ↦ hdecomp c hc sf hsf
    _ = nodalImpedanceWeight cells subfaces μ area * uStar j -
          ∑ c ∈ cells, ∑ sf ∈ subfaces c,
            (μ c sf * area c sf * uCorner c sf j -
              area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, nodalImpedanceWeight_def]
    _ = 0 := by
        have hmul : nodalImpedanceWeight cells subfaces μ area * uStar j =
            ∑ c ∈ cells, ∑ sf ∈ subfaces c,
              (μ c sf * area c sf * uCorner c sf j -
                area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) := by
          dsimp only [uStar]
          rw [nodalRiemannVelocity_apply, mul_div_cancel₀ _ hW]
        exact sub_eq_zero.mpr hmul

/-- Exact nodal total-energy conservation around node $p$: the total work rate
$\sum_{\omega_c \in \mathcal{C}(p)} \sum_{s_f \in \mathcal{SF}(c,p)}
\mathbf{F}_{cps_f}^\ast \cdot \mathbf{u}_p^\ast$ of the subface Riemann forces vanishes
identically whenever $W_p \neq 0$. -/
theorem nodalRiemannEnergy_sum_eq_zero (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ)
    (hW : nodalImpedanceWeight cells subfaces μ area ≠ 0) :
    let uStar := nodalRiemannVelocity cells subfaces μ area n uCorner σ
    ∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
      subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
        uStar j = 0 := by
  intro uStar
  have hmom := nodalRiemannForce_sum_eq_zero cells subfaces μ area n uCorner σ hW
  dsimp only at hmom
  calc
    (∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
      subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
        uStar j)
      = ∑ c ∈ cells, ∑ j : Fin d, ∑ sf ∈ subfaces c,
          subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
            uStar j := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ j : Fin d, (∑ c ∈ cells, ∑ sf ∈ subfaces c,
          subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j) *
          uStar j := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul]
    _ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmj := congrFun hmom j
        simp only [Finset.sum_apply, Pi.zero_apply] at hmj
        rw [hmj, zero_mul]

/-- Semi-discrete Riemann dissipation identity around node $p$: subtracting the corner traction
$a_{cps_f}\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}}$ from $\mathbf{F}_{cps_f}^\ast$ and
pairing with the velocity jump $\mathbf{u}_p^\ast - \mathbf{u}_{l_{cp}}$ yields the quadratic
form $\sum_{\omega_c, s_f} \mu_{cps_f} a_{cps_f} \|\mathbf{u}_p^\ast - \mathbf{u}_{l_{cp}}\|^2$. -/
theorem nodalRiemannDissipation_eq (cells : Finset C) (subfaces : C → Finset SF)
    (μ area : C → SF → ℝ) (n : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ)
    (uStar : Fin d → ℝ) (uCorner : C → SF → Fin d → ℝ) :
    (∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
      (subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j -
        area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) * (uStar j - uCorner c sf j)) =
      ∑ c ∈ cells, ∑ sf ∈ subfaces c,
        μ c sf * area c sf * ∑ j : Fin d, (uStar j - uCorner c sf j) ^ 2 := by
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun sf _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [subfaceRiemannForce_apply]
  ring

/-- Non-negativity of the semi-discrete Riemann dissipation whenever every subface has
$\mu_{cps_f} \ge 0$ and $a_{cps_f} \ge 0$. -/
theorem nodalRiemannDissipation_nonneg (cells : Finset C) (subfaces : C → Finset SF)
    {μ area : C → SF → ℝ}
    (hμ : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ μ c sf)
    (ha : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ area c sf)
    (uStar : Fin d → ℝ) (uCorner : C → SF → Fin d → ℝ) :
    0 ≤ ∑ c ∈ cells, ∑ sf ∈ subfaces c,
      μ c sf * area c sf * ∑ j : Fin d, (uStar j - uCorner c sf j) ^ 2 := by
  refine Finset.sum_nonneg fun c hc ↦ Finset.sum_nonneg fun sf hsf ↦ ?_
  exact mul_nonneg (mul_nonneg (hμ c hc sf hsf) (ha c hc sf hsf))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Non-negative dissipative gap in the subcell internal-energy work rate: combining exact nodal
total-energy conservation with the Riemann dissipation identity shows that
$\sum_{\omega_c, s_f} (-\mathbf{F}_{cps_f}^\ast \cdot \mathbf{u}_{l_{cp}} -
a_{cps_f}(\mathbf{n}_{cps_f}\boldsymbol{\sigma}_{l_{cp}}) \cdot (\mathbf{u}_p^\ast -
\mathbf{u}_{l_{cp}})) \ge 0$ whenever $\mu_{cps_f} \ge 0$, $a_{cps_f} \ge 0$, and
$W_p \neq 0$. -/
theorem nodalInternalEnergyDissipation_nonneg (cells : Finset C) (subfaces : C → Finset SF)
    {μ area : C → SF → ℝ}
    (hμ : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ μ c sf)
    (ha : ∀ c ∈ cells, ∀ sf ∈ subfaces c, 0 ≤ area c sf)
    (n uCorner : C → SF → Fin d → ℝ)
    (σ : C → SF → Matrix (Fin d) (Fin d) ℝ)
    (hW : nodalImpedanceWeight cells subfaces μ area ≠ 0) :
    let uStar := nodalRiemannVelocity cells subfaces μ area n uCorner σ
    0 ≤ ∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
      (-subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
          uCorner c sf j -
        (area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) * (uStar j - uCorner c sf j)) := by
  intro uStar
  have henergy := nodalRiemannEnergy_sum_eq_zero cells subfaces μ area n uCorner σ hW
  have hdiss := nodalRiemannDissipation_eq cells subfaces μ area n σ uStar uCorner
  have hnonneg := nodalRiemannDissipation_nonneg cells subfaces hμ ha uStar uCorner
  dsimp only at henergy
  have hrewrite : (∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
      (-subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
          uCorner c sf j -
        (area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) * (uStar j - uCorner c sf j))) =
      (∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
        (subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j -
          area c sf * ∑ i : Fin d, n c sf i * σ c sf i j) * (uStar j - uCorner c sf j)) -
      (∑ c ∈ cells, ∑ sf ∈ subfaces c, ∑ j : Fin d,
        subfaceRiemannForce (area c sf) (μ c sf) (n c sf) (σ c sf) uStar (uCorner c sf) j *
          uStar j) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun sf _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrewrite, henergy, sub_zero, hdiss]
  exact hnonneg

end NodalRiemannConservationAndDissipation

end Papers.arxiv_2510_25395
