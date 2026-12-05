module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Two-Species Particle System Setup, RKHS Carriers, and Coercivity

This module formalizes Section 2 and the function-space definitions of
Section 4.1 of Jinchao Feng, Charles Kulick, and Sui Tang,
*Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian Processes:
Convergence Theory and Applications* (`arXiv:2511.02053v1`).

## Main declarations

* `Papers.arxiv_2511_02053.SpeciesPair`, `Papers.arxiv_2511_02053.AgentIdx`,
  `Papers.arxiv_2511_02053.StateVec`: species-pair index `(p, q) ∈ Fin 2 × Fin 2`, disjoint union
  agent index `Fin N₁ ⊕ Fin N₂`, and configuration space
  `(Fin N₁ ⊕ Fin N₂) → EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2511_02053.dispVec`, `Papers.arxiv_2511_02053.pairDist`,
  `Papers.arxiv_2511_02053.interactionForce`, `Papers.arxiv_2511_02053.speciesComponentForce`:
  pairwise displacement $\mathbf{r}_{ii'} = \mathbf{x}_{i'} - \mathbf{x}_i$, distance
  $r_{ii'} = \|\mathbf{r}_{ii'}\|$, and the two-species interaction force operator
  $\mathcal{F}_{\boldsymbol{\phi}}$ (`\eqref{e:firstordersystem1}`–`\eqref{e:firstordersystem2}`,
  `\eqref{firstorder}`).
* `Papers.arxiv_2511_02053.ProdRKHS`, `Papers.arxiv_2511_02053.rkhsKer`,
  `Papers.arxiv_2511_02053.rkhsKernel`, `Papers.arxiv_2511_02053.HasBoundedKernel`,
  `Papers.arxiv_2511_02053.abs_apply_le_kappa_mul_norm`: product reproducing kernel Hilbert space
  $\prod_{p,q} \mathcal{H}_{K^{pq}}$ built on `Mathlib`'s `RKHS` class, together with the pointwise
  supremum bound.
* `Papers.arxiv_2511_02053.trajStateMeasure`, `Papers.arxiv_2511_02053.stateL2Inner`,
  `Papers.arxiv_2511_02053.pairDistMeasure`, `Papers.arxiv_2511_02053.weightedPairDistMeasure`,
  `Papers.arxiv_2511_02053.SatisfiesCoercivity`: trajectory state distribution $\rho_{\mathbf{X}}$
  (`\eqref{rhox}`), pairwise-distance probability measures $\rho_T^{pq,L}$
  (`\eqref{rho_def_equation}`), $r^2$-weighted measures $\tilde\rho_T^{pq,L}$
  (`\eqref{eq:tilderhoe}`), and the coercivity condition.

## Source correspondence

* Section 2, eqs. `\eqref{e:firstordersystem1}`,
  `\eqref{e:firstordersystem2}`, `\eqref{eq:firstOrder_compact}`: `interactionForce`,
  `interactionForce_inl`, `interactionForce_inr`.
* Section 4.1, eqs. `\eqref{rhox}`, `\eqref{rho_def_equation}`,
  `\eqref{eq:tilderhoe}`, Assumption 1, Lemma 1, and
  Definition 2: `trajStateMeasure`, `pairDistMeasure`,
  `weightedPairDistMeasure`, `HasBoundedKernel`, `abs_apply_le_kappa_mul_norm`,
  `SatisfiesCoercivity`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2511_02053

/-! ### Two-species agent indexing and particle state space -/

/-- Index of an ordered species pair `(p, q)` with `0` denoting species 1 and `1` denoting
species 2. -/
abbrev SpeciesPair : Type := Fin 2 × Fin 2

/-- Agent index type for a two-species system with `N₁` agents of species 1 (`Sum.inl`) and
`N₂` agents of species 2 (`Sum.inr`). -/
abbrev AgentIdx (N₁ N₂ : ℕ) : Type := Fin N₁ ⊕ Fin N₂

/-- Total number of agents `N = N₁ + N₂`. -/
def totalAgents (N₁ N₂ : ℕ) : ℕ := N₁ + N₂

/-- Unfolding equation for `totalAgents`. -/
theorem totalAgents_def (N₁ N₂ : ℕ) : totalAgents N₁ N₂ = N₁ + N₂ := by
  unfold totalAgents; rfl

/-- Cardinality of `AgentIdx N₁ N₂` equals `totalAgents N₁ N₂`. -/
theorem card_agentIdx (N₁ N₂ : ℕ) :
    Fintype.card (AgentIdx N₁ N₂) = totalAgents N₁ N₂ := by
  simp [AgentIdx, totalAgents]

/-- Species tag (`0` for species 1, `1` for species 2) of an agent `i : AgentIdx N₁ N₂`. -/
def agentSpecies {N₁ N₂ : ℕ} : AgentIdx N₁ N₂ → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Species tag of a species-1 agent is `0`. -/
@[simp, grind =]
theorem agentSpecies_inl {N₁ N₂ : ℕ} (i : Fin N₁) :
    agentSpecies (N₂ := N₂) (Sum.inl i) = 0 := by
  simp [agentSpecies]

/-- Species tag of a species-2 agent is `1`. -/
@[simp, grind =]
theorem agentSpecies_inr {N₁ N₂ : ℕ} (i : Fin N₂) :
    agentSpecies (N₁ := N₁) (Sum.inr i) = 1 := by
  simp [agentSpecies]

/-- Joint position configuration $\mathbf{X} = (\mathbf{x}_1, \dots, \mathbf{x}_N)$ in
$(\mathbb{R}^d)^N$. -/
abbrev StateVec (d N₁ N₂ : ℕ) : Type := AgentIdx N₁ N₂ → EuclideanSpace ℝ (Fin d)

/-- Pairwise displacement vector $\mathbf{r}_{ii'}(\mathbf{X}) = \mathbf{x}_{i'} - \mathbf{x}_i$. -/
def dispVec {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    EuclideanSpace ℝ (Fin d) :=
  X i' - X i

/-- Unfolding equation for `dispVec`. -/
theorem dispVec_def {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    dispVec X i i' = X i' - X i := by
  unfold dispVec; rfl

/-- Continuity of `dispVec` in the configuration `X`. -/
@[fun_prop]
theorem continuous_dispVec {d N₁ N₂ : ℕ} (i i' : AgentIdx N₁ N₂) :
    Continuous (fun X : StateVec d N₁ N₂ ↦ dispVec X i i') := by
  unfold dispVec
  fun_prop

/-- Measurability of `dispVec` in the configuration `X`. -/
@[fun_prop]
theorem measurable_dispVec {d N₁ N₂ : ℕ} (i i' : AgentIdx N₁ N₂) :
    Measurable (fun X : StateVec d N₁ N₂ ↦ dispVec X i i') :=
  (continuous_dispVec i i').measurable

/-- Self-displacement vanishes: $\mathbf{r}_{ii}(\mathbf{X}) = 0$. -/
@[simp, grind =]
theorem dispVec_self {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
    dispVec X i i = 0 := by
  rw [dispVec_def, sub_self]

/-- Antisymmetry of displacement: $\mathbf{r}_{i'i}(\mathbf{X}) = -\mathbf{r}_{ii'}(\mathbf{X})$. -/
theorem dispVec_swap {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    dispVec X i' i = -dispVec X i i' := by
  rw [dispVec_def, dispVec_def, neg_sub]

/-- Pairwise Euclidean distance $r_{ii'}(\mathbf{X}) = \|\mathbf{x}_{i'} - \mathbf{x}_i\|$. -/
noncomputable def pairDist {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) : ℝ :=
  ‖dispVec X i i'‖

/-- Unfolding equation for `pairDist`. -/
theorem pairDist_def {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    pairDist X i i' = ‖dispVec X i i'‖ := by
  unfold pairDist; rfl

/-- Continuity of `pairDist` in the configuration `X`. -/
@[fun_prop]
theorem continuous_pairDist {d N₁ N₂ : ℕ} (i i' : AgentIdx N₁ N₂) :
    Continuous (fun X : StateVec d N₁ N₂ ↦ pairDist X i i') := by
  unfold pairDist
  fun_prop

/-- Measurability of `pairDist` in the configuration `X`. -/
@[fun_prop]
theorem measurable_pairDist {d N₁ N₂ : ℕ} (i i' : AgentIdx N₁ N₂) :
    Measurable (fun X : StateVec d N₁ N₂ ↦ pairDist X i i') :=
  (continuous_pairDist i i').measurable

/-- Nonnegativity of pairwise distance. -/
theorem pairDist_nonneg {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    0 ≤ pairDist X i i' := by
  rw [pairDist_def]
  exact norm_nonneg _

/-- Self-distance vanishes: $r_{ii}(\mathbf{X}) = 0$. -/
@[simp, grind =]
theorem pairDist_self {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
    pairDist X i i = 0 := by simp [pairDist]

/-- Symmetry of pairwise distance: $r_{i'i}(\mathbf{X}) = r_{ii'}(\mathbf{X})$. -/
theorem pairDist_symm {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) (i i' : AgentIdx N₁ N₂) :
    pairDist X i' i = pairDist X i i' := by
  rw [pairDist_def, dispVec_swap, norm_neg, ← pairDist_def]

/-! ### Two-species interaction force operator -/

/-- Two-species interaction force field $\mathcal{F}_{\boldsymbol{\phi}}(\mathbf{X})$ defined in
`\eqref{e:firstordersystem1}`–`\eqref{e:firstordersystem2}`. -/
noncomputable def interactionForce {d N₁ N₂ : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) : StateVec d N₁ N₂ :=
  fun i ↦ ((totalAgents N₁ N₂ : ℝ)⁻¹) •
    ∑ i' : AgentIdx N₁ N₂, φ (agentSpecies i, agentSpecies i') (pairDist X i i') • dispVec X i i'

/-- Unfolding equation for `interactionForce`. -/
theorem interactionForce_def {d N₁ N₂ : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) :
    interactionForce φ X =
      fun i ↦ ((totalAgents N₁ N₂ : ℝ)⁻¹) •
        ∑ i' : AgentIdx N₁ N₂,
          φ (agentSpecies i, agentSpecies i') (pairDist X i i') • dispVec X i i' := by
  unfold interactionForce; rfl

/-- Pointwise evaluation of `interactionForce` at agent `i`. -/
theorem interactionForce_apply {d N₁ N₂ : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
    interactionForce φ X i =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) •
        ∑ i' : AgentIdx N₁ N₂,
          φ (agentSpecies i, agentSpecies i') (pairDist X i i') • dispVec X i i' := by
  unfold interactionForce; rfl

/-- Species-1 component of `interactionForce` (`\eqref{e:firstordersystem1}`). -/
theorem interactionForce_inl {d N₁ N₂ : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) (i : Fin N₁) :
    interactionForce φ X (Sum.inl i) =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) •
        (∑ i' : Fin N₁, φ (0, 0) (pairDist X (Sum.inl i) (Sum.inl i')) •
            dispVec X (Sum.inl i) (Sum.inl i') +
          ∑ i' : Fin N₂, φ (0, 1) (pairDist X (Sum.inl i) (Sum.inr i')) •
            dispVec X (Sum.inl i) (Sum.inr i')) := by
  simp [interactionForce, Fintype.sum_sum_type]

/-- Species-2 component of `interactionForce` (`\eqref{e:firstordersystem2}`). -/
theorem interactionForce_inr {d N₁ N₂ : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) (i : Fin N₂) :
    interactionForce φ X (Sum.inr i) =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) •
        (∑ i' : Fin N₁, φ (1, 0) (pairDist X (Sum.inr i) (Sum.inl i')) •
            dispVec X (Sum.inr i) (Sum.inl i') +
          ∑ i' : Fin N₂, φ (1, 1) (pairDist X (Sum.inr i) (Sum.inr i')) •
            dispVec X (Sum.inr i) (Sum.inr i')) := by
  simp [interactionForce, Fintype.sum_sum_type]

/-- Zero kernel yields zero interaction force. -/
@[simp, grind =]
theorem interactionForce_zero {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) :
    interactionForce (0 : SpeciesPair → ℝ → ℝ) X = 0 := by
  ext i; simp [interactionForce]

/-- Additivity of `interactionForce` in the kernel tuple. -/
theorem interactionForce_add {d N₁ N₂ : ℕ} (φ ψ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) :
    interactionForce (φ + ψ) X = interactionForce φ X + interactionForce ψ X := by
  ext i
  simp only [interactionForce, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-- Subtraction of kernel tuples in `interactionForce`. -/
theorem interactionForce_sub {d N₁ N₂ : ℕ} (φ ψ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) :
    interactionForce (φ - ψ) X = interactionForce φ X - interactionForce ψ X := by
  ext i
  simp only [interactionForce, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]

/-- Homogeneity of `interactionForce` under scalar multiplication of the kernel tuple. -/
theorem interactionForce_smul {d N₁ N₂ : ℕ} (c : ℝ) (φ : SpeciesPair → ℝ → ℝ)
    (X : StateVec d N₁ N₂) :
    interactionForce (c • φ) X = c • interactionForce φ X := by
  ext i
  simp only [interactionForce, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    smul_comm ((totalAgents N₁ N₂ : ℝ)⁻¹) c]

/-- Single-species-pair interaction force $\mathcal{F}_{\psi^{pq}}(\mathbf{X})$ appearing in the
block decomposition `\eqref{firstorder}`. -/
noncomputable def speciesComponentForce {d N₁ N₂ : ℕ} (pq : SpeciesPair) (ψ : ℝ → ℝ)
    (X : StateVec d N₁ N₂) : StateVec d N₁ N₂ :=
  fun i ↦ if agentSpecies i = pq.1 then
    ((totalAgents N₁ N₂ : ℝ)⁻¹) •
      ∑ i' : AgentIdx N₁ N₂,
        (if agentSpecies i' = pq.2 then ψ (pairDist X i i') • dispVec X i i' else 0)
  else 0

/-- Unfolding equation for `speciesComponentForce`. -/
theorem speciesComponentForce_def {d N₁ N₂ : ℕ} (pq : SpeciesPair) (ψ : ℝ → ℝ)
    (X : StateVec d N₁ N₂) :
    speciesComponentForce pq ψ X =
      fun i ↦ if agentSpecies i = pq.1 then
        ((totalAgents N₁ N₂ : ℝ)⁻¹) •
          ∑ i' : AgentIdx N₁ N₂,
            (if agentSpecies i' = pq.2 then ψ (pairDist X i i') • dispVec X i i' else 0)
      else 0 := by
  unfold speciesComponentForce; rfl

/-- Pointwise evaluation of `speciesComponentForce` at agent `i`. -/
theorem speciesComponentForce_apply {d N₁ N₂ : ℕ} (pq : SpeciesPair) (ψ : ℝ → ℝ)
    (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
    speciesComponentForce pq ψ X i =
      if agentSpecies i = pq.1 then
        ((totalAgents N₁ N₂ : ℝ)⁻¹) •
          ∑ i' : AgentIdx N₁ N₂,
            (if agentSpecies i' = pq.2 then ψ (pairDist X i i') • dispVec X i i' else 0)
      else 0 := by
  unfold speciesComponentForce; rfl

/-- Decomposition of `interactionForce` into the four species-pair components
`\eqref{firstorder}`. -/
theorem interactionForce_eq_sum_speciesComponentForce {d N₁ N₂ : ℕ}
    (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂) :
    interactionForce φ X =
      ∑ pq : SpeciesPair, speciesComponentForce pq (φ pq) X := by
  ext i
  simp only [interactionForce, speciesComponentForce, Finset.sum_apply, Fintype.sum_prod_type]
  rcases i with i | i <;>
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib, smul_add]

/-! ### Product RKHS and reproducing kernel bounds -/

/-- Product Hilbert space $\prod_{p,q} \mathcal{H}_{K^{pq}}$ equipped with the $L^2$ direct-sum
inner product
$\langle \psi_1, \psi_2 \rangle = \sum_{p,q} \langle \psi_1^{pq}, \psi_2^{pq} \rangle$. -/
abbrev ProdRKHS (H : SpeciesPair → Type*) : Type _ :=
  PiLp 2 H

/-- Reproducing kernel element $K_r^{pq} \in \mathcal{H}_{K^{pq}}$ for $r \in [0, R]$. -/
noncomputable def rkhsKer {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R) : H pq :=
  RKHS.scalarKer (H pq) r

/-- Unfolding equation for `rkhsKer`. -/
theorem rkhsKer_def {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R) :
    rkhsKer H pq r = RKHS.scalarKer (H pq) r := by
  unfold rkhsKer; rfl

/-- Reproducing property $\langle f, K_r^{pq} \rangle_{\mathcal{H}_{K^{pq}}} = f(r)$. -/
@[simp, grind =]
theorem inner_rkhsKer_right {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (f : H pq) (r : Set.Icc (0 : ℝ) R) :
    ⟪f, rkhsKer H pq r⟫_ℝ = f r := by
  simp [rkhsKer]

/-- Symmetric reproducing property $\langle K_r^{pq}, f \rangle_{\mathcal{H}_{K^{pq}}} = f(r)$. -/
@[simp, grind =]
theorem inner_rkhsKer_left {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R) (f : H pq) :
    ⟪rkhsKer H pq r, f⟫_ℝ = f r := by
  simp [rkhsKer]

/-- Scalar Mercer kernel value
$K^{pq}(r, r') = \langle K_r^{pq}, K_{r'}^{pq} \rangle_{\mathcal{H}_{K^{pq}}}$. -/
noncomputable def rkhsKernel {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r r' : Set.Icc (0 : ℝ) R) : ℝ :=
  ⟪rkhsKer H pq r, rkhsKer H pq r'⟫_ℝ

/-- Unfolding equation for `rkhsKernel`. -/
theorem rkhsKernel_def {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r r' : Set.Icc (0 : ℝ) R) :
    rkhsKernel H pq r r' = ⟪rkhsKer H pq r, rkhsKer H pq r'⟫_ℝ := by
  unfold rkhsKernel; rfl

/-- Symmetry of the scalar Mercer kernel: $K^{pq}(r, r') = K^{pq}(r', r)$. -/
theorem rkhsKernel_symm {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r r' : Set.Icc (0 : ℝ) R) :
    rkhsKernel H pq r r' = rkhsKernel H pq r' r := by
  rw [rkhsKernel_def, rkhsKernel_def, real_inner_comm]

/-- Diagonal nonnegativity of the scalar Mercer kernel: $0 \le K^{pq}(r, r)$. -/
theorem rkhsKernel_diag_nonneg {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R) :
    0 ≤ rkhsKernel H pq r r := by
  rw [rkhsKernel_def]
  exact real_inner_self_nonneg

/-- Assumption 1: uniform diagonal kernel bound
$\sup_{r \in [0, R]} K^{pq}(r, r) \le \kappa_{pq}^2 < \infty$ with $\kappa_{pq} \ge 0$. -/
def HasBoundedKernel {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (κ : SpeciesPair → ℝ) : Prop :=
  ∀ (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R),
    0 ≤ κ pq ∧ rkhsKernel H pq r r ≤ κ pq ^ 2

/-- Unfolding characterization of `HasBoundedKernel`. -/
theorem hasBoundedKernel_def {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (κ : SpeciesPair → ℝ) :
    HasBoundedKernel H κ ↔
      ∀ (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R),
        0 ≤ κ pq ∧ rkhsKernel H pq r r ≤ κ pq ^ 2 := by
  unfold HasBoundedKernel; rfl

/-- Norm bound on kernel sections $\|K_r^{pq}\|_{\mathcal{H}_{K^{pq}}} \le \kappa_{pq}$ under
`HasBoundedKernel`. -/
theorem norm_rkhsKer_le {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (pq : SpeciesPair) (r : Set.Icc (0 : ℝ) R) :
    ‖rkhsKer H pq r‖ ≤ κ pq := by
  obtain ⟨hκ0, hκr⟩ := hκ pq r
  have hsq : ‖rkhsKer H pq r‖ ^ 2 ≤ κ pq ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← rkhsKernel_def]
    exact hκr
  nlinarith [norm_nonneg (rkhsKer H pq r)]

/-- **Lemma 1 (`\label{infbound}`, pointwise form)**: for every
$\varphi_{pq} \in \mathcal{H}_{K^{pq}}$ and $r \in [0, R]$,
$|\varphi_{pq}(r)| \le \kappa_{pq} \|\varphi_{pq}\|_{\mathcal{H}_{K^{pq}}}$. -/
theorem abs_apply_le_kappa_mul_norm {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (pq : SpeciesPair) (f : H pq) (r : Set.Icc (0 : ℝ) R) :
    |f r| ≤ κ pq * ‖f‖ := by
  rw [← inner_rkhsKer_right pq f r]
  calc |⟪f, rkhsKer H pq r⟫_ℝ|
      ≤ ‖f‖ * ‖rkhsKer H pq r‖ := abs_real_inner_le_norm f (rkhsKer H pq r)
    _ ≤ ‖f‖ * κ pq := mul_le_mul_of_nonneg_left (norm_rkhsKer_le hκ pq r) (norm_nonneg f)
    _ = κ pq * ‖f‖ := mul_comm _ _

/-- **Lemma 1 (`\label{infbound}`, supremum form)**: for $0 \le R$ and every
$\boldsymbol{\varphi} = (\varphi_{pq}) \in \prod_{p,q} \mathcal{H}_{K^{pq}}$,
$\|\varphi_{pq}\|_\infty = \sup_{r \in [0, R]} |\varphi_{pq}(r)| \le
\kappa_{pq} \|\varphi_{pq}\|_{\mathcal{H}_{K^{pq}}}$. -/
theorem sSup_abs_apply_le_kappa_mul_norm {R : ℝ} (hR : 0 ≤ R) {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (pq : SpeciesPair) (φ : ProdRKHS H) :
    sSup (Set.range fun r : Set.Icc (0 : ℝ) R ↦ |φ pq r|) ≤ κ pq * ‖φ pq‖ := by
  have hne : (Set.range fun r : Set.Icc (0 : ℝ) R ↦ |φ pq r|).Nonempty :=
    ⟨|φ pq ⟨0, le_rfl, hR⟩|, ⟨⟨0, le_rfl, hR⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨r, rfl⟩
  exact abs_apply_le_kappa_mul_norm hκ pq (φ pq) r

/-- Maximum kernel bound $\kappa_{\max} = \max_{p,q} \kappa_{pq}$. -/
noncomputable def maxKappa (κ : SpeciesPair → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty κ

/-- Unfolding equation for `maxKappa`. -/
theorem maxKappa_def (κ : SpeciesPair → ℝ) :
    maxKappa κ = Finset.sup' Finset.univ Finset.univ_nonempty κ := by
  unfold maxKappa; rfl

/-- Componentwise upper bound $\kappa_{pq} \le \kappa_{\max}$. -/
theorem le_maxKappa (κ : SpeciesPair → ℝ) (pq : SpeciesPair) :
    κ pq ≤ maxKappa κ := by
  rw [maxKappa_def]
  exact Finset.le_sup' κ (Finset.mem_univ pq)

/-- Nonnegativity of $\kappa_{\max}$ under `HasBoundedKernel` when $0 \le R$. -/
theorem maxKappa_nonneg {R : ℝ} (hR : 0 ≤ R) {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) :
    0 ≤ maxKappa κ :=
  (hκ (0, 0) ⟨0, le_rfl, hR⟩).1.trans (le_maxKappa κ (0, 0))

/-- Extend a function on $[0, R]$ by zero outside $[0, R]$. -/
noncomputable def extendZero {R : ℝ} (f : Set.Icc (0 : ℝ) R → ℝ) (r : ℝ) : ℝ :=
  if hr : r ∈ Set.Icc (0 : ℝ) R then f ⟨r, hr⟩ else 0

/-- Unfolding equation for `extendZero`. -/
theorem extendZero_def {R : ℝ} (f : Set.Icc (0 : ℝ) R → ℝ) (r : ℝ) :
    extendZero f r = if hr : r ∈ Set.Icc (0 : ℝ) R then f ⟨r, hr⟩ else 0 := by
  unfold extendZero; rfl

/-- Evaluation of `extendZero` inside $[0, R]$. -/
@[simp, grind =]
theorem extendZero_of_mem {R : ℝ} (f : Set.Icc (0 : ℝ) R → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) R) :
    extendZero f r = f ⟨r, hr⟩ := by
  simp [extendZero, hr]

/-- Evaluation of `extendZero` outside $[0, R]$. -/
@[simp]
theorem extendZero_of_notMem {R : ℝ} (f : Set.Icc (0 : ℝ) R → ℝ) {r : ℝ}
    (hr : r ∉ Set.Icc (0 : ℝ) R) :
    extendZero f r = 0 := by
  simp [extendZero, hr]

/-- Extend a tuple in `ProdRKHS H` to `SpeciesPair → ℝ → ℝ` by zero outside $[0, R]$. -/
noncomputable def prodRKHSExtendZero {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (φ : ProdRKHS H) : SpeciesPair → ℝ → ℝ :=
  fun pq r ↦ extendZero (φ pq) r

/-- Unfolding equation for `prodRKHSExtendZero`. -/
theorem prodRKHSExtendZero_def {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (φ : ProdRKHS H) :
    prodRKHSExtendZero φ = fun pq r ↦ extendZero (φ pq) r := by
  unfold prodRKHSExtendZero; rfl

/-- Pointwise evaluation of `prodRKHSExtendZero`. -/
@[simp, grind =]
theorem prodRKHSExtendZero_apply {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (φ : ProdRKHS H) (pq : SpeciesPair) (r : ℝ) :
    prodRKHSExtendZero φ pq r = extendZero (φ pq) r := by
  unfold prodRKHSExtendZero; rfl

/-- Maximum $L^\infty([0, R])$ norm $\|\boldsymbol{\varphi}\|_\infty = \max_{p,q}
\sup_{r \in [0, R]} |\varphi^{pq}(r)|$. -/
noncomputable def supNorm (R : ℝ) (φ : SpeciesPair → ℝ → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun pq ↦
    sSup ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R)

/-- Unfolding equation for `supNorm`. -/
theorem supNorm_def (R : ℝ) (φ : SpeciesPair → ℝ → ℝ) :
    supNorm R φ = Finset.sup' Finset.univ Finset.univ_nonempty fun pq ↦
      sSup ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R) := by
  unfold supNorm; rfl

/-- Pointwise bound $|\varphi^{pq}(r)| \le \|\boldsymbol{\varphi}\|_\infty$ for $r \in [0, R]$. -/
theorem abs_apply_le_supNorm {R : ℝ} {φ : SpeciesPair → ℝ → ℝ}
    (hbdd : ∀ pq, BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R))
    (pq : SpeciesPair) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) R) :
    |φ pq r| ≤ supNorm R φ := by
  rw [supNorm_def]
  exact (le_csSup (hbdd pq) ⟨r, hr, rfl⟩).trans
    (Finset.le_sup' (f := fun pq' ↦ sSup ((fun r ↦ |φ pq' r|) '' Set.Icc (0 : ℝ) R))
      (Finset.mem_univ pq))

/-- Nonnegativity of `supNorm R φ` when $0 \le R$ and $\varphi$ is bounded on $[0, R]$. -/
theorem supNorm_nonneg {R : ℝ} (hR : 0 ≤ R) {φ : SpeciesPair → ℝ → ℝ}
    (hbdd : ∀ pq, BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R)) :
    0 ≤ supNorm R φ :=
  (abs_nonneg _).trans (abs_apply_le_supNorm hbdd (0, 0) (⟨le_rfl, hR⟩ : (0 : ℝ) ∈ Set.Icc 0 R))

/-- Uniform bound implies `BddAbove` of `|φ pq ·|` on `[0, R]`. -/
theorem bddAbove_abs_of_le {R C : ℝ} {φ : SpeciesPair → ℝ → ℝ}
    (hC : ∀ pq, ∀ r ∈ Set.Icc (0 : ℝ) R, |φ pq r| ≤ C) (pq : SpeciesPair) :
    BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R) :=
  ⟨C, by rintro _ ⟨r, hr, rfl⟩; exact hC pq r hr⟩

/-- Upper bound on `supNorm R φ` from a pointwise bound on $[0, R]$. -/
theorem supNorm_le_of_forall_le {R C : ℝ} (hR : 0 ≤ R) {φ : SpeciesPair → ℝ → ℝ}
    (hC : ∀ pq, ∀ r ∈ Set.Icc (0 : ℝ) R, |φ pq r| ≤ C) :
    supNorm R φ ≤ C := by
  rw [supNorm_def, Finset.sup'_le_iff]
  intro pq _
  refine csSup_le ⟨|φ pq 0|, ⟨0, ⟨le_rfl, hR⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hC pq r hr

/-- Product RKHS supremum bound $\|\boldsymbol{\varphi}\|_\infty \le
\kappa_{\max} \|\boldsymbol{\varphi}\|_{\prod_{p,q} \mathcal{H}_{K^{pq}}}$ derived from Lemma 1. -/
theorem supNorm_prodRKHSExtendZero_le {R : ℝ} (hR : 0 ≤ R) {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) (φ : ProdRKHS H) :
    supNorm R (prodRKHSExtendZero φ) ≤ maxKappa κ * ‖φ‖ := by
  refine supNorm_le_of_forall_le hR fun pq r hr ↦ ?_
  rw [prodRKHSExtendZero_apply, extendZero_of_mem _ hr]
  calc |φ pq ⟨r, hr⟩|
      ≤ κ pq * ‖φ pq‖ := abs_apply_le_kappa_mul_norm hκ pq (φ pq) ⟨r, hr⟩
    _ ≤ maxKappa κ * ‖φ pq‖ :=
        mul_le_mul_of_nonneg_right (le_maxKappa κ pq) (norm_nonneg _)
    _ ≤ maxKappa κ * ‖φ‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le φ pq) (maxKappa_nonneg hR hκ)

/-! ### Trajectory state measure, pairwise-distance laws, and coercivity -/

/-- Trajectory-averaged state probability measure
$\rho_{\mathbf{X}} = \mathbb{E}_{\mathbf{X}(0) \sim \mu_0}\left[\frac{1}{L}\sum_{\ell=1}^L
\delta_{\mathbf{X}(t_\ell)}\right]$ (`\eqref{rhox}`). -/
noncomputable def trajStateMeasure {d N₁ N₂ L : ℕ}
    (μ₀ : Measure (StateVec d N₁ N₂))
    (traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂) :
    Measure (StateVec d N₁ N₂) :=
  ((L : ℝ≥0∞)⁻¹) • ∑ l : Fin L, μ₀.map (traj l)

/-- Unfolding equation for `trajStateMeasure`. -/
theorem trajStateMeasure_def {d N₁ N₂ L : ℕ}
    (μ₀ : Measure (StateVec d N₁ N₂))
    (traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂) :
    trajStateMeasure μ₀ traj = ((L : ℝ≥0∞)⁻¹) • ∑ l : Fin L, μ₀.map (traj l) := by
  unfold trajStateMeasure; rfl

/-- When $L \ge 1$, $\mu_0$ is a probability measure, and each flow map `traj l` is measurable,
`trajStateMeasure μ₀ traj` is a probability measure. -/
theorem isProbabilityMeasure_trajStateMeasure {d N₁ N₂ L : ℕ} [NeZero L]
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l)) :
    IsProbabilityMeasure (trajStateMeasure μ₀ traj) := by
  refine ⟨?_⟩
  have hsum_apply (s : Finset (Fin L)) :
      (∑ l ∈ s, μ₀.map (traj l)) Set.univ = ∑ l ∈ s, μ₀.map (traj l) Set.univ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [trajStateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsum_apply]
  have hterm : ∀ l : Fin L, μ₀.map (traj l) Set.univ = 1 := fun l ↦ by
    rw [Measure.map_apply (htraj l) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp [hterm, Finset.sum_const, Finset.card_univ, ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (NeZero.ne L)) (ENNReal.natCast_ne_top L)]

/-- Inner product on $L^2(\mathbb{R}^{dN}; \rho_{\mathbf{X}}; \mathbb{R}^{dN})$ defined at
Section 1 (line 754):
$\langle \mathbf{f}, \mathbf{g}\rangle_{L^2(\rho_{\mathbf{X}})} = \frac{1}{N} \sum_{i=1}^N
\int \langle \mathbf{f}_i(\mathbf{X}), \mathbf{g}_i(\mathbf{X})\rangle \, d\rho_{\mathbf{X}}$. -/
noncomputable def stateL2Inner {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂))
    (f g : StateVec d N₁ N₂ → StateVec d N₁ N₂) : ℝ :=
  ((totalAgents N₁ N₂ : ℝ)⁻¹) *
    ∑ i : AgentIdx N₁ N₂, ∫ X, inner ℝ (f X i) (g X i) ∂ρ

/-- Unfolding equation for `stateL2Inner`. -/
theorem stateL2Inner_def {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂))
    (f g : StateVec d N₁ N₂ → StateVec d N₁ N₂) :
    stateL2Inner ρ f g =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) *
        ∑ i : AgentIdx N₁ N₂, ∫ X, inner ℝ (f X i) (g X i) ∂ρ := by
  unfold stateL2Inner; rfl

/-- Squared $L^2(\rho_{\mathbf{X}})$ norm $\|\mathbf{f}\|_{L^2(\rho_{\mathbf{X}})}^2$. -/
noncomputable def stateL2NormSq {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂))
    (f : StateVec d N₁ N₂ → StateVec d N₁ N₂) : ℝ :=
  stateL2Inner ρ f f

/-- Unfolding equation for `stateL2NormSq`. -/
theorem stateL2NormSq_def {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂))
    (f : StateVec d N₁ N₂ → StateVec d N₁ N₂) :
    stateL2NormSq ρ f = stateL2Inner ρ f f := by
  unfold stateL2NormSq; rfl

/-- Set of distinct ordered agent pairs $\mathcal{P}_{pq} = \{(i, i') : i \in I_p, i' \in I_q,
i' \ne i\}$ (`\eqref{rho_def_equation}`, line 789). -/
def activePairs (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    Finset (AgentIdx N₁ N₂ × AgentIdx N₁ N₂) :=
  Finset.univ.filter fun p ↦
    agentSpecies p.1 = pq.1 ∧ agentSpecies p.2 = pq.2 ∧ p.2 ≠ p.1

/-- Unfolding equation for `activePairs`. -/
theorem activePairs_def (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    activePairs N₁ N₂ pq =
      Finset.univ.filter fun p ↦
        agentSpecies p.1 = pq.1 ∧ agentSpecies p.2 = pq.2 ∧ p.2 ≠ p.1 := by
  unfold activePairs; rfl

/-- Membership characterization for `activePairs`. -/
@[simp, grind =]
theorem mem_activePairs_iff {N₁ N₂ : ℕ} {pq : SpeciesPair}
    {p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂} :
    p ∈ activePairs N₁ N₂ pq ↔
      agentSpecies p.1 = pq.1 ∧ agentSpecies p.2 = pq.2 ∧ p.2 ≠ p.1 := by
  simp [activePairs]

/-- Normalization constant $Z_{pq} = |\mathcal{P}_{pq}|$ equal to $N_p(N_p - 1)$ for $p = q$ and
$N_p N_q$ for $p \ne q$ (line 790). -/
def pairNormConst (N₁ N₂ : ℕ) (pq : SpeciesPair) : ℕ :=
  (activePairs N₁ N₂ pq).card

/-- Unfolding equation for `pairNormConst`. -/
theorem pairNormConst_def (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    pairNormConst N₁ N₂ pq = (activePairs N₁ N₂ pq).card := by
  unfold pairNormConst; rfl

/-- Explicit closed-form cardinality $Z_{pq}$ matching line 790. -/
theorem pairNormConst_eq (N₁ N₂ : ℕ) (pq : SpeciesPair) :
    pairNormConst N₁ N₂ pq =
      if pq.1 = pq.2 then
        if pq.1 = 0 then N₁ * (N₁ - 1) else N₂ * (N₂ - 1)
      else
        if pq.1 = 0 then N₁ * N₂ else N₂ * N₁ := by
  fin_cases pq <;> simp only [pairNormConst, activePairs, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, zero_ne_one, one_ne_zero]
  · have hset : (Finset.univ.filter fun p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂ ↦
        agentSpecies p.1 = 0 ∧ agentSpecies p.2 = 0 ∧ p.2 ≠ p.1) =
        (Finset.univ.offDiag).image
          (fun p : Fin N₁ × Fin N₁ ↦ (Sum.inl p.1, Sum.inl p.2)) := by
      ext ⟨a, b⟩
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Finset.mem_offDiag, ne_comm]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2))]
    simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  · have hset : (Finset.univ.filter fun p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂ ↦
        agentSpecies p.1 = 0 ∧ agentSpecies p.2 = 1 ∧ p.2 ≠ p.1) =
        (Finset.univ ×ˢ Finset.univ).image
          (fun p : Fin N₁ × Fin N₂ ↦ (Sum.inl p.1, Sum.inr p.2)) := by
      ext ⟨a, b⟩
      rcases a with a | a <;> rcases b with b | b <;> simp
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2))]
    simp
  · have hset : (Finset.univ.filter fun p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂ ↦
        agentSpecies p.1 = 1 ∧ agentSpecies p.2 = 0 ∧ p.2 ≠ p.1) =
        (Finset.univ ×ˢ Finset.univ).image
          (fun p : Fin N₂ × Fin N₁ ↦ (Sum.inr p.1, Sum.inl p.2)) := by
      ext ⟨a, b⟩
      rcases a with a | a <;> rcases b with b | b <;> simp
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2))]
    simp
  · have hset : (Finset.univ.filter fun p : AgentIdx N₁ N₂ × AgentIdx N₁ N₂ ↦
        agentSpecies p.1 = 1 ∧ agentSpecies p.2 = 1 ∧ p.2 ≠ p.1) =
        (Finset.univ.offDiag).image
          (fun p : Fin N₂ × Fin N₂ ↦ (Sum.inr p.1, Sum.inr p.2)) := by
      ext ⟨a, b⟩
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Finset.mem_offDiag, ne_comm]
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2))]
    simp [Finset.offDiag_card, Nat.mul_sub_left_distrib]

/-- Pairwise-distance probability measure $\rho_T^{pq,L}$ on $\mathbb{R}$
(`\eqref{rho_def_equation}`):
$\rho_T^{pq,L}(dr) = \frac{1}{Z_{pq}} \sum_{(i,i') \in \mathcal{P}_{pq}}
\mathbb{E}_{\mathbf{X} \sim \rho_{\mathbf{X}}}[\delta_{r_{ii'}(\mathbf{X})}(dr)]$. -/
noncomputable def pairDistMeasure {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (pq : SpeciesPair) : Measure ℝ :=
  ((pairNormConst N₁ N₂ pq : ℝ≥0∞)⁻¹) •
    ∑ p ∈ activePairs N₁ N₂ pq, ρ.map (fun X ↦ pairDist X p.1 p.2)

/-- Unfolding equation for `pairDistMeasure`. -/
theorem pairDistMeasure_def {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (pq : SpeciesPair) :
    pairDistMeasure ρ pq =
      ((pairNormConst N₁ N₂ pq : ℝ≥0∞)⁻¹) •
        ∑ p ∈ activePairs N₁ N₂ pq, ρ.map (fun X ↦ pairDist X p.1 p.2) := by
  unfold pairDistMeasure; rfl

/-- Equivalence between `pairDistMeasure (trajStateMeasure μ₀ traj)` and the double average over
$l \in \{1, \dots, L\}$ and $(i, i') \in \mathcal{P}_{pq}$ in `\eqref{rho_def_equation}`. -/
theorem pairDistMeasure_trajStateMeasure {d N₁ N₂ L : ℕ}
    (μ₀ : Measure (StateVec d N₁ N₂))
    (traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂)
    (htraj : ∀ l, Measurable (traj l)) (pq : SpeciesPair) :
    pairDistMeasure (trajStateMeasure μ₀ traj) pq =
      (((L * pairNormConst N₁ N₂ pq : ℕ) : ℝ≥0∞)⁻¹) •
        ∑ l : Fin L, ∑ p ∈ activePairs N₁ N₂ pq,
          μ₀.map (fun X₀ ↦ pairDist (traj l X₀) p.1 p.2) := by
  simp only [pairDistMeasure, trajStateMeasure_def]
  rw [Finset.sum_congr rfl fun p _ ↦ by
    rw [Measure.map_smul, Measure.map_finset_sum (f := fun X ↦ pairDist X p.1 p.2)
      (measurable_pairDist p.1 p.2).aemeasurable]
    exact (measurable_pairDist p.1 p.2).aemeasurable]
  rw [← Finset.smul_sum, smul_smul, Finset.sum_comm]
  congr 1
  · rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top L)), mul_comm]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.map_map (measurable_pairDist p.1 p.2) (htraj l)]
    rfl

/-- $r^2$-weighted pairwise-distance measure $d\tilde\rho_T^{pq,L}(r) = r^2 \, d\rho_T^{pq,L}(r)$
(`\eqref{eq:tilderhoe}`). -/
noncomputable def weightedPairDistMeasure {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (pq : SpeciesPair) : Measure ℝ :=
  (pairDistMeasure ρ pq).withDensity (fun r ↦ ENNReal.ofReal (r ^ 2))

/-- Unfolding equation for `weightedPairDistMeasure`. -/
theorem weightedPairDistMeasure_def {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (pq : SpeciesPair) :
    weightedPairDistMeasure ρ pq =
      (pairDistMeasure ρ pq).withDensity (fun r ↦ ENNReal.ofReal (r ^ 2)) := by
  unfold weightedPairDistMeasure; rfl

/-- Squared $L^2(\tilde\rho_T^L)$ product norm
$\|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}^2 = \sum_{p,q} \int |\varphi^{pq}(r)|^2 \,
d\tilde\rho_T^{pq,L}(r)$. -/
noncomputable def weightedL2NormSq {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (φ : SpeciesPair → ℝ → ℝ) : ℝ :=
  ∑ pq : SpeciesPair, ∫ r, φ pq r ^ 2 ∂(weightedPairDistMeasure ρ pq)

/-- Unfolding equation for `weightedL2NormSq`. -/
theorem weightedL2NormSq_def {d N₁ N₂ : ℕ}
    (ρ : Measure (StateVec d N₁ N₂)) (φ : SpeciesPair → ℝ → ℝ) :
    weightedL2NormSq ρ φ =
      ∑ pq : SpeciesPair, ∫ r, φ pq r ^ 2 ∂(weightedPairDistMeasure ρ pq) := by
  unfold weightedL2NormSq; rfl

/-- Definition 2: coercivity condition ensuring identifiability of all
four interaction kernels $\boldsymbol{\varphi} \in \prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
def SatisfiesCoercivity {d N₁ N₂ : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (ρ : Measure (StateVec d N₁ N₂)) (c : SpeciesPair → ℝ) : Prop :=
  (∀ pq, 0 < c pq) ∧
    ∀ φ : ProdRKHS H,
      ∑ pq : SpeciesPair,
          c pq * ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) ≤
        stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X)

/-- Unfolding characterization of `SatisfiesCoercivity`. -/
theorem satisfiesCoercivity_def {d N₁ N₂ : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (ρ : Measure (StateVec d N₁ N₂)) (c : SpeciesPair → ℝ) :
    SatisfiesCoercivity H ρ c ↔
      (∀ pq, 0 < c pq) ∧
        ∀ φ : ProdRKHS H,
          ∑ pq : SpeciesPair,
              c pq * ∫ r, (prodRKHSExtendZero φ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) ≤
            stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
  unfold SatisfiesCoercivity; rfl

/-- Minimum coercivity constant $c_{\min} = \min_{p,q} c_{\mathcal{H}^{pq}}$. -/
noncomputable def minCoercivity (c : SpeciesPair → ℝ) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty c

/-- Unfolding equation for `minCoercivity`. -/
theorem minCoercivity_def (c : SpeciesPair → ℝ) :
    minCoercivity c = Finset.inf' Finset.univ Finset.univ_nonempty c := by
  unfold minCoercivity; rfl

/-- Componentwise lower bound $c_{\min} \le c_{\mathcal{H}^{pq}}$. -/
theorem minCoercivity_le (c : SpeciesPair → ℝ) (pq : SpeciesPair) :
    minCoercivity c ≤ c pq := by
  rw [minCoercivity_def]
  exact Finset.inf'_le c (Finset.mem_univ pq)

/-- Positivity of $c_{\min}$ under `SatisfiesCoercivity`. -/
theorem minCoercivity_pos {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    {ρ : Measure (StateVec d N₁ N₂)} {c : SpeciesPair → ℝ}
    (hc : SatisfiesCoercivity H ρ c) :
    0 < minCoercivity c := by
  rw [minCoercivity_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun pq _ ↦ hc.1 pq

end Papers.arxiv_2511_02053
