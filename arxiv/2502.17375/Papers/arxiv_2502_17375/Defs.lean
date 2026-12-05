module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Signalling Kinetic Systems and Adaptation

Formalizes the foundational definitions of kinetic systems, conservation laws, bidirectional
flux decomposition, detailed balance, energies, closed systems, network graphs, signals,
signalling ODEs, and the adaptation property from Franco and Velázquez (`arXiv:2502.17375v1`),
bridged to the canonical `ODE.MassActionNetwork` carrier.

## Main declarations

- `Papers.arxiv_2502_17375.initialSet`, `Papers.arxiv_2502_17375.finalSet`,
  `Papers.arxiv_2502_17375.reactionDomain`: reactant, product, and active species sets
  $I(R)$, $F(R)$, $D(R)$ of a reaction vector $R \in \mathbb{Z}^N$.
- `Papers.arxiv_2502_17375.KineticSystem`: finite mass-action kinetic system
  $(\Omega, \mathcal{R}, \mathcal{K})$ on $\Omega = \mathrm{Fin}\,N$, together with
  `KineticSystem.withRate`, `KineticSystem.rateDist`, and the canonical bridge
  `KineticSystem.toMassActionNetwork` to `ODE.MassActionNetwork`.
- `Papers.arxiv_2502_17375.KineticSystem.stoichiometricSubspace`,
  `Papers.arxiv_2502_17375.KineticSystem.conservationSpace`,
  `Papers.arxiv_2502_17375.KineticSystem.conservationCone`,
  `Papers.arxiv_2502_17375.KineticSystem.IsConservative`: stoichiometric subspace, space of
  conservation laws $\mathcal{M} = (\mathrm{span}\,\mathcal{R})^\perp$, pointed nonnegative
  conservation cone $\mathcal{M}_+$, and conservativeness.
- `Papers.arxiv_2502_17375.KineticSystem.reducedReactions`,
  `Papers.arxiv_2502_17375.KineticSystem.IsBidirectional`,
  `Papers.arxiv_2502_17375.KineticSystem.reactionFlux`,
  `Papers.arxiv_2502_17375.KineticSystem.fluxDrift`,
  `Papers.arxiv_2502_17375.KineticSystem.fluxDrift_eq_drift`: reduced reaction set
  $\mathcal{R}_s$, bidirectional net fluxes $J_R(n)$, and equivalence of ODE forms.
- `Papers.arxiv_2502_17375.KineticSystem.SatisfiesDetailedBalance`,
  `Papers.arxiv_2502_17375.KineticSystem.reactionEnergy`,
  `Papers.arxiv_2502_17375.KineticSystem.IsEnergy`,
  `Papers.arxiv_2502_17375.KineticSystem.IsPositiveSteadyState`,
  `Papers.arxiv_2502_17375.KineticSystem.IsClosed`: detailed balance, energy vectors, positive
  steady states, and closed kinetic systems.
- `Papers.arxiv_2502_17375.KineticSystem.networkGraph`: species interaction graph
  $\mathcal{G}_\Omega$.
- `Papers.arxiv_2502_17375.IsSignal`, `Papers.arxiv_2502_17375.IsAdmissibleSignal`,
  `Papers.arxiv_2502_17375.KineticSystem.IsSignallingSolution`,
  `Papers.arxiv_2502_17375.KineticSystem.externalFlux`,
  `Papers.arxiv_2502_17375.KineticSystem.SatisfiesAdaptation`: admissible signals, signalling
  ODE trajectories, external signal flux $J_1^F$, and the adaptation property.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 2.1 (lines 319--391): `KineticSystem`, `initialSet`, `finalSet`, `reactionDomain`,
    `conservationSpace` (with orthogonal complement matching line 349), `conservationCone`,
    `IsConservative`, `reducedReactions`, `IsBidirectional`, `drift`, `reactionFlux`, `fluxDrift`,
    `fluxDrift_eq_drift`.
  - Section 2.2 (lines 393--435): `SatisfiesDetailedBalance`, `reactionEnergy`, `IsEnergy`,
    `IsClosed`.
  - Section 2.3 (lines 436--460): `IsSignal`, `IsSignallingSolution`, `externalFlux`.
  - Section 3.1 (lines 531--556): `SatisfiesAdaptation`.
  - Section 3.2 (lines 558--609): `networkGraph`, `IsAdmissibleSignal`.

## Formalization Notes

- Equation `\eqref{eq:stochio}` (line 343) writes
  $\mathcal{M} := \mathrm{span}\{R : R \in \mathcal{R}\}$ without the orthogonal complement,
  contradicting line 349 ($m^T R = 0$ for all $R \in \mathcal{R}$) and all subsequent uses.
  Here `conservationSpace` defines $\mathcal{M} = (\mathrm{span}\,\mathcal{R})^\perp$; the
  discrepancy is documented in `README.md#formalization-notes`.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2502_17375

/-! ## Reaction Supports and Monomials -/

/-- The set $I(R) = \{i \in \mathrm{Fin}\,N : R(i) < 0\}$ of initial (reactant) substances of a
reaction vector $R \in \mathbb{Z}^N$. -/
def initialSet {N : ℕ} (R : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ R i < 0

/-- The set $F(R) = \{i \in \mathrm{Fin}\,N : R(i) > 0\}$ of final (product) substances of a
reaction vector $R \in \mathbb{Z}^N$. -/
def finalSet {N : ℕ} (R : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < R i

/-- The domain $D(R) = \{i \in \mathrm{Fin}\,N : R(i) \neq 0\}$ of substances participating in a
reaction vector $R \in \mathbb{Z}^N$. -/
def reactionDomain {N : ℕ} (R : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ R i ≠ 0

theorem initialSet_def {N : ℕ} (R : Fin N → ℤ) :
    initialSet R = Finset.univ.filter (fun i ↦ R i < 0) := by rfl

theorem finalSet_def {N : ℕ} (R : Fin N → ℤ) :
    finalSet R = Finset.univ.filter (fun i ↦ 0 < R i) := by rfl

theorem reactionDomain_def {N : ℕ} (R : Fin N → ℤ) :
    reactionDomain R = Finset.univ.filter (fun i ↦ R i ≠ 0) := by rfl

@[simp]
theorem mem_initialSet {N : ℕ} {R : Fin N → ℤ} {i : Fin N} :
    i ∈ initialSet R ↔ R i < 0 := by
  simp [initialSet]

@[simp]
theorem mem_finalSet {N : ℕ} {R : Fin N → ℤ} {i : Fin N} :
    i ∈ finalSet R ↔ 0 < R i := by
  simp [finalSet]

@[simp]
theorem mem_reactionDomain {N : ℕ} {R : Fin N → ℤ} {i : Fin N} :
    i ∈ reactionDomain R ↔ R i ≠ 0 := by
  simp [reactionDomain]

/-- Initial (reactant) and final (product) species sets of a reaction are disjoint. -/
theorem disjoint_initialSet_finalSet {N : ℕ} (R : Fin N → ℤ) :
    Disjoint (initialSet R) (finalSet R) := by
  rw [Finset.disjoint_left]
  intro i hi hf
  rw [mem_initialSet] at hi
  rw [mem_finalSet] at hf
  omega

/-- The union of initial and final species sets equals the reaction domain. -/
theorem initialSet_union_finalSet {N : ℕ} (R : Fin N → ℤ) :
    initialSet R ∪ finalSet R = reactionDomain R := by
  ext i
  simp only [Finset.mem_union, mem_initialSet, mem_finalSet, mem_reactionDomain]
  omega

@[simp]
theorem initialSet_neg {N : ℕ} (R : Fin N → ℤ) :
    initialSet (-R) = finalSet R := by
  ext i
  simp

@[simp]
theorem finalSet_neg {N : ℕ} (R : Fin N → ℤ) :
    finalSet (-R) = initialSet R := by
  ext i
  simp

@[simp]
theorem reactionDomain_neg {N : ℕ} (R : Fin N → ℤ) :
    reactionDomain (-R) = reactionDomain R := by
  ext i
  simp

/-- Every nonzero reaction vector has a nonempty active species domain. -/
theorem reactionDomain_nonempty_of_ne_zero {N : ℕ} {R : Fin N → ℤ} (hR : R ≠ 0) :
    (reactionDomain R).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hR
  ext i
  have hi : i ∉ reactionDomain R := by simp [h]
  simpa using hi

/-- For any nonzero reaction vector $R \in \mathbb{Z}^N$, the `WithTop`-valued minima of $I(R)$
and $F(R)$ are distinct, giving a canonical total orientation between $R$ and $-R$ even when one
side is empty (source or sink reactions). -/
theorem initialSet_min_ne_finalSet_min {N : ℕ} {R : Fin N → ℤ} (hR : R ≠ 0) :
    (initialSet R).min ≠ (finalSet R).min := by
  intro heq
  rcases reactionDomain_nonempty_of_ne_zero hR with ⟨i₀, hi₀⟩
  rw [← initialSet_union_finalSet, Finset.mem_union] at hi₀
  rcases hi₀ with hi | hf
  · obtain ⟨a, ha⟩ := Finset.min_of_nonempty ⟨i₀, hi⟩
    have hfa : (finalSet R).min = some a := heq.symm.trans ha
    have haI : a ∈ initialSet R := Finset.mem_of_min ha
    have haF : a ∈ finalSet R := Finset.mem_of_min hfa
    exact Finset.disjoint_left.mp (disjoint_initialSet_finalSet R) haI haF
  · obtain ⟨a, ha⟩ := Finset.min_of_nonempty ⟨i₀, hf⟩
    have hia : (initialSet R).min = some a := heq.trans ha
    have haI : a ∈ initialSet R := Finset.mem_of_min hia
    have haF : a ∈ finalSet R := Finset.mem_of_min ha
    exact Finset.disjoint_left.mp (disjoint_initialSet_finalSet R) haI haF

/-- The mass-action reactant monomial $\prod_{i \in I(R)} n_i^{-R(i)}$. -/
def reactantMonomial {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) : ℝ :=
  ∏ i ∈ initialSet R, n i ^ (-R i).toNat

/-- The mass-action product monomial $\prod_{i \in F(R)} n_i^{R(i)}$. -/
def productMonomial {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) : ℝ :=
  ∏ i ∈ finalSet R, n i ^ (R i).toNat

theorem reactantMonomial_def {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    reactantMonomial R n = ∏ i ∈ initialSet R, n i ^ (-R i).toNat := by rfl

theorem productMonomial_def {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    productMonomial R n = ∏ i ∈ finalSet R, n i ^ (R i).toNat := by rfl

@[simp]
theorem reactantMonomial_neg {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    reactantMonomial (-R) n = productMonomial R n := by
  simp [reactantMonomial, productMonomial]

@[simp]
theorem productMonomial_neg {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    productMonomial (-R) n = reactantMonomial R n := by
  simp [reactantMonomial, productMonomial]

/-- Express the reactant monomial as a full product over `Fin N` using zero exponents off $I(R)$. -/
theorem reactantMonomial_eq_prod_univ {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    reactantMonomial R n = ∏ i : Fin N, n i ^ (-R i).toNat := by
  rw [reactantMonomial, ← Finset.prod_subset (Finset.subset_univ (initialSet R))]
  intro i _ hi
  rw [mem_initialSet, not_lt] at hi
  have h0 : (-R i).toNat = 0 := Int.toNat_of_nonpos (by omega)
  simp [h0]

/-- Express the product monomial as a full product over `Fin N` using zero exponents off $F(R)$. -/
theorem productMonomial_eq_prod_univ {N : ℕ} (R : Fin N → ℤ) (n : Fin N → ℝ) :
    productMonomial R n = ∏ i : Fin N, n i ^ (R i).toNat := by
  rw [← reactantMonomial_neg, reactantMonomial_eq_prod_univ]
  simp

/-- A reactant monomial evaluated at a nonnegative vector is nonnegative. -/
theorem reactantMonomial_nonneg {N : ℕ} (R : Fin N → ℤ) {n : Fin N → ℝ}
    (hn : ∀ i, 0 ≤ n i) : 0 ≤ reactantMonomial R n :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hn i) _

/-- A product monomial evaluated at a nonnegative vector is nonnegative. -/
theorem productMonomial_nonneg {N : ℕ} (R : Fin N → ℤ) {n : Fin N → ℝ}
    (hn : ∀ i, 0 ≤ n i) : 0 ≤ productMonomial R n :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hn i) _

/-- A reactant monomial evaluated at a strictly positive vector is strictly positive. -/
theorem reactantMonomial_pos {N : ℕ} (R : Fin N → ℤ) {n : Fin N → ℝ}
    (hn : ∀ i, 0 < n i) : 0 < reactantMonomial R n :=
  Finset.prod_pos fun i _ ↦ pow_pos (hn i) _

/-- A product monomial evaluated at a strictly positive vector is strictly positive. -/
theorem productMonomial_pos {N : ℕ} (R : Fin N → ℤ) {n : Fin N → ℝ}
    (hn : ∀ i, 0 < n i) : 0 < productMonomial R n :=
  Finset.prod_pos fun i _ ↦ pow_pos (hn i) _

/-- Evaluate the reactant monomial at $n_i = e^{-E_i}$ as an exponential sum over $I(R)$. -/
theorem reactantMonomial_exp_neg {N : ℕ} (R : Fin N → ℤ) (E : Fin N → ℝ) :
    reactantMonomial R (fun i ↦ Real.exp (-E i)) =
      Real.exp (∑ i ∈ initialSet R, (R i : ℝ) * E i) := by
  rw [reactantMonomial, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [mem_initialSet] at hi
  rw [← Real.exp_nat_mul]
  congr 1
  have hcast : ((-R i).toNat : ℝ) = -(R i : ℝ) := by
    have h1 : ((-R i).toNat : ℤ) = -R i := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h1
  rw [hcast]
  ring

/-- Evaluate the product monomial at $n_i = e^{-E_i}$ as an exponential sum over $F(R)$. -/
theorem productMonomial_exp_neg {N : ℕ} (R : Fin N → ℤ) (E : Fin N → ℝ) :
    productMonomial R (fun i ↦ Real.exp (-E i)) =
      Real.exp (-∑ i ∈ finalSet R, (R i : ℝ) * E i) := by
  rw [← reactantMonomial_neg, reactantMonomial_exp_neg, initialSet_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Ratio of reactant and product monomials at $e^{-E}$ equals $\exp(\sum_i R_i E_i)$. -/
theorem reactantMonomial_div_productMonomial_exp_neg {N : ℕ} (R : Fin N → ℤ) (E : Fin N → ℝ) :
    reactantMonomial R (fun i ↦ Real.exp (-E i)) /
      productMonomial R (fun i ↦ Real.exp (-E i)) =
      Real.exp (∑ i : Fin N, (R i : ℝ) * E i) := by
  rw [reactantMonomial_exp_neg, productMonomial_exp_neg, ← Real.exp_sub, sub_neg_eq_add]
  congr 1
  rw [← Finset.sum_union (disjoint_initialSet_finalSet R), initialSet_union_finalSet]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_reactionDomain, not_not] at hi
  simp [hi]

/-- Reactant monomials distribute over pointwise multiplication of concentrations. -/
theorem reactantMonomial_mul {N : ℕ} (R : Fin N → ℤ) (u v : Fin N → ℝ) :
    reactantMonomial R (fun i ↦ u i * v i) =
      reactantMonomial R u * reactantMonomial R v := by
  simp [reactantMonomial, mul_pow, Finset.prod_mul_distrib]

/-- Product monomials distribute over pointwise multiplication of concentrations. -/
theorem productMonomial_mul {N : ℕ} (R : Fin N → ℤ) (u v : Fin N → ℝ) :
    productMonomial R (fun i ↦ u i * v i) =
      productMonomial R u * productMonomial R v := by
  simp [productMonomial, mul_pow, Finset.prod_mul_distrib]

/-! ## Kinetic Systems and Bridge to `ODE.MassActionNetwork` -/

/-- A mass-action kinetic system $(\Omega, \mathcal{R}, \mathcal{K})$ on $\Omega = \mathrm{Fin}\,N$
with a nonempty finite set of nonzero reaction vectors $\mathcal{R} \subset \mathbb{Z}^N$ in which
every species participates, equipped with positive reaction rates $\mathcal{K} : \mathcal{R} \to
\mathbb{R}_+$. -/
@[ext]
structure KineticSystem (N : ℕ) where
  /-- Finite set of stoichiometric reaction vectors $\mathcal{R} \subset \mathbb{Z}^N$. -/
  reactions : Finset (Fin N → ℤ)
  /-- Reaction rate function $\mathcal{K} : (\mathrm{Fin}\,N \to \mathbb{Z}) \to \mathbb{R}$. -/
  rate : (Fin N → ℤ) → ℝ
  /-- At least one reaction is present ($r \ge 1$). -/
  reactions_nonempty : reactions.Nonempty
  /-- Every reaction vector is nonzero. -/
  ne_zero_of_mem : ∀ R ∈ reactions, R ≠ 0
  /-- Every species participates in at least one reaction. -/
  species_active : ∀ i : Fin N, ∃ R ∈ reactions, R i ≠ 0
  /-- Every reaction in $\mathcal{R}$ has strictly positive rate. -/
  rate_pos : ∀ R ∈ reactions, 0 < rate R

namespace KineticSystem

variable {N : ℕ} (S : KineticSystem N)

/-- Replace the reaction rate function of `S` by `K'` while keeping the chemical network
$(\Omega, \mathcal{R})$ fixed. -/
def withRate (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R) : KineticSystem N where
  reactions := S.reactions
  rate := K'
  reactions_nonempty := S.reactions_nonempty
  ne_zero_of_mem := S.ne_zero_of_mem
  species_active := S.species_active
  rate_pos := hK'

theorem withRate_def (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    S.withRate K' hK' =
      ⟨S.reactions, K', S.reactions_nonempty, S.ne_zero_of_mem, S.species_active, hK'⟩ := by
  rfl

@[simp]
theorem withRate_reactions (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').reactions = S.reactions := by rfl

@[simp]
theorem withRate_rate (K' : (Fin N → ℤ) → ℝ) (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').rate = K' := by rfl

/-- Euclidean distance $\|\mathcal{K}_1 - \mathcal{K}_2\|$ between two rate functions restricted
to the reaction set $\mathcal{R}$. -/
noncomputable def rateDist (K₁ K₂ : (Fin N → ℤ) → ℝ) : ℝ :=
  Real.sqrt (∑ R ∈ S.reactions, (K₁ R - K₂ R) ^ 2)

theorem rateDist_def (K₁ K₂ : (Fin N → ℤ) → ℝ) :
    S.rateDist K₁ K₂ = Real.sqrt (∑ R ∈ S.reactions, (K₁ R - K₂ R) ^ 2) := by rfl

@[simp]
theorem rateDist_self (K : (Fin N → ℤ) → ℝ) : S.rateDist K K = 0 := by
  simp [rateDist]

/-- Symmetry of the Euclidean distance between two rate functions. -/
theorem rateDist_comm (K₁ K₂ : (Fin N → ℤ) → ℝ) :
    S.rateDist K₁ K₂ = S.rateDist K₂ K₁ := by
  unfold rateDist
  congr 1
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  ring

/-- The rate distance is always nonnegative. -/
theorem rateDist_nonneg (K₁ K₂ : (Fin N → ℤ) → ℝ) : 0 ≤ S.rateDist K₁ K₂ :=
  Real.sqrt_nonneg _

/-- Uniform reaction-wise bound implies `S.rateDist K₁ K₂ < δ`. -/
theorem rateDist_lt_of_forall_abs_lt {K₁ K₂ : (Fin N → ℤ) → ℝ} {δ ε : ℝ} (hδ : 0 < δ)
    (hbound : ∀ R ∈ S.reactions, |K₁ R - K₂ R| ≤ ε)
    (hcard : (S.reactions.card : ℝ) * ε ^ 2 < δ ^ 2) :
    S.rateDist K₁ K₂ < δ := by
  rw [rateDist, Real.sqrt_lt' hδ]
  calc
    ∑ R ∈ S.reactions, (K₁ R - K₂ R) ^ 2
        ≤ ∑ _R ∈ S.reactions, ε ^ 2 := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          rw [← sq_abs (K₁ R - K₂ R)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbound R hR) 2
    _ = (S.reactions.card : ℝ) * ε ^ 2 := by simp
    _ < δ ^ 2 := hcard

/-- The mass-action ODE drift
$\sum_{R \in \mathcal{R}} \mathcal{K}(R)\, R \, \prod_{j \in I(R)} n_j^{-R(j)}$. -/
def drift (n : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ R ∈ S.reactions, S.rate R * (R i : ℝ) * reactantMonomial R n

theorem drift_def (n : Fin N → ℝ) :
    S.drift n = fun i ↦ ∑ R ∈ S.reactions, S.rate R * (R i : ℝ) * reactantMonomial R n := by
  rfl

@[simp]
theorem drift_apply (n : Fin N → ℝ) (i : Fin N) :
    S.drift n i = ∑ R ∈ S.reactions, S.rate R * (R i : ℝ) * reactantMonomial R n := by rfl

/-- Canonical embedding of a `KineticSystem` into `ODE.MassActionNetwork`, assigning each
reaction $R \in \mathcal{R}$ its reactant complex $i \mapsto (-R(i))_+$ and product complex
$i \mapsto (R(i))_+$. -/
def toMassActionNetwork :
    ODE.MassActionNetwork (Fin N) (S.reactions × Bool) S.reactions ℝ where
  complexMatrix i u := if u.2 then (u.1.1 i).toNat else (-u.1.1 i).toNat
  sourceComplex r := (r, false)
  targetComplex r := (r, true)
  rate r := S.rate r.1

/-- The embedded `ODE.MassActionNetwork` has strictly positive reaction rates. -/
theorem toMassActionNetwork_hasPosRates : S.toMassActionNetwork.HasPosRates :=
  fun r ↦ S.rate_pos r.1 r.2

/-- Stoichiometric vectors of `S.toMassActionNetwork` agree with the reaction vectors of `S`. -/
theorem toMassActionNetwork_stoichiometricVec (r : S.reactions) (i : Fin N) :
    S.toMassActionNetwork.stoichiometricVec r i = r.1 i := by
  change ((r.1 i).toNat : ℤ) - ((-r.1 i).toNat : ℤ) = r.1 i
  omega

/-- Real stoichiometric matrix entries of `S.toMassActionNetwork` equal `(r.1 i : ℝ)`. -/
theorem toMassActionNetwork_stoichiometricMatrixRing (r : S.reactions) (i : Fin N) :
    S.toMassActionNetwork.stoichiometricMatrixRing ℝ i r = (r.1 i : ℝ) := by
  have h1 := S.toMassActionNetwork_stoichiometricVec r i
  rw [ODE.MassActionNetwork.stoichiometricMatrixRing_apply]
  change ((r.1 i).toNat : ℝ) - ((-r.1 i).toNat : ℝ) = (r.1 i : ℝ)
  have h2 : ((r.1 i).toNat : ℤ) - ((-r.1 i).toNat : ℤ) = r.1 i := by omega
  exact_mod_cast h2

/-- Source complex monomials of `S.toMassActionNetwork` agree with `reactantMonomial`. -/
theorem toMassActionNetwork_complexMonomial_source (r : S.reactions) (n : Fin N → ℝ) :
    S.toMassActionNetwork.complexMonomial n (S.toMassActionNetwork.sourceComplex r) =
      reactantMonomial r.1 n := by
  rw [ODE.MassActionNetwork.complexMonomial_def, reactantMonomial_eq_prod_univ]
  rfl

/-- The mass-action drift of `S.toMassActionNetwork` agrees identically with `S.drift`. -/
theorem toMassActionNetwork_massActionDrift_eq (n : Fin N → ℝ) :
    S.toMassActionNetwork.massActionDrift n = S.drift n := by
  ext i
  rw [ODE.MassActionNetwork.massActionDrift_apply, drift_apply]
  rw [← Finset.sum_attach S.reactions
    (fun R ↦ S.rate R * (R i : ℝ) * reactantMonomial R n)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [toMassActionNetwork_stoichiometricMatrixRing,
    ODE.MassActionNetwork.massActionFlux_def,
    toMassActionNetwork_complexMonomial_source]
  change (r.1 i : ℝ) * (S.rate r.1 * reactantMonomial r.1 n) =
    S.rate r.1 * (r.1 i : ℝ) * reactantMonomial r.1 n
  ring

/-- The kinetic ODE drift `S.drift` is smooth ($C^\infty$) on $\mathbb{R}^N$. -/
theorem contDiff_drift : ContDiff ℝ (⊤ : WithTop ℕ∞) S.drift := by
  have h := S.toMassActionNetwork.contDiff_massActionDrift
  have heq : S.toMassActionNetwork.massActionDrift = S.drift :=
    funext S.toMassActionNetwork_massActionDrift_eq
  rwa [← heq]

/-- The kinetic ODE drift `S.drift` is continuous on $\mathbb{R}^N$. -/
theorem continuous_drift : Continuous S.drift :=
  S.contDiff_drift.continuous

/-- The kinetic ODE drift `S.drift` is locally Lipschitz on $\mathbb{R}^N$. -/
theorem locallyLipschitz_drift : LocallyLipschitz S.drift := by
  have h := S.toMassActionNetwork.locallyLipschitz_massActionDrift
  have heq : S.toMassActionNetwork.massActionDrift = S.drift :=
    funext S.toMassActionNetwork_massActionDrift_eq
  rwa [← heq]

/-- On the nonnegative orthant boundary `n i = 0`, the drift component `S.drift n i` is
nonnegative (quasi-positivity). -/
theorem drift_nonneg_of_coord_eq_zero {n : Fin N → ℝ} (hn : ∀ j, 0 ≤ n j) {i : Fin N}
    (hi : n i = 0) : 0 ≤ S.drift n i := by
  rw [← toMassActionNetwork_massActionDrift_eq]
  exact S.toMassActionNetwork.massActionDrift_nonneg_of_coord_eq_zero
    S.toMassActionNetwork_hasPosRates.hasNonnegRates hn hi

/-! ## Conservation Laws and Conservativeness -/

/-- The real stoichiometric subspace $\mathrm{span}_{\mathbb{R}}\{R : R \in \mathcal{R}\}$. -/
def stoichiometricSubspace : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ ((fun (R : Fin N → ℤ) (i : Fin N) ↦ (R i : ℝ)) '' (S.reactions : Set _))

theorem stoichiometricSubspace_def :
    S.stoichiometricSubspace =
      Submodule.span ℝ ((fun (R : Fin N → ℤ) (i : Fin N) ↦ (R i : ℝ)) '' (S.reactions : Set _)) :=
  by rfl

/-- The space $\mathcal{M} = \{m \in \mathbb{R}^N : m^T R = 0\ \forall R \in \mathcal{R}\}$ of
conservation laws of the chemical network $(\Omega, \mathcal{R})$. -/
def conservationSpace : Submodule ℝ (Fin N → ℝ) where
  carrier := {m | ∀ R ∈ S.reactions, m ⬝ᵥ (fun i ↦ (R i : ℝ)) = 0}
  add_mem' ha hb R hR := by
    rw [add_dotProduct, ha R hR, hb R hR, add_zero]
  zero_mem' R _ := by
    simp
  smul_mem' c x hx R hR := by
    rw [smul_dotProduct, hx R hR, smul_zero]

@[simp]
theorem mem_conservationSpace_iff {m : Fin N → ℝ} :
    m ∈ S.conservationSpace ↔ ∀ R ∈ S.reactions, m ⬝ᵥ (fun i ↦ (R i : ℝ)) = 0 :=
  Iff.rfl

@[simp]
theorem conservationSpace_withRate (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').conservationSpace = S.conservationSpace := by rfl

/-- A vector lies in `S.conservationSpace` iff it is a stoichiometric first integral of
`S.toMassActionNetwork`. -/
theorem mem_conservationSpace_iff_isStoichiometricFirstIntegral {m : Fin N → ℝ} :
    m ∈ S.conservationSpace ↔ S.toMassActionNetwork.IsStoichiometricFirstIntegral m := by
  rw [mem_conservationSpace_iff, ODE.MassActionNetwork.isStoichiometricFirstIntegral_def]
  constructor
  · intro hm r
    have h1 := hm r.1 r.2
    simp only [dotProduct] at h1 ⊢
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    rw [toMassActionNetwork_stoichiometricMatrixRing]
  · intro hm R hR
    have h1 := hm ⟨R, hR⟩
    simp only [dotProduct] at h1 ⊢
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    rw [toMassActionNetwork_stoichiometricMatrixRing]

/-- A vector lies in `S.conservationSpace` iff it is orthogonal to `S.stoichiometricSubspace`. -/
theorem mem_conservationSpace_iff_forall_mem_stoichiometricSubspace {m : Fin N → ℝ} :
    m ∈ S.conservationSpace ↔ ∀ v ∈ S.stoichiometricSubspace, m ⬝ᵥ v = 0 := by
  constructor
  · intro hm v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨R, hR, rfl⟩
      exact hm R hR
    · simp
    · intro x y _ _ hx hy
      rw [dotProduct_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [dotProduct_smul, hx, smul_zero]
  · intro hv R hR
    exact hv _ (Submodule.subset_span ⟨R, hR, rfl⟩)

/-- Every conservation law is orthogonal to the mass-action drift `S.drift n`. -/
theorem dotProduct_drift_eq_zero {m : Fin N → ℝ} (hm : m ∈ S.conservationSpace)
    (n : Fin N → ℝ) : m ⬝ᵥ S.drift n = 0 := by
  rw [← toMassActionNetwork_massActionDrift_eq]
  exact S.toMassActionNetwork.dotProduct_massActionDrift_eq_zero
    (S.mem_conservationSpace_iff_isStoichiometricFirstIntegral.mp hm) n

/-- The pointed convex cone $\mathcal{M}_+ = \mathcal{M} \cap \mathbb{R}_*^N$ of nonnegative
conservation laws. -/
def conservationCone : PointedCone ℝ (Fin N → ℝ) where
  carrier := {m | m ∈ S.conservationSpace ∧ ∀ i, 0 ≤ m i}
  add_mem' ha hb := ⟨S.conservationSpace.add_mem ha.1 hb.1, fun i ↦ add_nonneg (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨S.conservationSpace.zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' c _ hx :=
    ⟨S.conservationSpace.smul_mem (c : ℝ) hx.1, fun i ↦ mul_nonneg c.2 (hx.2 i)⟩

@[simp]
theorem mem_conservationCone_iff {m : Fin N → ℝ} :
    m ∈ S.conservationCone ↔ m ∈ S.conservationSpace ∧ ∀ i, 0 ≤ m i :=
  Iff.rfl

@[simp]
theorem conservationCone_withRate (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').conservationCone = S.conservationCone := by rfl

/-- A kinetic system is conservative if $\mathcal{M}_+ \cap \mathbb{R}_+^N \neq \emptyset$, i.e.
there exists a strictly positive conservation law. -/
def IsConservative : Prop :=
  ∃ m ∈ S.conservationSpace, ∀ i : Fin N, 0 < m i

theorem isConservative_def :
    S.IsConservative ↔ ∃ m ∈ S.conservationSpace, ∀ i : Fin N, 0 < m i := Iff.rfl

@[simp]
theorem isConservative_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').IsConservative ↔ S.IsConservative := Iff.rfl

/-! ## Bidirectional Systems, Reduced Reactions, and Net Fluxes -/

/-- A kinetic system is bidirectional if every reaction $R \in \mathcal{R}$ has its reverse
$-R \in \mathcal{R}$. -/
def IsBidirectional : Prop :=
  ∀ R ∈ S.reactions, -R ∈ S.reactions

theorem isBidirectional_def :
    S.IsBidirectional ↔ ∀ R ∈ S.reactions, -R ∈ S.reactions := Iff.rfl

@[simp]
theorem isBidirectional_withRate_iff (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').IsBidirectional ↔ S.IsBidirectional := Iff.rfl

/-- The reduced reaction set $\mathcal{R}_s \subset \mathcal{R}$ selecting one orientation from
each bidirectional pair $\{R, -R\}$ via $\min I(R) < \min F(R)$ (in `WithTop (Fin N)`) and
keeping all irreversible reactions. -/
def reducedReactions : Finset (Fin N → ℤ) :=
  S.reactions.filter fun R ↦ -R ∉ S.reactions ∨ (initialSet R).min < (finalSet R).min

theorem reducedReactions_def :
    S.reducedReactions =
      S.reactions.filter (fun R ↦ -R ∉ S.reactions ∨ (initialSet R).min < (finalSet R).min) := by
  rfl

@[simp]
theorem mem_reducedReactions_iff {R : Fin N → ℤ} :
    R ∈ S.reducedReactions ↔
      R ∈ S.reactions ∧ (-R ∉ S.reactions ∨ (initialSet R).min < (finalSet R).min) := by
  simp [reducedReactions]

/-- Every reduced reaction belongs to `S.reactions`. -/
theorem reducedReactions_subset : S.reducedReactions ⊆ S.reactions :=
  Finset.filter_subset _ _

@[simp]
theorem reducedReactions_withRate (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').reducedReactions = S.reducedReactions := by rfl

/-- The opposite vector `-R` cannot lie in `S.reducedReactions` when `R` does. -/
theorem neg_not_mem_reducedReactions_of_mem {R : Fin N → ℤ} (hR : R ∈ S.reducedReactions) :
    -R ∉ S.reducedReactions := by
  rw [mem_reducedReactions_iff] at hR ⊢
  rintro ⟨hneg, hcond⟩
  rcases hR.2 with hnot | hlt
  · exact hnot hneg
  · rcases hcond with hnot' | hlt'
    · rw [neg_neg] at hnot'
      exact hnot' hR.1
    · rw [initialSet_neg, finalSet_neg] at hlt'
      exact lt_asymm hlt hlt'

/-- The reduced reactions and their negatives are disjoint. -/
theorem disjoint_reducedReactions_neg :
    Disjoint S.reducedReactions (S.reducedReactions.image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro R hR hneg
  rw [Finset.mem_image] at hneg
  rcases hneg with ⟨R', hR', rfl⟩
  exact S.neg_not_mem_reducedReactions_of_mem hR' hR

/-- In a bidirectional system, every reaction or its negative belongs to `S.reducedReactions`. -/
theorem mem_reducedReactions_or_neg_mem (hbi : S.IsBidirectional) {R : Fin N → ℤ}
    (hR : R ∈ S.reactions) :
    R ∈ S.reducedReactions ∨ -R ∈ S.reducedReactions := by
  have hne := initialSet_min_ne_finalSet_min (S.ne_zero_of_mem R hR)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (by simp [hR, hlt])
  · refine Or.inr ?_
    rw [mem_reducedReactions_iff]
    refine ⟨hbi R hR, Or.inr ?_⟩
    simpa using hgt

/-- In a bidirectional system, `S.reducedReactions` and its negatives partition `S.reactions`. -/
theorem reducedReactions_union_neg (hbi : S.IsBidirectional) :
    S.reducedReactions ∪ S.reducedReactions.image Neg.neg = S.reactions := by
  ext R
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hR | ⟨R', hR', rfl⟩)
    · exact S.reducedReactions_subset hR
    · exact hbi R' (S.reducedReactions_subset hR')
  · intro hR
    rcases S.mem_reducedReactions_or_neg_mem hbi hR with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨-R, h2, neg_neg R⟩

/-- A bidirectional system has twice as many reactions as reduced reactions. -/
theorem two_mul_card_reducedReactions (hbi : S.IsBidirectional) :
    2 * S.reducedReactions.card = S.reactions.card := by
  rw [← S.reducedReactions_union_neg hbi,
    Finset.card_union_of_disjoint S.disjoint_reducedReactions_neg,
    Finset.card_image_of_injective _ neg_injective, two_mul]

/-- The net bidirectional reaction flux
$J_R(n) = \mathcal{K}(R)\prod_{j \in I(R)} n_j^{-R(j)} - \mathcal{K}(-R)\prod_{j \in F(R)}
n_j^{R(j)}$. -/
def reactionFlux (R : Fin N → ℤ) (n : Fin N → ℝ) : ℝ :=
  S.rate R * reactantMonomial R n - S.rate (-R) * productMonomial R n

theorem reactionFlux_def (R : Fin N → ℤ) (n : Fin N → ℝ) :
    S.reactionFlux R n =
      S.rate R * reactantMonomial R n - S.rate (-R) * productMonomial R n := by rfl

/-- Reversing a reaction negates its net flux. -/
theorem reactionFlux_neg (R : Fin N → ℤ) (n : Fin N → ℝ) :
    S.reactionFlux (-R) n = -S.reactionFlux R n := by
  simp [reactionFlux]

/-- The bidirectional flux form $\sum_{R \in \mathcal{R}_s} R\, J_R(n)$. -/
def fluxDrift (n : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ R ∈ S.reducedReactions, (R i : ℝ) * S.reactionFlux R n

theorem fluxDrift_def (n : Fin N → ℝ) :
    S.fluxDrift n = fun i ↦ ∑ R ∈ S.reducedReactions, (R i : ℝ) * S.reactionFlux R n := by rfl

@[simp]
theorem fluxDrift_apply (n : Fin N → ℝ) (i : Fin N) :
    S.fluxDrift n i = ∑ R ∈ S.reducedReactions, (R i : ℝ) * S.reactionFlux R n := by rfl

/-- For a bidirectional kinetic system, the bidirectional flux sum agrees identically with
`S.drift`. -/
theorem fluxDrift_eq_drift (hbi : S.IsBidirectional) (n : Fin N → ℝ) :
    S.fluxDrift n = S.drift n := by
  ext i
  rw [fluxDrift_apply, drift_apply, ← S.reducedReactions_union_neg hbi,
    Finset.sum_union S.disjoint_reducedReactions_neg,
    Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  simp only [reactionFlux, Pi.neg_apply, Int.cast_neg, reactantMonomial_neg]
  ring

/-! ## Detailed Balance, Energies, Steady States, and Closed Systems -/

/-- A bidirectional kinetic system satisfies the detailed balance property if there exists a
strictly positive concentration vector $\overline{N} \in \mathbb{R}_+^N$ balancing every
forward-backward pair in $\mathcal{R}_s$. -/
def SatisfiesDetailedBalance : Prop :=
  S.IsBidirectional ∧
    ∃ nbar : Fin N → ℝ, (∀ i, 0 < nbar i) ∧
      ∀ R ∈ S.reducedReactions,
        S.rate R * reactantMonomial R nbar = S.rate (-R) * productMonomial R nbar

theorem satisfiesDetailedBalance_def :
    S.SatisfiesDetailedBalance ↔
      S.IsBidirectional ∧
        ∃ nbar : Fin N → ℝ, (∀ i, 0 < nbar i) ∧
          ∀ R ∈ S.reducedReactions,
            S.rate R * reactantMonomial R nbar = S.rate (-R) * productMonomial R nbar :=
  Iff.rfl

/-- Detailed balance implies bidirectionality of the reaction network. -/
theorem SatisfiesDetailedBalance.isBidirectional (hdb : S.SatisfiesDetailedBalance) :
    S.IsBidirectional := hdb.1

/-- The reaction energy $\mathcal{E}(R) = \log(\mathcal{K}(-R) / \mathcal{K}(R))$. -/
noncomputable def reactionEnergy (R : Fin N → ℤ) : ℝ :=
  Real.log (S.rate (-R) / S.rate R)

theorem reactionEnergy_def (R : Fin N → ℤ) :
    S.reactionEnergy R = Real.log (S.rate (-R) / S.rate R) := by rfl

/-- Reversing a reaction negates its reaction energy. -/
theorem reactionEnergy_neg (R : Fin N → ℤ) :
    S.reactionEnergy (-R) = -S.reactionEnergy R := by
  rw [reactionEnergy, reactionEnergy, neg_neg, ← Real.log_inv, inv_div]

/-- A vector $E \in \mathbb{R}^N$ is an energy of the kinetic system if
$\mathcal{E}(R) = \sum_{i} R(i) E(i)$ for every $R \in \mathcal{R}_s$. -/
def IsEnergy (E : Fin N → ℝ) : Prop :=
  ∀ R ∈ S.reducedReactions, S.reactionEnergy R = ∑ i : Fin N, (R i : ℝ) * E i

theorem isEnergy_def (E : Fin N → ℝ) :
    S.IsEnergy E ↔ ∀ R ∈ S.reducedReactions,
      S.reactionEnergy R = ∑ i : Fin N, (R i : ℝ) * E i := Iff.rfl

/-- An energy vector `E` is characterized by the exponential rate ratio
$\mathcal{K}(-R) = \mathcal{K}(R) \exp(\sum_i R_i E_i)$ on $\mathcal{R}_s$. -/
theorem isEnergy_iff_rate_eq (hbi : S.IsBidirectional) (E : Fin N → ℝ) :
    S.IsEnergy E ↔
      ∀ R ∈ S.reducedReactions,
        S.rate (-R) = S.rate R * Real.exp (∑ i : Fin N, (R i : ℝ) * E i) := by
  constructor
  · intro hE R hR
    have hposR : 0 < S.rate R := S.rate_pos R (S.reducedReactions_subset hR)
    have hposNeg : 0 < S.rate (-R) := S.rate_pos (-R) (hbi R (S.reducedReactions_subset hR))
    have h1 := congrArg Real.exp (hE R hR)
    rw [reactionEnergy, Real.exp_log (div_pos hposNeg hposR)] at h1
    exact (div_eq_iff hposR.ne').mp h1 |>.trans (mul_comm _ _)
  · intro hrate R hR
    have hposR : 0 < S.rate R := S.rate_pos R (S.reducedReactions_subset hR)
    rw [reactionEnergy, hrate R hR, mul_div_cancel_left₀ _ hposR.ne', Real.log_exp]

/-- For a bidirectional system, an energy vector satisfies the reaction energy relation for every
reaction $R \in \mathcal{R}$. -/
theorem isEnergy_forall_reactions (hbi : S.IsBidirectional) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) {R : Fin N → ℤ} (hR : R ∈ S.reactions) :
    S.reactionEnergy R = ∑ i : Fin N, (R i : ℝ) * E i := by
  rcases S.mem_reducedReactions_or_neg_mem hbi hR with h1 | h2
  · exact hE R h1
  · have h := hE (-R) h2
    rw [S.reactionEnergy_neg R] at h
    have hsum : ∑ i : Fin N, ((-R) i : ℝ) * E i = -∑ i : Fin N, (R i : ℝ) * E i := by
      simp [Finset.sum_neg_distrib]
    rw [hsum] at h
    linarith

/-- A strictly positive steady state of the kinetic mass-action ODE drift `S.drift`. -/
def IsPositiveSteadyState (n : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 < n i) ∧ S.drift n = 0

theorem isPositiveSteadyState_def (n : Fin N → ℝ) :
    S.IsPositiveSteadyState n ↔ (∀ i : Fin N, 0 < n i) ∧ S.drift n = 0 := Iff.rfl

/-- A kinetic system is closed if it satisfies detailed balance, is conservative, and has no
source or sink reactions ($I(R) \neq \emptyset$ and $F(R) \neq \emptyset$ for all
$R \in \mathcal{R}$). -/
def IsClosed : Prop :=
  S.SatisfiesDetailedBalance ∧ S.IsConservative ∧
    ∀ R ∈ S.reactions, (initialSet R).Nonempty ∧ (finalSet R).Nonempty

theorem isClosed_def :
    S.IsClosed ↔
      S.SatisfiesDetailedBalance ∧ S.IsConservative ∧
        ∀ R ∈ S.reactions, (initialSet R).Nonempty ∧ (finalSet R).Nonempty := Iff.rfl

/-! ## Species Interaction Graph -/

/-- The undirected interaction graph $\mathcal{G}_\Omega$ whose vertices are the species
$\mathrm{Fin}\,N$ and whose edges join distinct species appearing together in some reaction. -/
def networkGraph : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ R ∈ S.reactions, R i * R j ≠ 0
  symm := ⟨fun _ _ ⟨hne, R, hR, hmul⟩ ↦ ⟨hne.symm, R, hR, by rwa [mul_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem networkGraph_adj_iff (i j : Fin N) :
    S.networkGraph.Adj i j ↔ i ≠ j ∧ ∃ R ∈ S.reactions, R i * R j ≠ 0 := by rfl

@[simp]
theorem networkGraph_withRate (K' : (Fin N → ℤ) → ℝ)
    (hK' : ∀ R ∈ S.reactions, 0 < K' R) :
    (S.withRate K' hK').networkGraph = S.networkGraph := by rfl

end KineticSystem

/-! ## Signals, Signalling Trajectories, and Adaptation -/

/-- A $C^1$ strictly positive signal concentration $f : [0, \infty) \to (0, \infty)$ satisfying
exponential logarithmic-derivative decay $\lvert \frac{d}{dt}\log f(t) \rvert < e^{-r t}$ for
some $r > 0$ and converging to a strictly positive limit $\overline{n}_1 > 0$ as $t \to \infty$. -/
def IsSignal (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Set.Ici 0) ∧
    (∀ t ≥ 0, 0 < f t) ∧
    (∃ r > 0, ∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) ∧
    ∃ nbar > 0, Tendsto f atTop (𝓝 nbar)

theorem isSignal_def (f : ℝ → ℝ) :
    IsSignal f ↔
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 < f t) ∧
        (∃ r > 0, ∀ t ≥ 0, |derivWithin f (Set.Ici 0) t / f t| < Real.exp (-r * t)) ∧
        ∃ nbar > 0, Tendsto f atTop (𝓝 nbar) := Iff.rfl

/-- An admissible signal is a signal `IsSignal f` having unit right derivative
$(f(t) - f(0)) / t \to 1$ as $t \to 0^+$. -/
def IsAdmissibleSignal (f : ℝ → ℝ) : Prop :=
  IsSignal f ∧ Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 1)

theorem isAdmissibleSignal_def (f : ℝ → ℝ) :
    IsAdmissibleSignal f ↔
      IsSignal f ∧ Tendsto (fun t ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 1) := Iff.rfl

namespace KineticSystem

variable {N : ℕ} [NeZero N] (S : KineticSystem N)

/-- A trajectory $n : [0, \infty) \to \mathbb{R}^N$ solves the signalling system ODE with
prescribed signal concentration $n_0(t) = f(t)$ on species `0 : Fin N` and mass-action evolution
$n_i'(t) = (S.\mathrm{drift}\,(n(t)))_i$ for $i \neq 0$. -/
def IsSignallingSolution (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn n (Set.Ici 0) ∧
    (∀ t ≥ 0, n t 0 = f t) ∧
    ∀ i : Fin N, i ≠ 0 → ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ n s i) (S.drift (n t) i) (Set.Ici 0) t

theorem isSignallingSolution_def (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ) :
    S.IsSignallingSolution f n ↔
      ContinuousOn n (Set.Ici 0) ∧
        (∀ t ≥ 0, n t 0 = f t) ∧
        ∀ i : Fin N, i ≠ 0 → ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ n s i) (S.drift (n t) i) (Set.Ici 0) t := Iff.rfl

/-- The external signal flux $J_1^F(t) = f'(t) - (S.\mathrm{drift}\,(n(t)))_0$ required to
maintain the prescribed concentration $n_0(t) = f(t)$ in the signalling system. -/
noncomputable def externalFlux (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  derivWithin f (Set.Ici 0) t - S.drift (n t) 0

theorem externalFlux_def (f : ℝ → ℝ) (n : ℝ → Fin N → ℝ) (t : ℝ) :
    S.externalFlux f n t = derivWithin f (Set.Ici 0) t - S.drift (n t) 0 := by rfl

/-- Exact adaptation of product `p ≠ 0` along a signalling trajectory `n`: starting from an
equilibrium $e^{-E_0}$ with $f(0) = e^{-E_0(0)}$, `n(t)` converges to a positive steady state
$N^*$ satisfying $N^*(p) = e^{-E_0(p)}$ while departing from $e^{-E_0(p)}$ at some $t > 0$. -/
def SatisfiesAdaptation (f : ℝ → ℝ) (E₀ : Fin N → ℝ) (n : ℝ → Fin N → ℝ) (p : Fin N) : Prop :=
  p ≠ 0 ∧ S.IsEnergy E₀ ∧ IsSignal f ∧ f 0 = Real.exp (-E₀ 0) ∧
    n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.IsSignallingSolution f n ∧
    (∃ Nstar : Fin N → ℝ, S.IsPositiveSteadyState Nstar ∧
      Tendsto n atTop (𝓝 Nstar) ∧ Nstar p = Real.exp (-E₀ p)) ∧
    ∃ t > 0, n t p ≠ Real.exp (-E₀ p)

theorem satisfiesAdaptation_def (f : ℝ → ℝ) (E₀ : Fin N → ℝ) (n : ℝ → Fin N → ℝ) (p : Fin N) :
    S.SatisfiesAdaptation f E₀ n p ↔
      p ≠ 0 ∧ S.IsEnergy E₀ ∧ IsSignal f ∧ f 0 = Real.exp (-E₀ 0) ∧
        n 0 = (fun i ↦ Real.exp (-E₀ i)) ∧ S.IsSignallingSolution f n ∧
        (∃ Nstar : Fin N → ℝ, S.IsPositiveSteadyState Nstar ∧
          Tendsto n atTop (𝓝 Nstar) ∧ Nstar p = Real.exp (-E₀ p)) ∧
        ∃ t > 0, n t p ≠ Real.exp (-E₀ p) := Iff.rfl

end KineticSystem

/-- Whenever $|n_p(t) - n_0(p)|$ is bounded above on $(0, \infty)$ (in particular, whenever
$n(t)$ converges as $t \to \infty$), transient departure $\exists t > 0, n_p(t) \neq n_0(p)$ is
equivalent to $\sup_{t > 0} |n_p(t) - n_0(p)| > 0$. -/
theorem exists_ne_iff_sSup_pos {N : ℕ} {n : ℝ → Fin N → ℝ} {c : ℝ} {p : Fin N}
    (hbdd : BddAbove (Set.image (fun t ↦ |n t p - c|) (Set.Ioi 0))) :
    (∃ t > 0, n t p ≠ c) ↔ 0 < sSup (Set.image (fun t ↦ |n t p - c|) (Set.Ioi 0)) := by
  constructor
  · rintro ⟨t, ht, hne⟩
    have hpos : 0 < |n t p - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact lt_of_lt_of_le hpos (le_csSup hbdd ⟨t, ht, rfl⟩)
  · intro hsup
    by_contra h
    push Not at h
    have hle : sSup (Set.image (fun t ↦ |n t p - c|) (Set.Ioi 0)) ≤ 0 := by
      refine csSup_le ⟨|n 1 p - c|, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [h t ht, sub_self, abs_zero]
    linarith

end Papers.arxiv_2502_17375
