module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chemical Reaction Networks, Mass-Action Kinetics, and Asymptotic Robustness

This module formalizes the foundational definitions and trajectory-invariance properties of
deterministic chemical reaction networks and general rational reaction systems from Sections 3
and 5.1 of Hong, Rojas La Luz, and Craciun, *Asymptotic Robustness in Biochemical Systems*
(`arXiv:2505.21900`), under standard Lean axioms, bridging directly to the canonical
`ODE.MassActionNetwork` carrier in `PaperLib.Analysis.ODE.MassAction`.

## Main declarations

- `ChemicalReactionNetwork`, `ChemicalReactionNetwork.Linked`,
  `ChemicalReactionNetwork.toSimpleGraph`, `ChemicalReactionNetwork.toMassActionNetwork`: finite
  simple directed graph representation of a chemical reaction network $G = (V, E)$ with $V
  \subseteq \mathbb{Z}_{\ge 0}^d$, its underlying undirected linkage graph, and canonical embedding
  into `ODE.MassActionNetwork`.
- `reactionVector`, `ChemicalReactionNetwork.stoichiometricSubspace`,
  `ChemicalReactionNetwork.stoichiometricCompatibilityClass`: reaction stoichiometry vectors
  $\nu' - \nu$, the stoichiometric subspace $S = \mathrm{span}\{\nu' - \nu : \nu \to \nu' \in E\}$,
  and affine stoichiometric compatibility classes $\mathbf{x}_0 + S$.
- `monomialRate`, `ChemicalReactionNetwork.massActionRHS`,
  `ChemicalReactionNetwork.IsMassActionSolution`,
  `ChemicalReactionNetwork.IsMassActionSolution.mem_stoichiometricCompatibilityClass`,
  `ChemicalReactionNetwork.isMassActionSolution_of_nonneg_rates`: deterministic mass-action
  kinetics $\frac{d\mathbf{x}}{dt} = \sum_i \kappa_i (\nu'_i - \nu_i)\mathbf{x}^{\nu_i}$,
  forward invariance of $\mathbb{R}^d_{\ge 0}$, and invariance of stoichiometric compatibility
  classes and orthogonal conservation laws via `ODE.MassActionNetwork`.
- `RationalReactionSystem`, `ChemicalReactionNetwork.toRationalReactionSystem`,
  `RationalReactionSystem.ofMassActionNetwork`, `RationalReactionSystem.IsPositiveEquilibrium`:
  general rational ODE reaction systems, canonical embeddings from mass-action networks, and
  positive steady states.
- `eUnit`, `RationalReactionSystem.IsConservationLaw`, `conservationSupport`,
  `RationalReactionSystem.IsPositiveConservationLaw`,
  `RationalReactionSystem.HasWellDefinedDoseResponseAt`,
  `RationalReactionSystem.HasWellDefinedDoseResponse`, `RationalReactionSystem.doseResponseVec`,
  `RationalReactionSystem.doseResponseCurve`, `RationalReactionSystem.AdmitsAACRAt`,
  `RationalReactionSystem.AdmitsPointwiseAACR`, `RationalReactionSystem.AdmitsUniformAACR`,
  `RationalReactionSystem.AdmitsACR`, `RationalReactionSystem.DivergesAt`,
  `RationalReactionSystem.ExtinctAt`: conservation laws, dose-response curves
  $\overline{X}_j(\lambda)$, asymptotic ACR (aACR), ACR, divergence, and extinction predicates.

## Source correspondence

From `main_arXiv_251031.tex`:
- Section 3: `ChemicalReactionNetwork`, `stoichiometricSubspace`,
  `stoichiometricCompatibilityClass`, `massActionRHS`, `IsMassActionSolution`, and trajectory
  invariance.
- Section 5.1: `RationalReactionSystem`, `IsConservationLaw`,
  `IsPositiveConservationLaw`, `HasWellDefinedDoseResponse`, `doseResponseCurve`,
  `AdmitsUniformAACR`, `AdmitsPointwiseAACR`, `AdmitsACR`, `DivergesAt`, and `ExtinctAt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2505_21900

/-! ### 1. Chemical reaction networks and linkage graphs -/

/-- A chemical reaction network with `d` species is a finite simple directed graph `(V, E)`
embedded in `ℕ^d` (`Fin d → ℕ`), where `complexes` is the finite vertex set `V`, `reactions` is
the finite directed edge set `E ⊆ V × V`, and `loopless` rules out self-loops `(ν, ν)`. -/
@[ext]
structure ChemicalReactionNetwork (d : ℕ) where
  /-- Finite set of vertex complexes `V ⊆ ℕ^d`. -/
  complexes : Finset (Fin d → ℕ)
  /-- Finite set of directed reactions `E ⊆ V × V`. -/
  reactions : Finset ((Fin d → ℕ) × (Fin d → ℕ))
  /-- Every reaction's source complex belongs to `complexes`. -/
  mem_complexes_source : ∀ e ∈ reactions, e.1 ∈ complexes
  /-- Every reaction's target complex belongs to `complexes`. -/
  mem_complexes_target : ∀ e ∈ reactions, e.2 ∈ complexes
  /-- No self-loop reactions `(ν, ν)` occur in `reactions`. -/
  loopless : ∀ e ∈ reactions, e.1 ≠ e.2

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
  ChemicalReactionNetwork.mem_complexes_target

theorem ChemicalReactionNetwork.mem_complexes_left {d : ℕ} (G : ChemicalReactionNetwork d)
    {u v : Fin d → ℕ} (h : (u, v) ∈ G.reactions) : u ∈ G.complexes :=
  G.mem_complexes_source (u, v) h

theorem ChemicalReactionNetwork.mem_complexes_right {d : ℕ} (G : ChemicalReactionNetwork d)
    {u v : Fin d → ℕ} (h : (u, v) ∈ G.reactions) : v ∈ G.complexes :=
  G.mem_complexes_target (u, v) h

/-- If `e` is a reaction of `G`, both its source and target complexes belong to `G.complexes`. -/
theorem ChemicalReactionNetwork.mem_complexes_of_mem_reactions {d : ℕ}
    (G : ChemicalReactionNetwork d) {e : (Fin d → ℕ) × (Fin d → ℕ)}
    (he : e ∈ G.reactions) : e.1 ∈ G.complexes ∧ e.2 ∈ G.complexes :=
  ⟨G.mem_complexes_source e he, G.mem_complexes_target e he⟩

/-- If `e ∈ G.reactions`, its source and target complexes are distinct. -/
theorem ChemicalReactionNetwork.ne_of_mem_reactions {d : ℕ}
    (G : ChemicalReactionNetwork d) {e : (Fin d → ℕ) × (Fin d → ℕ)}
    (he : e ∈ G.reactions) : e.1 ≠ e.2 :=
  G.loopless e he

/-- Underlying symmetric linkage relation between complexes in `Fin d → ℕ`: two complexes `u`
and `v` are linked in `G` if either `(u, v)` or `(v, u)` is a reaction of `G`. -/
def ChemicalReactionNetwork.Linked {d : ℕ} (G : ChemicalReactionNetwork d)
    (u v : Fin d → ℕ) : Prop :=
  (u, v) ∈ G.reactions ∨ (v, u) ∈ G.reactions

theorem ChemicalReactionNetwork.linked_def {d : ℕ} (G : ChemicalReactionNetwork d)
    (u v : Fin d → ℕ) : G.Linked u v ↔ (u, v) ∈ G.reactions ∨ (v, u) ∈ G.reactions := Iff.rfl

@[simp, grind =]
theorem ChemicalReactionNetwork.linked_iff {d : ℕ} (G : ChemicalReactionNetwork d)
    (u v : Fin d → ℕ) : G.Linked u v ↔ (u, v) ∈ G.reactions ∨ (v, u) ∈ G.reactions := Iff.rfl

instance {d : ℕ} (G : ChemicalReactionNetwork d) : DecidableRel G.Linked :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ G.reactions ∨ (v, u) ∈ G.reactions))

/-- The underlying undirected simple graph of a chemical reaction network `G` on `Fin d → ℕ`,
whose connected components are the linkage classes of `G`. -/
def ChemicalReactionNetwork.toSimpleGraph {d : ℕ} (G : ChemicalReactionNetwork d) :
    SimpleGraph (Fin d → ℕ) where
  Adj u v := G.Linked u v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> exact G.loopless (u, u) h rfl⟩

@[simp, grind =]
theorem ChemicalReactionNetwork.toSimpleGraph_adj {d : ℕ} (G : ChemicalReactionNetwork d)
    (u v : Fin d → ℕ) :
    G.toSimpleGraph.Adj u v ↔ (u, v) ∈ G.reactions ∨ (v, u) ∈ G.reactions := Iff.rfl

instance {d : ℕ} (G : ChemicalReactionNetwork d) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Linked u v))

/-! ### 2. Stoichiometric subspace and compatibility classes -/

/-- The reaction (stoichiometric) vector `ν' - ν ∈ ℝ^d` associated with a directed reaction
`e = (ν, ν')`. -/
def reactionVector {d : ℕ} (e : (Fin d → ℕ) × (Fin d → ℕ)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ (e.2 k : ℝ) - (e.1 k : ℝ)

theorem reactionVector_def {d : ℕ} (e : (Fin d → ℕ) × (Fin d → ℕ)) :
    reactionVector e =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ (e.2 k : ℝ) - (e.1 k : ℝ) := rfl

@[simp, grind =]
theorem reactionVector_apply {d : ℕ} (e : (Fin d → ℕ) × (Fin d → ℕ)) (k : Fin d) :
    reactionVector e k = (e.2 k : ℝ) - (e.1 k : ℝ) := rfl

/-- The stoichiometric subspace `S = span { ν' - ν : (ν, ν') ∈ G.reactions }` of a chemical
reaction network `G`. -/
def ChemicalReactionNetwork.stoichiometricSubspace {d : ℕ} (G : ChemicalReactionNetwork d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (reactionVector '' (G.reactions : Set _))

theorem ChemicalReactionNetwork.stoichiometricSubspace_def {d : ℕ}
    (G : ChemicalReactionNetwork d) :
    G.stoichiometricSubspace = Submodule.span ℝ (reactionVector '' (G.reactions : Set _)) := rfl

@[simp]
theorem ChemicalReactionNetwork.reactionVector_mem_stoichiometricSubspace {d : ℕ}
    (G : ChemicalReactionNetwork d) {e : (Fin d → ℕ) × (Fin d → ℕ)}
    (he : e ∈ G.reactions) : reactionVector e ∈ G.stoichiometricSubspace :=
  Submodule.subset_span ⟨e, he, rfl⟩

/-- The stoichiometric compatibility class of `G` containing `x₀`, defined as the affine
translate `{ x | x - x₀ ∈ G.stoichiometricSubspace }`. -/
def ChemicalReactionNetwork.stoichiometricCompatibilityClass {d : ℕ}
    (G : ChemicalReactionNetwork d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x | x - x₀ ∈ G.stoichiometricSubspace }

theorem ChemicalReactionNetwork.stoichiometricCompatibilityClass_def {d : ℕ}
    (G : ChemicalReactionNetwork d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    G.stoichiometricCompatibilityClass x₀ = { x | x - x₀ ∈ G.stoichiometricSubspace } := rfl

@[simp, grind =]
theorem ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff {d : ℕ}
    (G : ChemicalReactionNetwork d) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    x ∈ G.stoichiometricCompatibilityClass x₀ ↔ x - x₀ ∈ G.stoichiometricSubspace := Iff.rfl

theorem ChemicalReactionNetwork.stoichiometricCompatibilityClass_eq_vadd {d : ℕ}
    (G : ChemicalReactionNetwork d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    G.stoichiometricCompatibilityClass x₀ =
      x₀ +ᵥ (G.stoichiometricSubspace : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [mem_stoichiometricCompatibilityClass_iff, Set.mem_vadd_set, SetLike.mem_coe,
    vadd_eq_add]
  exact ⟨fun h ↦ ⟨x - x₀, h, add_sub_cancel x₀ x⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩

theorem ChemicalReactionNetwork.self_mem_stoichiometricCompatibilityClass {d : ℕ}
    (G : ChemicalReactionNetwork d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    x₀ ∈ G.stoichiometricCompatibilityClass x₀ := by simp [G.stoichiometricSubspace.zero_mem]

theorem ChemicalReactionNetwork.stoichiometricCompatibilityClass_eq_of_mem {d : ℕ}
    (G : ChemicalReactionNetwork d) {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (h : x₁ ∈ G.stoichiometricCompatibilityClass x₀) :
    G.stoichiometricCompatibilityClass x₁ = G.stoichiometricCompatibilityClass x₀ := by
  ext y
  rw [mem_stoichiometricCompatibilityClass_iff, mem_stoichiometricCompatibilityClass_iff]
  rw [mem_stoichiometricCompatibilityClass_iff] at h
  have hsub : y - x₀ = (y - x₁) + (x₁ - x₀) := by abel
  rw [hsub]
  exact ⟨fun hy ↦ G.stoichiometricSubspace.add_mem hy h,
    fun hy ↦ by simpa using G.stoichiometricSubspace.sub_mem hy h⟩

/-! ### 3. Mass-action kinetics and trajectory invariance -/

/-- The mass-action monomial rate `x^ν = ∏ k, (x k) ^ (ν k)` of complex `ν : Fin d → ℕ` at
concentration vector `x : EuclideanSpace ℝ (Fin d)`. -/
def monomialRate {d : ℕ} (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, x k ^ ν k

theorem monomialRate_def {d : ℕ} (ν : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    monomialRate ν x = ∏ k : Fin d, x k ^ ν k := rfl

@[simp]
theorem monomialRate_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    monomialRate 0 x = 1 := by simp [monomialRate]

@[simp]
theorem monomialRate_single {d : ℕ} (i : Fin d) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    monomialRate (Pi.single i m) x = x i ^ m := by
  have h : (∏ k : Fin d, x k ^ (Pi.single i m : Fin d → ℕ) k) =
      x i ^ (Pi.single i m : Fin d → ℕ) i :=
    Finset.prod_eq_single i (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, pow_zero])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  simpa [monomialRate_def] using h

theorem monomialRate_pos {d : ℕ} (ν : Fin d → ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, 0 < x k) : 0 < monomialRate ν x :=
  Finset.prod_pos fun k _ ↦ pow_pos (hx k) (ν k)

theorem monomialRate_nonneg {d : ℕ} (ν : Fin d → ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k, 0 ≤ x k) : 0 ≤ monomialRate ν x :=
  Finset.prod_nonneg fun k _ ↦ pow_nonneg (hx k) (ν k)

/-- The deterministic mass-action ODE vector field of `(G, κ)` evaluated at state `x`:
`∑ e ∈ G.reactions, (κ e * x ^ e.1) • reactionVector e`. -/
def ChemicalReactionNetwork.massActionRHS {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ e ∈ G.reactions, (κ e * monomialRate e.1 x) • reactionVector e

theorem ChemicalReactionNetwork.massActionRHS_def {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    G.massActionRHS κ x =
      ∑ e ∈ G.reactions, (κ e * monomialRate e.1 x) • reactionVector e := rfl

theorem ChemicalReactionNetwork.massActionRHS_apply {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    G.massActionRHS κ x k =
      ∑ e ∈ G.reactions, κ e * monomialRate e.1 x * ((e.2 k : ℝ) - (e.1 k : ℝ)) := by
  simp [massActionRHS, mul_assoc]

/-- Predicate asserting that `x : ℝ → EuclideanSpace ℝ (Fin d)` is a deterministic mass-action
trajectory of `(G, κ)` on `I`, staying in `ℝ^d_{≥ 0}` and satisfying `dx/dt = G.massActionRHS κ
(x t)` within `I`. -/
def ChemicalReactionNetwork.IsMassActionSolution {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ k, 0 ≤ x t k) ∧ (∀ t ∈ I, HasDerivWithinAt x (G.massActionRHS κ (x t)) I t)

theorem ChemicalReactionNetwork.isMassActionSolution_def {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    G.IsMassActionSolution κ x I ↔
      (∀ t ∈ I, ∀ k, 0 ≤ x t k) ∧
        (∀ t ∈ I, HasDerivWithinAt x (G.massActionRHS κ (x t)) I t) := Iff.rfl

theorem ChemicalReactionNetwork.isMassActionSolution_iff {d : ℕ} (G : ChemicalReactionNetwork d)
    (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) :
    G.IsMassActionSolution κ x I ↔
      (∀ t ∈ I, ∀ k, 0 ≤ x t k) ∧
        (∀ t ∈ I, HasDerivWithinAt x (G.massActionRHS κ (x t)) I t) := Iff.rfl

/-- Canonical `ODE.MassActionNetwork` on species `Fin d`, complexes `G.complexes`, and reactions
`G.reactions` induced by a rate assignment `κ`. -/
def ChemicalReactionNetwork.toMassActionNetwork {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) :
    ODE.MassActionNetwork (Fin d) G.complexes G.reactions R where
  complexMatrix := Matrix.of fun i u ↦ u.1 i
  sourceComplex e := ⟨e.1.1, G.mem_complexes_source e.1 e.2⟩
  targetComplex e := ⟨e.1.2, G.mem_complexes_target e.1 e.2⟩
  rate e := κ e.1

@[simp]
theorem ChemicalReactionNetwork.toMassActionNetwork_complexMatrix {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (i : Fin d) (u : G.complexes) :
    (G.toMassActionNetwork κ).complexMatrix i u = u.1 i := rfl

@[simp]
theorem ChemicalReactionNetwork.toMassActionNetwork_sourceComplex {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) (e : G.reactions) :
    ((G.toMassActionNetwork κ).sourceComplex e : Fin d → ℕ) = e.1.1 := rfl

@[simp]
theorem ChemicalReactionNetwork.toMassActionNetwork_targetComplex {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) (e : G.reactions) :
    ((G.toMassActionNetwork κ).targetComplex e : Fin d → ℕ) = e.1.2 := rfl

@[simp]
theorem ChemicalReactionNetwork.toMassActionNetwork_rate {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) (e : G.reactions) :
    (G.toMassActionNetwork κ).rate e = κ e.1 := rfl

theorem ChemicalReactionNetwork.toMassActionNetwork_hasDistinctComplexes {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) :
    (G.toMassActionNetwork κ).HasDistinctComplexes := fun _ _ huv ↦
  Subtype.ext (funext fun i ↦ congrFun huv i)

theorem ChemicalReactionNetwork.toMassActionNetwork_isLoopless {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R) :
    (G.toMassActionNetwork κ).IsLoopless := fun e heq ↦
  G.loopless e.1 e.2 (congrArg Subtype.val heq)

theorem ChemicalReactionNetwork.toMassActionNetwork_complexMonomial {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (x : EuclideanSpace ℝ (Fin d)) (u : G.complexes) :
    (G.toMassActionNetwork κ).complexMonomial (fun k ↦ x k) u = monomialRate u.1 x := rfl

theorem ChemicalReactionNetwork.toMassActionNetwork_stoichiometricMatrixRing {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (k : Fin d) (e : G.reactions) :
    (G.toMassActionNetwork κ).stoichiometricMatrixRing ℝ k e = reactionVector e.1 k := by
  simp [ODE.MassActionNetwork.stoichiometricMatrixRing_apply, reactionVector_apply]

theorem ChemicalReactionNetwork.toMassActionNetwork_massActionDrift_apply {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (G.toMassActionNetwork κ).massActionDrift (fun i ↦ x i) k = G.massActionRHS κ x k := by
  rw [ODE.MassActionNetwork.massActionDrift_apply, massActionRHS_apply,
    ← Finset.sum_coe_sort (s := G.reactions) fun e ↦
      κ e * monomialRate e.1 x * ((e.2 k : ℝ) - (e.1 k : ℝ))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change (G.toMassActionNetwork κ).stoichiometricMatrixRing ℝ k e *
    (G.toMassActionNetwork κ).massActionFlux (fun i ↦ x i) e = _
  rw [G.toMassActionNetwork_stoichiometricMatrixRing κ k e, reactionVector_apply,
    ODE.MassActionNetwork.massActionFlux_def, toMassActionNetwork_rate,
    toMassActionNetwork_complexMonomial, toMassActionNetwork_sourceComplex]
  ring

theorem ChemicalReactionNetwork.toMassActionNetwork_linkageGraph_adj {d : ℕ} {R : Type*}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (u v : G.complexes) :
    (G.toMassActionNetwork κ).linkageGraph.Adj u v ↔ G.toSimpleGraph.Adj u.1 v.1 := by
  rw [ODE.MassActionNetwork.linkageGraph_adj_iff, toSimpleGraph_adj]
  constructor
  · rintro ⟨_, e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · have hs' : e.1.1 = u.1 := congrArg Subtype.val hs
      have ht' : e.1.2 = v.1 := congrArg Subtype.val ht
      have he : (e.1.1, e.1.2) ∈ G.reactions := e.2
      rw [hs', ht'] at he
      exact Or.inl he
    · have hs' : e.1.1 = v.1 := congrArg Subtype.val hs
      have ht' : e.1.2 = u.1 := congrArg Subtype.val ht
      have he : (e.1.1, e.1.2) ∈ G.reactions := e.2
      rw [hs', ht'] at he
      exact Or.inr he
  · rintro (huv | hvu)
    · exact ⟨fun h ↦ G.loopless _ huv (congrArg Subtype.val h), ⟨(u.1, v.1), huv⟩,
        Or.inl ⟨Subtype.ext rfl, Subtype.ext rfl⟩⟩
    · exact ⟨fun h ↦ G.loopless _ hvu (congrArg Subtype.val h).symm, ⟨(v.1, u.1), hvu⟩,
        Or.inr ⟨Subtype.ext rfl, Subtype.ext rfl⟩⟩

theorem ChemicalReactionNetwork.mem_stoichiometricSubspace_iff_toMassActionNetwork {d : ℕ}
    {R : Type*} (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ G.stoichiometricSubspace ↔
      (fun k ↦ v k) ∈ (G.toMassActionNetwork κ).stoichiometricSubspace ℝ := by
  rw [stoichiometricSubspace_def, ODE.MassActionNetwork.stoichiometricSubspace_def]
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have himg : (fun k ↦ v k) = e.toLinearMap v := rfl
  have hmap : e.toLinearMap '' (reactionVector '' (G.reactions : Set _)) =
      Set.range fun j : G.reactions ↦ fun i ↦
        (G.toMassActionNetwork κ).stoichiometricMatrixRing ℝ i j := by
    ext f
    constructor
    · rintro ⟨_, ⟨rxn, hrxn, rfl⟩, rfl⟩
      refine ⟨⟨rxn, hrxn⟩, funext fun i ↦ ?_⟩
      exact G.toMassActionNetwork_stoichiometricMatrixRing κ i ⟨rxn, hrxn⟩
    · rintro ⟨rxn, rfl⟩
      refine ⟨reactionVector rxn.1, ⟨rxn.1, rxn.2, rfl⟩, funext fun i ↦ ?_⟩
      exact (G.toMassActionNetwork_stoichiometricMatrixRing κ i rxn).symm
  have hsub : Submodule.map e.toLinearMap
      (Submodule.span ℝ (reactionVector '' (G.reactions : Set _))) =
      Submodule.span ℝ (Set.range fun j : G.reactions ↦ fun i ↦
        (G.toMassActionNetwork κ).stoichiometricMatrixRing ℝ i j) := by
    rw [Submodule.map_span, hmap]
  rw [himg, ← hsub, Submodule.mem_map_equiv]
  rfl

theorem ChemicalReactionNetwork.mem_orthogonal_iff_isStoichiometricFirstIntegral {d : ℕ}
    {R : Type*} (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → R)
    (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ G.stoichiometricSubspaceᗮ ↔
      (G.toMassActionNetwork κ).IsStoichiometricFirstIntegral (fun k ↦ w k) := by
  rw [ODE.MassActionNetwork.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace,
    Submodule.mem_orthogonal]
  constructor
  · intro hw v hv
    let v' : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm v
    have hv' : v' ∈ G.stoichiometricSubspace :=
      (G.mem_stoichiometricSubspace_iff_toMassActionNetwork κ v').mpr hv
    simpa [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, v']
      using hw v' hv'
  · intro hw v hv
    have hwv := hw (fun k ↦ v k) ((G.mem_stoichiometricSubspace_iff_toMassActionNetwork κ v).mp hv)
    simpa [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hwv

/-- At every state `x`, the mass-action velocity `G.massActionRHS κ x` lies in the
stoichiometric subspace `G.stoichiometricSubspace`. -/
theorem ChemicalReactionNetwork.massActionRHS_mem_stoichiometricSubspace {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : G.massActionRHS κ x ∈ G.stoichiometricSubspace := by
  rw [massActionRHS_def]
  exact Submodule.sum_mem _
    fun e he ↦ Submodule.smul_mem _ _ (G.reactionVector_mem_stoichiometricSubspace he)

/-- Forward invariance of the nonnegative orthant via
`ODE.MassActionNetwork.nonneg_along_trajectory_on_Ici`: any differentiable mass-action trajectory
with nonnegative rate constants starting in `ℝ^d_{≥ 0}` remains nonnegative for all `t ≥ 0` and
forms an `IsMassActionSolution` on `[0, ∞)`. -/
theorem ChemicalReactionNetwork.isMassActionSolution_of_nonneg_rates {d : ℕ}
    {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    (hκ : ∀ e ∈ G.reactions, 0 ≤ κ e) {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx0 : ∀ k, 0 ≤ x 0 k)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (G.massActionRHS κ (x t)) (Set.Ici 0) t) :
    G.IsMassActionSolution κ x (Set.Ici 0) := by
  let M := G.toMassActionNetwork κ
  have hM_nonneg : M.HasNonnegRates := fun e ↦ hκ e.1 e.2
  have hx_cont : ContinuousOn (fun t k ↦ x t k) (Set.Ici 0) :=
    continuousOn_pi.mpr fun k t ht ↦
      (EuclideanSpace.proj k).continuous.continuousAt.comp_continuousWithinAt
        (hderiv t ht).continuousWithinAt
  have hx_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s k ↦ x s k)
      (M.massActionDrift (fun k ↦ x t k)) t := by
    intro t ht
    have hx_at : HasDerivAt x (G.massActionRHS κ (x t)) t :=
      (hderiv t ht.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht) Set.Ioi_subset_Ici_self)
    rw [hasDerivAt_pi]
    intro k
    rw [G.toMassActionNetwork_massActionDrift_apply κ (x t) k]
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hx_at
  exact ⟨fun t ht k ↦ M.nonneg_along_trajectory_on_Ici hM_nonneg hx_cont hx_deriv hx0 t ht k,
    hderiv⟩

private lemma inner_eq_of_mem_orthogonal_on_lt {d : ℕ}
    {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hx : G.IsMassActionSolution κ x I)
    (hI : Convex ℝ I) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ G.stoichiometricSubspaceᗮ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (hlt : t₀ < t₁) :
    ⟪w, x t₁⟫_ℝ = ⟪w, x t₀⟫_ℝ := by
  let M := G.toMassActionNetwork κ
  have hsub : Set.Icc t₀ t₁ ⊆ I := hI.ordConnected.out ht₀ ht₁
  have hx_cont : ContinuousOn (fun t k ↦ x t k) (Set.Icc t₀ t₁) :=
    continuousOn_pi.mpr fun k t ht ↦
      (EuclideanSpace.proj k).continuous.continuousAt.comp_continuousWithinAt
        ((hx.2 t (hsub ht)).continuousWithinAt.mono hsub)
  have hx_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (fun s k ↦ x s k)
      (M.massActionDrift (fun k ↦ x t k)) t := by
    intro t ht
    have hx_at : HasDerivAt x (G.massActionRHS κ (x t)) t :=
      (hx.2 t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Set.Ioo_subset_Icc_self.trans hsub))
    rw [hasDerivAt_pi]
    intro k
    rw [G.toMassActionNetwork_massActionDrift_apply κ (x t) k]
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hx_at
  have hw_int : M.IsStoichiometricFirstIntegral (fun k ↦ w k) :=
    (G.mem_orthogonal_iff_isStoichiometricFirstIntegral κ w).mp hw
  have hdot := M.dotProduct_eq_const_of_isStoichiometricFirstIntegral hw_int hx_cont hx_deriv
    t₁ ⟨hlt.le, le_rfl⟩
  simpa [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hdot

/-- Every vector `w` orthogonal to the stoichiometric subspace gives a conserved pairing
`⟪w, x t₁⟫_ℝ = ⟪w, x t₀⟫_ℝ` along any mass-action trajectory on a convex time set `I`,
delegated to `ODE.MassActionNetwork.dotProduct_eq_const_of_isStoichiometricFirstIntegral`. -/
theorem ChemicalReactionNetwork.IsMassActionSolution.inner_eq_of_mem_orthogonal_on {d : ℕ}
    {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} (hx : G.IsMassActionSolution κ x I)
    (hI : Convex ℝ I) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ G.stoichiometricSubspaceᗮ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) : ⟪w, x t₁⟫_ℝ = ⟪w, x t₀⟫_ℝ := by
  rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
  · exact inner_eq_of_mem_orthogonal_on_lt hx hI hw ht₀ ht₁ hlt
  · rfl
  · exact (inner_eq_of_mem_orthogonal_on_lt hx hI hw ht₁ ht₀ hgt).symm

/-- Every vector `w` orthogonal to the stoichiometric subspace gives a linear conserved quantity
`⟪w, x t⟫_ℝ = ⟪w, x 0⟫_ℝ` along any mass-action trajectory on `[0, ∞)`. -/
theorem ChemicalReactionNetwork.IsMassActionSolution.inner_eq_of_mem_orthogonal {d : ℕ}
    {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : G.IsMassActionSolution κ x (Set.Ici 0))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ G.stoichiometricSubspaceᗮ)
    {t : ℝ} (ht : 0 ≤ t) : ⟪w, x t⟫_ℝ = ⟪w, x 0⟫_ℝ :=
  hx.inner_eq_of_mem_orthogonal_on (convex_Ici 0) hw Set.self_mem_Ici ht

/-- Any mass-action trajectory `x` on `[0, ∞)` remains inside the stoichiometric compatibility
class `G.stoichiometricCompatibilityClass (x 0)` for all `t ≥ 0`. -/
theorem ChemicalReactionNetwork.IsMassActionSolution.mem_stoichiometricCompatibilityClass
    {d : ℕ} {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : G.IsMassActionSolution κ x (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ G.stoichiometricCompatibilityClass (x 0) := by
  rw [mem_stoichiometricCompatibilityClass_iff,
    ← Submodule.orthogonal_orthogonal G.stoichiometricSubspace, Submodule.mem_orthogonal]
  intro w hw; rw [inner_sub_right, hx.inner_eq_of_mem_orthogonal hw ht, sub_self]

/-! ### 4. General rational reaction systems -/

/-- A general rational reaction system on `n` species with polynomial numerators `num`,
polynomial denominators `den`, and stoichiometric subspace `stoichSubspace`. -/
@[ext]
structure RationalReactionSystem (n : ℕ) where
  /-- Numerator polynomial `num k` of the `k`-th ODE right-hand side. -/
  num : Fin n → MvPolynomial (Fin n) ℝ
  /-- Denominator polynomial `den k` of the `k`-th ODE right-hand side. -/
  den : Fin n → MvPolynomial (Fin n) ℝ
  /-- Stoichiometric subspace `S ⊆ ℝ^n` constraining admissible state changes. -/
  stoichSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin n))

/-- Canonical embedding of a chemical reaction network `G` with rate constants `κ` as a
rational reaction system with unit denominators `den _ = 1`. -/
noncomputable def ChemicalReactionNetwork.toRationalReactionSystem {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    RationalReactionSystem d where
  num k := ∑ e ∈ G.reactions,
    MvPolynomial.C (κ e * ((e.2 k : ℝ) - (e.1 k : ℝ))) *
      ∏ j : Fin d, MvPolynomial.X j ^ e.1 j
  den _ := 1
  stoichSubspace := G.stoichiometricSubspace

theorem ChemicalReactionNetwork.toRationalReactionSystem_def {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    G.toRationalReactionSystem κ =
      { num := fun k ↦ ∑ e ∈ G.reactions,
          MvPolynomial.C (κ e * ((e.2 k : ℝ) - (e.1 k : ℝ))) *
            ∏ j : Fin d, MvPolynomial.X j ^ e.1 j
        den := fun _ ↦ 1
        stoichSubspace := G.stoichiometricSubspace } := rfl

@[simp]
theorem ChemicalReactionNetwork.toRationalReactionSystem_num {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (k : Fin d) :
    (G.toRationalReactionSystem κ).num k = ∑ e ∈ G.reactions,
      MvPolynomial.C (κ e * ((e.2 k : ℝ) - (e.1 k : ℝ))) *
        ∏ j : Fin d, MvPolynomial.X j ^ e.1 j := rfl

@[simp]
theorem ChemicalReactionNetwork.toRationalReactionSystem_den {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (k : Fin d) :
    (G.toRationalReactionSystem κ).den k = 1 := rfl

@[simp]
theorem ChemicalReactionNetwork.toRationalReactionSystem_stoichSubspace {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    (G.toRationalReactionSystem κ).stoichSubspace = G.stoichiometricSubspace := rfl

theorem ChemicalReactionNetwork.eval_toRationalReactionSystem_num {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    MvPolynomial.eval x ((G.toRationalReactionSystem κ).num k) = G.massActionRHS κ x k := by
  simp only [toRationalReactionSystem_num, map_sum, map_mul, MvPolynomial.eval_C,
    map_prod, map_pow, MvPolynomial.eval_X, massActionRHS_apply, monomialRate]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

theorem ChemicalReactionNetwork.eval_toRationalReactionSystem_den {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    MvPolynomial.eval x ((G.toRationalReactionSystem κ).den k) = 1 := by simp

/-- The stoichiometric compatibility class `{ x | x - x₀ ∈ sys.stoichSubspace }` of a rational
reaction system `sys` containing `x₀`. -/
def RationalReactionSystem.stoichiometricCompatibilityClass {n : ℕ}
    (sys : RationalReactionSystem n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { x | x - x₀ ∈ sys.stoichSubspace }

theorem RationalReactionSystem.stoichiometricCompatibilityClass_def {n : ℕ}
    (sys : RationalReactionSystem n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.stoichiometricCompatibilityClass x₀ = { x | x - x₀ ∈ sys.stoichSubspace } := rfl

@[simp, grind =]
theorem RationalReactionSystem.mem_stoichiometricCompatibilityClass_iff {n : ℕ}
    (sys : RationalReactionSystem n) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    x ∈ sys.stoichiometricCompatibilityClass x₀ ↔ x - x₀ ∈ sys.stoichSubspace := Iff.rfl

theorem RationalReactionSystem.stoichiometricCompatibilityClass_eq_vadd {n : ℕ}
    (sys : RationalReactionSystem n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.stoichiometricCompatibilityClass x₀ =
      x₀ +ᵥ (sys.stoichSubspace : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  simp only [mem_stoichiometricCompatibilityClass_iff, Set.mem_vadd_set, SetLike.mem_coe,
    vadd_eq_add]
  exact ⟨fun h ↦ ⟨x - x₀, h, add_sub_cancel x₀ x⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩

theorem RationalReactionSystem.self_mem_stoichiometricCompatibilityClass {n : ℕ}
    (sys : RationalReactionSystem n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ sys.stoichiometricCompatibilityClass x₀ := by simp [sys.stoichSubspace.zero_mem]

theorem RationalReactionSystem.stoichiometricCompatibilityClass_eq_of_mem {n : ℕ}
    (sys : RationalReactionSystem n) {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (h : x₁ ∈ sys.stoichiometricCompatibilityClass x₀) :
    sys.stoichiometricCompatibilityClass x₁ = sys.stoichiometricCompatibilityClass x₀ := by
  ext y
  rw [mem_stoichiometricCompatibilityClass_iff, mem_stoichiometricCompatibilityClass_iff]
  rw [mem_stoichiometricCompatibilityClass_iff] at h
  have hsub : y - x₀ = (y - x₁) + (x₁ - x₀) := by abel
  rw [hsub]
  exact ⟨fun hy ↦ sys.stoichSubspace.add_mem hy h,
    fun hy ↦ by simpa using sys.stoichSubspace.sub_mem hy h⟩

@[simp]
theorem ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass
    {d : ℕ} (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (G.toRationalReactionSystem κ).stoichiometricCompatibilityClass x₀ =
      G.stoichiometricCompatibilityClass x₀ := rfl

/-- A vector `x ∈ ℝ^n` is a positive equilibrium of `sys` if every coordinate `x k` is
strictly positive, no denominator `sys.den k` vanishes at `x`, and every numerator `sys.num k`
vanishes at `x`. -/
def RationalReactionSystem.IsPositiveEquilibrium {n : ℕ}
    (sys : RationalReactionSystem n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k, 0 < x k) ∧ (∀ k, MvPolynomial.eval x (sys.den k) ≠ 0) ∧
    (∀ k, MvPolynomial.eval x (sys.num k) = 0)

theorem RationalReactionSystem.isPositiveEquilibrium_def {n : ℕ}
    (sys : RationalReactionSystem n) (x : EuclideanSpace ℝ (Fin n)) :
    sys.IsPositiveEquilibrium x ↔ (∀ k, 0 < x k) ∧
      (∀ k, MvPolynomial.eval x (sys.den k) ≠ 0) ∧
      (∀ k, MvPolynomial.eval x (sys.num k) = 0) := Iff.rfl

theorem RationalReactionSystem.isPositiveEquilibrium_iff {n : ℕ}
    (sys : RationalReactionSystem n) (x : EuclideanSpace ℝ (Fin n)) :
    sys.IsPositiveEquilibrium x ↔ (∀ k, 0 < x k) ∧
      (∀ k, MvPolynomial.eval x (sys.den k) ≠ 0) ∧
      (∀ k, MvPolynomial.eval x (sys.num k) = 0) := Iff.rfl

theorem ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff
    {d : ℕ} (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (G.toRationalReactionSystem κ).IsPositiveEquilibrium x ↔
      (∀ k, 0 < x k) ∧ G.massActionRHS κ x = 0 := by
  simp only [RationalReactionSystem.isPositiveEquilibrium_iff,
    eval_toRationalReactionSystem_den, ne_eq, one_ne_zero, not_false_eq_true, implies_true,
    eval_toRationalReactionSystem_num, true_and]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ PiLp.ext h, fun h k ↦ by simp [h]⟩

/-- Canonical rational reaction system induced by an upstream `ODE.MassActionNetwork (Fin n) κ ρ
ℝ`, using `M.massActionDriftPoly`, unit denominators, and `M.stoichiometricSubspace ℝ`. -/
noncomputable def RationalReactionSystem.ofMassActionNetwork {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) : RationalReactionSystem n where
  num := M.massActionDriftPoly
  den _ := 1
  stoichSubspace :=
    (M.stoichiometricSubspace ℝ).comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

theorem RationalReactionSystem.ofMassActionNetwork_def {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) :
    RationalReactionSystem.ofMassActionNetwork M =
      { num := M.massActionDriftPoly
        den := fun _ ↦ 1
        stoichSubspace :=
          (M.stoichiometricSubspace ℝ).comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap } :=
  rfl

@[simp]
theorem RationalReactionSystem.ofMassActionNetwork_num {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) (k : Fin n) :
    (RationalReactionSystem.ofMassActionNetwork M).num k = M.massActionDriftPoly k := rfl

@[simp]
theorem RationalReactionSystem.ofMassActionNetwork_den {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) (k : Fin n) :
    (RationalReactionSystem.ofMassActionNetwork M).den k = 1 := rfl

@[simp]
theorem RationalReactionSystem.ofMassActionNetwork_stoichSubspace {n : ℕ} {κ ρ : Type*}
    [Fintype ρ] (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) :
    (RationalReactionSystem.ofMassActionNetwork M).stoichSubspace =
      (M.stoichiometricSubspace ℝ).comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap := rfl

theorem RationalReactionSystem.eval_ofMassActionNetwork_num {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    MvPolynomial.eval x ((RationalReactionSystem.ofMassActionNetwork M).num k) =
      M.massActionDrift (fun i ↦ x i) k := by
  exact M.eval_massActionDriftPoly_apply (fun i ↦ x i) k

theorem RationalReactionSystem.isPositiveEquilibrium_ofMassActionNetwork_iff {n : ℕ}
    {κ ρ : Type*} [Fintype ρ] (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (RationalReactionSystem.ofMassActionNetwork M).IsPositiveEquilibrium x ↔
      (∀ k, 0 < x k) ∧ M.massActionDrift (fun i ↦ x i) = 0 := by
  simp only [RationalReactionSystem.isPositiveEquilibrium_iff, ofMassActionNetwork_den,
    map_one, ne_eq, one_ne_zero, not_false_eq_true, implies_true, ofMassActionNetwork_num,
    ODE.MassActionNetwork.eval_massActionDriftPoly_apply, true_and]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩

/-- Exact equality of rational reaction systems induced via `ODE.MassActionNetwork` and via
`ChemicalReactionNetwork.toRationalReactionSystem`. -/
theorem RationalReactionSystem.ofMassActionNetwork_toMassActionNetwork {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    RationalReactionSystem.ofMassActionNetwork (G.toMassActionNetwork κ) =
      G.toRationalReactionSystem κ := by
  refine RationalReactionSystem.ext (funext fun k ↦ ?_) rfl (Submodule.ext fun v ↦ ?_)
  · simp only [ofMassActionNetwork_num, ODE.MassActionNetwork.massActionDriftPoly_apply,
      ODE.MassActionNetwork.massActionFluxPoly_def, ODE.MassActionNetwork.complexMonomialPoly_def,
      ChemicalReactionNetwork.toRationalReactionSystem_num]
    rw [← Finset.sum_coe_sort (s := G.reactions) fun e ↦
      MvPolynomial.C (κ e * ((e.2 k : ℝ) - (e.1 k : ℝ))) * ∏ j : Fin d, MvPolynomial.X j ^ e.1 j]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change MvPolynomial.C ((G.toMassActionNetwork κ).stoichiometricMatrixRing ℝ k e) *
      (MvPolynomial.C ((G.toMassActionNetwork κ).rate e) *
        ∏ i : Fin d, MvPolynomial.X i ^
          ((G.toMassActionNetwork κ).complexMatrix i
            ((G.toMassActionNetwork κ).sourceComplex e))) = _
    have hpow : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^
        ((G.toMassActionNetwork κ).complexMatrix i
          ((G.toMassActionNetwork κ).sourceComplex e))) =
        ∏ j : Fin d, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ e.1.1 j :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [G.toMassActionNetwork_stoichiometricMatrixRing κ k e, reactionVector_apply,
      ChemicalReactionNetwork.toMassActionNetwork_rate, hpow, map_mul]
    ring
  · rw [ofMassActionNetwork_stoichSubspace,
      ChemicalReactionNetwork.toRationalReactionSystem_stoichSubspace, Submodule.mem_comap]
    exact (G.mem_stoichiometricSubspace_iff_toMassActionNetwork κ v).symm

/-! ### 5. Conservation laws, dose-response curves, aACR, ACR, divergence, and extinction -/

/-- The `i`-th standard basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eUnit {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

theorem eUnit_def {n : ℕ} (i : Fin n) : eUnit i = EuclideanSpace.single i 1 := rfl

@[simp]
theorem eUnit_apply {n : ℕ} (i k : Fin n) : eUnit i k = if k = i then 1 else 0 := by simp [eUnit]

@[simp]
theorem inner_eUnit_right {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪α, eUnit i⟫_ℝ = α i := by simp [eUnit, EuclideanSpace.inner_single_right]

@[simp]
theorem inner_eUnit_left {n : ℕ} (i : Fin n) (α : EuclideanSpace ℝ (Fin n)) :
    ⟪eUnit i, α⟫_ℝ = α i := by simp [eUnit, EuclideanSpace.inner_single_left]

/-- A vector `α ∈ ℝ^n` is a linear conservation law of `sys` if `α` lies in the orthogonal
complement of `sys.stoichSubspace`. -/
def RationalReactionSystem.IsConservationLaw {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) : Prop :=
  α ∈ sys.stoichSubspaceᗮ

theorem RationalReactionSystem.isConservationLaw_def {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) :
    sys.IsConservationLaw α ↔ α ∈ sys.stoichSubspaceᗮ := Iff.rfl

@[simp, grind =]
theorem RationalReactionSystem.isConservationLaw_iff {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) :
    sys.IsConservationLaw α ↔ α ∈ sys.stoichSubspaceᗮ := Iff.rfl

theorem RationalReactionSystem.isConservationLaw_iff_inner_eq_zero {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) :
    sys.IsConservationLaw α ↔ ∀ v ∈ sys.stoichSubspace, ⟪α, v⟫_ℝ = 0 := by
  rw [isConservationLaw_iff, Submodule.mem_orthogonal]
  exact forall₂_congr fun v _ ↦ by rw [real_inner_comm]

theorem RationalReactionSystem.isConservationLaw_ofMassActionNetwork_iff {n : ℕ}
    {κ ρ : Type*} [Fintype ρ] (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    (RationalReactionSystem.ofMassActionNetwork M).IsConservationLaw α ↔
      M.IsStoichiometricFirstIntegral (fun k ↦ α k) := by
  rw [isConservationLaw_iff_inner_eq_zero,
    ODE.MassActionNetwork.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace]
  constructor
  · intro h v hv
    let v' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm v
    have hv' : v' ∈ (RationalReactionSystem.ofMassActionNetwork M).stoichSubspace := by
      rw [ofMassActionNetwork_stoichSubspace, Submodule.mem_comap]
      exact hv
    simpa [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, v']
      using h v' hv'
  · intro h v hv
    rw [ofMassActionNetwork_stoichSubspace, Submodule.mem_comap] at hv
    have hw := h ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) v) hv
    simpa [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hw

theorem ChemicalReactionNetwork.isStoichiometricFirstIntegral_toMassActionNetwork_iff {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) :
    (G.toMassActionNetwork κ).IsStoichiometricFirstIntegral (fun k ↦ α k) ↔
      (G.toRationalReactionSystem κ).IsConservationLaw α := by
  rw [RationalReactionSystem.isConservationLaw_iff,
    ChemicalReactionNetwork.toRationalReactionSystem_stoichSubspace,
    G.mem_orthogonal_iff_isStoichiometricFirstIntegral κ α]

theorem ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) :
    (G.toRationalReactionSystem κ).IsConservationLaw α ↔
      ∀ e ∈ G.reactions, ⟪α, reactionVector e⟫_ℝ = 0 := by
  rw [RationalReactionSystem.isConservationLaw_iff_inner_eq_zero]
  simp only [toRationalReactionSystem_stoichSubspace, stoichiometricSubspace_def]
  constructor
  · intro h e he; exact h (reactionVector e) (Submodule.subset_span ⟨e, he, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem u hu => rcases hu with ⟨e, he, rfl⟩; exact h e he
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_right, hu, mul_zero]

theorem ChemicalReactionNetwork.IsMassActionSolution.inner_eq_of_isConservationLaw {d : ℕ}
    {G : ChemicalReactionNetwork d} {κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : G.IsMassActionSolution κ x (Set.Ici 0))
    {α : EuclideanSpace ℝ (Fin d)} (hα : (G.toRationalReactionSystem κ).IsConservationLaw α)
    {t : ℝ} (ht : 0 ≤ t) : ⟪α, x t⟫_ℝ = ⟪α, x 0⟫_ℝ :=
  hx.inner_eq_of_mem_orthogonal hα ht

/-- The support `{ k : Fin n | 0 < α k }` of a nonnegative conservation-law vector `α`. -/
noncomputable def conservationSupport {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ 0 < α k

theorem conservationSupport_def {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    conservationSupport α = Finset.univ.filter fun k ↦ 0 < α k := rfl

@[simp, grind =]
theorem mem_conservationSupport_iff {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    k ∈ conservationSupport α ↔ 0 < α k := by simp [conservationSupport]

theorem notMem_conservationSupport_iff {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    k ∉ conservationSupport α ↔ α k ≤ 0 := by simp [conservationSupport]

theorem eq_zero_of_notMem_conservationSupport {n : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    (hnonneg : ∀ k, 0 ≤ α k) {k : Fin n} (hk : k ∉ conservationSupport α) : α k = 0 :=
  le_antisymm ((notMem_conservationSupport_iff α k).mp hk) (hnonneg k)

/-- A conservation law `α` is a positive conservation law if `α` is nonzero and entrywise
nonnegative. -/
def RationalReactionSystem.IsPositiveConservationLaw {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) : Prop :=
  sys.IsConservationLaw α ∧ (∀ k, 0 ≤ α k) ∧ α ≠ 0

theorem RationalReactionSystem.isPositiveConservationLaw_def {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) :
    sys.IsPositiveConservationLaw α ↔
      sys.IsConservationLaw α ∧ (∀ k, 0 ≤ α k) ∧ α ≠ 0 := Iff.rfl

theorem RationalReactionSystem.isPositiveConservationLaw_iff {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n)) :
    sys.IsPositiveConservationLaw α ↔
      sys.IsConservationLaw α ∧ (∀ k, 0 ≤ α k) ∧ α ≠ 0 := Iff.rfl

/-- Every positive conservation law has nonempty support. -/
theorem conservationSupport_nonempty_of_isPositiveConservationLaw {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) : (conservationSupport α).Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  apply hα.2.2; ext k
  exact eq_zero_of_notMem_conservationSupport hα.2.1 (by simp [hempty])

/-- Any conservation law takes the same inner product on all elements of a stoichiometric
compatibility class. -/
theorem inner_eq_of_mem_stoichiometricCompatibilityClass {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsConservationLaw α) {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sys.stoichiometricCompatibilityClass x₀) : ⟪α, x⟫_ℝ = ⟪α, x₀⟫_ℝ := by
  rw [RationalReactionSystem.mem_stoichiometricCompatibilityClass_iff] at hx
  have hzero : ⟪α, x - x₀⟫_ℝ = 0 :=
    (sys.isConservationLaw_iff_inner_eq_zero α).mp hα (x - x₀) hx
  rwa [inner_sub_right, sub_eq_zero] at hzero

/-- For any entrywise nonnegative vector `α`, the inner product `⟪α, x⟫_ℝ` equals the sum over
`conservationSupport α`. -/
theorem inner_eq_sum_conservationSupport {n : ℕ} {α : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ k, 0 ≤ α k) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪α, x⟫_ℝ = ∑ k ∈ conservationSupport α, α k * x k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
    simp [eq_zero_of_notMem_conservationSupport hα hk]).symm

theorem inner_pos_of_isPositiveConservationLaw {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k, 0 < x k) : 0 < ⟪α, x⟫_ℝ := by
  rw [inner_eq_sum_conservationSupport hα.2.1]
  obtain ⟨j, hj⟩ := conservationSupport_nonempty_of_isPositiveConservationLaw hα
  refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨j, hj, ?_⟩
  · exact mul_nonneg (le_of_lt ((mem_conservationSupport_iff α k).mp hk)) (le_of_lt (hx k))
  · exact mul_pos ((mem_conservationSupport_iff α j).mp hj) (hx j)

/-- A rational reaction system `sys` has well-defined dose-response curves for input species
`i` at baseline state `x₀` if for all sufficiently large `lam`, there exists a unique positive
equilibrium in the stoichiometric compatibility class of `x₀ + lam • eUnit i`. -/
def RationalReactionSystem.HasWellDefinedDoseResponseAt {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam₀ : ℝ, ∀ lam > lam₀, ∃! x : EuclideanSpace ℝ (Fin n),
    sys.IsPositiveEquilibrium x ∧
      x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)

theorem RationalReactionSystem.hasWellDefinedDoseResponseAt_def {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.HasWellDefinedDoseResponseAt i x₀ ↔ ∃ lam₀ : ℝ, ∀ lam > lam₀,
      ∃! x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
        x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) := Iff.rfl

theorem RationalReactionSystem.hasWellDefinedDoseResponseAt_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.HasWellDefinedDoseResponseAt i x₀ ↔ ∃ lam₀ : ℝ, ∀ lam > lam₀,
      ∃! x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
        x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) := Iff.rfl

/-- A rational reaction system `sys` has well-defined dose-response curves for input species
`i` if `sys.HasWellDefinedDoseResponseAt i x₀` holds for every positive baseline state
`x₀ ∈ ℝ^n_{> 0}`. -/
def RationalReactionSystem.HasWellDefinedDoseResponse {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) → sys.HasWellDefinedDoseResponseAt i x₀

theorem RationalReactionSystem.hasWellDefinedDoseResponse_def {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) :
    sys.HasWellDefinedDoseResponse i ↔ ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
      sys.HasWellDefinedDoseResponseAt i x₀ := Iff.rfl

theorem RationalReactionSystem.hasWellDefinedDoseResponse_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) :
    sys.HasWellDefinedDoseResponse i ↔ ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
      sys.HasWellDefinedDoseResponseAt i x₀ := Iff.rfl

/-- The steady-state concentration vector `x̄(lam)` in the stoichiometric compatibility class
of `x₀ + lam • eUnit i` when a positive equilibrium exists there (and `0` otherwise). -/
noncomputable def RationalReactionSystem.doseResponseVec {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
      x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)
    then Classical.choose h else 0

theorem RationalReactionSystem.doseResponseVec_def {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) :
    sys.doseResponseVec i x₀ lam = by
      classical
      exact if h : ∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
          x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)
        then Classical.choose h else 0 := rfl

/-- The dose-response curve `lam ↦ x̄_j(lam)` of species `j` with respect to input species
`i` and baseline state `x₀`. -/
noncomputable def RationalReactionSystem.doseResponseCurve {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : ℝ :=
  sys.doseResponseVec i x₀ lam j

theorem RationalReactionSystem.doseResponseCurve_def {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : sys.doseResponseCurve i j x₀ lam = sys.doseResponseVec i x₀ lam j := rfl

@[simp]
theorem RationalReactionSystem.doseResponseVec_apply {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (lam : ℝ) : sys.doseResponseVec i x₀ lam j = sys.doseResponseCurve i j x₀ lam := rfl

theorem RationalReactionSystem.doseResponseVec_spec_of_exists {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : ∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
      x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)) :
    sys.IsPositiveEquilibrium (sys.doseResponseVec i x₀ lam) ∧
      sys.doseResponseVec i x₀ lam ∈
        sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) := by
  classical
  rw [doseResponseVec_def]
  split_ifs
  exact Classical.choose_spec ‹_›

theorem RationalReactionSystem.doseResponseVec_spec {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      sys.IsPositiveEquilibrium (sys.doseResponseVec i x₀ lam) ∧
        sys.doseResponseVec i x₀ lam ∈
          sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) :=
  ⟨h.choose, fun lam hlam ↦ sys.doseResponseVec_spec_of_exists (h.choose_spec lam hlam).exists⟩

theorem RationalReactionSystem.doseResponseVec_eq_of_isPositiveEquilibrium {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (huniq : ∃! y : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium y ∧
      y ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i))
    (hx_eq : sys.IsPositiveEquilibrium x)
    (hx_mem : x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)) :
    sys.doseResponseVec i x₀ lam = x :=
  huniq.unique (sys.doseResponseVec_spec_of_exists huniq.exists) ⟨hx_eq, hx_mem⟩

theorem RationalReactionSystem.doseResponseVec_eq_of_unique {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hx_eq : sys.IsPositiveEquilibrium x)
    (hx_mem : x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i))
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium y →
      y ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) → y = x) :
    sys.doseResponseVec i x₀ lam = x :=
  sys.doseResponseVec_eq_of_isPositiveEquilibrium
    ⟨x, ⟨hx_eq, hx_mem⟩, fun y hy ↦ huniq y hy.1 hy.2⟩ hx_eq hx_mem

theorem RationalReactionSystem.doseResponseCurve_eq_of_isPositiveEquilibrium {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} {x₀ x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (huniq : ∃! y : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium y ∧
      y ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i))
    (hx_eq : sys.IsPositiveEquilibrium x)
    (hx_mem : x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)) :
    sys.doseResponseCurve i j x₀ lam = x j := by
  rw [doseResponseCurve_def, sys.doseResponseVec_eq_of_isPositiveEquilibrium huniq hx_eq hx_mem]

theorem RationalReactionSystem.doseResponseCurve_eq_of_unique {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} {x₀ x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hx_eq : sys.IsPositiveEquilibrium x)
    (hx_mem : x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i))
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium y →
      y ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i) → y = x) :
    sys.doseResponseCurve i j x₀ lam = x j := by
  rw [doseResponseCurve_def, sys.doseResponseVec_eq_of_unique hx_eq hx_mem huniq]

theorem RationalReactionSystem.doseResponseCurve_pos_of_exists {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (h : ∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x ∧
      x ∈ sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i))
    (j : Fin n) : 0 < sys.doseResponseCurve i j x₀ lam :=
  (sys.doseResponseVec_spec_of_exists h).1.1 j

theorem RationalReactionSystem.doseResponseCurve_pos {n : ℕ}
    {sys : RationalReactionSystem n} {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.HasWellDefinedDoseResponseAt i x₀) (j : Fin n) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀, 0 < sys.doseResponseCurve i j x₀ lam :=
  ⟨(sys.doseResponseVec_spec h).choose,
    fun lam hlam ↦ ((sys.doseResponseVec_spec h).choose_spec lam hlam).1.1 j⟩

theorem RationalReactionSystem.inner_doseResponseVec_eq_of_mem {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsConservationLaw α) {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hmem : sys.doseResponseVec i x₀ lam ∈
      sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)) :
    ⟪α, sys.doseResponseVec i x₀ lam⟫_ℝ = ⟪α, x₀⟫_ℝ + lam * α i := by
  rw [inner_eq_of_mem_stoichiometricCompatibilityClass hα hmem,
    inner_add_right, inner_smul_right, inner_eUnit_right]

theorem RationalReactionSystem.inner_doseResponseVec_eq {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsConservationLaw α) {i : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀, ⟪α, sys.doseResponseVec i x₀ lam⟫_ℝ = ⟪α, x₀⟫_ℝ + lam * α i := by
  obtain ⟨lam₀, hlam₀⟩ := sys.doseResponseVec_spec h
  exact ⟨lam₀, fun lam hlam ↦ sys.inner_doseResponseVec_eq_of_mem hα (hlam₀ lam hlam).2⟩

theorem RationalReactionSystem.inner_doseResponseVec_eq_of_notMem_support_of_mem {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) {i : Fin n}
    (hi : i ∉ conservationSupport α) {x₀ : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hmem : sys.doseResponseVec i x₀ lam ∈
      sys.stoichiometricCompatibilityClass (x₀ + lam • eUnit i)) :
    ⟪α, sys.doseResponseVec i x₀ lam⟫_ℝ = ⟪α, x₀⟫_ℝ := by
  rw [sys.inner_doseResponseVec_eq_of_mem hα.1 hmem,
    eq_zero_of_notMem_conservationSupport hα.2.1 hi, mul_zero, add_zero]

theorem RationalReactionSystem.inner_doseResponseVec_eq_of_notMem_support {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) {i : Fin n}
    (hi : i ∉ conservationSupport α) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀, ⟪α, sys.doseResponseVec i x₀ lam⟫_ℝ = ⟪α, x₀⟫_ℝ := by
  obtain ⟨lam₀, hlam₀⟩ := sys.doseResponseVec_spec h
  exact ⟨lam₀,
    fun lam hlam ↦ sys.inner_doseResponseVec_eq_of_notMem_support_of_mem hα hi (hlam₀ lam hlam).2⟩

theorem RationalReactionSystem.sum_conservationSupport_doseResponseCurve_eq {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) {i : Fin n}
    (hi : i ∉ conservationSupport α) {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      ∑ k ∈ conservationSupport α, α k * sys.doseResponseCurve i k x₀ lam = ⟪α, x₀⟫_ℝ := by
  obtain ⟨lam₀, hlam₀⟩ := sys.inner_doseResponseVec_eq_of_notMem_support hα hi h
  exact ⟨lam₀, fun lam hlam ↦ by
    simpa [inner_eq_sum_conservationSupport hα.2.1] using hlam₀ lam hlam⟩

theorem RationalReactionSystem.doseResponseCurve_le_of_mem_conservationSupport {n : ℕ}
    {sys : RationalReactionSystem n} {α : EuclideanSpace ℝ (Fin n)}
    (hα : sys.IsPositiveConservationLaw α) {i j : Fin n}
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀, sys.doseResponseCurve i j x₀ lam ≤ ⟪α, x₀⟫_ℝ / α j := by
  obtain ⟨lam₀, hlam₀⟩ := sys.doseResponseVec_spec h
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have hspec := hlam₀ lam hlam
  have hinner := sys.inner_doseResponseVec_eq_of_notMem_support_of_mem hα hi hspec.2
  rw [inner_eq_sum_conservationSupport hα.2.1] at hinner
  have hterm : α j * sys.doseResponseCurve i j x₀ lam ≤
      ∑ k ∈ conservationSupport α, α k * sys.doseResponseVec i x₀ lam k := by
    apply Finset.single_le_sum _ hj
    intro k hk
    exact mul_nonneg (le_of_lt ((mem_conservationSupport_iff α k).mp hk)) (le_of_lt (hspec.1.1 k))
  rw [hinner, mul_comm] at hterm
  exact (le_div_iff₀ ((mem_conservationSupport_iff α j).mp hj)).mpr hterm

/-- At a baseline state `x₀`, species `j` admits asymptotic ACR (`aACR`) with respect to input
species `i` if the dose-response curve is well-defined at `x₀` and converges to a finite
positive limit `a > 0` as `lam → ∞`. -/
def RationalReactionSystem.AdmitsAACRAt {n : ℕ} (sys : RationalReactionSystem n)
    (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  sys.HasWellDefinedDoseResponseAt i x₀ ∧
    ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a)

theorem RationalReactionSystem.admitsAACRAt_def {n : ℕ} (sys : RationalReactionSystem n)
    (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.AdmitsAACRAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

theorem RationalReactionSystem.admitsAACRAt_iff {n : ℕ} (sys : RationalReactionSystem n)
    (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.AdmitsAACRAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

/-- Species `j` admits pointwise asymptotic ACR (`aACR`) with respect to input species `i` if
the dose-response curve is well-defined on `ℝ^n_{> 0}` and converges to a positive limit
`a(x₀) > 0` for each `x₀ ∈ ℝ^n_{> 0}`. -/
def RationalReactionSystem.AdmitsPointwiseAACR {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) : Prop :=
  sys.HasWellDefinedDoseResponse i ∧ ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
    ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a)

theorem RationalReactionSystem.admitsPointwiseAACR_def {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) :
    sys.AdmitsPointwiseAACR i j ↔ sys.HasWellDefinedDoseResponse i ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
        ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

theorem RationalReactionSystem.admitsPointwiseAACR_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) :
    sys.AdmitsPointwiseAACR i j ↔ sys.HasWellDefinedDoseResponse i ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
        ∃ a > 0, Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

theorem RationalReactionSystem.admitsPointwiseAACR_iff_forall_admitsAACRAt {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) :
    sys.AdmitsPointwiseAACR i j ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) → sys.AdmitsAACRAt i j x₀ := by
  simp [admitsPointwiseAACR_iff, hasWellDefinedDoseResponse_iff, admitsAACRAt_iff, forall_and]

/-- Species `j` admits uniform asymptotic ACR (`aACR`) with respect to input species `i` if the
dose-response curve is well-defined on `ℝ^n_{> 0}` and there exists a single `a > 0`
independent of `x₀` such that `doseResponseCurve i j x₀ lam → a` as `lam → ∞` for all
`x₀ ∈ ℝ^n_{> 0}`. -/
def RationalReactionSystem.AdmitsUniformAACR {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) : Prop :=
  sys.HasWellDefinedDoseResponse i ∧ ∃ a > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n),
    (∀ k, 0 < x₀ k) → Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a)

theorem RationalReactionSystem.admitsUniformAACR_def {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) :
    sys.AdmitsUniformAACR i j ↔ sys.HasWellDefinedDoseResponse i ∧
      ∃ a > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
        Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

theorem RationalReactionSystem.admitsUniformAACR_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) :
    sys.AdmitsUniformAACR i j ↔ sys.HasWellDefinedDoseResponse i ∧
      ∃ a > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
        Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds a) := Iff.rfl

/-- Species `j` admits absolute concentration robustness (`ACR`) if `sys` admits at least one
positive equilibrium and there exists `c > 0` such that `x j = c` for every positive
equilibrium `x`. -/
def RationalReactionSystem.AdmitsACR {n : ℕ} (sys : RationalReactionSystem n) (j : Fin n) :
    Prop :=
  ∃ c > 0, (∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x → x j = c

theorem RationalReactionSystem.admitsACR_def {n : ℕ} (sys : RationalReactionSystem n) (j : Fin n) :
    sys.AdmitsACR j ↔ ∃ c > 0, (∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x → x j = c := Iff.rfl

theorem RationalReactionSystem.admitsACR_iff {n : ℕ} (sys : RationalReactionSystem n) (j : Fin n) :
    sys.AdmitsACR j ↔ ∃ c > 0, (∃ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), sys.IsPositiveEquilibrium x → x j = c := Iff.rfl

/-- At baseline state `x₀`, the dose-response curve of species `j` with respect to input `i`
diverges (`↗ ∞`) if it is well-defined at `x₀` and tends to `+∞` as `lam → ∞`. -/
def RationalReactionSystem.DivergesAt {n : ℕ} (sys : RationalReactionSystem n)
    (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  sys.HasWellDefinedDoseResponseAt i x₀ ∧
    Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop Filter.atTop

theorem RationalReactionSystem.divergesAt_def {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.DivergesAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop Filter.atTop := Iff.rfl

theorem RationalReactionSystem.divergesAt_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.DivergesAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop Filter.atTop := Iff.rfl

/-- At baseline state `x₀`, species `j` goes extinct (`↘ 0`) with respect to input `i` if the
dose-response curve is well-defined at `x₀` and tends to `0` as `lam → ∞`. -/
def RationalReactionSystem.ExtinctAt {n : ℕ} (sys : RationalReactionSystem n)
    (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  sys.HasWellDefinedDoseResponseAt i x₀ ∧
    Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds 0)

theorem RationalReactionSystem.extinctAt_def {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.ExtinctAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds 0) := Iff.rfl

theorem RationalReactionSystem.extinctAt_iff {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sys.ExtinctAt i j x₀ ↔ sys.HasWellDefinedDoseResponseAt i x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds 0) := Iff.rfl

/-- ACR in species `j` together with well-defined dose-response curves for input `i` implies
uniform aACR of species `j` with respect to `i`. -/
theorem RationalReactionSystem.AdmitsACR.admitsUniformAACR {n : ℕ}
    {sys : RationalReactionSystem n} {j : Fin n} (h : sys.AdmitsACR j) {i : Fin n}
    (hd : sys.HasWellDefinedDoseResponse i) : sys.AdmitsUniformAACR i j := by
  obtain ⟨c, hc_pos, _, hc_eq⟩ := h
  refine ⟨hd, c, hc_pos, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨lam₀, hlam₀⟩ := sys.doseResponseVec_spec (hd x₀ hx₀)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop lam₀] with lam hlam
  exact (hc_eq _ (hlam₀ lam hlam).1).symm

/-- Uniform aACR implies pointwise aACR. -/
theorem RationalReactionSystem.AdmitsUniformAACR.admitsPointwiseAACR {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} (h : sys.AdmitsUniformAACR i j) :
    sys.AdmitsPointwiseAACR i j :=
  ⟨h.1, fun x₀ hx₀ ↦ ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2 x₀ hx₀⟩⟩

/-- Pointwise aACR implies aACR at every positive baseline state `x₀ ∈ ℝ^n_{> 0}`. -/
theorem RationalReactionSystem.AdmitsPointwiseAACR.admitsAACRAt {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} (h : sys.AdmitsPointwiseAACR i j)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ k, 0 < x₀ k) : sys.AdmitsAACRAt i j x₀ :=
  ⟨h.1 x₀ hx₀, h.2 x₀ hx₀⟩

theorem RationalReactionSystem.AdmitsACR.admitsPointwiseAACR {n : ℕ}
    {sys : RationalReactionSystem n} {j : Fin n} (h : sys.AdmitsACR j) {i : Fin n}
    (hd : sys.HasWellDefinedDoseResponse i) : sys.AdmitsPointwiseAACR i j :=
  (h.admitsUniformAACR hd).admitsPointwiseAACR

theorem RationalReactionSystem.AdmitsUniformAACR.admitsAACRAt {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} (h : sys.AdmitsUniformAACR i j)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ k, 0 < x₀ k) : sys.AdmitsAACRAt i j x₀ :=
  h.admitsPointwiseAACR.admitsAACRAt hx₀

/-- Asymptotic ACR at `x₀` precludes extinction at `x₀`. -/
theorem RationalReactionSystem.AdmitsAACRAt.not_extinctAt {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.AdmitsAACRAt i j x₀) : ¬ sys.ExtinctAt i j x₀ := by
  rintro ⟨_, h0⟩; obtain ⟨_, a, ha, ha_lim⟩ := h
  exact ha.ne' (tendsto_nhds_unique ha_lim h0)

/-- Asymptotic ACR at `x₀` precludes divergence at `x₀`. -/
theorem RationalReactionSystem.AdmitsAACRAt.not_divergesAt {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.AdmitsAACRAt i j x₀) : ¬ sys.DivergesAt i j x₀ := by
  rintro ⟨_, hinf⟩; obtain ⟨_, a, _, ha_lim⟩ := h
  exact not_tendsto_atTop_of_tendsto_nhds ha_lim hinf

/-- Extinction at `x₀` precludes divergence at `x₀`. -/
theorem RationalReactionSystem.ExtinctAt.not_divergesAt {n : ℕ}
    {sys : RationalReactionSystem n} {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : sys.ExtinctAt i j x₀) : ¬ sys.DivergesAt i j x₀ := by
  rintro ⟨_, hinf⟩; exact not_tendsto_atTop_of_tendsto_nhds h.2 hinf

end Papers.arxiv_2505_21900
