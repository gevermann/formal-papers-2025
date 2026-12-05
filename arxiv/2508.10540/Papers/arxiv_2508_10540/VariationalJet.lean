module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Section 2 (Part I): Jet Prolongation, Euler–Lagrange, and Boundary Current

This module defines the order-`n` coordinate jet space, jet prolongation, symmetrized Lagrangian
jet partial derivatives, Euler–Lagrange functional derivatives, and the arbitrary-order Noether
boundary current `B^{μ_1}` from Section 2 of Nuno Barros e Sá, *"Improper currents in theories
with local invariance"* (`arXiv:2508.10540v1`), verified under standard Lean axioms.

## Main Definitions and Theorems

* `JetFiber`, `jetUnit`, `jetProlongation`, `lagrangianJetPartial`: order-`n` coordinate jet space
  and symmetrized derivatives `∂L / ∂(∂_{μ_k} ⋯ ∂_{μ_1} φ_I)`.
* `eulerLagrangeExpr` and `IsOnShell`: arbitrary-order Euler–Lagrange functional derivative
  `δL / δφ_I` (`\eqref{eom}`) and the on-shell predicate.
* `boundaryCurrentBVert` and `boundaryCurrentB`: vertical and full arbitrary-order Noether
  boundary currents `B^{μ_1}` (`\eqref{cur}`).
* `fderiv_lagrangian_jetProlongation` and `partialDeriv_lagrangian_comp_jetProlongation`: chain-rule
  expansions along smooth field configurations.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

/-! ### 1. Coordinate Jet Space, Prolongation, and Symmetrized Jet Derivatives -/

/-- Order-`n` jet fiber for `N` scalar fields on `D`-dimensional Euclidean spacetime. -/
abbrev JetFiber (D N n : ℕ) : Type :=
  Fin N → (k : Fin (n + 1)) → (Fin k → Fin D) → ℝ

/-- Standard basis element of `JetFiber D N n` supported on field `I`, order `k`, and
multi-index `μ`. -/
def jetUnit {D N n : ℕ} (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D) : JetFiber D N n :=
  fun I' k' μ' ↦
    if I' = I then
      if hk : k' = k then
        if μ' = hk ▸ μ then 1 else 0
      else 0
    else 0

/-- Pointwise evaluation equation for `jetUnit`. -/
theorem jetUnit_apply {D N n : ℕ} (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D)
    (I' : Fin N) (k' : Fin (n + 1)) (μ' : Fin k' → Fin D) :
    jetUnit I k μ I' k' μ' =
      if I' = I then
        if hk : k' = k then
          if μ' = hk ▸ μ then 1 else 0
        else 0
      else 0 :=
  rfl

/-- Evaluation of `jetUnit` at the matching derivative order `k`. -/
theorem jetUnit_apply_same_order {D N n : ℕ} (I I' : Fin N) (k : Fin (n + 1))
    (μ μ' : Fin k → Fin D) :
    jetUnit I k μ I' k μ' = if I' = I then if μ' = μ then 1 else 0 else 0 := by
  simp [jetUnit_apply]

/-- Evaluation of `jetUnit` vanishes at mismatched derivative orders `k' ≠ k`. -/
@[simp]
theorem jetUnit_apply_of_ne_order {D N n : ℕ} (I I' : Fin N) {k k' : Fin (n + 1)}
    (hk : k' ≠ k) (μ : Fin k → Fin D) (μ' : Fin k' → Fin D) :
    jetUnit I k μ I' k' μ' = 0 := by
  simp [jetUnit_apply, hk]

/-- Evaluation of `jetUnit` vanishes at mismatched field indices `I' ≠ I`. -/
@[simp]
theorem jetUnit_apply_of_ne_field {D N n : ℕ} {I I' : Fin N} (hI : I' ≠ I)
    (k k' : Fin (n + 1)) (μ : Fin k → Fin D) (μ' : Fin k' → Fin D) :
    jetUnit I k μ I' k' μ' = 0 := by
  simp [jetUnit_apply, hI]

/-- Basis expansion of any element of `JetFiber D N n`. -/
theorem jetFiber_eq_sum_smul_jetUnit {D N n : ℕ} (v : JetFiber D N n) :
    v = ∑ I : Fin N, ∑ k : Fin (n + 1), ∑ μ : Fin k → Fin D, v I k μ • jetUnit I k μ := by
  ext I' k' μ'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jetUnit]
  rw [Finset.sum_eq_single I']
  · rw [Finset.sum_eq_single k']
    · rw [Finset.sum_eq_single μ']
      · simp
      · intro μ _ hμ
        have hne : μ' ≠ μ := Ne.symm hμ
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      have hne : k' ≠ k := Ne.symm hk
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro I _ hI
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    have hne : I' ≠ I := Ne.symm hI
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any continuous linear functional on `JetFiber D N n` expands over standard jet basis
vectors. -/
theorem clm_jetFiber_apply {D N n : ℕ} (A : JetFiber D N n →L[ℝ] ℝ) (v : JetFiber D N n) :
    A v = ∑ I : Fin N, ∑ k : Fin (n + 1), ∑ μ : Fin k → Fin D,
      A (jetUnit I k μ) * v I k μ := by
  conv_lhs => rw [jetFiber_eq_sum_smul_jetUnit v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

/-- Order-`n` jet prolongation `x ↦ (∂_μ φ_I(x))` of an `N`-component field configuration. -/
noncomputable def jetProlongation {D N n : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : JetFiber D N n :=
  fun I _ μ ↦ iteratedPartial μ (φ I) x

/-- Pointwise evaluation equation for `jetProlongation`. -/
theorem jetProlongation_apply {D N n : ℕ}
    (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D) :
    jetProlongation φ x I k μ = iteratedPartial μ (φ I) x :=
  rfl

/-- Jet prolongation of a smooth field configuration is `C^∞`. -/
theorem contDiff_top_jetProlongation {D N n : ℕ}
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) :
    ContDiff ℝ ∞ (jetProlongation (n := n) φ) :=
  contDiff_pi.mpr fun I ↦ contDiff_pi.mpr fun _ ↦ contDiff_pi.mpr fun μ ↦
    contDiff_top_iteratedPartial μ (hφ I)

/-- Jet prolongation is additive on `C^∞` field configurations. -/
theorem jetProlongation_add {D N n : ℕ}
    {φ ψ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hψ : ∀ I, ContDiff ℝ ∞ (ψ I))
    (x : EuclideanSpace ℝ (Fin D)) :
    jetProlongation (n := n) (fun I y ↦ φ I y + ψ I y) x =
      jetProlongation (n := n) φ x + jetProlongation (n := n) ψ x := by
  ext I k μ
  exact iteratedPartial_add μ (hφ I) (hψ I) x

/-- Jet prolongation commutes with constant real scaling of fields. -/
theorem jetProlongation_smul {D N n : ℕ} (t : ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    jetProlongation (n := n) (fun I y ↦ t * φ I y) x = t • jetProlongation (n := n) φ x := by
  ext I k μ
  exact iteratedPartial_const_mul μ t (φ I) x

/-- Symmetrized partial derivative `∂L / ∂(∂_{μ_k} ⋯ ∂_{μ_1} φ_I)` of a local Lagrangian `L` on
`JetFiber D N n`. -/
noncomputable def lagrangianJetPartial {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D)
    (j : JetFiber D N n) : ℝ :=
  symmetrizeTensor (fun α ↦ fderiv ℝ L j (jetUnit I k α)) μ

/-- Unfolding equation for `lagrangianJetPartial`. -/
theorem lagrangianJetPartial_apply {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D)
    (j : JetFiber D N n) :
    lagrangianJetPartial L I k μ j = symmetrizeTensor (fun α ↦ fderiv ℝ L j (jetUnit I k α)) μ :=
  rfl

/-- `lagrangianJetPartial L I k · j` is always totally symmetric in its spacetime indices. -/
theorem isTotallySymmetric_lagrangianJetPartial {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (I : Fin N) (k : Fin (n + 1)) (j : JetFiber D N n) :
    IsTotallySymmetric (fun μ ↦ lagrangianJetPartial L I k μ j) :=
  isTotallySymmetric_symmetrizeTensor _

/-- Composition of `lagrangianJetPartial` with a smooth jet prolongation is `C^∞`. -/
theorem contDiff_top_lagrangianJetPartial_comp {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    (I : Fin N) (k : Fin (n + 1)) (μ : Fin k → Fin D) :
    ContDiff ℝ ∞ (fun y ↦ lagrangianJetPartial L I k μ (jetProlongation φ y)) := by
  simp only [lagrangianJetPartial_apply, symmetrizeTensor_apply]
  refine contDiff_const.mul (ContDiff.sum fun σ _ ↦ ?_)
  exact ((hL.fderiv_right (by simp)).comp (contDiff_top_jetProlongation hφ)).clm_apply
    contDiff_const

/-- Evaluating the Fréchet derivative of `L` at any jet against the jet prolongation of a smooth
variation expands using the symmetrized jet partials `lagrangianJetPartial`. -/
theorem fderiv_lagrangian_jetProlongation {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (j : JetFiber D N n)
    {δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (x : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ L j (jetProlongation (n := n) δφ x) =
      ∑ I : Fin N, ∑ k : Fin (n + 1), ∑ μ : Fin k → Fin D,
        lagrangianJetPartial L I k μ j * iteratedPartial μ (δφ I) x := by
  rw [clm_jetFiber_apply]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact (sum_symmetrizeTensor_mul_of_isTotallySymmetric
    (fun α ↦ fderiv ℝ L j (jetUnit I k α))
    (fun α ↦ iteratedPartial α (δφ I) x)
    (fun σ μ ↦ iteratedPartial_comp_perm μ σ (hδφ I) x)).symm

/-- Chain rule for the coordinate partial derivative of a Lagrangian evaluated along a smooth
field configuration. -/
theorem partialDeriv_lagrangian_comp_jetProlongation {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ L (jetProlongation (n := n) φ y)) x =
      ∑ I : Fin N, ∑ k : Fin (n + 1), ∑ μ : Fin k → Fin D,
        lagrangianJetPartial L I k μ (jetProlongation φ x) *
          partialDeriv ν (iteratedPartial μ (φ I)) x := by
  rw [partialDeriv_apply]
  have hdiffL : DifferentiableAt ℝ L (jetProlongation (n := n) φ x) :=
    hL.differentiable (by simp) _
  have hdiffJ : DifferentiableAt ℝ (jetProlongation (n := n) φ) x :=
    (contDiff_top_jetProlongation hφ).differentiable (by simp) x
  rw [show (fun y ↦ L (jetProlongation (n := n) φ y)) = L ∘ jetProlongation (n := n) φ from rfl,
    fderiv_comp x hdiffL hdiffJ, ContinuousLinearMap.comp_apply, clm_jetFiber_apply]
  have hcomp : ∀ I k μ,
      fderiv ℝ (jetProlongation (n := n) φ) x (EuclideanSpace.single ν 1) I k μ =
        partialDeriv ν (iteratedPartial μ (φ I)) x := by
    intro I k μ
    have h1 := fderiv_pi (φ := fun I y ↦ jetProlongation (n := n) φ y I)
      (fun I' ↦ (contDiff_pi.mpr fun _ ↦ contDiff_pi.mpr fun α ↦
        contDiff_top_iteratedPartial α (hφ I')).differentiable (by simp) x)
    have h2 := fderiv_pi (φ := fun k y ↦ jetProlongation (n := n) φ y I k)
      (fun _ ↦ (contDiff_pi.mpr fun α ↦
        contDiff_top_iteratedPartial α (hφ I)).differentiable (by simp) x)
    have h3 := fderiv_pi (φ := fun μ y ↦ jetProlongation (n := n) φ y I k μ)
      (fun α ↦ (contDiff_top_iteratedPartial α (hφ I)).differentiable (by simp) x)
    change (fderiv ℝ (fun y ↦ fun I' k' μ' ↦ jetProlongation (n := n) φ y I' k' μ') x
      (EuclideanSpace.single ν 1)) I k μ = _
    rw [h1, ContinuousLinearMap.pi_apply, h2, ContinuousLinearMap.pi_apply,
      h3, ContinuousLinearMap.pi_apply]
    rfl
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [hcomp]
  have hsym : IsTotallySymmetric
      (fun α : Fin k → Fin D ↦ partialDeriv ν (iteratedPartial α (φ I)) x) := by
    intro σ α
    have heq : iteratedPartial (α ∘ σ) (φ I) = iteratedPartial α (φ I) :=
      funext fun y ↦ iteratedPartial_comp_perm α σ (hφ I) y
    dsimp only
    rw [heq]
  exact (sum_symmetrizeTensor_mul_of_isTotallySymmetric
    (fun α ↦ fderiv ℝ L (jetProlongation φ x) (jetUnit I k α))
    (fun α ↦ partialDeriv ν (iteratedPartial α (φ I)) x) hsym).symm

/-! ### 2. Euler–Lagrange Expressions and the Arbitrary-Order Boundary Current -/

/-- Arbitrary-order Euler–Lagrange functional derivative
`δL / δφ_I = ∑_{k=0}^n (-1)^k ∂_{μ_k} ⋯ ∂_{μ_1} (∂L / ∂(∂_{μ_k} ⋯ ∂_{μ_1} φ_I))`. -/
noncomputable def eulerLagrangeExpr {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
    ∑ μ : Fin k → Fin D,
      iteratedPartial μ (fun y ↦ lagrangianJetPartial L I k μ (jetProlongation φ y)) x

/-- Pointwise evaluation equation for `eulerLagrangeExpr`. -/
theorem eulerLagrangeExpr_apply {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N) (x : EuclideanSpace ℝ (Fin D)) :
    eulerLagrangeExpr L φ I x =
      ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D,
          iteratedPartial μ (fun y ↦ lagrangianJetPartial L I k μ (jetProlongation φ y)) x :=
  rfl

/-- Euler–Lagrange expressions of a smooth Lagrangian along smooth fields are `C^∞`. -/
theorem contDiff_top_eulerLagrangeExpr {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    (I : Fin N) :
    ContDiff ℝ ∞ (eulerLagrangeExpr L φ I) :=
  ContDiff.sum fun k _ ↦ contDiff_const.mul <| ContDiff.sum fun μ _ ↦
    contDiff_top_iteratedPartial μ (contDiff_top_lagrangianJetPartial_comp hL hφ I k μ)

/-- On-shell condition `δL / δφ_I = 0` for all fields `I` and spacetime points `x`. -/
def IsOnShell {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ (I : Fin N) (x : EuclideanSpace ℝ (Fin D)), eulerLagrangeExpr L φ I x = 0

/-- Vertical part of the arbitrary-order Noether boundary current (without the `-L δx^{μ_1}`
spacetime-variation term). -/
noncomputable def boundaryCurrentBVert {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ I : Fin N, ∑ j : Fin n, ∑ i : Fin (j.1 + 1),
    (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
      ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
        iteratedPartial α (fun y ↦
          lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
            ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
              have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
              change j.1 + 1 = i.1 + (j.1 - i.1) + 1
              omega))
            (jetProlongation φ y) *
          iteratedPartial β (δφ I) y) x

/-- Pointwise evaluation equation for `boundaryCurrentBVert`. -/
theorem boundaryCurrentBVert_apply {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    boundaryCurrentBVert L φ δφ μ₁ x =
      ∑ I : Fin N, ∑ j : Fin n, ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
            iteratedPartial α (fun y ↦
              lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1
                  omega))
                (jetProlongation φ y) *
              iteratedPartial β (δφ I) y) x :=
  rfl

/-- Full arbitrary-order Noether boundary current `B^{μ_1}` including the coordinate-variation
term `-L δx^{μ_1}`. -/
noncomputable def boundaryCurrentB {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (δx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  boundaryCurrentBVert L φ δφ μ₁ x - L (jetProlongation φ x) * δx μ₁ x

/-- Pointwise evaluation equation for `boundaryCurrentB`. -/
theorem boundaryCurrentB_apply {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    (δx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₁ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    boundaryCurrentB L φ δφ δx μ₁ x =
      boundaryCurrentBVert L φ δφ μ₁ x - L (jetProlongation φ x) * δx μ₁ x :=
  rfl

/-- `boundaryCurrentBVert` is `C^∞` for smooth `L`, `φ`, `δφ`. -/
theorem contDiff_top_boundaryCurrentBVert {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (μ₁ : Fin D) :
    ContDiff ℝ ∞ (boundaryCurrentBVert L φ δφ μ₁) := by
  rw [show boundaryCurrentBVert L φ δφ μ₁ = fun y ↦ ∑ I : Fin N, ∑ j : Fin n,
      ∑ i : Fin (j.1 + 1), (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
          iteratedPartial α (fun z ↦
            lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1
                omega))
              (jetProlongation φ z) *
            iteratedPartial β (δφ I) z) y from
    funext fun y ↦ boundaryCurrentBVert_apply L φ δφ μ₁ y]
  refine ContDiff.sum fun I _ ↦ ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
    contDiff_const.mul <| ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦ ?_
  exact contDiff_top_iteratedPartial α <|
    (contDiff_top_lagrangianJetPartial_comp hL hφ I
      ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ _).mul
      (contDiff_top_iteratedPartial β (hδφ I))

/-- `boundaryCurrentB` is `C^∞` for smooth `L`, `φ`, `δφ`, `δx`. -/
theorem contDiff_top_boundaryCurrentB {D N n : ℕ}
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    {δx : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ I, ContDiff ℝ ∞ (φ I)) (hδφ : ∀ I, ContDiff ℝ ∞ (δφ I))
    (hδx : ∀ μ, ContDiff ℝ ∞ (δx μ)) (μ₁ : Fin D) :
    ContDiff ℝ ∞ (boundaryCurrentB L φ δφ δx μ₁) :=
  (contDiff_top_boundaryCurrentBVert hL hφ hδφ μ₁).sub
    ((hL.comp (contDiff_top_jetProlongation hφ)).mul (hδx μ₁))

private theorem hasCompactSupport_finset_sum_fun {D : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert a s ha ih =>
    have hcongr : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Compactly supported variations `δφ` produce a compactly supported vertical boundary
current `boundaryCurrentBVert`. -/
theorem hasCompactSupport_boundaryCurrentBVert {D N n : ℕ}
    (L : JetFiber D N n → ℝ) (φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ)
    {δφ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ}
    (hsupp : ∀ I, HasCompactSupport (δφ I)) (μ₁ : Fin D) :
    HasCompactSupport (boundaryCurrentBVert L φ δφ μ₁) := by
  rw [show boundaryCurrentBVert L φ δφ μ₁ = fun y ↦ ∑ I : Fin N, ∑ j : Fin n,
      ∑ i : Fin (j.1 + 1), (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ α : Fin i.1 → Fin D, ∑ β : Fin (j.1 - i.1) → Fin D,
          iteratedPartial α (fun z ↦
            lagrangianJetPartial L I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append α β)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1
                omega))
              (jetProlongation φ z) *
            iteratedPartial β (δφ I) z) y from
    funext fun y ↦ boundaryCurrentBVert_apply L φ δφ μ₁ y]
  refine hasCompactSupport_finset_sum_fun Finset.univ fun I _ ↦
    hasCompactSupport_finset_sum_fun Finset.univ fun j _ ↦
      hasCompactSupport_finset_sum_fun Finset.univ fun i _ ↦ ?_
  refine (hasCompactSupport_finset_sum_fun Finset.univ fun α _ ↦
    hasCompactSupport_finset_sum_fun Finset.univ fun β _ ↦ ?_).mul_left
  exact hasCompactSupport_iteratedPartial α
    (hasCompactSupport_iteratedPartial β (hsupp I)).mul_left

end Papers.arxiv_2508_10540
