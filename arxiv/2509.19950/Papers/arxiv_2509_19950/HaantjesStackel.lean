module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.Haantjes.Algebra
public import PaperLib.Geometry.Manifold.Haantjes.Coordinates
public import PaperLib.Geometry.Manifold.Haantjes.Diagonal
public import PaperLib.Geometry.Manifold.Haantjes.Torsion
public import Papers.arxiv_2509_19950.HaantjesLift
public import Papers.arxiv_2509_19950.StackelLift

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Section 2 Recalls, Functional Independence, and Main Theorem 2

This module provides 1-to-1 recalls of the Section 2 Haantjes and `ωℋ` manifold framework, proves
functional independence of generalized (momentum-dependent) Stäckel Hamiltonians
(`Remark \ref{rmk momentum dep}`), proves Main Theorem 2 (`Theorem \ref{maintheorem}`)
constructing the symplectic-Haantjes algebra, explicit cofactor eigenvalues `μ_{jr}`, and Haantjes
chain of a Stäckel lift, and proves both fiber projectability for configuration-only lifts and an
explicit non-projectability witness (`Remark`, Section 4.1) under standard Lean axioms.

## Main declarations

* Section 2 recalls: `nijenhuisTorsion`, `haantjesTorsion`, `IsNijenhuisOperator`,
  `IsHaantjesOperator`, `diagonalOperator`, `isHaantjesOperator_diagonalOperator`,
  `AreEquivalentFramesOn`, `IsIntegrableFrameOn`, `HaantjesAlgebra`, `IsAbelianHaantjesAlgebra`,
  `IsSymplecticHaantjes`, `even_finrank_generalizedEigenDist`, `card_eigenvalues_le_half_dim`,
  `GeneratesHaantjesChain`, `haantjesChain_codistribution_invariant`,
  `exists_haantjesChart_of_commute`, `exists_haantjesChart_refinement`,
  `IsDarbouxHaantjesCoordinates`.
* `linearIndependent_fderiv_stackelHamiltonians`,
  `linearIndependent_fderiv_stackelLiftHamiltonians`:
  functional independence (`\ref{rmk momentum dep}`).
* `liftEigenvalue`, `liftEigenvalue_indep_last`,
  `pderivQ_stackelLiftHamiltonians_eq_liftEigenvalue`,
  `pderivP_stackelLiftHamiltonians_eq_liftEigenvalue`, `liftHaantjesOp`,
  `stackelLift_isGeneratedByBasis`,
  `stackelLift_isSymplecticHaantjes_and_generatesHaantjesChain`:
  Main Theorem 2 (`\ref{maintheorem}`).
* `IsFiberProjectable`, `isFiberProjectable_diagOpOn_iff`,
  `isFiberProjectable_liftHaantjesOp_of_configOnly`,
  `exists_nonProjectable_stackelLift_haantjesOp`: fiber-projectability criterion and witness.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950`): Section `\ref{sec:2}`, `Remark~\ref{rmk momentum dep}` (Section 3.3),
  and Section `\ref{sec:4}`, `Theorem~\ref{maintheorem}` + Remark on fiber non-projectability.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2509_19950

/-! ### 1. Section 2 recalls: Haantjes geometry and `ωℋ` manifolds -/

section Section2Recalls

/-- Definition `\ref{def:N}` (`\ref{eq:Ntorsion}`): Nijenhuis torsion of a smooth `(1,1)`-tensor
field `K`. -/
abbrev nijenhuisTorsion {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (K : Haantjes.OperatorField I M)
    (X Y : Haantjes.VectorField I M) : Haantjes.VectorField I M :=
  Haantjes.nijenhuisTorsion K X Y

/-- Definition `\ref{def:H}` (`\ref{eq:Haan}`): Haantjes torsion of a smooth `(1,1)`-tensor
field `K`. -/
abbrev haantjesTorsion {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (K : Haantjes.OperatorField I M)
    (X Y : Haantjes.VectorField I M) : Haantjes.VectorField I M :=
  Haantjes.haantjesTorsion K X Y

/-- Nijenhuis operator condition (`τ_K = 0`). -/
abbrev IsNijenhuisOperator {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (K : Haantjes.OperatorField I M) : Prop :=
  Haantjes.IsNijenhuisOperator K

/-- Haantjes operator condition (`ℋ_K = 0`). -/
abbrev IsHaantjesOperator {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (K : Haantjes.OperatorField I M) : Prop :=
  Haantjes.IsHaantjesOperator K

/-- Diagonal operator field `\ref{eq:Ldiagonal}` in a global basis `b`. -/
abbrev diagonalOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    Haantjes.OperatorField 𝓘(ℝ, E) E :=
  Haantjes.diagonalOperator b lam

/-- Every diagonal operator `\ref{eq:Ldiagonal}` has vanishing Haantjes torsion. -/
theorem isHaantjesOperator_diagonalOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    IsHaantjesOperator (diagonalOperator b lam) :=
  Haantjes.isHaantjesOperator_diagonalOperator b lam

/-- Frame equivalence on an open set `U ⊆ M`. -/
abbrev AreEquivalentFramesOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ι : Type*} (U : Set M)
    (X Y : ι → Haantjes.VectorField I M) : Prop :=
  Haantjes.AreEquivalentFramesOn U X Y

/-- Natural coordinate frame on `U ⊆ M`. -/
abbrev IsNaturalFrameOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (Y : ι → Haantjes.VectorField I M) : Prop :=
  Haantjes.IsNaturalFrameOn b U Y

/-- Definition `\ref{def:Iframe}`: an integrable frame on `U ⊆ M`. -/
abbrev IsIntegrableFrameOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (X : ι → Haantjes.VectorField I M) : Prop :=
  Haantjes.IsIntegrableFrameOn b U X

/-- Any operator diagonal in an integrable frame is a Haantjes operator on `U`. -/
theorem isHaantjesOperatorOn_of_diagonal_integrableFrame {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ι : Type*}
    {b : Module.Basis ι ℝ E} {U : Set M} {K : Haantjes.OperatorField I M}
    {X : ι → Haantjes.VectorField I M} (hX : IsIntegrableFrameOn b U X) {lam : ι → M → ℝ}
    (hlam : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (lam i) U)
    (hdiag : ∀ i, ∀ x ∈ U, K x (X i x) = lam i x • X i x) :
    Haantjes.IsHaantjesOperatorOn K U :=
  Haantjes.isHaantjesOperatorOn_of_diagonal_integrableFrame hX hlam hdiag

/-- Definition `\ref{def:HM}`: a Haantjes algebra `(M, ℋ)`. -/
abbrev HaantjesAlgebra {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  Haantjes.HaantjesAlgebra I M

/-- Abelian Haantjes algebra condition. -/
abbrev IsAbelianHaantjesAlgebra {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (ℋ : HaantjesAlgebra I M) : Prop :=
  ℋ.IsAbelian

/-- Symplectic compatibility condition `ω(X, K Y) = ω(K X, Y)`. -/
abbrev IsSymplecticCompatible {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M)
    (K : Haantjes.OperatorField I M) : Prop :=
  Haantjes.IsSymplecticCompatible σ K

/-- Definition `\ref{def:oHman}`: symplectic-Haantjes (`ωℋ`) manifold structure. -/
abbrev IsSymplecticHaantjes {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M)
    (ℋ : HaantjesAlgebra I M) : Prop :=
  Haantjes.IsSymplecticHaantjes σ ℋ

/-- Proposition `\ref{lm:aupari}`: on an `ωℋ` manifold, every generalized eigen-distribution has
even rank. -/
theorem even_finrank_generalizedEigenDist {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : TauCeti.SmoothTwoForm I M} {ℋ : HaantjesAlgebra I M}
    (hωℋ : IsSymplecticHaantjes σ ℋ) {K : Haantjes.OperatorField I M} (hK : K ∈ ℋ)
    (x : M) (lam : ℝ) (ρ : ℕ) :
    Even (Module.finrank ℝ (LinearMap.ker (((K x).toLinearMap - lam • LinearMap.id) ^ ρ))) :=
  hωℋ.even_finrank_ker_pow_sub hK x lam ρ

/-- Corollary of Proposition `\ref{lm:aupari}`: the number of distinct eigenvalues of any `K ∈ ℋ`
at a point of a `2n`-dimensional `ωℋ` manifold is at most `n`. -/
theorem card_eigenvalues_le_half_dim {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {σ : TauCeti.SmoothTwoForm I M} {ℋ : HaantjesAlgebra I M}
    (hωℋ : IsSymplecticHaantjes σ ℋ) {K : Haantjes.OperatorField I M} (hK : K ∈ ℋ)
    (x : M) {s : ℕ} {lam : Fin s → ℝ} (hlam : Function.Injective lam) {ρ : Fin s → ℕ}
    (hne : ∀ i, LinearMap.ker (((K x).toLinearMap - lam i • LinearMap.id) ^ ρ i) ≠ ⊥) :
    2 * s ≤ Module.finrank ℝ E :=
  hωℋ.card_eigenvalues_le hK x hlam hne

/-- Definition of a Haantjes chain `\ref{eq:MHchain}` generated by a smooth function `H`. -/
abbrev GeneratesHaantjesChain {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I ∞ M] (ℋ : HaantjesAlgebra I M) (m : ℕ)
    (H : C^∞⟮I, M; ℝ⟯) : Prop :=
  Haantjes.GeneratesHaantjesChain ℋ m H

/-- Haantjes codistribution `\ref{eq:codKH}` generated by `H` via `ℋ`. -/
abbrev haantjesCodistribution {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I ∞ M] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) : Submodule ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  Haantjes.haantjesCodistribution ℋ H x

/-- Annihilator distribution of `haantjesCodistribution`. -/
abbrev haantjesAnnihilatorDistribution {E H' M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) : Submodule ℝ (TangentSpace I x) :=
  Haantjes.haantjesAnnihilatorDistribution ℋ H x

/-- Corollary (Section 2.3): if `H` generates a Haantjes chain, its codistribution is invariant
under `K^T` for all `K ∈ ℋ`. -/
theorem haantjesChain_codistribution_invariant {E H' M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    {ℋ : HaantjesAlgebra I M} {m : ℕ} {H : C^∞⟮I, M; ℝ⟯}
    (hH : GeneratesHaantjesChain ℋ m H) {K : Haantjes.OperatorField I M} (hK : K ∈ ℋ)
    (x : M) :
    (haantjesCodistribution ℋ H x).map (ContinuousLinearMap.precomp ℝ (K x)).toLinearMap ≤
      haantjesCodistribution ℋ H x :=
  hH.codistribution_invariant hK x

/-- Proposition `\ref{th:HJ}` (first part): simultaneous block-diagonalizing chart for a family of
commuting operators containing a Haantjes operator. -/
theorem exists_haantjesChart_of_commute {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {α : Type*}
    {𝒦 : α → Haantjes.OperatorField I M} (a₀ : α) (hComm : ∀ a b, Commute (𝒦 a) (𝒦 b))
    {U : Set M} (hU : IsOpen U) (hK₀ : Haantjes.IsHaantjesOperatorOn (𝒦 a₀) U)
    {ι : Type*} [Finite ι] {lam : ι → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ i j, i ≠ j → ∀ x ∈ U, lam i x ≠ lam j x) (ρ : ι → ℕ)
    (hIndep : ∀ x ∈ U,
      iSupIndep (fun i ↦ Haantjes.generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x))
    (hTop : ∀ x ∈ U,
      (⨆ i, Haantjes.generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x) = ⊤)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (V : ι → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ iSupIndep V ∧ (⨆ i, V i) = ⊤ ∧
      (∀ x ∈ chart.source, ∀ i : ι,
        (Haantjes.generalizedEigenDist (𝒦 a₀) (lam i) (ρ i) x).map
          (mvfderiv I chart x).toLinearMap = V i) ∧
      ∀ a : α, Haantjes.IsBlockDiagonalInChart (𝒦 a) chart V :=
  Haantjes.exists_haantjesChart_of_commute a₀ hComm hU hK₀ hDistinct ρ hIndep hTop hx₀ hIx₀

/-- Proposition `\ref{th:HJ}` (second part): refined block-diagonalizing chart adapted to the joint
generalized eigen-distributions `\ref{eq:Va}`--`\ref{eq:TVa}`. -/
theorem exists_haantjesChart_refinement {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {α : Type*}
    {𝒦 : α → Haantjes.OperatorField I M} (hComm : ∀ a b, Commute (𝒦 a) (𝒦 b))
    {U : TopologicalSpace.Opens M}
    (hK : ∀ a, Haantjes.IsHaantjesOperatorOn (𝒦 a) (U : Set M))
    {ι : α → Type*} [∀ a, Finite (ι a)] {lam : (a : α) → ι a → C^∞⟮I, M; ℝ⟯}
    (hDistinct : ∀ a (i j : ι a), i ≠ j → ∀ x ∈ U, lam a i x ≠ lam a j x)
    (ρ : (a : α) → ι a → ℕ)
    (hIndep : ∀ a, ∀ x ∈ U,
      iSupIndep (fun i ↦ Haantjes.generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x))
    (hTop : ∀ a, ∀ x ∈ U,
      (⨆ i : ι a, Haantjes.generalizedEigenDist (𝒦 a) (lam a i) (ρ a i) x) = ⊤)
    {β : Type*} [Finite β] (idx : β → (a : α) → ι a)
    (hV_indep : ∀ x ∈ U,
      iSupIndep (fun b ↦ Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x))
    (hV_top : ∀ x ∈ U,
      (⨆ b, Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x) = ⊤)
    (hV_smooth : ∀ b : β, ∃ k : ℕ, TauCeti.IsContMDiffDistribution I ∞ k (fun x : U ↦
      ⨆ (c) (_ : c ≠ b),
        Haantjes.restrictDist U (Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx c)) x))
    (hV_inv : ∀ b : β, TauCeti.IsInvolutiveDistribution I (fun x : U ↦
      ⨆ (c) (_ : c ≠ b),
        Haantjes.restrictDist U (Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx c)) x))
    {x₀ : M} (hx₀ : x₀ ∈ U) (hIx₀ : I.IsInteriorPoint x₀) :
    (∀ b : β, TauCeti.IsInvolutiveDistributionOn I
      (Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx b)) (U : Set M)) ∧
    ∃ (chart : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (W : β → Submodule ℝ E),
      x₀ ∈ chart.source ∧ chart.source ⊆ (U : Set M) ∧ iSupIndep W ∧ (⨆ b, W b) = ⊤ ∧
      (∀ x ∈ chart.source, ∀ b : β,
        (Haantjes.jointGeneralizedEigenDist 𝒦 lam ρ (idx b) x).map
          (mvfderiv I chart x).toLinearMap = W b) ∧
      ∀ a : α, Haantjes.IsBlockDiagonalInChart (𝒦 a) chart W :=
  Haantjes.exists_haantjesChart_refinement hComm hK hDistinct ρ hIndep hTop idx hV_indep hV_top
    hV_smooth hV_inv hx₀ hIx₀

/-- Haantjes coordinates condition for a Haantjes algebra `ℋ`. -/
abbrev IsHaantjesCoordinates {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℋ : HaantjesAlgebra I M) (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (V : ι → Submodule ℝ F) : Prop :=
  Haantjes.IsHaantjesCoordinates ℋ chart V

/-- Diagonal coordinates condition for a Haantjes algebra `ℋ`. -/
abbrev IsDiagonalCoordinates {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℋ : HaantjesAlgebra I M) (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (b : Module.Basis ι ℝ F) : Prop :=
  Haantjes.IsDiagonalCoordinates ℋ chart b

/-- Darboux–Haantjes (DH) coordinates definition (Section 2.4). -/
abbrev IsDarbouxHaantjesCoordinates {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (σ : TauCeti.SmoothTwoForm I M) (ℋ : HaantjesAlgebra I M)
    (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (ω₀ : TauCeti.SymplecticForm F) (V : ι → Submodule ℝ F) : Prop :=
  Haantjes.IsDarbouxHaantjesCoordinates σ ℋ chart ω₀ V

end Section2Recalls

/-! ### 2. Remark `\ref{rmk momentum dep}`: Functional independence of Stäckel Hamiltonians -/

section FunctionalIndependence

/-- Lifted Stäckel Hamiltonians `\ref{eq:LSH}` associated with `stackelLiftMatrix`. -/
abbrev stackelLiftHamiltonians {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ)
    (x : PhaseSpace (n + 1)) : Fin (n + 1) → ℝ :=
  stackelHamiltonians (stackelLiftMatrix S col bottom) f x

/-- Unfolding lemma for `stackelLiftHamiltonians`. -/
theorem stackelLiftHamiltonians_def {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ)
    (x : PhaseSpace (n + 1)) :
    stackelLiftHamiltonians S col bottom f x =
      stackelHamiltonians (stackelLiftMatrix S col bottom) f x := rfl

/-- **Functional Independence (`\ref{rmk momentum dep}`)**: for any invertible row-separated
generalized Stäckel matrix `S` and separated vector `f`, if in every coordinate block `r` at least
one partial derivative `∂H_{j₀}/∂q^r` or `∂H_{j₀}/∂p_r` is nonvanishing at `x`, then the
differentials `dH_0, ..., dH_{n-1}` are `ℝ`-linearly independent at `x`. -/
theorem linearIndependent_fderiv_stackelHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {f : PhaseSpace n → Fin n → ℝ}
    {x : PhaseSpace n}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdet : (S x).det ≠ 0)
    (hnondeg : ∀ r : Fin n, ∃ j₀ : Fin n,
      pderivQ r (fun y ↦ stackelHamiltonians S f y j₀) x ≠ 0 ∨
      pderivP r (fun y ↦ stackelHamiltonians S f y j₀) x ≠ 0) :
    LinearIndependent ℝ (fun j : Fin n ↦ fderiv ℝ (fun y ↦ stackelHamiltonians S f y j) x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let dQ (r : Fin n) : ℝ :=
    pderivQ r (fun y ↦ f y r) x -
      ∑ k : Fin n, pderivQ r (fun y ↦ S y r k) x * stackelHamiltonians S f x k
  let dP (r : Fin n) : ℝ :=
    pderivP r (fun y ↦ f y r) x -
      ∑ k : Fin n, pderivP r (fun y ↦ S y r k) x * stackelHamiltonians S f x k
  have hd_ne : ∀ r : Fin n, dQ r ≠ 0 ∨ dP r ≠ 0 := fun r ↦ by
    rcases hnondeg r with ⟨j₀, hj₀ | hj₀⟩
    · left
      intro h0
      apply hj₀
      rw [pderivQ_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r j₀]
      simp [dQ] at h0
      simp [h0]
    · right
      intro h0
      apply hj₀
      rw [pderivP_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r j₀]
      simp [dP] at h0
      simp [h0]
  have hvec : c ᵥ* (S x)⁻¹ = 0 := by
    ext r
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hq_eval : (∑ j : Fin n, c j • fderiv ℝ (fun y ↦ stackelHamiltonians S f y j) x)
        (qBasisVec r) = 0 := by rw [hc]; rfl
    have hp_eval : (∑ j : Fin n, c j • fderiv ℝ (fun y ↦ stackelHamiltonians S f y j) x)
        (pBasisVec r) = 0 := by rw [hc]; rfl
    simp only [sum_apply, smul_apply, smul_eq_mul, ← pderivQ_def, ← pderivP_def] at hq_eval hp_eval
    have hq_mul : (∑ j : Fin n, c j * (S x)⁻¹ j r) * dQ r = 0 := by
      rw [Finset.sum_mul]
      convert hq_eval using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderivQ_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r j, mul_assoc]
    have hp_mul : (∑ j : Fin n, c j * (S x)⁻¹ j r) * dP r = 0 := by
      rw [Finset.sum_mul]
      convert hp_eval using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pderivP_stackelHamiltonians hS_sep hf_sep hS_diff hf_diff hdet r j, mul_assoc]
    rcases hd_ne r with hq | hp
    · exact (mul_eq_zero.mp hq_mul).resolve_right hq
    · exact (mul_eq_zero.mp hp_mul).resolve_right hp
  have hmul : (c ᵥ* (S x)⁻¹) ᵥ* S x = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul (S x) (IsUnit.mk0 _ hdet),
    Matrix.vecMul_one] at hmul
  intro j
  exact congrFun hmul j

/-- Functional independence (`\ref{rmk momentum dep}`) specialized to lifted Stäckel Hamiltonians
`stackelLiftHamiltonians S col bottom f`. -/
theorem linearIndependent_fderiv_stackelLiftHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ} {x : PhaseSpace (n + 1)}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ
      (fun y : PhaseSpace (n + 1) ↦ col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdetS : (S (dropLastPhase x)).det ≠ 0) (hbot : bottom (lastQ x) (lastP x) ≠ 0)
    (hnondeg : ∀ r : Fin (n + 1), ∃ j₀ : Fin (n + 1),
      pderivQ r (fun y ↦ stackelLiftHamiltonians S col bottom f y j₀) x ≠ 0 ∨
      pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y j₀) x ≠ 0) :
    LinearIndependent ℝ
      (fun j : Fin (n + 1) ↦ fderiv ℝ (fun y ↦ stackelLiftHamiltonians S col bottom f y j) x) :=
  linearIndependent_fderiv_stackelHamiltonians (isRowSeparated_stackelLiftMatrix hS_sep col bottom)
    hf_sep (differentiableAt_stackelLiftMatrix hS_diff hcol_diff hbot_diff) hf_diff
    (by rw [det_stackelLiftMatrix]; exact mul_ne_zero hbot hdetS) hnondeg

end FunctionalIndependence

/-! ### 3. Theorem 2 (`\ref{maintheorem}`): `ωℋ` manifolds, `μ_{jr}`, and Haantjes chains -/

section MainTheorem2

/-- The explicit eigenvalue ratio `\ref{eq:mu}` of the Stäckel lift Haantjes operators:
`μ_{jr} = \tilde{ℒ}_{jr} / \tilde{ℒ}_{0r}` (where `\tilde{ℒ}_{jr}` is the `(j, r)` adjugate entry
of `stackelLiftMatrix`). -/
def liftEigenvalue {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (j r : Fin (n + 1)) : ℝ :=
  (stackelLiftMatrix S col bottom x).adjugate j r /
    (stackelLiftMatrix S col bottom x).adjugate 0 r

/-- Unfolding lemma for `liftEigenvalue`. -/
theorem liftEigenvalue_def {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (j r : Fin (n + 1)) :
    liftEigenvalue S col bottom x j r =
      (stackelLiftMatrix S col bottom x).adjugate j r /
        (stackelLiftMatrix S col bottom x).adjugate 0 r := by rfl

/-- Explicit block formula for `μ_{jr}` when `j, r < n` (`\ref{L821}`): the bottom-right entry
`bottom (lastQ x) (lastP x)` cancels whenever nonzero, leaving the seed cofactor ratio. -/
theorem liftEigenvalue_castSucc_castSucc {n : ℕ} [NeZero n]
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (hbot : bottom (lastQ x) (lastP x) ≠ 0) (j r : Fin n) :
    liftEigenvalue S col bottom x j.castSucc r.castSucc =
      (S (dropLastPhase x)).adjugate j r / (S (dropLastPhase x)).adjugate 0 r := by
  have h0 : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
  rw [liftEigenvalue_def, h0, adjugate_stackelLiftMatrix_castSucc_castSucc,
    adjugate_stackelLiftMatrix_castSucc_castSucc, mul_div_mul_left _ _ hbot]

/-- Explicit block formula for `μ_{n+1, r}` (`r < n`): zero because `\tilde{ℒ}_{n+1, r} = 0`. -/
theorem liftEigenvalue_last_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (r : Fin n) :
    liftEigenvalue S col bottom x (Fin.last n) r.castSucc = 0 := by
  rw [liftEigenvalue_def, adjugate_stackelLiftMatrix_last_castSucc, zero_div]

/-- Explicit block formula for `μ_{j, n+1}` (`j < n`, `\ref{L821}`). -/
theorem liftEigenvalue_castSucc_last {n : ℕ} [NeZero n]
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (j : Fin n) :
    liftEigenvalue S col bottom x j.castSucc (Fin.last n) =
      (∑ i : Fin n, (S (dropLastPhase x)).adjugate j i * col i (x.1 i.castSucc) (x.2 i.castSucc)) /
        (∑ i : Fin n,
          (S (dropLastPhase x)).adjugate 0 i * col i (x.1 i.castSucc) (x.2 i.castSucc)) := by
  have h0 : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
  rw [liftEigenvalue_def, h0, adjugate_stackelLiftMatrix_castSucc_last,
    adjugate_stackelLiftMatrix_castSucc_last, neg_div_neg_eq]

/-- Explicit block formula for `μ_{n+1, n+1}`. -/
theorem liftEigenvalue_last_last {n : ℕ} [NeZero n]
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) :
    liftEigenvalue S col bottom x (Fin.last n) (Fin.last n) =
      -(S (dropLastPhase x)).det /
        (∑ i : Fin n,
          (S (dropLastPhase x)).adjugate 0 i * col i (x.1 i.castSucc) (x.2 i.castSucc)) := by
  have h0 : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
  rw [liftEigenvalue_def, h0, adjugate_stackelLiftMatrix_last_last,
    adjugate_stackelLiftMatrix_castSucc_last, div_neg, neg_div]

/-- Independence of `μ_{jr}` from the lifted variable pair `(q^{n+1}, p_{n+1})` (`\ref{eq:mu}`):
whenever `dropLastPhase x = dropLastPhase y` and `bottom ≠ 0` at both points,
`liftEigenvalue S col bottom x j r = liftEigenvalue S col bottom y j r`. -/
theorem liftEigenvalue_indep_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    {x y : PhaseSpace (n + 1)} (hdrop : dropLastPhase x = dropLastPhase y)
    (hx : bottom (lastQ x) (lastP x) ≠ 0) (hy : bottom (lastQ y) (lastP y) ≠ 0)
    (j r : Fin (n + 1)) :
    liftEigenvalue S col bottom x j r = liftEigenvalue S col bottom y j r := by
  by_cases hn : n = 0
  · subst hn
    fin_cases j; fin_cases r; simp [liftEigenvalue_def]
  · have : NeZero n := ⟨hn⟩
    have hcol : ∀ i : Fin n,
        x.1 i.castSucc = y.1 i.castSucc ∧ x.2 i.castSucc = y.2 i.castSucc :=
      fun i ↦ ⟨by rw [← dropLastPhase_fst_apply x i, hdrop, dropLastPhase_fst_apply],
        by rw [← dropLastPhase_snd_apply x i, hdrop, dropLastPhase_snd_apply]⟩
    cases j using Fin.lastCases <;> cases r using Fin.lastCases
    · rw [liftEigenvalue_last_last, liftEigenvalue_last_last, hdrop]
      refine congrArg (-((S (dropLastPhase y)).det) / ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [(hcol i).1, (hcol i).2]
    · rw [liftEigenvalue_last_castSucc, liftEigenvalue_last_castSucc]
    · rw [liftEigenvalue_castSucc_last, liftEigenvalue_castSucc_last]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdrop, (hcol i).1, (hcol i).2]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdrop, (hcol i).1, (hcol i).2]
    · rw [liftEigenvalue_castSucc_castSucc S col bottom x hx,
        liftEigenvalue_castSucc_castSucc S col bottom y hy, hdrop]

/-- Proportionality of `q^r`-partial derivatives of lifted Hamiltonians with factor
`liftEigenvalue S col bottom x j r`. -/
theorem pderivQ_stackelLiftHamiltonians_eq_liftEigenvalue {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ} {x : PhaseSpace (n + 1)}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ
      (fun y : PhaseSpace (n + 1) ↦ col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdetS : (S (dropLastPhase x)).det ≠ 0) (hbot : bottom (lastQ x) (lastP x) ≠ 0)
    {r : Fin (n + 1)} (hadj0 : (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) :
    pderivQ r (fun y ↦ stackelLiftHamiltonians S col bottom f y j) x =
      liftEigenvalue S col bottom x j r *
        pderivQ r (fun y ↦ stackelLiftHamiltonians S col bottom f y 0) x := by
  let L := stackelLiftMatrix S col bottom
  have hL_det : (L x).det ≠ 0 := by rw [det_stackelLiftMatrix]; exact mul_ne_zero hbot hdetS
  have hL_sep := isRowSeparated_stackelLiftMatrix hS_sep col bottom
  have hL_diff := differentiableAt_stackelLiftMatrix hS_diff hcol_diff hbot_diff
  dsimp only [stackelLiftHamiltonians]
  rw [pderivQ_stackelHamiltonians hL_sep hf_sep hL_diff hf_diff hL_det r j,
    pderivQ_stackelHamiltonians hL_sep hf_sep hL_diff hf_diff hL_det r 0]
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    liftEigenvalue_def]
  field_simp [hL_det, hadj0]

/-- Proportionality of `p_r`-partial derivatives of lifted Hamiltonians with factor
`liftEigenvalue S col bottom x j r`. -/
theorem pderivP_stackelLiftHamiltonians_eq_liftEigenvalue {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ} {x : PhaseSpace (n + 1)}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ
      (fun y : PhaseSpace (n + 1) ↦ col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdetS : (S (dropLastPhase x)).det ≠ 0) (hbot : bottom (lastQ x) (lastP x) ≠ 0)
    {r : Fin (n + 1)} (hadj0 : (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) :
    pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y j) x =
      liftEigenvalue S col bottom x j r *
        pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y 0) x := by
  let L := stackelLiftMatrix S col bottom
  have hL_det : (L x).det ≠ 0 := by rw [det_stackelLiftMatrix]; exact mul_ne_zero hbot hdetS
  have hL_sep := isRowSeparated_stackelLiftMatrix hS_sep col bottom
  have hL_diff := differentiableAt_stackelLiftMatrix hS_diff hcol_diff hbot_diff
  dsimp only [stackelLiftHamiltonians]
  rw [pderivP_stackelHamiltonians hL_sep hf_sep hL_diff hf_diff hL_det r j,
    pderivP_stackelHamiltonians hL_sep hf_sep hL_diff hf_diff hL_det r 0]
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    liftEigenvalue_def]
  field_simp [hL_det, hadj0]

/-- Formula `\ref{eq:LSoV}`: when `∂H_0/∂p_r ≠ 0`, `μ_{jr} = (∂H_j/∂p_r) / (∂H_0/∂p_r)`. -/
theorem pderivP_stackelLift_div_eq_liftEigenvalue {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ} {x : PhaseSpace (n + 1)}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ
      (fun y : PhaseSpace (n + 1) ↦ col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hdetS : (S (dropLastPhase x)).det ≠ 0) (hbot : bottom (lastQ x) (lastP x) ≠ 0)
    {r : Fin (n + 1)} (hadj0 : (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (hp0 : pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y 0) x ≠ 0)
    (j : Fin (n + 1)) :
    pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y j) x /
        pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y 0) x =
      liftEigenvalue S col bottom x j r := by
  rw [pderivP_stackelLiftHamiltonians_eq_liftEigenvalue hS_sep hf_sep hS_diff hcol_diff hbot_diff
    hf_diff hdetS hbot hadj0 j, mul_div_cancel_right₀ _ hp0]

private theorem contDiffOn_finset_prod {ι E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {s : Finset ι} {g : ι → E' → ℝ} {t : Set E'}
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (g i) t) :
    ContDiffOn ℝ ∞ (fun x ↦ ∏ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const (c := (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem contDiffOn_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {A : E' → Matrix ι ι ℝ} {s : Set E'}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s := by
  have hEq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A x (σ i) i := by
    ext x
    exact Matrix.det_apply (A x)
  rw [hEq]
  refine ContDiffOn.sum fun σ _ ↦
    (contDiffOn_finset_prod fun i _ ↦ hA (σ i) i).const_smul _

private theorem contDiffOn_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {A : E' → Matrix ι ι ℝ} {s : Set E'}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (i j : ι) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).adjugate i j) s := by
  have hEq : (fun x ↦ (A x).adjugate i j) =
      fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext x
    exact Matrix.adjugate_apply (A x) i j
  rw [hEq]
  refine contDiffOn_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    have hconst : ContDiffOn ℝ ∞ (fun _ : E' ↦ (Pi.single i (1 : ℝ) : ι → ℝ) b) s :=
      contDiffOn_const
    simpa [Matrix.updateRow_self] using hconst
  · simpa [Matrix.updateRow_ne ha] using hA a b

private theorem contDiffOn_stackelLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {U : Set (PhaseSpace (n + 1))}
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j) U)
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc)) U)
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x)) U)
    (i j : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun x ↦ stackelLiftMatrix S col bottom x i j) U := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simpa [stackelLiftMatrix_last_last] using hbot
  · simpa [stackelLiftMatrix_last_castSucc] using contDiffOn_const
  · simpa [stackelLiftMatrix_castSucc_last] using hcol _
  · simpa [stackelLiftMatrix_castSucc_castSucc] using hS _ _

/-- Restrict a `ContDiffOn` function on `(U : Set (PhaseSpace m))` to a smooth map on `U`. -/
def restrictSmoothOn {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (g : PhaseSpace m → ℝ) (hg : ContDiffOn ℝ ∞ g (U : Set (PhaseSpace m))) :
    C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯ :=
  ⟨fun x ↦ g x.1, hg.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2⟩

/-- Pointwise evaluation of `restrictSmoothOn`. -/
@[simp] theorem restrictSmoothOn_apply {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (g : PhaseSpace m → ℝ) (hg : ContDiffOn ℝ ∞ g (U : Set (PhaseSpace m))) (x : U) :
    restrictSmoothOn U g hg x = g x.1 := by rfl

private theorem differentiableAt_of_contDiffOn {m : ℕ}
    {U : TopologicalSpace.Opens (PhaseSpace m)} {g : PhaseSpace m → ℝ}
    (hg : ContDiffOn ℝ ∞ g (U : Set (PhaseSpace m))) {x : PhaseSpace m} (hx : x ∈ U) :
    DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp) x hx).differentiableAt (U.isOpen.mem_nhds hx)

/-- `dropLastPhase` is `C^∞` smooth on `PhaseSpace (n + 1)`. -/
theorem contDiff_dropLastPhase {n : ℕ} :
    ContDiff ℝ ∞ (dropLastPhase (n := n)) := by
  let L : PhaseSpace (n + 1) →ₗ[ℝ] PhaseSpace n :=
    { toFun := dropLastPhase
      map_add' := fun x y ↦ by ext i <;> simp [dropLastPhase_def]
      map_smul' := fun c x ↦ by ext i <;> simp [dropLastPhase_def] }
  exact L.toContinuousLinearMap.contDiff

private theorem differentiableAt_S_of_contDiffOn {n : ℕ}
    {U : TopologicalSpace.Opens (PhaseSpace (n + 1))}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    {x : PhaseSpace (n + 1)} (hx : x ∈ U) (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x) := by
  let sec (y : PhaseSpace n) : PhaseSpace (n + 1) := extendPhase y (lastQ x) (lastP x)
  have hsec_diff : DifferentiableAt ℝ sec (dropLastPhase x) := by
    let L₀ : PhaseSpace n →ₗ[ℝ] PhaseSpace (n + 1) :=
      { toFun := fun y ↦ extendPhase y 0 0
        map_add' := fun u v ↦ by
          ext k <;> refine Fin.lastCases ?_ ?_ k <;> simp [extendPhase_def]
        map_smul' := fun c u ↦ by
          ext k <;> refine Fin.lastCases ?_ ?_ k <;> simp [extendPhase_def] }
    have hEq : sec = fun y ↦ L₀.toContinuousLinearMap y + extendPhase 0 (lastQ x) (lastP x) := by
      ext y k <;> refine Fin.lastCases ?_ ?_ k <;> simp [sec, L₀, extendPhase_def]
    rw [hEq]
    exact L₀.toContinuousLinearMap.differentiableAt.add_const _
  have hcomp_eq : (fun y : PhaseSpace n ↦ S y i j) =
      (fun z : PhaseSpace (n + 1) ↦ S (dropLastPhase z) i j) ∘ sec := by
    ext y; simp [sec, dropLastPhase_extendPhase]
  rw [hcomp_eq]
  have hsec_eq : sec (dropLastPhase x) = x := extendPhase_dropLastPhase x
  have hx' : sec (dropLastPhase x) ∈ U := hsec_eq.symm ▸ hx
  exact (differentiableAt_of_contDiffOn (hS i j) hx').comp (dropLastPhase x) hsec_diff

/-- Smooth eigenvalue map `μ_{jr}` on `U : Opens (PhaseSpace (n + 1))`. -/
def liftEigenvalueMap {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j r : Fin (n + 1)) : C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯ :=
  restrictSmoothOn U (fun x ↦ liftEigenvalue S col bottom x j r) <|
    (contDiffOn_matrix_adjugate (contDiffOn_stackelLiftMatrix hS hcol hbot) j r).div
      (contDiffOn_matrix_adjugate (contDiffOn_stackelLiftMatrix hS hcol hbot) 0 r)
      fun x hx ↦ hadj0 x hx r

/-- Pointwise evaluation of `liftEigenvalueMap`. -/
@[simp] theorem liftEigenvalueMap_apply {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j r : Fin (n + 1)) (x : U) :
    liftEigenvalueMap U S col bottom hS hcol hbot hadj0 j r x =
      liftEigenvalue S col bottom x.1 j r := by rfl

/-- The `(n + 1)` Haantjes operators `\ref{eq:HaaK}` associated with a Stäckel lift on `U`. -/
def liftHaantjesOp {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace (n + 1)) U :=
  diagOpOn U (liftEigenvalueMap U S col bottom hS hcol hbot hadj0 j)

/-- Unfolding lemma for `liftHaantjesOp`. -/
theorem liftHaantjesOp_def {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) :
    liftHaantjesOp U S col bottom hS hcol hbot hadj0 j =
      diagOpOn U (liftEigenvalueMap U S col bottom hS hcol hbot hadj0 j) := by rfl

/-- Each `liftHaantjesOp` lies in `haantjesAlgebraOn U`. -/
theorem liftHaantjesOp_mem {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) :
    liftHaantjesOp U S col bottom hS hcol hbot hadj0 j ∈ haantjesAlgebraOn U :=
  (mem_haantjesAlgebraOn U _).mpr ⟨_, rfl⟩

/-- The `(n + 1)` operators `liftHaantjesOp ... j` form a `C^∞(U)`-basis generating
`haantjesAlgebraOn U`. -/
theorem stackelLift_isGeneratedByBasis {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hdetS : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), (S (dropLastPhase x)).det ≠ 0)
    (hbot_ne : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), bottom (lastQ x) (lastP x) ≠ 0)
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0) :
    (haantjesAlgebraOn U).IsGeneratedByBasis
      (liftHaantjesOp U S col bottom hS hcol hbot hadj0) := by
  let L := stackelLiftMatrix S col bottom
  let μ := liftEigenvalueMap U S col bottom hS hcol hbot hadj0
  let K := liftHaantjesOp U S col bottom hS hcol hbot hadj0
  have hL_det : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), (L x).det ≠ 0 := fun x hx ↦ by
    rw [show (L x).det = bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).det from
      det_stackelLiftMatrix S col bottom x]
    exact mul_ne_zero (hbot_ne x hx) (hdetS x hx)
  have hPair := isGeneratedByBasis_pairProjOpOn U
  rw [Haantjes.HaantjesAlgebra.isGeneratedByBasis_iff] at hPair ⊢
  rcases hPair with ⟨hPairIndep, hPairSpan⟩
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc' : ∑ r : Fin (n + 1), (∑ j : Fin (n + 1), c j * μ j r) • pairProjOpOn U r = 0 := by
      have hswap : ∑ j : Fin (n + 1), c j • K j =
          ∑ r : Fin (n + 1), (∑ j : Fin (n + 1), c j * μ j r) • pairProjOpOn U r := by
        simp only [K, liftHaantjesOp, diagOpOn_def, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_smul]
      rwa [← hswap]
    have hcoeff : ∀ r : Fin (n + 1), ∑ j : Fin (n + 1), c j * μ j r = 0 :=
      (Fintype.linearIndependent_iff.mp hPairIndep) _ hc'
    ext x
    have hsum_apply : ∀ (t : Finset (Fin (n + 1)))
        (g : Fin (n + 1) → C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯),
        (∑ j ∈ t, g j) x = ∑ j ∈ t, g j x := fun t g ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha _ => simp [Finset.sum_insert ha]
    have h0 : ∑ r : Fin (n + 1),
        (∑ j : Fin (n + 1), c j x * ((L x.1).adjugate j r / (L x.1).adjugate 0 r)) *
          ((L x.1).adjugate 0 r * L x.1 r k) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        have hr := congrArg (fun f : C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯ ↦ f x) (hcoeff r)
        rw [hsum_apply] at hr
        change ∑ j : Fin (n + 1), c j x * ((L x.1).adjugate j r / (L x.1).adjugate 0 r) = 0 at hr
        rw [hr, zero_mul]
    have hsum : ∑ r : Fin (n + 1),
        (∑ j : Fin (n + 1), c j x * ((L x.1).adjugate j r / (L x.1).adjugate 0 r)) *
          ((L x.1).adjugate 0 r * L x.1 r k) = c k x * (L x.1).det := by
      calc
        ∑ r : Fin (n + 1),
            (∑ j : Fin (n + 1), c j x * ((L x.1).adjugate j r / (L x.1).adjugate 0 r)) *
              ((L x.1).adjugate 0 r * L x.1 r k)
          = ∑ r : Fin (n + 1), ∑ j : Fin (n + 1),
              c j x * ((L x.1).adjugate j r * L x.1 r k) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hadj := hadj0 x.1 x.2 r
            change (L x.1).adjugate 0 r ≠ 0 at hadj
            field_simp [hadj]
        _ = ∑ j : Fin (n + 1), c j x * ∑ r : Fin (n + 1), (L x.1).adjugate j r * L x.1 r k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
        _ = ∑ j : Fin (n + 1), c j x * (if j = k then (L x.1).det else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j x * ·) ?_
            have hmul := congrFun (congrFun (Matrix.adjugate_mul (L x.1)) j) k
            simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hmul
        _ = c k x * (L x.1).det := by simp
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hL_det x.1 x.2)
  · rintro A ⟨j, rfl⟩
    exact (Haantjes.HaantjesAlgebra.mem_toSubmodule _ _).mpr
      (liftHaantjesOp_mem U S col bottom hS hcol hbot hadj0 j)
  · rw [← hPairSpan, Submodule.span_le]
    rintro A ⟨r, rfl⟩
    let hL_cd := contDiffOn_stackelLiftMatrix hS hcol hbot
    let hdet_cd : ContDiffOn ℝ ∞ (fun x ↦ (L x).det) (U : Set (PhaseSpace (n + 1))) :=
      contDiffOn_matrix_det hL_cd
    let hadj_cd := contDiffOn_matrix_adjugate hL_cd 0 r
    let w (j : Fin (n + 1)) : C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯ :=
      restrictSmoothOn U (fun x ↦ (L x).adjugate 0 r * (L x).det⁻¹ * L x r j) <|
        ((hadj_cd.mul (ContDiffOn.inv hdet_cd hL_det)).mul (hL_cd r j))
    have hcomb : ∑ j : Fin (n + 1), w j • K j = pairProjOpOn U r := by
      have hswap : ∑ j : Fin (n + 1), w j • K j =
          ∑ s : Fin (n + 1), (∑ j : Fin (n + 1), w j * μ j s) • pairProjOpOn U s := by
        simp only [K, liftHaantjesOp, diagOpOn_def, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_smul]
      rw [hswap]
      have hcoeff : ∀ s : Fin (n + 1),
          ∑ j : Fin (n + 1), w j * μ j s = if s = r then 1 else 0 := fun s ↦ by
        ext x
        have heval : (∑ j : Fin (n + 1), w j * μ j s) x =
            ((L x.1).adjugate 0 r / (L x.1).adjugate 0 s) * (L x.1).det⁻¹ *
              ∑ j : Fin (n + 1), L x.1 r j * (L x.1).adjugate j s := by
          have hsum_apply : ∀ (t : Finset (Fin (n + 1)))
              (g : Fin (n + 1) → C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯),
              (∑ j ∈ t, g j) x = ∑ j ∈ t, g j x := fun t g ↦ by
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | insert a t ha ih => simp [Finset.sum_insert ha]
          rw [hsum_apply]
          calc
            ∑ j : Fin (n + 1), (w j * μ j s) x
              = ∑ j : Fin (n + 1),
                  ((L x.1).adjugate 0 r / (L x.1).adjugate 0 s) * (L x.1).det⁻¹ *
                    (L x.1 r j * (L x.1).adjugate j s) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                change ((L x.1).adjugate 0 r * (L x.1).det⁻¹ * L x.1 r j) *
                    ((L x.1).adjugate j s / (L x.1).adjugate 0 s) = _
                ring
            _ = _ := by rw [← Finset.mul_sum]
        rw [heval]
        have hmul := congrFun (congrFun (Matrix.mul_adjugate (L x.1)) r) s
        have hsum_mul : ∑ j : Fin (n + 1), L x.1 r j * (L x.1).adjugate j s =
            if r = s then (L x.1).det else 0 := by
          simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hmul
        rw [hsum_mul]
        by_cases hrs : s = r
        · subst hrs
          have hd := hL_det x.1 x.2
          have ha := hadj0 x.1 x.2 s
          change (L x.1).adjugate 0 s ≠ 0 at ha
          simp [hd, ha]
        · have hsr : r ≠ s := Ne.symm hrs
          simp [hrs, hsr]
      simp_rw [hcoeff]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hrs; simp [hrs]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [← hcomb]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (w j) (Submodule.subset_span (Set.mem_range_self j))

/-- **Main Theorem 2 (`Theorem \ref{maintheorem}`)**: for any smooth invertible Stäckel lift
`(S, col, bottom, f)` with nonvanishing `0`-th cofactor column `adjugate 0 r ≠ 0` and
`∂H_0/∂p_r ≠ 0` on an open set `U ⊆ PhaseSpace (n + 1)`:
1. `(U, paperOmegaOn U, haantjesAlgebraOn U)` (and `(U, stdOmegaOn U, haantjesAlgebraOn U)`) is a
   symplectic-Haantjes (`ωℋ`) manifold;
2. The operators `liftHaantjesOp ... j` (`\ref{eq:HaaK}`) belong to and freely generate
   `haantjesAlgebraOn U`;
3. `H_0` generates a Haantjes chain `\ref{eq:MHchain}` of length `n + 1` with potential functions
   `H_0, ..., H_n`, i.e., `K_j^T dH_0 = dH_j` for every `j`. -/
theorem stackelLift_isSymplecticHaantjes_and_generatesHaantjesChain {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ)
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ f x i)
      (U : Set (PhaseSpace (n + 1))))
    (hdetS : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), (S (dropLastPhase x)).det ≠ 0)
    (hbot_ne : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), bottom (lastQ x) (lastP x) ≠ 0)
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (hp0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      pderivP r (fun y ↦ stackelLiftHamiltonians S col bottom f y 0) x ≠ 0) :
    let L := stackelLiftMatrix S col bottom
    let H (j : Fin (n + 1)) : C^∞⟮𝓘(ℝ, PhaseSpace (n + 1)), U; ℝ⟯ :=
      restrictSmoothOn U (fun x ↦ stackelLiftHamiltonians S col bottom f x j) <| by
        have hL_cd := contDiffOn_stackelLiftMatrix hS hcol hbot
        have hL_det : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), (L x).det ≠ 0 := fun x hx ↦ by
          rw [show (L x).det = bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).det from
            det_stackelLiftMatrix S col bottom x]
          exact mul_ne_zero (hbot_ne x hx) (hdetS x hx)
        have hEq : (fun x ↦ stackelLiftHamiltonians S col bottom f x j) =
            fun x ↦ (L x).det⁻¹ * ∑ k : Fin (n + 1), (L x).adjugate j k * f x k := by
          ext x
          by_cases hx : (L x).det = 0
          · simp [stackelLiftHamiltonians, stackelHamiltonians_apply, L, Matrix.inv_def, hx]
          · exact stackelHamiltonians_eq_adjugate L f x hx j
        rw [hEq]
        exact (ContDiffOn.inv (contDiffOn_matrix_det hL_cd) hL_det).mul
          (ContDiffOn.sum fun k _ ↦ (contDiffOn_matrix_adjugate hL_cd j k).mul (hf k))
    let K := liftHaantjesOp U S col bottom hS hcol hbot hadj0
    Haantjes.IsSymplecticHaantjes (paperOmegaOn U) (haantjesAlgebraOn U) ∧
      Haantjes.IsSymplecticHaantjes (stdOmegaOn U) (haantjesAlgebraOn U) ∧
      (haantjesAlgebraOn U).IsGeneratedByBasis K ∧
      (∀ j : Fin (n + 1),
        (K j).transposeOneForm
            (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace (n + 1)) 0 (TauCeti.SmoothForm.ofFunction (H 0))) =
          TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace (n + 1)) 0 (TauCeti.SmoothForm.ofFunction (H j))) ∧
      Haantjes.GeneratesHaantjesChain (haantjesAlgebraOn U) (n + 1) (H 0) := by
  intro L H K
  have hH_cd (j : Fin (n + 1)) :
      ContDiffOn ℝ ∞ (fun x ↦ stackelLiftHamiltonians S col bottom f x j)
        (U : Set (PhaseSpace (n + 1))) := by
    have hL_cd := contDiffOn_stackelLiftMatrix hS hcol hbot
    have hL_det : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), (L x).det ≠ 0 := fun x hx ↦ by
      rw [show (L x).det = bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).det from
        det_stackelLiftMatrix S col bottom x]
      exact mul_ne_zero (hbot_ne x hx) (hdetS x hx)
    have hEq : (fun x ↦ stackelLiftHamiltonians S col bottom f x j) =
        fun x ↦ (L x).det⁻¹ * ∑ k : Fin (n + 1), (L x).adjugate j k * f x k := by
      ext x
      by_cases hx : (L x).det = 0
      · simp [stackelLiftHamiltonians, stackelHamiltonians_apply, L, Matrix.inv_def, hx]
      · exact stackelHamiltonians_eq_adjugate L f x hx j
    rw [hEq]
    exact (ContDiffOn.inv (contDiffOn_matrix_det hL_cd) hL_det).mul
      (ContDiffOn.sum fun k _ ↦ (contDiffOn_matrix_adjugate hL_cd j k).mul (hf k))
  have hKgen : (haantjesAlgebraOn U).IsGeneratedByBasis K :=
    stackelLift_isGeneratedByBasis U S col bottom hS hcol hbot hdetS hbot_ne hadj0
  have hchain_eq : ∀ j : Fin (n + 1),
      (K j).transposeOneForm
          (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace (n + 1)) 0 (TauCeti.SmoothForm.ofFunction (H 0))) =
        TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace (n + 1)) 0 (TauCeti.SmoothForm.ofFunction (H j)) := by
    intro j
    refine transposeOneForm_diagOpOn_ofFunction U
      (liftEigenvalueMap U S col bottom hS hcol hbot hadj0 j) (H j) (H 0)
      (fun x ↦ stackelLiftHamiltonians S col bottom f x j)
      (fun x ↦ stackelLiftHamiltonians S col bottom f x 0)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun x ↦ differentiableAt_of_contDiffOn (hH_cd j) x.2)
      (fun x ↦ differentiableAt_of_contDiffOn (hH_cd 0) x.2) ?_ ?_
    · intro x r
      exact pderivQ_stackelLiftHamiltonians_eq_liftEigenvalue hS_sep hf_sep
        (differentiableAt_S_of_contDiffOn hS x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hcol i) x.2)
        (differentiableAt_of_contDiffOn hbot x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hf i) x.2)
        (hdetS x.1 x.2) (hbot_ne x.1 x.2) (hadj0 x.1 x.2 r) j
    · intro x r
      exact pderivP_stackelLiftHamiltonians_eq_liftEigenvalue hS_sep hf_sep
        (differentiableAt_S_of_contDiffOn hS x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hcol i) x.2)
        (differentiableAt_of_contDiffOn hbot x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hf i) x.2)
        (hdetS x.1 x.2) (hbot_ne x.1 x.2) (hadj0 x.1 x.2 r) j
  refine ⟨isSymplecticHaantjes_paperOmegaOn U, isSymplecticHaantjes_stdOmegaOn U, hKgen,
    hchain_eq, (Haantjes.generatesHaantjesChain_iff _ _ _).mpr ⟨K, hKgen, ?_, ?_⟩⟩
  · intro j
    rw [hchain_eq j]
    have hsq := LinearMap.congr_fun
      (TauCeti.mextDerivₗ_comp_mextDerivₗ (M := U) (F := ℝ) 𝓘(ℝ, PhaseSpace (n + 1)) 0)
      (TauCeti.SmoothForm.ofFunction (H j))
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hsq
  · intro x
    have hlin : LinearIndependent ℝ
        (fun j : Fin (n + 1) ↦ fderiv ℝ (fun y ↦ stackelLiftHamiltonians S col bottom f y j) x.1) :=
      linearIndependent_fderiv_stackelLiftHamiltonians hS_sep hf_sep
        (differentiableAt_S_of_contDiffOn hS x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hcol i) x.2)
        (differentiableAt_of_contDiffOn hbot x.2)
        (fun i ↦ differentiableAt_of_contDiffOn (hf i) x.2)
        (hdetS x.1 x.2) (hbot_ne x.1 x.2)
        fun r ↦ ⟨0, Or.inr (hp0 x.1 x.2 r)⟩
    rw [Fintype.linearIndependent_iff] at hlin ⊢
    intro c hc j
    let e : TangentSpace 𝓘(ℝ, PhaseSpace (n + 1)) x ≃L[ℝ] PhaseSpace (n + 1) :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace (n + 1))) x).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
    refine hlin c ?_ j
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw := congrArg (fun φ : TangentSpace 𝓘(ℝ, PhaseSpace (n + 1)) x →L[ℝ] ℝ ↦ φ (e.symm w)) hc
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at hw ⊢
    convert hw using 1
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
    rw [hchain_eq k, Haantjes.oneFormCovector_apply, TauCeti.mextDerivₗ_zero_apply]
    simp only [TauCeti.SmoothForm.ofFunction_apply_zero]
    have hmf : mvfderiv 𝓘(ℝ, PhaseSpace (n + 1)) (H k) x (e.symm w) =
        fderiv ℝ (fun y ↦ stackelLiftHamiltonians S col bottom f y k) x.1 (e (e.symm w)) := by
      have heq : (H k : U → ℝ) =
          (fun y ↦ stackelLiftHamiltonians S col bottom f y k) ∘ Subtype.val := rfl
      rw [mvfderiv_apply_eq_mfderiv_apply, heq,
        mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2
          (differentiableAt_of_contDiffOn (hH_cd k) x.2))
          ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply]
      rfl
    rw [hmf, e.apply_symm_apply w]

end MainTheorem2

/-! ### 4. Remark on fiber non-projectability along `T*\tilde{Q}` -/

section FiberProjectability

private def openTsEquiv {m : ℕ} {U : TopologicalSpace.Opens (PhaseSpace m)} (x : U) :
    PhaseSpace m ≃L[ℝ] TangentSpace 𝓘(ℝ, PhaseSpace m) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm.trans
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).symm

private theorem diagOpOn_openTs_basis {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) (x : U) (a : Fin m ⊕ Fin m) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
          (diagOpOn U lam x (openTsEquiv x (Haantjes.phaseSpaceStdBasis m a)))) =
      Sum.elim (fun r ↦ lam r x) (fun r ↦ lam r x) a • Haantjes.phaseSpaceStdBasis m a := by
  have h1 := diagBasisOpOn_apply_basis U (Haantjes.phaseSpaceStdBasis m) (Sum.elim lam lam) x a
  have h1' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1) h1
  rw [diagOpOn_eq_diagBasisOpOn]
  refine h1'.trans ((NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _).trans ?_)
  rcases a with r | r <;> rfl

private theorem fromTangentSpace_diagOpOn_apply {m : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) (x : U) (w : PhaseSpace m) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
          (diagOpOn U lam x
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).symm
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm w)))) =
      ∑ r : Fin m, ((w.1 r * lam r x) • qBasisVec r + (w.2 r * lam r x) • pBasisVec r) := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
        (diagOpOn U lam x (openTsEquiv x w))) = _
  have hw_decomp : w = ∑ r : Fin m, (w.1 r • qBasisVec r + w.2 r • pBasisVec r) :=
    phaseSpace_eq_sum_basis w
  have hqb (r : Fin m) : qBasisVec r = Haantjes.phaseSpaceStdBasis m (Sum.inl r) := by
    rw [qBasisVec_def, Haantjes.phaseSpaceStdBasis_inl]
  have hpb (r : Fin m) : pBasisVec r = Haantjes.phaseSpaceStdBasis m (Sum.inr r) := by
    rw [pBasisVec_def, Haantjes.phaseSpaceStdBasis_inr]
  conv_lhs => rw [hw_decomp]
  simp only [map_sum, map_add, map_smul, hqb, hpb, diagOpOn_openTs_basis,
    Sum.elim_inl, Sum.elim_inr, smul_smul]

/-- An operator field `K` on `U ⊆ PhaseSpace m` is *fiber-projectable* onto the configuration
space if its coordinate matrix in the Darboux basis `phaseSpaceStdBasis m` is invariant along the
momentum fibers `x₁.1 = x₂.1`. -/
def IsFiberProjectable {m : ℕ} {U : TopologicalSpace.Opens (PhaseSpace m)}
    (K : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U) : Prop :=
  ∀ x₁ x₂ : U, x₁.1.1 = x₂.1.1 → ∀ w : PhaseSpace m,
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x₁.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₁
          (K x₁ ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₁).symm
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₁.1).symm w)))) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x₂.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₂
          (K x₂ ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₂).symm
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₂.1).symm w))))

/-- Characterization of fiber projectability for `diagOpOn U lam`: `diagOpOn U lam` is
fiber-projectable iff every eigenvalue function `lam r` is constant along each momentum fiber. -/
theorem isFiberProjectable_diagOpOn_iff {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m))
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    IsFiberProjectable (diagOpOn U lam) ↔
      ∀ x₁ x₂ : U, x₁.1.1 = x₂.1.1 → ∀ r : Fin m, lam r x₁ = lam r x₂ := by
  constructor
  · intro h x₁ x₂ hq r
    have hw := h x₁ x₂ hq (Haantjes.phaseSpaceStdBasis m (Sum.inl r))
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) x₁.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₁
          (diagOpOn U lam x₁ (openTsEquiv x₁ (Haantjes.phaseSpaceStdBasis m (Sum.inl r))))) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x₂.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x₂
          (diagOpOn U lam x₂ (openTsEquiv x₂ (Haantjes.phaseSpaceStdBasis m (Sum.inl r))))) at hw
    rw [diagOpOn_openTs_basis, diagOpOn_openTs_basis, Sum.elim_inl, Sum.elim_inl] at hw
    have hw_r := congrArg (fun z : PhaseSpace m ↦ z.1 r) hw
    have hs (x : U) : (lam r x • Haantjes.phaseSpaceStdBasis m (Sum.inl r)).1 r = lam r x := by
      rw [Haantjes.phaseSpaceStdBasis_inl]
      simp
    rw [hs x₁, hs x₂] at hw_r
    exact hw_r
  · intro h x₁ x₂ hq w
    rw [fromTangentSpace_diagOpOn_apply, fromTangentSpace_diagOpOn_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [h x₁ x₂ hq r]

/-- Configuration-only lifts (`col` and `bottom` independent of momenta) always produce
fiber-projectable Haantjes operators (`Remark`, Section 4.1). -/
theorem isFiberProjectable_liftHaantjesOp_of_configOnly {n : ℕ}
    (U : TopologicalSpace.Opens (PhaseSpace (n + 1)))
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (hS_cfg : IsConfigRowSeparated S)
    (hcol_cfg : ∀ i q p₁ p₂, col i q p₁ = col i q p₂)
    (hbot_cfg : ∀ q p₁ p₂, bottom q p₁ = bottom q p₂)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace (n + 1))))
    (hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace (n + 1) ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace (n + 1))))
    (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace (n + 1) ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace (n + 1))))
    (hadj0 : ∀ x ∈ (U : Set (PhaseSpace (n + 1))), ∀ r : Fin (n + 1),
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0)
    (j : Fin (n + 1)) :
    IsFiberProjectable (liftHaantjesOp U S col bottom hS hcol hbot hadj0 j) := by
  rw [liftHaantjesOp, isFiberProjectable_diagOpOn_iff]
  intro x₁ x₂ hq r
  change liftEigenvalue S col bottom x₁.1 j r = liftEigenvalue S col bottom x₂.1 j r
  have hmat : stackelLiftMatrix S col bottom x₁.1 = stackelLiftMatrix S col bottom x₂.1 := by
    ext a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · rw [stackelLiftMatrix_last_last, stackelLiftMatrix_last_last, lastQ_apply, lastQ_apply, hq]
      exact hbot_cfg _ _ _
    · rw [stackelLiftMatrix_last_castSucc, stackelLiftMatrix_last_castSucc]
    · rw [stackelLiftMatrix_castSucc_last, stackelLiftMatrix_castSucc_last, hq]
      exact hcol_cfg _ _ _ _
    · rw [stackelLiftMatrix_castSucc_castSucc, stackelLiftMatrix_castSucc_castSucc]
      refine isConfigRowSeparated_iff.mp hS_cfg _ _ _ _ ?_
      rw [dropLastPhase_fst_apply, dropLastPhase_fst_apply, hq]
  simp only [liftEigenvalue_def, hmat]

/-- Explicit witness (`Remark`, Section 4.1): a genuine momentum-dependent Stäckel lift
(`S = !![0, 1/2; 1, -1/2]`, `col 0 q p = -p`, `col 1 q p = -1`, `bottom q p = 1`) yields a
Haantjes operator that is *not* fiber-projectable along `T*\tilde{Q}`. -/
theorem exists_nonProjectable_stackelLift_haantjesOp :
    ∃ (U : TopologicalSpace.Opens (PhaseSpace 3))
      (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
      (hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ S (dropLastPhase x) i j)
        (U : Set (PhaseSpace 3)))
      (hcol : ∀ i, ContDiffOn ℝ ∞
        (fun x : PhaseSpace 3 ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
        (U : Set (PhaseSpace 3)))
      (hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ bottom (lastQ x) (lastP x))
        (U : Set (PhaseSpace 3)))
      (hadj0 : ∀ x ∈ (U : Set (PhaseSpace 3)), ∀ r : Fin 3,
        (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0),
      ¬ IsFiberProjectable (liftHaantjesOp U S col bottom hS hcol hbot hadj0 1) := by
  let U : TopologicalSpace.Opens (PhaseSpace 3) :=
    ⟨{ x : PhaseSpace 3 | x.2 0 + 1 ≠ 0 },
      isOpen_ne.preimage (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        continuous_snd).add continuous_const)⟩
  let S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 1 / 2; 1, -(1 / 2)]
  let col : Fin 2 → ℝ → ℝ → ℝ := fun i _ p ↦ if i = 0 then -p else -1
  let bottom : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hS : ∀ i j, ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ S (dropLastPhase x) i j)
      (U : Set (PhaseSpace 3)) := fun i j ↦ contDiffOn_const
  have hcol : ∀ i, ContDiffOn ℝ ∞
      (fun x : PhaseSpace 3 ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace 3)) := fun i ↦ by
    fin_cases i
    · refine ContDiff.contDiffOn ?_
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).neg)
    · exact contDiffOn_const
  have hbot : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ bottom (lastQ x) (lastP x))
      (U : Set (PhaseSpace 3)) := contDiffOn_const
  have hadj0 : ∀ x ∈ (U : Set (PhaseSpace 3)), ∀ r : Fin 3,
      (stackelLiftMatrix S col bottom x).adjugate 0 r ≠ 0 := by
    intro x hx r
    fin_cases r <;> dsimp
    · change (stackelLiftMatrix S col bottom x).adjugate (0 : Fin 2).castSucc
          (0 : Fin 2).castSucc ≠ 0
      rw [adjugate_stackelLiftMatrix_castSucc_castSucc]
      simp [S, Matrix.adjugate_fin_two, bottom]
    · change (stackelLiftMatrix S col bottom x).adjugate (0 : Fin 2).castSucc
          (1 : Fin 2).castSucc ≠ 0
      rw [adjugate_stackelLiftMatrix_castSucc_castSucc]
      simp [S, Matrix.adjugate_fin_two, bottom]
    · change (stackelLiftMatrix S col bottom x).adjugate (0 : Fin 2).castSucc (Fin.last 2) ≠ 0
      rw [adjugate_stackelLiftMatrix_castSucc_last]
      have hne : x.2 0 + 1 ≠ 0 := hx
      have heq : -(∑ i : Fin 2, (S (dropLastPhase x)).adjugate 0 i *
          col i (x.1 i.castSucc) (x.2 i.castSucc)) = -(1 / 2) * (x.2 0 + 1) := by
        simp [Fin.sum_univ_two, S, col, Matrix.adjugate_fin_two]
        ring
      rw [heq]
      exact mul_ne_zero (by norm_num) hne
  refine ⟨U, S, col, bottom, hS, hcol, hbot, hadj0, ?_⟩
  rw [liftHaantjesOp, isFiberProjectable_diagOpOn_iff]
  intro hproj
  let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (2 : ℝ)
  let x₁ : U := ⟨(0, p₁), by
    change p₁ 0 + 1 ≠ 0
    simp [p₁]⟩
  let x₂ : U := ⟨(0, p₂), by
    change p₂ 0 + 1 ≠ 0
    simp [p₂]
    norm_num⟩
  have hmu := hproj x₁ x₂ rfl 2
  change liftEigenvalue S col bottom x₁.1 (1 : Fin 2).castSucc (Fin.last 2) =
    liftEigenvalue S col bottom x₂.1 (1 : Fin 2).castSucc (Fin.last 2) at hmu
  rw [liftEigenvalue_castSucc_last, liftEigenvalue_castSucc_last] at hmu
  have h1 : (∑ i : Fin 2, (S (dropLastPhase x₁.1)).adjugate 1 i *
      col i (x₁.1.1 i.castSucc) (x₁.1.2 i.castSucc)) /
      (∑ i : Fin 2, (S (dropLastPhase x₁.1)).adjugate 0 i *
      col i (x₁.1.1 i.castSucc) (x₁.1.2 i.castSucc)) = 1 := by
    simp [x₁, p₁, Fin.sum_univ_two, S, col, Matrix.adjugate_fin_two, PiLp.single_apply]
    norm_num
  have h2 : (∑ i : Fin 2, (S (dropLastPhase x₂.1)).adjugate 1 i *
      col i (x₂.1.1 i.castSucc) (x₂.1.2 i.castSucc)) /
      (∑ i : Fin 2, (S (dropLastPhase x₂.1)).adjugate 0 i *
      col i (x₂.1.1 i.castSucc) (x₂.1.2 i.castSucc)) = 4 / 3 := by
    simp [x₂, p₂, Fin.sum_univ_two, S, col, Matrix.adjugate_fin_two, PiLp.single_apply]
    norm_num
  rw [h1, h2] at hmu
  norm_num at hmu

end FiberProjectability

end Papers.arxiv_2509_19950
