module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Fischer, Claudio F. Paganini,
   "Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system",
   arXiv:2504.19272 (v1), https://arxiv.org/abs/2504.19272, DOI:
   https://doi.org/10.1088/1361-6382/ae2379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19272.Defs
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Geometry.Lorentzian.CauchyDevelopment
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Subsystems, Pauli Exclusion, Position Observables, and Born's Rule Conjecture

Formalization of Section 3.0–3.1 ("A Viable Ontology of CFS" & "Observables",
`main.tex:453-700`) of Fischer and Paganini (arXiv:2504.19272v1):

* **Auxiliary Hilbert spaces & subsystems (`main.tex:461-499`)**: `AuxiliaryHilbertSpace`,
  `Subsystem`, `totalSystem`, `particleNumber`, and one-particle subsystems.
* **Occupation number & Pauli exclusion principle (`main.tex:530-558`)**: `occupationNumber`,
  `pauliExclusionPrinciple` ($0 \le \langle u, \omega_A u\rangle \le 1$), vanishing outside $\H$,
  and unit occupation for unit vectors inside $\H$.
* **Position observables & positivity (`def:observables`,
  `prop:positivity-of-the-spacetime-observables`, `main.tex:601-694`)**: `positionObservable`,
  `expectationValue`, non-negativity for every subsystem
  (`prop_positivity_of_spacetime_observables_one`), localization onto $U \cap M$
  (`cor_expectationValue_inter_spacetime`), and total-system spacetime volume law
  (`prop_total_volume_of_subset_regular`).
* **Errata Item 1 (`prop:positivity-of-the-spacetime-observables`, part 2, `main.tex:623`)**:
  concrete `CausalFermionSystem` counterexamples (`errata_positivity_two_disproof_zero_op`,
  `errata_positivity_two_disproof_non_atomic_point`) showing `𝒪(U) = 0 ↔ M ∩ U = ∅` fails at
  `x = 0` and on closed measure-zero support singletons, plus sharp repairs
  (`prop_positivity_two_repair_open` for open `U` under `0 ∉ U`, and exact
  `prop_positivity_two_repair_iff`).
* **Born's Rule Conjecture (`main.tex:669-674`, citing Finster–Reintjes, *Adv. Theor. Math. Phys.*
  19 (2015), 761–803)**: formulated on canonical `TauCeti.Manifold.IsGloballyHyperbolic`,
  `IsCauchySurface`, `IsCompact`, `SimplyConnectedSpace`, and `Lorentzian.cauchyDevelopment`.

## Source correspondence

* `main.tex`, Section 3.0–3.1 (L453–700).

## Formalization Notes

* `prop:positivity-of-the-spacetime-observables` part 2 (`main.tex:623, 636–642`): disproved and
  sharply repaired below.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2504_19272

section SubsystemsAndPauli

/-- **Auxiliary Hilbert space** (`main.tex:461-464`): a Hilbert space `H_aux` containing a
closed isometric embedding `embed : H →ₗᵢ[ℂ] H_aux` onto a strict subspace
`embed.toLinearMap.range < ⊤`. -/
structure AuxiliaryHilbertSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (H_aux : Type*) [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] where
  /-- Isometric linear embedding $\mathcal{H} \hookrightarrow \tilde{\mathcal{H}}$. -/
  embed : H →ₗᵢ[ℂ] H_aux
  /-- Strictness of the embedding ($\dim \tilde{\mathcal{H}} > \dim \mathcal{H}$). -/
  strict_subspace : embed.toLinearMap.range < ⊤

/-- Embedded copy of `H` inside `H_aux`. -/
def AuxiliaryHilbertSpace.physicalSubspace {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) : Submodule ℂ H_aux :=
  aux.embed.toLinearMap.range

theorem AuxiliaryHilbertSpace.isClosed_physicalSubspace {H H_aux : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) :
    IsClosed (aux.physicalSubspace : Set H_aux) := by
  rw [AuxiliaryHilbertSpace.physicalSubspace]
  have hcomp : IsComplete ((aux.embed : H → H_aux) '' Set.univ) :=
    (LinearIsometry.isComplete_image_iff aux.embed (s := Set.univ)).mpr
      (completeSpace_iff_isComplete_univ.mp inferInstance)
  rw [Set.image_univ] at hcomp
  exact hcomp.isClosed

/-- **Subsystem** (`main.tex:486-491`): a closed subspace `subspace ≤ aux.physicalSubspace`
together with its orthogonal projection `ω_A : H_aux →L[ℂ] H_aux`. -/
structure Subsystem {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux) where
  /-- The underlying sub-Hilbert space $\mathcal{H}_A \subseteq \mathcal{H} \subset
  \tilde{\mathcal{H}}$. -/
  subspace : Submodule ℂ H_aux
  /-- Closure of $\mathcal{H}_A$ in $\tilde{\mathcal{H}}$. -/
  isClosed : IsClosed (subspace : Set H_aux)
  /-- Inclusion $\mathcal{H}_A \subseteq \mathcal{H}$. -/
  le_physical : subspace ≤ aux.physicalSubspace

/-- Orthogonal projection `ω_A : H_aux →L[ℂ] H_aux` onto `sub.subspace`. -/
def Subsystem.proj {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux) :
    H_aux →L[ℂ] H_aux :=
  let _ : CompleteSpace sub.subspace := sub.isClosed.completeSpace_coe
  let _ : sub.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  sub.subspace.starProjection

theorem Subsystem.proj_def {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux)
    [sub.subspace.HasOrthogonalProjection] :
    sub.proj = sub.subspace.starProjection := by
  unfold Subsystem.proj
  congr 1

/-- The **total system** $(\mathcal{H}, \Omega)$ (`main.tex:475-490`). -/
def totalSystem {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux) : Subsystem aux where
  subspace := aux.physicalSubspace
  isClosed := aux.isClosed_physicalSubspace
  le_physical := le_rfl

@[simp]
theorem totalSystem_subspace {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux) :
    (totalSystem aux).subspace = aux.physicalSubspace := by
  rw [totalSystem]

/-- One-particle subsystem $(\mathbb{C} u, |u\rangle\langle u|)$ for `u ∈ aux.physicalSubspace`
(`main.tex:493`). -/
def oneParticleSubsystem {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux)
    (u : H_aux) (hu : u ∈ aux.physicalSubspace) : Subsystem aux where
  subspace := Submodule.span ℂ {u}
  isClosed := (Submodule.span ℂ {u}).isClosed_of_finiteDimensional
  le_physical := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)

/-- **Particle number** $\mathrm{tr}_{\tilde{\mathcal{H}}} \omega_A$ (`main.tex:489`). -/
def particleNumber {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux) : ℂ :=
  sub.proj.operatorTrace

theorem particleNumber_def {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux) :
    particleNumber sub = sub.proj.operatorTrace := by
  rw [particleNumber]

/-- In finite dimension, an auxiliary Hilbert space strictly increases dimension:
`Module.finrank ℂ H < Module.finrank ℂ H_aux` (`main.tex:462`). -/
theorem finrank_lt_finrank_of_auxiliaryHilbertSpace {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] [FiniteDimensional ℂ H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) :
    Module.finrank ℂ H < Module.finrank ℂ H_aux := by
  rw [← LinearMap.finrank_range_of_inj aux.embed.injective]
  exact Submodule.finrank_lt aux.strict_subspace.ne

/-- Orthonormal-basis rank-one decomposition $\Omega = \sum_{i=1}^N |u_i\rangle\langle u_i|$ of the
total-system projection (`main.tex:497`). -/
theorem totalSystem_proj_eq_sum_rankOne {H H_aux ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] [Fintype ι]
    (aux : AuxiliaryHilbertSpace H H_aux) (u : OrthonormalBasis ι ℂ H) :
    (totalSystem aux).proj =
      ∑ i : ι, InnerProductSpace.rankOne ℂ (aux.embed (u i)) (aux.embed (u i)) := by
  have _ : CompleteSpace aux.embed.toLinearMap.range :=
    aux.isClosed_physicalSubspace.completeSpace_coe
  have _ : aux.embed.toLinearMap.range.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have _ : CompleteSpace (totalSystem aux).subspace :=
    (totalSystem aux).isClosed.completeSpace_coe
  have _ : (totalSystem aux).subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [Subsystem.proj_def]
  have hsub : (totalSystem aux).subspace.starProjection =
      aux.embed.toLinearMap.range.starProjection := rfl
  rw [hsub, (u.map aux.embed.equivRange).starProjection_eq_sum_rankOne]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [OrthonormalBasis.map_apply]

/-- For a finite-dimensional physical Hilbert space `H`, the particle number of the total system
equals `dim H`: $\mathrm{tr}_{\tilde{\mathcal{H}}}[\Omega] = \dim \mathcal{H}$
(`main.tex:477`). -/
theorem particleNumber_totalSystem {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux]
    (aux : AuxiliaryHilbertSpace H H_aux) :
    particleNumber (totalSystem aux) = (Module.finrank ℂ H : ℂ) := by
  let u := stdOrthonormalBasis ℂ H
  rw [particleNumber_def, totalSystem_proj_eq_sum_rankOne aux u,
    ContinuousLinearMap.operatorTrace_finset_sum]
  · simp_rw [ContinuousLinearMap.operatorTrace_rankOne]
    simp
  · intro i _
    exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (ContinuousLinearMap.rankOne_mem_traceClass _ _) _

/-- **Occupation number** $\langle u, \omega_A u\rangle$ (`main.tex:530-532`). -/
def occupationNumber {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux)
    (u : H_aux) : ℝ :=
  (⟪u, sub.proj u⟫_ℂ).re

theorem occupationNumber_def {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux)
    (u : H_aux) : occupationNumber sub u = (⟪u, sub.proj u⟫_ℂ).re := by
  rw [occupationNumber]

/-- **Pauli Exclusion Principle** (`main.tex:537-552`): for any unit (or sub-unit) vector
`u : H_aux` with `‖u‖ ≤ 1`, its occupation number in any subsystem satisfies `0 ≤ n_A(u) ≤ 1`.
Note `‖u‖ = 1` in the paper means normalized states; `‖u‖ ≤ 1` suffices cleanly. -/
theorem pauliExclusionPrinciple {H H_aux : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H_aux] [InnerProductSpace ℂ H_aux]
    [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux} (sub : Subsystem aux)
    {u : H_aux} (hu : ‖u‖ ≤ 1) :
    0 ≤ occupationNumber sub u ∧ occupationNumber sub u ≤ 1 := by
  have _ : CompleteSpace sub.subspace := sub.isClosed.completeSpace_coe
  have _ : sub.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [occupationNumber_def, Subsystem.proj_def]
  have hidem : sub.subspace.starProjection (sub.subspace.starProjection u) =
      sub.subspace.starProjection u := by
    have h0 := congrArg (fun L : H_aux →L[ℂ] H_aux ↦ L u)
      (Submodule.isIdempotentElem_starProjection sub.subspace)
    simpa [ContinuousLinearMap.mul_def] using h0
  have hsym := (isSelfAdjoint_starProjection sub.subspace).isSymmetric
  have hsq : ⟪u, sub.subspace.starProjection u⟫_ℂ =
      (‖sub.subspace.starProjection u‖ ^ 2 : ℂ) := by
    calc ⟪u, sub.subspace.starProjection u⟫_ℂ
        = ⟪u, sub.subspace.starProjection (sub.subspace.starProjection u)⟫_ℂ := by rw [hidem]
      _ = ⟪sub.subspace.starProjection u, sub.subspace.starProjection u⟫_ℂ := (hsym _ _).symm
      _ = (‖sub.subspace.starProjection u‖ ^ 2 : ℂ) :=
          inner_self_eq_norm_sq_to_K (sub.subspace.starProjection u)
  rw [hsq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨sq_nonneg _, ?_⟩
  have hnorm : ‖sub.subspace.starProjection u‖ ≤ ‖u‖ := by
    have hle := sub.subspace.starProjection_norm_le
    exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_of_le_one_left (norm_nonneg u) hle)
  have hnorm1 : ‖sub.subspace.starProjection u‖ ≤ 1 := hnorm.trans hu
  nlinarith [norm_nonneg (sub.subspace.starProjection u)]

/-- Any vector `u` orthogonal to `aux.physicalSubspace` has occupation number `0` in every
subsystem (`main.tex:554-555`). -/
theorem occupationNumber_eq_zero_of_mem_orthogonal {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] {aux : AuxiliaryHilbertSpace H H_aux}
    (sub : Subsystem aux) {u : H_aux} (hu : u ∈ aux.physicalSubspaceᗮ) :
    occupationNumber sub u = 0 := by
  have _ : CompleteSpace sub.subspace := sub.isClosed.completeSpace_coe
  have _ : sub.subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [occupationNumber_def, Subsystem.proj_def]
  have hu_sub : u ∈ sub.subspaceᗮ := Submodule.orthogonal_le sub.le_physical hu
  have hzero : sub.subspace.starProjection u = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using hu_sub)
  rw [hzero, inner_zero_right, Complex.zero_re]

/-- A vector in `H_aux` has zero occupation number in the total system if and only if it is
orthogonal to `aux.physicalSubspace`, i.e. has zero component in $\mathcal{H}$
(`main.tex:556`). -/
theorem occupationNumber_totalSystem_eq_zero_iff {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux)
    (u : H_aux) :
    occupationNumber (totalSystem aux) u = 0 ↔ u ∈ aux.physicalSubspaceᗮ := by
  refine ⟨fun h0 ↦ ?_, occupationNumber_eq_zero_of_mem_orthogonal (totalSystem aux)⟩
  have _ : CompleteSpace (totalSystem aux).subspace :=
    (totalSystem aux).isClosed.completeSpace_coe
  have _ : (totalSystem aux).subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [occupationNumber_def, Subsystem.proj_def] at h0
  have hidem : (totalSystem aux).subspace.starProjection
      ((totalSystem aux).subspace.starProjection u) =
      (totalSystem aux).subspace.starProjection u := by
    have h := congrArg (fun L : H_aux →L[ℂ] H_aux ↦ L u)
      (Submodule.isIdempotentElem_starProjection (totalSystem aux).subspace)
    simpa [ContinuousLinearMap.mul_def] using h
  have hsym := (isSelfAdjoint_starProjection (totalSystem aux).subspace).isSymmetric
  have hsq : ⟪u, (totalSystem aux).subspace.starProjection u⟫_ℂ =
      (‖(totalSystem aux).subspace.starProjection u‖ ^ 2 : ℂ) := by
    calc ⟪u, (totalSystem aux).subspace.starProjection u⟫_ℂ
        = ⟪u, (totalSystem aux).subspace.starProjection
            ((totalSystem aux).subspace.starProjection u)⟫_ℂ := by rw [hidem]
      _ = ⟪(totalSystem aux).subspace.starProjection u,
            (totalSystem aux).subspace.starProjection u⟫_ℂ := (hsym _ _).symm
      _ = (‖(totalSystem aux).subspace.starProjection u‖ ^ 2 : ℂ) :=
            inner_self_eq_norm_sq_to_K _
  rw [hsq, ← Complex.ofReal_pow, Complex.ofReal_re] at h0
  have hp0 : (totalSystem aux).subspace.starProjection u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact (totalSystem_subspace aux) ▸
    ((Submodule.starProjection_apply_eq_zero_iff (totalSystem aux).subspace).mp hp0)

/-- Every normalized state `u ∈ aux.physicalSubspace` (`‖u‖ = 1`) has occupation number `1` in the
total system (`main.tex:557`). -/
theorem occupationNumber_totalSystem_eq_one {H H_aux : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H_aux]
    [InnerProductSpace ℂ H_aux] [CompleteSpace H_aux] (aux : AuxiliaryHilbertSpace H H_aux)
    {u : H_aux} (hu : u ∈ aux.physicalSubspace) (hnorm : ‖u‖ = 1) :
    occupationNumber (totalSystem aux) u = 1 := by
  have _ : CompleteSpace (totalSystem aux).subspace :=
    (totalSystem aux).isClosed.completeSpace_coe
  have _ : (totalSystem aux).subspace.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [occupationNumber_def, Subsystem.proj_def]
  have hfix : (totalSystem aux).subspace.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr hu
  rw [hfix, inner_self_eq_norm_sq_to_K, hnorm]
  simp

end SubsystemsAndPauli

section PositionObservables

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Position observable** $\mathcal{O}(\mathcal{U}) := \int_{\mathcal{U}} \pi_x\, d\rho(x)$
(`def:observables`, `main.tex:601-605`). -/
def positionObservable [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U : Set (H →L[ℂ] H)) : H →L[ℂ] H :=
  ∫ x in U, spinProjection x ∂cfs.measure

theorem positionObservable_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (U : Set (H →L[ℂ] H)) :
    positionObservable cfs U = ∫ x in U, spinProjection x ∂cfs.measure := by
  rw [positionObservable]

/-- **Expectation value**
$(1/(2n))\,\mathrm{tr}_{\mathcal{H}}(\omega_A \mathcal{O})$
for a closed subspace projection `P : Submodule ℂ H` (`def:observables`, `main.tex:606-609`),
using `ContinuousLinearMap.operatorTrace` on `H`. -/
def expectationValue [CompleteSpace H] (n : ℕ) (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (O : H →L[ℂ] H) : ℂ :=
  (1 / (2 * (n : ℂ))) * (P.starProjection ∘L O).operatorTrace

theorem expectationValue_def [CompleteSpace H] (n : ℕ) (P : Submodule ℂ H)
    [P.HasOrthogonalProjection] (O : H →L[ℂ] H) :
    expectationValue n P O = (1 / (2 * (n : ℂ))) * (P.starProjection ∘L O).operatorTrace := by
  rw [expectationValue]

/-- For a one-particle state `u : H` with `‖u‖ = 1`, `expectationValue` on `ℂ ∙ u` equals
`⟪u, O u⟫_ℂ / (2n)` (`main.tex:611-615`). -/
theorem expectationValue_span_singleton [CompleteSpace H] (n : ℕ) {u : H} (hu : ‖u‖ = 1)
    (O : H →L[ℂ] H) :
    expectationValue n (Submodule.span ℂ {u}) O = (1 / (2 * (n : ℂ))) * ⟪u, O u⟫_ℂ := by
  have _ : (Submodule.span ℂ {u}).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hr1 : (Submodule.span ℂ {u}).starProjection = InnerProductSpace.rankOne ℂ u u := by
    ext w
    rw [Submodule.starProjection_singleton, InnerProductSpace.rankOne_apply, hu]
    simp
  have hcomp : InnerProductSpace.rankOne ℂ u u ∘L O =
      InnerProductSpace.rankOne ℂ u (O.adjoint u) := by
    ext w
    simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [expectationValue_def, hr1, hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

private lemma gramSchmidt_fin_eq_nat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℕ → E) (N : ℕ) (k : Fin N) :
    InnerProductSpace.gramSchmidt ℂ (fun j : Fin N ↦ v j) k =
      InnerProductSpace.gramSchmidt ℂ v k := by
  obtain ⟨m, hm⟩ := k
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℂ (fun j : Fin N ↦ v j) ⟨m, hm⟩).symm,
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℂ v m).symm]
    congr 1
    exact Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Iio.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_trans (Finset.mem_Iio.mp hj) hm⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_Iio.mp hj)), rfl⟩)
      (fun i hi ↦ by simp [ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi)) i.2])

private lemma span_denseSeq_eq_range_of_finiteRange [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hFR : T.toLinearMap.HasFiniteRange) :
    Submodule.span ℂ (Set.range fun k : ℕ ↦ T (TopologicalSpace.denseSeq H k)) =
      LinearMap.range T.toLinearMap := by
  let _ := ContinuousLinearMap.finiteDimensional_range_of_hasFiniteRange hFR
  set U := Submodule.span ℂ (Set.range fun k : ℕ ↦ T (TopologicalSpace.denseSeq H k))
  have hUW : U ≤ LinearMap.range T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
  have _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUW
  apply le_antisymm hUW
  rintro _ ⟨x, rfl⟩
  exact U.isClosed_of_finiteDimensional.closure_subset_iff.mpr
    (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩)
    (image_closure_subset_closure_image T.continuous
      ⟨x, TopologicalSpace.denseRange_denseSeq H x, rfl⟩)

/-- Strong measurability of `spinProjection` w.r.t. `cfs.measure` (`main.tex:604`).
Because `cfs.measure` is concentrated on $\mathcal{F}_n$ (`HasFiniteRange`) and `H` is separable,
`spinProjection` is the `cfs.measure`-a.e. limit of finite-rank Gram–Schmidt orthogonal projections
built from `TopologicalSpace.denseSeq H`, hence `AEStronglyMeasurable`. -/
theorem aeStronglyMeasurable_spinProjection [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) :
    AEStronglyMeasurable (spinProjection : (H →L[ℂ] H) → H →L[ℂ] H) cfs.measure := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let d : ℕ → H := TopologicalSpace.denseSeq H
  let g (x : H →L[ℂ] H) (k : ℕ) : H := InnerProductSpace.gramSchmidtNormed ℂ (fun j ↦ x (d j)) k
  have hq : ∀ k : ℕ, StronglyMeasurable (fun x : H →L[ℂ] H ↦ g x k) := fun k ↦
    (Measurable.gramSchmidtNormed (𝕜 := ℂ)
      (fun j ↦ ContinuousLinearMap.measurable_apply (d j)) k).stronglyMeasurable
  have hcont_r1 : Continuous (fun w : H ↦ InnerProductSpace.rankOne ℂ w w) := by
    simp only [InnerProductSpace.rankOne_def]
    exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
      (innerSL ℂ).continuous).clm_apply continuous_id
  let S (N : ℕ) (x : H →L[ℂ] H) : H →L[ℂ] H :=
    ∑ k ∈ Finset.range N, InnerProductSpace.rankOne ℂ (g x k) (g x k)
  have hSM : ∀ N : ℕ, StronglyMeasurable (S N) := fun N ↦ by
    induction N with
    | zero => simpa [S] using stronglyMeasurable_const
    | succ N ih =>
      rw [show S (N + 1) = fun x ↦ S N x + InnerProductSpace.rankOne ℂ (g x N) (g x N) by
        ext x y; simp [S, Finset.sum_range_succ]]
      exact ih.add (hcont_r1.comp_stronglyMeasurable (hq N))
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N ↦ (hSM N).aestronglyMeasurable) ?_
  filter_upwards [cfs.measure_compl_cfsOperatorSet] with x hx
  have hx' : x ∈ cfsOperatorSet H n := by
    simpa only [Set.mem_compl_iff, not_not] using hx
  have hFR : x.toLinearMap.HasFiniteRange := ((mem_cfsOperatorSet_iff H n x).mp hx').2.1
  let _ := hasOrthogonalProjection_range_of_mem_cfsOperatorSet hx'
  obtain ⟨s, hs⟩ := LinearMap.hasFiniteRange_iff_range.mp hFR
  have hex : ∀ y ∈ s, ∃ N : ℕ,
      y ∈ Submodule.span ℂ ((fun k : ℕ ↦ x (d k)) '' ↑(Finset.range N)) := fun y hy ↦ by
    have hyW : y ∈ Submodule.span ℂ (Set.range fun k : ℕ ↦ x (d k)) := by
      rw [span_denseSeq_eq_range_of_finiteRange hFR, ← hs]
      exact Submodule.subset_span hy
    obtain ⟨t, ht_sub, hyt⟩ := Submodule.mem_span_finite_of_mem_span hyW
    choose idx hidx using fun z : t ↦ ht_sub z.2
    refine ⟨t.attach.sup idx + 1, Submodule.span_mono (fun z hz ↦ ?_) hyt⟩
    exact ⟨idx ⟨z, hz⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_attach t ⟨z, hz⟩)))), hidx ⟨z, hz⟩⟩
  choose N_of hN_of using hex
  let fSup : {y // y ∈ s} → ℕ := fun y ↦ N_of y.1 y.2
  refine tendsto_atTop_of_eventually_const (i₀ := s.attach.sup fSup) fun N hN ↦ ?_
  have hspanN : Submodule.span ℂ (Set.range fun j : Fin N ↦ x (d j)) =
      LinearMap.range x.toLinearMap := by
    apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨d j, rfl⟩))
    rw [← hs]
    refine Submodule.span_le.mpr fun y hy ↦ Submodule.span_mono ?_ (hN_of y hy)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk)
      (le_trans (Finset.le_sup (f := fSup) (Finset.mem_attach s ⟨y, hy⟩)) hN)⟩, rfl⟩
  rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR,
    InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed
      (fun j : Fin N ↦ x (d j)) hspanN]
  simp only [S, g, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [InnerProductSpace.gramSchmidtNormed, gramSchmidt_fin_eq_nat (fun k ↦ x (d k)) N j]

/-- On any region `U` of finite measure `cfs.measure U < ⊤`, `spinProjection` is Bochner
integrable on `U`, since `‖spinProjection x‖ ≤ 1` pointwise. -/
theorem integrableOn_spinProjection_of_finiteMeasure [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤) :
    IntegrableOn (spinProjection : (H →L[ℂ] H) → H →L[ℂ] H) U cfs.measure :=
  IntegrableOn.of_bound hU (aeStronglyMeasurable_spinProjection cfs).restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [spinProjection_def]
      exact ContinuousLinearMap.norm_rangeStarProjection_le_one x)

/-- For any vector `u : H` and finite-measure region `U`, the quadratic form
`⟪u, positionObservable cfs U u⟫_ℂ` equals `∫ x in U, (‖physicalWaveFunction u x‖ ^ 2 : ℂ)` and
is therefore nonnegative and real. -/
theorem inner_positionObservable_eq_integral [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤) (u : H) :
    ⟪u, positionObservable cfs U u⟫_ℂ =
      ∫ x in U, (‖physicalWaveFunction u x‖ ^ 2 : ℂ) ∂cfs.measure := by
  have hint := integrableOn_spinProjection_of_finiteMeasure cfs hU
  rw [positionObservable_def, ContinuousLinearMap.integral_apply hint u]
  let L : H →L[ℂ] ℂ := innerSL ℂ u
  have hint_u : Integrable (fun x : H →L[ℂ] H ↦ spinProjection x u) (cfs.measure.restrict U) :=
    (ContinuousLinearMap.apply ℂ H u).integrable_comp hint
  rw [show ⟪u, ∫ x in U, spinProjection x u ∂cfs.measure⟫_ℂ =
      L (∫ x in U, spinProjection x u ∂cfs.measure) from rfl,
    ← ContinuousLinearMap.integral_comp_comm L hint_u]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [L]
  rw [innerSL_apply_apply, spinProjection_def,
    ContinuousLinearMap.inner_rangeStarProjection_self x u,
    physicalWaveFunction_def, spinProjection_def]

/-- `positionObservable cfs U` is a positive (hence self-adjoint) bounded operator on `H`
whenever `cfs.measure U < ⊤`. -/
theorem isPositive_positionObservable [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤) :
    (positionObservable cfs U).IsPositive := by
  have hsym : ∀ u v : H,
      ⟪positionObservable cfs U u, v⟫_ℂ = ⟪u, positionObservable cfs U v⟫_ℂ := by
    intro u v
    have hint := integrableOn_spinProjection_of_finiteMeasure cfs hU
    rw [positionObservable_def, ContinuousLinearMap.integral_apply hint u,
      ContinuousLinearMap.integral_apply hint v]
    have hint_u : Integrable (fun x ↦ spinProjection x u) (cfs.measure.restrict U) :=
      (ContinuousLinearMap.apply ℂ H u).integrable_comp hint
    have hint_v : Integrable (fun x ↦ spinProjection x v) (cfs.measure.restrict U) :=
      (ContinuousLinearMap.apply ℂ H v).integrable_comp hint
    let L₂ : H →L[ℂ] ℂ := innerSL ℂ u
    have h1 : ⟪∫ x in U, spinProjection x u ∂cfs.measure, v⟫_ℂ =
        ∫ x in U, ⟪spinProjection x u, v⟫_ℂ ∂cfs.measure := by
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℂ v) hint_u
      have hconj := congrArg (starRingEnd ℂ) hcomm
      have hconj_int :
          starRingEnd ℂ (∫ x in U, ((innerSL ℂ v) (spinProjection x u)) ∂cfs.measure) =
            ∫ x in U, starRingEnd ℂ ((innerSL ℂ v) (spinProjection x u)) ∂cfs.measure :=
        (integral_conj).symm
      rw [hconj_int] at hconj
      simpa [innerSL_apply_apply, inner_conj_symm] using hconj.symm
    have h2 : ⟪u, ∫ x in U, spinProjection x v ∂cfs.measure⟫_ℂ =
        ∫ x in U, ⟪u, spinProjection x v⟫_ℂ ∂cfs.measure :=
      (ContinuousLinearMap.integral_comp_comm L₂ hint_v).symm
    rw [h1, h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (isSelfAdjoint_spinProjection x).isSymmetric u v
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym, fun u ↦ ?_⟩
  rw [hsym u u, inner_positionObservable_eq_integral cfs hU u]
  have hreal : (∫ x in U, ((‖physicalWaveFunction u x‖ ^ 2 : ℝ) : ℂ) ∂cfs.measure) =
      ((∫ x in U, (‖physicalWaveFunction u x‖ ^ 2 : ℝ) ∂cfs.measure : ℝ) : ℂ) :=
    integral_ofReal
  have hpow : (fun x : H →L[ℂ] H ↦ (‖physicalWaveFunction u x‖ ^ 2 : ℂ)) =
      fun x ↦ ((‖physicalWaveFunction u x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; simp
  rw [hpow, hreal, Complex.zero_le_real]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- **Positivity of position observables on every finite-rank (and trace-class) subsystem**
(`prop:positivity-of-the-spacetime-observables` part 1, `main.tex:622, 627-633`):
for `0 < n` (`n : ℕ`), a closed subspace `P` that is trace-class (e.g. `FiniteDimensional ℂ P`
or `P = ℂ ∙ u`), and `cfs.measure U < ⊤`, we have
`0 ≤ (expectationValue n P (positionObservable cfs U)).re` and its imaginary part is `0`.
Note the finite-rank / trace-class hypothesis on `P` matches the paper's `N`-particle sum
`P = ∑_{i=1}^N |u_i⟩⟨u_i|` (`main.tex:497, 633`). -/
theorem prop_positivity_of_spacetime_observables_one [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤)
    (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (hP_tc : P.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    0 ≤ (expectationValue n P (positionObservable cfs U)).re ∧
      (expectationValue n P (positionObservable cfs U)).im = 0 := by
  have hpos := isPositive_positionObservable cfs hU
  have hev : ∀ u : H,
      0 ≤ (⟪u, positionObservable cfs U u⟫_ℂ).re ∧
        (⟪u, positionObservable cfs U u⟫_ℂ).im = 0 := by
    intro u
    have h0 := hpos.inner_nonneg_left u
    have hsym : ⟪positionObservable cfs U u, u⟫_ℂ = ⟪u, positionObservable cfs U u⟫_ℂ :=
      hpos.isSymmetric u u
    rw [hsym] at h0
    have hle := Complex.le_def.mp h0
    exact ⟨hle.1, hle.2.symm⟩
  let _ := exists_hilbertBasis ℂ H
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hcomp_tc : P.starProjection ∘L positionObservable cfs U ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hP_tc ⊢
    simpa using (ContinuousLinearMap.nuclearENorm_comp_comp_le
      (ContinuousLinearMap.id ℂ H) P.starProjection (positionObservable cfs U)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hP_tc) eNorm_lt_top)
  have htriple_tc :
      P.starProjection ∘L positionObservable cfs U ∘L P.starProjection ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    have hcomp_lt := hcomp_tc
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hcomp_lt ⊢
    simpa [ContinuousLinearMap.comp_assoc] using
      (ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H)
        (P.starProjection ∘L positionObservable cfs U) P.starProjection).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hcomp_lt) eNorm_lt_top)
  have hPP : P.starProjection ∘L P.starProjection = P.starProjection := by
    have h0 := P.isIdempotentElem_starProjection
    simpa [IsIdempotentElem, ContinuousLinearMap.mul_def] using h0
  have hPsa : IsSelfAdjoint P.starProjection := isSelfAdjoint_starProjection P
  have hsymm_term : ∀ i,
      ⟪b i, (P.starProjection ∘L positionObservable cfs U ∘L P.starProjection) (b i)⟫_ℂ =
        ⟪P.starProjection (b i), positionObservable cfs U (P.starProjection (b i))⟫_ℂ := fun i ↦ by
    simp only [ContinuousLinearMap.comp_apply]
    exact (hPsa.isSymmetric (b i) _).symm
  have htr : (P.starProjection ∘L positionObservable cfs U).operatorTrace =
      ∑' i, ⟪P.starProjection (b i),
        positionObservable cfs U (P.starProjection (b i))⟫_ℂ := by
    calc (P.starProjection ∘L positionObservable cfs U).operatorTrace
        = ((P.starProjection ∘L P.starProjection) ∘L positionObservable cfs U).operatorTrace := by
            rw [hPP]
      _ = (P.starProjection ∘L (P.starProjection ∘L positionObservable cfs U)).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ((P.starProjection ∘L positionObservable cfs U) ∘L P.starProjection).operatorTrace :=
            ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hcomp_tc P.starProjection
      _ = (P.starProjection ∘L positionObservable cfs U ∘L P.starProjection).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ∑' i, ⟪b i, (P.starProjection ∘L positionObservable cfs U ∘L P.starProjection) (b i)⟫_ℂ :=
            (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
              htriple_tc b).symm
      _ = ∑' i, ⟪P.starProjection (b i),
            positionObservable cfs U (P.starProjection (b i))⟫_ℂ :=
            tsum_congr hsymm_term
  have hsum_terms : Summable fun i ↦
      ⟪P.starProjection (b i), positionObservable cfs U (P.starProjection (b i))⟫_ℂ := by
    have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htriple_tc b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hdiag
    exact hdiag.congr hsymm_term
  have hsum_re : 0 ≤ (∑' i, ⟪P.starProjection (b i),
      positionObservable cfs U (P.starProjection (b i))⟫_ℂ).re := by
    rw [Complex.re_tsum hsum_terms]
    exact tsum_nonneg fun i ↦ (hev (P.starProjection (b i))).1
  have hsum_im : (∑' i, ⟪P.starProjection (b i),
      positionObservable cfs U (P.starProjection (b i))⟫_ℂ).im = 0 := by
    rw [Complex.im_tsum hsum_terms]
    simp [fun i ↦ (hev (P.starProjection (b i))).2]
  rw [expectationValue_def, htr]
  have hcoeff : (1 / (2 * (n : ℂ))) = (((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hcoeff]
  have hmul : (((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) *
      ∑' i, ⟪P.starProjection (b i), positionObservable cfs U (P.starProjection (b i))⟫_ℂ =
      (((1 / (2 * (n : ℝ))) * (∑' i, ⟪P.starProjection (b i),
        positionObservable cfs U (P.starProjection (b i))⟫_ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hsum_im]
  rw [hmul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by positivity) hsum_re, rfl⟩

/-- **Positivity for one-particle subsystems** (`prop:positivity-of-the-spacetime-observables`,
`main.tex:622, 627-633`): `0 ≤ (expectationValue n (ℂ ∙ u) (positionObservable cfs U)).re`. -/
theorem prop_positivity_of_spacetime_observables_one_particle [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤) {u : H} (hu : ‖u‖ = 1) :
    0 ≤ (expectationValue n (Submodule.span ℂ {u}) (positionObservable cfs U)).re ∧
      (expectationValue n (Submodule.span ℂ {u}) (positionObservable cfs U)).im = 0 := by
  rw [expectationValue_span_singleton n hu, inner_positionObservable_eq_integral cfs hU u]
  have hpow : (fun x : H →L[ℂ] H ↦ (‖physicalWaveFunction u x‖ ^ 2 : ℂ)) =
      fun x ↦ ((‖physicalWaveFunction u x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; simp
  have hreal : (∫ x in U, (‖physicalWaveFunction u x‖ ^ 2 : ℂ) ∂cfs.measure) =
      ((∫ x in U, (‖physicalWaveFunction u x‖ ^ 2 : ℝ) ∂cfs.measure : ℝ) : ℂ) := by
    rw [hpow]; exact integral_ofReal
  have hcoeff : (1 / (2 * (n : ℂ))) = (((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) := by push_cast; rfl
  rw [hreal, hcoeff, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _), rfl⟩

/-- **Localization of observables to spacetime** (`main.tex:648-653`): for any
subset `U : Set (H →L[ℂ] H)`,
`positionObservable cfs U = positionObservable cfs (U ∩ cfs.spacetime)`, and therefore every
subsystem has identical expectation values on `U` and `U ∩ cfs.spacetime`. -/
theorem positionObservable_eq_inter_spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    (U : Set (H →L[ℂ] H)) :
    positionObservable cfs U = positionObservable cfs (U ∩ cfs.spacetime) := by
  rw [positionObservable_def, positionObservable_def]
  refine MeasureTheory.setIntegral_congr_set ?_
  have hsub : U \ (U ∩ cfs.spacetime) ⊆ cfs.spacetimeᶜ := by
    intro x ⟨hxU, hnot⟩ hsp; exact hnot ⟨hxU, hsp⟩
  have hzero : cfs.measure (U \ (U ∩ cfs.spacetime)) = 0 :=
    measure_mono_null hsub cfs.measure_compl_spacetime
  rw [MeasureTheory.ae_eq_set]
  refine ⟨hzero, ?_⟩
  rw [show (U ∩ cfs.spacetime) \ U = ∅ by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hxU, _⟩, hnot⟩; exact hnot hxU, measure_empty]

theorem cor_expectationValue_inter_spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (n : ℕ) (cfs : CausalFermionSystem H n)
    (U : Set (H →L[ℂ] H)) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    expectationValue n P (positionObservable cfs U) =
      expectationValue n P (positionObservable cfs (U ∩ cfs.spacetime)) := by
  rw [positionObservable_eq_inter_spacetime]

/-- Pointwise trace identity for regular operators: for `x ∈ cfsRegularSet H n`,
`(spinProjection x).operatorTrace = 2 * n`. -/
theorem operatorTrace_spinProjection_of_mem_cfsRegularSet [CompleteSpace H] {n : ℕ}
    {x : H →L[ℂ] H} (hx : x ∈ cfsRegularSet H n) :
    (spinProjection x).operatorTrace = (2 * n : ℂ) := by
  rw [mem_cfsRegularSet_iff] at hx
  have hFR : x.toLinearMap.HasFiniteRange := hx.2.1
  let _ := finiteDimensional_range_of_mem_cfsOperatorSet
    (cfsRegularSet_subset_cfsOperatorSet H n ((mem_cfsRegularSet_iff H n x).mpr hx))
  let _ := hasOrthogonalProjection_range_of_mem_cfsOperatorSet
    (cfsRegularSet_subset_cfsOperatorSet H n ((mem_cfsRegularSet_iff H n x).mpr hx))
  rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR]
  let V := LinearMap.range x.toLinearMap
  let e := stdOrthonormalBasis ℂ V
  have hsum : V.starProjection =
      ∑ j : Fin (Module.finrank ℂ V), InnerProductSpace.rankOne ℂ (e j : H) (e j : H) :=
    e.starProjection_eq_sum_rankOne
  rw [hsum, ContinuousLinearMap.operatorTrace_finset_sum]
  · simp_rw [ContinuousLinearMap.operatorTrace_rankOne]
    have h1 : ∀ j : Fin (Module.finrank ℂ V), ⟪(e j : H), (e j : H)⟫_ℂ = 1 := fun j ↦ by
      have hn : ‖(e j : H)‖ = 1 := e.orthonormal.norm_eq_one j
      rw [inner_self_eq_norm_sq_to_K, hn]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hdim := finrank_range_eq_two_mul_of_mem_cfsRegularSet
      ((mem_cfsRegularSet_iff H n x).mpr hx)
    change (Module.finrank ℂ V : ℂ) = 2 * (n : ℂ)
    rw [hdim]
    push_cast; rfl
  · intro j _
    exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (ContinuousLinearMap.rankOne_mem_traceClass _ _) _

/-- **Total-system spacetime volume law** (`main.tex:681-694`): on a measurable subset
`U ⊆ cfsRegularSet H n` with finite measure `cfs.measure U < ⊤` and `0 < n` on a finite-dimensional
total system (`FiniteDimensional ℂ H`, where `id = ⊤.starProjection` is trace-class),
`expectationValue n ⊤ (positionObservable cfs U) = (cfs.measure.real U : ℂ)`. -/
theorem prop_total_volume_of_subset_regular [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [FiniteDimensional ℂ H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U)
    (hU_sub : U ⊆ cfsRegularSet H n) (hU_fin : cfs.measure U < ⊤) :
    expectationValue n ⊤ (positionObservable cfs U) = (cfs.measure.real U : ℂ) := by
  have hint := integrableOn_spinProjection_of_finiteMeasure cfs hU_fin
  let bFin := stdOrthonormalBasis ℂ H
  let bH := bFin.toHilbertBasis
  have htr_fin : ∀ A : H →L[ℂ] H, A.operatorTrace =
      ∑ i : Fin (Module.finrank ℂ H), ⟪bFin i, A (bFin i)⟫_ℂ := fun A ↦ by
    have hA_tc : A ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
      ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass
        (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional A)
        (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (ContinuousLinearMap.id ℂ H))
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hA_tc bH,
      tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [OrthonormalBasis.coe_toHilbertBasis]
  rw [expectationValue_def, Submodule.starProjection_top, ContinuousLinearMap.id_comp,
    positionObservable_def, htr_fin]
  have hterm : ∀ i : Fin (Module.finrank ℂ H),
      ⟪bFin i, (∫ x in U, spinProjection x ∂cfs.measure) (bFin i)⟫_ℂ =
        ∫ x in U, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ ∂cfs.measure := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hint (bFin i)]
    have hint_u : Integrable (fun x : H →L[ℂ] H ↦ spinProjection x (bFin i))
        (cfs.measure.restrict U) :=
      (ContinuousLinearMap.apply ℂ H (bFin i)).integrable_comp hint
    exact (ContinuousLinearMap.integral_comp_comm (innerSL ℂ (bFin i)) hint_u).symm
  simp_rw [hterm]
  have hint_diag : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ H))),
      Integrable (fun x : H →L[ℂ] H ↦ ⟪bFin i, spinProjection x (bFin i)⟫_ℂ)
        (cfs.measure.restrict U) := fun i _ ↦
    ((innerSL ℂ (bFin i)).comp (ContinuousLinearMap.apply ℂ H (bFin i))).integrable_comp hint
  have hsum_int :
      (∑ i : Fin (Module.finrank ℂ H),
        ∫ x in U, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ ∂cfs.measure) =
        ∫ x in U, ∑ i : Fin (Module.finrank ℂ H),
          ⟪bFin i, spinProjection x (bFin i)⟫_ℂ ∂cfs.measure := by
    classical
    let sUniv : Finset (Fin (Module.finrank ℂ H)) := Finset.univ
    change (∑ i ∈ sUniv, ∫ x in U, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ ∂cfs.measure) =
      ∫ x in U, ∑ i ∈ sUniv, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ ∂cfs.measure
    induction sUniv using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hint_s : Integrable
          (fun x : H →L[ℂ] H ↦ ∑ i ∈ s, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ)
          (cfs.measure.restrict U) := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          have heq : (fun x : H →L[ℂ] H ↦
              ∑ i ∈ insert b t, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ) =
              (fun x ↦ ⟪bFin b, spinProjection x (bFin b)⟫_ℂ) +
                fun x ↦ ∑ i ∈ t, ⟪bFin i, spinProjection x (bFin i)⟫_ℂ := by
            ext x; simp [Finset.sum_insert hb]
          rw [heq]
          exact (hint_diag b (Finset.mem_univ b)).add iht
      rw [Finset.sum_insert ha, ih, ← integral_add (hint_diag a (Finset.mem_univ a)) hint_s]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [Finset.sum_insert ha])
  rw [hsum_int]
  have hcongr : (fun x : H →L[ℂ] H ↦ ∑ i : Fin (Module.finrank ℂ H),
      ⟪bFin i, spinProjection x (bFin i)⟫_ℂ) =ᵐ[cfs.measure.restrict U] fun _ ↦ (2 * n : ℂ) := by
    filter_upwards [ae_restrict_mem hU_meas] with x hx
    rw [← htr_fin (spinProjection x)]
    exact operatorTrace_spinProjection_of_mem_cfsRegularSet (hU_sub hx)
  rw [integral_congr_ae hcongr, integral_const]
  simp only [Measure.real_def, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
    Complex.real_smul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, mul_comm (1 / (2 * (n : ℂ))) ((cfs.measure U).toReal : ℂ), mul_assoc]
  field_simp [hn0]

end PositionObservables

section ErrataItem1

/-- **Errata Item 1, counterexample 1** (`prop:positivity-of-the-spacetime-observables` part 2,
`main.tex:623, 636-642`): when the zero operator belongs to `U ∩ cfs.spacetime` (e.g., `cfs` is a
Dirac measure at `0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)` and `U = {0}`),
we have `M ∩ U = {0} ≠ ∅` while `positionObservable cfs U = 0` because `π_0 = 0`, refuting the
claimed implication `𝒪(U) = 0 → M ∩ U = ∅`. -/
theorem errata_positivity_two_disproof_zero_op :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (U : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      U.Nonempty ∧ (cfs.spacetime ∩ U).Nonempty ∧ positionObservable cfs U = 0 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let cfs : CausalFermionSystem E 1 :=
    { measure := Measure.dirac (0 : E →L[ℂ] E)
      measure_compl_cfsOperatorSet := by
        refine le_antisymm ?_ (by positivity)
        have hzero : Measure.dirac (0 : E →L[ℂ] E) ({(0 : E →L[ℂ] E)}ᶜ) = 0 := by
          rw [Measure.dirac_apply' (0 : E →L[ℂ] E) (measurableSet_singleton _).compl]
          simp
        calc Measure.dirac (0 : E →L[ℂ] E) (cfsOperatorSet E 1)ᶜ
            ≤ Measure.dirac (0 : E →L[ℂ] E) ({(0 : E →L[ℂ] E)}ᶜ) :=
                measure_mono (Set.compl_subset_compl.mpr
                  (Set.singleton_subset_iff.mpr (zero_mem_cfsOperatorSet E 1)))
          _ = 0 := hzero }
  have hsp : (0 : E →L[ℂ] E) ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall]
    intro s hs
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hs)]
    exact one_pos
  refine ⟨cfs, {0}, Set.singleton_nonempty _, ⟨0, hsp, rfl⟩, ?_⟩
  classical
  rw [positionObservable_def, setIntegral_dirac]
  have hpi : spinProjection (0 : E →L[ℂ] E) = 0 := by
    rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_zero]
  simp [hpi]

/-- **Errata Item 1, counterexample 2** (`prop:positivity-of-the-spacetime-observables` part 2,
`main.tex:623, 636-642`): even when `0 ∉ cfs.spacetime` (all spacetime points are nonzero with
`π_x ≠ 0`), an atomless pushforward measure supported on `[0, 1]` along
`t ↦ (1 + t) • |e₀⟩⟨e₀|` gives a singleton `U = {x₀} ⊆ cfs.spacetime` with
`(cfs.spacetime ∩ U).Nonempty`, `0 ∉ U`, yet `cfs.measure U = 0` and hence
`positionObservable cfs U = 0`. -/
theorem errata_positivity_two_disproof_non_atomic_point :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (U : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      (cfs.spacetime ∩ U).Nonempty ∧
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∉ U ∧
        positionObservable cfs U = 0 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let F : ℝ → E →L[ℂ] E := fun t ↦ ((1 + t : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e₀ e₀
  have hF_cont : Continuous F := by
    dsimp [F]; fun_prop
  have hF_meas : Measurable F := hF_cont.measurable
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have hF_inj : Function.Injective F := by
    intro t₁ t₂ h
    have h0 := congrArg (fun L : E →L[ℂ] E ↦ ⟪e₀, L e₀⟫_ℂ) h
    simp only [F, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.rankOne_apply, he₀_inner, one_smul, inner_smul_right, mul_one] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re] at hre
    linarith
  have hF_mem : ∀ t : ℝ, F t ∈ cfsOperatorSet E 1 := fun t ↦ by
    rw [mem_cfsOperatorSet_iff]
    have hSA : IsSelfAdjoint (F t) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪F t x, y⟫_ℂ = ⟪x, F t y⟫_ℂ
      simp only [F, FunLike.coe_smul, Pi.smul_apply,
        InnerProductSpace.rankOne_apply, smul_smul, inner_smul_left, inner_smul_right]
      rw [show starRingEnd ℂ (((1 + t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) =
          ((1 + t : ℝ) : ℂ) * ⟪x, e₀⟫_ℂ by
        rw [map_mul, Complex.conj_ofReal, inner_conj_symm]]
      ring
    have hFR : (F t).toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
    have hle : Module.finrank ℂ (LinearMap.range (F t).toLinearMap) ≤ 1 := by
      have hsub : LinearMap.range (F t).toLinearMap ≤ Submodule.span ℂ {e₀} := by
        rintro _ ⟨w, rfl⟩
        change F t w ∈ Submodule.span ℂ {e₀}
        simp only [F, FunLike.coe_smul, Pi.smul_apply,
          InnerProductSpace.rankOne_apply, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
      exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card {e₀} |>.trans_eq (by simp))
    have hsum := ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount
      hSA hFR
    exact ⟨hSA, hFR, by omega, by omega⟩
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let ρ : Measure (E →L[ℂ] E) := Measure.map F μ₀
  have hcompl_supp : ρ (F '' Set.Icc 0 1)ᶜ = 0 := by
    have hcompact : IsCompact (F '' Set.Icc 0 1) := isCompact_Icc.image hF_cont
    rw [Measure.map_apply hF_meas hcompact.isClosed.measurableSet.compl]
    have hpre : F ⁻¹' (F '' Set.Icc 0 1)ᶜ ⊆ (Set.Icc 0 1)ᶜ := fun t ht ht' ↦
      ht (Set.mem_image_of_mem F ht')
    refine measure_mono_null hpre ?_
    simp [μ₀]
  have hsub_cfs : F '' Set.Icc 0 1 ⊆ cfsOperatorSet E 1 := by
    rintro _ ⟨t, _, rfl⟩; exact hF_mem t
  have hcompl_cfs : ρ (cfsOperatorSet E 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub_cfs) hcompl_supp
  let cfs : CausalFermionSystem E 1 :=
    { measure := ρ
      measure_compl_cfsOperatorSet := hcompl_cfs }
  have hsp : F (1 / 2) ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall]
    intro V hV
    have hmem_int : F (1 / 2) ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
    have hpre_open : IsOpen (F ⁻¹' interior V) := isOpen_interior.preimage hF_cont
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hpre_open (1 / 2) hmem_int
    let r : ℝ := min δ (1 / 4)
    have hrpos : 0 < r := lt_min hδpos (by norm_num)
    have hinter_sub : Set.Ioo (1 / 2 - r) (1 / 2 + r) ⊆ (F ⁻¹' interior V) ∩ Set.Icc 0 1 := by
      intro t ht
      refine ⟨hδball ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hrle : r ≤ δ := min_le_left _ _
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · linarith [ht.1, min_le_right δ (1 / 4)]
      · linarith [ht.2, min_le_right δ (1 / 4)]
    have hvol_pos : 0 < μ₀ (F ⁻¹' interior V) := by
      have hsub_vol : 0 < volume (Set.Ioo (1 / 2 - r) (1 / 2 + r)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      refine lt_of_lt_of_le hsub_vol ?_
      calc volume (Set.Ioo (1 / 2 - r) (1 / 2 + r))
          = μ₀ (Set.Ioo (1 / 2 - r) (1 / 2 + r)) := by
              rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr
                (fun t ht ↦ (hinter_sub ht).2)]
        _ ≤ μ₀ (F ⁻¹' interior V) := measure_mono (fun t ht ↦ (hinter_sub ht).1)
    have hint_pos : 0 < ρ (interior V) := by
      rw [Measure.map_apply hF_meas isOpen_interior.measurableSet]
      exact hvol_pos
    exact lt_of_lt_of_le hint_pos (measure_mono interior_subset)
  have hU_zero_meas : cfs.measure {F (1 / 2)} = 0 := by
    change ρ {F (1 / 2)} = 0
    have hcompact : IsCompact ({F (1 / 2)} : Set (E →L[ℂ] E)) := isCompact_singleton
    rw [Measure.map_apply hF_meas hcompact.isClosed.measurableSet]
    have hpre : F ⁻¹' {F (1 / 2)} = {1 / 2} := by
      ext t; simp [hF_inj.eq_iff]
    rw [hpre, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hF_ne0 : F (1 / 2) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : E →L[ℂ] E ↦ ⟪e₀, L e₀⟫_ℂ) h0
    simp only [F, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.rankOne_apply, he₀_inner, one_smul, inner_smul_right, mul_one] at h1
    change (((1 + (1 / 2 : ℝ) : ℝ) : ℂ) = ⟪e₀, (0 : E →L[ℂ] E) e₀⟫_ℂ) at h1
    rw [zero_apply, inner_zero_right] at h1
    have hre := congrArg Complex.re h1
    norm_num at hre
  refine ⟨cfs, {F (1 / 2)}, ⟨F (1 / 2), hsp, rfl⟩, ?_, ?_⟩
  · simp only [Set.mem_singleton_iff]
    exact hF_ne0.symm
  · rw [positionObservable_def]
    exact MeasureTheory.setIntegral_measure_zero _ hU_zero_meas

private lemma integrableOn_norm_physicalWaveFunction_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) {U : Set (H →L[ℂ] H)} (hU : cfs.measure U < ⊤) (u : H) :
    IntegrableOn (fun x : H →L[ℂ] H ↦ ‖physicalWaveFunction u x‖ ^ 2) U cfs.measure := by
  have hfn : (fun x : H →L[ℂ] H ↦ ‖physicalWaveFunction u x‖ ^ 2) =
      fun x ↦ Complex.re ⟪u, spinProjection x u⟫_ℂ := by
    ext x
    rw [physicalWaveFunction_def, spinProjection_def,
      ContinuousLinearMap.inner_rangeStarProjection_self x u]
    simp [← Complex.ofReal_pow]
  rw [hfn]
  have hint := integrableOn_spinProjection_of_finiteMeasure cfs hU
  let L₁ : H →L[ℂ] ℂ := innerSL ℂ u
  let L₂ : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H u
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := L₁.comp L₂
  exact (Complex.reCLM.comp (L.restrictScalars ℝ)).integrable_comp hint

/-- **Sharp repair 1 (`prop:positivity-of-the-spacetime-observables` part 2)**: on an arbitrary
region `U` of finite measure (`cfs.measure U < ⊤`), `positionObservable cfs U = 0` if and only
if `cfs.measure (U \ {0}) = 0` (i.e. `spinProjection x = 0` a.e. on `U`). -/
theorem prop_positivity_two_repair_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) {U : Set (H →L[ℂ] H)} (hU_fin : cfs.measure U < ⊤) :
    positionObservable cfs U = 0 ↔ cfs.measure (U \ {(0 : H →L[ℂ] H)}) = 0 := by
  constructor
  · intro hO
    by_cases hH : IsEmpty H
    · have hsub_empty : U \ {(0 : H →L[ℂ] H)} = ∅ := by
        ext x
        have hx0 : x = 0 := by ext v; exact hH.false v |>.elim
        simp [hx0]
      rw [hsub_empty, measure_empty]
    have hNonempty : Nonempty H := not_isEmpty_iff.mp hH
    let _ := hNonempty
    let d : ℕ → H := TopologicalSpace.denseSeq H
    have hAE : ∀ k : ℕ, (fun x : H →L[ℂ] H ↦ ‖physicalWaveFunction (d k) x‖ ^ 2) =ᵐ[
        cfs.measure.restrict U] 0 := fun k ↦ by
      have h0 := congrArg (fun L : H →L[ℂ] H ↦ ⟪d k, L (d k)⟫_ℂ) hO
      rw [inner_positionObservable_eq_integral cfs hU_fin (d k), zero_apply,
        inner_zero_right] at h0
      have hpow : (fun x : H →L[ℂ] H ↦ (‖physicalWaveFunction (d k) x‖ ^ 2 : ℂ)) =
          fun x ↦ ((‖physicalWaveFunction (d k) x‖ ^ 2 : ℝ) : ℂ) := by ext x; simp
      have hreal : (∫ x in U, ((‖physicalWaveFunction (d k) x‖ ^ 2 : ℝ) : ℂ) ∂cfs.measure) =
          ((∫ x in U, (‖physicalWaveFunction (d k) x‖ ^ 2 : ℝ) ∂cfs.measure : ℝ) : ℂ) :=
        integral_ofReal
      rw [hpow, hreal, Complex.ofReal_eq_zero] at h0
      exact (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_norm_physicalWaveFunction_sq cfs hU_fin (d k))).mp h0
    have hAE_all : ∀ᵐ x ∂(cfs.measure.restrict U),
        x ∈ cfsOperatorSet H n ∧ ∀ k : ℕ, physicalWaveFunction (d k) x = 0 := by
      have hmem_cfs : ∀ᵐ x ∂(cfs.measure.restrict U), x ∈ cfsOperatorSet H n :=
        MeasureTheory.ae_restrict_of_ae (ae_iff.mpr (by
          simpa only [Set.compl_def, not_not] using cfs.measure_compl_cfsOperatorSet))
      have hAE_d : ∀ᵐ x ∂(cfs.measure.restrict U), ∀ k : ℕ, physicalWaveFunction (d k) x = 0 := by
        rw [ae_all_iff]
        intro k
        filter_upwards [hAE k] with x hx
        simpa [Pi.zero_apply] using hx
      exact hmem_cfs.and hAE_d
    have hAE_zero : ∀ᵐ x ∂(cfs.measure.restrict U), x = 0 := by
      filter_upwards [hAE_all] with x hx
      have hFR : x.toLinearMap.HasFiniteRange := ((mem_cfsOperatorSet_iff H n x).mp hx.1).2.1
      have hpi0 : spinProjection x = 0 := by
        ext v
        have hdense := (TopologicalSpace.denseRange_denseSeq H).equalizer
          (spinProjection x).continuous continuous_const (funext fun k ↦ by
            simpa [physicalWaveFunction_def] using hx.2 k)
        exact congrFun hdense v
      rw [spinProjection_def] at hpi0
      exact (ContinuousLinearMap.rangeStarProjection_eq_zero_iff hFR).mp hpi0
    rw [ae_iff] at hAE_zero
    have hnull_res : (cfs.measure.restrict U) {(0 : H →L[ℂ] H)}ᶜ = 0 := by
      simpa [Set.compl_singleton_eq] using hAE_zero
    have hnull_U : cfs.measure (({(0 : H →L[ℂ] H)}ᶜ) ∩ U) = 0 := by
      rwa [Measure.restrict_apply (measurableSet_singleton (0 : H →L[ℂ] H)).compl] at hnull_res
    have heq : U \ {(0 : H →L[ℂ] H)} = ({(0 : H →L[ℂ] H)}ᶜ) ∩ U := by
      ext x; simp [Set.mem_sdiff, Set.mem_inter_iff, and_comm]
    rwa [heq]
  · intro hzero
    rw [positionObservable_def]
    have hcongr : U =ᵐ[cfs.measure] ({(0 : H →L[ℂ] H)} ∩ U) := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (fun x hx ↦ ?_) hzero
        refine ⟨hx.1, fun h0 ↦ hx.2 ?_⟩
        exact ⟨h0, hx.1⟩
      · rw [show ({(0 : H →L[ℂ] H)} ∩ U) \ U = ∅ by
          ext x
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hxU⟩, hnot⟩
          exact hnot hxU, measure_empty]
    rw [MeasureTheory.setIntegral_congr_set hcongr]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx0 : x = 0 := hx.1
    rw [hx0, spinProjection_def, ContinuousLinearMap.rangeStarProjection_zero]

/-- **Sharp repair 2 (`prop:positivity-of-the-spacetime-observables` part 2)**: on an open region
`U` with `0 ∉ U ∩ cfs.spacetime` and finite measure `cfs.measure U < ⊤`,
`positionObservable cfs U = 0` if and only if `U ∩ cfs.spacetime = ∅`. -/
theorem prop_positivity_two_repair_open {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) {U : Set (H →L[ℂ] H)} (hU_open : IsOpen U)
    (hU_fin : cfs.measure U < ⊤) (hU_zero : (0 : H →L[ℂ] H) ∉ U ∩ cfs.spacetime) :
    positionObservable cfs U = 0 ↔ U ∩ cfs.spacetime = ∅ := by
  constructor
  · intro hO
    by_contra hne
    obtain ⟨x₀, hx₀U, hx₀M⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hzero : cfs.measure (U \ {(0 : H →L[ℂ] H)}) = 0 :=
      (prop_positivity_two_repair_iff cfs hU_fin).mp hO
    have hne0 : x₀ ≠ 0 := fun h0 ↦ hU_zero (h0 ▸ ⟨hx₀U, hx₀M⟩)
    have hnhd : U \ {(0 : H →L[ℂ] H)} ∈ 𝓝 x₀ :=
      (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hx₀U, hne0⟩
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall] at hx₀M
    exact (hx₀M _ hnhd).ne' hzero
  · intro hempty
    rw [positionObservable_eq_inter_spacetime, hempty, positionObservable_def,
      MeasureTheory.setIntegral_empty]

end ErrataItem1

section BornsRuleConjecture

/-- **Born's Rule Conjecture (`main.tex:669-674`, citing Finster–Reintjes, *Adv. Theor. Math. Phys.*
19 (2015), 761–803)**:
Given a `(3 + 1)`-dimensional globally hyperbolic spacetime `(X, g, τ)`, a Cauchy surface
`N : Set X`, and compact simply connected subsets `B ⊆ N` with domain of dependence
`U = Lorentzian.cauchyDevelopment τ B`, the spacetime position observable
`positionObservable cfs (F '' U)` pulls back to a spatial observable localized on `B ⊆ N`, i.e.,
there exist a Borel hypersurface measure `μ_N` supported on `N` (`μ_N Nᶜ = 0`) and a
positive-operator-valued spatial density `K_N : X → H →L[ℂ] H` on `N` whose Bochner integral over
`B` equals `positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B)` for every compact
simply connected region `B ⊆ N`. -/
def BornsRuleConjecture
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]
    [MeasurableSpace X]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TauCeti.Manifold.TimeOrientation g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (cfs : CausalFermionSystem H 2) (F : X → H →L[ℂ] H) : Prop :=
  TauCeti.Manifold.IsGloballyHyperbolic 3 g τ →
    ∀ N : Set X, TauCeti.Manifold.IsCauchySurface τ N →
      ∃ (μ_N : Measure X) (K_N : X → H →L[ℂ] H),
        μ_N Nᶜ = 0 ∧ (∀ p ∈ N, (K_N p).IsPositive) ∧
        ∀ B : Set X, B ⊆ N → IsCompact B → SimplyConnectedSpace B →
          IntegrableOn K_N B μ_N ∧
          (∫ p in B, K_N p ∂μ_N) =
            positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B)

theorem bornsRuleConjecture_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]
    [MeasurableSpace X]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TauCeti.Manifold.TimeOrientation g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (cfs : CausalFermionSystem H 2) (F : X → H →L[ℂ] H) :
    BornsRuleConjecture τ cfs F =
      (TauCeti.Manifold.IsGloballyHyperbolic 3 g τ →
        ∀ N : Set X, TauCeti.Manifold.IsCauchySurface τ N →
          ∃ (μ_N : Measure X) (K_N : X → H →L[ℂ] H),
            μ_N Nᶜ = 0 ∧ (∀ p ∈ N, (K_N p).IsPositive) ∧
            ∀ B : Set X, B ⊆ N → IsCompact B → SimplyConnectedSpace B →
              IntegrableOn K_N B μ_N ∧
              (∫ p in B, K_N p ∂μ_N) =
                positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B)) := by
  rw [BornsRuleConjecture]

/-- Definitional equivalence for `BornsRuleConjecture`. -/
@[simp, grind =]
theorem bornsRuleConjecture_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]
    [MeasurableSpace X]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TauCeti.Manifold.TimeOrientation g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (cfs : CausalFermionSystem H 2) (F : X → H →L[ℂ] H) :
    BornsRuleConjecture τ cfs F ↔
      (TauCeti.Manifold.IsGloballyHyperbolic 3 g τ →
        ∀ N : Set X, TauCeti.Manifold.IsCauchySurface τ N →
          ∃ (μ_N : Measure X) (K_N : X → H →L[ℂ] H),
            μ_N Nᶜ = 0 ∧ (∀ p ∈ N, (K_N p).IsPositive) ∧
            ∀ B : Set X, B ⊆ N → IsCompact B → SimplyConnectedSpace B →
              IntegrableOn K_N B μ_N ∧
              (∫ p in B, K_N p ∂μ_N) =
                positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B)) :=
  Iff.rfl

/-- Conditional consequence of `BornsRuleConjecture` (`main.tex:669-676`): under
`BornsRuleConjecture`, for every Cauchy surface `N` there exist a hypersurface measure `μ_N`
supported on `N` and a kernel `K_N` such that any compact simply connected region `B ⊆ N` of zero
hypersurface measure `μ_N B = 0` has vanishing Cauchy-development position observable
`positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B) = 0`. -/
theorem exists_hypersurface_null_vanishing_of_bornsRuleConjecture
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]
    [MeasurableSpace X]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TauCeti.Manifold.TimeOrientation g}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {cfs : CausalFermionSystem H 2} {F : X → H →L[ℂ] H}
    (hconj : BornsRuleConjecture τ cfs F)
    (hgh : TauCeti.Manifold.IsGloballyHyperbolic 3 g τ)
    {N : Set X} (hN : TauCeti.Manifold.IsCauchySurface τ N) :
    ∃ μ_N : Measure X, μ_N Nᶜ = 0 ∧
      ∀ B : Set X, B ⊆ N → IsCompact B → SimplyConnectedSpace B → μ_N B = 0 →
        positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B) = 0 := by
  obtain ⟨μ_N, K_N, hsupp, _, hpull⟩ := hconj hgh N hN
  refine ⟨μ_N, hsupp, fun B hBN hcomp hsc hnull ↦ ?_⟩
  rw [← (hpull B hBN hcomp hsc).2, MeasureTheory.setIntegral_measure_zero K_N hnull]

/-- Unconditional positivity of the pullback target `positionObservable cfs (F '' U)` whenever
the region `F '' U` has finite measure `cfs.measure (F '' U) < ⊤`. -/
theorem isPositive_positionObservable_cauchyDevelopment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TauCeti.Manifold.TimeOrientation g)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (cfs : CausalFermionSystem H 2) (F : X → H →L[ℂ] H)
    {B : Set X} (hU_fin : cfs.measure (F '' Lorentzian.cauchyDevelopment τ B) < ⊤) :
    (positionObservable cfs (F '' Lorentzian.cauchyDevelopment τ B)).IsPositive :=
  isPositive_positionObservable cfs hU_fin

end BornsRuleConjecture

end Papers.arxiv_2504_19272
