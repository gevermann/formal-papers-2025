module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartung, Karl Jansen, "Convergence
   and efficiency proof of quantum imaginary time evolution for bounded order systems",
   arXiv:2506.03014, https://arxiv.org/abs/2506.03014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import Papers.arxiv_2506_03014.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence, critical slowing down, rates, and combinatorial optimisation (`arXiv:2506.03014`)

This module formalizes all sound convergence results of Section 2 ("Results") of Hartung and Jansen
(`arXiv:2506.03014`):

1. **Convergence guarantees** (Eq. (1)): exact eigenbasis amplitude formula, support preservation,
   convergence to the normalized ground-eigenspace projection (and lowest-energy active eigenspace),
   and probability-1 convergence under `TauCeti.Probability.uniformSphereMeasure`.
2. **Absence of critical slowing down** (Eq. (2)): spherical gradient-flow ODE, energy dissipation
   `E'(t) = -2 ‖pr_{T_{ψ(t)} S}(H ψ(t))‖² ≤ 0`, antitone energy, eigenstate characterization,
   exact amplitude-squared ODE, a Case-1 counterexample refuting the paper's unrestricted
   monotonicity claim for intermediate excited amplitudes, and sharp repaired monotonicity theorems.
3. **Rate of convergence** (Eq. (3)): exponential amplitude suppression, sharp and cubic
   state-distance bounds, fidelity lower bound, and linear-in-`Q / Δ` threshold times.
4. **Combinatorial optimisation**: diagonalization of Pauli-`Z` Hamiltonians, Hadamard-layer
   preparation of `|+⟩^{⊗ Q}`, multi-shot convergence `1 - (1 - n / S)^S → 1 - exp (-n)`, exact
   initial ground overlap `μ / 2^Q`, and linear-in-`Q / Δ` threshold time for Pauli-`Z` systems.
-/

public section

namespace Papers.arxiv_2506_03014

open PaperLib Matrix Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Convergence guarantees (`imaginarytimeevolution.tex`, lines 81–91, Eq. (1)) -/

/-- Closed-form eigenbasis amplitude formula (`imaginarytimeevolution.tex`, line 81). -/
theorem iteCoeff_eq {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian)
    (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) (j : Fin (Fintype.card (Fin Q → Bool))) :
    iteCoeff hH t ψ₀ j =
      (Real.sqrt (∑ k : Fin (Fintype.card (Fin Q → Bool)),
          ‖@inner ℂ _ _ (sortedEigenbasis hH k) ψ₀‖ ^ 2 *
            Real.exp (-2 * t * (sortedEigenvalues hH k - sortedEigenvalues hH j))))⁻¹ •
        @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀ :=
  PaperLib.Quantum.iteCoeff_eq hH t hψ₀ j

/-- Support preservation `α_j(t) ≠ 0 ↔ α_j(0) ≠ 0` (`imaginarytimeevolution.tex`, line 81). -/
theorem iteCoeff_ne_zero_iff {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0)
    (j : Fin (Fintype.card (Fin Q → Bool))) :
    iteCoeff hH t ψ₀ j ≠ 0 ↔ @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀ ≠ 0 :=
  PaperLib.Quantum.iteCoeff_ne_zero_iff hH t hψ₀ j

/-- Convergence of ground-eigenspace amplitudes (Eq. (1), `j < μ`). -/
theorem tendsto_iteCoeff_ground {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hP : groundProjection hH ψ₀ ≠ 0)
    {j : Fin (Fintype.card (Fin Q → Bool))} (hj : j.val < groundMultiplicity hH) :
    Tendsto (fun t ↦ iteCoeff hH t ψ₀ j) atTop
      (𝓝 ((‖groundProjection hH ψ₀‖⁻¹ : ℝ) • @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀)) :=
  PaperLib.Quantum.tendsto_iteCoeff_ground hH hP hj

/-- Convergence of excited-state amplitudes (Eq. (1), `j ≥ μ`). -/
theorem tendsto_iteCoeff_excited {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hP : groundProjection hH ψ₀ ≠ 0)
    {j : Fin (Fintype.card (Fin Q → Bool))} (hj : groundMultiplicity hH ≤ j.val) :
    Tendsto (fun t ↦ iteCoeff hH t ψ₀ j) atTop (𝓝 0) :=
  PaperLib.Quantum.tendsto_iteCoeff_excited hH hP hj

/-- Convergence of ITE to the normalized ground-eigenspace projection. -/
theorem tendsto_iteState_ground {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hP : groundProjection hH ψ₀ ≠ 0) :
    Tendsto (fun t ↦ iteState H t ψ₀) atTop
      (𝓝 (‖groundProjection hH ψ₀‖⁻¹ • groundProjection hH ψ₀)) :=
  PaperLib.Quantum.tendsto_iteState_ground hH hP

/-- General convergence of ITE to the lowest-energy active eigenspace
(`imaginarytimeevolution.tex`, line 89). -/
theorem tendsto_iteState_active {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    let active := Finset.univ.filter fun j : Fin (Fintype.card (Fin Q → Bool)) ↦
      @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀ ≠ 0
    have hact : active.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hψ₀
      rw [← (sortedEigenbasis hH).sum_repr' ψ₀]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : @inner ℂ _ _ (sortedEigenbasis hH j) ψ₀ = 0 := by
        by_contra hne
        have : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        simp [hempty] at this
      simp [h0]
    let lamStar := (active.image (sortedEigenvalues hH)).min' (hact.image _)
    let proj := ∑ j ∈ Finset.univ.filter
        (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦ sortedEigenvalues hH j = lamStar),
      (@inner ℂ _ _ (sortedEigenbasis hH j) ψ₀) • sortedEigenbasis hH j
    Tendsto (fun t ↦ iteState H t ψ₀) atTop (𝓝 (‖proj‖⁻¹ • proj)) :=
  PaperLib.Quantum.tendsto_iteState_active hH hψ₀

/-- **Probability-1 non-orthogonality to the ground eigenspace** under the uniform spherical
probability measure (`imaginarytimeevolution.tex`, line 91). -/
theorem uniformSphereMeasure_ground_overlap_eq_one {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) :
    TauCeti.Probability.uniformSphereMeasure (QubitSpace Q)
      {ψ : Metric.sphere (0 : QubitSpace Q) 1 | groundProjection hH ψ.val ≠ 0} =
      1 := by
  have : Nontrivial (QubitSpace Q) :=
    ⟨⟨Cslib.Quantum.ket (fun _ ↦ false), 0, by
      intro h0
      have := congrArg (fun v : QubitSpace Q ↦ v.ofLp (fun _ ↦ false)) h0
      simp [Cslib.Quantum.ket_apply] at this⟩⟩
  let s : Set (Metric.sphere (0 : QubitSpace Q) 1) :=
    {ψ | groundProjection hH ψ.val = 0}
  have hs_zero : TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) s = 0 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
      PaperLib.Quantum.toSphere_orth_groundSpace_eq_zero hH, mul_zero]
  have hcompl : sᶜ = {ψ : Metric.sphere (0 : QubitSpace Q) 1 |
      groundProjection hH ψ.val ≠ 0} := rfl
  rw [← hcompl]
  have hle1 : (1 : ENNReal) ≤ TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) sᶜ := by
    calc
      (1 : ENNReal) = TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) Set.univ :=
        MeasureTheory.measure_univ.symm
      _ = TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) (sᶜ ∪ s) := by
        rw [Set.compl_union_self]
      _ ≤ TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) sᶜ +
          TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) s :=
        MeasureTheory.measure_union_le _ _
      _ = TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) sᶜ := by rw [hs_zero, add_zero]
  have hle2 : TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) sᶜ ≤ 1 := by
    calc
      TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) sᶜ ≤
          TauCeti.Probability.uniformSphereMeasure (QubitSpace Q) Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  exact le_antisymm hle2 hle1

/-- **Probability-1 convergence of ITE** (`imaginarytimeevolution.tex`, line 91, and Theorem 1
part 1): for almost every initial state on the unit sphere under the uniform law, ITE converges to
the normalized ground-eigenspace projection. -/
theorem tendsto_iteState_ground_ae {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) :
    ∀ᵐ ψ ∂(TauCeti.Probability.uniformSphereMeasure (QubitSpace Q)),
      Tendsto (fun t ↦ iteState H t ψ.val) atTop
        (𝓝 (‖groundProjection hH ψ.val‖⁻¹ • groundProjection hH ψ.val)) := by
  have : Nontrivial (QubitSpace Q) :=
    ⟨⟨Cslib.Quantum.ket (fun _ ↦ false), 0, by
      intro h0
      have := congrArg (fun v : QubitSpace Q ↦ v.ofLp (fun _ ↦ false)) h0
      simp [Cslib.Quantum.ket_apply] at this⟩⟩
  have hzero : TauCeti.Probability.uniformSphereMeasure (QubitSpace Q)
      {ψ : Metric.sphere (0 : QubitSpace Q) 1 | groundProjection hH ψ.val = 0} =
      0 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
      PaperLib.Quantum.toSphere_orth_groundSpace_eq_zero hH, mul_zero]
  have hae : ∀ᵐ ψ ∂(TauCeti.Probability.uniformSphereMeasure (QubitSpace Q)),
      groundProjection hH ψ.val ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using hzero
  exact hae.mono fun _ hP ↦ tendsto_iteState_ground hH hP

/-! ### Absence of critical slowing down (`imaginarytimeevolution.tex`, lines 93–97, Eq. (2)) -/

/-- Spherical gradient-flow ODE for ITE (Eq. (2)). -/
theorem hasDerivAt_iteState {Q : ℕ} (H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) (t : ℝ)
    {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    HasDerivAt (fun s ↦ iteState H s ψ₀)
      (-sphereTangentProj (iteState H t ψ₀)
        (WithLp.toLp 2 (H *ᵥ (iteState H t ψ₀).ofLp))) t :=
  PaperLib.Quantum.hasDerivAt_iteState H t hψ₀

/-- Energy dissipation formula `E'(t) = -2 ‖pr_{T_{ψ(t)} S}(H ψ(t))‖² ≤ 0`. -/
theorem hasDerivAt_iteEnergy {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    HasDerivAt (fun s ↦ iteEnergy H s ψ₀)
      (-2 * ‖sphereTangentProj (iteState H t ψ₀)
        (WithLp.toLp 2 (H *ᵥ (iteState H t ψ₀).ofLp))‖ ^ 2) t :=
  PaperLib.Quantum.hasDerivAt_iteEnergy hH t hψ₀

/-- Expectation energy `t ↦ E(t)` is monotonically decreasing along ITE. -/
theorem iteEnergy_antitone {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    Antitone (fun t ↦ iteEnergy H t ψ₀) :=
  PaperLib.Quantum.iteEnergy_antitone hH hψ₀

/-- Eigenstate characterization of vanishing energy gradient (`E'(t) = 0`). -/
theorem deriv_iteEnergy_eq_zero_iff {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0) :
    deriv (fun s ↦ iteEnergy H s ψ₀) t = 0 ↔
      H *ᵥ (iteState H t ψ₀).ofLp = (iteEnergy H t ψ₀ : ℂ) • (iteState H t ψ₀).ofLp :=
  PaperLib.Quantum.deriv_iteEnergy_eq_zero_iff hH t hψ₀

/-- Exact amplitude-squared ODE `d/dt |α_j(t)|² = 2 (E(t) - λ_j) |α_j(t)|²`. -/
theorem hasDerivAt_norm_sq_iteCoeff {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0)
    (j : Fin (Fintype.card (Fin Q → Bool))) :
    HasDerivAt (fun s ↦ ‖iteCoeff hH s ψ₀ j‖ ^ 2)
      (2 * (iteEnergy H t ψ₀ - sortedEigenvalues hH j) * ‖iteCoeff hH t ψ₀ j‖ ^ 2) t :=
  PaperLib.Quantum.hasDerivAt_norm_sq_iteCoeff hH t hψ₀ j

/-- Monotone increasing convergence of ground-eigenspace amplitudes (`j < μ`). -/
theorem norm_iteCoeff_monotone_of_ground {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ψ₀ ≠ 0)
    {j : Fin (Fintype.card (Fin Q → Bool))} (hj : j.val < groundMultiplicity hH) :
    Monotone (fun t ↦ ‖iteCoeff hH t ψ₀ j‖) :=
  PaperLib.Quantum.norm_iteCoeff_monotone_of_ground hH hψ₀ hj

/-- **Repaired excited-amplitude monotonicity**: once `E(t₀) ≤ λ_j`, the amplitude modulus
`|α_j(t)|` is monotonically decreasing for all `t ≥ t₀`. -/
theorem norm_iteCoeff_antitoneOn_of_energy_le {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) {ψ₀ : QubitSpace Q}
    (hψ₀ : ψ₀ ≠ 0) {j : Fin (Fintype.card (Fin Q → Bool))} {t₀ : ℝ}
    (hE : iteEnergy H t₀ ψ₀ ≤ sortedEigenvalues hH j) :
    AntitoneOn (fun t ↦ ‖iteCoeff hH t ψ₀ j‖) (Set.Ici t₀) := by
  have hsq_anti : AntitoneOn (fun t ↦ ‖iteCoeff hH t ψ₀ j‖ ^ 2) (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun t _ ↦ (hasDerivAt_norm_sq_iteCoeff hH t hψ₀ j).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_norm_sq_iteCoeff hH t hψ₀ j).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hasDerivAt_norm_sq_iteCoeff hH t hψ₀ j).deriv]
    have ht_le : t₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hEt : iteEnergy H t ψ₀ ≤ sortedEigenvalues hH j :=
      (iteEnergy_antitone hH hψ₀ ht_le).trans hE
    nlinarith [sq_nonneg ‖iteCoeff hH t ψ₀ j‖]
  intro t₁ ht₁ t₂ ht₂ hle
  have hsq := hsq_anti ht₁ ht₂ hle
  dsimp only at hsq ⊢
  nlinarith [norm_nonneg (iteCoeff hH t₁ ψ₀ j), norm_nonneg (iteCoeff hH t₂ ψ₀ j)]

/-- **Repaired global monotonicity for maximal-energy eigenstates**: if `λ_j` is the largest
eigenvalue of `H`, then `t ↦ |α_j(t)|` is globally antitone on `ℝ`. -/
theorem norm_iteCoeff_antitone_of_max_eigenvalue {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) {ψ₀ : QubitSpace Q}
    (hψ₀ : ψ₀ ≠ 0) {j : Fin (Fintype.card (Fin Q → Bool))}
    (hmax : ∀ k, sortedEigenvalues hH k ≤ sortedEigenvalues hH j) :
    Antitone (fun t ↦ ‖iteCoeff hH t ψ₀ j‖) := by
  intro t₁ t₂ hle
  have hE : iteEnergy H t₁ ψ₀ ≤ sortedEigenvalues hH j := by
    rw [iteEnergy_eq_sum_eigenvalues hH t₁ ψ₀]
    calc
      ∑ k, sortedEigenvalues hH k * ‖iteCoeff hH t₁ ψ₀ k‖ ^ 2
          ≤ ∑ k, sortedEigenvalues hH j * ‖iteCoeff hH t₁ ψ₀ k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _)
      _ = sortedEigenvalues hH j * ∑ k, ‖iteCoeff hH t₁ ψ₀ k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = sortedEigenvalues hH j := by rw [sum_norm_sq_iteCoeff hH t₁ hψ₀, mul_one]
  exact norm_iteCoeff_antitoneOn_of_energy_le hH hψ₀ hE le_rfl hle hle

private lemma eq_eigenvalue_of_diagonal_eigenvector {Q : ℕ}
    {d : (Fin Q → Bool) → ℝ} (hH : (Matrix.diagonal (fun x ↦ (d x : ℂ))).IsHermitian)
    (j : Fin (Fintype.card (Fin Q → Bool))) (z : Fin Q → Bool) :
    (sortedEigenvalues hH j - d z) *
      @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have h := hsym (sortedEigenbasis hH j) (Cslib.Quantum.ket z)
  have hl : (Matrix.toEuclideanLin (Matrix.diagonal (fun x ↦ (d x : ℂ))))
      (sortedEigenbasis hH j) = (sortedEigenvalues hH j : ℂ) • sortedEigenbasis hH j :=
    WithLp.ofLp_injective 2 (PaperLib.Quantum.mulVec_sortedEigenbasis hH j)
  have hr : (Matrix.toEuclideanLin (Matrix.diagonal (fun x ↦ (d x : ℂ))))
      (Cslib.Quantum.ket z) = (d z : ℂ) • Cslib.Quantum.ket z := by
    ext y
    change (Matrix.diagonal (fun x ↦ (d x : ℂ)) *ᵥ (Cslib.Quantum.ket z).ofLp) y = _
    simp only [Matrix.mulVec_diagonal, Cslib.Quantum.ket_apply]
    by_cases hy : y = z <;> simp [hy]
  rw [hl, hr, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  have hsub : ((sortedEigenvalues hH j : ℂ) - (d z : ℂ)) *
      @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
    linear_combination h
  simpa only [Complex.ofReal_sub] using hsub

/-- **Case-1 counterexample to unrestricted excited-amplitude monotonicity**
(`imaginarytimeevolution.tex`, lines 81 and 97): on 2 qubits with
`H = diag(0, 1, 10, 10)` and initial unit state
`ψ₀ = (1/10)|00⟩ + (1/2)|01⟩ + √(74/100)|10⟩`, the initial energy is `E(0) = 7.65 > 1`, so the
intermediate excited amplitude `|α₁(t)|` for eigenvalue `λ₁ = 1` strictly increases near `t = 0`
and is not monotonically decreasing on `[0, ∞)`. -/
theorem not_excited_amplitude_monotone :
    ∃ (H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hH : H.IsHermitian)
      (ψ₀ : QubitSpace 2),
      ‖ψ₀‖ = 1 ∧
      groundProjection hH ψ₀ ≠ 0 ∧
      ∃ j : Fin (Fintype.card (Fin 2 → Bool)),
        groundMultiplicity hH ≤ j.val ∧
        ¬ AntitoneOn (fun t ↦ ‖iteCoeff hH t ψ₀ j‖) (Set.Ici 0) := by
  let d : (Fin 2 → Bool) → ℝ := fun x ↦
    if !x 0 && !x 1 then 0 else if !x 0 && x 1 then 1 else 10
  let H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := Matrix.diagonal (fun x ↦ (d x : ℂ))
  have hH : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose]
    congr 1; ext x; simp
  let z00 : Fin 2 → Bool := fun _ ↦ false
  let z01 : Fin 2 → Bool := fun i ↦ i == 1
  let z10 : Fin 2 → Bool := fun i ↦ i == 0
  let z11 : Fin 2 → Bool := fun _ ↦ true
  let ψ₀ : QubitSpace 2 :=
    ((1 / 10 : ℝ) : ℂ) • Cslib.Quantum.ket z00 +
    ((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.ket z01 +
    ((Real.sqrt (74 / 100) : ℝ) : ℂ) • Cslib.Quantum.ket z10
  have hψ₀_apply : ∀ x : Fin 2 → Bool,
      ψ₀.ofLp x =
        (if x = z00 then ((1 / 10 : ℝ) : ℂ) else 0) +
        (if x = z01 then ((1 / 2 : ℝ) : ℂ) else 0) +
        (if x = z10 then ((Real.sqrt (74 / 100) : ℝ) : ℂ) else 0) := by
    intro x
    simp [ψ₀, Cslib.Quantum.ket_apply]
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
      simp only [hψ₀_apply]
      have hne01 : z00 ≠ z01 := by decide
      have hne02 : z00 ≠ z10 := by decide
      have hne03 : z00 ≠ z11 := by decide
      have hne12 : z01 ≠ z10 := by decide
      have hne13 : z01 ≠ z11 := by decide
      have hne23 : z10 ≠ z11 := by decide
      simp only [show (fun _ : Fin 2 ↦ false) = z00 from rfl,
        show (fun i : Fin 2 ↦ i == 1) = z01 from rfl,
        show (fun i : Fin 2 ↦ i == 0) = z10 from rfl,
        show (fun _ : Fin 2 ↦ true) = z11 from rfl,
        hne01, hne01.symm, hne02, hne02.symm, hne03.symm,
        hne12, hne12.symm, hne13.symm, hne23.symm, ↓reduceIte, add_zero, zero_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 74 / 100)]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  have hψ₀_ne : ψ₀ ≠ 0 := by intro h; simp [h] at hψ₀_norm
  have hE0 : iteEnergy H 0 ψ₀ = 765 / 100 := by
    rw [iteEnergy_zero H hψ₀_norm, PiLp.inner_apply, map_sum, sum_fin2_bool]
    simp only [H, Matrix.mulVec_diagonal, hψ₀_apply]
    have hne01 : z00 ≠ z01 := by decide
    have hne02 : z00 ≠ z10 := by decide
    have hne03 : z00 ≠ z11 := by decide
    have hne12 : z01 ≠ z10 := by decide
    have hne13 : z01 ≠ z11 := by decide
    have hne23 : z10 ≠ z11 := by decide
    have hd00 : d z00 = 0 := by simp [d, z00]
    have hd01 : d z01 = 1 := by simp [d, z01]
    have hd10 : d z10 = 10 := by simp [d, z10]
    simp only [show (fun _ : Fin 2 ↦ false) = z00 from rfl,
      show (fun i : Fin 2 ↦ i == 1) = z01 from rfl,
      show (fun i : Fin 2 ↦ i == 0) = z10 from rfl,
      show (fun _ : Fin 2 ↦ true) = z11 from rfl,
      hne01, hne01.symm, hne02, hne02.symm, hne03.symm,
      hne12, hne12.symm, hne13.symm, hne23.symm, hd00, hd01, hd10, ↓reduceIte, add_zero, zero_add,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_zero, Complex.ofReal_one, mul_zero,
      zero_mul, one_mul, map_zero, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 74 / 100)]
    norm_num
  have hex_eig : ∀ z : Fin 2 → Bool,
      ∃ j : Fin (Fintype.card (Fin 2 → Bool)),
        sortedEigenvalues hH j = d z ∧
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) ≠ 0 := by
    intro z
    by_contra hnone
    push Not at hnone
    have hket0 : Cslib.Quantum.ket z = 0 := by
      rw [← (sortedEigenbasis hH).sum_repr' (Cslib.Quantum.ket z)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have heq := eq_eigenvalue_of_diagonal_eigenvector hH j z
      rcases mul_eq_zero.mp heq with hlam | hzero
      · have hlam' : sortedEigenvalues hH j = d z :=
          sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by simpa using hlam))
        simp [hnone j hlam']
      · simp [hzero]
    have := congrArg (fun v : QubitSpace 2 ↦ v.ofLp z) hket0
    simp [Cslib.Quantum.ket_apply] at this
  have hz_cases : ∀ w : Fin 2 → Bool, w = z00 ∨ w = z01 ∨ w = z10 ∨ w = z11 := by decide
  obtain ⟨j0, hj0_eq, hj0_ne⟩ := hex_eig z00
  obtain ⟨j1, hj1_eq, _⟩ := hex_eig z01
  have hd00 : d z00 = 0 := by simp [d, z00]
  have hd01 : d z01 = 1 := by simp [d, z01]
  have hd10 : d z10 = 10 := by simp [d, z10]
  have hd11 : d z11 = 10 := by simp [d, z11]
  have hground_le : groundEnergy hH ≤ 0 := by
    rw [← hd00, ← hj0_eq]; exact groundEnergy_le hH j0
  have hj1_ge : groundMultiplicity hH ≤ j1.val := by
    by_contra hlt
    have hlt' : j1.val < groundMultiplicity hH := Nat.lt_of_not_le hlt
    have heq := (sortedEigenvalues_eq_groundEnergy_iff hH j1).mpr hlt'
    rw [hj1_eq, hd01] at heq
    linarith
  have hground_eq0 : groundEnergy hH = 0 := by
    have hge : 0 ≤ groundEnergy hH := by
      by_contra hneg
      push Not at hneg
      have h0_eq : sortedEigenvalues hH ⟨0, Fintype.card_pos⟩ = groundEnergy hH :=
        (sortedEigenvalues_eq_groundEnergy_iff hH ⟨0, Fintype.card_pos⟩).mpr
          (groundMultiplicity_pos hH)
      have hnon : ∀ z : Fin 2 → Bool, sortedEigenvalues hH ⟨0, Fintype.card_pos⟩ ≠ d z := by
        intro z
        have hdz : 0 ≤ d z := by
          rcases hz_cases z with rfl | rfl | rfl | rfl <;> linarith
        rw [h0_eq]
        linarith
      have hv0 : sortedEigenbasis hH ⟨0, Fintype.card_pos⟩ = 0 := by
        ext z
        have heq := eq_eigenvalue_of_diagonal_eigenvector hH ⟨0, Fintype.card_pos⟩ z
        have hne : (sortedEigenvalues hH ⟨0, Fintype.card_pos⟩ : ℂ) - (d z : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hnon z))
        have hinner0 : @inner ℂ _ _ (sortedEigenbasis hH ⟨0, Fintype.card_pos⟩)
            (Cslib.Quantum.ket z) = 0 := (mul_eq_zero.mp heq).resolve_left hne
        have hval : @inner ℂ _ _ (sortedEigenbasis hH ⟨0, Fintype.card_pos⟩)
            (Cslib.Quantum.ket z) =
              starRingEnd ℂ ((sortedEigenbasis hH ⟨0, Fintype.card_pos⟩).ofLp z) := by
          simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
        rw [hval] at hinner0
        exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hinner0
      exact (sortedEigenbasis hH).orthonormal.ne_zero ⟨0, Fintype.card_pos⟩ hv0
    linarith
  have hP0_ne : groundProjection hH ψ₀ ≠ 0 := by
    have hj0_lt : j0.val < groundMultiplicity hH :=
      (sortedEigenvalues_eq_groundEnergy_iff hH j0).mp
        (by rw [hj0_eq, hd00, hground_eq0])
    have hj0_orth : ∀ z : Fin 2 → Bool, z ≠ z00 →
        @inner ℂ _ _ (sortedEigenbasis hH j0) (Cslib.Quantum.ket z) = 0 := by
      intro z hz
      have heq := eq_eigenvalue_of_diagonal_eigenvector hH j0 z
      have hdz : d z ≠ 0 := by
        rcases hz_cases z with rfl | rfl | rfl | rfl
        · exact absurd rfl hz
        · rw [hd01]; norm_num
        · rw [hd10]; norm_num
        · rw [hd11]; norm_num
      have hne : (sortedEigenvalues hH j0 : ℂ) - (d z : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (by rw [hj0_eq, hd00]; exact sub_ne_zero.mpr hdz.symm)
      exact (mul_eq_zero.mp heq).resolve_left hne
    have hinner_j0 : @inner ℂ _ _ (sortedEigenbasis hH j0) ψ₀ ≠ 0 := by
      simp only [ψ₀, inner_add_right, inner_smul_right, hj0_orth z01 (by decide),
        hj0_orth z10 (by decide), mul_zero, add_zero]
      exact mul_ne_zero (by norm_num) hj0_ne
    intro hP0
    have h := congrArg (fun v ↦ @inner ℂ _ _ (sortedEigenbasis hH j0) v) hP0
    rw [inner_sortedEigenbasis_groundProjection, ite_eq_left hj0_lt, inner_zero_right] at h
    exact hinner_j0 h
  have hj1_orth : ∀ z : Fin 2 → Bool, z ≠ z01 →
      @inner ℂ _ _ (sortedEigenbasis hH j1) (Cslib.Quantum.ket z) = 0 := by
    intro z hz
    have heq := eq_eigenvalue_of_diagonal_eigenvector hH j1 z
    have hdz : d z ≠ 1 := by
      rcases hz_cases z with rfl | rfl | rfl | rfl
      · rw [hd00]; norm_num
      · exact absurd rfl hz
      · rw [hd10]; norm_num
      · rw [hd11]; norm_num
    have hne : (sortedEigenvalues hH j1 : ℂ) - (d z : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by rw [hj1_eq, hd01]; exact sub_ne_zero.mpr hdz.symm)
    exact (mul_eq_zero.mp heq).resolve_left hne
  have hj1_norm_z01 : ‖@inner ℂ _ _ (sortedEigenbasis hH j1) (Cslib.Quantum.ket z01)‖ ^ 2 = 1 := by
    have hnorm := (sortedEigenbasis hH).orthonormal.1 j1
    have hsum : ∑ x : Fin 2 → Bool,
        ‖@inner ℂ _ _ (sortedEigenbasis hH j1) (Cslib.Quantum.ket x)‖ ^ 2 = 1 := by
      have h1 : ‖sortedEigenbasis hH j1‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [← h1, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hval : @inner ℂ _ _ (sortedEigenbasis hH j1) (Cslib.Quantum.ket x) =
          starRingEnd ℂ ((sortedEigenbasis hH j1).ofLp x) := by
        simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
      rw [hval, Complex.norm_conj]
    rw [Finset.sum_eq_single z01] at hsum
    · exact hsum
    · intro x _ hx; simp [hj1_orth x hx]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hj1_coeff_sq : ‖iteCoeff hH 0 ψ₀ j1‖ ^ 2 = 1 / 4 := by
    rw [iteCoeff_zero hH hψ₀_norm j1]
    simp only [ψ₀, inner_add_right, inner_smul_right, hj1_orth z00 (by decide),
      hj1_orth z10 (by decide), mul_zero, add_zero, zero_add, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hj1_norm_z01]
    norm_num
  refine ⟨H, hH, ψ₀, hψ₀_norm, hP0_ne, j1, hj1_ge, ?_⟩
  intro hanti
  have hderiv := hasDerivAt_norm_sq_iteCoeff hH 0 hψ₀_ne j1
  rw [hE0, hj1_eq, hd01, hj1_coeff_sq] at hderiv
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from
      fun _ hx ↦ ne_of_gt hx))
  have hle0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s ↦ ‖iteCoeff hH s ψ₀ j1‖ ^ 2) 0 t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hle := hanti le_rfl (le_of_lt ht_pos) (le_of_lt ht_pos)
    dsimp only at hle
    have hsq_le : ‖iteCoeff hH t ψ₀ j1‖ ^ 2 ≤ ‖iteCoeff hH 0 ψ₀ j1‖ ^ 2 := by
      nlinarith [norm_nonneg (iteCoeff hH t ψ₀ j1), norm_nonneg (iteCoeff hH 0 ψ₀ j1)]
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq_le) ht_pos.le
  have hderiv_le : (2 * (765 / 100 - 1) * (1 / 4) : ℝ) ≤ 0 :=
    le_of_tendsto hslope hle0
  linarith

/-! ### Rate of convergence (`imaginarytimeevolution.tex`, lines 99–105, Eq. (3)) -/

/-- Exponential suppression of excited amplitudes (`j ≥ μ`, `t ≥ 0`). -/
theorem iteCoeff_norm_sq_le_of_excited {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t) {ψ₀ : QubitSpace Q}
    (hP : groundProjection hH ψ₀ ≠ 0) {j : Fin (Fintype.card (Fin Q → Bool))}
    (hj : groundMultiplicity hH ≤ j.val) :
    ‖iteCoeff hH t ψ₀ j‖ ^ 2 ≤
      ‖@inner ℂ _ _ (sortedEigenbasis hH j) ψ₀‖ ^ 2 *
        (‖groundProjection hH ψ₀‖ ^ 2)⁻¹ * Real.exp (-2 * t * spectralGap hH) :=
  PaperLib.Quantum.iteCoeff_norm_sq_le_of_excited hH ht hP hj

/-- Exact squared distance to the ground-state limit `‖ψ(t) - ψ_∞‖² = 2 (1 - √f(t))`. -/
theorem iteState_dist_sq_eq {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) (t : ℝ) {ψ₀ : QubitSpace Q} (hP : groundProjection hH ψ₀ ≠ 0) :
    ‖iteState H t ψ₀ - ‖groundProjection hH ψ₀‖⁻¹ • groundProjection hH ψ₀‖ ^ 2 =
      2 * (1 - Real.sqrt (iteFidelity hH t ψ₀)) :=
  PaperLib.Quantum.iteState_dist_sq_eq hH t hP

/-- Sharp state-distance convergence bound
`‖ψ(t) - ψ_∞‖² ≤ (1 - f(0)) / f(0) * exp (-2 t Δ)`. -/
theorem iteState_dist_sq_le_sharp {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1)
    (hP : groundProjection hH ψ₀ ≠ 0) :
    ‖iteState H t ψ₀ - ‖groundProjection hH ψ₀‖⁻¹ • groundProjection hH ψ₀‖ ^ 2 ≤
      (1 - iteFidelity hH 0 ψ₀) / iteFidelity hH 0 ψ₀ * Real.exp (-2 * t * spectralGap hH) :=
  PaperLib.Quantum.iteState_dist_sq_le_sharp hH ht hψ₀ hP

/-- Cubic-inverse-overlap state-distance bound (Eq. (3), with `O(e^{-2tΔ}) = 0`):
`‖ψ(t) - ψ_∞‖² ≤ f(0)⁻³ exp (-2 t Δ)`. -/
theorem iteState_dist_sq_le_cube {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1)
    (hP : groundProjection hH ψ₀ ≠ 0) :
    ‖iteState H t ψ₀ - ‖groundProjection hH ψ₀‖⁻¹ • groundProjection hH ψ₀‖ ^ 2 ≤
      Real.exp (-2 * t * spectralGap hH) / (iteFidelity hH 0 ψ₀) ^ 3 :=
  PaperLib.Quantum.iteState_dist_sq_le_cube hH ht hψ₀ hP

/-- Ground-state fidelity lower bound `f(t) ≥ 1 / (1 + f(0)⁻¹ exp (-2 t Δ))`. -/
theorem iteFidelity_ge {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {t : ℝ} (ht : 0 ≤ t) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1)
    (hP : groundProjection hH ψ₀ ≠ 0) :
    1 / (1 + (iteFidelity hH 0 ψ₀)⁻¹ * Real.exp (-2 * t * spectralGap hH)) ≤
      iteFidelity hH t ψ₀ :=
  PaperLib.Quantum.iteFidelity_ge hH ht hψ₀ hP

/-- Fidelity threshold time (`imaginarytimeevolution.tex`, line 105):
`t ≥ (log f - log (1 - f) - log f(0)) / (2 Δ)` and `t ≥ 0` implies `f(t) ≥ f`. -/
theorem iteFidelity_ge_of_time_ge {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) (hP : groundProjection hH ψ₀ ≠ 0)
    (hgap : 0 < spectralGap hH) {f t : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (ht0 : 0 ≤ t)
    (ht : (Real.log f - Real.log (1 - f) - Real.log (iteFidelity hH 0 ψ₀)) /
        (2 * spectralGap hH) ≤ t) :
    f ≤ iteFidelity hH t ψ₀ :=
  PaperLib.Quantum.iteFidelity_ge_of_time_ge hH hψ₀ hP hgap hf0 hf1 ht0 ht

/-- **Linear-in-`Q / Δ` threshold time** (`imaginarytimeevolution.tex`, line 105 and Theorem 1
part 1): whenever the initial overlap satisfies `f(0) ≥ c * 2^{-Q}` with `c > 0`, any target
fidelity `f ∈ (0, 1)` is guaranteed in time linear in `Q / Δ`. -/
theorem iteFidelity_ge_of_linear_time {Q : ℕ} {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ}
    (hH : H.IsHermitian) {ψ₀ : QubitSpace Q} (hψ₀ : ‖ψ₀‖ = 1) (hP : groundProjection hH ψ₀ ≠ 0)
    (hgap : 0 < spectralGap hH) {c f t : ℝ} (hc : 0 < c) (hf0 : 0 < f) (hf1 : f < 1)
    (hinit : c / (2 : ℝ) ^ Q ≤ iteFidelity hH 0 ψ₀) (ht0 : 0 ≤ t)
    (ht : ((Q : ℝ) * Real.log 2 - Real.log c + Real.log f - Real.log (1 - f)) /
        (2 * spectralGap hH) ≤ t) :
    f ≤ iteFidelity hH t ψ₀ := by
  refine iteFidelity_ge_of_time_ge hH hψ₀ hP hgap hf0 hf1 ht0 (le_trans ?_ ht)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlog : Real.log c - (Q : ℝ) * Real.log 2 ≤ Real.log (iteFidelity hH 0 ψ₀) := by
    have h1 := Real.log_le_log (by positivity : 0 < c / (2 : ℝ) ^ Q) hinit
    rw [Real.log_div hc.ne' (pow_ne_zero Q (by norm_num)), Real.log_pow] at h1
    exact h1
  linarith

/-! ### Combinatorial Optimisation (`imaginarytimeevolution.tex`, line 107) -/

/-- Every Pauli-`Z` combinatorial-optimisation Hamiltonian is diagonal in the computational
basis. -/
theorem pauliZ_toMatrix_eq_diagonal {Q B : ℕ} (H : PauliZHamiltonian Q B) :
    H.toBoundedOrder.toMatrix = Matrix.diagonal (fun z ↦ (H.energy z : ℂ)) :=
  PaperLib.Quantum.PauliZHamiltonian.toMatrix_eq_diagonal H

/-- **Hadamard-layer preparation of the equal superposition**: applying `hadamardCodes 0 Q` to
`|0...0⟩` prepares `uniformSuperposition Q` (`imaginarytimeevolution.tex`, line 107). -/
theorem uniformSuperposition_eq_hadamardLayer (Q : ℕ) :
    Cslib.Quantum.Circuit.eval
      (Cslib.Quantum.Circuit.ofCodes Q (Cslib.Quantum.hadamardCodes 0 Q))
      (Cslib.Quantum.ket (fun _ ↦ false)) = uniformSuperposition Q := by
  rw [Cslib.Quantum.eval_hadamardCodes_ket (o := 0) (p := Q) (by simp) (fun _ ↦ false)
    (fun _ ↦ rfl)]
  ext x
  simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply, uniformSuperposition_apply]
  have hglue : ∀ r : Fin Q → Bool,
      Cslib.Quantum.glue (Cslib.Quantum.blockEmb 0 (by simp)) r (fun _ ↦ false) = r := by
    intro r; ext i
    rw [Cslib.Quantum.glue_blockEmb_apply, dite_eq_left (by simp)]
    rfl
  simp_rw [hglue]
  simp [mul_ite, mul_one, mul_zero]

/-- **Multi-shot measurement convergence** (`imaginarytimeevolution.tex`, line 107):
`1 - (1 - n / S)^S → 1 - exp (-n)` as `S → ∞`. -/
theorem tendsto_multiShotSuccessProb (n : ℝ) :
    Tendsto (multiShotSuccessProb n) atTop (𝓝 (1 - Real.exp (-n))) := by
  suffices hpow : Tendsto (fun S : ℕ ↦ (1 - n / (S : ℝ)) ^ S) atTop (𝓝 (Real.exp (-n))) by
    change Tendsto (fun S : ℕ ↦ 1 - (1 - n / (S : ℝ)) ^ S) atTop (𝓝 (1 - Real.exp (-n)))
    exact tendsto_const_nhds.sub hpow
  by_cases hn : n = 0
  · subst hn; simp
  · have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      have h1 := (Real.hasDerivAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add 1)
      simpa [Function.comp_def] using h1
    have hslope := hasDerivAt_iff_tendsto_slope.mp hlog
    have harg : Tendsto (fun S : ℕ ↦ -n / (S : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := -n)).div_atTop tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with S hS
        exact Set.mem_compl_singleton_iff.mpr
          (div_ne_zero (neg_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hS.ne'))
    have hcomp : Tendsto (fun S : ℕ ↦ (Real.log (1 + (-n / (S : ℝ))) - Real.log (1 + 0)) /
        (-n / (S : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, slope_def_field, sub_zero] using hslope.comp harg
    have hmul : Tendsto (fun S : ℕ ↦ (S : ℝ) * Real.log (1 - n / (S : ℝ))) atTop (𝓝 (-n)) := by
      have hm := (tendsto_const_nhds (x := -n)).mul hcomp
      rw [mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with S hS
      have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      simp only [add_zero, Real.log_one, sub_zero]
      rw [show 1 + -n / (S : ℝ) = 1 - n / (S : ℝ) by ring]
      field_simp [hn, hS0]
    have hexp := (Real.continuous_exp.tendsto (-n)).comp hmul
    refine hexp.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt |n|
    filter_upwards [eventually_ge_atTop M] with S hS
    have hpos : 0 < 1 - n / (S : ℝ) := by
      have hS_gt : |n| < (S : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hS)
      have hS_pos : (0 : ℝ) < S := lt_of_le_of_lt (abs_nonneg n) hS_gt
      have hdiv : n / (S : ℝ) < 1 := (div_lt_one hS_pos).mpr
        (lt_of_le_of_lt (le_abs_self n) hS_gt)
      linarith
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- **Exact initial ground-state overlap for Pauli-`Z` Hamiltonians**: starting from the uniform
superposition `|+⟩^{⊗ Q}`, the initial ground-state fidelity is exactly `μ / 2^Q`. -/
theorem pauliZ_uniformSuperposition_groundOverlap {Q B : ℕ} (H : PauliZHamiltonian Q B) :
    iteFidelity H.toBoundedOrder.isHermitian_toMatrix 0 (uniformSuperposition Q) =
      (groundMultiplicity H.toBoundedOrder.isHermitian_toMatrix : ℝ) / (2 : ℝ) ^ Q := by
  set hH := H.toBoundedOrder.isHermitian_toMatrix
  rw [iteFidelity_zero hH (norm_uniformSuperposition Q)]
  have hmul : ∀ (j : Fin (Fintype.card (Fin Q → Bool))) (z : Fin Q → Bool),
      (sortedEigenvalues hH j - H.energy z) *
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
    intro j z
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have h := hsym (sortedEigenbasis hH j) (Cslib.Quantum.ket z)
    have hl : (Matrix.toEuclideanLin H.toBoundedOrder.toMatrix) (sortedEigenbasis hH j) =
        (sortedEigenvalues hH j : ℂ) • sortedEigenbasis hH j :=
      WithLp.ofLp_injective 2 (PaperLib.Quantum.mulVec_sortedEigenbasis hH j)
    have hr : (Matrix.toEuclideanLin H.toBoundedOrder.toMatrix) (Cslib.Quantum.ket z) =
        (H.energy z : ℂ) • Cslib.Quantum.ket z :=
      WithLp.ofLp_injective 2 (H.mulVec_ket z)
    rw [hl, hr, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hsub : ((sortedEigenvalues hH j : ℂ) - (H.energy z : ℂ)) *
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
      linear_combination h
    simpa only [Complex.ofReal_sub] using hsub
  let S₀ : Finset (Fin Q → Bool) := Finset.univ.filter fun z ↦ H.energy z = groundEnergy hH
  have horth_off : ∀ (j : Fin (Fintype.card (Fin Q → Bool))) (z : Fin Q → Bool),
      j.val < groundMultiplicity hH → z ∉ S₀ →
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
    intro j z hj hz
    have hj_eq := (sortedEigenvalues_eq_groundEnergy_iff hH j).mpr hj
    have hz_ne : H.energy z ≠ groundEnergy hH := fun h ↦
      hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : (sortedEigenvalues hH j : ℂ) - (H.energy z : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      refine Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ?_)
      rw [hj_eq]; exact hz_ne.symm
    exact (mul_eq_zero.mp (hmul j z)).resolve_left hne
  have horth_exc : ∀ (j : Fin (Fintype.card (Fin Q → Bool))) (z : Fin Q → Bool),
      ¬ j.val < groundMultiplicity hH → z ∈ S₀ →
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
    intro j z hj hz
    have hj_ne : sortedEigenvalues hH j ≠ groundEnergy hH := fun h ↦
      hj ((sortedEigenvalues_eq_groundEnergy_iff hH j).mp h)
    have hz_eq : H.energy z = groundEnergy hH := (Finset.mem_filter.mp hz).2
    have hne : (sortedEigenvalues hH j : ℂ) - (H.energy z : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (by rw [hz_eq]; exact hj_ne))
    exact (mul_eq_zero.mp (hmul j z)).resolve_left hne
  have hcard : S₀.card = groundMultiplicity hH := by
    have hsum_eq : (S₀.card : ℝ) = (groundMultiplicity hH : ℝ) := by
      have h1 : (S₀.card : ℝ) = ∑ z ∈ S₀, ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦ j.val < groundMultiplicity hH),
          ‖@inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z)‖ ^ 2 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hparseval := (sortedEigenbasis hH).sum_sq_norm_inner_right (Cslib.Quantum.ket z)
        rw [Cslib.Quantum.norm_ket, one_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦ j.val < groundMultiplicity hH)] at hparseval
        have hzero : ∑ j ∈ Finset.univ.filter
            (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦ ¬ j.val < groundMultiplicity hH),
            ‖@inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp [horth_exc j z (Finset.mem_filter.mp hj).2 hz]
        rw [hzero, add_zero] at hparseval
        simpa using hparseval.symm
      have h2 : (groundMultiplicity hH : ℝ) = ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦ j.val < groundMultiplicity hH),
          ∑ z ∈ S₀, ‖@inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z)‖ ^ 2 := by
        have hμ : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦
            j.val < groundMultiplicity hH)).card = groundMultiplicity hH := by
          have := PaperLib.Quantum.groundMultiplicity_le_card hH
          have hbij : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin Q → Bool)) ↦
              j.val < groundMultiplicity hH)).card = (Finset.range (groundMultiplicity hH)).card :=
            Finset.card_bij (fun k _ ↦ k.val)
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) this⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
          simpa using hbij
        conv_lhs => rw [← hμ, Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnorm := (sortedEigenbasis hH).orthonormal.1 j
        have hsum_z : ∑ z : Fin Q → Bool,
            ‖@inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z)‖ ^ 2 = 1 := by
          have hsq : ‖sortedEigenbasis hH j‖ ^ 2 = 1 := by rw [hnorm, one_pow]
          rw [← hsq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hval : @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) =
              starRingEnd ℂ ((sortedEigenbasis hH j).ofLp z) := by
            simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
          rw [hval, Complex.norm_conj]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : Fin Q → Bool ↦ H.energy z = groundEnergy hH)] at hsum_z
        have hzero : ∑ z ∈ Finset.univ.filter
            (fun z : Fin Q → Bool ↦ ¬ H.energy z = groundEnergy hH),
            ‖@inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            have hz' : z ∉ S₀ := fun hm ↦
              (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hm).2
            simp [horth_off j z (Finset.mem_filter.mp hj).2 hz']
        rw [hzero, add_zero] at hsum_z
        simpa [S₀] using hsum_z.symm
      rw [h1, h2, Finset.sum_comm]
    exact_mod_cast hsum_eq
  have hP_eq : groundProjection hH (uniformSuperposition Q) =
      ∑ z ∈ S₀, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q • Cslib.Quantum.ket z := by
    have hunif := uniformSuperposition_eq_sum Q
    have hP_ket : ∀ z : Fin Q → Bool, groundProjection hH (Cslib.Quantum.ket z) =
        if z ∈ S₀ then Cslib.Quantum.ket z else 0 := by
      intro z
      by_cases hz : z ∈ S₀
      · simp only [hz, ↓reduceIte]
        conv_lhs =>
          rw [← (sortedEigenbasis hH).sum_repr' (groundProjection hH (Cslib.Quantum.ket z))]
        conv_rhs => rw [← (sortedEigenbasis hH).sum_repr' (Cslib.Quantum.ket z)]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • sortedEigenbasis hH j) ?_
        rw [inner_sortedEigenbasis_groundProjection]
        split_ifs with hj
        · rfl
        · exact (horth_exc j z hj hz).symm
      · simp only [hz, ↓reduceIte]
        rw [← (sortedEigenbasis hH).sum_repr' (groundProjection hH (Cslib.Quantum.ket z))]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [inner_sortedEigenbasis_groundProjection]
        split_ifs with hj
        · simp [horth_off j z hj hz]
        · simp
    have hP_lin : ∀ (s : Finset (Fin Q → Bool)) (c : (Fin Q → Bool) → ℂ),
        groundProjection hH (∑ z ∈ s, c z • Cslib.Quantum.ket z) =
          ∑ z ∈ s, c z • groundProjection hH (Cslib.Quantum.ket z) := by
      intro s c
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : groundProjection hH (0 : QubitSpace Q) = 0 := by
          simpa using groundProjection_smul hH 0 (0 : QubitSpace Q)
        simpa using h0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, groundProjection_add,
          groundProjection_smul, ih]
    rw [hunif, hP_lin]
    simp_rw [hP_ket, smul_ite, smul_zero, ← Finset.sum_filter]
    congr 1; ext z; simp
  rw [hP_eq, EuclideanSpace.norm_sq_eq]
  have hsum_val : ∀ x : Fin Q → Bool,
      ‖(∑ z ∈ S₀, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Q • Cslib.Quantum.ket z).ofLp x‖ ^ 2 =
        if x ∈ S₀ then ((2 : ℝ) ^ Q)⁻¹ else 0 := by
    intro x
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hx : x ∈ S₀
    · simp only [hx, ↓reduceIte, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow]
      rw [← pow_mul, mul_comm Q 2, pow_mul, Real.sq_sqrt (by norm_num)]
    · simp [hx]
  simp_rw [hsum_val]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard,
    div_eq_mul_inv]

/-- **Combinatorial-optimisation success probability lower bound**
(`imaginarytimeevolution.tex`, line 107):
`p(t) ≥ 1 / (1 + 2^Q μ⁻¹ exp (-2 t Δ))`. -/
theorem combinatorial_iteFidelity_ge {Q B : ℕ} (H : PauliZHamiltonian Q B) {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + (2 : ℝ) ^ Q * (groundMultiplicity H.toBoundedOrder.isHermitian_toMatrix : ℝ)⁻¹ *
        Real.exp (-2 * t * spectralGap H.toBoundedOrder.isHermitian_toMatrix)) ≤
      iteFidelity H.toBoundedOrder.isHermitian_toMatrix t (uniformSuperposition Q) := by
  set hH := H.toBoundedOrder.isHermitian_toMatrix
  have hP : groundProjection hH (uniformSuperposition Q) ≠ 0 := by
    intro h0
    have hov := pauliZ_uniformSuperposition_groundOverlap H
    rw [iteFidelity_zero hH (norm_uniformSuperposition Q), h0, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0)] at hov
    have hpos : (0 : ℝ) < (groundMultiplicity hH : ℝ) / (2 : ℝ) ^ Q :=
      div_pos (Nat.cast_pos.mpr (groundMultiplicity_pos hH)) (by positivity)
    linarith
  have hge := iteFidelity_ge hH ht (norm_uniformSuperposition Q) hP
  rw [pauliZ_uniformSuperposition_groundOverlap H, inv_div, div_eq_mul_inv] at hge
  exact hge

/-- **Combinatorial-optimisation linear-in-`Q / Δ` threshold time**
(`imaginarytimeevolution.tex`, line 107):
`t ≥ (Q log 2 - log μ + log ε - log (1 - ε)) / (2 Δ)` and `t ≥ 0` implies `p(t) ≥ ε`. -/
theorem combinatorial_iteFidelity_ge_of_time_ge {Q B : ℕ} (H : PauliZHamiltonian Q B)
    (hgap : 0 < spectralGap H.toBoundedOrder.isHermitian_toMatrix) {ε t : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (ht0 : 0 ≤ t)
    (ht : ((Q : ℝ) * Real.log 2 -
        Real.log (groundMultiplicity H.toBoundedOrder.isHermitian_toMatrix : ℝ) +
        Real.log ε - Real.log (1 - ε)) /
        (2 * spectralGap H.toBoundedOrder.isHermitian_toMatrix) ≤ t) :
    ε ≤ iteFidelity H.toBoundedOrder.isHermitian_toMatrix t (uniformSuperposition Q) := by
  set hH := H.toBoundedOrder.isHermitian_toMatrix
  have hμ_pos : (0 : ℝ) < (groundMultiplicity hH : ℝ) :=
    Nat.cast_pos.mpr (groundMultiplicity_pos hH)
  have hP : groundProjection hH (uniformSuperposition Q) ≠ 0 := by
    intro h0
    have hov := pauliZ_uniformSuperposition_groundOverlap H
    rw [iteFidelity_zero hH (norm_uniformSuperposition Q), h0, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0)] at hov
    have hpos : (0 : ℝ) < (groundMultiplicity hH : ℝ) / (2 : ℝ) ^ Q :=
      div_pos hμ_pos (by positivity)
    linarith
  exact iteFidelity_ge_of_linear_time hH (norm_uniformSuperposition Q) hP hgap hμ_pos hε0 hε1
    (le_of_eq (pauliZ_uniformSuperposition_groundOverlap H).symm) ht0 ht

end Papers.arxiv_2506_03014
