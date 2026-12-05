module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_07965.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Nonlinear Gardner Energy, Hamiltonian Flows, Dyadic Grids, and 1D Rearrangement

This module establishes the foundational nonlinear phase-space carriers, Liouville volume
preservation for compactly supported Hamiltonian diffeomorphisms, dyadic lattice restacking
approximations, source-errata counterexamples, and 1D Schwarz symmetric decreasing rearrangement
for Section 1 (`2nd_draft.tex`, lines 90–96) and Appendix Section 4.2 (`2nd_draft.tex`,
lines 303–315) of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`, *On Minimizing Phase
Space Energies*). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.MeasurePreservingEquiv`,
  `Papers.arxiv_2503_07965.gardnerEnergy`, and
  `Papers.arxiv_2503_07965.gardnerEnergy_le_linearGardnerEnergy`: nonlinear Gardner energy
  `E_G = inf_{ϕ} E[f₀ ∘ ϕ⁻¹]` over volume-preserving measurable equivalences of `PhaseSpace n`
  with integrable pushforward energy, and comparison with `linearGardnerEnergy`.
* `Papers.arxiv_2503_07965.phaseSpaceProdEquiv`,
  `Papers.arxiv_2503_07965.IsCompactlySupportedHamDiff`,
  `Papers.arxiv_2503_07965.hamGromovEnergy`,
  `Papers.arxiv_2503_07965.isCompactlySupportedHamDiff_id`,
  `Papers.arxiv_2503_07965.IsCompactlySupportedHamDiff.symm`,
  `Papers.arxiv_2503_07965.isCompactlySupportedHamDiff_comp`,
  `Papers.arxiv_2503_07965.measurePreserving_of_isCompactlySupportedHamDiff`, and
  `Papers.arxiv_2503_07965.gardnerEnergy_le_hamGromovEnergy`: compactly supported Hamiltonian
  diffeomorphisms on `PhaseSpace n`, group closure, Liouville volume preservation, and comparison
  between Gardner and Hamiltonian energies.
* `Papers.arxiv_2503_07965.dyadicStep`, `Papers.arxiv_2503_07965.dyadicCell`,
  `Papers.arxiv_2503_07965.trimmedDyadicCell`, `Papers.arxiv_2503_07965.dyadicCubeGrid`,
  `Papers.arxiv_2503_07965.dyadicApproxDist`, and
  `Papers.arxiv_2503_07965.dyadicDiscreteEnergy`: dyadic lattice partition, `δ`-trimmed closed
  cubes, piecewise-constant approximation, and sorted discrete restacking energy with cell-volume
  factor `h ^ (2 * n)`.
* `Papers.arxiv_2503_07965.tendsto_unscaledDyadicDiscreteEnergy_atTop`,
  `Papers.arxiv_2503_07965.one_lt_exp_one_div_of_pos`, and
  `Papers.arxiv_2503_07965.trimmedDyadicCell_exp_one_div_eq_empty`: counterexamples verifying
  the Section 4.2 statement discrepancies on lines 309 and 315.
* `Papers.arxiv_2503_07965.schwarzRearrangementDist1D`,
  `Papers.arxiv_2503_07965.integral_kineticEnergy1D_schwarzRearrangement_le`, and
  `Papers.arxiv_2503_07965.integral_kineticEnergy1D_schwarzRearrangement_le_comp`: 1D symmetric
  decreasing rearrangement minimization for `ℰ(p) = p² / 2` via `TauCeti.schwarzRearrangement`.

## Source correspondence

* Section 1 (`2nd_draft.tex`, lines 90–96): `gardnerEnergy`, `IsCompactlySupportedHamDiff`,
  `hamGromovEnergy`, `gardnerEnergy_le_linearGardnerEnergy`, and
  `gardnerEnergy_le_hamGromovEnergy`.
* Section 4.2 (`2nd_draft.tex`, lines 306–311): `dyadicStep`, `dyadicCell`, `dyadicApproxDist`,
  `dyadicDiscreteEnergy`, `dyadicDiscreteEnergy_eq_iInf`, and
  `integral_kineticEnergy1D_schwarzRearrangement_le`.
* Section 4.2 (`2nd_draft.tex`, line 315): `trimmedDyadicCell`,
  `trimmedDyadicCell_subset_dyadicCell`, and `volume_trimmedDyadicCell`.

## Formalization Notes

* In Section 4.2 (`2nd_draft.tex`, line 309), `E^{(n)} = ∑_{i=1}^∞ f(λ_{i,f}) ℰ(λ_{i,ℰ})` omits
  the cell-volume factor `h^{2n}` (`dyadicStep k ^ (2 * n)`): without `h^{2n}`, the sum diverges
  to `+∞` on continuous compactly supported nonnegative distributions
  (`tendsto_unscaledDyadicDiscreteEnergy_atTop`).
* In Section 4.2 (`2nd_draft.tex`, line 315), `δ = exp(1 / h)` satisfies `1 < exp(1 / h)` for all
  `h > 0` (`one_lt_exp_one_div_of_pos`), diverges to `+∞` as `h → 0+`
  (`tendsto_exp_one_div_dyadicStep_atTop`), and leaves `trimmedDyadicCell` empty for `k ≥ 0`
  (`trimmedDyadicCell_exp_one_div_eq_empty`), whereas `δ = exp(-1 / h)` tends to `0` from above
  (`tendsto_exp_neg_one_div_dyadicStep_zero`).
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ContDiff NNReal ENNReal Topology Matrix.SpecialLinearGroup

namespace Papers.arxiv_2503_07965

/-! ### 1. Nonlinear Gardner Energy and Volume-Preserving Bijections -/

/-- Volume-preserving measurable equivalences of `PhaseSpace n`. -/
abbrev MeasurePreservingEquiv (n : ℕ) :=
  { ϕ : PhaseSpace n ≃ᵐ PhaseSpace n //
    MeasurePreserving ϕ (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)) }

/-- Identity volume-preserving measurable equivalence on `PhaseSpace n`. -/
def idMeasurePreservingEquiv (n : ℕ) : MeasurePreservingEquiv n :=
  ⟨MeasurableEquiv.refl (PhaseSpace n), MeasurePreserving.id volume⟩

@[simp]
lemma coe_idMeasurePreservingEquiv (n : ℕ) :
    (idMeasurePreservingEquiv n).1 = MeasurableEquiv.refl (PhaseSpace n) := by rfl

/-- Nonlinear Gardner energy `E_G = inf_{ϕ} E[f₀ ∘ ϕ⁻¹]` over volume-preserving measurable
equivalences `ϕ` of `PhaseSpace n` whose rearranged distribution has Bochner-integrable energy
against `ℰ`. Requiring `Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z))` matches the standing `L¹`
assumption of Section 4.2 and prevents `+∞`-energy rearrangements from evaluating to `0` under
totalized Bochner integration when `ℰ` is unbounded above. -/
noncomputable def gardnerEnergy {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  sInf { E : ℝ | ∃ ϕ : MeasurePreservingEquiv n,
    Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) ∧
      E = distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) }

lemma gardnerEnergy_def {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) :
    gardnerEnergy ℰ f₀ =
      sInf { E : ℝ | ∃ ϕ : MeasurePreservingEquiv n,
        Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) ∧
          E = distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) } := by rfl

private lemma bddBelow_gardnerEnergy_set {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    {m : ℝ} (hm : ∀ z, m ≤ ℰ z) (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf_int : Integrable f₀) :
    BddBelow { E : ℝ | ∃ ϕ : MeasurePreservingEquiv n,
      Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) ∧
        E = distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) } := by
  refine ⟨m * ∫ z, f₀ z, ?_⟩
  rintro E ⟨ϕ, hint, rfl⟩
  have hsymm : MeasurePreserving ϕ.1.symm volume volume := ϕ.2.symm ϕ.1
  have hf_comp : Integrable (fun z ↦ f₀ (ϕ.1.symm z)) :=
    (hsymm.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  have hle : (fun z ↦ m * f₀ (ϕ.1.symm z)) ≤ fun z ↦ ℰ z * f₀ (ϕ.1.symm z) :=
    fun z ↦ mul_le_mul_of_nonneg_right (hm z) (hf_nonneg _)
  calc m * ∫ z, f₀ z
      = m * ∫ z, f₀ (ϕ.1.symm z) := by rw [hsymm.integral_comp' f₀]
    _ = ∫ z, m * f₀ (ϕ.1.symm z) := (integral_const_mul m _).symm
    _ ≤ ∫ z, ℰ z * f₀ (ϕ.1.symm z) := integral_mono (hf_comp.const_mul m) hint hle
    _ = distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) := (distributionEnergy_def _ _).symm

/-- Upper-bound introduction rule for `gardnerEnergy`. -/
theorem gardnerEnergy_le {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hbdd : BddBelow (Set.range ℰ)) (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf_int : Integrable f₀)
    (ϕ : MeasurePreservingEquiv n) (hint : Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z))) :
    gardnerEnergy ℰ f₀ ≤ distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) := by
  obtain ⟨m, hm⟩ := hbdd
  exact csInf_le (bddBelow_gardnerEnergy_set (fun z ↦ hm ⟨z, rfl⟩) hf_nonneg hf_int)
    ⟨ϕ, hint, rfl⟩

/-- Greatest-lower-bound rule for `gardnerEnergy` when `ℰ * f₀` is integrable. -/
theorem le_gardnerEnergy {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (h0 : Integrable (fun z ↦ ℰ z * f₀ z)) {c : ℝ}
    (hc : ∀ ϕ : MeasurePreservingEquiv n, Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) →
      c ≤ distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z))) :
    c ≤ gardnerEnergy ℰ f₀ := by
  refine le_csInf ⟨distributionEnergy ℰ f₀, idMeasurePreservingEquiv n, h0, rfl⟩ ?_
  rintro E ⟨ϕ, hint, rfl⟩
  exact hc ϕ hint

/-- Existence of an `ε`-minimizing volume-preserving measurable equivalence for `gardnerEnergy`. -/
theorem exists_lt_gardnerEnergy_add {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (h0 : Integrable (fun z ↦ ℰ z * f₀ z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϕ : MeasurePreservingEquiv n,
      Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) ∧
        distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) < gardnerEnergy ℰ f₀ + ε := by
  have hne : { E : ℝ | ∃ ϕ : MeasurePreservingEquiv n,
      Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z)) ∧
        E = distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) }.Nonempty :=
    ⟨distributionEnergy ℰ f₀, idMeasurePreservingEquiv n, h0, rfl⟩
  obtain ⟨E, ⟨ϕ, hint, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨ϕ, hint, hlt⟩

/-- When every volume-preserving rearrangement has integrable energy (e.g. when `ℰ` is bounded
and measurable and `f₀` is integrable), `gardnerEnergy` coincides with the unconditional indexed
infimum over `MeasurePreservingEquiv n`. -/
theorem gardnerEnergy_eq_iInf_of_forall_integrable {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hint : ∀ ϕ : MeasurePreservingEquiv n, Integrable (fun z ↦ ℰ z * f₀ (ϕ.1.symm z))) :
    gardnerEnergy ℰ f₀ =
      ⨅ ϕ : MeasurePreservingEquiv n, distributionEnergy ℰ (fun z ↦ f₀ (ϕ.1.symm z)) := by
  rw [gardnerEnergy_def, iInf]
  congr 1
  ext E
  simp only [mem_ofPred_eq, mem_range]
  exact ⟨fun ⟨ϕ, _, hE⟩ ↦ ⟨ϕ, hE.symm⟩, fun ⟨ϕ, hE⟩ ↦ ⟨ϕ, hint ϕ, hE.symm⟩⟩

/-- Volume-preserving measurable equivalence `w ↦ A *ᵥ (w - b)` associated with an affine special
linear transformation `(A, b) ∈ SL(2n) × ℝ^{2n}`, whose inverse is `z ↦ A⁻¹ *ᵥ z + b`. -/
noncomputable def affineSLMeasurePreservingEquiv {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n) :
    MeasurePreservingEquiv n := by
  let Amat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (A : Matrix _ _ ℝ)
  have huA : IsUnit Amat.det := by simp [Amat, A.2]
  let f : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := Matrix.toLin' Amat
  have hdet_lin : LinearMap.det f ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact huA.ne_zero
  have hmp_lin : MeasurePreserving f (volume : Measure (PhaseSpace n))
      (volume : Measure (PhaseSpace n)) := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_lin, LinearMap.det_toLin',
      A.2, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  let e_lin : PhaseSpace n ≃ᵐ PhaseSpace n :=
    { toFun := fun z ↦ Amat *ᵥ z
      invFun := fun z ↦ Amat⁻¹ *ᵥ z
      left_inv := fun z ↦ by
        dsimp only; rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec]
      right_inv := fun z ↦ by
        dsimp only; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, one_mulVec]
      measurable_toFun := hmp_lin.measurable
      measurable_invFun := by
        have h := (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' Amat⁻¹)).measurable
        have heq : (Matrix.toLin' Amat⁻¹ : PhaseSpace n → PhaseSpace n) = fun z ↦ Amat⁻¹ *ᵥ z :=
          by ext z i; rfl
        rwa [heq] at h }
  let e_sub : PhaseSpace n ≃ᵐ PhaseSpace n := MeasurableEquiv.addRight (-b)
  have hmp_sub : MeasurePreserving e_sub volume volume :=
    measurePreserving_add_right volume (-b)
  have hmp_elin : MeasurePreserving e_lin volume volume := by
    have heq : (e_lin : PhaseSpace n → PhaseSpace n) = f := by ext z i; rfl
    rwa [heq]
  exact ⟨e_sub.trans e_lin, hmp_elin.comp hmp_sub⟩

@[simp]
lemma affineSLMeasurePreservingEquiv_symm_apply {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n) (z : PhaseSpace n) :
    (affineSLMeasurePreservingEquiv A b).1.symm z = (A : Matrix _ _ ℝ)⁻¹ *ᵥ z + b := by
  change (MeasurableEquiv.addRight (-b)).symm ((A : Matrix _ _ ℝ)⁻¹ *ᵥ z) = _
  simp

/-- Every affine special linear transformation defines a volume-preserving measurable equivalence,
so the nonlinear Gardner energy never exceeds `linearGardnerEnergy`. -/
theorem gardnerEnergy_le_linearGardnerEnergy {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hbdd : BddBelow (Set.range ℰ)) (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf_int : Integrable f₀)
    (hlin_int : ∀ (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
      Integrable (fun z ↦ ℰ z * linearTransformDist (A : Matrix _ _ ℝ) b f₀ z)) :
    gardnerEnergy ℰ f₀ ≤ linearGardnerEnergy ℰ f₀ := by
  rw [linearGardnerEnergy_def]
  refine le_ciInf fun A ↦ le_ciInf fun b ↦ ?_
  have hint :
      Integrable (fun z ↦ ℰ z * f₀ ((affineSLMeasurePreservingEquiv A b).1.symm z)) := by
    simpa only [affineSLMeasurePreservingEquiv_symm_apply, ← linearTransformDist_apply] using
      hlin_int A b
  simpa only [affineSLMeasurePreservingEquiv_symm_apply, ← linearTransformDist_apply] using
    gardnerEnergy_le hbdd hf_nonneg hf_int (affineSLMeasurePreservingEquiv A b) hint

/-! ### 2. Compactly Supported Hamiltonian Diffeomorphisms and Liouville's Theorem -/

/-- Canonical continuous linear equivalence between `PhaseSpace n` (`Fin n ⊕ Fin n → ℝ`) and the
standard symplectic product `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def phaseSpaceProdEquiv (n : ℕ) :
    PhaseSpace n ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr))
      invFun := fun qp ↦ Sum.elim qp.1.ofLp qp.2.ofLp
      map_add' := fun x y ↦ by ext i <;> rfl
      map_smul' := fun r x ↦ by ext i <;> rfl
      left_inv := fun z ↦ by ext (i | i) <;> rfl
      right_inv := fun qp ↦ by ext i <;> rfl }

@[simp]
lemma phaseSpaceProdEquiv_fst_apply {n : ℕ} (z : PhaseSpace n) (i : Fin n) :
    (phaseSpaceProdEquiv n z).1 i = z (Sum.inl i) := by rfl

@[simp]
lemma phaseSpaceProdEquiv_snd_apply {n : ℕ} (z : PhaseSpace n) (i : Fin n) :
    (phaseSpaceProdEquiv n z).2 i = z (Sum.inr i) := by rfl

@[simp]
lemma phaseSpaceProdEquiv_symm_inl {n : ℕ}
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (phaseSpaceProdEquiv n).symm qp (Sum.inl i) = qp.1 i := by rfl

@[simp]
lemma phaseSpaceProdEquiv_symm_inr {n : ℕ}
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (phaseSpaceProdEquiv n).symm qp (Sum.inr i) = qp.2 i := by rfl

/-- A map `φ : PhaseSpace n → PhaseSpace n` is a compactly supported Hamiltonian diffeomorphism if
it is the time-`1` flow (conjugated by `phaseSpaceProdEquiv n`) of a `C^∞` time-dependent
Hamiltonian `H` with compact spatial support `S` and globally Lipschitz suspension. -/
def IsCompactlySupportedHamDiff (n : ℕ) (φ : PhaseSpace n → PhaseSpace n) : Prop :=
  ∃ (H : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (K : ℝ≥0)
    (hX : LipschitzWith K
      ((TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H)),
    ContDiff ℝ ∞ (Function.uncurry H) ∧
    IsCompact S ∧
    (∀ t z, z ∉ S → H t z = 0) ∧
    ∀ z, φ z = (phaseSpaceProdEquiv n).symm
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow
        H hX 0 1 (phaseSpaceProdEquiv n z))

lemma isCompactlySupportedHamDiff_def (n : ℕ) (φ : PhaseSpace n → PhaseSpace n) :
    IsCompactlySupportedHamDiff n φ ↔
      ∃ (H : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
        (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
        (K : ℝ≥0)
        (hX : LipschitzWith K
          ((TauCeti.stdSymplecticForm
            (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H)),
        ContDiff ℝ ∞ (Function.uncurry H) ∧
        IsCompact S ∧
        (∀ t z, z ∉ S → H t z = 0) ∧
        ∀ z, φ z = (phaseSpaceProdEquiv n).symm
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow
            H hX 0 1 (phaseSpaceProdEquiv n z)) := Iff.rfl

/-- Every compactly supported Hamiltonian diffeomorphism is bijective. -/
theorem IsCompactlySupportedHamDiff.bijective {n : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : IsCompactlySupportedHamDiff n φ) : Function.Bijective φ := by
  obtain ⟨H, _, K, hX, _, _, _, hflow⟩ := hφ
  have hfn : φ = (phaseSpaceProdEquiv n).symm ∘
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow
        H hX 0 1 ∘ phaseSpaceProdEquiv n := funext hflow
  rw [hfn]
  exact (phaseSpaceProdEquiv n).symm.bijective.comp
    (((TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).bijective_timeDependentHamiltonianFlow H hX 0 1).comp
        (phaseSpaceProdEquiv n).bijective)

/-- The identity map is a compactly supported Hamiltonian diffeomorphism (`H = 0`). -/
theorem isCompactlySupportedHamDiff_id (n : ℕ) :
    IsCompactlySupportedHamDiff n (id : PhaseSpace n → PhaseSpace n) := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let H : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun _ _ ↦ 0
  have hsusp : ω₀.timeDependentHamiltonianSuspension H = fun _ ↦ (1, 0) := by
    ext ⟨t, z⟩ : 1
    rw [ω₀.timeDependentHamiltonianSuspension_apply]
    change (1, ω₀.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) z) = (1, 0)
    rw [ω₀.hamiltonianVectorField_const, Pi.zero_apply]
  have hX : LipschitzWith 0 (ω₀.timeDependentHamiltonianSuspension H) := by
    rw [hsusp]
    exact LipschitzWith.const (1, 0)
  refine ⟨H, ∅, 0, hX, contDiff_const, isCompact_empty, fun _ _ _ ↦ rfl, fun z ↦ ?_⟩
  have hy : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ phaseSpaceProdEquiv n z)
      (ω₀.hamiltonianVectorField (H t) (phaseSpaceProdEquiv n z)) t := by
    intro t
    change HasDerivAt (fun _ : ℝ ↦ phaseSpaceProdEquiv n z)
      (ω₀.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) (phaseSpaceProdEquiv n z)) t
    rw [ω₀.hamiltonianVectorField_const, Pi.zero_apply]
    exact hasDerivAt_const t _
  have hflow := ω₀.eq_timeDependentHamiltonianFlow H hX hy 0 1
  rw [← hflow, ContinuousLinearEquiv.symm_apply_apply, id_eq]

private lemma hamiltonianVectorField_eq_zero_of_not_mem_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω₀ : TauCeti.SymplecticForm V)
    {G : V → ℝ} {S : Set V} (hS : IsCompact S) (hG : ∀ z ∉ S, G z = 0)
    {z : V} (hz : z ∉ S) : ω₀.hamiltonianVectorField G z = 0 := by
  have hev : G =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hz) hG
  rw [ω₀.hamiltonianVectorField_congr_of_eventuallyEq hev, ω₀.hamiltonianVectorField_const,
    Pi.zero_apply]

private lemma timeDependentHamiltonianFlow_eq_self_of_not_mem {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω₀ : TauCeti.SymplecticForm V)
    {H : ℝ → V → ℝ} {S : Set V} {K : ℝ≥0}
    (hX : LipschitzWith K (ω₀.timeDependentHamiltonianSuspension H))
    (hS : IsCompact S) (hHS : ∀ t z, z ∉ S → H t z = 0)
    (s t : ℝ) {z : V} (hz : z ∉ S) :
    ω₀.timeDependentHamiltonianFlow H hX s t z = z := by
  have hy : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ z) (ω₀.hamiltonianVectorField (H u) z) u := by
    intro u
    rw [hamiltonianVectorField_eq_zero_of_not_mem_compact ω₀ hS (hHS u) hz]
    exact hasDerivAt_const u z
  exact (ω₀.eq_timeDependentHamiltonianFlow H hX hy s t).symm

/-- Global Lipschitz bound on `timeDependentHamiltonianSuspension H` whenever `H` is `C^∞` and
vanishes outside `[a, b] × S` for a compact spatial set `S`. -/
theorem exists_lipschitzWith_suspension_of_compact_time_space {n : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} {a b : ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H)) (hS : IsCompact S)
    (hsupp_S : ∀ t z, z ∉ S → H t z = 0)
    (hsupp_t : ∀ t z, t ∉ Icc a b → H t z = 0) :
    ∃ K : ℝ≥0, LipschitzWith K
      ((TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H) := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let F : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ ω₀.timeDependentHamiltonianSuspension H p - (1, 0)
  have hH3 : ContDiff ℝ ((1 : ℕ) + 2) (Function.uncurry H) := hH.of_le (by norm_num)
  have hSuspC2 : ContDiff ℝ ((1 : ℕ) + 1) (ω₀.timeDependentHamiltonianSuspension H) :=
    ω₀.contDiff_timeDependentHamiltonianSuspension 1 hH3
  have hFC2 : ContDiff ℝ ((1 : ℕ) + 1) F := hSuspC2.sub contDiff_const
  have hK_cpt : IsCompact (Icc a b ×ˢ S) := isCompact_Icc.prod hS
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.intro hK_cpt fun p hp ↦ ?_
    rcases p with ⟨t, z⟩
    have hzero : ω₀.hamiltonianVectorField (H t) z = 0 := by
      by_cases hz : z ∈ S
      · have ht : t ∉ Icc a b := fun hmem ↦ hp ⟨hmem, hz⟩
        have hHt : H t = fun _ ↦ (0 : ℝ) := funext fun w ↦ hsupp_t t w ht
        rw [hHt, ω₀.hamiltonianVectorField_const, Pi.zero_apply]
      · exact hamiltonianVectorField_eq_zero_of_not_mem_compact ω₀ hS (hsupp_S t) hz
    dsimp only [F]
    rw [ω₀.timeDependentHamiltonianSuspension_apply, hzero]
    exact sub_self (1, 0)
  obtain ⟨K, hKLip⟩ := hFC2.lipschitzWith_of_hasCompactSupport hF_supp (by norm_num)
  refine ⟨K, ?_⟩
  have heq : ω₀.timeDependentHamiltonianSuspension H = fun p ↦ F p + (1, 0) := by
    ext p : 1; simp [F]
  rw [heq]
  simpa using hKLip.add (LipschitzWith.const (1, 0))

/-- Every compactly supported Hamiltonian diffeomorphism has a compactly supported Hamiltonian
inverse. -/
theorem IsCompactlySupportedHamDiff.symm {n : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : IsCompactlySupportedHamDiff n φ) :
    IsCompactlySupportedHamDiff n (Equiv.ofBijective φ hφ.bijective).symm := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hbij := hφ.bijective
  obtain ⟨H, S, K, hX, hH, hS, hHS, hflow⟩ := hφ
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * (1 - t) - 1 / 2)
  have hα_smooth : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id) |>.sub
      contDiff_const)
  have ⟨hα_diff, hdα_smooth⟩ := contDiff_infty_iff_deriv.mp hα_smooth
  let H_inv : ℝ → V → ℝ := fun t z ↦ deriv α t * H (α t) z
  have hH_inv_smooth : ContDiff ℝ ∞ (Function.uncurry H_inv) := by
    have hdα : ContDiff ℝ ∞ (fun p : ℝ × V ↦ deriv α p.1) := hdα_smooth.comp contDiff_fst
    have hcomp : ContDiff ℝ ∞ (fun p : ℝ × V ↦ Function.uncurry H (α p.1, p.2)) :=
      hH.comp ((hα_smooth.comp contDiff_fst).prodMk contDiff_snd)
    exact hdα.mul hcomp
  have hsupp_t : ∀ t z, t ∉ Icc (0 : ℝ) 1 → H_inv t z = 0 := by
    intro t z ht
    have hd0 : deriv α t = 0 := by
      rcases not_and_or.mp (show ¬(0 ≤ t ∧ t ≤ 1) from ht) with ht0 | ht1
      · push Not at ht0
        have hev : α =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht0] with u hu
          exact Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.mp hu])
        rw [hev.deriv_eq, deriv_const]
      · push Not at ht1
        have hev : α =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht1] with u hu
          exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.mp hu])
        rw [hev.deriv_eq, deriv_const]
    simp [H_inv, hd0]
  have hsupp_S : ∀ t z, z ∉ S → H_inv t z = 0 := fun t z hz ↦ by simp [H_inv, hHS (α t) z hz]
  obtain ⟨K_inv, hX_inv⟩ :=
    exists_lipschitzWith_suspension_of_compact_time_space hH_inv_smooth hS hsupp_S hsupp_t
  refine ⟨H_inv, S, K_inv, hX_inv, hH_inv_smooth, hS, hsupp_S, fun z ↦ ?_⟩
  let x := phaseSpaceProdEquiv n z
  let w := ω₀.timeDependentHamiltonianFlow H hX 1 0 x
  let y : ℝ → V := fun t ↦ ω₀.timeDependentHamiltonianFlow H hX 0 (α t) w
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (ω₀.hamiltonianVectorField (H_inv t) (y t)) t := by
    intro t
    have h1 := ω₀.hasDerivAt_timeDependentHamiltonianFlow H hX 0 (α t) w
    have h2 : HasDerivAt α (deriv α t) t := (hα_diff t).hasDerivAt
    have h3 := h1.scomp t h2
    rwa [← ω₀.hamiltonianVectorField_const_mul (deriv α t) (H (α t)) (y t)] at h3
  have hy0 : y 0 = x := by
    have hα0 : α 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    dsimp [y, w]
    rw [hα0, ω₀.timeDependentHamiltonianFlow_trans H hX 1 0 1 x,
      ω₀.timeDependentHamiltonianFlow_self]
  have hy1 : y 1 = w := by
    have hα1 : α 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    dsimp [y]
    rw [hα1, ω₀.timeDependentHamiltonianFlow_self]
  have hode := ω₀.eq_timeDependentHamiltonianFlow H_inv hX_inv hy_deriv 0 1
  rw [hy0, hy1] at hode
  rw [← hode]
  apply hbij.1
  rw [Equiv.ofBijective_apply_symm_apply φ hbij, hflow, ContinuousLinearEquiv.apply_symm_apply]
  dsimp [w, x]
  rw [ω₀.timeDependentHamiltonianFlow_trans H hX 1 0 1, ω₀.timeDependentHamiltonianFlow_self,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Compactly supported Hamiltonian diffeomorphisms are closed under composition, proved by smooth
time concatenation on `(1/8, 3/8)` and `(5/8, 7/8)`. -/
theorem isCompactlySupportedHamDiff_comp {n : ℕ} {φ₂ φ₁ : PhaseSpace n → PhaseSpace n}
    (hφ₂ : IsCompactlySupportedHamDiff n φ₂) (hφ₁ : IsCompactlySupportedHamDiff n φ₁) :
    IsCompactlySupportedHamDiff n (φ₂ ∘ φ₁) := by
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  obtain ⟨H₁, S₁, K₁, hX₁, hH₁, hS₁, hHS₁, hflow₁⟩ := hφ₁
  obtain ⟨H₂, S₂, K₂, hX₂, hH₂, hS₂, hHS₂, hflow₂⟩ := hφ₂
  let α : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t - 1 / 2)
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t - 5 / 2)
  have hα_smooth : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ_smooth : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have ⟨hα_diff, hdα_smooth⟩ := contDiff_infty_iff_deriv.mp hα_smooth
  have ⟨hβ_diff, hdβ_smooth⟩ := contDiff_infty_iff_deriv.mp hβ_smooth
  let H : ℝ → V → ℝ := fun t z ↦ deriv α t * H₁ (α t) z + deriv β t * H₂ (β t) z
  have hH_smooth : ContDiff ℝ ∞ (Function.uncurry H) := by
    have hdα : ContDiff ℝ ∞ (fun p : ℝ × V ↦ deriv α p.1) := hdα_smooth.comp contDiff_fst
    have hdβ : ContDiff ℝ ∞ (fun p : ℝ × V ↦ deriv β p.1) := hdβ_smooth.comp contDiff_fst
    have hc₁ : ContDiff ℝ ∞ (fun p : ℝ × V ↦ Function.uncurry H₁ (α p.1, p.2)) :=
      hH₁.comp ((hα_smooth.comp contDiff_fst).prodMk contDiff_snd)
    have hc₂ : ContDiff ℝ ∞ (fun p : ℝ × V ↦ Function.uncurry H₂ (β p.1, p.2)) :=
      hH₂.comp ((hβ_smooth.comp contDiff_fst).prodMk contDiff_snd)
    exact (hdα.mul hc₁).add (hdβ.mul hc₂)
  let S := S₁ ∪ S₂
  have hS : IsCompact S := hS₁.union hS₂
  have hsupp_S : ∀ t z, z ∉ S → H t z = 0 := by
    intro t z hz
    have hz₁ : z ∉ S₁ := fun h ↦ hz (Or.inl h)
    have hz₂ : z ∉ S₂ := fun h ↦ hz (Or.inr h)
    simp [H, hHS₁ (α t) z hz₁, hHS₂ (β t) z hz₂]
  have hdα_zero_gt : ∀ t : ℝ, 3 / 8 < t → deriv α t = 0 := by
    intro t ht
    have hev : α =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hu])
    rw [hev.deriv_eq, deriv_const]
  have hdα_zero_lt : ∀ t : ℝ, t < 1 / 8 → deriv α t = 0 := by
    intro t ht
    have hev : α =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hu])
    rw [hev.deriv_eq, deriv_const]
  have hdβ_zero_lt : ∀ t : ℝ, t < 5 / 8 → deriv β t = 0 := by
    intro t ht
    have hev : β =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hu])
    rw [hev.deriv_eq, deriv_const]
  have hdβ_zero_gt : ∀ t : ℝ, 7 / 8 < t → deriv β t = 0 := by
    intro t ht
    have hev : β =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hu])
    rw [hev.deriv_eq, deriv_const]
  have hsupp_t : ∀ t z, t ∉ Icc (0 : ℝ) 1 → H t z = 0 := by
    intro t z ht
    rcases not_and_or.mp (show ¬(0 ≤ t ∧ t ≤ 1) from ht) with ht0 | ht1
    · push Not at ht0
      simp [H, hdα_zero_lt t (by linarith), hdβ_zero_lt t (by linarith)]
    · push Not at ht1
      simp [H, hdα_zero_gt t (by linarith), hdβ_zero_gt t (by linarith)]
  obtain ⟨K, hX⟩ := exists_lipschitzWith_suspension_of_compact_time_space hH_smooth hS hsupp_S
    hsupp_t
  refine ⟨H, S, K, hX, hH_smooth, hS, hsupp_S, fun z ↦ ?_⟩
  let x := phaseSpaceProdEquiv n z
  let y : ℝ → V := fun t ↦ ω₀.timeDependentHamiltonianFlow H₂ hX₂ 0 (β t)
      (ω₀.timeDependentHamiltonianFlow H₁ hX₁ 0 (α t) x)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (ω₀.hamiltonianVectorField (H t) (y t)) t := by
    intro t
    by_cases ht : t < 5 / 8
    · have hev_y : y =ᶠ[𝓝 t] fun u ↦ ω₀.timeDependentHamiltonianFlow H₁ hX₁ 0 (α u) x := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        have hβu : β u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hu])
        dsimp [y]
        rw [hβu, ω₀.timeDependentHamiltonianFlow_self]
      have h1 := ω₀.hasDerivAt_timeDependentHamiltonianFlow H₁ hX₁ 0 (α t) x
      have h2 : HasDerivAt α (deriv α t) t := (hα_diff t).hasDerivAt
      have h3 := (h1.scomp t h2).congr_of_eventuallyEq hev_y
      have hHt : H t = fun w ↦ deriv α t * H₁ (α t) w := by
        ext w; simp [H, hdβ_zero_lt t ht]
      have hy_eq : ω₀.timeDependentHamiltonianFlow H₁ hX₁ 0 (α t) x = y t :=
        (hev_y.eq_of_nhds).symm
      rw [hHt, ω₀.hamiltonianVectorField_const_mul, ← hy_eq]
      exact h3
    · have ht' : 3 / 8 < t := by linarith
      let x₁ := ω₀.timeDependentHamiltonianFlow H₁ hX₁ 0 1 x
      have hev_y : y =ᶠ[𝓝 t] fun u ↦ ω₀.timeDependentHamiltonianFlow H₂ hX₂ 0 (β u) x₁ := by
        filter_upwards [Ioi_mem_nhds ht'] with u hu
        have hαu : α u = 1 := Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hu])
        dsimp [y, x₁]
        rw [hαu]
      have h1 := ω₀.hasDerivAt_timeDependentHamiltonianFlow H₂ hX₂ 0 (β t) x₁
      have h2 : HasDerivAt β (deriv β t) t := (hβ_diff t).hasDerivAt
      have h3 := (h1.scomp t h2).congr_of_eventuallyEq hev_y
      have hHt : H t = fun w ↦ deriv β t * H₂ (β t) w := by
        ext w; simp [H, hdα_zero_gt t ht']
      have hy_eq : ω₀.timeDependentHamiltonianFlow H₂ hX₂ 0 (β t) x₁ = y t :=
        (hev_y.eq_of_nhds).symm
      rw [hHt, ω₀.hamiltonianVectorField_const_mul, ← hy_eq]
      exact h3
  have hy0 : y 0 = x := by
    have hα0 : α 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hβ0 : β 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    dsimp [y]
    rw [hα0, hβ0, ω₀.timeDependentHamiltonianFlow_self, ω₀.timeDependentHamiltonianFlow_self]
  have hy1 : y 1 = ω₀.timeDependentHamiltonianFlow H₂ hX₂ 0 1
      (ω₀.timeDependentHamiltonianFlow H₁ hX₁ 0 1 x) := by
    have hα1 : α 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hβ1 : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    dsimp [y]
    rw [hα1, hβ1]
  have hode := ω₀.eq_timeDependentHamiltonianFlow H hX hy_deriv 0 1
  rw [hy0, hy1] at hode
  simp only [Function.comp_apply, hflow₂, hflow₁, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (phaseSpaceProdEquiv n).symm hode

/-- Every compactly supported Hamiltonian diffeomorphism has compact support (agrees with `id`
outside a compact subset of `PhaseSpace n`). -/
theorem IsCompactlySupportedHamDiff.exists_isCompact_eq_id_outside {n : ℕ}
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    ∃ K : Set (PhaseSpace n), IsCompact K ∧ ∀ z ∉ K, φ z = z := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  obtain ⟨H, S, L, hX, _, hS, hHS, hflow⟩ := hφ
  refine ⟨(phaseSpaceProdEquiv n).symm '' S, hS.image (phaseSpaceProdEquiv n).symm.continuous,
    fun z hz ↦ ?_⟩
  have hzS : phaseSpaceProdEquiv n z ∉ S := fun hmem ↦
    hz ⟨phaseSpaceProdEquiv n z, hmem, (phaseSpaceProdEquiv n).symm_apply_apply z⟩
  rw [hflow z, timeDependentHamiltonianFlow_eq_self_of_not_mem ω₀ hX hS hHS 0 1 hzS,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Every compactly supported Hamiltonian diffeomorphism is differentiable with Jacobian
determinant identically `1` on `PhaseSpace n`. -/
private lemma differentiable_and_det_fderiv_eq_one_of_hamDiff {n : ℕ}
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    Differentiable ℝ φ ∧ ∀ z : PhaseSpace n, (fderiv ℝ φ z).det = 1 := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  obtain ⟨H, _, K, hX, hH, _, _, hflow⟩ := hφ
  have hH2 : ContDiff ℝ 2 (Function.uncurry H) := hH.of_le (by norm_num)
  let ψ := ω₀.timeDependentHamiltonianFlow H hX 0 1
  let ψ_inv := ω₀.timeDependentHamiltonianFlow H hX 1 0
  have hψ_diff : Differentiable ℝ ψ := ω₀.differentiable_timeDependentHamiltonianFlow hX hH2 0 1
  have hψ_inv_diff : Differentiable ℝ ψ_inv :=
    ω₀.differentiable_timeDependentHamiltonianFlow hX hH2 1 0
  have hφ_eq : φ = (phaseSpaceProdEquiv n).symm ∘ ψ ∘ phaseSpaceProdEquiv n := funext hflow
  have hφ_diff : Differentiable ℝ φ := by
    rw [hφ_eq]
    exact (phaseSpaceProdEquiv n).symm.differentiable.comp
      (hψ_diff.comp (phaseSpaceProdEquiv n).differentiable)
  refine ⟨hφ_diff, fun z ↦ ?_⟩
  let x := phaseSpaceProdEquiv n z
  have hcomp_id : ψ_inv ∘ ψ = id := funext fun w ↦ by
    dsimp [ψ_inv, ψ]
    rw [ω₀.timeDependentHamiltonianFlow_trans H hX 0 1 0 w, ω₀.timeDependentHamiltonianFlow_self]
  have hcomp_id' : ψ ∘ ψ_inv = id := funext fun w ↦ by
    dsimp [ψ_inv, ψ]
    rw [ω₀.timeDependentHamiltonianFlow_trans H hX 1 0 1 w, ω₀.timeDependentHamiltonianFlow_self]
  let dψ := fderiv ℝ ψ x
  let dψ_inv := fderiv ℝ ψ_inv (ψ x)
  have hd_left : dψ_inv.comp dψ = ContinuousLinearMap.id ℝ _ := by
    have h := ((hψ_inv_diff (ψ x)).hasFDerivAt.comp x (hψ_diff x).hasFDerivAt).fderiv
    rw [hcomp_id, fderiv_id] at h
    exact h.symm
  have hd_right : dψ.comp dψ_inv = ContinuousLinearMap.id ℝ _ := by
    have h := ((hψ_diff (ψ_inv (ψ x))).hasFDerivAt.comp (ψ x)
      (hψ_inv_diff (ψ x)).hasFDerivAt).fderiv
    have hx' : ψ_inv (ψ x) = x := congrFun hcomp_id x
    rw [hx', hcomp_id', fderiv_id] at h
    exact h.symm
  let e_dψ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toLinearMap := dψ.toLinearMap
      invFun := dψ_inv
      left_inv := fun v ↦ congrArg (fun L : _ →L[ℝ] _ ↦ L v) hd_left
      right_inv := fun v ↦ congrArg (fun L : _ →L[ℝ] _ ↦ L v) hd_right }
  have hsymp : ω₀.IsSymplectomorphism ω₀ e_dψ := by
    rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
    intro u v
    exact ω₀.apply_fderiv_timeDependentHamiltonianFlow hX hH2 0 1 x u v
  have hdet_dψ : LinearMap.det dψ.toLinearMap = 1 := hsymp.det_eq_one
  have hfderiv_φ : fderiv ℝ φ z =
      (phaseSpaceProdEquiv n).symm.toContinuousLinearMap.comp
        (dψ.comp (phaseSpaceProdEquiv n).toContinuousLinearMap) := by
    have h1 : HasFDerivAt ψ dψ x := (hψ_diff x).hasFDerivAt
    have h2 : HasFDerivAt (ψ ∘ phaseSpaceProdEquiv n)
        (dψ.comp (phaseSpaceProdEquiv n).toContinuousLinearMap) z :=
      h1.comp z (phaseSpaceProdEquiv n).hasFDerivAt
    have h3 := (phaseSpaceProdEquiv n).symm.hasFDerivAt.comp z h2
    rw [← hφ_eq] at h3
    exact h3.fderiv
  rw [hfderiv_φ]
  let e_lin := (phaseSpaceProdEquiv n).symm.toLinearEquiv
  have hconj :
      ((phaseSpaceProdEquiv n).symm.toContinuousLinearMap.comp
        (dψ.comp (phaseSpaceProdEquiv n).toContinuousLinearMap)).toLinearMap =
      (e_lin : _ →ₗ[ℝ] _) ∘ₗ dψ.toLinearMap ∘ₗ (e_lin.symm : _ →ₗ[ℝ] _) := rfl
  change LinearMap.det ((phaseSpaceProdEquiv n).symm.toContinuousLinearMap.comp
    (dψ.comp (phaseSpaceProdEquiv n).toContinuousLinearMap)).toLinearMap = 1
  rw [hconj, LinearMap.det_conj dψ.toLinearMap e_lin, hdet_dψ]

/-- Continuity of every compactly supported Hamiltonian diffeomorphism. -/
theorem IsCompactlySupportedHamDiff.continuous {n : ℕ} {φ : PhaseSpace n → PhaseSpace n}
    (hφ : IsCompactlySupportedHamDiff n φ) : Continuous φ :=
  (differentiable_and_det_fderiv_eq_one_of_hamDiff hφ).1.continuous

/-- Liouville's theorem for compactly supported Hamiltonian diffeomorphisms: every
`IsCompactlySupportedHamDiff n φ` preserves Lebesgue volume on `PhaseSpace n`. -/
theorem measurePreserving_of_isCompactlySupportedHamDiff {n : ℕ}
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    MeasurePreserving φ (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)) := by
  have ⟨hφ_diff, _⟩ := differentiable_and_det_fderiv_eq_one_of_hamDiff hφ
  let φ_inv := (Equiv.ofBijective φ hφ.bijective).symm
  have hφ_inv : IsCompactlySupportedHamDiff n φ_inv := hφ.symm
  have ⟨hφ_inv_diff, hdet_inv⟩ := differentiable_and_det_fderiv_eq_one_of_hamDiff hφ_inv
  refine ⟨hφ_diff.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hφ_diff.continuous.measurable hs]
  have hpre : φ ⁻¹' s = φ_inv '' s := by
    ext z
    simp only [mem_preimage, mem_image, φ_inv]
    exact ⟨fun hz ↦ ⟨φ z, hz, Equiv.ofBijective_symm_apply_apply φ hφ.bijective z⟩,
      fun ⟨w, hw, hwz⟩ ↦ by
        rw [← hwz, Equiv.ofBijective_apply_symm_apply φ hφ.bijective w]; exact hw⟩
  rw [hpre]
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (μ := (volume : Measure (PhaseSpace n))) hs
    (fun x _ ↦ (hφ_inv_diff x).hasFDerivAt.hasFDerivWithinAt)
    (Equiv.ofBijective φ hφ.bijective).symm.injective.injOn
  rw [← hjac]
  simp [hdet_inv]

/-- Bundled volume-preserving measurable equivalence induced by a compactly supported Hamiltonian
diffeomorphism `φ`. -/
noncomputable def IsCompactlySupportedHamDiff.toMeasurePreservingEquiv {n : ℕ}
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    MeasurePreservingEquiv n :=
  ⟨{ toEquiv := Equiv.ofBijective φ hφ.bijective
     measurable_toFun := hφ.continuous.measurable
     measurable_invFun := hφ.symm.continuous.measurable },
   measurePreserving_of_isCompactlySupportedHamDiff hφ⟩

@[simp]
lemma IsCompactlySupportedHamDiff.toMeasurePreservingEquiv_symm_apply {n : ℕ}
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) (z : PhaseSpace n) :
    hφ.toMeasurePreservingEquiv.1.symm z = (Equiv.ofBijective φ hφ.bijective).symm z := by rfl

/-- Nonlinear Hamiltonian (Gromov) energy `inf_{φ ∈ Ham_c} E[f₀ ∘ φ⁻¹]` over compactly supported
Hamiltonian diffeomorphisms of `PhaseSpace n`. -/
noncomputable def hamGromovEnergy {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  ⨅ φ : { φ : PhaseSpace n → PhaseSpace n // IsCompactlySupportedHamDiff n φ },
    distributionEnergy ℰ (fun z ↦ f₀ ((Equiv.ofBijective φ.1 φ.2.bijective).symm z))

lemma hamGromovEnergy_def {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) :
    hamGromovEnergy ℰ f₀ =
      ⨅ φ : { φ : PhaseSpace n → PhaseSpace n // IsCompactlySupportedHamDiff n φ },
        distributionEnergy ℰ (fun z ↦ f₀ ((Equiv.ofBijective φ.1 φ.2.bijective).symm z)) := by rfl

/-- Integrability of `z ↦ ℰ z * f₀ (φ⁻¹ z)` for any compactly supported Hamiltonian
diffeomorphism `φ` when `ℰ` and `f₀` are continuous and `ℰ * f₀` is integrable. -/
theorem IsCompactlySupportedHamDiff.integrable_mul_comp_symm {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hℰ_cont : Continuous ℰ) (hf_cont : Continuous f₀)
    (hℰf_int : Integrable (fun z ↦ ℰ z * f₀ z))
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    Integrable (fun z ↦ ℰ z * f₀ ((Equiv.ofBijective φ hφ.bijective).symm z)) := by
  let ψ := (Equiv.ofBijective φ hφ.bijective).symm
  have hψ : IsCompactlySupportedHamDiff n ψ := hφ.symm
  obtain ⟨K, hK_cpt, hK_id⟩ := hψ.exists_isCompact_eq_id_outside
  let d : PhaseSpace n → ℝ := fun z ↦ ℰ z * f₀ (ψ z) - ℰ z * f₀ z
  have hd_cont : Continuous d :=
    (hℰ_cont.mul (hf_cont.comp hψ.continuous)).sub (hℰ_cont.mul hf_cont)
  have hd_supp : HasCompactSupport d :=
    HasCompactSupport.intro hK_cpt fun z hz ↦ by simp [d, hK_id z hz]
  have hd_int : Integrable d := hd_cont.integrable_of_hasCompactSupport hd_supp
  have heq : (fun z ↦ ℰ z * f₀ (ψ z)) = fun z ↦ d z + ℰ z * f₀ z := by ext z; simp [d]
  rw [heq]
  exact hd_int.add hℰf_int

/-- Upper-bound introduction rule for `hamGromovEnergy`. -/
theorem hamGromovEnergy_le {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hℰ_cont : Continuous ℰ) (hbdd : BddBelow (Set.range ℰ))
    (hf_cont : Continuous f₀) (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf_int : Integrable f₀)
    (hℰf_int : Integrable (fun z ↦ ℰ z * f₀ z))
    {φ : PhaseSpace n → PhaseSpace n} (hφ : IsCompactlySupportedHamDiff n φ) :
    hamGromovEnergy ℰ f₀ ≤
      distributionEnergy ℰ (fun z ↦ f₀ ((Equiv.ofBijective φ hφ.bijective).symm z)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hb : BddBelow (Set.range
      fun ψ : { ψ : PhaseSpace n → PhaseSpace n // IsCompactlySupportedHamDiff n ψ } ↦
        distributionEnergy ℰ (fun z ↦ f₀ ((Equiv.ofBijective ψ.1 ψ.2.bijective).symm z))) := by
    refine ⟨gardnerEnergy ℰ f₀, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    have hint := ψ.2.integrable_mul_comp_symm hℰ_cont hf_cont hℰf_int
    simpa using gardnerEnergy_le ⟨m, hm⟩ hf_nonneg hf_int ψ.2.toMeasurePreservingEquiv hint
  rw [hamGromovEnergy_def]
  exact ciInf_le hb ⟨φ, hφ⟩

/-- Since every compactly supported Hamiltonian diffeomorphism is volume-preserving, the nonlinear
Gardner energy never exceeds `hamGromovEnergy`. -/
theorem gardnerEnergy_le_hamGromovEnergy {n : ℕ} {ℰ f₀ : PhaseSpace n → ℝ}
    (hℰ_cont : Continuous ℰ) (hbdd : BddBelow (Set.range ℰ))
    (hf_cont : Continuous f₀) (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf_int : Integrable f₀)
    (hℰf_int : Integrable (fun z ↦ ℰ z * f₀ z)) :
    gardnerEnergy ℰ f₀ ≤ hamGromovEnergy ℰ f₀ := by
  have : Nonempty { φ : PhaseSpace n → PhaseSpace n // IsCompactlySupportedHamDiff n φ } :=
    ⟨⟨id, isCompactlySupportedHamDiff_id n⟩⟩
  rw [hamGromovEnergy_def]
  refine le_ciInf fun φ ↦ ?_
  have hint := φ.2.integrable_mul_comp_symm hℰ_cont hf_cont hℰf_int
  simpa using gardnerEnergy_le hbdd hf_nonneg hf_int φ.2.toMeasurePreservingEquiv hint

/-! ### 3. Dyadic Lattice Partition, Discrete Restacking Energy, and Source Discrepancies -/

/-- Dyadic grid step size `h = 2^{-k}`. -/
noncomputable def dyadicStep (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

lemma dyadicStep_def (k : ℕ) : dyadicStep k = (2 : ℝ)⁻¹ ^ k := by rfl

@[simp]
lemma dyadicStep_zero : dyadicStep 0 = 1 := by simp [dyadicStep]

theorem dyadicStep_pos (k : ℕ) : 0 < dyadicStep k := by rw [dyadicStep_def]; positivity

theorem dyadicStep_nonneg (k : ℕ) : 0 ≤ dyadicStep k := (dyadicStep_pos k).le

theorem tendsto_dyadicStep_atTop : Tendsto dyadicStep atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Dyadic lattice vertex `h m ∈ (h ℤ)^{2n}` on `PhaseSpace n`. -/
noncomputable def dyadicVertex {n : ℕ} (k : ℕ) (m : Fin n ⊕ Fin n → ℤ) : PhaseSpace n :=
  fun i ↦ dyadicStep k * (m i : ℝ)

@[simp]
lemma dyadicVertex_apply {n : ℕ} (k : ℕ) (m : Fin n ⊕ Fin n → ℤ) (i : Fin n ⊕ Fin n) :
    dyadicVertex k m i = dyadicStep k * (m i : ℝ) := by rfl

/-- Half-open dyadic phase-space cell `S^h_m = ∏_i [h m_i, h (m_i + 1))`. -/
noncomputable def dyadicCell (n k : ℕ) (m : Fin n ⊕ Fin n → ℤ) : Set (PhaseSpace n) :=
  Set.pi Set.univ fun i ↦ Ico (dyadicStep k * (m i : ℝ)) (dyadicStep k * ((m i : ℝ) + 1))

@[simp]
lemma mem_dyadicCell_iff {n k : ℕ} {m : Fin n ⊕ Fin n → ℤ} {z : PhaseSpace n} :
    z ∈ dyadicCell n k m ↔
      ∀ i, dyadicStep k * (m i : ℝ) ≤ z i ∧ z i < dyadicStep k * ((m i : ℝ) + 1) := by
  simp only [dyadicCell, mem_univ_pi, mem_Ico]

theorem measurableSet_dyadicCell (n k : ℕ) (m : Fin n ⊕ Fin n → ℤ) :
    MeasurableSet (dyadicCell n k m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Unique dyadic cell index `i ↦ ⌊z_i / h⌋` containing `z : PhaseSpace n`. -/
noncomputable def dyadicCellIndex {n : ℕ} (k : ℕ) (z : PhaseSpace n) : Fin n ⊕ Fin n → ℤ :=
  fun i ↦ ⌊z i / dyadicStep k⌋

@[simp]
lemma dyadicCellIndex_apply {n : ℕ} (k : ℕ) (z : PhaseSpace n) (i : Fin n ⊕ Fin n) :
    dyadicCellIndex k z i = ⌊z i / dyadicStep k⌋ := by rfl

theorem mem_dyadicCell_iff_eq_dyadicCellIndex {n k : ℕ} {m : Fin n ⊕ Fin n → ℤ}
    {z : PhaseSpace n} :
    z ∈ dyadicCell n k m ↔ dyadicCellIndex k z = m := by
  have hh := dyadicStep_pos k
  rw [mem_dyadicCell_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [dyadicCellIndex_apply, Int.floor_eq_iff, le_div_iff₀' hh, div_lt_iff₀' hh]

theorem pairwiseDisjoint_dyadicCell (n k : ℕ) :
    Pairwise fun m₁ m₂ : Fin n ⊕ Fin n → ℤ ↦ Disjoint (dyadicCell n k m₁) (dyadicCell n k m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  exact fun _ hz₁ hz₂ ↦ hne ((mem_dyadicCell_iff_eq_dyadicCellIndex.mp hz₁).symm.trans
    (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hz₂))

theorem iUnion_dyadicCell (n k : ℕ) :
    (⋃ m : Fin n ⊕ Fin n → ℤ, dyadicCell n k m) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦
    mem_iUnion.mpr ⟨dyadicCellIndex k z, mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl⟩

/-- Lebesgue volume of every dyadic cell `S^h_m` equals `h ^ (2 * n)`. -/
theorem volume_dyadicCell (n k : ℕ) (m : Fin n ⊕ Fin n → ℤ) :
    volume (dyadicCell n k m) = ENNReal.ofReal (dyadicStep k ^ (2 * n)) := by
  change (Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) (dyadicCell n k m) = _
  rw [dyadicCell, Measure.pi_pi]
  have hcoord : ∀ i : Fin n ⊕ Fin n,
      volume (Ico (dyadicStep k * (m i : ℝ)) (dyadicStep k * ((m i : ℝ) + 1))) =
        ENNReal.ofReal (dyadicStep k) := fun i ↦ by rw [Real.volume_Ico]; congr 1; ring
  simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    ← two_mul, ENNReal.ofReal_pow (dyadicStep_nonneg k)]

/-- Closed `δ`-trimmed dyadic cube `S̃_m = ∏_i [h m_i + δ, h (m_i + 1) - δ]`. -/
noncomputable def trimmedDyadicCell (n k : ℕ) (δ : ℝ) (m : Fin n ⊕ Fin n → ℤ) :
    Set (PhaseSpace n) :=
  Set.pi Set.univ fun i ↦ Icc (dyadicStep k * (m i : ℝ) + δ) (dyadicStep k * ((m i : ℝ) + 1) - δ)

@[simp]
lemma mem_trimmedDyadicCell_iff {n k : ℕ} {δ : ℝ} {m : Fin n ⊕ Fin n → ℤ} {z : PhaseSpace n} :
    z ∈ trimmedDyadicCell n k δ m ↔
      ∀ i, dyadicStep k * (m i : ℝ) + δ ≤ z i ∧ z i ≤ dyadicStep k * ((m i : ℝ) + 1) - δ := by
  simp only [trimmedDyadicCell, mem_univ_pi, mem_Icc]

theorem isCompact_trimmedDyadicCell (n k : ℕ) (δ : ℝ) (m : Fin n ⊕ Fin n → ℤ) :
    IsCompact (trimmedDyadicCell n k δ m) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem measurableSet_trimmedDyadicCell (n k : ℕ) (δ : ℝ) (m : Fin n ⊕ Fin n → ℤ) :
    MeasurableSet (trimmedDyadicCell n k δ m) :=
  (isCompact_trimmedDyadicCell n k δ m).isClosed.measurableSet

theorem trimmedDyadicCell_subset_dyadicCell {n k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (m : Fin n ⊕ Fin n → ℤ) :
    trimmedDyadicCell n k δ m ⊆ dyadicCell n k m := fun _ hz ↦
  mem_dyadicCell_iff.mpr fun i ↦
    ⟨by linarith [(mem_trimmedDyadicCell_iff.mp hz i).1],
     by linarith [(mem_trimmedDyadicCell_iff.mp hz i).2]⟩

theorem pairwiseDisjoint_trimmedDyadicCell {n k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Pairwise fun m₁ m₂ : Fin n ⊕ Fin n → ℤ ↦
      Disjoint (trimmedDyadicCell n k δ m₁) (trimmedDyadicCell n k δ m₂) :=
  fun _ _ hne ↦ (pairwiseDisjoint_dyadicCell n k hne).mono
    (trimmedDyadicCell_subset_dyadicCell hδ _) (trimmedDyadicCell_subset_dyadicCell hδ _)

/-- Lebesgue volume of a `δ`-trimmed dyadic cube equals `(h - 2 δ) ^ (2 * n)` when `2 δ ≤ h`. -/
theorem volume_trimmedDyadicCell {n k : ℕ} {δ : ℝ} (h2δ : 2 * δ ≤ dyadicStep k)
    (m : Fin n ⊕ Fin n → ℤ) :
    volume (trimmedDyadicCell n k δ m) = ENNReal.ofReal ((dyadicStep k - 2 * δ) ^ (2 * n)) := by
  change (Measure.pi fun _ : Fin n ⊕ Fin n ↦ (volume : Measure ℝ)) (trimmedDyadicCell n k δ m) = _
  rw [trimmedDyadicCell, Measure.pi_pi]
  have hcoord : ∀ i : Fin n ⊕ Fin n,
      volume (Icc (dyadicStep k * (m i : ℝ) + δ) (dyadicStep k * ((m i : ℝ) + 1) - δ)) =
        ENNReal.ofReal (dyadicStep k - 2 * δ) := fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
  simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    ← two_mul, ENNReal.ofReal_pow (by linarith : 0 ≤ dyadicStep k - 2 * δ)]

/-- Finite dyadic lattice grid `[-R · 2^k, R · 2^k)^{2n} ∩ ℤ^{2n}` whose cells partition
`[-R, R)^{2n}`. -/
def dyadicCubeGrid (n k R : ℕ) : Finset (Fin n ⊕ Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (-(R * 2 ^ k : ℤ)) (R * 2 ^ k : ℤ)

@[simp]
lemma mem_dyadicCubeGrid_iff {n k R : ℕ} {m : Fin n ⊕ Fin n → ℤ} :
    m ∈ dyadicCubeGrid n k R ↔ ∀ i, -(R * 2 ^ k : ℤ) ≤ m i ∧ m i < (R * 2 ^ k : ℤ) := by
  simp only [dyadicCubeGrid, Fintype.mem_piFinset, Finset.mem_Ico]

theorem card_dyadicCubeGrid (n k R : ℕ) :
    (dyadicCubeGrid n k R).card = (2 * R * 2 ^ k) ^ (2 * n) := by
  simp only [dyadicCubeGrid, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul]
  have h1 : (R * 2 ^ k : ℤ) - -(R * 2 ^ k : ℤ) = ((2 * R * 2 ^ k : ℕ) : ℤ) := by push_cast; ring
  rw [h1, Int.toNat_natCast]

/-- The cells indexed by `dyadicCubeGrid n k R` partition the half-open cube `[-R, R)^{2n}`. -/
theorem biUnion_dyadicCubeGrid_eq_pi_Ico (n k R : ℕ) :
    (⋃ m ∈ dyadicCubeGrid n k R, dyadicCell n k m) =
      Set.pi Set.univ fun _ : Fin n ⊕ Fin n ↦ Ico (-(R : ℝ)) (R : ℝ) := by
  have hstep_mul : dyadicStep k * ((2 : ℝ) ^ k) = 1 := by
    rw [dyadicStep_def, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hR_eq : dyadicStep k * ((R * 2 ^ k : ℤ) : ℝ) = (R : ℝ) := by
    push_cast
    calc dyadicStep k * ((R : ℝ) * (2 : ℝ) ^ k)
        = (R : ℝ) * (dyadicStep k * (2 : ℝ) ^ k) := by ring
      _ = (R : ℝ) := by rw [hstep_mul, mul_one]
  ext z
  simp only [mem_iUnion, mem_dyadicCubeGrid_iff, mem_dyadicCell_iff, mem_univ_pi, mem_Ico]
  constructor
  · rintro ⟨m, hm, hz⟩ i
    obtain ⟨hm_lo, hm_hi⟩ := hm i
    obtain ⟨hz_lo, hz_hi⟩ := hz i
    have hm_hi' : (m i : ℝ) + 1 ≤ ((R * 2 ^ k : ℤ) : ℝ) := by exact_mod_cast hm_hi
    have hm_lo' : (-((R * 2 ^ k : ℤ) : ℝ)) ≤ (m i : ℝ) := by exact_mod_cast hm_lo
    have h1 : -(R : ℝ) ≤ dyadicStep k * (m i : ℝ) := by
      calc -(R : ℝ) = dyadicStep k * (-((R * 2 ^ k : ℤ) : ℝ)) := by linarith [hR_eq]
        _ ≤ dyadicStep k * (m i : ℝ) := mul_le_mul_of_nonneg_left hm_lo' (dyadicStep_nonneg k)
    have h2 : dyadicStep k * ((m i : ℝ) + 1) ≤ (R : ℝ) := by
      calc dyadicStep k * ((m i : ℝ) + 1) ≤ dyadicStep k * ((R * 2 ^ k : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_left hm_hi' (dyadicStep_nonneg k)
        _ = (R : ℝ) := hR_eq
    exact ⟨h1.trans hz_lo, hz_hi.trans_le h2⟩
  · intro hz
    have hidx : z ∈ dyadicCell n k (dyadicCellIndex k z) :=
      mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl
    refine ⟨dyadicCellIndex k z, fun i ↦ ?_, mem_dyadicCell_iff.mp hidx⟩
    have hcell := (mem_dyadicCell_iff.mp hidx) i
    obtain ⟨hz_lo, hz_hi⟩ := hz i
    refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hge ↦ ?_⟩
    · push Not at hlt
      have hle : ((dyadicCellIndex k z i : ℝ) + 1) ≤ -((R * 2 ^ k : ℤ) : ℝ) := by
        exact_mod_cast hlt
      linarith [mul_le_mul_of_nonneg_left hle (dyadicStep_nonneg k), hcell.2, hR_eq]
    · push Not at hge
      have hle : ((R * 2 ^ k : ℤ) : ℝ) ≤ (dyadicCellIndex k z i : ℝ) := by exact_mod_cast hge
      linarith [mul_le_mul_of_nonneg_left hle (dyadicStep_nonneg k), hcell.1, hR_eq]

/-- Piecewise-constant dyadic approximation `f₀^{(k)} = ∑_{m ∈ ℤ^{2n}} f₀(h m) χ_{S^h_m}`
(`2nd_draft.tex`, line 309). -/
noncomputable def dyadicApproxDist {n : ℕ} (k : ℕ) (f₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    ℝ :=
  ∑' m : Fin n ⊕ Fin n → ℤ, (dyadicCell n k m).indicator (fun _ ↦ f₀ (dyadicVertex k m)) z

@[simp]
theorem dyadicApproxDist_apply {n : ℕ} (k : ℕ) (f₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    dyadicApproxDist k f₀ z = f₀ (dyadicVertex k (dyadicCellIndex k z)) := by
  rw [dyadicApproxDist, tsum_eq_single (dyadicCellIndex k z)]
  · exact indicator_of_mem (mem_dyadicCell_iff_eq_dyadicCellIndex.mpr rfl) _
  · intro m hm
    exact indicator_of_notMem (fun hz ↦ hm (mem_dyadicCell_iff_eq_dyadicCellIndex.mp hz).symm) _

theorem dyadicApproxDist_eq_on_cell {n : ℕ} (k : ℕ) (f₀ : PhaseSpace n → ℝ)
    {m : Fin n ⊕ Fin n → ℤ} {z : PhaseSpace n} (hz : z ∈ dyadicCell n k m) :
    dyadicApproxDist k f₀ z = f₀ (dyadicVertex k m) := by
  rw [dyadicApproxDist_apply, mem_dyadicCell_iff_eq_dyadicCellIndex.mp hz]

/-- Unscaled sorted discrete restacking sum `∑_{i} f₀(λ_{i,f}) ℰ(λ_{i,ℰ})` over a finite lattice
region `Λ` (sorting `f₀` nonincreasingly via `Tuple.sortDesc` and `ℰ` nondecreasingly via
`Tuple.sort`). -/
noncomputable def unscaledDyadicDiscreteEnergy {n : ℕ} (k : ℕ)
    (Λ : Finset (Fin n ⊕ Fin n → ℤ)) (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  let e := Λ.equivFin.symm
  let fv : Fin Λ.card → ℝ := fun i ↦ f₀ (dyadicVertex k (e i).1)
  let Ev : Fin Λ.card → ℝ := fun i ↦ ℰ (dyadicVertex k (e i).1)
  ∑ i : Fin Λ.card, fv (Tuple.sortDesc fv i) * Ev (Tuple.sort Ev i)

/-- Sorted discrete Gardner restacking energy `E^{(k)} = h^{2n} ∑_{i} f₀(λ_{i,f}) ℰ(λ_{i,ℰ})`
including the cell-volume factor `h^{2n}` (`2nd_draft.tex`, line 309, repaired). -/
noncomputable def dyadicDiscreteEnergy {n : ℕ} (k : ℕ)
    (Λ : Finset (Fin n ⊕ Fin n → ℤ)) (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  dyadicStep k ^ (2 * n) * unscaledDyadicDiscreteEnergy k Λ ℰ f₀

lemma dyadicDiscreteEnergy_def {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (ℰ f₀ : PhaseSpace n → ℝ) :
    dyadicDiscreteEnergy k Λ ℰ f₀ =
      dyadicStep k ^ (2 * n) * unscaledDyadicDiscreteEnergy k Λ ℰ f₀ := by rfl

/-- By the Hardy–Littlewood–Pólya rearrangement inequality
(`Antivary.sum_mul_le_sum_mul_comp_perm`), `unscaledDyadicDiscreteEnergy` is achieved by an
explicit permutation of `Λ` and lower-bounds every permutation of `Λ`. -/
theorem exists_perm_eq_and_le_unscaledDyadicDiscreteEnergy {n : ℕ} (k : ℕ)
    (Λ : Finset (Fin n ⊕ Fin n → ℤ)) (ℰ f₀ : PhaseSpace n → ℝ) :
    (∃ σ_opt : Equiv.Perm Λ,
      (∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ_opt m).1)) =
        unscaledDyadicDiscreteEnergy k Λ ℰ f₀) ∧
    ∀ σ : Equiv.Perm Λ,
      unscaledDyadicDiscreteEnergy k Λ ℰ f₀ ≤
        ∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1) := by
  let e := Λ.equivFin.symm
  let fv : Fin Λ.card → ℝ := fun i ↦ f₀ (dyadicVertex k (e i).1)
  let Ev : Fin Λ.card → ℝ := fun i ↦ ℰ (dyadicVertex k (e i).1)
  let πf : Equiv.Perm (Fin Λ.card) := Tuple.sortDesc fv
  let πE : Equiv.Perm (Fin Λ.card) := Tuple.sort Ev
  have hanti : Antivary (fv ∘ πf) (Ev ∘ πE) :=
    (Tuple.antitone_sortDesc fv).antivary (Tuple.monotone_sort Ev)
  constructor
  · refine ⟨e.symm.trans ((πf.symm.trans πE).trans e), ?_⟩
    dsimp only [unscaledDyadicDiscreteEnergy]
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp πf]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [fv, Ev, πf, πE, e]
  · intro σ
    let τ : Equiv.Perm (Fin Λ.card) := πE.symm * (e.trans (σ.trans e.symm)) * πf
    have hsum : (∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)) =
        ∑ i : Fin Λ.card, (fv ∘ πf) i * (Ev ∘ πE) (τ i) := by
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp πf]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [fv, Ev, τ, πf, πE, Equiv.Perm.mul_apply]
    rw [hsum]; exact hanti.sum_mul_le_sum_mul_comp_perm

/-- Variational characterization of `dyadicDiscreteEnergy` as the minimum over all cell
permutations `σ : Equiv.Perm Λ`. -/
theorem dyadicDiscreteEnergy_eq_iInf {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (ℰ f₀ : PhaseSpace n → ℝ) :
    dyadicDiscreteEnergy k Λ ℰ f₀ = ⨅ σ : Equiv.Perm Λ,
      dyadicStep k ^ (2 * n) * ∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1) := by
  have hpow0 : 0 ≤ dyadicStep k ^ (2 * n) := pow_nonneg (dyadicStep_nonneg k) _
  obtain ⟨⟨σ_opt, hopt⟩, hle⟩ := exists_perm_eq_and_le_unscaledDyadicDiscreteEnergy k Λ ℰ f₀
  have hbdd : BddBelow (Set.range fun σ : Equiv.Perm Λ ↦
      dyadicStep k ^ (2 * n) * ∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)) :=
    ⟨dyadicDiscreteEnergy k Λ ℰ f₀, by
      rintro _ ⟨σ, rfl⟩; exact mul_le_mul_of_nonneg_left (hle σ) hpow0⟩
  exact le_antisymm (le_ciInf fun σ ↦ mul_le_mul_of_nonneg_left (hle σ) hpow0)
    ((ciInf_le hbdd σ_opt).trans (by rw [hopt, dyadicDiscreteEnergy_def]))

/-- Explicit optimal cell permutation achieving `dyadicDiscreteEnergy k Λ ℰ f₀`. -/
theorem exists_perm_eq_dyadicDiscreteEnergy {n : ℕ} (k : ℕ) (Λ : Finset (Fin n ⊕ Fin n → ℤ))
    (ℰ f₀ : PhaseSpace n → ℝ) :
    ∃ σ : Equiv.Perm Λ, dyadicStep k ^ (2 * n) *
      (∑ m : Λ, f₀ (dyadicVertex k m.1) * ℰ (dyadicVertex k (σ m).1)) =
      dyadicDiscreteEnergy k Λ ℰ f₀ := by
  obtain ⟨⟨σ, hσ⟩, _⟩ := exists_perm_eq_and_le_unscaledDyadicDiscreteEnergy k Λ ℰ f₀
  exact ⟨σ, by rw [hσ, dyadicDiscreteEnergy_def]⟩

/-- Continuous compactly supported nonnegative 2D tent distribution on `PhaseSpace 1` used as a
counterexample for the omitted `h^{2n}` cell-volume factor on line 309 of `2nd_draft.tex`. -/
def tentDist1D (z : PhaseSpace 1) : ℝ :=
  max 0 (1 - |z (Sum.inl 0)|) * max 0 (1 - |z (Sum.inr 0)|)

/-- Coercive positive-definite quadratic potential `1 + q² + p²` on `PhaseSpace 1`. -/
def unitQuadPotential1D (z : PhaseSpace 1) : ℝ :=
  1 + z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2

/-- Source-erratum counterexample (`2nd_draft.tex`, line 309): `tentDist1D` is continuous,
nonnegative, and compactly supported, and `unitQuadPotential1D` is continuous and bounded below by
`1`, yet `unscaledDyadicDiscreteEnergy` (omitting `h^{2n}`) diverges to `+∞` as `k → ∞`. -/
theorem tendsto_unscaledDyadicDiscreteEnergy_atTop :
    Continuous tentDist1D ∧ HasCompactSupport tentDist1D ∧ (∀ z, 0 ≤ tentDist1D z) ∧
    Continuous unitQuadPotential1D ∧ (∀ z, 1 ≤ unitQuadPotential1D z) ∧
    Tendsto (fun k : ℕ ↦ unscaledDyadicDiscreteEnergy (k + 1) (dyadicCubeGrid 1 (k + 1) 1)
      unitQuadPotential1D tentDist1D) atTop atTop := by
  have hcont_f : Continuous tentDist1D := by unfold tentDist1D; fun_prop
  have hsupp_f : HasCompactSupport tentDist1D := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin 1 ⊕ Fin 1 ↦
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun z hz ↦ ?_
    rw [mem_univ_pi] at hz; push Not at hz; obtain ⟨i, hi⟩ := hz
    have habs : 1 < |z i| := by
      rw [mem_Icc] at hi; push Not at hi; rw [lt_abs]
      exact if hlo : -1 ≤ z i then Or.inl (hi hlo) else Or.inr (by linarith)
    rcases i with j | j <;> rw [Subsingleton.elim j 0] at habs
    · rw [tentDist1D, max_eq_left (by linarith : 1 - |z (Sum.inl 0)| ≤ 0), zero_mul]
    · rw [tentDist1D, max_eq_left (by linarith : 1 - |z (Sum.inr 0)| ≤ 0), mul_zero]
  have hnonneg_f : ∀ z, 0 ≤ tentDist1D z := fun _ ↦ mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hcont_E : Continuous unitQuadPotential1D := by unfold unitQuadPotential1D; fun_prop
  have hge_E : ∀ z, 1 ≤ unitQuadPotential1D z := fun z ↦ by
    dsimp [unitQuadPotential1D]; nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr 0))]
  refine ⟨hcont_f, hsupp_f, hnonneg_f, hcont_E, hge_E, ?_⟩
  have hbound : ∀ k : ℕ, ((4 : ℝ) ^ k) / 4 ≤ unscaledDyadicDiscreteEnergy (k + 1)
      (dyadicCubeGrid 1 (k + 1) 1) unitQuadPotential1D tentDist1D := by
    intro k
    obtain ⟨⟨σ, hσ⟩, _⟩ := exists_perm_eq_and_le_unscaledDyadicDiscreteEnergy (k + 1)
      (dyadicCubeGrid 1 (k + 1) 1) unitQuadPotential1D tentDist1D
    rw [← hσ]
    have hsum_ge : (∑ m ∈ dyadicCubeGrid 1 (k + 1) 1, tentDist1D (dyadicVertex (k + 1) m)) ≤
        ∑ m : dyadicCubeGrid 1 (k + 1) 1, tentDist1D (dyadicVertex (k + 1) m.1) *
          unitQuadPotential1D (dyadicVertex (k + 1) (σ m).1) := by
      rw [← Finset.sum_coe_sort (dyadicCubeGrid 1 (k + 1) 1)]
      exact Finset.sum_le_sum fun m _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hge_E _) (hnonneg_f _)
    let subGrid : Finset (Fin 1 ⊕ Fin 1 → ℤ) :=
      Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (2 ^ k : ℤ)
    have hsub : subGrid ⊆ dyadicCubeGrid 1 (k + 1) 1 := by
      intro m hm
      simp only [subGrid, Fintype.mem_piFinset, Finset.mem_Ico] at hm
      rw [mem_dyadicCubeGrid_iff]
      intro i
      obtain ⟨h0, hlt⟩ := hm i
      have hp0 : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) k
      have hp1 : (0 : ℤ) < (1 : ℕ) * 2 ^ (k + 1) := by positivity
      have hpow : (2 ^ k : ℤ) < (1 : ℕ) * 2 ^ (k + 1) := by
        rw [Nat.cast_one, one_mul, pow_succ]; linarith
      exact ⟨by linarith, hlt.trans hpow⟩
    have hcard : subGrid.card = 4 ^ k := by
      simp only [subGrid, Fintype.card_piFinset, Int.card_Ico, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      have h1 : (2 ^ k : ℤ) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
      rw [h1, Int.toNat_natCast, show 1 + 1 = 2 from rfl, pow_two, ← mul_pow]; norm_num
    have hcell_ge : ∀ m ∈ subGrid, (1 / 4 : ℝ) ≤ tentDist1D (dyadicVertex (k + 1) m) := by
      intro m hm
      simp only [subGrid, Fintype.mem_piFinset, Finset.mem_Ico] at hm
      have hcoord : ∀ i : Fin 1 ⊕ Fin 1,
          (1 / 2 : ℝ) ≤ max 0 (1 - |dyadicVertex (k + 1) m i|) := by
        intro i; obtain ⟨h0, hlt⟩ := hm i
        have h0' : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast h0
        have hlt' : (m i : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hlt.le
        have hv_nonneg : 0 ≤ dyadicVertex (k + 1) m i := mul_nonneg (dyadicStep_nonneg _) h0'
        have hv_le : dyadicVertex (k + 1) m i ≤ 1 / 2 := by
          rw [dyadicVertex_apply, dyadicStep_def, pow_succ]
          have hstep : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ * (m i : ℝ)
              ≤ (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ * (2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hlt' (by positivity)
            _ = ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * (1 / 2) := by ring
            _ = 1 / 2 := by rw [hstep, one_mul]
        rw [abs_of_nonneg hv_nonneg]
        exact le_trans (by linarith) (le_max_right 0 _)
      dsimp [tentDist1D]; nlinarith [hcoord (Sum.inl 0), hcoord (Sum.inr 0)]
    have hlow : ((4 : ℝ) ^ k) / 4 ≤ ∑ m ∈ subGrid, tentDist1D (dyadicVertex (k + 1) m) := by
      calc ((4 : ℝ) ^ k) / 4 = ∑ _ ∈ subGrid, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ m ∈ subGrid, tentDist1D (dyadicVertex (k + 1) m) := Finset.sum_le_sum hcell_ge
    exact hlow.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun m _ _ ↦ hnonneg_f _).trans hsum_ge)
  exact tendsto_atTop_mono hbound
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_div_const (by norm_num))

/-- Source-erratum verification (`2nd_draft.tex`, line 315): for every `h > 0`,
`1 < Real.exp (1 / h)` rather than `exp(1 / h) → 0`. -/
theorem one_lt_exp_one_div_of_pos {h : ℝ} (hh : 0 < h) : 1 < Real.exp (1 / h) :=
  Real.one_lt_exp_iff.mpr (one_div_pos.mpr hh)

/-- As `k → ∞` (`h = 2^{-k} → 0+`), `Real.exp (1 / dyadicStep k)` diverges to `+∞`. -/
theorem tendsto_exp_one_div_dyadicStep_atTop :
    Tendsto (fun k : ℕ ↦ Real.exp (1 / dyadicStep k)) atTop atTop := by
  have h1 : ∀ k : ℕ, 1 / dyadicStep k = (2 : ℝ) ^ k := fun k ↦ by
    rw [dyadicStep_def, one_div, inv_pow, inv_inv]
  simp_rw [h1]
  exact Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- For `n ≥ 1`, setting `δ = Real.exp (1 / dyadicStep k)` leaves every `trimmedDyadicCell`
empty because `2 * exp(1 / h) > 2 > 1 ≥ h`. -/
theorem trimmedDyadicCell_exp_one_div_eq_empty {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (m : Fin n ⊕ Fin n → ℤ) :
    trimmedDyadicCell n k (Real.exp (1 / dyadicStep k)) m = ∅ := by
  ext z
  simp only [mem_trimmedDyadicCell_iff, mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨hlo, hhi⟩ := hz (Sum.inl ⟨0, hn⟩)
  have hexp : 1 < Real.exp (1 / dyadicStep k) := one_lt_exp_one_div_of_pos (dyadicStep_pos k)
  have hstep_le : dyadicStep k ≤ 1 := by
    rw [dyadicStep_def]; exact pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Sign-repaired collar schedule `δ_k = Real.exp (-1 / dyadicStep k)` is strictly positive and
converges to `0` as `k → ∞`. -/
theorem tendsto_exp_neg_one_div_dyadicStep_zero :
    (∀ k : ℕ, 0 < Real.exp (-1 / dyadicStep k)) ∧
    Tendsto (fun k : ℕ ↦ Real.exp (-1 / dyadicStep k)) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ Real.exp_pos _, ?_⟩
  have h1 : ∀ k : ℕ, -1 / dyadicStep k = -((2 : ℝ) ^ k) := fun k ↦ by
    rw [dyadicStep_def, neg_div, one_div, inv_pow, inv_inv]
  simp_rw [h1]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))

/-! ### 4. 1D Symmetric Decreasing Rearrangement for `p² / 2` -/

/-- Real-valued 1D symmetric decreasing rearrangement `f₀^*(p)` defined via
`TauCeti.schwarzRearrangement` (`2nd_draft.tex`, line 311). -/
noncomputable def schwarzRearrangementDist1D (f₀ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (TauCeti.schwarzRearrangement (volume : Measure ℝ)
    (fun q ↦ ENNReal.ofReal (f₀ q)) p).toReal

lemma schwarzRearrangementDist1D_def (f₀ : ℝ → ℝ) (p : ℝ) :
    schwarzRearrangementDist1D f₀ p =
      (TauCeti.schwarzRearrangement (volume : Measure ℝ)
        (fun q ↦ ENNReal.ofReal (f₀ q)) p).toReal := by rfl

/-- Evenness `f₀^*(-p) = f₀^*(p)` of the 1D symmetric decreasing rearrangement. -/
theorem schwarzRearrangementDist1D_neg (f₀ : ℝ → ℝ) (p : ℝ) :
    schwarzRearrangementDist1D f₀ (-p) = schwarzRearrangementDist1D f₀ p := by
  rw [schwarzRearrangementDist1D_def, schwarzRearrangementDist1D_def]
  congr 1
  exact TauCeti.schwarzRearrangement_eq_of_norm_eq (μ := volume) _ (norm_neg p)

/-- Radial nonincreasing property of `schwarzRearrangementDist1D f₀` on `(0, ∞)` for every
integrable `f₀ : ℝ → ℝ`. -/
theorem antitoneOn_schwarzRearrangementDist1D_Ioi {f₀ : ℝ → ℝ} (hf : Integrable f₀) :
    AntitoneOn (schwarzRearrangementDist1D f₀) (Ioi 0) := by
  intro p hp q _ hpq
  have hp_pos : 0 < p := hp
  have hnorm : ‖p‖ ≤ ‖q‖ := by
    rw [Real.norm_of_nonneg hp_pos.le, Real.norm_of_nonneg (hp_pos.le.trans hpq)]; exact hpq
  let f_enn : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f₀ y)
  have hle := TauCeti.schwarzRearrangement_le_of_norm_le (μ := (volume : Measure ℝ)) f_enn hnorm
  have hp_ne_top : TauCeti.schwarzRearrangement (volume : Measure ℝ) f_enn p ≠ ⊤ := by
    intro htop
    have hball_pos : 0 < volume (Metric.ball (0 : ℝ) p) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hp_pos)
    have hsub : Metric.ball (0 : ℝ) p ⊆
        {x : ℝ | ¬(TauCeti.schwarzRearrangement (volume : Measure ℝ) f_enn x ≠ ⊤)} := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hnx : ‖x‖ ≤ ‖p‖ := by rw [Real.norm_of_nonneg hp_pos.le]; exact hx.le
      have hx_top := TauCeti.schwarzRearrangement_le_of_norm_le (μ := volume) f_enn hnx
      rw [htop, top_le_iff] at hx_top; exact not_not.mpr hx_top
    have hzero : volume {x : ℝ |
        ¬(TauCeti.schwarzRearrangement (volume : Measure ℝ) f_enn x ≠ ⊤)} = 0 :=
      ae_iff.mp hf.ae_schwarzRearrangement_ofReal_ne_top
    exact (lt_of_lt_of_le hball_pos (measure_mono hsub)).ne' hzero
  exact ENNReal.toReal_mono hp_ne_top hle

/-- A truncated inverted parabola `p ↦ max 0 (R² / 2 - p² / 2)` on `ℝ` is already symmetric and
radially decreasing, hence fixed by `TauCeti.schwarzRearrangement`. -/
private lemma schwarzRearrangement_truncQuad_eq_self {R : ℝ} (hR : 0 < R) :
    let gR : ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max 0 (R ^ 2 / 2 - p ^ 2 / 2))
    TauCeti.schwarzRearrangement (volume : Measure ℝ) gR = gR := by
  intro gR; ext p
  have hiff : ∀ t : ℝ≥0∞,
      t < TauCeti.schwarzRearrangement (volume : Measure ℝ) gR p ↔ t < gR p := by
    intro t; rw [TauCeti.lt_schwarzRearrangement_iff]
    by_cases ht : ENNReal.ofReal (R ^ 2 / 2) ≤ t
    · have hle_all : ∀ y : ℝ, gR y ≤ t := fun y ↦
        (ENNReal.ofReal_le_ofReal (max_le (by positivity) (by nlinarith [sq_nonneg y]))).trans ht
      have hemp : {y : ℝ | t < gR y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ not_lt_of_ge (hle_all y) hy
      rw [hemp, measure_empty]
      exact ⟨fun h ↦ absurd h not_lt_zero, fun h ↦ absurd h (not_lt_of_ge (hle_all p))⟩
    · push Not at ht
      let s := t.toReal
      have hs_eq : ENNReal.ofReal s = t := ENNReal.ofReal_toReal ht.ne_top
      have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
      have hs_lt : s < R ^ 2 / 2 := by
        rw [← hs_eq] at ht; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp ht
      let r := Real.sqrt (R ^ 2 - 2 * s)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_sq : r ^ 2 = R ^ 2 - 2 * s := Real.sq_sqrt (by linarith)
      have hset : ∀ y : ℝ, t < gR y ↔ y ∈ Metric.ball (0 : ℝ) r := by
        intro y; rw [← hs_eq]; dsimp [gR]
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_nonneg, lt_max_iff]
        simp only [not_lt.mpr hs_nonneg, false_or, Metric.mem_ball, dist_zero_right,
          Real.norm_eq_abs]
        refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
        · have hsq : |y| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq]; linarith
          nlinarith [abs_nonneg y, hr_pos]
        · have hsq : |y| ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hr_pos])
          rw [sq_abs, hr_sq] at hsq; linarith
      have hset_eq : {y : ℝ | t < gR y} = Metric.ball (0 : ℝ) r := Set.ext hset
      rw [hset_eq, Real.volume_ball, Real.volume_ball,
        ENNReal.ofReal_lt_ofReal_iff (by positivity), hset p, Metric.mem_ball, dist_zero_right]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact le_antisymm
    (le_of_not_gt fun hgt ↦ lt_irrefl _ ((hiff _).mp hgt))
    (le_of_not_gt fun hlt ↦ lt_irrefl _ ((hiff _).mpr hlt))

/-- 1D symmetric decreasing rearrangement theorem (`2nd_draft.tex`, line 311): for any nonnegative
integrable `f₀ : ℝ → ℝ` with finite second moment `Integrable (fun p ↦ (p ^ 2 / 2) * f₀ p)`,
`schwarzRearrangementDist1D f₀` also has finite second moment and achieves lower or equal kinetic
energy `∫ (p² / 2) f₀^*(p) dp ≤ ∫ (p² / 2) f₀(p) dp`. -/
theorem integral_kineticEnergy1D_schwarzRearrangement_le {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f₀ p) (hf_int : Integrable f₀)
    (hf_mom : Integrable (fun p ↦ (p ^ 2 / 2) * f₀ p)) :
    Integrable (fun p ↦ (p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p) ∧
    (∫ p, (p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p) ≤ ∫ p, (p ^ 2 / 2) * f₀ p := by
  let f_enn : ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (f₀ q)
  let f_star : ℝ → ℝ≥0∞ := TauCeti.schwarzRearrangement (volume : Measure ℝ) f_enn
  have hf_meas : AEMeasurable f_enn volume := hf_int.aemeasurable.ennreal_ofReal
  have hf_star_meas : Measurable f_star :=
    TauCeti.measurable_schwarzRearrangement (μ := volume) f_enn
  have hmass_eq : (∫⁻ p, f_star p) = ∫⁻ p, f_enn p :=
    TauCeti.lintegral_schwarzRearrangement (μ := volume) hf_meas
  have hmass_fin : (∫⁻ p, f_enn p) ≠ ⊤ :=
    ((lintegral_mono fun p ↦ by dsimp [f_enn]; rw [← Real.eNorm_eq_ofReal (hf_nonneg p)]).trans_lt
      hf_int.hasFiniteIntegral).ne
  let Fk : ℕ → ℝ → ℝ≥0∞ :=
    fun k p ↦ f_star p * ENNReal.ofReal (min (((k : ℝ) + 1) ^ 2 / 2) (p ^ 2 / 2))
  have htrunc : ∀ k : ℕ,
      (∫⁻ p, Fk k p) ≤ ∫⁻ p, f_enn p * ENNReal.ofReal (p ^ 2 / 2) := by
    intro k
    let R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    let gR : ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max 0 (R ^ 2 / 2 - p ^ 2 / 2))
    let mR : ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (min (R ^ 2 / 2) (p ^ 2 / 2))
    have hgR_meas : Measurable gR := by fun_prop
    have hsum_pt : ∀ p : ℝ, gR p + mR p = ENNReal.ofReal (R ^ 2 / 2) := by
      intro p
      rw [← ENNReal.ofReal_add (le_max_left _ _) (le_min (by positivity) (by positivity))]
      congr 1
      by_cases hp : p ^ 2 / 2 ≤ R ^ 2 / 2
      · rw [max_eq_right (by linarith), min_eq_right hp]; ring
      · push Not at hp; rw [max_eq_left (by linarith), min_eq_left hp.le]; ring
    have hhl := TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul
      (μ := (volume : Measure ℝ)) hf_meas hgR_meas.aemeasurable
    rw [schwarzRearrangement_truncQuad_eq_self hR] at hhl
    have hsplit_star :
        (∫⁻ p, f_star p * gR p) + ∫⁻ p, f_star p * mR p =
          ENNReal.ofReal (R ^ 2 / 2) * ∫⁻ p, f_enn p := by
      calc (∫⁻ p, f_star p * gR p) + ∫⁻ p, f_star p * mR p
          = ∫⁻ p, (f_star p * gR p + f_star p * mR p) :=
            (lintegral_add_left (f := fun p ↦ f_star p * gR p)
              (hf_star_meas.mul hgR_meas) _).symm
        _ = ∫⁻ p, f_star p * ENNReal.ofReal (R ^ 2 / 2) :=
            lintegral_congr fun p ↦ by rw [← mul_add, hsum_pt p]
        _ = ENNReal.ofReal (R ^ 2 / 2) * ∫⁻ p, f_enn p := by
            rw [lintegral_mul_const _ hf_star_meas, hmass_eq, mul_comm]
    have hsplit_orig :
        (∫⁻ p, f_enn p * gR p) + ∫⁻ p, f_enn p * mR p =
          ENNReal.ofReal (R ^ 2 / 2) * ∫⁻ p, f_enn p := by
      calc (∫⁻ p, f_enn p * gR p) + ∫⁻ p, f_enn p * mR p
          = ∫⁻ p, (f_enn p * gR p + f_enn p * mR p) :=
            (lintegral_add_left' (f := fun p ↦ f_enn p * gR p)
              (hf_meas.mul hgR_meas.aemeasurable) _).symm
        _ = ∫⁻ p, f_enn p * ENNReal.ofReal (R ^ 2 / 2) :=
            lintegral_congr fun p ↦ by rw [← mul_add, hsum_pt p]
        _ = ENNReal.ofReal (R ^ 2 / 2) * ∫⁻ p, f_enn p := by
            rw [lintegral_mul_const'' _ hf_meas, mul_comm]
    have hfin_gR : (∫⁻ p, f_star p * gR p) ≠ ⊤ := fun htop ↦ by
      rw [htop, top_add] at hsplit_star
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass_fin) hsplit_star.symm
    have hle_mR : (∫⁻ p, f_star p * mR p) ≤ ∫⁻ p, f_enn p * mR p := by
      refine (ENNReal.add_le_add_iff_left hfin_gR).mp ?_
      rw [hsplit_star, ← hsplit_orig]; exact add_le_add hhl le_rfl
    exact hle_mR.trans (lintegral_mono fun p ↦ by dsimp [mR]; gcongr; exact min_le_right _ _)
  have hmono_k : Monotone Fk := fun j k hjk p ↦ by dsimp [Fk]; gcongr
  have hiSup_pt : ∀ p : ℝ, (⨆ k : ℕ, Fk k p) = f_star p * ENNReal.ofReal (p ^ 2 / 2) := by
    intro p
    refine le_antisymm (iSup_le fun k ↦ by dsimp [Fk]; gcongr; exact min_le_right _ _) ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |p|
    refine le_iSup_of_le k ?_
    have hsq : p ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le p]) (by linarith [le_abs_self p])
    dsimp [Fk]; rw [min_eq_right (by linarith)]
  have hlim : (∫⁻ p, f_star p * ENNReal.ofReal (p ^ 2 / 2)) ≤
      ∫⁻ p, f_enn p * ENNReal.ofReal (p ^ 2 / 2) :=
    calc (∫⁻ p, f_star p * ENNReal.ofReal (p ^ 2 / 2))
        = ∫⁻ p, ⨆ k : ℕ, Fk k p := lintegral_congr fun p ↦ (hiSup_pt p).symm
      _ = ⨆ k : ℕ, ∫⁻ p, Fk k p :=
          lintegral_iSup (f := Fk) (fun k ↦ hf_star_meas.mul (by fun_prop)) hmono_k
      _ ≤ ∫⁻ p, f_enn p * ENNReal.ofReal (p ^ 2 / 2) := iSup_le htrunc
  have hrhs_eq : (∫⁻ p, f_enn p * ENNReal.ofReal (p ^ 2 / 2)) =
      ∫⁻ p, ENNReal.ofReal ((p ^ 2 / 2) * f₀ p) :=
    lintegral_congr fun p ↦ by rw [ENNReal.ofReal_mul (by positivity), mul_comm]
  have hrhs_fin : (∫⁻ p, f_enn p * ENNReal.ofReal (p ^ 2 / 2)) < ⊤ := by
    rw [hrhs_eq]
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hf_mom.hasFiniteIntegral
    rw [← Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hf_nonneg p))]
  have hlhs_ae :
      (fun p ↦ ENNReal.ofReal ((p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p)) =ᵐ[volume]
        fun p ↦ f_star p * ENNReal.ofReal (p ^ 2 / 2) := by
    filter_upwards [hf_int.ae_schwarzRearrangement_ofReal_ne_top] with p hp
    rw [ENNReal.ofReal_mul (by positivity), schwarzRearrangementDist1D_def,
      ENNReal.ofReal_toReal hp, mul_comm]
  have hnn_star : ∀ p, 0 ≤ schwarzRearrangementDist1D f₀ p := fun _ ↦ ENNReal.toReal_nonneg
  have hint_star : Integrable (fun p ↦ (p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p) := by
    refine ⟨((continuous_pow 2 |>.div_const 2).aestronglyMeasurable).mul
      hf_int.toReal_schwarzRearrangement.aestronglyMeasurable, ?_⟩
    have hen : ∀ p : ℝ, ‖(p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p‖ₑ =
        ENNReal.ofReal ((p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p) :=
      fun p ↦ Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (hnn_star p))
    simp_rw [HasFiniteIntegral, hen]
    rw [lintegral_congr_ae hlhs_ae]; exact lt_of_le_of_lt hlim hrhs_fin
  refine ⟨hint_star, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ mul_nonneg (by positivity) (hnn_star p))
    hint_star.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ mul_nonneg (by positivity) (hf_nonneg p))
    hf_mom.aestronglyMeasurable,
    lintegral_congr_ae hlhs_ae, ← hrhs_eq]
  exact ENNReal.toReal_mono hrhs_fin.ne hlim

/-- Global 1D optimality (`2nd_draft.tex`, line 311): `schwarzRearrangementDist1D f₀` minimizes
the 1D kinetic energy `∫ (p² / 2) g(p) dp` across ALL volume-preserving measurable rearrangements
`g = f₀ ∘ ϕ⁻¹` with integrable kinetic energy. -/
theorem integral_kineticEnergy1D_schwarzRearrangement_le_comp {f₀ : ℝ → ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f₀ p) (hf_int : Integrable f₀)
    (ϕ : ℝ ≃ᵐ ℝ) (hϕ : MeasurePreserving ϕ (volume : Measure ℝ) (volume : Measure ℝ))
    (hmom : Integrable (fun p ↦ (p ^ 2 / 2) * f₀ (ϕ.symm p))) :
    (∫ p, (p ^ 2 / 2) * schwarzRearrangementDist1D f₀ p) ≤
      ∫ p, (p ^ 2 / 2) * f₀ (ϕ.symm p) := by
  have hsymm : MeasurePreserving ϕ.symm volume volume := hϕ.symm ϕ
  have hf_comp_int : Integrable (fun p ↦ f₀ (ϕ.symm p)) :=
    (hsymm.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  have hrearr_eq : schwarzRearrangementDist1D (fun p ↦ f₀ (ϕ.symm p)) =
      schwarzRearrangementDist1D f₀ := by
    let f_enn : ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (f₀ q)
    have hf_meas : AEMeasurable f_enn volume := hf_int.aemeasurable.ennreal_ofReal
    let gm : ℝ → ℝ≥0∞ := hf_meas.mk f_enn
    have hgm_meas : Measurable gm := hf_meas.measurable_mk
    have hae_gm : f_enn =ᵐ[volume] gm := hf_meas.ae_eq_mk
    have hae_comp : (fun q ↦ f_enn (ϕ.symm q)) =ᵐ[volume] fun q ↦ gm (ϕ.symm q) :=
      hsymm.quasiMeasurePreserving.ae_eq_comp hae_gm
    have hgm_eq :
        TauCeti.schwarzRearrangement (volume : Measure ℝ) (fun q ↦ gm (ϕ.symm q)) =
          TauCeti.schwarzRearrangement (volume : Measure ℝ) gm := by
      ext p
      have hiff : ∀ t : ℝ≥0∞,
          t < TauCeti.schwarzRearrangement (volume : Measure ℝ) (fun q ↦ gm (ϕ.symm q)) p ↔
          t < TauCeti.schwarzRearrangement (volume : Measure ℝ) gm p := by
        intro t
        rw [TauCeti.lt_schwarzRearrangement_iff, TauCeti.lt_schwarzRearrangement_iff]
        have hs : MeasurableSet (gm ⁻¹' Ioi t) := measurableSet_Ioi.preimage hgm_meas
        have hvol : volume (ϕ.symm ⁻¹' (gm ⁻¹' Ioi t)) = volume (gm ⁻¹' Ioi t) := by
          rw [← Measure.map_apply hsymm.measurable hs, hsymm.map_eq]
        change volume (Metric.ball (0 : ℝ) ‖p‖) < volume (ϕ.symm ⁻¹' (gm ⁻¹' Ioi t)) ↔
          volume (Metric.ball (0 : ℝ) ‖p‖) < volume (gm ⁻¹' Ioi t)
        rw [hvol]
      exact le_antisymm
        (le_of_not_gt fun hgt ↦ lt_irrefl _ ((hiff _).mp hgt))
        (le_of_not_gt fun hlt ↦ lt_irrefl _ ((hiff _).mpr hlt))
    ext p
    simp only [schwarzRearrangementDist1D_def]
    rw [TauCeti.schwarzRearrangement_congr_ae (μ := volume) hae_comp, hgm_eq,
      ← TauCeti.schwarzRearrangement_congr_ae (μ := volume) hae_gm]
  rw [← hrearr_eq]
  exact (integral_kineticEnergy1D_schwarzRearrangement_le
    (fun _ ↦ hf_nonneg _) hf_comp_int hmom).2

end Papers.arxiv_2503_07965
