module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2507_15534.QuantumSetDefs
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Classification of Quantum Sets and Automorphism Groups on $M_2$

Unitary classification of quantum sets $(M_2(\mathbb{C}), \psi)$ via $\psi_q$ ($q \in (0, 1]$),
Powers states $\omega_q$, and Pauli-basis isomorphisms
$\mathrm{Aut}(M_2(\mathbb{C}), \tau) \simeq \mathrm{SO}(3)$ and
$\mathrm{Aut}(M_2(\mathbb{C}), \psi_q) \simeq \mathrm{SO}(2)$ ($q \in (0, 1)$) under standard
Lean axioms (`arXiv:2507.15534v2`, Section 2.2).

## Main declarations
* `Papers.arxiv_2507_15534.densityQ`, `Papers.arxiv_2507_15534.psiQ`,
  `Papers.arxiv_2507_15534.tauM2`, `Papers.arxiv_2507_15534.powersState`,
  `Papers.arxiv_2507_15534.existsUnique_psiQ_unitaryEquiv`: quantum set classification on
  $M_2(\mathbb{C})$.
* `Papers.arxiv_2507_15534.not_isDeltaForm_tauM2_one`: counterexample showing $\tau$ on $M_2$
  satisfies $m m^\ast = \mathrm{Id}_2$ for $1^2 \tau$ without being a $1$-form ($\tau(1) = 4$).
* `Papers.arxiv_2507_15534.pauliMat`, `Papers.arxiv_2507_15534.pauliCoords`,
  `Papers.arxiv_2507_15534.pauliActionSO3`, `Papers.arxiv_2507_15534.pauliActionSO2`,
  `Papers.arxiv_2507_15534.exists_unitary_conj_of_starAlgEquiv`,
  `Papers.arxiv_2507_15534.quantumSetAutTauEquivSO3`,
  `Papers.arxiv_2507_15534.quantumSetAutPsiQEquivSO2`: Pauli actions and automorphism group
  isomorphisms.

## Source correspondence
* `\label{pre::prop:qsets_on_M2}` (`Chapter/2_preliminaries.tex`):
  `densityQ`, `psiQ`, `tauM2`, `tauM2_eq_two_smul_trace`, `powersState`, `powersState_isDeltaForm`,
  `psiQ_isQuantumSet`, `existsUnique_psiQ_unitaryEquiv`.
* `\label{pre::prop:delta_form_versus_mm*=Id}` (counterexample): `not_isDeltaForm_tauM2_one`.
* `\label{pre::prop:aut_group_of_(M2,psi)}`: `pauliMat`, `pauliActionSO3`, `pauliActionSO2`,
  `quantumSetAutTauEquivSO3`, `quantumSetAutPsiQEquivSO2`.

## Formalization Notes
* `not_isDeltaForm_tauM2_one` witnesses that in `\label{pre::prop:delta_form_versus_mm*=Id}`
  (`arXiv:2507.15534v2`, `Chapter/2_preliminaries.tex`, lines 31–34), the unnormalized functional
  $\tau = 2\mathrm{Tr}$ on $M_2(\mathbb{C})$ satisfies $m m^\ast = \mathrm{Id}_2$ for
  $1^2 \cdot \tau = \tau$ while $\tau(1) = 4 \neq 1$, so $\tau$ is not a $1$-form.
-/

public section

open Matrix Complex
open scoped TensorProduct InnerProductSpace ComplexOrder

namespace Papers.arxiv_2507_15534

/-! ### Classification of quantum sets on $M_2(\mathbb{C})$ -/

section M2QuantumSets

private theorem ofReal_pos_complex {x : ℝ} (hx : 0 < x) : (0 : ℂ) < (x : ℂ) :=
  Complex.pos_iff.mpr ⟨by simpa using hx, by simp⟩

/-- Canonical diagonal density matrix
$\rho_q = (1 + q^2) \mathrm{diag}(q^{-2}, 1)$ on $M_2(\mathbb{C})$. -/
noncomputable def densityQ (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(((1 + q ^ 2) * q⁻¹ ^ 2 : ℝ) : ℂ), (((1 + q ^ 2 : ℝ) : ℂ))]
theorem densityQ_def (q : ℝ) :
    densityQ q =
      Matrix.diagonal ![(((1 + q ^ 2) * q⁻¹ ^ 2 : ℝ) : ℂ), (((1 + q ^ 2 : ℝ) : ℂ))] := by rfl
@[simp, grind =] theorem densityQ_apply_zero_zero (q : ℝ) :
    densityQ q 0 0 = (((1 + q ^ 2) * q⁻¹ ^ 2 : ℝ) : ℂ) := by simp [densityQ]
@[simp, grind =] theorem densityQ_apply_one_one (q : ℝ) :
    densityQ q 1 1 = ((1 + q ^ 2 : ℝ) : ℂ) := by simp [densityQ]
@[simp, grind =] theorem densityQ_apply_zero_one (q : ℝ) : densityQ q 0 1 = 0 := by simp [densityQ]
@[simp, grind =] theorem densityQ_apply_one_zero (q : ℝ) : densityQ q 1 0 = 0 := by simp [densityQ]
theorem densityQ_posDef {q : ℝ} (hq : 0 < q) : (densityQ q).PosDef := by
  rw [densityQ_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact ofReal_pos_complex (by positivity)
  · exact ofReal_pos_complex (by positivity)

/-- Canonical quantum set functional $\psi_q(X) = \mathrm{Tr}(\rho_q X)$ on $M_2(\mathbb{C})$. -/
noncomputable def psiQ (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := traceFunctional (densityQ q)
theorem psiQ_def (q : ℝ) : psiQ q = traceFunctional (densityQ q) := by rfl
@[simp, grind =] theorem psiQ_apply (q : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    psiQ q X = ((1 + q ^ 2 : ℝ) : ℂ) * (((q⁻¹ ^ 2 : ℝ) : ℂ) * X 0 0 + X 1 1) := by
  simp only [psiQ, traceFunctional_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    densityQ_apply_zero_zero, densityQ_apply_zero_one, densityQ_apply_one_zero,
    densityQ_apply_one_one, zero_mul, add_zero, zero_add]
  push_cast; ring

/-- The canonical tracial quantum set functional $\tau := \psi_1 = 2 \mathrm{Tr}$. -/
noncomputable def tauM2 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := psiQ 1
theorem tauM2_def : tauM2 = psiQ 1 := by rfl
@[simp, grind =] theorem tauM2_eq_two_smul_trace (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tauM2 X = 2 * X.trace := by simp only [tauM2, psiQ_apply, Matrix.trace_fin_two]; push_cast; ring
theorem tauM2_isTracial : IsTracialFunctional tauM2 := by
  rw [isTracialFunctional_def]; intro X Y
  rw [tauM2_eq_two_smul_trace, tauM2_eq_two_smul_trace, trace_mul_comm]
theorem not_isTracial_psiQ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsTracialFunctional (psiQ q) := by
  rw [isTracialFunctional_def]; intro htr
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
  let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)
  have h := htr E01 E10
  have h01 : (E01 * E10) 0 0 = 1 ∧ (E01 * E10) 1 1 = 0 := by
    simp [E01, E10, Matrix.mul_apply, Matrix.single]
  have h10 : (E10 * E01) 0 0 = 0 ∧ (E10 * E01) 1 1 = 1 := by
    simp [E01, E10, Matrix.mul_apply, Matrix.single]
  simp only [psiQ_apply, h01.1, h01.2, h10.1, h10.2, mul_one, mul_zero, add_zero, zero_add] at h
  have hreal : (1 + q ^ 2) * q⁻¹ ^ 2 = 1 + q ^ 2 := by
    rw [← Complex.ofReal_mul] at h; exact Complex.ofReal_injective h
  have hpos : 0 < 1 + q ^ 2 := by positivity
  have hqinv : q⁻¹ ^ 2 = 1 := by nlinarith
  have h1 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp [hq0.ne']
  nlinarith

/-- The Powers state $\omega_q(X) = \frac{1}{1 + q^2}(X_{00} + q^2 X_{11})$ on $M_2(\mathbb{C})$. -/
noncomputable def powersState (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  traceFunctional (Matrix.diagonal ![(((1 + q ^ 2)⁻¹ : ℝ) : ℂ), ((q ^ 2 / (1 + q ^ 2) : ℝ) : ℂ)])
theorem powersState_def (q : ℝ) :
    powersState q =
      traceFunctional
        (Matrix.diagonal ![(((1 + q ^ 2)⁻¹ : ℝ) : ℂ), ((q ^ 2 / (1 + q ^ 2) : ℝ) : ℂ)]) := by rfl
@[simp, grind =] theorem powersState_apply (q : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    powersState q X = ((1 + q ^ 2 : ℝ)⁻¹ : ℂ) * (X 0 0 + ((q ^ 2 : ℝ) : ℂ) * X 1 1) := by
  simp only [powersState, traceFunctional_apply, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, div_eq_mul_inv]
  push_cast; ring
theorem powersState_isFaithfulPosFunctional {q : ℝ} (hq : 0 < q) :
    IsFaithfulPosFunctional (powersState q) := by
  rw [powersState_def, isFaithfulPosFunctional_traceFunctional_iff, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact ofReal_pos_complex (by positivity)
  · exact ofReal_pos_complex (by positivity)
theorem psiQ_eq_sq_add_inv_smul_powersState {q : ℝ} (hq : 0 < q) :
    psiQ q = ((((q + q⁻¹) ^ 2 : ℝ) : ℂ)) • powersState q := by
  ext X; simp only [psiQ_apply, LinearMap.smul_apply, powersState_apply, smul_eq_mul]
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
  push_cast; field_simp [hq', h1q]; ring
theorem psiQ_isFaithfulPosFunctional {q : ℝ} (hq : 0 < q) : IsFaithfulPosFunctional (psiQ q) := by
  rw [psiQ_def, isFaithfulPosFunctional_traceFunctional_iff]; exact densityQ_posDef hq

/-- For $q > 0$, $\psi_q$ defines a quantum set on $M_2(\mathbb{C})$. -/
theorem psiQ_isQuantumSet {q : ℝ} (hq : 0 < q) : IsQuantumSet (psiQ q) := by
  have hψ : IsFaithfulPosFunctional (psiQ q) := psiQ_isFaithfulPosFunctional hq
  rw [isQuantumSet_def]; refine ⟨hψ, ?_⟩
  have h1 : psiQ q = (1 : ℂ) • traceFunctional (densityQ q) := by rw [one_smul]; exact psiQ_def q
  have hψ1 : IsFaithfulPosFunctional ((1 : ℂ) • traceFunctional (densityQ q)) := h1 ▸ hψ
  rw [comul_congr h1 hψ hψ1, mul_comp_comul_smul_traceFunctional hψ1, div_one]
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
  let Dinv := Matrix.diagonal ![(((1 + q ^ 2) * q⁻¹ ^ 2 : ℝ) : ℂ)⁻¹, (((1 + q ^ 2 : ℝ) : ℂ))⁻¹]
  have hinv : (densityQ q)⁻¹ = Dinv := by
    have hdet : IsUnit (densityQ q).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (densityQ_posDef hq).isUnit
    have hmul : densityQ q * Dinv = 1 := by
      rw [densityQ_def, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [diagonal_apply, ↓reduceIte, one_apply_eq]; push_cast; field_simp [hq', h1q]
      · simp
      · simp
      · simp [h1q]
    calc (densityQ q)⁻¹ = (densityQ q)⁻¹ * (densityQ q * Dinv) := by rw [hmul, mul_one]
      _ = Dinv := by rw [← mul_assoc, nonsing_inv_mul _ hdet, one_mul]
  have htr : ((densityQ q)⁻¹).trace = 1 := by
    rw [hinv, trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp [hq', h1q]; ring
  rw [htr, one_smul]

/-- For $q > 0$, the Powers state $\omega_q$ is a $\delta$-form with $\delta = q + q^{-1}$. -/
theorem powersState_isDeltaForm {q : ℝ} (hq : 0 < q) :
    IsDeltaForm (powersState q) (powersState_isFaithfulPosFunctional hq) (q + q⁻¹) := by
  rw [isDeltaForm_iff_isQuantumSet_smul]
  refine ⟨?_, by positivity, ?_⟩
  · simp only [powersState_apply, one_apply_eq]
    have h1q : (1 : ℂ) + (q : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + q ^ 2).ne'
    push_cast; field_simp [h1q]
  · rw [← psiQ_eq_sq_add_inv_smul_powersState hq]; exact psiQ_isQuantumSet hq

/-- Unitary equivalence of two linear functionals on $M_n(\mathbb{C})$. -/
def IsUnitaryEquivFunctional {n : ℕ} (ψ ψ' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
    IsQuantumSetIso ψ ψ' (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
theorem isUnitaryEquivFunctional_def {n : ℕ} (ψ ψ' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    IsUnitaryEquivFunctional ψ ψ' =
      (∃ U : Matrix.unitaryGroup (Fin n) ℂ,
        IsQuantumSetIso ψ ψ' (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)) := by rfl
theorem isUnitaryEquivFunctional_traceFunctional_iff {n : ℕ} {D₁ D₂ : Matrix (Fin n) (Fin n) ℂ} :
    IsUnitaryEquivFunctional (traceFunctional D₁) (traceFunctional D₂) ↔
      ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
        star (U : Matrix (Fin n) (Fin n) ℂ) * D₂ * (U : Matrix (Fin n) (Fin n) ℂ) = D₁ := by
  refine exists_congr fun U ↦ ?_; rw [isQuantumSetIso_iff_forall]
  let Um : Matrix (Fin n) (Fin n) ℂ := U
  have hfun : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      traceFunctional D₂ (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U X) =
        traceFunctional (star Um * D₂ * Um) X := fun X ↦ by
    simp only [traceFunctional_apply, Unitary.conjStarAlgAut_apply]
    calc (D₂ * (Um * X * star Um)).trace = ((D₂ * Um) * X * star Um).trace := by
          simp only [mul_assoc]
      _ = (star Um * (D₂ * Um) * X).trace := trace_mul_cycle _ _ _
      _ = (star Um * D₂ * Um * X).trace := by simp only [mul_assoc]
  exact ⟨fun h ↦ traceFunctional_injective (LinearMap.ext fun X ↦ by rw [← hfun X, h X]),
    fun h X ↦ by rw [hfun X, h]⟩
private theorem exists_unitary_conj_eq_diagonal_desc {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : D.PosDef) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (d₀ d₁ : ℝ), 0 < d₁ ∧ d₁ ≤ d₀ ∧
      star (U : Matrix (Fin 2) (Fin 2) ℂ) * D * (U : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] := by
  let V : Matrix.unitaryGroup (Fin 2) ℂ := hD.isHermitian.eigenvectorUnitary
  let ev : Fin 2 → ℝ := hD.isHermitian.eigenvalues
  have hdiag : star (V : Matrix (Fin 2) (Fin 2) ℂ) * D * (V : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
    have h := hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h.trans (by congr 1; ext i; fin_cases i <;> simp [ev])
  by_cases hle : ev 1 ≤ ev 0
  · exact ⟨V, ev 0, ev 1, hD.eigenvalues_pos 1, hle, hdiag⟩
  · let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    have hS : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]
    let U : Matrix.unitaryGroup (Fin 2) ℂ := V * ⟨S, hS⟩
    refine ⟨U, ev 1, ev 0, hD.eigenvalues_pos 0, le_of_not_ge hle, ?_⟩
    have hU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * D * (U : Matrix (Fin 2) (Fin 2) ℂ) =
        star S * (star (V : Matrix (Fin 2) (Fin 2) ℂ) * D *
          (V : Matrix (Fin 2) (Fin 2) ℂ)) * S := by simp [U, star_mul, mul_assoc]
    rw [hU, hdiag]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]

/-- **Classification of quantum sets on $M_2(\mathbb{C})$**: every quantum set functional $\psi$
on $M_2(\mathbb{C})$ is unitarily equivalent to $\psi_q$ for a unique $q \in (0, 1]$. -/
theorem existsUnique_psiQ_unitaryEquiv (ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hψ : IsQuantumSet ψ) :
    ∃! q : ℝ, q ∈ Set.Ioc 0 1 ∧ IsUnitaryEquivFunctional ψ (psiQ q) := by
  have hfp : IsFaithfulPosFunctional ψ := hψ.isFaithfulPosFunctional
  let D : Matrix (Fin 2) (Fin 2) ℂ := densityMatrix ψ hfp
  have hD_pos : D.PosDef := densityMatrix_posDef ψ hfp
  have hψ_eq : ψ = traceFunctional D := (traceFunctional_densityMatrix ψ hfp).symm
  have htr_inv : (D⁻¹).trace = 1 := by
    have h1 : ψ = (1 : ℂ) • traceFunctional D := by rw [one_smul]; exact hψ_eq
    have hfp1 : IsFaithfulPosFunctional ((1 : ℂ) • traceFunctional D) := h1 ▸ hfp
    have hmm := hψ.mul_comp_comul_eq_id hfp
    rw [comul_congr h1 hfp hfp1, mul_comp_comul_smul_traceFunctional hfp1, div_one] at hmm
    simpa using congrFun (congrFun (LinearMap.congr_fun hmm 1) 0) 0
  obtain ⟨U, d₀, d₁, hd₁_pos, hle, hconj⟩ := exists_unitary_conj_eq_diagonal_desc hD_pos
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hd₁_pos hle
  let Um : Matrix (Fin 2) (Fin 2) ℂ := U
  have hU_ms : Um * star Um = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_sm : star Um * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr_d : d₀⁻¹ + d₁⁻¹ = 1 := by
    have hD_eq : D = Um * Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] * star Um := by
      calc D = (Um * star Um) * D * (Um * star Um) := by rw [hU_ms, one_mul, mul_one]
        _ = Um * (star Um * D * Um) * star Um := by simp only [mul_assoc]
        _ = _ := by rw [hconj]
    have hD_inv : D⁻¹ = Um * Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] * star Um := by
      have hdiag_mul : Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] *
          Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] = 1 := by
        rw [diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Complex.ofReal_ne_zero.mpr hd₀_pos.ne', Complex.ofReal_ne_zero.mpr hd₁_pos.ne']
      have hmul : D * (Um * Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] * star Um) = 1 := by
        rw [hD_eq]
        calc Um * Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] * star Um *
              (Um * Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] * star Um)
            = Um * Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] *
              ((star Um * Um) * (Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] * star Um)) := by
              simp only [mul_assoc]
          _ = Um * (Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] *
                Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹]) * star Um := by
              rw [hU_sm, one_mul]; simp only [mul_assoc]
          _ = 1 := by rw [hdiag_mul, mul_one, hU_ms]
      have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pos.isUnit
      calc D⁻¹ = D⁻¹ * 1 := (mul_one _).symm
        _ = D⁻¹ * (D * (Um * Matrix.diagonal ![(d₀ : ℂ)⁻¹, (d₁ : ℂ)⁻¹] * star Um)) := by rw [hmul]
        _ = _ := by rw [← mul_assoc, nonsing_inv_mul D hD_det, one_mul]
    have htr_c : ((d₀ : ℂ)⁻¹ + (d₁ : ℂ)⁻¹) = 1 := by
      have h := congrArg Matrix.trace hD_inv
      rw [htr_inv, trace_mul_cycle, hU_sm, one_mul, trace_diagonal, Fin.sum_univ_two] at h
      simpa using h.symm
    simpa using congrArg Complex.re htr_c
  let q : ℝ := Real.sqrt (d₁ / d₀)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hd₁_pos hd₀_pos)
  have hq_le : q ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hd₀_pos).mpr hle)
  have hq_sq : q ^ 2 = d₁ / d₀ := Real.sq_sqrt (div_pos hd₁_pos hd₀_pos).le
  have hd₁_eq : d₁ = 1 + q ^ 2 := by
    rw [hq_sq]; field_simp [hd₀_pos.ne', hd₁_pos.ne'] at htr_d ⊢; linarith
  have hd₀_eq : d₀ = (1 + q ^ 2) * q⁻¹ ^ 2 := by
    rw [← hd₁_eq, inv_pow, hq_sq]; field_simp [hd₀_pos.ne', hd₁_pos.ne']
  have hdiag_eq : Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] = densityQ q := by
    rw [densityQ_def, hd₀_eq, hd₁_eq]
  refine ⟨q, ⟨⟨hq_pos, hq_le⟩, ?_⟩, ?_⟩
  · rw [hψ_eq, psiQ_def, isUnitaryEquivFunctional_traceFunctional_iff]
    refine ⟨star U, ?_⟩; rw [Unitary.coe_star, star_star]
    calc Um * densityQ q * star Um = Um * (star Um * D * Um) * star Um := by rw [hconj, hdiag_eq]
      _ = (Um * star Um) * D * (Um * star Um) := by simp only [mul_assoc]
      _ = D := by rw [hU_ms, one_mul, mul_one]
  · rintro r ⟨⟨hr_pos, hr_le⟩, hr_eq⟩
    rw [hψ_eq, psiQ_def, isUnitaryEquivFunctional_traceFunctional_iff] at hr_eq
    obtain ⟨W, hW⟩ := hr_eq
    have hW_ms : (W : Matrix (Fin 2) (Fin 2) ℂ) * star (W : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp W.2
    have htr_D : D.trace = (densityQ q).trace := by
      have h1 := congrArg Matrix.trace hconj; rwa [hdiag_eq, trace_mul_cycle, hU_ms, one_mul] at h1
    have htr_Dr : D.trace = (densityQ r).trace := by
      have h1 := congrArg Matrix.trace hW; rw [trace_mul_cycle, hW_ms, one_mul] at h1; exact h1.symm
    have htr_formula : ∀ t : ℝ, 0 < t → ((densityQ t).trace).re = (t + t⁻¹) ^ 2 := fun t ht ↦ by
      simp only [densityQ_def, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_re, ofReal_re]; field_simp [ht.ne']; ring
    have hsq_eq : (r + r⁻¹) ^ 2 = (q + q⁻¹) ^ 2 := by
      rw [← htr_formula r hr_pos, ← htr_formula q hq_pos, htr_D.symm.trans htr_Dr]
    have hsum_eq : r + r⁻¹ = q + q⁻¹ := by
      have : 0 ≤ r + r⁻¹ := by positivity
      have : 0 ≤ q + q⁻¹ := by positivity
      nlinarith
    have hfac : (r - q) * (r * q - 1) = 0 := by
      have hmul := congrArg (· * (r * q)) hsum_eq
      field_simp [hr_pos.ne', hq_pos.ne'] at hmul; nlinarith
    rcases mul_eq_zero.mp hfac with hrq | hrq1
    · linarith
    · nlinarith

end M2QuantumSets

/-! ### Pauli matrices and automorphism groups of $(M_2(\mathbb{C}), \psi_q)$ -/

section M2Automorphisms

/-- The four Pauli matrices $\sigma_0, \sigma_1, \sigma_2, \sigma_3 \in M_2(\mathbb{C})$. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun i j ↦ if i = j then 1 else 0
  | 1 => Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  | 2 => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0
  | 3 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
theorem pauliMat_zero_def : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
theorem pauliMat_one_def : pauliMat 1 = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
theorem pauliMat_two_def : pauliMat 2 = Matrix.of ![![(0 : ℂ), -I], ![I, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]
theorem pauliMat_three_def : pauliMat 3 = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]

/-- Coordinates of a matrix $X \in M_2(\mathbb{C})$ in the Pauli basis. -/
noncomputable def pauliCoords (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  fun k ↦ (1 / 2 : ℂ) * (pauliMat k * X).trace
theorem pauliCoords_def (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) :
    pauliCoords X k = (1 / 2 : ℂ) * (pauliMat k * X).trace := by rfl

/-- Reconstruction of a $2 \times 2$ complex matrix from its four Pauli coordinates. -/
theorem sum_pauliCoords_smul_pauliMat (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k : Fin 4, pauliCoords X k • pauliMat k = X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pauliCoords, pauliMat, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  · ring
  · linear_combination (X 1 0 / 2 - X 0 1 / 2) * I_sq
  · linear_combination (-X 1 0 / 2 + X 0 1 / 2) * I_sq
  · ring

/-- Orthogonality of the Pauli basis: $\mathrm{Tr}(\sigma_k \sigma_l) = 2 \delta_{kl}$. -/
@[simp, grind =] theorem trace_pauliMat_mul_pauliMat (k l : Fin 4) :
    (pauliMat k * pauliMat l).trace = if k = l then 2 else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [pauliMat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp] theorem pauliCoords_sum_smul (x : Fin 4 → ℂ) (k : Fin 4) :
    pauliCoords (∑ l : Fin 4, x l • pauliMat l) k = x k := by
  simp only [pauliCoords, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul,
    trace_pauliMat_mul_pauliMat, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro l _ hl; simp [hl.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
private theorem tauCeti_pauli_eq_sum (v : Fin 3 → ℝ) :
    TauCeti.pauli v =
      (v 0 : ℂ) • pauliMat 1 + (v 1 : ℂ) • pauliMat 2 + (v 2 : ℂ) • pauliMat 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, pauliMat, sub_eq_add_neg]

/-- Every $\mathbb{C}$-$\ast$-algebra automorphism of $M_n(\mathbb{C})$ ($n \ge 1$) is conjugation
by a unitary matrix $U \in \mathrm{U}(n)$. -/
theorem exists_unitary_conj_of_starAlgEquiv {n : ℕ} [NeZero n]
    (π : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      π = Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U := by
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ π.toAlgEquiv
  let A : Matrix (Fin n) (Fin n) ℂ := u
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp ⟨u, rfl⟩
  have hA_inv : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = A⁻¹ := by
    calc (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hdet, mul_one]
      _ = A⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hπ : ∀ X : Matrix (Fin n) (Fin n) ℂ, π X = A * X * A⁻¹ := fun X ↦ by
    simpa [A, hA_inv] using hu X
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, (Aᴴ * A) * X = X * (Aᴴ * A) := fun X ↦ by
    have hX : A * Xᴴ * A⁻¹ = (A⁻¹)ᴴ * Xᴴ * Aᴴ := by
      simpa only [hπ, star_eq_conjTranspose, conjTranspose_mul, mul_assoc] using map_star π X
    have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hAh_inv : Aᴴ * (A⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hAinv_mul, conjTranspose_one]
    have hY' : (Aᴴ * A) * Xᴴ = Xᴴ * (Aᴴ * A) := by
      calc (Aᴴ * A) * Xᴴ = Aᴴ * (A * Xᴴ * A⁻¹) * A := by simp only [mul_assoc, hAinv_mul, mul_one]
        _ = Aᴴ * ((A⁻¹)ᴴ * Xᴴ * Aᴴ) * A := by rw [hX]
        _ = (Aᴴ * (A⁻¹)ᴴ) * Xᴴ * (Aᴴ * A) := by simp only [mul_assoc]
        _ = Xᴴ * (Aᴴ * A) := by rw [hAh_inv, one_mul]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc] using
      (congrArg Matrix.conjTranspose hY').symm
  have hcenter : Aᴴ * A ∈ Subalgebra.center ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    Subalgebra.mem_center_iff.mpr fun X ↦ (hcomm X).symm
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hcenter
  obtain ⟨c, hc⟩ := hcenter
  have hc_eq : Aᴴ * A = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
  have hPD : (Aᴴ * A).PosDef :=
    (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr <|
      (Matrix.isUnit_iff_isUnit_det _).mpr <| by
        rw [det_mul, det_conjTranspose]
        exact (isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet))).mul hdet
  have hc_pos : (0 : ℂ) < c := by simpa [hc_eq] using hPD.diag_pos (i := ⟨0, NeZero.pos n⟩)
  obtain ⟨hcre, hcim⟩ := Complex.pos_iff.mp hc_pos
  let r : ℝ := Real.sqrt c.re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hcre
  have hr_sq : ((r : ℂ) ^ 2) = c := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hcre.le]; exact Complex.ext rfl hcim
  let Umat : Matrix (Fin n) (Fin n) ℂ := ((r⁻¹ : ℝ) : ℂ) • A
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Umat, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def, conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hc_eq]
    have hinv : ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * c) = 1 := by
      rw [← hr_sq]
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hr']
    rw [hinv, one_smul]
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨Umat, hUmem⟩
  refine ⟨U, StarAlgEquiv.ext fun X ↦ ?_⟩
  rw [hπ X, Unitary.conjStarAlgAut_apply]
  let Um : Matrix (Fin n) (Fin n) ℂ := U
  have hU_sm : star Um * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hUstar : (star U : Matrix (Fin n) (Fin n) ℂ) = (r : ℂ) • A⁻¹ := by
    have hAeq : A = (r : ℂ) • Um := by
      change A = (r : ℂ) • (((r⁻¹ : ℝ) : ℂ) • A)
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    calc (star U : Matrix (Fin n) (Fin n) ℂ) = star Um * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hdet, mul_one]
      _ = star Um * (((r : ℂ) • Um) * A⁻¹) := by conv_lhs => enter [2, 1]; rw [hAeq]
      _ = (star Um * Um) * ((r : ℂ) • A⁻¹) := by
          simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (r : ℂ) • A⁻¹ := by rw [hU_sm, one_mul]
  rw [hUstar]
  change A * X * A⁻¹ = ((r⁻¹ : ℝ) : ℂ) • A * X * ((r : ℂ) • A⁻¹)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hr1 : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one]
  rw [mul_comm (r : ℂ), hr1, one_smul]

/-- Explicit $\mathrm{SO}(3)$ linear action on $M_2(\mathbb{C})$ in the Pauli basis. -/
noncomputable def pauliActionSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliCoords X 0 • pauliMat 0 +
    ∑ i : Fin 3, (∑ j : Fin 3, ((R.1 i j : ℝ) : ℂ) * pauliCoords X j.succ) • pauliMat i.succ
theorem pauliActionSO3_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliActionSO3 R X = pauliCoords X 0 • pauliMat 0 +
      ∑ i : Fin 3, (∑ j : Fin 3, ((R.1 i j : ℝ) : ℂ) * pauliCoords X j.succ) • pauliMat i.succ := by
  rfl
@[simp, grind =] theorem pauliActionSO3_pauliSum (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x₀ x₁ x₂ x₃ : ℂ) :
    pauliActionSO3 R (x₀ • pauliMat 0 + x₁ • pauliMat 1 + x₂ • pauliMat 2 + x₃ • pauliMat 3) =
      x₀ • pauliMat 0 +
        ((R.1 0 0 : ℂ) * x₁ + (R.1 0 1 : ℂ) * x₂ + (R.1 0 2 : ℂ) * x₃) • pauliMat 1 +
        ((R.1 1 0 : ℂ) * x₁ + (R.1 1 1 : ℂ) * x₂ + (R.1 1 2 : ℂ) * x₃) • pauliMat 2 +
        ((R.1 2 0 : ℂ) * x₁ + (R.1 2 1 : ℂ) * x₂ + (R.1 2 2 : ℂ) * x₃) • pauliMat 3 := by
  have hsum : x₀ • pauliMat 0 + x₁ • pauliMat 1 + x₂ • pauliMat 2 + x₃ • pauliMat 3 =
      ∑ l : Fin 4, ![x₀, x₁, x₂, x₃] l • pauliMat l := by simp [Fin.sum_univ_four, add_assoc]
  rw [pauliActionSO3_def, hsum]; simp only [pauliCoords_sum_smul, Fin.sum_univ_three]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [hs0, hs1, hs2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_assoc]
private theorem conjStarAlgAut_eq_pauliActionSO3 (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) U X =
      pauliActionSO3 (TauCeti.pauliRotationHom U) X := by
  have hσ0 : Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) U (pauliMat 0) = pauliMat 0 := by
    rw [pauliMat_zero_def, map_one]
  have hσk : ∀ j : Fin 3,
      Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) U (pauliMat j.succ) =
        ∑ i : Fin 3, (((TauCeti.pauliRotationHom U).1 i j : ℝ) : ℂ) • pauliMat i.succ := fun j ↦ by
    have hv := TauCeti.pauli_pauliRotation_mulVec U (Pi.single j (1 : ℝ))
    have hmul : TauCeti.pauliRotation U *ᵥ Pi.single j (1 : ℝ) =
        fun i ↦ (TauCeti.pauliRotationHom U).1 i j := by ext i; simp
    have hsrc : TauCeti.pauli (Pi.single j (1 : ℝ)) = pauliMat j.succ := by
      rw [tauCeti_pauli_eq_sum]; fin_cases j <;> simp
    rw [hmul, hsrc, tauCeti_pauli_eq_sum] at hv
    rw [Unitary.conjStarAlgAut_apply, ← hv]; simp [Fin.sum_univ_three, add_assoc]
  conv_lhs => rw [← sum_pauliCoords_smul_pauliMat X]
  rw [Fin.sum_univ_succ, map_add, map_smul, hσ0, map_sum]
  simp_rw [map_smul, hσk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, pauliActionSO3_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
private theorem exists_unitary_pauliRotationHom_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, TauCeti.pauliRotationHom U = R := by
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective R
  exact ⟨Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g,
    Subtype.ext (by simpa [TauCeti.SU2.coe_toSO3] using congrArg Subtype.val hg)⟩
private noncomputable def so3ToQuantumSetAutTau :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) tauM2 where
  toFun R :=
    ⟨Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ)
        (exists_unitary_pauliRotationHom_eq R).choose, by
      rw [mem_quantumSetAut_iff_isQuantumSetIso, isQuantumSetIso_iff_forall]
      intro X; simp only [tauM2_eq_two_smul_trace, Unitary.conjStarAlgAut_apply]
      rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]⟩
  map_one' := Subtype.ext (StarAlgEquiv.ext fun X ↦ by
    change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) _ X = X
    rw [conjStarAlgAut_eq_pauliActionSO3, (exists_unitary_pauliRotationHom_eq 1).choose_spec,
      ← TauCeti.pauliRotationHom.map_one, ← conjStarAlgAut_eq_pauliActionSO3]; simp)
  map_mul' R₁ R₂ := Subtype.ext (StarAlgEquiv.ext fun X ↦ by
    let U₁ := (exists_unitary_pauliRotationHom_eq R₁).choose
    let U₂ := (exists_unitary_pauliRotationHom_eq R₂).choose
    have hU12 : TauCeti.pauliRotationHom (exists_unitary_pauliRotationHom_eq (R₁ * R₂)).choose =
        TauCeti.pauliRotationHom (U₁ * U₂) := by
      rw [map_mul, (exists_unitary_pauliRotationHom_eq R₁).choose_spec,
        (exists_unitary_pauliRotationHom_eq R₂).choose_spec,
        (exists_unitary_pauliRotationHom_eq (R₁ * R₂)).choose_spec]
    change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) _ X =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) U₁
        (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) U₂ X)
    rw [conjStarAlgAut_eq_pauliActionSO3, hU12, ← conjStarAlgAut_eq_pauliActionSO3,
      Unitary.conjStarAlgAut_mul_apply])
private theorem so3ToQuantumSetAutTau_apply
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (so3ToQuantumSetAutTau R).1 X = pauliActionSO3 R X := by
  change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) _ X = _
  rw [conjStarAlgAut_eq_pauliActionSO3, (exists_unitary_pauliRotationHom_eq R).choose_spec]

/-- Group isomorphism $\mathrm{Aut}(M_2(\mathbb{C}), \tau) \simeq \mathrm{SO}(3)$ matching
`QuantumGraph.pauliActionSO3`. -/
noncomputable def quantumSetAutTauEquivSO3 :
    QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) tauM2 ≃* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (MulEquiv.ofBijective so3ToQuantumSetAutTau <| by
    refine ⟨fun R₁ R₂ h ↦ ?_, fun π ↦ ?_⟩
    · ext i j
      have hact : pauliActionSO3 R₁ (pauliMat j.succ) = pauliActionSO3 R₂ (pauliMat j.succ) := by
        rw [← so3ToQuantumSetAutTau_apply, ← so3ToQuantumSetAutTau_apply, h]
      have hcoord : ∀ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (pauliCoords (pauliActionSO3 R (pauliMat j.succ)) i.succ).re = R.1 i j := fun R ↦ by
        let w : Fin 4 → ℂ := fun l ↦ if l = j.succ then 1 else 0
        have hp : pauliMat j.succ = ∑ l : Fin 4, w l • pauliMat l := by
          rw [Finset.sum_eq_single j.succ]
          · simp [w]
          · intro l _ hl; simp [w, hl]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        let v : Fin 4 → ℂ := Fin.cases (motive := fun _ ↦ ℂ) 0 (fun k : Fin 3 ↦ (R.1 k j : ℂ))
        have hactR : pauliActionSO3 R (pauliMat j.succ) = ∑ l : Fin 4, v l • pauliMat l := by
          rw [pauliActionSO3_def]
          have hpc0 : pauliCoords (pauliMat j.succ) 0 = 0 := by
            rw [hp, pauliCoords_sum_smul]; simp [w, (Fin.succ_ne_zero j).symm]
          have hpcs : ∀ l : Fin 3, pauliCoords (pauliMat j.succ) l.succ =
              if l = j then 1 else 0 := fun l ↦ by rw [hp, pauliCoords_sum_smul]; simp [w]
          rw [hpc0, zero_smul, zero_add,
            Fin.sum_univ_succ (f := fun l : Fin 4 ↦ v l • pauliMat l)]
          simp only [v, Fin.cases_zero, zero_smul, zero_add, Fin.cases_succ]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; simp_rw [hpcs]
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [hl]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hactR, pauliCoords_sum_smul]; simp [v]
      have hj := congrArg (fun M ↦ (pauliCoords M i.succ).re) hact
      rwa [hcoord R₁, hcoord R₂] at hj
    · obtain ⟨U, hU⟩ := exists_unitary_conj_of_starAlgEquiv π.1
      refine ⟨TauCeti.pauliRotationHom U, Subtype.ext (StarAlgEquiv.ext fun X ↦ ?_)⟩
      rw [so3ToQuantumSetAutTau_apply, ← conjStarAlgAut_eq_pauliActionSO3 U X, ← hU]).symm
@[simp, grind =] theorem quantumSetAutTauEquivSO3_symm_apply
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((quantumSetAutTauEquivSO3.symm R :
        QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) tauM2).1) X = pauliActionSO3 R X :=
  so3ToQuantumSetAutTau_apply R X
/-- Action of an automorphism $\pi \in \mathrm{Aut}(M_2(\mathbb{C}), \tau)$ in the Pauli basis. -/
@[grind =] theorem quantumSetAutTau_apply
    (π : QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) tauM2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    π.1 X = pauliActionSO3 (quantumSetAutTauEquivSO3 π) X := by
  have h := quantumSetAutTauEquivSO3_symm_apply (quantumSetAutTauEquivSO3 π) X
  rw [MulEquiv.symm_apply_apply] at h; exact h

/-- Explicit $\mathrm{SO}(2)$ linear action on $M_2(\mathbb{C})$ in the Pauli basis. -/
noncomputable def pauliActionSO2 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliCoords X 0 • pauliMat 0 +
    ((R.1 0 0 : ℂ) * pauliCoords X 1 + (R.1 0 1 : ℂ) * pauliCoords X 2) • pauliMat 1 +
    ((R.1 1 0 : ℂ) * pauliCoords X 1 + (R.1 1 1 : ℂ) * pauliCoords X 2) • pauliMat 2 +
    pauliCoords X 3 • pauliMat 3
theorem pauliActionSO2_def (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliActionSO2 R X = pauliCoords X 0 • pauliMat 0 +
      ((R.1 0 0 : ℂ) * pauliCoords X 1 + (R.1 0 1 : ℂ) * pauliCoords X 2) • pauliMat 1 +
      ((R.1 1 0 : ℂ) * pauliCoords X 1 + (R.1 1 1 : ℂ) * pauliCoords X 2) • pauliMat 2 +
      pauliCoords X 3 • pauliMat 3 := by rfl
@[simp, grind =] theorem pauliActionSO2_pauliSum (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (x₀ x₁ x₂ x₃ : ℂ) :
    pauliActionSO2 R (x₀ • pauliMat 0 + x₁ • pauliMat 1 + x₂ • pauliMat 2 + x₃ • pauliMat 3) =
      x₀ • pauliMat 0 +
        ((R.1 0 0 : ℂ) * x₁ + (R.1 0 1 : ℂ) * x₂) • pauliMat 1 +
        ((R.1 1 0 : ℂ) * x₁ + (R.1 1 1 : ℂ) * x₂) • pauliMat 2 +
        x₃ • pauliMat 3 := by
  have hsum : x₀ • pauliMat 0 + x₁ • pauliMat 1 + x₂ • pauliMat 2 + x₃ • pauliMat 3 =
      ∑ l : Fin 4, ![x₀, x₁, x₂, x₃] l • pauliMat l := by simp [Fin.sum_univ_four, add_assoc]
  rw [pauliActionSO2_def, hsum]
  simp only [pauliCoords_sum_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
private noncomputable def so2DiagUnitary (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![((R.1 0 0 : ℂ) + (R.1 0 1 : ℂ) * I), (1 : ℂ)], by
    have hR := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
        star_apply, Complex.star_def, one_apply_eq, Fin.mk_zero, ↓reduceIte, zero_ne_one,
        Matrix.cons_val_zero, map_add, map_mul, conj_ofReal, conj_I, zero_mul, add_zero]
      have hnormC : (R.1 0 0 : ℂ) ^ 2 + (R.1 0 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hR.2.2
      linear_combination hnormC - (R.1 0 1 : ℂ) ^ 2 * I_sq
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]⟩
private theorem conjStarAlgAut_so2DiagUnitary_eq_pauliActionSO2
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) X =
      pauliActionSO2 R X := by
  have hR := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have h10 : R.1 1 0 = -R.1 0 1 := by linarith [hR.2.1]
  have h00 : (so2DiagUnitary R : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (R.1 0 0 : ℂ) + (R.1 0 1 : ℂ) * I := by simp [so2DiagUnitary]
  have h01 : (so2DiagUnitary R : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by simp [so2DiagUnitary]
  have h10u : (so2DiagUnitary R : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp [so2DiagUnitary]
  have h11u : (so2DiagUnitary R : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by simp [so2DiagUnitary]
  have hconj_norm :
      ((R.1 0 0 : ℂ) + (R.1 0 1 : ℂ) * I) * ((R.1 0 0 : ℂ) - (R.1 0 1 : ℂ) * I) = 1 := by
    have hnormC : (R.1 0 0 : ℂ) ^ 2 + (R.1 0 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hR.2.2
    linear_combination hnormC - (R.1 0 1 : ℂ) ^ 2 * I_sq
  have hσ0 : Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) (pauliMat 0) =
      pauliActionSO2 R (pauliMat 0) := by
    rw [pauliMat_zero_def, map_one, ← pauliMat_zero_def]
    simpa using (pauliActionSO2_pauliSum R 1 0 0 0).symm
  have hσ1 : Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) (pauliMat 1) =
      pauliActionSO2 R (pauliMat 1) := by
    have h1 := pauliActionSO2_pauliSum R 0 1 0 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_one, mul_zero] at h1
    rw [h1, h10]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10u,
        h11u, pauliMat, star_apply]
  have hσ2 : Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) (pauliMat 2) =
      pauliActionSO2 R (pauliMat 2) := by
    have h2 := pauliActionSO2_pauliSum R 0 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_one, mul_zero] at h2
    rw [h2, hR.1.symm]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10u,
        h11u, pauliMat, star_apply] <;> linear_combination -(R.1 0 1 : ℂ) * I_sq
  have hσ3 : Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) (pauliMat 3) =
      pauliActionSO2 R (pauliMat 3) := by
    have h3 := pauliActionSO2_pauliSum R 0 0 0 1
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at h3
    rw [h3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10u,
        h11u, pauliMat, star_apply]
    simpa [sub_eq_add_neg] using hconj_norm
  have hadd : ∀ Y Z, pauliActionSO2 R (Y + Z) = pauliActionSO2 R Y + pauliActionSO2 R Z := by
    intro Y Z
    have hpc : ∀ k, pauliCoords (Y + Z) k = pauliCoords Y k + pauliCoords Z k := fun k ↦ by
      simp [pauliCoords, mul_add, trace_add]
    simp only [pauliActionSO2_def, hpc, mul_add, add_smul]; abel
  have hsmul : ∀ (c : ℂ) Y, pauliActionSO2 R (c • Y) = c • pauliActionSO2 R Y := fun c Y ↦ by
    have hpc : ∀ k, pauliCoords (c • Y) k = c * pauliCoords Y k := fun k ↦ by
      simp [pauliCoords, trace_smul]; ring
    simp only [pauliActionSO2_def, hpc, smul_add, smul_smul]
    congr 1; congr 1
    · congr 1; congr 1; ring
    · congr 1; ring
  conv_lhs => rw [← sum_pauliCoords_smul_pauliMat X]
  conv_rhs => rw [← sum_pauliCoords_smul_pauliMat X]
  simp only [Fin.sum_univ_four, map_add, map_smul, hσ0, hσ1, hσ2, hσ3, hadd, hsmul]
private noncomputable def so2ToQuantumSetAutPsiQ (q : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ →*
      QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) (psiQ q) where
  toFun R :=
    ⟨Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R), by
      rw [mem_quantumSetAut_iff_isQuantumSetIso, isQuantumSetIso_iff_forall]; intro X
      let Um : Matrix (Fin 2) (Fin 2) ℂ := so2DiagUnitary R
      have hcomm : densityQ q * Um = Um * densityQ q := by
        rw [densityQ_def]; simp only [Um, so2DiagUnitary, diagonal_mul_diagonal]
        congr 1; ext i; fin_cases i <;> simp [mul_comm]
      have hsm : star Um * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp (so2DiagUnitary R).2
      simp only [psiQ_def, traceFunctional_apply, Unitary.conjStarAlgAut_apply]
      calc (densityQ q * (Um * X * star Um)).trace
          = (((densityQ q * Um) * X) * star Um).trace := by simp only [mul_assoc]
        _ = (star Um * (densityQ q * Um) * X).trace := trace_mul_cycle _ _ _
        _ = (densityQ q * X).trace := by rw [hcomm, ← mul_assoc, hsm, one_mul]⟩
  map_one' := Subtype.ext (StarAlgEquiv.ext fun X ↦ by
    have h1 : so2DiagUnitary 1 = 1 :=
      Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [so2DiagUnitary])
    change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary 1) X = X
    rw [h1, map_one]; rfl)
  map_mul' R₁ R₂ := Subtype.ext (StarAlgEquiv.ext fun X ↦ by
    have hmul : so2DiagUnitary (R₁ * R₂) = so2DiagUnitary R₁ * so2DiagUnitary R₂ := by
      have hR₂ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R₂.2
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
      · simp only [so2DiagUnitary, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.diagonal_apply, Fin.isValue, Fin.mk_zero, ↓reduceIte, zero_ne_one, one_ne_zero,
          Matrix.cons_val_zero, mul_zero, add_zero]
        have h10 : R₂.1 1 0 = -R₂.1 0 1 := by linarith [hR₂.2.1]
        rw [h10, hR₂.1.symm]; push_cast
        linear_combination -(R₁.1 0 1 : ℂ) * (R₂.1 0 1 : ℂ) * I_sq
      all_goals simp [so2DiagUnitary, Matrix.mul_apply, Fin.sum_univ_two]
    change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary (R₁ * R₂)) X =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R₁)
        (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R₂) X)
    rw [hmul, Unitary.conjStarAlgAut_mul_apply])
private theorem so2ToQuantumSetAutPsiQ_apply (q : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (so2ToQuantumSetAutPsiQ q R).1 X = pauliActionSO2 R X :=
  conjStarAlgAut_so2DiagUnitary_eq_pauliActionSO2 R X

/-- Group isomorphism $\mathrm{Aut}(M_2(\mathbb{C}), \psi_q) \simeq \mathrm{SO}(2)$ for
$q \in (0, 1)$, matching `QuantumGraph.pauliActionSO2`. -/
noncomputable def quantumSetAutPsiQEquivSO2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) (psiQ q) ≃*
      Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  (MulEquiv.ofBijective (so2ToQuantumSetAutPsiQ q) <| by
    refine ⟨fun R₁ R₂ h ↦ ?_, fun π ↦ ?_⟩
    · have hR₁ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R₁.2
      have hR₂ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R₂.2
      have h1 : pauliActionSO2 R₁ (pauliMat 1) = pauliActionSO2 R₂ (pauliMat 1) := by
        rw [← so2ToQuantumSetAutPsiQ_apply q, ← so2ToQuantumSetAutPsiQ_apply q, h]
      have h1a := pauliActionSO2_pauliSum R₁ 0 1 0 0
      have h1b := pauliActionSO2_pauliSum R₂ 0 1 0 0
      simp only [zero_smul, zero_add, add_zero, one_smul, mul_one, mul_zero] at h1a h1b
      rw [h1a, h1b] at h1
      have hsum_c : ∀ a b : ℂ, a • pauliMat 1 + b • pauliMat 2 =
          ∑ l : Fin 4, ![0, a, b, 0] l • pauliMat l := fun a b ↦ by simp [Fin.sum_univ_four]
      have hc1 : R₁.1 0 0 = R₂.1 0 0 := by
        have hc := congrArg (fun M ↦ (pauliCoords M 1).re) h1
        rw [hsum_c, hsum_c, pauliCoords_sum_smul, pauliCoords_sum_smul] at hc; simpa using hc
      have hc2 : R₁.1 1 0 = R₂.1 1 0 := by
        have hc := congrArg (fun M ↦ (pauliCoords M 2).re) h1
        rw [hsum_c, hsum_c, pauliCoords_sum_smul, pauliCoords_sum_smul] at hc; simpa using hc
      ext i j; fin_cases i <;> fin_cases j
      · exact hc1
      · change R₁.1 0 1 = R₂.1 0 1; linarith [hR₁.2.1, hR₂.2.1, hc2]
      · exact hc2
      · change R₁.1 1 1 = R₂.1 1 1; linarith [hR₁.1, hR₂.1, hc1]
    · obtain ⟨U, hU⟩ := exists_unitary_conj_of_starAlgEquiv π.1
      let Um : Matrix (Fin 2) (Fin 2) ℂ := U
      have hU_ms : Um * star Um = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      have hU_comm : Um * densityQ q = densityQ q * Um := by
        have hconjD : star Um * densityQ q * Um = densityQ q :=
          traceFunctional_injective (LinearMap.ext fun X ↦ by
            have h := (mem_quantumSetAut_iff_isQuantumSetIso.mp π.2).apply X
            simp only [psiQ_def, hU, Unitary.conjStarAlgAut_apply, traceFunctional_apply] at h ⊢
            calc (star Um * densityQ q * Um * X).trace
                = (star Um * (densityQ q * Um) * X).trace := by simp only [mul_assoc]
              _ = ((densityQ q * Um) * X * star Um).trace := (trace_mul_cycle _ _ _).symm
              _ = (densityQ q * (Um * X * star Um)).trace := by simp only [mul_assoc]
              _ = (densityQ q * X).trace := h)
        calc Um * densityQ q = Um * (star Um * densityQ q * Um) := by rw [hconjD]
          _ = densityQ q * Um := by rw [← mul_assoc, ← mul_assoc, hU_ms, one_mul]
      have hdiag_ne : densityQ q 0 0 ≠ densityQ q 1 1 := fun heq ↦ by
        simp only [densityQ_apply_zero_zero, densityQ_apply_one_one] at heq
        have hre : (1 + q ^ 2) * q⁻¹ ^ 2 = 1 + q ^ 2 := Complex.ofReal_injective heq
        have hpos : 0 < 1 + q ^ 2 := by positivity
        have hqinv : q⁻¹ ^ 2 = 1 := by nlinarith
        have h1 : q ^ 2 * q⁻¹ ^ 2 = 1 := by field_simp [hq0.ne']
        nlinarith
      have hU01 : Um 0 1 = 0 := by
        have h := congrFun (congrFun hU_comm 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, densityQ_apply_zero_zero,
          densityQ_apply_zero_one, densityQ_apply_one_one, mul_zero, zero_mul, add_zero,
          zero_add] at h
        have h0 : (densityQ q 0 0 - densityQ q 1 1) * Um 0 1 = 0 := by
          simp only [densityQ_apply_zero_zero, densityQ_apply_one_one]; linear_combination -h
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hdiag_ne)
      have hU10 : Um 1 0 = 0 := by
        have h := congrFun (congrFun hU_comm 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, densityQ_apply_zero_zero,
          densityQ_apply_one_zero, densityQ_apply_one_one, mul_zero, zero_mul, add_zero,
          zero_add] at h
        have h0 : (densityQ q 0 0 - densityQ q 1 1) * Um 1 0 = 0 := by
          simp only [densityQ_apply_zero_zero, densityQ_apply_one_one]; linear_combination h
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hdiag_ne)
      have hnorm0 : Um 0 0 * star (Um 0 0) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hU01, star_apply] using
          congrFun (congrFun hU_ms 0) 0
      have hnorm1 : Um 1 1 * star (Um 1 1) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, hU10, star_apply] using
          congrFun (congrFun hU_ms 1) 1
      let lam : ℂ := Um 0 0 * star (Um 1 1)
      have hlam_norm : lam.re ^ 2 + lam.im ^ 2 = 1 := by
        have h1 : lam * star lam = 1 := by
          simp only [lam, star_mul, star_star]
          linear_combination (Um 1 1 * star (Um 1 1)) * hnorm0 + hnorm1
        have hre := congrArg Complex.re h1
        simp only [Complex.star_def, mul_re, conj_re, conj_im, one_re] at hre; nlinarith
      let R : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨Matrix.of ![![lam.re, lam.im], ![-lam.im, lam.re]], by
          rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
          exact ⟨by simp, by simp, by simpa using hlam_norm⟩⟩
      refine ⟨R, Subtype.ext (StarAlgEquiv.ext fun X ↦ ?_)⟩
      change Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) (so2DiagUnitary R) X = π.1 X
      rw [hU]
      have hU_eq : Um = Um 1 1 • (so2DiagUnitary R : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j
        · change Um 0 0 = Um 1 1 * ((lam.re : ℂ) + (lam.im : ℂ) * I)
          rw [show (lam.re : ℂ) + (lam.im : ℂ) * I = lam by apply Complex.ext <;> simp]
          calc Um 0 0 = Um 0 0 * (Um 1 1 * star (Um 1 1)) := by rw [hnorm1, mul_one]
            _ = Um 1 1 * lam := by simp only [lam]; ring
        all_goals simp [so2DiagUnitary, hU01, hU10]
      exact (DFunLike.congr_fun
        ((Unitary.conjStarAlgAut_ext_iff (S := ℂ) U (so2DiagUnitary R)).mpr ⟨Um 1 1, hU_eq⟩)
        X).symm).symm
@[simp, grind =] theorem quantumSetAutPsiQEquivSO2_symm_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (((quantumSetAutPsiQEquivSO2 hq0 hq1).symm R :
        QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) (psiQ q)).1) X = pauliActionSO2 R X :=
  so2ToQuantumSetAutPsiQ_apply q R X
/-- Action of an automorphism $\pi \in \mathrm{Aut}(M_2(\mathbb{C}), \psi_q)$ in the Pauli basis. -/
@[grind =] theorem quantumSetAutPsiQ_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (π : QuantumSetAut (Matrix (Fin 2) (Fin 2) ℂ) (psiQ q)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    π.1 X = pauliActionSO2 (quantumSetAutPsiQEquivSO2 hq0 hq1 π) X := by
  simpa using quantumSetAutPsiQEquivSO2_symm_apply hq0 hq1 (quantumSetAutPsiQEquivSO2 hq0 hq1 π) X
end M2Automorphisms

/-- The tracial functional $\tau = 2\mathrm{Tr}$ is a faithful positive functional on $M_2$. -/
theorem tauM2_isFaithfulPosFunctional : IsFaithfulPosFunctional tauM2 :=
  tauM2_def ▸ psiQ_isFaithfulPosFunctional one_pos

/-- Concrete counterexample on $M_2(\mathbb{C})$ showing that $(1^2) \cdot \tau = \tau$ is a
quantum set ($m m^\ast = \mathrm{Id}_2$), yet $\tau$ is not a $1$-form because
$\tau(1) = 4 \neq 1$. -/
theorem not_isDeltaForm_tauM2_one :
    IsQuantumSet (((1 ^ 2 : ℝ) : ℂ) • tauM2) ∧
      ¬ IsDeltaForm tauM2 tauM2_isFaithfulPosFunctional 1 := by
  refine ⟨by simpa [tauM2_def] using psiQ_isQuantumSet one_pos, fun h ↦ ?_⟩
  rw [isDeltaForm_def] at h
  have h1 : tauM2 1 = 1 := h.2.1
  rw [tauM2_eq_two_smul_trace] at h1
  norm_num [Matrix.trace_one] at h1

end Papers.arxiv_2507_15534
