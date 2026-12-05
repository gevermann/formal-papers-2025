module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19943.NonphysicalPartners

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Resonant Hierarchy of Jaynes-Cummings Hamiltonians

This module formalizes the resonant Jaynes-Cummings and anti-Jaynes-Cummings hierarchies, their
shape-invariant Dirac-oscillator decompositions, telescoping `k`-step intertwining operators,
exact `2k`-dimensional lost-state kernels, nonphysical endpoint coalescence, and the missing
`+ k I` shift counterexample in the printed excitation-number decomposition, under standard Lean
axioms.

## Main declarations

* `resonantJCSchwartzOp`, `resonantJCSmoothOp`: the resonant hierarchy Hamiltonians
  `H_JC^k = H_JC(λ √k, λ) + k I` on `SpinorSchwartz` and `SpinorSmooth Ω`.
* `resonantIntertwinerSchwartz`, `resonantIntertwinerSmooth`,
  `resonantAdjointIntertwinerSchwartz`, `resonantAdjointIntertwinerSmooth`:
  the triangular step intertwiners `L_k = (-a⁺, √k - √(k-1); 0, -a⁺)` and their `L²` formal
  adjoints `L_k⁺`, with intertwining `L_k H_JC^k = H_JC^{k-1} L_k` for all `λ ∈ ℂ` and `k ≥ 1`.
* `diracHOSchwartzOp`, `diracHOSmoothOp`: the Dirac-type harmonic-oscillator hierarchy
  `H_HO^k = (√k, a⁻; a⁺, -√k)` satisfying `(H_HO^k)² = N_e + k I`,
  `H_JC^k = N_e + k I + λ H_HO^k`, and `L_k H_HO^k = H_HO^{k-1} L_k`.
* `resonantJCPrintedEq64SchwartzOp`, `erratum_eq64_missing_shift`,
  `erratum_eq64_fails_intertwine`: counterexamples showing that `N_e + λ H_HO^k` omits `+ k I` and
  fails the step intertwining relation for every `λ ∈ ℂ` and `k ≥ 1`.
* `resonantCompIntertwinerSchwartz`, `resonantCompAdjointSchwartz`,
  `resonantCompIntertwinerSchwartz_eq_matOpCLM`, `resonantCompAdjointSchwartz_eq_matOpCLM`,
  `ker_resonantCompIntertwinerSchwartz_eq_bot`, `finrank_ker_resonantCompAdjointSchwartz`:
  the composed `k`-step intertwiners `L_1 ⋯ L_k` and `L_k⁺ ⋯ L_1⁺`, their closed-form telescoping
  operator matrices, injectivity of `L_1 ⋯ L_k`, and `dim ker(L_k⁺ ⋯ L_1⁺) = 2k`.
* `resonantAJCSchwartzOp`, `diracAHOSchwartzOp`, `resonantAJCIntertwinerSchwartz`:
  the anti-Jaynes-Cummings resonant hierarchy at `δ = -λ √k`.
* `resonant_nonphys_endpoint_coalescence`, `resonant_nonphys_distinct_below_endpoint`,
  `fig4_resonant_benchmark_3_1`: nonphysical eigenvalue coalescence at `-k` and concrete spectral
  verification at `(δ = 3, λ = 1, k = 9)`.

## Source correspondence

* Section 6 (`25_JC_13august_arxiv_V2.tex`, lines 1342–1406, `arXiv:2504.19943v2`):
  * Eq (6.1) (lines 1349–1357): `resonantJCSchwartzOp`, `resonantJCSmoothOp`,
    `resonantJCSchwartzOp_zero`, `resonantJCSchwartzOp_eq_matOpCLM`.
  * Eqs (6.2)–(6.3) (`\label{int2}`, lines 1360–1371):
    `resonantIntertwinerSchwartz`, `resonantIntertwinerSmooth`,
    `resonantIntertwinerSchwartz_eq_neg_nonphysIntertwiner1Schwartz`,
    `resonantIntertwinerSchwartz_comp_resonantJCSchwartzOp`,
    `resonantIntertwinerSmooth_comp_resonantJCSmoothOp`,
    `inner_toSpinorLp_resonantIntertwiner`,
    `resonantJCSchwartzOp_comp_resonantAdjointIntertwinerSchwartz`.
  * Multi-step hierarchy and `2k` lost states (lines 1345–1348, 1372):
    `resonantCompIntertwinerSchwartz`, `resonantCompAdjointSchwartz`,
    `resonantCompIntertwinerSchwartz_eq_matOpCLM`, `resonantCompAdjointSchwartz_eq_matOpCLM`,
    `resonantCompIntertwinerSchwartz_comp_resonantJCSchwartzOp`,
    `ker_resonantCompIntertwinerSchwartz_eq_bot`, `finrank_ker_resonantCompAdjointSchwartz`,
    `resonantJCSchwartzOp_physGroundSchwartz`, `resonantJCSchwartzOp_physStateSchwartz`.
  * Eqs (6.4)–(6.5) and Dirac hierarchy (lines 1373–1395):
    `diracHOSchwartzOp`, `diracHOSmoothOp`,
    `resonantJCSchwartzOp_eq_excitationNumber_add_diracHO`,
    `diracHOSchwartzOp_sq`, `resonantIntertwinerSchwartz_comp_diracHOSchwartzOp`.
  * Anti-JC resonant hierarchy (line 1395): `resonantAJCSchwartzOp`, `diracAHOSchwartzOp`,
    `resonantAJCIntertwinerSchwartz`, `resonantAJCSchwartzOp_eq_excitationNumber_add_diracAHO`,
    `diracAHOSchwartzOp_sq`, `resonantAJCIntertwinerSchwartz_comp_resonantAJCSchwartzOp`.
  * Figure 5 (`\label{f8}`, lines 1358, 1398–1406): `resonant_nonphys_endpoint_coalescence`,
    `resonant_nonphys_distinct_below_endpoint`, `fig4_resonant_benchmark_3_1`.

## Formalization Notes

* Eq (6.4) (lines 1373–1388 of `arXiv:2504.19943v2`): the displayed equation writes
  `H_JC^k = N_e + λ H_HO^k`, omitting the scalar shift `+ k I` present in the definition Eq (6.1).
  Without `+ k I`, the operator differs from `H_JC^k` by `k I` for all `k ≥ 1`
  (`erratum_eq64_missing_shift`) and fails the intertwining identity Eq (6.3)
  (`erratum_eq64_fails_intertwine`). Adding `+ k I` restores the identity
  `H_JC^k = N_e + k I + λ H_HO^k = (H_HO^k)² + λ H_HO^k`
  (`resonantJCSchwartzOp_eq_excitationNumber_add_diracHO`).
-/

public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Parametric Dirac-Oscillator Operator Algebra -/

section ParametricDiracAlgebra

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [IsTopologicalAddGroup V]
  [Module ℂ V] [ContinuousConstSMul ℂ V]

private def paramDiracOp (A C : V →L[ℂ] V) (m : ℝ) : (Fin 2 → V) →L[ℂ] (Fin 2 → V) :=
  matOpCLM (mat2 ((m : ℂ) • ContinuousLinearMap.id ℂ V) A
    C (-(m : ℂ) • ContinuousLinearMap.id ℂ V))

private def negUpperTriOp (C : V →L[ℂ] V) (c : ℝ) : (Fin 2 → V) →L[ℂ] (Fin 2 → V) :=
  matOpCLM (mat2 (-C) ((c : ℂ) • ContinuousLinearMap.id ℂ V) 0 (-C))

private def negLowerTriOp (A : V →L[ℂ] V) (c : ℝ) : (Fin 2 → V) →L[ℂ] (Fin 2 → V) :=
  matOpCLM (mat2 (-A) 0 ((c : ℂ) • ContinuousLinearMap.id ℂ V) (-A))

private lemma paramDiracOp_sq (A C : V →L[ℂ] V) (m : ℝ) :
    paramDiracOp A C m ^ 2 =
      matOpCLM (mat2 (A.comp C) 0 0 (C.comp A)) +
        ((m ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → V) := by
  have hid : (ContinuousLinearMap.id ℂ V : V →L[ℂ] V) = 1 := rfl
  rw [sq, show paramDiracOp A C m * paramDiracOp A C m =
      (paramDiracOp A C m).comp (paramDiracOp A C m) from rfl,
    paramDiracOp, matOpCLM_mul, ← matOpCLM_one, ← matOpCLM_smul, ← matOpCLM_add]
  congr 1
  rw [mat2_mul, ← mat2_one_eq, mat2_smul, mat2_add]
  apply mat2_ext
  · dsimp only [mat2_00]
    rw [hid, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
      show A * C = A.comp C from rfl, add_comm]
    push_cast
    rw [sq]
  · dsimp only [mat2_01]
    rw [hid, neg_smul, Algebra.smul_mul_assoc, one_mul, mul_neg, Algebra.mul_smul_comm, mul_one,
      add_neg_cancel, smul_zero, add_zero]
  · dsimp only [mat2_10]
    rw [hid, neg_smul, Algebra.mul_smul_comm, mul_one, neg_mul, Algebra.smul_mul_assoc, one_mul,
      add_neg_cancel, smul_zero, add_zero]
  · dsimp only [mat2_11]
    rw [hid, neg_smul, neg_mul, mul_neg, neg_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, smul_smul, show C * A = C.comp A from rfl]
    push_cast
    rw [sq]

private lemma negUpperTriOp_comp_paramDiracOp (A C : V →L[ℂ] V)
    (hcomm : A.comp C - C.comp A = ContinuousLinearMap.id ℂ V)
    {m m' : ℝ} (hm : m ^ 2 - m' ^ 2 = 1) :
    (negUpperTriOp C (m - m')).comp (paramDiracOp A C m) =
      (paramDiracOp A C m').comp (negUpperTriOp C (m - m')) := by
  have hid : (ContinuousLinearMap.id ℂ V : V →L[ℂ] V) = 1 := rfl
  have hac : A * C = C * A + 1 := sub_eq_iff_eq_add'.mp hcomm
  have hscalar : -(((m - m' : ℝ) : ℂ) * (m : ℂ)) = (m' : ℂ) * ((m - m' : ℝ) : ℂ) - 1 := by
    have hr : -((m - m') * m) = m' * (m - m') - 1 := by linear_combination -hm
    exact_mod_cast hr
  rw [negUpperTriOp, paramDiracOp, paramDiracOp, matOpCLM_mul, matOpCLM_mul]
  congr 1
  rw [mat2_mul, mat2_mul]
  apply mat2_ext
  · dsimp only [mat2_00]
    simp only [hid, mul_zero, add_zero, mul_neg, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  · dsimp only [mat2_01]
    rw [hid, neg_mul, neg_smul, mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, smul_smul, ← neg_smul, hscalar, sub_smul, one_smul,
      Algebra.smul_mul_assoc, one_mul, smul_smul, mul_neg, hac, neg_add_rev]
    abel
  · dsimp only [mat2_10]
    simp
  · dsimp only [mat2_11]
    simp only [hid, zero_mul, zero_add, neg_smul, neg_mul, mul_neg, neg_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
    push_cast
    module

private lemma paramDiracOp_comp_negLowerTriOp (A C : V →L[ℂ] V)
    (hcomm : A.comp C - C.comp A = ContinuousLinearMap.id ℂ V)
    {m m' : ℝ} (hm : m ^ 2 - m' ^ 2 = 1) :
    (paramDiracOp A C m).comp (negLowerTriOp A (m - m')) =
      (negLowerTriOp A (m - m')).comp (paramDiracOp A C m') := by
  have hid : (ContinuousLinearMap.id ℂ V : V →L[ℂ] V) = 1 := rfl
  have hac : A * C = C * A + 1 := sub_eq_iff_eq_add'.mp hcomm
  have hscalar : -((m : ℂ) * ((m - m' : ℝ) : ℂ)) = ((m - m' : ℝ) : ℂ) * (m' : ℂ) - 1 := by
    have hr : -(m * (m - m')) = (m - m') * m' - 1 := by linear_combination -hm
    exact_mod_cast hr
  rw [paramDiracOp, paramDiracOp, negLowerTriOp, matOpCLM_mul, matOpCLM_mul]
  congr 1
  rw [mat2_mul, mat2_mul]
  apply mat2_ext
  · dsimp only [mat2_00]
    simp only [hid, zero_mul, add_zero, mul_neg, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  · dsimp only [mat2_01]
    simp
  · dsimp only [mat2_10]
    rw [hid, mul_neg, neg_smul, neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, smul_smul, ← neg_smul, hscalar, sub_smul, one_smul,
      Algebra.smul_mul_assoc, one_mul, smul_smul, neg_mul, hac, neg_add_rev]
    abel
  · dsimp only [mat2_11]
    simp only [hid, mul_zero, zero_add, neg_smul, neg_mul, mul_neg, neg_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
    push_cast
    module

private lemma intertwine_sq_add_smul {W : Type*} [TopologicalSpace W] [AddCommGroup W]
    [IsTopologicalAddGroup W] [Module ℂ W] [ContinuousConstSMul ℂ W]
    (L D D' : W →L[ℂ] W) (lam : ℂ) (h : L.comp D = D'.comp L) :
    L.comp (D ^ 2 + lam • D) = (D' ^ 2 + lam • D').comp L := by
  have hsq : L.comp (D ^ 2) = (D' ^ 2).comp L := by
    rw [sq, sq, show D * D = D.comp D from rfl, show D' * D' = D'.comp D' from rfl,
      ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, h,
      ← ContinuousLinearMap.comp_assoc]
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hsq,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h]

private lemma sqrt_sq_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg (k - 1)),
    Nat.cast_sub hk]
  ring

end ParametricDiracAlgebra

/-! ### 2. Resonant Hierarchy Operators, Dirac Decomposition, Step Intertwining & Erratum -/

section ResonantOperators

/-- Resonant hierarchy Jaynes-Cummings Hamiltonian `H_JC^k = H_JC(λ √k, λ) + k I`
on `SpinorSchwartz`. -/
def resonantJCSchwartzOp (lam : ℂ) (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (lam * (Real.sqrt (k : ℝ) : ℂ)) lam +
    (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem resonantJCSchwartzOp_def (lam : ℂ) (k : ℕ) :
    resonantJCSchwartzOp lam k =
      jcSchwartzOp (lam * (Real.sqrt (k : ℝ) : ℂ)) lam +
        (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem resonantJCSchwartzOp_apply_zero (lam : ℂ) (k : ℕ) (u : SpinorSchwartz) :
    resonantJCSchwartzOp lam k u 0 =
      antiNumberSchwartzCLM (u 0) + (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 0 +
        lam • annihSchwartzCLM (u 1) + (k : ℂ) • u 0 := by simp [resonantJCSchwartzOp_def]
@[simp, grind =] theorem resonantJCSchwartzOp_apply_one (lam : ℂ) (k : ℕ) (u : SpinorSchwartz) :
    resonantJCSchwartzOp lam k u 1 =
      lam • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) - (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 1) +
        (k : ℂ) • u 1 := by simp [resonantJCSchwartzOp_def]

/-- At `k = 0`, `H_JC^0` coincides with the resonant Hamiltonian `H_JC(0, λ)`. -/
theorem resonantJCSchwartzOp_zero (lam : ℂ) :
    resonantJCSchwartzOp lam 0 = jcSchwartzOp 0 lam := by simp [resonantJCSchwartzOp_def]

/-- Combined `2 × 2` operator-matrix representation of `H_JC^k` on `SpinorSchwartz`. -/
theorem resonantJCSchwartzOp_eq_matOpCLM (lam : ℂ) (k : ℕ) :
    resonantJCSchwartzOp lam k =
      matOpCLM (mat2
        (antiNumberSchwartzCLM +
          (lam * (Real.sqrt (k : ℝ) : ℂ) + (k : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        (lam • annihSchwartzCLM)
        (lam • creatSchwartzCLM)
        (numberSchwartzCLM +
          ((k : ℂ) - lam * (Real.sqrt (k : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [resonantJCSchwartzOp_apply_zero, matOpCLM_apply, Fin.sum_univ_two, mat2_00,
      mat2_01, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [resonantJCSchwartzOp_apply_one, matOpCLM_apply, Fin.sum_univ_two, mat2_10,
      mat2_11, add_apply, smul_apply, ContinuousLinearMap.id_apply]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring

/-- Resonant hierarchy Jaynes-Cummings Hamiltonian `H_JC^k = H_JC(λ √k, λ) + k I`
on `SpinorSmooth Ω`. -/
def resonantJCSmoothOp (Ω : Opens ℝ) (lam : ℂ) (k : ℕ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (lam * (Real.sqrt (k : ℝ) : ℂ)) lam +
    (k : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem resonantJCSmoothOp_def (Ω : Opens ℝ) (lam : ℂ) (k : ℕ) :
    resonantJCSmoothOp Ω lam k =
      jcSmoothOp Ω (lam * (Real.sqrt (k : ℝ) : ℂ)) lam +
        (k : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by rfl
@[simp, grind =]
theorem resonantJCSmoothOp_apply_zero (Ω : Opens ℝ) (lam : ℂ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantJCSmoothOp Ω lam k u 0 =
      antiNumberSmoothCLM Ω (u 0) + (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 0 +
        lam • annihSmoothCLM Ω (u 1) + (k : ℂ) • u 0 := by simp [resonantJCSmoothOp_def]
@[simp, grind =]
theorem resonantJCSmoothOp_apply_one (Ω : Opens ℝ) (lam : ℂ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantJCSmoothOp Ω lam k u 1 =
      lam • creatSmoothCLM Ω (u 0) +
        (numberSmoothCLM Ω (u 1) - (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 1) +
        (k : ℂ) • u 1 := by simp [resonantJCSmoothOp_def]

/-- At `k = 0`, `resonantJCSmoothOp Ω lam 0` coincides with `jcSmoothOp Ω 0 lam`. -/
theorem resonantJCSmoothOp_zero (Ω : Opens ℝ) (lam : ℂ) :
    resonantJCSmoothOp Ω lam 0 = jcSmoothOp Ω 0 lam := by simp [resonantJCSmoothOp_def]
@[simp] theorem toSpinorSmoothTopCLM_resonantJCSchwartzOp (lam : ℂ) (k : ℕ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (resonantJCSchwartzOp lam k u) =
      resonantJCSmoothOp ⊤ lam k (toSpinorSmoothTopCLM u) := by
  simp [resonantJCSchwartzOp_def, resonantJCSmoothOp_def, map_add, map_smul]

/-- `L²(ℝ; ℂ)²` formal self-adjointness of `resonantJCSchwartzOp` for real coupling `lam : ℝ`. -/
theorem inner_toSpinorLp_resonantJCSchwartzOp (lam : ℝ) (k : ℕ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (resonantJCSchwartzOp (lam : ℂ) k v)) =
      inner ℂ (toSpinorLpCLM (resonantJCSchwartzOp (lam : ℂ) k u)) (toSpinorLpCLM v) := by
  rw [resonantJCSchwartzOp_def, ← Complex.ofReal_mul]
  have hconj : conj (k : ℂ) = (k : ℂ) := by exact_mod_cast Complex.conj_ofReal (k : ℝ)
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, hconj,
    inner_toSpinorLp_jcSchwartzOp (lam * Real.sqrt (k : ℝ)) lam u v]

/-- Step intertwining operator `L_k = (-a⁺, √k - √(k-1); 0, -a⁺)` of the resonant hierarchy
on `SpinorSchwartz`. -/
def resonantIntertwinerSchwartz (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-creatSchwartzCLM)
    (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    0 (-creatSchwartzCLM))
theorem resonantIntertwinerSchwartz_def (k : ℕ) :
    resonantIntertwinerSchwartz k =
      matOpCLM (mat2 (-creatSchwartzCLM)
        (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        0 (-creatSchwartzCLM)) := by rfl
@[simp, grind =] theorem resonantIntertwinerSchwartz_apply_zero (k : ℕ) (u : SpinorSchwartz) :
    resonantIntertwinerSchwartz k u 0 =
      -creatSchwartzCLM (u 0) +
        ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) • u 1 := by
  rw [resonantIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =] theorem resonantIntertwinerSchwartz_apply_one (k : ℕ) (u : SpinorSchwartz) :
    resonantIntertwinerSchwartz k u 1 = -creatSchwartzCLM (u 1) := by
  rw [resonantIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Step intertwining operator `L_k = (-a⁺, √k - √(k-1); 0, -a⁺)` on `SpinorSmooth Ω`. -/
def resonantIntertwinerSmooth (Ω : Opens ℝ) (k : ℕ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (-creatSmoothCLM Ω)
    (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    0 (-creatSmoothCLM Ω))
theorem resonantIntertwinerSmooth_def (Ω : Opens ℝ) (k : ℕ) :
    resonantIntertwinerSmooth Ω k =
      matOpCLM (mat2 (-creatSmoothCLM Ω)
        (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
        0 (-creatSmoothCLM Ω)) := by rfl
@[simp, grind =]
theorem resonantIntertwinerSmooth_apply_zero (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantIntertwinerSmooth Ω k u 0 =
      -creatSmoothCLM Ω (u 0) +
        ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) • u 1 := by
  rw [resonantIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =]
theorem resonantIntertwinerSmooth_apply_one (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantIntertwinerSmooth Ω k u 1 = -creatSmoothCLM Ω (u 1) := by
  rw [resonantIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp] theorem toSpinorSmoothTopCLM_resonantIntertwinerSchwartz (k : ℕ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (resonantIntertwinerSchwartz k u) =
      resonantIntertwinerSmooth ⊤ k (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [map_add, map_neg]

/-- Formal `L²` adjoint `L_k⁺ = (-a⁻, 0; √k - √(k-1), -a⁻)` of `L_k` on `SpinorSchwartz`. -/
def resonantAdjointIntertwinerSchwartz (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-annihSchwartzCLM) 0
    (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    (-annihSchwartzCLM))
theorem resonantAdjointIntertwinerSchwartz_def (k : ℕ) :
    resonantAdjointIntertwinerSchwartz k =
      matOpCLM (mat2 (-annihSchwartzCLM) 0
        (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        (-annihSchwartzCLM)) := by rfl
@[simp, grind =]
theorem resonantAdjointIntertwinerSchwartz_apply_zero (k : ℕ) (u : SpinorSchwartz) :
    resonantAdjointIntertwinerSchwartz k u 0 = -annihSchwartzCLM (u 0) := by
  rw [resonantAdjointIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =]
theorem resonantAdjointIntertwinerSchwartz_apply_one (k : ℕ) (u : SpinorSchwartz) :
    resonantAdjointIntertwinerSchwartz k u 1 =
      ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) • u 0 -
        annihSchwartzCLM (u 1) := by
  rw [resonantAdjointIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Formal adjoint `L_k⁺ = (-a⁻, 0; √k - √(k-1), -a⁻)` on `SpinorSmooth Ω`. -/
def resonantAdjointIntertwinerSmooth (Ω : Opens ℝ) (k : ℕ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (-annihSmoothCLM Ω) 0
    (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    (-annihSmoothCLM Ω))
theorem resonantAdjointIntertwinerSmooth_def (Ω : Opens ℝ) (k : ℕ) :
    resonantAdjointIntertwinerSmooth Ω k =
      matOpCLM (mat2 (-annihSmoothCLM Ω) 0
        (((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
        (-annihSmoothCLM Ω)) := by rfl
@[simp, grind =]
theorem resonantAdjointIntertwinerSmooth_apply_zero (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantAdjointIntertwinerSmooth Ω k u 0 = -annihSmoothCLM Ω (u 0) := by
  rw [resonantAdjointIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =]
theorem resonantAdjointIntertwinerSmooth_apply_one (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    resonantAdjointIntertwinerSmooth Ω k u 1 =
      ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) • u 0 -
        annihSmoothCLM Ω (u 1) := by
  rw [resonantAdjointIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]
@[simp]
theorem toSpinorSmoothTopCLM_resonantAdjointIntertwinerSchwartz (k : ℕ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (resonantAdjointIntertwinerSchwartz k u) =
      resonantAdjointIntertwinerSmooth ⊤ k (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [map_sub, map_neg]

/-- For `k ≥ 1` and positive coupling `0 < lam`, `L_k` is the negation of the general nonphysical
seed intertwiner `nonphysIntertwiner1Schwartz` evaluated at `δ = lam * √k`. -/
theorem resonantIntertwinerSchwartz_eq_neg_nonphysIntertwiner1Schwartz
    {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    resonantIntertwinerSchwartz k =
      -nonphysIntertwiner1Schwartz (lam * Real.sqrt (k : ℝ)) lam := by
  have hdiff : (lam * Real.sqrt (k : ℝ)) ^ 2 - lam ^ 2 = lam ^ 2 * ((k - 1 : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Nat.cast_sub hk]
    ring
  have hsqrt : Real.sqrt ((lam * Real.sqrt (k : ℝ)) ^ 2 - lam ^ 2) =
      lam * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
    rw [hdiff, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hk1 : nonphysK1 (lam * Real.sqrt (k : ℝ)) lam =
      -(Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
    rw [nonphysK1_def, hsqrt]
    field_simp [hlam.ne']
    ring
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [resonantIntertwinerSchwartz_apply_zero, neg_apply, Pi.neg_apply,
      nonphysIntertwiner1Schwartz_apply_zero, hk1]
    ext x
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp

/-- True `L²(ℝ; ℂ)²` formal adjointness between `L_k` and `L_k⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_resonantIntertwiner (k : ℕ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (resonantIntertwinerSchwartz k v)) =
      inner ℂ (toSpinorLpCLM (resonantAdjointIntertwinerSchwartz k u)) (toSpinorLpCLM v) := by
  rw [resonantIntertwinerSchwartz_def, resonantAdjointIntertwinerSchwartz_def]
  refine inner_toSpinorLp_matOpCLM _ _ ?_ u v
  intro i j f g
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [mat2_00, neg_apply, map_neg, inner_neg_right, inner_neg_left,
      inner_toLp_creatSchwartzCLM]
  · simp only [mat2_01, mat2_10, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  · simp only [mat2_10, mat2_01, zero_apply, map_zero, inner_zero_right, inner_zero_left]
  · simp only [mat2_11, neg_apply, map_neg, inner_neg_right, inner_neg_left,
      inner_toLp_creatSchwartzCLM]

/-- First-order Dirac-type harmonic-oscillator Hamiltonian `H_HO^k = (√k, a⁻; a⁺, -√k)`
on `SpinorSchwartz`. -/
def diracHOSchwartzOp (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    annihSchwartzCLM creatSchwartzCLM
    (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))
theorem diracHOSchwartzOp_def (k : ℕ) :
    diracHOSchwartzOp k =
      matOpCLM (mat2 ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        annihSchwartzCLM creatSchwartzCLM
        (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by rfl
@[simp, grind =] theorem diracHOSchwartzOp_apply_zero (k : ℕ) (u : SpinorSchwartz) :
    diracHOSchwartzOp k u 0 =
      (Real.sqrt (k : ℝ) : ℂ) • u 0 + annihSchwartzCLM (u 1) := by
  rw [diracHOSchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =] theorem diracHOSchwartzOp_apply_one (k : ℕ) (u : SpinorSchwartz) :
    diracHOSchwartzOp k u 1 =
      creatSchwartzCLM (u 0) - (Real.sqrt (k : ℝ) : ℂ) • u 1 := by
  rw [diracHOSchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- First-order Dirac-type harmonic-oscillator Hamiltonian `H_HO^k = (√k, a⁻; a⁺, -√k)`
on `SpinorSmooth Ω`. -/
def diracHOSmoothOp (Ω : Opens ℝ) (k : ℕ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    (annihSmoothCLM Ω) (creatSmoothCLM Ω)
    (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)))
theorem diracHOSmoothOp_def (Ω : Opens ℝ) (k : ℕ) :
    diracHOSmoothOp Ω k =
      matOpCLM (mat2 ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
        (annihSmoothCLM Ω) (creatSmoothCLM Ω)
        (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))) := by rfl
@[simp, grind =] theorem diracHOSmoothOp_apply_zero (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    diracHOSmoothOp Ω k u 0 =
      (Real.sqrt (k : ℝ) : ℂ) • u 0 + annihSmoothCLM Ω (u 1) := by
  rw [diracHOSmoothOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =] theorem diracHOSmoothOp_apply_one (Ω : Opens ℝ) (k : ℕ) (u : SpinorSmooth Ω) :
    diracHOSmoothOp Ω k u 1 =
      creatSmoothCLM Ω (u 0) - (Real.sqrt (k : ℝ) : ℂ) • u 1 := by
  rw [diracHOSmoothOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]
@[simp] theorem toSpinorSmoothTopCLM_diracHOSchwartzOp (k : ℕ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (diracHOSchwartzOp k u) =
      diracHOSmoothOp ⊤ k (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [map_add, map_sub]

/-- True `L²(ℝ; ℂ)²` formal self-adjointness of `diracHOSchwartzOp k` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_diracHOSchwartzOp (k : ℕ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (diracHOSchwartzOp k v)) =
      inner ℂ (toSpinorLpCLM (diracHOSchwartzOp k u)) (toSpinorLpCLM v) := by
  rw [diracHOSchwartzOp_def]
  refine inner_toSpinorLp_matOpCLM _ _ ?_ u v
  intro i j f g
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [mat2_00, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  · exact inner_toLp_annihSchwartzCLM f g
  · exact inner_toLp_creatSchwartzCLM f g
  · simp only [mat2_11, neg_smul, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_neg, map_smul, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal]

/-- Excitation-number and Dirac-oscillator decomposition `H_JC^k = N_e + k I + λ H_HO^k`
on `SpinorSchwartz` (with the `+ k I` shift included). -/
theorem resonantJCSchwartzOp_eq_excitationNumber_add_diracHO (lam : ℂ) (k : ℕ) :
    resonantJCSchwartzOp lam k =
      excitationNumberSchwartzOp + (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz +
        lam • diracHOSchwartzOp k := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [resonantJCSchwartzOp_apply_zero, resonantJCSchwartzOp_apply_one, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, excitationNumberSchwartzOp_apply_zero,
        excitationNumberSchwartzOp_apply_one, diracHOSchwartzOp_apply_zero,
        diracHOSchwartzOp_apply_one, Pi.add_apply, Pi.smul_apply]
      ext x
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring

/-- Smooth counterpart `H_JC^k = N_e + k I + λ H_HO^k` on `SpinorSmooth Ω`. -/
theorem resonantJCSmoothOp_eq_excitationNumber_add_diracHO (Ω : Opens ℝ) (lam : ℂ) (k : ℕ) :
    resonantJCSmoothOp Ω lam k =
      excitationNumberSmoothOp Ω + (k : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) +
        lam • diracHOSmoothOp Ω k := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [resonantJCSmoothOp_apply_zero, resonantJCSmoothOp_apply_one, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, excitationNumberSmoothOp_apply_zero,
        excitationNumberSmoothOp_apply_one, diracHOSmoothOp_apply_zero,
        diracHOSmoothOp_apply_one, Pi.add_apply, Pi.smul_apply]
      ext x
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring

/-- Supersymmetric square `(H_HO^k)² = N_e + k I` on `SpinorSchwartz`. -/
theorem diracHOSchwartzOp_sq (k : ℕ) :
    diracHOSchwartzOp k ^ 2 =
      excitationNumberSchwartzOp + (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  have h := paramDiracOp_sq annihSchwartzCLM creatSchwartzCLM (Real.sqrt (k : ℝ))
  rw [Real.sq_sqrt (Nat.cast_nonneg k), ← antiNumberSchwartzCLM_def,
    ← numberSchwartzCLM_def, Complex.ofReal_natCast] at h
  have hd : diracHOSchwartzOp k = paramDiracOp annihSchwartzCLM creatSchwartzCLM (Real.sqrt k) :=
    rfl
  rw [hd, h]
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two]

/-- Supersymmetric square `(H_HO^k)² = N_e + k I` on `SpinorSmooth Ω`. -/
theorem diracHOSmoothOp_sq (Ω : Opens ℝ) (k : ℕ) :
    diracHOSmoothOp Ω k ^ 2 =
      excitationNumberSmoothOp Ω + (k : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by
  have h := paramDiracOp_sq (annihSmoothCLM Ω) (creatSmoothCLM Ω) (Real.sqrt (k : ℝ))
  rw [Real.sq_sqrt (Nat.cast_nonneg k), ← antiNumberSmoothCLM_def,
    ← numberSmoothCLM_def, Complex.ofReal_natCast] at h
  have hd : diracHOSmoothOp Ω k =
      paramDiracOp (annihSmoothCLM Ω) (creatSmoothCLM Ω) (Real.sqrt k) := rfl
  rw [hd, h]
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two]

/-- Shape-invariant intertwining `L_k H_HO^k = H_HO^{k-1} L_k` of the Dirac-type harmonic
oscillator hierarchy on `SpinorSchwartz` for `k ≥ 1`. -/
theorem resonantIntertwinerSchwartz_comp_diracHOSchwartzOp {k : ℕ} (hk : 1 ≤ k) :
    (resonantIntertwinerSchwartz k).comp (diracHOSchwartzOp k) =
      (diracHOSchwartzOp (k - 1)).comp (resonantIntertwinerSchwartz k) := by
  simpa only [resonantIntertwinerSchwartz_def, diracHOSchwartzOp_def, negUpperTriOp, paramDiracOp]
    using negUpperTriOp_comp_paramDiracOp annihSchwartzCLM creatSchwartzCLM
      annihSchwartzCLM_comp_creatSchwartzCLM_sub (sqrt_sq_sub_pred hk)

/-- Shape-invariant intertwining `L_k H_HO^k = H_HO^{k-1} L_k` on `SpinorSmooth Ω` for `k ≥ 1`. -/
theorem resonantIntertwinerSmooth_comp_diracHOSmoothOp (Ω : Opens ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (resonantIntertwinerSmooth Ω k).comp (diracHOSmoothOp Ω k) =
      (diracHOSmoothOp Ω (k - 1)).comp (resonantIntertwinerSmooth Ω k) := by
  simpa only [resonantIntertwinerSmooth_def, diracHOSmoothOp_def, negUpperTriOp, paramDiracOp]
    using negUpperTriOp_comp_paramDiracOp (annihSmoothCLM Ω) (creatSmoothCLM Ω)
      (annihSmoothCLM_comp_creatSmoothCLM_sub Ω) (sqrt_sq_sub_pred hk)

/-- Adjoint intertwining `H_HO^k L_k⁺ = L_k⁺ H_HO^{k-1}` on `SpinorSchwartz` for `k ≥ 1`. -/
theorem diracHOSchwartzOp_comp_resonantAdjointIntertwinerSchwartz {k : ℕ} (hk : 1 ≤ k) :
    (diracHOSchwartzOp k).comp (resonantAdjointIntertwinerSchwartz k) =
      (resonantAdjointIntertwinerSchwartz k).comp (diracHOSchwartzOp (k - 1)) := by
  simpa only [resonantAdjointIntertwinerSchwartz_def, diracHOSchwartzOp_def, negLowerTriOp,
    paramDiracOp]
    using paramDiracOp_comp_negLowerTriOp annihSchwartzCLM creatSchwartzCLM
      annihSchwartzCLM_comp_creatSchwartzCLM_sub (sqrt_sq_sub_pred hk)

/-- Adjoint intertwining `H_HO^k L_k⁺ = L_k⁺ H_HO^{k-1}` on `SpinorSmooth Ω` for `k ≥ 1`. -/
theorem diracHOSmoothOp_comp_resonantAdjointIntertwinerSmooth (Ω : Opens ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (diracHOSmoothOp Ω k).comp (resonantAdjointIntertwinerSmooth Ω k) =
      (resonantAdjointIntertwinerSmooth Ω k).comp (diracHOSmoothOp Ω (k - 1)) := by
  simpa only [resonantAdjointIntertwinerSmooth_def, diracHOSmoothOp_def, negLowerTriOp,
    paramDiracOp]
    using paramDiracOp_comp_negLowerTriOp (annihSmoothCLM Ω) (creatSmoothCLM Ω)
      (annihSmoothCLM_comp_creatSmoothCLM_sub Ω) (sqrt_sq_sub_pred hk)

/-- Step intertwining `L_k H_JC^k = H_JC^{k-1} L_k` of the resonant hierarchy on `SpinorSchwartz`
for all `lam : ℂ` and `k ≥ 1`. -/
theorem resonantIntertwinerSchwartz_comp_resonantJCSchwartzOp (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (resonantIntertwinerSchwartz k).comp (resonantJCSchwartzOp lam k) =
      (resonantJCSchwartzOp lam (k - 1)).comp (resonantIntertwinerSchwartz k) := by
  rw [resonantJCSchwartzOp_eq_excitationNumber_add_diracHO,
    resonantJCSchwartzOp_eq_excitationNumber_add_diracHO,
    ← diracHOSchwartzOp_sq, ← diracHOSchwartzOp_sq]
  exact intertwine_sq_add_smul _ _ _ lam (resonantIntertwinerSchwartz_comp_diracHOSchwartzOp hk)

/-- Successor-indexed step intertwining `L_{k+1} H_JC^{k+1} = H_JC^k L_{k+1}` on
`SpinorSchwartz`. -/
theorem resonantIntertwinerSchwartz_succ_comp_resonantJCSchwartzOp (lam : ℂ) (k : ℕ) :
    (resonantIntertwinerSchwartz (k + 1)).comp (resonantJCSchwartzOp lam (k + 1)) =
      (resonantJCSchwartzOp lam k).comp (resonantIntertwinerSchwartz (k + 1)) := by
  simpa using resonantIntertwinerSchwartz_comp_resonantJCSchwartzOp lam (Nat.le_add_left 1 k)

/-- Step intertwining `L_k H_JC^k = H_JC^{k-1} L_k` on `SpinorSmooth Ω` for all `lam : ℂ` and
`k ≥ 1`. -/
theorem resonantIntertwinerSmooth_comp_resonantJCSmoothOp (Ω : Opens ℝ) (lam : ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (resonantIntertwinerSmooth Ω k).comp (resonantJCSmoothOp Ω lam k) =
      (resonantJCSmoothOp Ω lam (k - 1)).comp (resonantIntertwinerSmooth Ω k) := by
  rw [resonantJCSmoothOp_eq_excitationNumber_add_diracHO,
    resonantJCSmoothOp_eq_excitationNumber_add_diracHO,
    ← diracHOSmoothOp_sq, ← diracHOSmoothOp_sq]
  exact intertwine_sq_add_smul _ _ _ lam (resonantIntertwinerSmooth_comp_diracHOSmoothOp Ω hk)

/-- Conjugate intertwining `H_JC^k L_k⁺ = L_k⁺ H_JC^{k-1}` on `SpinorSchwartz` for `k ≥ 1`. -/
theorem resonantJCSchwartzOp_comp_resonantAdjointIntertwinerSchwartz (lam : ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (resonantJCSchwartzOp lam k).comp (resonantAdjointIntertwinerSchwartz k) =
      (resonantAdjointIntertwinerSchwartz k).comp (resonantJCSchwartzOp lam (k - 1)) := by
  rw [resonantJCSchwartzOp_eq_excitationNumber_add_diracHO,
    resonantJCSchwartzOp_eq_excitationNumber_add_diracHO,
    ← diracHOSchwartzOp_sq, ← diracHOSchwartzOp_sq]
  exact (intertwine_sq_add_smul _ _ _ lam
    (diracHOSchwartzOp_comp_resonantAdjointIntertwinerSchwartz hk).symm).symm

/-- Conjugate intertwining `H_JC^k L_k⁺ = L_k⁺ H_JC^{k-1}` on `SpinorSmooth Ω` for `k ≥ 1`. -/
theorem resonantJCSmoothOp_comp_resonantAdjointIntertwinerSmooth (Ω : Opens ℝ) (lam : ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (resonantJCSmoothOp Ω lam k).comp (resonantAdjointIntertwinerSmooth Ω k) =
      (resonantAdjointIntertwinerSmooth Ω k).comp (resonantJCSmoothOp Ω lam (k - 1)) := by
  rw [resonantJCSmoothOp_eq_excitationNumber_add_diracHO,
    resonantJCSmoothOp_eq_excitationNumber_add_diracHO,
    ← diracHOSmoothOp_sq, ← diracHOSmoothOp_sq]
  exact (intertwine_sq_add_smul _ _ _ lam
    (diracHOSmoothOp_comp_resonantAdjointIntertwinerSmooth Ω hk).symm).symm

/-- Step intertwiner `L_k` is injective on `SpinorSchwartz` for every `k : ℕ`. -/
theorem resonantIntertwinerSchwartz_injective (k : ℕ) :
    Function.Injective (resonantIntertwinerSchwartz k) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : creatSchwartzCLM (u 1) = 0 := by
    have := congrFun hu 1
    simpa only [resonantIntertwinerSchwartz_apply_one, Pi.zero_apply, neg_eq_zero] using this
  have hu1 : u 1 = 0 := creatSchwartzCLM_injective (by simpa using h1)
  have h0 : creatSchwartzCLM (u 0) = 0 := by
    have := congrFun hu 0
    simpa only [resonantIntertwinerSchwartz_apply_zero, hu1, smul_zero, add_zero, Pi.zero_apply,
      neg_eq_zero] using this
  have hu0 : u 0 = 0 := creatSchwartzCLM_injective (by simpa using h0)
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hu0, hu1]

/-- Unshifted operator `N_e + λ H_HO^k` omitting `+ k I` on `SpinorSchwartz`. -/
def resonantJCPrintedEq64SchwartzOp (lam : ℂ) (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  excitationNumberSchwartzOp + lam • diracHOSchwartzOp k
theorem resonantJCPrintedEq64SchwartzOp_def (lam : ℂ) (k : ℕ) :
    resonantJCPrintedEq64SchwartzOp lam k =
      excitationNumberSchwartzOp + lam • diracHOSchwartzOp k := by rfl

/-- On `physGroundSchwartz`, `H_JC^k` and `N_e + λ H_HO^k` differ by
`(k : ℂ) • physGroundSchwartz` and hence are unequal for every `lam : ℂ` and `k ≥ 1`. -/
theorem erratum_eq64_missing_shift_physGround (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    resonantJCSchwartzOp lam k physGroundSchwartz ≠
      resonantJCPrintedEq64SchwartzOp lam k physGroundSchwartz := by
  have hdiff : resonantJCSchwartzOp lam k physGroundSchwartz -
      resonantJCPrintedEq64SchwartzOp lam k physGroundSchwartz =
      (k : ℂ) • physGroundSchwartz := by
    rw [resonantJCSchwartzOp_eq_excitationNumber_add_diracHO, resonantJCPrintedEq64SchwartzOp_def]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  intro heq
  rw [heq, sub_self] at hdiff
  have hknz : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact physGroundSchwartz_ne_zero ((smul_eq_zero.mp hdiff.symm).resolve_left hknz)

/-- Counterexample to the unshifted decomposition: for every `lam : ℂ` and `k ≥ 1`,
`H_JC^k ≠ N_e + λ H_HO^k` on `SpinorSchwartz`. -/
theorem erratum_eq64_missing_shift (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    resonantJCSchwartzOp lam k ≠ resonantJCPrintedEq64SchwartzOp lam k := fun h ↦
  erratum_eq64_missing_shift_physGround lam hk (congrArg (fun T ↦ T physGroundSchwartz) h)

/-- Counterexample showing that the unshifted operator `N_e + λ H_HO^k` fails the step
intertwining relation `L_k H^k = H^{k-1} L_k` for every `lam : ℂ` and `k ≥ 1` (witnessed on
`physGroundSchwartz`). -/
theorem erratum_eq64_fails_intertwine (lam : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (resonantIntertwinerSchwartz k).comp (resonantJCPrintedEq64SchwartzOp lam k) ≠
      (resonantJCPrintedEq64SchwartzOp lam (k - 1)).comp (resonantIntertwinerSchwartz k) := by
  intro heq
  have hprinted : ∀ m : ℕ, resonantJCPrintedEq64SchwartzOp lam m =
      resonantJCSchwartzOp lam m - (m : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := fun m ↦ by
    rw [resonantJCSchwartzOp_eq_excitationNumber_add_diracHO, resonantJCPrintedEq64SchwartzOp_def]
    abel
  rw [hprinted k, hprinted (k - 1), ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, resonantIntertwinerSchwartz_comp_resonantJCSchwartzOp lam hk]
    at heq
  have hsub : ((k : ℂ) - ((k - 1 : ℕ) : ℂ)) • resonantIntertwinerSchwartz k = 0 := by
    rw [sub_smul]
    calc
      (k : ℂ) • resonantIntertwinerSchwartz k -
          ((k - 1 : ℕ) : ℂ) • resonantIntertwinerSchwartz k =
        ((resonantJCSchwartzOp lam (k - 1)).comp (resonantIntertwinerSchwartz k) -
          ((k - 1 : ℕ) : ℂ) • resonantIntertwinerSchwartz k) -
        ((resonantJCSchwartzOp lam (k - 1)).comp (resonantIntertwinerSchwartz k) -
          (k : ℂ) • resonantIntertwinerSchwartz k) := by abel
      _ = 0 := by rw [heq, sub_self]
  have hk1 : (k : ℂ) - ((k - 1 : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_sub hk]
    ring
  rw [hk1, one_smul] at hsub
  have hzero : resonantIntertwinerSchwartz k physGroundSchwartz = 0 := by
    rw [hsub, zero_apply]
  exact physGroundSchwartz_ne_zero
    (resonantIntertwinerSchwartz_injective k (by simpa using hzero))

end ResonantOperators

/-! ### 3. Composed `k`-Step Intertwiner, Telescoping Matrix Form & `2k` Lost States -/

section ComposedHierarchy

/-- Recursive `k`-step intertwiner `L_1 ∘ L_2 ∘ ⋯ ∘ L_k` mapping eigenstates of `H_JC^k` to
eigenstates of the resonant Hamiltonian `H_JC^0`. -/
def resonantCompIntertwinerSchwartz : ℕ → (SpinorSchwartz →L[ℂ] SpinorSchwartz)
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | k + 1 => (resonantCompIntertwinerSchwartz k).comp (resonantIntertwinerSchwartz (k + 1))
@[simp, grind =] theorem resonantCompIntertwinerSchwartz_zero :
    resonantCompIntertwinerSchwartz 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem resonantCompIntertwinerSchwartz_succ (k : ℕ) :
    resonantCompIntertwinerSchwartz (k + 1) =
      (resonantCompIntertwinerSchwartz k).comp (resonantIntertwinerSchwartz (k + 1)) := by rfl

/-- Formal `L²` adjoint `L_k⁺ ∘ ⋯ ∘ L_1⁺` of the `k`-step intertwiner on `SpinorSchwartz`. -/
def resonantCompAdjointSchwartz : ℕ → (SpinorSchwartz →L[ℂ] SpinorSchwartz)
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | k + 1 => (resonantAdjointIntertwinerSchwartz (k + 1)).comp (resonantCompAdjointSchwartz k)
@[simp, grind =] theorem resonantCompAdjointSchwartz_zero :
    resonantCompAdjointSchwartz 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem resonantCompAdjointSchwartz_succ (k : ℕ) :
    resonantCompAdjointSchwartz (k + 1) =
      (resonantAdjointIntertwinerSchwartz (k + 1)).comp (resonantCompAdjointSchwartz k) := by rfl

/-- Closed-form telescoping matrix identity for the `k`-step intertwiner `L_1 ⋯ L_k`:
`((-1)^k (a⁺)^k, (-1)^{k-1} √k (a⁺)^{k-1}; 0, (-1)^k (a⁺)^k)` for every `k : ℕ`. -/
theorem resonantCompIntertwinerSchwartz_eq_matOpCLM (k : ℕ) :
    resonantCompIntertwinerSchwartz k =
      matOpCLM (mat2
        ((-1 : ℂ) ^ k • (creatSchwartzCLM ^ k))
        (((-1 : ℂ) ^ (k - 1) * (Real.sqrt (k : ℝ) : ℂ)) • (creatSchwartzCLM ^ (k - 1)))
        0
        ((-1 : ℂ) ^ k • (creatSchwartzCLM ^ k))) := by
  induction k with
  | zero =>
    rw [resonantCompIntertwinerSchwartz_zero, ← matOpCLM_one]
    congr 1
    apply mat2_ext <;> simp [pow_zero, Real.sqrt_zero]
  | succ k ih =>
    rw [resonantCompIntertwinerSchwartz_succ, ih, resonantIntertwinerSchwartz_def, matOpCLM_mul,
      Nat.add_sub_cancel]
    congr 1
    rw [mat2_mul]
    have hid : (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) = 1 := rfl
    rcases k with _ | m
    · apply mat2_ext
      · simp [pow_zero, pow_one]
      · dsimp only [mat2_01]
        simp [hid, pow_zero, Real.sqrt_zero]
      · simp
      · simp [pow_zero, pow_one]
    · apply mat2_ext
      · dsimp only [mat2_00]
        rw [mul_zero, add_zero, mul_neg, Algebra.smul_mul_assoc, ← pow_succ creatSchwartzCLM,
          ← neg_smul]
        congr 1
        ring
      · dsimp only [mat2_01]
        rw [Nat.add_sub_cancel, hid, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
          mul_neg, Algebra.smul_mul_assoc, ← pow_succ creatSchwartzCLM, smul_smul, ← neg_smul,
          ← add_smul]
        congr 1
        push_cast [pow_succ]
        ring
      · simp
      · dsimp only [mat2_11]
        rw [zero_mul, zero_add, mul_neg, Algebra.smul_mul_assoc, ← pow_succ creatSchwartzCLM,
          ← neg_smul]
        congr 1
        ring

/-- Closed-form telescoping matrix identity for the `k`-step adjoint `L_k⁺ ⋯ L_1⁺`:
`((-1)^k (a⁻)^k, 0; (-1)^{k-1} √k (a⁻)^{k-1}, (-1)^k (a⁻)^k)` for every `k : ℕ`. -/
theorem resonantCompAdjointSchwartz_eq_matOpCLM (k : ℕ) :
    resonantCompAdjointSchwartz k =
      matOpCLM (mat2
        ((-1 : ℂ) ^ k • (annihSchwartzCLM ^ k))
        0
        (((-1 : ℂ) ^ (k - 1) * (Real.sqrt (k : ℝ) : ℂ)) • (annihSchwartzCLM ^ (k - 1)))
        ((-1 : ℂ) ^ k • (annihSchwartzCLM ^ k))) := by
  induction k with
  | zero =>
    rw [resonantCompAdjointSchwartz_zero, ← matOpCLM_one]
    congr 1
    apply mat2_ext <;> simp [pow_zero, Real.sqrt_zero]
  | succ k ih =>
    rw [resonantCompAdjointSchwartz_succ, ih, resonantAdjointIntertwinerSchwartz_def,
      matOpCLM_mul, Nat.add_sub_cancel]
    congr 1
    rw [mat2_mul]
    have hid : (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) = 1 := rfl
    rcases k with _ | m
    · apply mat2_ext
      · simp [pow_zero, pow_one]
      · simp
      · dsimp only [mat2_10]
        simp [hid, pow_zero, Real.sqrt_zero]
      · simp [pow_zero, pow_one]
    · apply mat2_ext
      · dsimp only [mat2_00]
        rw [zero_mul, add_zero, neg_mul, Algebra.mul_smul_comm, ← pow_succ' annihSchwartzCLM,
          ← neg_smul]
        congr 1
        ring
      · simp
      · dsimp only [mat2_10]
        rw [Nat.add_sub_cancel, hid, Algebra.smul_mul_assoc, one_mul, smul_smul, neg_mul,
          Algebra.mul_smul_comm, ← pow_succ' annihSchwartzCLM, ← neg_smul, ← add_smul]
        congr 1
        push_cast [pow_succ]
        ring
      · dsimp only [mat2_11]
        rw [mul_zero, zero_add, neg_mul, Algebra.mul_smul_comm, ← pow_succ' annihSchwartzCLM,
          ← neg_smul]
        congr 1
        ring

/-- Full `k`-step intertwining `(L_1 ⋯ L_k) H_JC^k = H_JC^0 (L_1 ⋯ L_k)` with the resonant
Hamiltonian `H_JC^0` for all `lam : ℂ` and `k : ℕ`. -/
theorem resonantCompIntertwinerSchwartz_comp_resonantJCSchwartzOp (lam : ℂ) (k : ℕ) :
    (resonantCompIntertwinerSchwartz k).comp (resonantJCSchwartzOp lam k) =
      (resonantJCSchwartzOp lam 0).comp (resonantCompIntertwinerSchwartz k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [resonantCompIntertwinerSchwartz_succ, ContinuousLinearMap.comp_assoc,
      resonantIntertwinerSchwartz_succ_comp_resonantJCSchwartzOp,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc]

/-- Full `k`-step conjugate intertwining `H_JC^k (L_k⁺ ⋯ L_1⁺) = (L_k⁺ ⋯ L_1⁺) H_JC^0`
for all `lam : ℂ` and `k : ℕ`. -/
theorem resonantJCSchwartzOp_comp_resonantCompAdjointSchwartz (lam : ℂ) (k : ℕ) :
    (resonantJCSchwartzOp lam k).comp (resonantCompAdjointSchwartz k) =
      (resonantCompAdjointSchwartz k).comp (resonantJCSchwartzOp lam 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := resonantJCSchwartzOp_comp_resonantAdjointIntertwinerSchwartz lam
      (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hstep
    rw [resonantCompAdjointSchwartz_succ, ← ContinuousLinearMap.comp_assoc, hstep,
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]

/-- True `L²(ℝ; ℂ)²` formal adjointness between `L_1 ⋯ L_k` and `L_k⁺ ⋯ L_1⁺` on
`SpinorSchwartz`. -/
theorem inner_toSpinorLp_resonantCompIntertwiner (k : ℕ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (resonantCompIntertwinerSchwartz k v)) =
      inner ℂ (toSpinorLpCLM (resonantCompAdjointSchwartz k u)) (toSpinorLpCLM v) := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    simp only [resonantCompIntertwinerSchwartz_succ, resonantCompAdjointSchwartz_succ,
      ContinuousLinearMap.comp_apply]
    rw [ih, inner_toSpinorLp_resonantIntertwiner]

/-- The `k`-step intertwiner `L_1 ⋯ L_k` is injective on `SpinorSchwartz` for every `k : ℕ`. -/
theorem resonantCompIntertwinerSchwartz_injective (k : ℕ) :
    Function.Injective (resonantCompIntertwinerSchwartz k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih => exact ih.comp (resonantIntertwinerSchwartz_injective (k + 1))

/-- Exact triviality of the kernel `ker(L_1 ⋯ L_k) = ⊥` on `SpinorSchwartz`. -/
theorem ker_resonantCompIntertwinerSchwartz_eq_bot (k : ℕ) :
    LinearMap.ker (resonantCompIntertwinerSchwartz k).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (resonantCompIntertwinerSchwartz_injective k)

private def kerAdjointBasis (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → SpinorSchwartz
  | Sum.inl i =>
      spinorVec (hermiteSchwartzC i.1) (if i.1 = m then hermiteSchwartzC (m + 1) else 0)
  | Sum.inr j =>
      spinorVec 0 (hermiteSchwartzC j.1)

private lemma mem_ker_resonantCompAdjointSchwartz_succ_iff (m : ℕ) (u : SpinorSchwartz) :
    resonantCompAdjointSchwartz (m + 1) u = 0 ↔
      (annihSchwartzCLM ^ (m + 1)) (u 0) = 0 ∧
        (annihSchwartzCLM ^ (m + 1)) (u 1) =
          (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) • ((annihSchwartzCLM ^ m) (u 0)) := by
  rw [resonantCompAdjointSchwartz_eq_matOpCLM (m + 1), Nat.add_sub_cancel]
  have hsgn : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsgn1 : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  constructor
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11,
      smul_apply, zero_apply, add_zero, Pi.zero_apply] at h0 h1
    have ha0 : (annihSchwartzCLM ^ (m + 1)) (u 0) = 0 :=
      (smul_eq_zero.mp h0).resolve_left hsgn1
    rw [pow_succ (-1), mul_smul ((-1 : ℂ) ^ m), mul_smul ((-1 : ℂ) ^ m), neg_one_smul,
      ← smul_add] at h1
    have ha1 := (smul_eq_zero.mp h1).resolve_left hsgn
    exact ⟨ha0, (add_neg_eq_zero.mp ha1).symm⟩
  · rintro ⟨ha0, ha1⟩
    refine funext fun i ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [ha0]
    · simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_10, mat2_11,
        smul_apply, Pi.zero_apply, ha1, smul_smul, ← add_smul]
      rw [show (-1 : ℂ) ^ m * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) +
          (-1 : ℂ) ^ (m + 1) * (Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) = 0 by
        rw [pow_succ]; ring, zero_smul]

private lemma kerAdjointBasis_mem_ker (m : ℕ) (x : Fin (m + 1) ⊕ Fin (m + 1)) :
    kerAdjointBasis m x ∈
      LinearMap.ker (resonantCompAdjointSchwartz (m + 1)).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mem_ker_resonantCompAdjointSchwartz_succ_iff]
  cases x with
  | inl i =>
    dsimp only [kerAdjointBasis]
    simp only [spinorVec_zero, spinorVec_one]
    have ha0 : (annihSchwartzCLM ^ (m + 1)) (hermiteSchwartzC i.1) = 0 :=
      (mem_ker_pow_annihSchwartzCLM_iff (m + 1) _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨ha0, ?_⟩
    split_ifs with hi
    · rw [hi, pow_succ annihSchwartzCLM m, show ((annihSchwartzCLM ^ m) * annihSchwartzCLM)
        (hermiteSchwartzC (m + 1)) =
        (annihSchwartzCLM ^ m) (annihSchwartzCLM (hermiteSchwartzC (m + 1))) from rfl,
        annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, map_smul]
    · have hlt : i.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      have ham : (annihSchwartzCLM ^ m) (hermiteSchwartzC i.1) = 0 :=
        (mem_ker_pow_annihSchwartzCLM_iff m _).mpr
          (Submodule.subset_span ⟨⟨i.1, hlt⟩, rfl⟩)
      simp [ham]
  | inr j =>
    dsimp only [kerAdjointBasis]
    simp only [spinorVec_zero, spinorVec_one, map_zero, smul_zero, true_and]
    exact (mem_ker_pow_annihSchwartzCLM_iff (m + 1) _).mpr (Submodule.subset_span ⟨j, rfl⟩)

private lemma kerAdjointBasis_linearIndependent (m : ℕ) :
    LinearIndependent ℂ (kerAdjointBasis m) := by
  have hliH : LinearIndependent ℂ (fun i : Fin (m + 1) ↦ hermiteSchwartzC i.1) :=
    hermiteSchwartzC_linearIndependent.comp _ Fin.val_injective
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : ∑ i : Fin (m + 1), c (Sum.inl i) • hermiteSchwartzC i.1 = 0 := by
    have h0 := congrFun hc 0
    simpa only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      kerAdjointBasis, spinorVec_zero, smul_zero, Finset.sum_const_zero, add_zero,
      Pi.zero_apply] using h0
  have hinl : ∀ i : Fin (m + 1), c (Sum.inl i) = 0 :=
    Fintype.linearIndependent_iff.mp hliH (fun i ↦ c (Sum.inl i)) hc0
  have hc1 : ∑ j : Fin (m + 1), c (Sum.inr j) • hermiteSchwartzC j.1 = 0 := by
    have h1 := congrFun hc 1
    simpa only [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hinl,
      zero_smul, Finset.sum_const_zero, zero_add, kerAdjointBasis, spinorVec_one,
      Pi.zero_apply] using h1
  have hinr : ∀ j : Fin (m + 1), c (Sum.inr j) = 0 :=
    Fintype.linearIndependent_iff.mp hliH (fun j ↦ c (Sum.inr j)) hc1
  rintro (i | j)
  · exact hinl i
  · exact hinr j

/-- Exact `2k`-dimensional kernel theorem: the adjoint `k`-step intertwiner `L_k⁺ ⋯ L_1⁺` has
kernel dimension `2k` on `SpinorSchwartz`, corresponding to `2k` physical states of `H_JC^0`
absent from `H_JC^k` (`2` states lost per step). -/
theorem finrank_ker_resonantCompAdjointSchwartz (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (resonantCompAdjointSchwartz k).toLinearMap) = 2 * k := by
  rcases k with _ | m
  · have hbot : LinearMap.ker (resonantCompAdjointSchwartz 0).toLinearMap = ⊥ := by
      ext u
      simp
    rw [hbot, finrank_bot, mul_zero]
  · have hker : LinearMap.ker (resonantCompAdjointSchwartz (m + 1)).toLinearMap =
        Submodule.span ℂ (Set.range (kerAdjointBasis m)) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr
        (kerAdjointBasis_mem_ker m)))
      intro u hu
      have hu0_ker : (annihSchwartzCLM ^ (m + 1)) (u 0) = 0 :=
        ((mem_ker_resonantCompAdjointSchwartz_succ_iff m u).mp hu).1
      rw [mem_ker_pow_annihSchwartzCLM_iff, Submodule.mem_span_range_iff_exists_fun ℂ] at hu0_ker
      obtain ⟨α, hα⟩ := hu0_ker
      let w : SpinorSchwartz := ∑ i : Fin (m + 1), α i • kerAdjointBasis m (Sum.inl i)
      have hw_span : w ∈ Submodule.span ℂ (Set.range (kerAdjointBasis m)) :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      have hw_ker : w ∈ LinearMap.ker (resonantCompAdjointSchwartz (m + 1)).toLinearMap :=
        Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (kerAdjointBasis_mem_ker m (Sum.inl i))
      have hdiff_ker : u - w ∈ LinearMap.ker (resonantCompAdjointSchwartz (m + 1)).toLinearMap :=
        Submodule.sub_mem _ hu hw_ker
      have hw0 : w 0 = u 0 := by
        simpa only [w, Finset.sum_apply, Pi.smul_apply, kerAdjointBasis, spinorVec_zero] using hα
      have hdiff0 : (u - w) 0 = 0 := by simp [hw0]
      have hdiff1_ker : (annihSchwartzCLM ^ (m + 1)) ((u - w) 1) = 0 := by
        have h := ((mem_ker_resonantCompAdjointSchwartz_succ_iff m (u - w)).mp hdiff_ker).2
        simpa [hdiff0] using h
      rw [mem_ker_pow_annihSchwartzCLM_iff, Submodule.mem_span_range_iff_exists_fun ℂ]
        at hdiff1_ker
      obtain ⟨β, hβ⟩ := hdiff1_ker
      have hdiff_eq : u - w = ∑ j : Fin (m + 1), β j • kerAdjointBasis m (Sum.inr j) := by
        refine funext fun idx ↦ ?_
        rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
        · simp [hdiff0, kerAdjointBasis]
        · simpa only [Finset.sum_apply, Pi.smul_apply, kerAdjointBasis, spinorVec_one] using
            hβ.symm
      have hdiff_span : u - w ∈ Submodule.span ℂ (Set.range (kerAdjointBasis m)) := by
        rw [hdiff_eq]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      simpa only [add_sub_cancel] using Submodule.add_mem _ hw_span hdiff_span
    rw [hker, finrank_span_eq_card (kerAdjointBasis_linearIndependent m), Fintype.card_sum,
      Fintype.card_fin]
    omega

/-- Physical ground-state eigenvalue equation of `H_JC^k`:
`H_JC^k Ψ₀⁻ = (k - λ √k) • Ψ₀⁻` on `SpinorSchwartz`. -/
@[simp, grind =] theorem resonantJCSchwartzOp_physGroundSchwartz (lam : ℝ) (k : ℕ) :
    resonantJCSchwartzOp (lam : ℂ) k physGroundSchwartz =
      (((k : ℝ) - lam * Real.sqrt (k : ℝ) : ℝ) : ℂ) • physGroundSchwartz := by
  rw [resonantJCSchwartzOp_def, ← Complex.ofReal_mul, add_apply,
    jcSchwartzOp_physGroundSchwartz, smul_apply, ContinuousLinearMap.id_apply,
    physGroundEnergy_def, ← add_smul]
  congr 1
  push_cast
  ring

/-- For `k ≥ 1`, the ground-state energy `k - λ √k` of `H_JC^k` equals one of the two `n = k`
excited energies `physEnergy 0 lam (k - 1) ±` of the resonant Hamiltonian `H_JC^0`. -/
theorem resonantGroundEnergy_eq_physEnergy_zero (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) - lam * Real.sqrt (k : ℝ) = physEnergy 0 lam (k - 1) (decide (lam < 0)) := by
  rw [physEnergy_def, Nat.sub_add_cancel hk, zero_pow two_ne_zero, zero_add,
    Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq_eq_abs]
  by_cases hlt : lam < 0
  · simp [hlt, abs_of_neg hlt]
    ring
  · have hge : 0 ≤ lam := not_lt.mp hlt
    simp [hlt, abs_of_nonneg hge]
    ring

/-- Every excited physical energy of `H_JC^k` coincides with the shifted level
`physEnergy 0 lam (m + k) plus` (`n = m + k + 1 ≥ k + 1`) of the resonant Hamiltonian `H_JC^0`. -/
theorem physEnergy_resonant_add_eq_zero (lam : ℝ) (k m : ℕ) (plus : Bool) :
    physEnergy (lam * Real.sqrt (k : ℝ)) lam m plus + (k : ℝ) =
      physEnergy 0 lam (m + k) plus := by
  rw [physEnergy_def, physEnergy_def]
  have hrad : (lam * Real.sqrt (k : ℝ)) ^ 2 + ((m + 1 : ℕ) : ℝ) * lam ^ 2 =
      0 ^ 2 + ((m + k + 1 : ℕ) : ℝ) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    push_cast
    ring
  rw [hrad]
  push_cast
  ring

/-- Physical excited-state eigenvalue equation of `H_JC^k`:
`H_JC^k Ψ_{m+1}^± = ε_{m+k+1}^±(0, λ) • Ψ_{m+1}^±` on `SpinorSchwartz`, matching all levels
`n ≥ k + 1` of `H_JC^0`. -/
@[simp, grind =]
theorem resonantJCSchwartzOp_physStateSchwartz (lam : ℝ) (k m : ℕ) (plus : Bool) :
    resonantJCSchwartzOp (lam : ℂ) k (physStateSchwartz (lam * Real.sqrt (k : ℝ)) lam m plus) =
      (physEnergy 0 lam (m + k) plus : ℂ) •
        physStateSchwartz (lam * Real.sqrt (k : ℝ)) lam m plus := by
  rw [resonantJCSchwartzOp_def, ← Complex.ofReal_mul, add_apply,
    jcSchwartzOp_physStateSchwartz, smul_apply, ContinuousLinearMap.id_apply,
    ← add_smul, ← physEnergy_resonant_add_eq_zero]
  push_cast
  rfl

end ComposedHierarchy

/-! ### 4. Anti-JC Resonant Hierarchy & Nonphysical Endpoint Coalescence -/

section AntiJCAndFigure4

/-- Anti-Jaynes-Cummings resonant hierarchy Hamiltonian `H_aJC^k = H_JC(-λ √k, λ) + k I`
on `SpinorSchwartz`. -/
def resonantAJCSchwartzOp (lam : ℂ) (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (-(lam * (Real.sqrt (k : ℝ) : ℂ))) lam +
    (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem resonantAJCSchwartzOp_def (lam : ℂ) (k : ℕ) :
    resonantAJCSchwartzOp lam k =
      jcSchwartzOp (-(lam * (Real.sqrt (k : ℝ) : ℂ))) lam +
        (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem resonantAJCSchwartzOp_apply_zero (lam : ℂ) (k : ℕ) (u : SpinorSchwartz) :
    resonantAJCSchwartzOp lam k u 0 =
      antiNumberSchwartzCLM (u 0) - (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 0 +
        lam • annihSchwartzCLM (u 1) + (k : ℂ) • u 0 := by
  simp [resonantAJCSchwartzOp_def, sub_eq_add_neg]
@[simp, grind =] theorem resonantAJCSchwartzOp_apply_one (lam : ℂ) (k : ℕ) (u : SpinorSchwartz) :
    resonantAJCSchwartzOp lam k u 1 =
      lam • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) + (lam * (Real.sqrt (k : ℝ) : ℂ)) • u 1) +
        (k : ℂ) • u 1 := by simp [resonantAJCSchwartzOp_def]

/-- Anti-Dirac harmonic-oscillator operator `H_aHO^k = (-√k, a⁻; a⁺, √k)` on `SpinorSchwartz`. -/
def diracAHOSchwartzOp (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    annihSchwartzCLM creatSchwartzCLM
    ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))
theorem diracAHOSchwartzOp_def (k : ℕ) :
    diracAHOSchwartzOp k =
      matOpCLM (mat2 (-(Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        annihSchwartzCLM creatSchwartzCLM
        ((Real.sqrt (k : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by rfl
@[simp, grind =] theorem diracAHOSchwartzOp_apply_zero (k : ℕ) (u : SpinorSchwartz) :
    diracAHOSchwartzOp k u 0 =
      -(Real.sqrt (k : ℝ) : ℂ) • u 0 + annihSchwartzCLM (u 1) := by
  rw [diracAHOSchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =] theorem diracAHOSchwartzOp_apply_one (k : ℕ) (u : SpinorSchwartz) :
    diracAHOSchwartzOp k u 1 =
      creatSchwartzCLM (u 0) + (Real.sqrt (k : ℝ) : ℂ) • u 1 := by
  rw [diracAHOSchwartzOp_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Step intertwiner `L_k^aJC = (-a⁺, √(k-1) - √k; 0, -a⁺)` of the anti-JC resonant hierarchy
on `SpinorSchwartz`. -/
def resonantAJCIntertwinerSchwartz (k : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-creatSchwartzCLM)
    (((Real.sqrt ((k - 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    0 (-creatSchwartzCLM))
theorem resonantAJCIntertwinerSchwartz_def (k : ℕ) :
    resonantAJCIntertwinerSchwartz k =
      matOpCLM (mat2 (-creatSchwartzCLM)
        (((Real.sqrt ((k - 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        0 (-creatSchwartzCLM)) := by rfl
@[simp, grind =] theorem resonantAJCIntertwinerSchwartz_apply_zero (k : ℕ) (u : SpinorSchwartz) :
    resonantAJCIntertwinerSchwartz k u 0 =
      -creatSchwartzCLM (u 0) +
        ((Real.sqrt ((k - 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) : ℝ) : ℂ) • u 1 := by
  rw [resonantAJCIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp
@[simp, grind =] theorem resonantAJCIntertwinerSchwartz_apply_one (k : ℕ) (u : SpinorSchwartz) :
    resonantAJCIntertwinerSchwartz k u 1 = -creatSchwartzCLM (u 1) := by
  rw [resonantAJCIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

private lemma diracAHOSchwartzOp_eq_paramDiracOp (k : ℕ) :
    diracAHOSchwartzOp k =
      paramDiracOp annihSchwartzCLM creatSchwartzCLM (-Real.sqrt (k : ℝ)) := by
  rw [diracAHOSchwartzOp_def, paramDiracOp, Complex.ofReal_neg, neg_neg]

/-- Excitation-number decomposition `H_aJC^k = N_e + k I + λ H_aHO^k` on `SpinorSchwartz`. -/
theorem resonantAJCSchwartzOp_eq_excitationNumber_add_diracAHO (lam : ℂ) (k : ℕ) :
    resonantAJCSchwartzOp lam k =
      excitationNumberSchwartzOp + (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz +
        lam • diracAHOSchwartzOp k := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [resonantAJCSchwartzOp_apply_zero, resonantAJCSchwartzOp_apply_one, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, excitationNumberSchwartzOp_apply_zero,
        excitationNumberSchwartzOp_apply_one, diracAHOSchwartzOp_apply_zero,
        diracAHOSchwartzOp_apply_one, Pi.add_apply, Pi.smul_apply]
      ext x
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring

/-- Supersymmetric square `(H_aHO^k)² = N_e + k I` on `SpinorSchwartz`. -/
theorem diracAHOSchwartzOp_sq (k : ℕ) :
    diracAHOSchwartzOp k ^ 2 =
      excitationNumberSchwartzOp + (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  rw [diracAHOSchwartzOp_eq_paramDiracOp]
  have h := paramDiracOp_sq annihSchwartzCLM creatSchwartzCLM (-Real.sqrt (k : ℝ))
  rw [neg_sq, Real.sq_sqrt (Nat.cast_nonneg k), ← antiNumberSchwartzCLM_def,
    ← numberSchwartzCLM_def, Complex.ofReal_natCast] at h
  rw [h]
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two]

/-- Shape-invariant intertwining `L_k^aJC H_aHO^k = H_aHO^{k-1} L_k^aJC` for `k ≥ 1`. -/
theorem resonantAJCIntertwinerSchwartz_comp_diracAHOSchwartzOp {k : ℕ} (hk : 1 ≤ k) :
    (resonantAJCIntertwinerSchwartz k).comp (diracAHOSchwartzOp k) =
      (diracAHOSchwartzOp (k - 1)).comp (resonantAJCIntertwinerSchwartz k) := by
  have hdiff : -Real.sqrt (k : ℝ) - -Real.sqrt ((k - 1 : ℕ) : ℝ) =
      Real.sqrt ((k - 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by ring
  have hsq : (-Real.sqrt (k : ℝ)) ^ 2 - (-Real.sqrt ((k - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
    rw [neg_sq, neg_sq]
    exact sqrt_sq_sub_pred hk
  rw [diracAHOSchwartzOp_eq_paramDiracOp, diracAHOSchwartzOp_eq_paramDiracOp,
    resonantAJCIntertwinerSchwartz_def, ← hdiff]
  exact negUpperTriOp_comp_paramDiracOp annihSchwartzCLM creatSchwartzCLM
    annihSchwartzCLM_comp_creatSchwartzCLM_sub hsq

/-- Step intertwining `L_k^aJC H_aJC^k = H_aJC^{k-1} L_k^aJC` on `SpinorSchwartz` for `k ≥ 1`. -/
theorem resonantAJCIntertwinerSchwartz_comp_resonantAJCSchwartzOp (lam : ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    (resonantAJCIntertwinerSchwartz k).comp (resonantAJCSchwartzOp lam k) =
      (resonantAJCSchwartzOp lam (k - 1)).comp (resonantAJCIntertwinerSchwartz k) := by
  rw [resonantAJCSchwartzOp_eq_excitationNumber_add_diracAHO,
    resonantAJCSchwartzOp_eq_excitationNumber_add_diracAHO,
    ← diracAHOSchwartzOp_sq, ← diracAHOSchwartzOp_sq]
  exact intertwine_sq_add_smul _ _ _ lam
    (resonantAJCIntertwinerSchwartz_comp_diracAHOSchwartzOp hk)

private lemma nonphysRad_resonant_endpoint {k : ℕ} (lam : ℝ) :
    nonphysRad (lam * Real.sqrt (k : ℝ)) lam k = 0 := by
  have heq : (lam * Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm]
  rw [nonphysRad_of_le (le_of_eq heq.symm), heq, sub_self, Real.sqrt_zero, Complex.ofReal_zero]

/-- At resonant detuning `δ = λ √k` (`k ≥ 1`), the two nonphysical eigenvalue branches coalesce
at the endpoint `n = k` to the single real energy `-k`. -/
theorem resonant_nonphys_endpoint_coalescence {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    nonphysEnergy (lam * Real.sqrt (k : ℝ)) lam (k - 1) true = -(k : ℂ) ∧
      nonphysEnergy (lam * Real.sqrt (k : ℝ)) lam (k - 1) false = -(k : ℂ) := by
  rw [nonphysEnergy_def, nonphysEnergy_def, Nat.sub_add_cancel hk,
    nonphysRad_resonant_endpoint lam]
  simp

/-- At resonant detuning `δ = λ √k` (`k ≥ 1`), the two endpoint nonphysical eigenstates
`Φ_{-k}^+` and `Φ_{-k}^-` coincide identically in `SpinorSmooth ⊤`. -/
theorem resonant_nonphys_state_endpoint_eq {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    nonphysStateSmooth (lam * Real.sqrt (k : ℝ)) lam (k - 1) true =
      nonphysStateSmooth (lam * Real.sqrt (k : ℝ)) lam (k - 1) false := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [Nat.sub_add_cancel hk, nonphysRad_resonant_endpoint lam]
  · simp

/-- Strictly before the resonant endpoint (`j + 1 < k`) for nonzero coupling `lam ≠ 0`, the two
real nonphysical eigenvalues `ε_{-(j+1)}^-` and `ε_{-(j+1)}^+` are distinct. -/
theorem resonant_nonphys_distinct_below_endpoint {k j : ℕ} (hj : j + 1 < k)
    {lam : ℝ} (hlam : lam ≠ 0) :
    nonphysEnergy (lam * Real.sqrt (k : ℝ)) lam j false ≠
      nonphysEnergy (lam * Real.sqrt (k : ℝ)) lam j true := by
  have hsq : (lam * Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), mul_comm]
  have hlt : ((j + 1 : ℕ) : ℝ) * lam ^ 2 < (lam * Real.sqrt (k : ℝ)) ^ 2 := by
    rw [hsq]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (sq_pos_of_ne_zero hlam)
  have hrad : nonphysRad (lam * Real.sqrt (k : ℝ)) lam (j + 1) ≠ 0 := by
    rw [nonphysRad_of_le hlt.le]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
  rw [nonphysEnergy_def, nonphysEnergy_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro heq
  have hdiff : (2 : ℂ) * nonphysRad (lam * Real.sqrt (k : ℝ)) lam (j + 1) = 0 := by
    linear_combination -heq
  exact hrad ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)

/-- Concrete spectral benchmark at `(δ = 3, λ = 1, k = 9)`: verifies `3 = 1 * √9`, endpoint
coalescence `ε_{-9}^+ = ε_{-9}^- = -9`, distinct nonphysical levels at `n = 8`,
`18 = 2 * 9` lost physical states, and inequality with the unshifted operator `N_e + H_HO^9`. -/
theorem fig4_resonant_benchmark_3_1 :
    (3 : ℝ) = 1 * Real.sqrt (9 : ℝ) ∧
      (nonphysEnergy 3 1 8 true = -9 ∧ nonphysEnergy 3 1 8 false = -9) ∧
      nonphysEnergy 3 1 7 false ≠ nonphysEnergy 3 1 7 true ∧
      Module.finrank ℂ (LinearMap.ker (resonantCompAdjointSchwartz 9).toLinearMap) = 18 ∧
      resonantJCSchwartzOp 1 9 ≠ resonantJCPrintedEq64SchwartzOp 1 9 := by
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hsqrt9, one_mul], ?_, ?_, ?_, erratum_eq64_missing_shift 1 (by omega)⟩
  · have hc := resonant_nonphys_endpoint_coalescence (k := 9) (by omega) 1
    norm_num at hc
    rwa [hsqrt9] at hc
  · have hd := resonant_nonphys_distinct_below_endpoint (k := 9) (j := 7) (by omega)
      (lam := 1) one_ne_zero
    norm_num at hd
    rwa [hsqrt9] at hd
  · simpa using finrank_ker_resonantCompAdjointSchwartz 9

end AntiJCAndFigure4

end Papers.arxiv_2504_19943
