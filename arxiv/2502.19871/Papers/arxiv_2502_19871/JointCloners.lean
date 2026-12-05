module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19871.Definitions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Quantum Cloning Channels and Appendix B Choi-Matrix Positivity

Formalization of the extremal quantum cloning channels and the Appendix B Choi-operator positivity
proof for `cornerClonerChannel` from Carmeli, Heinosaari, and Toigo, *Postponing the choice:
advantage of deferred measurements in quantum information processing* (`arXiv:2502.19871v1`).

## Main declarations

- `kroneckerMixedMap`: completely positive map `ρ ↦ ((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ 1)`.
- `optClonerChannel`: optimal asymmetric cloning channel `Γ^{(s)}`, complete positivity,
  partial-trace marginals (`depolarizingMap n s` and `depolarizingMap n (1 - paramA 2 d s ^ 2)`),
  joint-channel and boundary results, and the Keyl–Werner symmetric specialization.
- `tildeClonerChannel`: swapped extremal cloning channel `\tilde{\Gamma}^{(t)}`, swap identity
  `tildeClonerChannel_eq_swapChannel`, joint-channel theorem, and boundary coincidence.
- `cornerClonerChannel`, `cornerChoiIsometrySymm`, `cornerChoiIsometryAntisymm`: corner extremal
  cloner `\Gamma_\Lcorner` for `(I_{m_2}, I_{m_2})`, Appendix B Choi isometries `V_{+1}, V_{-1}`,
  orthogonality, Choi-matrix decomposition `choiMatrix_cornerClonerChannel`, complete positivity,
  marginals, and joint-channel theorem.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 2: `optClonerChannel`,
  `partialTraceRight_comp_optClonerChannel`, `partialTraceLeft_comp_optClonerChannel`,
  `optClonerChannel_symmNoiseParam`.
- Section 4.2: `tildeClonerChannel`,
  `optClonerChannel_eq_tildeClonerChannel_of_boundary`, `cornerClonerChannel`.
- Appendix B: `cornerChoiIsometrySymm`, `cornerChoiIsometryAntisymm`,
  `choiMatrix_cornerClonerChannel`, `isCompletelyPositiveMap_cornerClonerChannel`, and
  `isJointChannel_cornerClonerChannel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Extremal Cloning Channels and Appendix B -/

section ExtremalCloners

private lemma ofReal_smul_matrix {n m : Type*} (r : ℝ) (A : Matrix n m ℂ) :
    (r : ℂ) • A = r • A := by ext i j; simp [Complex.real_smul]

private lemma ell_two_eq {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hm : m₂ d ≤ r) (hr : r ≤ 1) :
    paramA 2 d r ^ 2 + paramB r ^ 2 + (2 / (d : ℝ)) * paramA 2 d r * paramB r = 1 := by
  have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 2) hd (by simpa [m₂_def] using hm) hr
  rwa [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq (Nat.cast_nonneg d)] at hell

private lemma ell_two_mul_card {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hm : m₂ d ≤ r) (hr : r ≤ 1) :
    (d : ℂ) * ((paramA 2 d r : ℂ) ^ 2 + (paramB r : ℂ) ^ 2) +
      2 * (paramA 2 d r : ℂ) * (paramB r : ℂ) = (d : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR := congrArg (fun x : ℝ ↦ (d : ℂ) * (x : ℂ)) (ell_two_eq hd hm hr)
  push_cast at hR; field_simp [hd_ne] at hR; linear_combination hR

/-- Completely positive map `ρ ↦ ((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ 1)` preparing a maximally
mixed second register. -/
def kroneckerMixedMap (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ where
  toFun ρ := ((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ))
  map_add' _ _ := by simp only [Matrix.add_kronecker, smul_add]
  map_smul' c _ := by simp only [Matrix.smul_kronecker, RingHom.id_apply, smul_comm c]

/-- Definitional expansion of `kroneckerMixedMap`. -/
theorem kroneckerMixedMap_def (n : Type*) [Fintype n] [DecidableEq n] :
    ⇑(kroneckerMixedMap n) =
      fun ρ ↦ ((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ)) := by rfl

/-- Pointwise evaluation of `kroneckerMixedMap n`. -/
@[simp, grind =]
theorem kroneckerMixedMap_apply (n : Type*) [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    kroneckerMixedMap n ρ = ((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ)) := by rfl

/-- `kroneckerMixedMap n` is completely positive. -/
theorem isCompletelyPositiveMap_kroneckerMixedMap (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.IsCompletelyPositiveMap (kroneckerMixedMap n) := by
  let c : ℝ := (Real.sqrt (Fintype.card n))⁻¹
  have hc2 : (c : ℂ) * star (c : ℂ) = (Fintype.card n : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    simp [c, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine Matrix.IsCompletelyPositiveMap.of_kraus
    (fun k ↦ (c : ℂ) • Matrix.of fun (ij : n × n) (a : n) ↦ if ij.1 = a ∧ ij.2 = k then 1 else 0)
    fun ρ ↦ ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hinner (k : n) : (∑ x : n, (∑ a : n, ((c : ℂ) * if i = a ∧ j = k then 1 else 0) * ρ a x) *
      (star (c : ℂ) * if i' = x ∧ j' = k then 1 else 0)) =
      if j = k ∧ j' = k then (c : ℂ) * star (c : ℂ) * ρ i i' else 0 := by
    rw [Finset.sum_eq_single i' (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp),
      Finset.sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
    by_cases hj : j = k <;> by_cases hj' : j' = k <;> simp [hj, hj']; ring
  simp only [kroneckerMixedMap_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, smul_eq_mul, star_mul', apply_ite star, star_one, star_zero, hinner, hc2]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  by_cases hjj : j = j' <;> simp [hjj, Ne.symm]

/-- Tracing out the second register of `kroneckerMixedMap n ρ` yields `ρ` when `0 < Fintype.card n`.
-/
theorem partialTraceRight_kroneckerMixedMap {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 0 < Fintype.card n) (ρ : Matrix n n ℂ) :
    Matrix.partialTraceRight (kroneckerMixedMap n ρ) = ρ := by
  rw [kroneckerMixedMap_apply, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_kronecker,
    Matrix.trace_one, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne'), one_smul]

/-- Tracing out the first register of `kroneckerMixedMap n ρ` yields `(ρ.trace / d) • 1`. -/
theorem partialTraceLeft_kroneckerMixedMap (n : Type*) [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : Matrix.partialTraceLeft (kroneckerMixedMap n ρ) =
      (((Fintype.card n : ℂ)⁻¹) * ρ.trace) • (1 : Matrix n n ℂ) := by
  rw [kroneckerMixedMap_apply, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_kronecker,
    smul_smul]

/-- For `0 < Fintype.card n`, `kroneckerMixedMap n` is a quantum channel. -/
theorem isQuantumChannel_kroneckerMixedMap {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 0 < Fintype.card n) : Matrix.IsQuantumChannel (kroneckerMixedMap n) :=
  (Matrix.isQuantumChannel_iff).mpr ⟨isCompletelyPositiveMap_kroneckerMixedMap n,
    (Matrix.isTracePreservingMap_iff).mpr fun ρ ↦ by
      rw [← Matrix.trace_partialTraceRight, partialTraceRight_kroneckerMixedMap hcard]⟩

/-- Optimal asymmetric cloning map `Γ^{(s)}` (`\label{eq:optGamma}`, line 774):
`ρ ↦ (a_2(s) • 1 + b(s) • F) * ((d⁻¹) • (ρ ⊗ₖ 1)) * (a_2(s) • 1 + b(s) • F)`. -/
def optClonerChannel (n : Type*) [Fintype n] [DecidableEq n] (s : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
  Matrix.unitaryChannel
    ((paramA 2 (Fintype.card n) s : ℂ) • 1 + (paramB s : ℂ) • flipMatrix n) ∘ₗ kroneckerMixedMap n

/-- Definitional expansion of `optClonerChannel`. -/
theorem optClonerChannel_def (n : Type*) [Fintype n] [DecidableEq n] (s : ℝ) :
    optClonerChannel n s = Matrix.unitaryChannel
      ((paramA 2 (Fintype.card n) s : ℂ) • 1 + (paramB s : ℂ) • flipMatrix n) ∘ₗ
      kroneckerMixedMap n := by rfl

private lemma conj_one_add_flip_apply {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (ρ : Matrix n n ℂ) :
    (Matrix.unitaryChannel ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) ∘ₗ kroneckerMixedMap n) ρ =
      ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) *
        (((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ))) *
        ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) := by
  simp only [LinearMap.comp_apply, Matrix.unitaryChannel_apply, kroneckerMixedMap_apply,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    flipMatrix_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- Pointwise evaluation of `optClonerChannel n s`. -/
@[simp, grind =]
theorem optClonerChannel_apply (n : Type*) [Fintype n] [DecidableEq n] (s : ℝ)
    (ρ : Matrix n n ℂ) : optClonerChannel n s ρ =
      ((paramA 2 (Fintype.card n) s : ℂ) • 1 + (paramB s : ℂ) • flipMatrix n) *
        (((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ))) *
        ((paramA 2 (Fintype.card n) s : ℂ) • 1 + (paramB s : ℂ) • flipMatrix n) :=
  conj_one_add_flip_apply _ _ ρ

/-- `optClonerChannel n s` is completely positive for every `s : ℝ`. -/
theorem isCompletelyPositiveMap_optClonerChannel (n : Type*) [Fintype n] [DecidableEq n]
    (s : ℝ) : Matrix.IsCompletelyPositiveMap (optClonerChannel n s) :=
  (Matrix.IsCompletelyPositiveMap.unitaryChannel _).comp
    (isCompletelyPositiveMap_kroneckerMixedMap n)

private lemma conj_one_add_flip_kronecker_one {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℂ) (ρ : Matrix n n ℂ) :
    (α • (1 : Matrix (n × n) (n × n) ℂ) + β • flipMatrix n) * (ρ ⊗ₖ (1 : Matrix n n ℂ)) *
        (α • (1 : Matrix (n × n) (n × n) ℂ) + β • flipMatrix n) =
      (α * α) • (ρ ⊗ₖ (1 : Matrix n n ℂ)) + (α * β) • ((ρ ⊗ₖ (1 : Matrix n n ℂ)) * flipMatrix n +
        flipMatrix n * (ρ ⊗ₖ (1 : Matrix n n ℂ))) + (β * β) • ((1 : Matrix n n ℂ) ⊗ₖ ρ) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, flipMatrix_kronecker_mul_flipMatrix ρ (1 : Matrix n n ℂ)]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma partialTraceRight_conj_one_add_flip_unscaled {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (ρ : Matrix n n ℂ) :
    Matrix.partialTraceRight (((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) *
        (ρ ⊗ₖ (1 : Matrix n n ℂ)) * ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n)) =
      ((α ^ 2 * (Fintype.card n : ℝ) + 2 * α * β : ℝ) : ℂ) • ρ +
        ((β ^ 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix n n ℂ)) := by
  rw [conj_one_add_flip_kronecker_one, Matrix.partialTraceRight_add, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_smul, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_add, Matrix.partialTraceRight_kronecker, Matrix.trace_one,
    partialTraceRight_kronecker_one_mul_flipMatrix,
    partialTraceRight_flipMatrix_mul_kronecker_one, Matrix.partialTraceRight_kronecker]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

private lemma partialTraceLeft_conj_one_add_flip_unscaled {n : Type*} [Fintype n] [DecidableEq n]
    (α β : ℝ) (ρ : Matrix n n ℂ) :
    Matrix.partialTraceLeft (((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) *
        (ρ ⊗ₖ (1 : Matrix n n ℂ)) * ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n)) =
      ((β ^ 2 * (Fintype.card n : ℝ) + 2 * α * β : ℝ) : ℂ) • ρ +
        ((α ^ 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix n n ℂ)) := by
  rw [conj_one_add_flip_kronecker_one, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_kronecker,
    partialTraceLeft_kronecker_one_mul_flipMatrix,
    partialTraceLeft_flipMatrix_mul_kronecker_one, Matrix.partialTraceLeft_kronecker,
    Matrix.trace_one]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; ring

/-- First marginal of `optClonerChannel n s` (`\label{eq:optGamma_margins}`, line 782):
`partialTraceRightLinearMap n n ∘ₗ optClonerChannel n s = depolarizingMap n s` for `2 ≤ d` and
`m₂ d ≤ s ≤ 1`. -/
theorem partialTraceRight_comp_optClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s : ℝ} (hm : m₂ (Fintype.card n) ≤ s) (hs : s ≤ 1) :
    Matrix.partialTraceRightLinearMap n n ∘ₗ optClonerChannel n s =
      Matrix.depolarizingMap n s := by
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hell := ell_two_mul_card hcard hm hs
  have hb2 : (paramB s : ℂ) ^ 2 = 1 - (s : ℂ) := by exact_mod_cast paramB_sq hs
  ext ρ i j
  rw [LinearMap.comp_apply, Matrix.partialTraceRightLinearMap_apply, optClonerChannel_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceRight_smul,
    partialTraceRight_conj_one_add_flip_unscaled, Matrix.depolarizingMap_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [hd_ne]
  linear_combination (ρ i j) * hell - (Fintype.card n : ℂ) * (ρ i j) * hb2 +
    (ρ.trace * if i = j then 1 else 0) * hb2

/-- Second marginal of `optClonerChannel n s` (`\label{eq:optGamma_margins}`, line 782):
`partialTraceLeftLinearMap n n ∘ₗ optClonerChannel n s = depolarizingMap n (1 - paramA 2 d s ^ 2)`
for `2 ≤ d` and `m₂ d ≤ s ≤ 1`. -/
theorem partialTraceLeft_comp_optClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s : ℝ} (hm : m₂ (Fintype.card n) ≤ s) (hs : s ≤ 1) :
    Matrix.partialTraceLeftLinearMap n n ∘ₗ optClonerChannel n s =
      Matrix.depolarizingMap n (1 - paramA 2 (Fintype.card n) s ^ 2) := by
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hell := ell_two_mul_card hcard hm hs
  ext ρ i j
  rw [LinearMap.comp_apply, Matrix.partialTraceLeftLinearMap_apply, optClonerChannel_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.partialTraceLeft_smul,
    partialTraceLeft_conj_one_add_flip_unscaled, Matrix.depolarizingMap_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [hd_ne]; linear_combination (ρ i j) * hell

/-- For `2 ≤ Fintype.card n` and `m₂ d ≤ s ≤ 1`, `optClonerChannel n s` is a quantum channel. -/
theorem isQuantumChannel_optClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s : ℝ} (hm : m₂ (Fintype.card n) ≤ s) (hs : s ≤ 1) :
    Matrix.IsQuantumChannel (optClonerChannel n s) :=
  (Matrix.isQuantumChannel_iff).mpr ⟨isCompletelyPositiveMap_optClonerChannel n s,
    (Matrix.isTracePreservingMap_iff).mpr fun ρ ↦ by
      rw [← Matrix.trace_partialTraceRight, ← Matrix.partialTraceRightLinearMap_apply,
        ← LinearMap.comp_apply, partialTraceRight_comp_optClonerChannel hcard hm hs,
        Matrix.trace_depolarizingMap]⟩

/-- For `2 ≤ d` and `m₂ d ≤ s ≤ 1`, `optClonerChannel n s` is a joint channel for
`(depolarizingMap n s, depolarizingMap n (1 - paramA 2 d s ^ 2))`. -/
theorem isJointChannel_optClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s : ℝ} (hm : m₂ (Fintype.card n) ≤ s) (hs : s ≤ 1) :
    Matrix.IsJointChannel (optClonerChannel n s) (Matrix.depolarizingMap n s)
      (Matrix.depolarizingMap n (1 - paramA 2 (Fintype.card n) s ^ 2)) :=
  (Matrix.isJointChannel_iff _ _ _).mpr ⟨isQuantumChannel_optClonerChannel hcard hm hs,
    partialTraceRight_comp_optClonerChannel hcard hm hs,
    partialTraceLeft_comp_optClonerChannel hcard hm hs⟩

/-- When `(s, t) ∈ [0, 1]²` attains `s + t - 1 = (2 / d) * √((1 - s) * (1 - t))`,
`optClonerChannel n s` is a joint channel for `(depolarizingMap n s, depolarizingMap n t)`. -/
theorem isJointChannel_optClonerChannel_of_boundary {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) :
    Matrix.IsJointChannel (optClonerChannel n s) (Matrix.depolarizingMap n s)
      (Matrix.depolarizingMap n t) := by
  have hab : paramA 2 (Fintype.card n) s = paramB t :=
    (paramA_eq_paramB_iff (by decide : 1 ≤ 2) hcard hs0 hs1 ht1).mpr
      (by simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using heq)
  simpa [show 1 - paramA 2 (Fintype.card n) s ^ 2 = t by rw [hab, one_sub_paramB_sq ht1]] using
    isJointChannel_optClonerChannel hcard ((m₂_lt_zero hcard).le.trans hs0) hs1

/-- Symmetric noise parameter `symmNoiseParam 2 d = (d + 2) / (2 * (d + 1))`. -/
theorem symmNoiseParam_two_eq (d : ℕ) :
    symmNoiseParam 2 d = ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) := by
  rw [symmNoiseParam_def, show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring,
    Real.sqrt_sq (Nat.cast_nonneg d)]

/-- Keyl–Werner symmetric universal cloner specialization (lines 787–790):
`optClonerChannel n (symmNoiseParam 2 d) ρ = (2 / (d + 1)) • (symmProj n * (ρ ⊗ₖ 1) * symmProj n)`.
-/
theorem optClonerChannel_symmNoiseParam {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (ρ : Matrix n n ℂ) :
    optClonerChannel n (symmNoiseParam 2 (Fintype.card n)) ρ =
      ((2 / ((Fintype.card n : ℝ) + 1) : ℝ) : ℂ) •
        (symmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (Fintype.card n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by linarith : (Fintype.card n : ℝ) + 1 ≠ 0)
  obtain ⟨hs0, hs1⟩ := symmNoiseParam_mem_Icc 2 (Fintype.card n)
  have heq : paramA 2 (Fintype.card n) (symmNoiseParam 2 (Fintype.card n)) =
      paramB (symmNoiseParam 2 (Fintype.card n)) :=
    (paramA_eq_paramB_symm_iff (by decide : 1 ≤ 2) hcard
      ((neg_nonpos.mpr (div_nonneg zero_le_one (by nlinarith))).trans hs0) hs1).mpr rfl
  have hb2 : (paramB (symmNoiseParam 2 (Fintype.card n)) : ℂ) ^ 2 =
      (Fintype.card n : ℂ) / (2 * ((Fintype.card n : ℂ) + 1)) := by
    have hR : paramB (symmNoiseParam 2 (Fintype.card n)) ^ 2 =
        (Fintype.card n : ℝ) / (2 * ((Fintype.card n : ℝ) + 1)) := by
      rw [paramB_sq hs1, symmNoiseParam_two_eq]
      field_simp [show (Fintype.card n : ℝ) + 1 ≠ 0 by linarith]; ring
    simpa [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add] using
      congrArg ((↑) : ℝ → ℂ) hR
  have h1F : (1 : Matrix (n × n) (n × n) ℂ) + flipMatrix n = (2 : ℂ) • symmProj n := by
    rw [symmProj_def, smul_smul]; norm_num
  rw [optClonerChannel_apply, heq, ← smul_add, h1F, smul_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
  rw [show ∀ x : ℂ, x * 2 * ((Fintype.card n : ℂ)⁻¹ * (x * 2)) =
      4 * x ^ 2 / (Fintype.card n : ℂ) from fun _ ↦ by ring, hb2]
  push_cast; field_simp [hd_ne, hd1_ne]; ring

/-- Swapped extremal cloning channel `\tilde{\Gamma}^{(t)}` (`\label{eq:tildeGamma}`, line 1113):
`ρ ↦ (b(t) • 1 + a_2(t) • F) * ((d⁻¹) • (ρ ⊗ₖ 1)) * (b(t) • 1 + a_2(t) • F)`. -/
def tildeClonerChannel (n : Type*) [Fintype n] [DecidableEq n] (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ :=
  Matrix.unitaryChannel
    ((paramB t : ℂ) • 1 + (paramA 2 (Fintype.card n) t : ℂ) • flipMatrix n) ∘ₗ kroneckerMixedMap n

/-- Definitional expansion of `tildeClonerChannel`. -/
theorem tildeClonerChannel_def (n : Type*) [Fintype n] [DecidableEq n] (t : ℝ) :
    tildeClonerChannel n t = Matrix.unitaryChannel
      ((paramB t : ℂ) • 1 + (paramA 2 (Fintype.card n) t : ℂ) • flipMatrix n) ∘ₗ
      kroneckerMixedMap n := by rfl

/-- Pointwise evaluation of `tildeClonerChannel n t`. -/
@[simp, grind =]
theorem tildeClonerChannel_apply (n : Type*) [Fintype n] [DecidableEq n] (t : ℝ)
    (ρ : Matrix n n ℂ) : tildeClonerChannel n t ρ =
      ((paramB t : ℂ) • 1 + (paramA 2 (Fintype.card n) t : ℂ) • flipMatrix n) *
        (((Fintype.card n : ℂ)⁻¹) • (ρ ⊗ₖ (1 : Matrix n n ℂ))) *
        ((paramB t : ℂ) • 1 + (paramA 2 (Fintype.card n) t : ℂ) • flipMatrix n) :=
  conj_one_add_flip_apply _ _ ρ

/-- `tildeClonerChannel n t` equals `Matrix.swapChannel (optClonerChannel n t)` for all `t`. -/
theorem tildeClonerChannel_eq_swapChannel (n : Type*) [Fintype n] [DecidableEq n] (t : ℝ) :
    tildeClonerChannel n t = Matrix.swapChannel (optClonerChannel n t) := by
  refine LinearMap.ext fun ρ ↦ ?_
  have hF : ∀ α β : ℂ, flipMatrix n * (α • 1 + β • flipMatrix n) = β • 1 + α • flipMatrix n ∧
      (α • 1 + β • flipMatrix n) * flipMatrix n = β • 1 + α • flipMatrix n := fun _ _ ↦
    ⟨by simp [Matrix.mul_add, flipMatrix_mul_flipMatrix, add_comm],
      by simp [Matrix.add_mul, flipMatrix_mul_flipMatrix, add_comm]⟩
  have hsub : (optClonerChannel n t ρ).submatrix Prod.swap Prod.swap =
      flipMatrix n * optClonerChannel n t ρ * flipMatrix n := by
    rw [flipMatrix_def]
    exact (Matrix.kroneckerComm_mul_mul_kroneckerComm (optClonerChannel n t ρ)).symm
  rw [Matrix.swapChannel_apply, hsub]
  simp only [tildeClonerChannel_apply, optClonerChannel_apply, Matrix.mul_assoc, (hF _ _).2]
  simp only [← Matrix.mul_assoc, (hF _ _).1]

/-- For `2 ≤ Fintype.card n` and `m₂ d ≤ t ≤ 1`, `tildeClonerChannel n t` is a joint channel for
`(depolarizingMap n (1 - paramA 2 d t ^ 2), depolarizingMap n t)`. -/
theorem isJointChannel_tildeClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {t : ℝ} (hm : m₂ (Fintype.card n) ≤ t) (ht : t ≤ 1) :
    Matrix.IsJointChannel (tildeClonerChannel n t)
      (Matrix.depolarizingMap n (1 - paramA 2 (Fintype.card n) t ^ 2))
      (Matrix.depolarizingMap n t) := by
  rw [tildeClonerChannel_eq_swapChannel]
  exact (isJointChannel_optClonerChannel hcard hm ht).swapChannel

/-- On the nonnegative boundary `s + t - 1 = (2 / d) * √((1 - s) * (1 - t))`,
`optClonerChannel n s = tildeClonerChannel n t` (line 1115). -/
theorem optClonerChannel_eq_tildeClonerChannel_of_boundary {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (heq : s + t - 1 = (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) :
    optClonerChannel n s = tildeClonerChannel n t := by
  have ha1 : paramA 2 (Fintype.card n) s = paramB t :=
    (paramA_eq_paramB_iff (by decide : 1 ≤ 2) hcard hs0 hs1 ht1).mpr
      (by simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using heq)
  have ha2 : paramA 2 (Fintype.card n) t = paramB s :=
    (paramA_eq_paramB_iff_symm (by decide : 1 ≤ 2) hcard hs0 hs1 ht0 ht1).mp ha1
  ext ρ i j; rw [optClonerChannel_apply, tildeClonerChannel_apply, ha1, ha2]

/-- Corner extremal cloning map `\Gamma_\Lcorner` (`\label{eq:Gammacorner}`, line 1127)
implementing `(I_{m_2}, I_{m_2})` for all `2 ≤ Fintype.card n`. -/
def cornerClonerChannel (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ where
  toFun ρ := ((1 / ((Fintype.card n : ℝ) ^ 2 - 2) : ℝ) : ℂ) •
    (ρ.trace • (1 : Matrix (n × n) (n × n) ℂ) -
      ((2 / ((Fintype.card n : ℝ) + 1) : ℝ) : ℂ) •
        (symmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) -
      ((2 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
        (antisymmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * antisymmProj n))
  map_add' _ _ := by ext p q; simp [Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add]; ring
  map_smul' _ _ := by ext p q; simp [Matrix.smul_kronecker]; ring

/-- Definitional expansion of `cornerClonerChannel`. -/
theorem cornerClonerChannel_def (n : Type*) [Fintype n] [DecidableEq n] :
    ⇑(cornerClonerChannel n) = fun ρ ↦ ((1 / ((Fintype.card n : ℝ) ^ 2 - 2) : ℝ) : ℂ) •
      (ρ.trace • (1 : Matrix (n × n) (n × n) ℂ) -
        ((2 / ((Fintype.card n : ℝ) + 1) : ℝ) : ℂ) •
          (symmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) -
        ((2 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
          (antisymmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * antisymmProj n)) := by rfl

/-- Pointwise evaluation of `cornerClonerChannel n`. -/
@[simp, grind =]
theorem cornerClonerChannel_apply (n : Type*) [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    cornerClonerChannel n ρ = ((1 / ((Fintype.card n : ℝ) ^ 2 - 2) : ℝ) : ℂ) •
      (ρ.trace • (1 : Matrix (n × n) (n × n) ℂ) -
        ((2 / ((Fintype.card n : ℝ) + 1) : ℝ) : ℂ) •
          (symmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) -
        ((2 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) •
          (antisymmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * antisymmProj n)) := by rfl

/-- Symmetric Appendix B Choi isometry `V_{+1} : ℂ^n → ℂ^n ⊗ ℂ^n ⊗ ℂ^n` (`\label{app:Gamma_J}`,
line 1649). -/
def cornerChoiIsometrySymm (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n × (n × n)) n ℂ :=
  ((Real.sqrt (2 / ((Fintype.card n : ℝ) + 1)) : ℝ) : ℂ) •
    Matrix.of fun (p : n × (n × n)) (z : n) ↦ symmProj n p.2 (p.1, z)

/-- Definitional expansion of `cornerChoiIsometrySymm`. -/
theorem cornerChoiIsometrySymm_def (n : Type*) [Fintype n] [DecidableEq n] :
    cornerChoiIsometrySymm n = ((Real.sqrt (2 / ((Fintype.card n : ℝ) + 1)) : ℝ) : ℂ) •
      Matrix.of fun (p : n × (n × n)) (z : n) ↦ symmProj n p.2 (p.1, z) := by rfl

/-- Entrywise evaluation of `cornerChoiIsometrySymm n`. -/
@[simp, grind =]
theorem cornerChoiIsometrySymm_apply (n : Type*) [Fintype n] [DecidableEq n]
    (i : n) (jk : n × n) (z : n) : cornerChoiIsometrySymm n (i, jk) z =
      ((Real.sqrt (2 / ((Fintype.card n : ℝ) + 1)) : ℝ) : ℂ) * symmProj n jk (i, z) := by rfl

/-- Antisymmetric Appendix B Choi isometry `V_{-1} : ℂ^n → ℂ^n ⊗ ℂ^n ⊗ ℂ^n`
(`\label{app:Gamma_J}`, line 1649). -/
def cornerChoiIsometryAntisymm (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix (n × (n × n)) n ℂ :=
  ((Real.sqrt (2 / ((Fintype.card n : ℝ) - 1)) : ℝ) : ℂ) •
    Matrix.of fun (p : n × (n × n)) (z : n) ↦ antisymmProj n p.2 (p.1, z)

/-- Definitional expansion of `cornerChoiIsometryAntisymm`. -/
theorem cornerChoiIsometryAntisymm_def (n : Type*) [Fintype n] [DecidableEq n] :
    cornerChoiIsometryAntisymm n = ((Real.sqrt (2 / ((Fintype.card n : ℝ) - 1)) : ℝ) : ℂ) •
      Matrix.of fun (p : n × (n × n)) (z : n) ↦ antisymmProj n p.2 (p.1, z) := by rfl

/-- Entrywise evaluation of `cornerChoiIsometryAntisymm n`. -/
@[simp, grind =]
theorem cornerChoiIsometryAntisymm_apply (n : Type*) [Fintype n] [DecidableEq n]
    (i : n) (jk : n × n) (z : n) : cornerChoiIsometryAntisymm n (i, jk) z =
      ((Real.sqrt (2 / ((Fintype.card n : ℝ) - 1)) : ℝ) : ℂ) * antisymmProj n jk (i, z) := by rfl

private lemma cornerProd_conjTranspose_mul {n : Type*} [Fintype n]
    {S T : Matrix (n × n) (n × n) ℂ} (hS : S.IsHermitian) :
    (Matrix.of (fun (p : n × (n × n)) (z : n) ↦ S p.2 (p.1, z)))ᴴ *
        Matrix.of (fun (p : n × (n × n)) (z : n) ↦ T p.2 (p.1, z)) =
      Matrix.partialTraceLeft (S * T) := by
  ext z z'; rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← Matrix.conjTranspose_apply S,
    hS.eq]

private lemma cornerChoiIsometry_conjTranspose_mul_self_aux {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix (n × n) (n × n) ℂ} (hS : S.IsHermitian) (hS2 : S * S = S) {c : ℝ} (σ : ℂ)
    (hc0 : 0 ≤ c)
    (hpt : Matrix.partialTraceLeft S = (((Fintype.card n : ℂ) + σ) / 2) • (1 : Matrix n n ℂ))
    (hc_eq : (c : ℂ) * (((Fintype.card n : ℂ) + σ) / 2) = 1) :
    (((Real.sqrt c : ℝ) : ℂ) • Matrix.of fun (p : n × (n × n)) (z : n) ↦ S p.2 (p.1, z))ᴴ *
      (((Real.sqrt c : ℝ) : ℂ) • Matrix.of fun (p : n × (n × n)) (z : n) ↦ S p.2 (p.1, z)) = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cornerProd_conjTranspose_mul hS, hS2, hpt, smul_smul,
    show star ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0],
    hc_eq, one_smul]

/-- `cornerChoiIsometrySymm n` is an isometry (`V_{+1}ᴴ * V_{+1} = 1`, line 1653). -/
theorem cornerChoiIsometrySymm_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    (cornerChoiIsometrySymm n)ᴴ * cornerChoiIsometrySymm n = 1 := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hc_ne : (Fintype.card n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by linarith : (Fintype.card n : ℝ) + 1 ≠ 0)
  refine cornerChoiIsometry_conjTranspose_mul_self_aux (symmProj_isHermitian n)
    (symmProj_mul_symmProj n) 1 (by positivity) (partialTraceLeft_symmProj n) ?_
  push_cast; field_simp [hc_ne]

/-- `cornerChoiIsometryAntisymm n` is an isometry (`V_{-1}ᴴ * V_{-1} = 1`, line 1653). -/
theorem cornerChoiIsometryAntisymm_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    (cornerChoiIsometryAntisymm n)ᴴ * cornerChoiIsometryAntisymm n = 1 := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hc_ne : (Fintype.card n : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (by linarith : (Fintype.card n : ℝ) - 1 ≠ 0)
  refine cornerChoiIsometry_conjTranspose_mul_self_aux (antisymmProj_isHermitian n)
    (antisymmProj_mul_antisymmProj n) (-1) (div_nonneg (by norm_num) (by linarith))
    (by rw [partialTraceLeft_antisymmProj, sub_eq_add_neg]) ?_
  push_cast; field_simp [hc_ne]; ring

/-- Mutual orthogonality of the Appendix B Choi isometries: `V_{+1}ᴴ * V_{-1} = 0`. -/
theorem cornerChoiIsometrySymm_conjTranspose_mul_antisymm (n : Type*) [Fintype n] [DecidableEq n] :
    (cornerChoiIsometrySymm n)ᴴ * cornerChoiIsometryAntisymm n = 0 := by
  rw [cornerChoiIsometrySymm_def, cornerChoiIsometryAntisymm_def, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cornerProd_conjTranspose_mul (symmProj_isHermitian n), symmProj_mul_antisymmProj,
    Matrix.partialTraceLeft_zero, smul_zero]

private lemma choiMatrix_isometry_term {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix (n × n) (n × n) ℂ} (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (i i' : n) (jk jk' : n × n) :
    let V : Matrix (n × (n × n)) n ℂ :=
      ((Real.sqrt c : ℝ) : ℂ) • Matrix.of fun (p : n × (n × n)) (z : n) ↦ S p.2 (p.1, z)
    (V * Vᴴ) (i, jk) (i', jk') =
      (c : ℂ) * (S * (Matrix.single i i' (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * S) jk jk' := by
  intro V
  have hsingle (a b : n) : (S * (Matrix.single i i' (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ))) jk (a, b) =
      if a = i' then S jk (i, b) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i (fun r _ hr ↦
        Finset.sum_eq_zero fun s _ ↦ by simp [Matrix.kroneckerMap_apply, hr.symm]) (by simp),
      Finset.sum_eq_single b (fun s _ hs ↦ by
        simp [Matrix.kroneckerMap_apply, show (1 : Matrix n n ℂ) s b = 0 by simp [hs]]) (by simp)]
    by_cases ha : a = i' <;> simp [Matrix.kroneckerMap_apply, ha, Ne.symm]
  have hproj : (S * (Matrix.single i i' (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * S) jk jk' =
      ∑ z : n, S jk (i, z) * star (S jk' (i', z)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i'
      (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hsingle, hx]) (by simp)]
    exact Finset.sum_congr rfl fun z _ ↦ by
      simp only [hsingle, ↓reduceIte, ← Matrix.conjTranspose_apply S, hS.eq]
  have hsq : ((Real.sqrt c : ℝ) : ℂ) * star ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  rw [Matrix.mul_apply, hproj, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [V, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    star_mul']
  rw [mul_mul_mul_comm, hsq]

/-- Exact Choi-matrix decomposition of `cornerClonerChannel n` (`\label{app:Gamma_J}`, line 1645):
`choiMatrix (cornerClonerChannel n) = (1 / (d^2 - 2)) • (1 - V_{+1} * V_{+1}ᴴ - V_{-1} * V_{-1}ᴴ)`.
-/
theorem choiMatrix_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    PaperLib.Matrix.choiMatrix (cornerClonerChannel n) =
      ((1 / ((Fintype.card n : ℝ) ^ 2 - 2) : ℝ) : ℂ) •
        (1 - cornerChoiIsometrySymm n * (cornerChoiIsometrySymm n)ᴴ -
          cornerChoiIsometryAntisymm n * (cornerChoiIsometryAntisymm n)ᴴ) := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  ext ⟨i, jk⟩ ⟨i', jk'⟩
  rw [PaperLib.Matrix.choiMatrix_apply, cornerClonerChannel_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.one_apply]
  congr 1
  have h1 : (Matrix.single i i' (1 : ℂ)).trace * (1 : Matrix (n × n) (n × n) ℂ) jk jk' =
      if (i, jk) = (i', jk') then (1 : ℂ) else 0 := by
    by_cases hi : i = i' <;> by_cases hjk : jk = jk' <;> simp [Matrix.one_apply, hi, hjk]
  have hS := choiMatrix_isometry_term (symmProj_isHermitian n)
    (c := 2 / ((Fintype.card n : ℝ) + 1)) (by positivity) i i' jk jk'
  have hA := choiMatrix_isometry_term (antisymmProj_isHermitian n)
    (c := 2 / ((Fintype.card n : ℝ) - 1)) (div_nonneg (by norm_num) (by linarith)) i i' jk jk'
  change (Matrix.single i i' (1 : ℂ)).trace • (1 : Matrix (n × n) (n × n) ℂ) jk jk' -
      ((2 / ((Fintype.card n : ℝ) + 1) : ℝ) : ℂ) *
        (symmProj n * (Matrix.single i i' (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) jk jk' -
      ((2 / ((Fintype.card n : ℝ) - 1) : ℝ) : ℂ) *
        (antisymmProj n * (Matrix.single i i' (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) *
          antisymmProj n) jk jk' = _
  rw [smul_eq_mul, h1, ← hS, ← hA]; rfl

/-- Complete positivity of `cornerClonerChannel n` (`\label{app:Gamma_J}`, lines 1635–1656). -/
theorem isCompletelyPositiveMap_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) : Matrix.IsCompletelyPositiveMap (cornerClonerChannel n) := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  let V₁ := cornerChoiIsometrySymm n; let V₂ := cornerChoiIsometryAntisymm n
  have hV₁₂ : V₁ᴴ * V₂ = 0 := cornerChoiIsometrySymm_conjTranspose_mul_antisymm n
  have hV₂₁ : V₂ᴴ * V₁ = 0 := by simpa using congrArg Matrix.conjTranspose hV₁₂
  have hQ_herm : (1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ)ᴴ = 1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hQ_idem : (1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ) * (1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ) =
      1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ := by
    have hP1 : (V₁ * V₁ᴴ) * (V₁ * V₁ᴴ) = V₁ * V₁ᴴ := by
      rw [Matrix.mul_assoc V₁, ← Matrix.mul_assoc V₁ᴴ,
        cornerChoiIsometrySymm_conjTranspose_mul_self hcard, Matrix.one_mul]
    have hP2 : (V₂ * V₂ᴴ) * (V₂ * V₂ᴴ) = V₂ * V₂ᴴ := by
      rw [Matrix.mul_assoc V₂, ← Matrix.mul_assoc V₂ᴴ,
        cornerChoiIsometryAntisymm_conjTranspose_mul_self hcard, Matrix.one_mul]
    have hP12 : (V₁ * V₁ᴴ) * (V₂ * V₂ᴴ) = 0 := by
      rw [Matrix.mul_assoc V₁, ← Matrix.mul_assoc V₁ᴴ, hV₁₂, Matrix.zero_mul, Matrix.mul_zero]
    have hP21 : (V₂ * V₂ᴴ) * (V₁ * V₁ᴴ) = 0 := by
      rw [Matrix.mul_assoc V₂, ← Matrix.mul_assoc V₂ᴴ, hV₂₁, Matrix.zero_mul, Matrix.mul_zero]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP1, hP2, hP12, hP21]
    abel
  have hQ_psd : (1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - V₁ * V₁ᴴ - V₂ * V₂ᴴ)
    rwa [hQ_herm, hQ_idem] at h
  rw [Matrix.isCompletelyPositiveMap_iff_choiMatrix_posSemidef,
    choiMatrix_cornerClonerChannel hcard, ofReal_smul_matrix]
  exact hQ_psd.smul (div_nonneg zero_le_one (by nlinarith))

private lemma partialTrace_corner_aux {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (T : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (h1 : T 1 = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ))
    (hconj : ∀ α β : ℝ, α ^ 2 = β ^ 2 → ∀ ρ : Matrix n n ℂ,
      T (((α : ℂ) • 1 + (β : ℂ) • flipMatrix n) * (ρ ⊗ₖ (1 : Matrix n n ℂ)) *
        ((α : ℂ) • 1 + (β : ℂ) • flipMatrix n)) =
      ((α ^ 2 * (Fintype.card n : ℝ) + 2 * α * β : ℝ) : ℂ) • ρ +
        ((α ^ 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix n n ℂ))) :
    T ∘ₗ cornerClonerChannel n = Matrix.depolarizingMap n (m₂ (Fintype.card n)) := by
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hdc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcp1 : (Fintype.card n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by linarith : (Fintype.card n : ℝ) + 1 ≠ 0)
  have hcm1 : (Fintype.card n : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (by linarith : (Fintype.card n : ℝ) - 1 ≠ 0)
  have hc2m1 : (Fintype.card n : ℂ) ^ 2 - 1 ≠ 0 := by
    exact_mod_cast (by nlinarith : (Fintype.card n : ℝ) ^ 2 - 1 ≠ 0)
  have hc2m2 : (Fintype.card n : ℂ) ^ 2 - 2 ≠ 0 := by
    exact_mod_cast (by nlinarith : (Fintype.card n : ℝ) ^ 2 - 2 ≠ 0)
  have hS (ρ : Matrix n n ℂ) : T (symmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * symmProj n) =
      ((((Fintype.card n : ℝ) + 2) / 4 : ℝ) : ℂ) • ρ +
        ((1 / 4 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix n n ℂ)) := by
    rw [symmProj_def, smul_add, hconj (1 / 2) (1 / 2) rfl]; norm_num; ring_nf
  have hA (ρ : Matrix n n ℂ) : T (antisymmProj n * (ρ ⊗ₖ (1 : Matrix n n ℂ)) * antisymmProj n) =
      ((((Fintype.card n : ℝ) - 2) / 4 : ℝ) : ℂ) • ρ +
        ((1 / 4 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix n n ℂ)) := by
    rw [show antisymmProj n = ((1 / 2 : ℝ) : ℂ) • 1 + ((-1 / 2 : ℝ) : ℂ) • flipMatrix n by
      rw [antisymmProj_def, smul_sub, sub_eq_add_neg, ← neg_smul]; congr 2; push_cast; ring,
      hconj (1 / 2) (-1 / 2) (by norm_num)]
    norm_num; ring_nf
  ext ρ i j
  rw [LinearMap.comp_apply, cornerClonerChannel_apply, map_smul, map_sub, map_sub, map_smul,
    map_smul, map_smul, h1, hS, hA, smul_comm ρ.trace (Fintype.card n : ℂ),
    Matrix.depolarizingMap_apply, m₂_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [hdc, hcp1, hcm1, hc2m1, hc2m2]; ring

/-- First marginal of `cornerClonerChannel n` equals `depolarizingMap n (m₂ d)`. -/
theorem partialTraceRight_comp_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    Matrix.partialTraceRightLinearMap n n ∘ₗ cornerClonerChannel n =
      Matrix.depolarizingMap n (m₂ (Fintype.card n)) :=
  partialTrace_corner_aux hcard _
    (by rw [Matrix.partialTraceRightLinearMap_apply, Matrix.partialTraceRight_one])
    fun α β hab ρ ↦ by
      rw [Matrix.partialTraceRightLinearMap_apply, partialTraceRight_conj_one_add_flip_unscaled,
        hab]

/-- Second marginal of `cornerClonerChannel n` equals `depolarizingMap n (m₂ d)`. -/
theorem partialTraceLeft_comp_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    Matrix.partialTraceLeftLinearMap n n ∘ₗ cornerClonerChannel n =
      Matrix.depolarizingMap n (m₂ (Fintype.card n)) :=
  partialTrace_corner_aux hcard _
    (by rw [Matrix.partialTraceLeftLinearMap_apply, Matrix.partialTraceLeft_one])
    fun α β hab ρ ↦ by
      rw [Matrix.partialTraceLeftLinearMap_apply, partialTraceLeft_conj_one_add_flip_unscaled,
        hab]

/-- `cornerClonerChannel n` is a quantum channel for all `2 ≤ Fintype.card n`. -/
theorem isQuantumChannel_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) : Matrix.IsQuantumChannel (cornerClonerChannel n) :=
  (Matrix.isQuantumChannel_iff).mpr ⟨isCompletelyPositiveMap_cornerClonerChannel hcard,
    (Matrix.isTracePreservingMap_iff).mpr fun ρ ↦ by
      rw [← Matrix.trace_partialTraceRight, ← Matrix.partialTraceRightLinearMap_apply,
        ← LinearMap.comp_apply, partialTraceRight_comp_cornerClonerChannel hcard,
        Matrix.trace_depolarizingMap]⟩

/-- `cornerClonerChannel n` is a joint channel for two copies of `depolarizingMap n (m₂ d)`
(`app:Gamma_J`, line 1633). -/
theorem isJointChannel_cornerClonerChannel {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    Matrix.IsJointChannel (cornerClonerChannel n)
      (Matrix.depolarizingMap n (m₂ (Fintype.card n)))
      (Matrix.depolarizingMap n (m₂ (Fintype.card n))) :=
  (Matrix.isJointChannel_iff _ _ _).mpr ⟨isQuantumChannel_cornerClonerChannel hcard,
    partialTraceRight_comp_cornerClonerChannel hcard,
    partialTraceLeft_comp_cornerClonerChannel hcard⟩

end ExtremalCloners

end Papers.arxiv_2502_19871
