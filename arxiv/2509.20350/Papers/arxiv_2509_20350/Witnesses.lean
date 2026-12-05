module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.CorrelationSet
public import Papers.arxiv_2509_20350.MagicSquareTightness
public import Papers.arxiv_2509_20350.TraceTest
public import Papers.arxiv_2509_20350.TwoOfNCHSH
public import Papers.arxiv_2509_20350.TwoOfNMagicSquare
import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2509.20350`)

This module provides unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for all
headline theorems in `Papers.arxiv_2509_20350`:

* `chshNoiseModel_depolarizedEpr`: for every `ρ ∈ (0, 1)`, the depolarized EPR state
  `depolarizedEpr ρ` satisfies `ChshNoiseModel ρ (depolarizedEpr ρ)`.
* `witness_chsh_violation_and_self_test`: joint inhabitation of `thm_chsh_violation_upper_bound`,
  `thm_chsh_self_test`, and `thm_correlation_set_disk_upper` on `depolarizedEpr (4 / 5)`.
* `witness_two_of_n_chsh_self_test`: joint inhabitation of `thm_two_of_n_chsh_value_upper_bound`
  and `thm_two_of_n_chsh_self_test` for `n = n' = 2`, `ρ = 4 / 5`.
* `witness_mgs_value_and_self_test`: joint inhabitation of `thm_mgs_winning_rate_upper_bound` and
  `thm_mgs_self_test` on `depolarizedTwoEpr (4 / 5)`.
* `witness_two_of_n_mgs_rigidity`: joint inhabitation of `thm_two_of_n_mgs_value_upper_bound` and
  `thm_two_of_n_mgs_rigidity` for `n = n' = 2`, `ρ = 4 / 5`.
* `witness_chsh_trace_test`: joint inhabitation of `prop_chsh_trace_test` on `depolarizedEpr (4/5)`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### `ChshNoiseModel` witness for `depolarizedEpr ρ` -/

section DepolarizedEprWitness

private theorem embedAt_zero_w {ι : Type*} [DecidableEq ι] {n : ℕ} (ℓ : Fin n) :
    embedAt ℓ (0 : Matrix ι ι ℂ) = 0 := by
  ext u v
  rw [embedAt_eq, tensorProd_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp)

private theorem embedAt_sum_w {ι α : Type*} [DecidableEq ι] {n : ℕ} (ℓ : Fin n)
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    embedAt ℓ (∑ a ∈ s, f a) = ∑ a ∈ s, embedAt ℓ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedAt_zero_w]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedAt_add, ih, Finset.sum_insert ha]

private theorem trace_pauli_depolarizedEpr (ρ : ℝ) (u v : Fin 3 → ℝ) :
    (((TauCeti.pauli u ⊗ₖ TauCeti.pauli v) * depolarizedEpr ρ).trace).re =
      ρ * (u 0 * v 0 - u 1 * v 1 + u 2 * v 2) := by
  have hexp (w : Fin 3 → ℝ) :
      TauCeti.pauli w = (w 0 : ℂ) • pauliMat 1 + (w 1 : ℂ) • pauliMat 2 +
        (w 2 : ℂ) • pauliMat 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.pauli_apply, pauliMat_one, pauliMat_two, pauliMat_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hconj (i : Fin 4) :
      pauliConjBasis.elem i = (if i = 2 then (-1 : ℂ) else 1) • pauliMat i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauliConjBasis_elem, pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three,
        TauCeti.pauli_apply]
  have hcorr (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
      (((pauliMat i ⊗ₖ pauliMat j) * depolarizedEpr ρ).trace).re =
        if i = j then (if i = 2 then -ρ else ρ) else 0 := by
    have h1 := corrMatrix_depolarizedEpr ρ i j
    have hcm := corrMatrix_apply (depolarizedEpr ρ) pauliBasis pauliConjBasis i j
    rw [hcm, pauliBasis_elem, hconj j, trace_mul_comm] at h1
    have hsm : (pauliMat i ⊗ₖ ((if j = 2 then (-1 : ℂ) else 1) • pauliMat j)) =
        (if j = 2 then (-1 : ℂ) else 1) • (pauliMat i ⊗ₖ pauliMat j) := by
      ext ⟨a, b⟩ ⟨c, d⟩; split_ifs <;> simp [kroneckerMap_apply]
    rw [hsm, Matrix.smul_mul, trace_smul, smul_eq_mul] at h1
    by_cases hj2 : j = 2
    · subst hj2
      simp only [ite_true, neg_mul, one_mul, Complex.neg_re] at h1
      by_cases hij : i = 2
      · subst hij; simp only [ite_true, hi, ite_false] at h1 ⊢; linarith
      · simp only [hij, ite_false] at h1 ⊢; linarith
    · simp only [hj2, ite_false, one_mul] at h1
      by_cases hij : i = j
      · subst hij; simp only [ite_true, hi, hj2, ite_false] at h1 ⊢; exact h1
      · simp only [hij, ite_false] at h1 ⊢; exact h1
  have hlin (A₁ A₂ A₃ B₁ B₂ B₃ : Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
      (((a₁ : ℂ) • A₁ + (a₂ : ℂ) • A₂ + (a₃ : ℂ) • A₃) ⊗ₖ
        ((b₁ : ℂ) • B₁ + (b₂ : ℂ) • B₂ + (b₃ : ℂ) • B₃)) =
      (a₁ * b₁ : ℝ) • (A₁ ⊗ₖ B₁) + (a₁ * b₂ : ℝ) • (A₁ ⊗ₖ B₂) + (a₁ * b₃ : ℝ) • (A₁ ⊗ₖ B₃) +
      (a₂ * b₁ : ℝ) • (A₂ ⊗ₖ B₁) + (a₂ * b₂ : ℝ) • (A₂ ⊗ₖ B₂) + (a₂ * b₃ : ℝ) • (A₂ ⊗ₖ B₃) +
      (a₃ * b₁ : ℝ) • (A₃ ⊗ₖ B₁) + (a₃ * b₂ : ℝ) • (A₃ ⊗ₖ B₂) + (a₃ * b₃ : ℝ) • (A₃ ⊗ₖ B₃) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    push_cast
    ring
  rw [hexp u, hexp v, hlin]
  simp only [add_mul, trace_add, Complex.add_re, Matrix.smul_mul, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  rw [hcorr 1 1 (by decide) (by decide), hcorr 1 2 (by decide) (by decide),
    hcorr 1 3 (by decide) (by decide), hcorr 2 1 (by decide) (by decide),
    hcorr 2 2 (by decide) (by decide), hcorr 2 3 (by decide) (by decide),
    hcorr 3 1 (by decide) (by decide), hcorr 3 2 (by decide) (by decide),
    hcorr 3 3 (by decide) (by decide)]
  norm_num
  ring

/-- For every `ρ ∈ (0, 1)`, the depolarized EPR pair `depolarizedEpr ρ` satisfies
`ChshNoiseModel ρ (depolarizedEpr ρ)`. -/
theorem chshNoiseModel_depolarizedEpr {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ChshNoiseModel ρ (depolarizedEpr ρ) where
  rho_pos := hρ0
  rho_lt_one := hρ1
  isDensity := by
    have htr_epr : normTrace eprState = (4 : ℂ)⁻¹ := by
      rw [normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
        Fintype.card_fin]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [depolarizedEpr_eq, depolarizingChannel_eq, htr_epr, smul_smul]
      have hpsd_epr : eprState.PosSemidef := by rw [eprState_eq]; exact posSemidef_pureState _
      refine (hpsd_epr.smul ?_).add (PosSemidef.one.smul ?_)
      · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨hρ0.le, rfl⟩
      · have h1 : (((1 - ρ : ℝ) : ℂ) * (4 : ℂ)⁻¹) = (((1 - ρ) / 4 : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by linarith, rfl⟩
    · rw [depolarizedEpr_eq, depolarizingChannel_eq, trace_add, trace_smul, trace_smul,
        trace_smul, trace_one, htr_epr, eprState_eq, trace_pureState, norm_maxEntangled,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      norm_num
  maxMixed := by
    have htr_epr : normTrace eprState = (4 : ℂ)⁻¹ := by
      rw [normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
        Fintype.card_fin]
      norm_num
    have h12 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    constructor
    · ext i j
      rw [partialTraceRight_apply, depolarizedEpr_eq, depolarizingChannel_eq, htr_epr]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, eprState_eq, pureState_apply, maxEntangled_apply, h12] <;> ring
    · ext i j
      rw [partialTraceLeft_apply, depolarizedEpr_eq, depolarizingChannel_eq, htr_epr]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, eprState_eq, pureState_apply, maxEntangled_apply, h12] <;> ring
  maxCorr_le := by
    rw [quantumMaximalCorrelation_eq]
    refine csSup_le ?_ ?_
    · refine ⟨|((pauliZ₂ ⊗ₖ pauliZ₂) * depolarizedEpr ρ).trace.re|,
        pauliZ₂, pauliZ₂, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _
      · rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _
      · rw [pauliZ₂_eq]; exact TauCeti.trace_pauli _
      · rw [pauliZ₂_eq]; exact TauCeti.trace_pauli _
      · rw [pauliZ₂_eq, TauCeti.pauli_mul_self]
        have h : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
          norm_num [dotProduct, Fin.sum_univ_three]
        rw [h, Complex.ofReal_one, one_smul, normTrace_one, Complex.one_re]
      · rw [pauliZ₂_eq, TauCeti.pauli_mul_self]
        have h : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
          norm_num [dotProduct, Fin.sum_univ_three]
        rw [h, Complex.ofReal_one, one_smul, normTrace_one, Complex.one_re]
    · rintro r ⟨P, Q, hPh, hQh, hPtr, hQtr, hP2, hQ2, rfl⟩
      set u := TauCeti.pauliCoord P
      set v := TauCeti.pauliCoord Q
      have hP_eq : P = TauCeti.pauli u := (TauCeti.pauli_pauliCoord hPh hPtr).symm
      have hQ_eq : Q = TauCeti.pauli v := (TauCeti.pauli_pauliCoord hQh hQtr).symm
      have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have h1 : normFrob P ^ 2 = 1 := by rw [normFrob_sq, hsInner_eq, hPh.eq, hP2]
        rw [hP_eq, normFrob_pauli_sq] at h1
        simpa [dotProduct, Fin.sum_univ_three, sq] using h1
      have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
        have h1 : normFrob Q ^ 2 = 1 := by rw [normFrob_sq, hsInner_eq, hQh.eq, hQ2]
        rw [hQ_eq, normFrob_pauli_sq] at h1
        simpa [dotProduct, Fin.sum_univ_three, sq] using h1
      rw [hP_eq, hQ_eq, trace_pauli_depolarizedEpr, abs_mul, abs_of_pos hρ0]
      have hcs : |u 0 * v 0 - u 1 * v 1 + u 2 * v 2| ≤ 1 := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 + v 2)]
        · nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 - v 2)]
      nlinarith

end DepolarizedEprWitness

/-! ### Commuting product POVM helper -/

section ProductPOVMHelper

/-- Product POVM on two distinct registers `i ≠ j` of `Fin n' → ι`. -/
private noncomputable def embedProductPOVM {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Fintype B] {n' : ℕ} (i j : Fin n') (hij : i ≠ j)
    (M : POVM A ι) (N : POVM B ι) : POVM (A × B) (Fin n' → ι) where
  effect p := embedAt i (M.effect p.1) * embedAt j (N.effect p.2)
  posSemidef p := by
    set RM := CFC.sqrt (M.effect p.1)
    set RN := CFC.sqrt (N.effect p.2)
    have hRM : RM.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hRN : RN.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hRM2 : RM * RM = M.effect p.1 := CFC.sqrt_mul_sqrt_self _ (M.posSemidef p.1).nonneg
    have hRN2 : RN * RN = N.effect p.2 := CFC.sqrt_mul_sqrt_self _ (N.posSemidef p.2).nonneg
    have heq : (embedAt i RM * embedAt j RN)ᴴ * (embedAt i RM * embedAt j RN) =
        embedAt i (M.effect p.1) * embedAt j (N.effect p.2) := by
      rw [conjTranspose_mul, embedAt_conjTranspose, embedAt_conjTranspose, hRM.isHermitian.eq,
        hRN.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (embedAt i RM), embedAt_mul_same,
        hRM2, ← Matrix.mul_assoc (embedAt j RN), embedAt_mul_comm hij.symm, Matrix.mul_assoc,
        embedAt_mul_same, hRN2]
    rw [← heq]
    exact posSemidef_conjTranspose_mul_self _
  sum_effect := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← embedAt_sum_w, M.sum_effect, N.sum_effect,
      embedAt_one, Matrix.one_mul]

private theorem embedProductPOVM_symm {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [Fintype B] {n' : ℕ} (i j : Fin n') (hij : i ≠ j)
    (M : POVM A ι) (N : POVM B ι) (a : A) (b : B) :
    (embedProductPOVM j i hij.symm N M).effect (b, a) =
      (embedProductPOVM i j hij M N).effect (a, b) :=
  embedAt_mul_comm hij.symm _ _

end ProductPOVMHelper

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

section HeadlineWitnesses

/-- Joint non-vacuity witness for `thm_chsh_violation_upper_bound`, `thm_chsh_self_test`, and
`thm_correlation_set_disk_upper` on `n = 1`, `ρ = 4 / 5`, `Ψ = depolarizedEpr (4 / 5)`,
`ε_v = 0`, `ε_tr = 0`. -/
theorem witness_chsh_violation_and_self_test :
    ∃ (ρ ε_v ε_tr : ℝ) (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (P Q : Bool → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ),
      ChshNoiseModel ρ Ψ ∧
      (∀ x, IsObservable (P x)) ∧ (∀ y, IsObservable (Q y)) ∧
      chshTraceError P Q ≤ ε_tr ∧ 0 ≤ ε_v ∧
      2 * Real.sqrt 2 * ρ - ε_v ≤ chshViolation (bipartiteTensorPower 1 Ψ) P Q ∧
      2 < chshViolation (bipartiteTensorPower 1 Ψ) P Q ∧
      Real.sqrt (Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 5000 := by
  let P : Bool → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    fun x => embedAt ⟨0, Nat.zero_lt_one⟩ (if x then pauliX₂ else pauliZ₂)
  let Q : Bool → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    fun y => embedAt ⟨0, Nat.zero_lt_one⟩
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ₂ + (if y then -pauliX₂ else pauliX₂)))
  obtain ⟨hP, hQ, htr, hvio⟩ := thm_chsh_violation_tight (n := 1) (ρ := (4 / 5 : ℝ))
  refine ⟨4 / 5, 0, 0, depolarizedEpr (4 / 5), P, Q,
    chshNoiseModel_depolarizedEpr (by norm_num) (by norm_num),
    hP, hQ, by dsimp only [P, Q]; rw [htr], le_rfl,
    by dsimp only [P, Q]; rw [hvio]; linarith, ?_, ?_⟩
  · dsimp only [P, Q]; rw [hvio]
    have hs2 : (5 / 4 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  · norm_num

/-- Joint non-vacuity witness for `thm_two_of_n_chsh_value_upper_bound` and
`thm_two_of_n_chsh_self_test` on `n = 2`, `n' = 2`, `ρ = 4 / 5`, `Ψ = depolarizedEpr (4 / 5)`,
`ε_v = 0`, `ε_tr = 0`. -/
theorem witness_two_of_n_chsh_self_test :
    ∃ (ρ ε_v ε_tr : ℝ) (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (S : TwoOfNChshStrategy 2 2),
      ChshNoiseModel ρ Ψ ∧
      S.HasTraceBound ε_tr ∧ 0 ≤ ε_v ∧
      1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ≤ S.winProb Ψ ∧
      3 / 4 < 1 / 2 + Real.sqrt 2 * ρ / 4 - ε_v ∧
      (2 : ℝ) * Real.sqrt (ε_v / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 70000 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let Aloc : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun x => if x then pauliX₂ else pauliZ₂
  let Bloc : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    TauCeti.pauli ![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹]
  have hAloc_tb (x : Bool) : IsTracelessBinary (Aloc x) := by
    cases x
    · simp only [Aloc, Bool.false_eq_true, ite_false]
      refine ⟨⟨by rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _, by
        rw [pauliZ₂_eq, TauCeti.pauli_mul_self]
        norm_num [dotProduct, Fin.sum_univ_three]⟩, by rw [pauliZ₂_eq]; exact TauCeti.trace_pauli _⟩
    · simp only [Aloc, ite_true]
      refine ⟨⟨by rw [pauliX₂_eq]; exact TauCeti.isHermitian_pauli _, by
        rw [pauliX₂_eq, TauCeti.pauli_mul_self]
        norm_num [dotProduct, Fin.sum_univ_three]⟩, by rw [pauliX₂_eq]; exact TauCeti.trace_pauli _⟩
  have hBloc_tb (y : Bool) : IsTracelessBinary (Bloc y) := by
    refine ⟨⟨TauCeti.isHermitian_pauli _, ?_⟩, TauCeti.trace_pauli _⟩
    rw [TauCeti.pauli_mul_self]
    have hdot : (![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] :
        Fin 3 → ℝ) ⬝ᵥ
        ![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] = 1 := by
      cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, neg_mul_neg]
      all_goals field_simp [hs2.ne']; linarith [hs2_sq]
    rw [hdot, Complex.ofReal_one, one_smul]
  let aLocPOVM (x : Bool) : POVM Bool (Fin 2) := binaryPOVM (Aloc x) (hAloc_tb x).isBinary
  let bLocPOVM (y : Bool) : POVM Bool (Fin 2) := binaryPOVM (Bloc y) (hBloc_tb y).isBinary
  let aEmb (i : Fin 2) (x : Bool) : POVM Bool (Fin 2 → Fin 2) :=
    binaryPOVM (embedAt i (Aloc x))
      ⟨embedAt_isHermitian i (hAloc_tb x).isBinary.isHermitian, by
        rw [embedAt_mul_same, (hAloc_tb x).isBinary.mul_self, embedAt_one]⟩
  let bEmb (i : Fin 2) (y : Bool) : POVM Bool (Fin 2 → Fin 2) :=
    binaryPOVM (embedAt i (Bloc y))
      ⟨embedAt_isHermitian i (hBloc_tb y).isBinary.isHermitian, by
        rw [embedAt_mul_same, (hBloc_tb y).isBinary.mul_self, embedAt_one]⟩
  let S : TwoOfNChshStrategy 2 2 :=
    { aliceSingle := aEmb
      bobSingle := bEmb
      alicePair := fun i j hij y z => embedProductPOVM i j hij (aLocPOVM y) (aLocPOVM z)
      bobPair := fun i j hij y z => embedProductPOVM i j hij (bLocPOVM y) (bLocPOVM z)
      alicePair_symm := fun i j hij y z a b =>
        embedProductPOVM_symm i j hij (aLocPOVM y) (aLocPOVM z) a b
      bobPair_symm := fun i j hij y z a b =>
        embedProductPOVM_symm i j hij (bLocPOVM y) (bLocPOVM z) a b }
  have haSingle (i : Fin 2) (x : Bool) : (S.aliceSingle i x).observable = embedAt i (Aloc x) :=
    binaryPOVM_observable _ _
  have hbSingle (i : Fin 2) (y : Bool) : (S.bobSingle i y).observable = embedAt i (Bloc y) :=
    binaryPOVM_observable _ _
  have hfirst_eq {M N : POVM Bool (Fin 2)} {i j : Fin 2} (hij : i ≠ j) :
      pairFirstObs (embedProductPOVM i j hij M N) = embedAt i M.observable := by
    rw [pairFirstObs_eq]
    have hN : N.effect false + N.effect true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using N.sum_effect
    have hsum1 (a : Bool) :
        embedAt i (M.effect a) * embedAt j (N.effect false) +
          embedAt i (M.effect a) * embedAt j (N.effect true) = embedAt i (M.effect a) := by
      rw [← mul_add, ← embedAt_add, hN, embedAt_one, Matrix.mul_one]
    change (embedAt i (M.effect false) * embedAt j (N.effect false) +
        embedAt i (M.effect false) * embedAt j (N.effect true)) -
        embedAt i (M.effect true) * embedAt j (N.effect false) -
        embedAt i (M.effect true) * embedAt j (N.effect true) = embedAt i M.observable
    rw [sub_sub, hsum1 false, hsum1 true, ← embedAt_sub, POVM.observable]
  have haMarg (i j : Fin 2) (hij : i ≠ j) (x z : Bool) :
      S.aliceMargObs i j hij x z = embedAt i (Aloc x) := by
    rw [TwoOfNChshStrategy.aliceMargObs_eq, hfirst_eq, binaryPOVM_observable]
  have hbMarg (i j : Fin 2) (hij : i ≠ j) (y z : Bool) :
      S.bobMargObs i j hij y z = embedAt i (Bloc y) := by
    rw [TwoOfNChshStrategy.bobMargObs_eq, hfirst_eq, binaryPOVM_observable]
  have htr : S.HasTraceBound 0 := by
    refine ⟨le_rfl, fun i x => ?_, fun i y => ?_, fun i j hij y z => ?_, fun i j hij y z => ?_⟩
    · rw [haSingle, normTrace_embedAt, normTrace_eq, (hAloc_tb x).trace_eq_zero, mul_zero,
        Complex.zero_re, abs_zero]
    · rw [hbSingle, normTrace_embedAt, normTrace_eq, (hBloc_tb y).trace_eq_zero, mul_zero,
        Complex.zero_re, abs_zero]
    · rw [hbMarg, normTrace_embedAt, normTrace_eq, (hBloc_tb y).trace_eq_zero, mul_zero,
        Complex.zero_re, abs_zero]
    · rw [haMarg, normTrace_embedAt, normTrace_eq, (hAloc_tb y).trace_eq_zero, mul_zero,
        Complex.zero_re, abs_zero]
  have hvio_i (i : Fin 2) :
      chshViolation (bipartiteTensorPower 2 (depolarizedEpr (4 / 5)))
        (fun x => embedAt i (Aloc x)) (fun y => embedAt i (Bloc y)) =
      2 * Real.sqrt 2 * (4 / 5 : ℝ) := by
    have hpair (M N : Matrix (Fin 2) (Fin 2) ℂ) :
        ((embedAt i M ⊗ₖ embedAt i N) *
          bipartiteTensorPower 2 (depolarizedEpr (4 / 5))).trace =
        ((M ⊗ₖ N) * depolarizedEpr (4 / 5)).trace := by
      rw [embedAt_eq, embedAt_eq, trace_kronecker_tensorProd_bipartiteTensorPower,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest : ∏ t ∈ Finset.univ.erase i,
          ((Function.update (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M t ⊗ₖ
            Function.update (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i N t) *
            depolarizedEpr (4 / 5)).trace = 1 :=
        Finset.prod_eq_one fun t ht => by
          have hne : t ≠ i := (Finset.mem_erase.mp ht).1
          simp only [Function.update_of_ne hne, one_kronecker_one, Matrix.one_mul]
          exact (chshNoiseModel_depolarizedEpr (ρ := 4 / 5) (by norm_num)
            (by norm_num)).isDensity.trace_eq_one
      rw [hrest, mul_one]
    have hlin : embedAt i (Aloc false) ⊗ₖ (embedAt i (Bloc false) + embedAt i (Bloc true)) +
        embedAt i (Aloc true) ⊗ₖ (embedAt i (Bloc false) - embedAt i (Bloc true)) =
        embedAt i (Aloc false) ⊗ₖ embedAt i (Bloc false) +
        embedAt i (Aloc false) ⊗ₖ embedAt i (Bloc true) +
        embedAt i (Aloc true) ⊗ₖ embedAt i (Bloc false) -
        embedAt i (Aloc true) ⊗ₖ embedAt i (Bloc true) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
    rw [chshViolation_eq, hlin, sub_mul, add_mul, add_mul, trace_sub, trace_add, trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, hpair, hpair, hpair, hpair]
    simp only [Aloc, Bloc, Bool.false_eq_true, ite_false, ite_true, pauliZ₂_eq, pauliX₂_eq,
      trace_pauli_depolarizedEpr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp [hs2.ne']
    nlinarith [hs2_sq]
  have hwin : S.winProb (depolarizedEpr (4 / 5)) = 1 / 2 + Real.sqrt 2 * (4 / 5 : ℝ) / 4 := by
    rw [TwoOfNChshStrategy.winProb_eq]
    dsimp only
    have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 ≠ p.2).card = 2 := by decide
    have hterm (p : Fin 2 × Fin 2) (hp : p ∈ Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 ≠ p.2)
        (z : Bool) :
        (if h : p.1 ≠ p.2 then
          (1 / 2 + chshViolation (bipartiteTensorPower 2 (depolarizedEpr (4 / 5)))
            (fun x => (S.aliceSingle p.1 x).observable)
            (fun y => S.bobMargObs p.1 p.2 h y z) / 8) +
          (1 / 2 + chshViolation (bipartiteTensorPower 2 (depolarizedEpr (4 / 5)))
            (fun x => S.aliceMargObs p.1 p.2 h x z)
            (fun y => (S.bobSingle p.1 y).observable) / 8)
        else 0) = 2 * (1 / 2 + Real.sqrt 2 * (4 / 5 : ℝ) / 4) := by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      split_ifs
      simp_rw [haSingle, hbSingle, haMarg, hbMarg, hvio_i]
      ring
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun z _ => hterm p hp z]
    simp [Finset.sum_const, hcard]
    ring
  refine ⟨4 / 5, 0, 0, depolarizedEpr (4 / 5), S,
    chshNoiseModel_depolarizedEpr (by norm_num) (by norm_num),
    htr, le_rfl, by rw [hwin]; linarith, ?_, ?_⟩
  · have hs2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  · norm_num

/-- Joint non-vacuity witness for `thm_mgs_winning_rate_upper_bound` and `thm_mgs_self_test` on
`n = 1`, `ρ = 4 / 5`, `ε_win = 0`, `ε_tr = 0`. -/
theorem witness_mgs_value_and_self_test :
    ∃ (ρ ε_win ε_tr : ℝ)
      (alice : MSLine → POVM (Fin 3 → Bool) (Fin 1 → Fin 2 × Fin 2))
      (bob : MSCell → POVM Bool (Fin 1 → Fin 2 × Fin 2)),
      0 < ρ ∧ ρ < 1 ∧ 0 ≤ ε_win ∧
      msTraceError alice bob ≤ ε_tr ∧
      (1 + ρ) / 2 - ε_win ≤
        msWinProb (bipartiteTensorPower 1 (depolarizedTwoEpr ρ)) alice bob ∧
      Real.sqrt (ε_win / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 60000 := by
  obtain ⟨htr, _, _, hwin⟩ := thm_mgs_winning_rate_tight (n := 1) 0 (4 / 5 : ℝ)
  refine ⟨4 / 5, 0, 0, msCanonicalAlice 1 0, msCanonicalBob 1 0,
    by norm_num, by norm_num, le_rfl, by rw [htr], by rw [hwin]; linarith, by norm_num⟩

/-- Joint non-vacuity witness for `thm_two_of_n_mgs_value_upper_bound` and
`thm_two_of_n_mgs_rigidity` on `n = 2`, `n' = 2`, `ρ = 4 / 5`, `ε_win = 0`, `ε_tr = 0`. -/
theorem witness_two_of_n_mgs_rigidity :
    ∃ (ρ ε_win ε_tr : ℝ) (S : TwoOfNMagicSquareStrategy 2 2),
      0 < ρ ∧ ρ < 1 ∧ 0 ≤ ε_win ∧
      S.HasTraceBound ε_tr ∧
      (1 + ρ) / 2 - ε_win ≤ S.winProb (bipartiteTensorPower 2 (depolarizedTwoEpr ρ)) ∧
      (2 : ℝ) * Real.sqrt (ε_win / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 70000000 := by
  let S : TwoOfNMagicSquareStrategy 2 2 :=
    { aliceSingle := fun i => msCanonicalBob 2 i
      bobSingle := fun i => msCanonicalBob 2 i
      alicePair := fun i j hij x y =>
        embedProductPOVM i j hij (msCanonicalLocalAlice x) (msCanonicalLocalAlice y)
      bobPair := fun i j hij x y =>
        embedProductPOVM i j hij (msCanonicalLocalAlice x) (msCanonicalLocalAlice y)
      alicePair_symm := fun i j hij x y a b =>
        embedProductPOVM_symm i j hij (msCanonicalLocalAlice x) (msCanonicalLocalAlice y) a b
      bobPair_symm := fun i j hij x y a b =>
        embedProductPOVM_symm i j hij (msCanonicalLocalAlice x) (msCanonicalLocalAlice y) a b }
  have hfirst_obs (i j : Fin 2) (hij : i ≠ j) (x y : MSLine) (pos : Fin 3) :
      msPairFirstObs (embedProductPOVM i j hij (msCanonicalLocalAlice x)
        (msCanonicalLocalAlice y)) pos =
      embedAt i (msCanonicalTable (msLineCell x pos).1 (msLineCell x pos).2) := by
    rw [msPairFirstObs_eq]
    have hinner (a : Fin 3 → Bool) :
        (∑ b : Fin 3 → Bool, (boolSign (a pos) : ℂ) •
          (embedAt i ((msCanonicalLocalAlice x).effect a) *
            embedAt j ((msCanonicalLocalAlice y).effect b))) =
        (boolSign (a pos) : ℂ) • (msCanonicalAlice 2 i x).effect a := by
      rw [← Finset.smul_sum, ← Finset.mul_sum, ← embedAt_sum_w,
        (msCanonicalLocalAlice y).sum_effect, embedAt_one, Matrix.mul_one, msCanonicalAlice_effect]
    change ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, (boolSign (a pos) : ℂ) •
      (embedAt i ((msCanonicalLocalAlice x).effect a) *
        embedAt j ((msCanonicalLocalAlice y).effect b)) = _
    simp_rw [hinner]
    rw [← msLineObs_eq, msCanonicalAlice_lineObs]
  have hsecond_obs (i j : Fin 2) (hij : i ≠ j) (x y : MSLine) (pos : Fin 3) :
      msPairSecondObs (embedProductPOVM i j hij (msCanonicalLocalAlice x)
        (msCanonicalLocalAlice y)) pos =
      embedAt j (msCanonicalTable (msLineCell y pos).1 (msLineCell y pos).2) := by
    rw [msPairSecondObs_eq, Finset.sum_comm]
    have hinner (b : Fin 3 → Bool) :
        (∑ a : Fin 3 → Bool, (boolSign (b pos) : ℂ) •
          (embedAt i ((msCanonicalLocalAlice x).effect a) *
            embedAt j ((msCanonicalLocalAlice y).effect b))) =
        (boolSign (b pos) : ℂ) • (msCanonicalAlice 2 j y).effect b := by
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← embedAt_sum_w,
        (msCanonicalLocalAlice x).sum_effect, embedAt_one, Matrix.one_mul, msCanonicalAlice_effect]
    change ∑ b : Fin 3 → Bool, ∑ a : Fin 3 → Bool, (boolSign (b pos) : ℂ) •
      (embedAt i ((msCanonicalLocalAlice x).effect a) *
        embedAt j ((msCanonicalLocalAlice y).effect b)) = _
    simp_rw [hinner]
    rw [← msLineObs_eq, msCanonicalAlice_lineObs]
  have htr_tbl (i : Fin 2) (z : MSCell) :
      |(normTrace (embedAt i (msCanonicalTable z.1 z.2))).re| ≤ 0 := by
    rw [normTrace_embedAt, normTrace_eq, (msCanonicalTable_isTracelessBinary z.1 z.2).trace_eq_zero,
      mul_zero, Complex.zero_re, abs_zero]
  have htr : S.HasTraceBound 0 :=
    ⟨le_rfl,
      fun i z => by simpa [S, msCanonicalBob_observable] using htr_tbl i z,
      fun i z => by simpa [S, msCanonicalBob_observable] using htr_tbl i z,
      fun i j hij x y pos => by
        simpa [S, hfirst_obs i j hij x y pos] using htr_tbl i (msLineCell x pos),
      fun i j hij x y pos => by
        simpa [S, hsecond_obs i j hij x y pos] using htr_tbl j (msLineCell y pos),
      fun i j hij x y pos => by
        simpa [S, hfirst_obs i j hij x y pos] using htr_tbl i (msLineCell x pos),
      fun i j hij x y pos => by
        simpa [S, hsecond_obs i j hij x y pos] using htr_tbl j (msLineCell y pos)⟩
  set φ := bipartiteTensorPower 2 (depolarizedTwoEpr (4 / 5 : ℝ))
  have hswap (A B : Matrix (Fin 2 → Fin 2 × Fin 2) (Fin 2 → Fin 2 × Fin 2) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) :
      (((A ⊗ₖ B) * φ).trace).re = (((B ⊗ₖ A) * φ).trace).re := by
    rw [(trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := 2) (4 / 5) hA hB).1,
      (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := 2) (4 / 5) hB hA).2]
    have h1 : normTrace (twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) B * Aᵀ) =
        normTrace (A * twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) Bᵀ) := by
      calc normTrace (twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) B * Aᵀ)
          = normTrace ((twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) B * Aᵀ)ᵀ) :=
            (normTrace_transpose _).symm
        _ = normTrace (A * (twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) B)ᵀ) := by
            rw [transpose_mul, transpose_transpose]
        _ = normTrace (A * twoQubitPauliBasis.noisyObs (msDepolWeights (4 / 5)) Bᵀ) := by
            rw [twoQubitPauliBasis_noisyObs_transpose]
    rw [h1]
  have hbranch (i j : Fin 2) (hij : i ≠ j) (x y : MSLine) (pos : Fin 3) :
      (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
          (((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
            (S.bobSingle i (msLineCell x pos)).effect c) * φ).trace.re else 0) =
      ∑ a : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ a pos = c then
          (((msCanonicalAlice 2 i x).effect a ⊗ₖ
            (msCanonicalBob 2 i (msLineCell x pos)).effect c) * φ).trace.re else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hac : msTripleXor a = msParityTarget x ∧ a pos = c
    · rcases hac with ⟨ha, hc⟩
      simp only [ha, hc, true_and, and_true, ite_true]
      have hdrop (b : Fin 3 → Bool) :
          (if msTripleXor b = msParityTarget y then
            (((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
              (S.bobSingle i (msLineCell x pos)).effect c) * φ).trace.re else 0) =
          (((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
            (S.bobSingle i (msLineCell x pos)).effect c) * φ).trace.re := by
        by_cases hb : msTripleXor b = msParityTarget y
        · simp [hb]
        · have h0 : (msCanonicalLocalAlice y).effect b = 0 :=
            msCanonicalLocalAlice_effect_eq_zero y hb
          have he0 : (S.alicePair i j hij x y).effect (a, b) = 0 := by
            change embedAt i ((msCanonicalLocalAlice x).effect a) *
              embedAt j ((msCanonicalLocalAlice y).effect b) = 0
            rw [h0, embedAt_zero_w, Matrix.mul_zero]
          simp [hb, he0]
      simp_rw [hdrop]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
      have hk : (∑ b : Fin 3 → Bool,
          (S.alicePair i j hij x y).effect (a, b) ⊗ₖ (S.bobSingle i (msLineCell x pos)).effect c) =
          (msCanonicalAlice 2 i x).effect a ⊗ₖ
            (msCanonicalBob 2 i (msLineCell x pos)).effect c := by
        have hsumA : ∑ b : Fin 3 → Bool, (S.alicePair i j hij x y).effect (a, b) =
            (msCanonicalAlice 2 i x).effect a := by
          change ∑ b : Fin 3 → Bool, embedAt i ((msCanonicalLocalAlice x).effect a) *
            embedAt j ((msCanonicalLocalAlice y).effect b) = _
          rw [← Finset.mul_sum, ← embedAt_sum_w, (msCanonicalLocalAlice y).sum_effect, embedAt_one,
            Matrix.mul_one, msCanonicalAlice_effect]
        rw [← hsumA]
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
        simp [kroneckerMap_apply, Finset.sum_mul, S]
      rw [hk]
    · have h0 (b : Fin 3 → Bool) :
          ¬(msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c) :=
        fun h => hac ⟨h.1, h.2.2⟩
      simp [hac, h0]
  have hwin : S.winProb φ = (1 + (4 / 5 : ℝ)) / 2 := by
    rw [TwoOfNMagicSquareStrategy.winProb_eq]
    dsimp only
    have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 ≠ p.2).card = 2 := by decide
    have hp_sum (p : Fin 2 × Fin 2)
        (hp : p ∈ Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 ≠ p.2) :
        (∑ x : MSLine, ∑ y : MSLine, ∑ pos : Fin 3,
          if h : p.1 ≠ p.2 then
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
                (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) +
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
                (S.bobPair p.1 p.2 h x y).effect (a, b)) * φ).trace.re else 0)
          else 0) = 2 * 6 * 18 * ((1 + (4 / 5 : ℝ)) / 2) := by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hsw (x y : MSLine) (pos : Fin 3) :
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
              (S.bobPair p.1 p.2 hne x y).effect (a, b)) * φ).trace.re else 0) =
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.alicePair p.1 p.2 hne x y).effect (a, b) ⊗ₖ
              (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by
            split_ifs
            · exact hswap _ _ ((S.aliceSingle p.1 _).posSemidef c).isHermitian
                ((S.bobPair p.1 p.2 hne x y).posSemidef (a, b)).isHermitian
            · rfl
      have hdrop : (∑ x : MSLine, ∑ y : MSLine, ∑ pos : Fin 3,
          if h : p.1 ≠ p.2 then
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
                (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) +
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
                (S.bobPair p.1 p.2 h x y).effect (a, b)) * φ).trace.re else 0)
          else 0) =
          ∑ x : MSLine, ∑ y : MSLine, ∑ pos : Fin 3,
            ((∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.alicePair p.1 p.2 hne x y).effect (a, b) ⊗ₖ
                (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) +
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
                (S.bobPair p.1 p.2 hne x y).effect (a, b)) * φ).trace.re else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun pos _ => by split_ifs; rfl
      rw [hdrop]
      simp_rw [hsw, hbranch p.1 p.2 hne]
      have hconst_y : ∀ x : MSLine, (∑ _y : MSLine, ∑ pos : Fin 3,
          ((∑ a : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ a pos = c then
                (((msCanonicalAlice 2 p.1 x).effect a ⊗ₖ
                  (msCanonicalBob 2 p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) +
           (∑ a : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ a pos = c then
                (((msCanonicalAlice 2 p.1 x).effect a ⊗ₖ
                  (msCanonicalBob 2 p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0))) =
          12 * ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ a pos = c then
              (((msCanonicalAlice 2 p.1 x).effect a ⊗ₖ
                (msCanonicalBob 2 p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0 := by
        intro x
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_add_distrib]
        ring
      simp_rw [hconst_y, ← Finset.mul_sum]
      have htight := (thm_mgs_winning_rate_tight (n := 2) p.1 (4 / 5 : ℝ)).2.2.2
      rw [msWinProb_eq] at htight
      linarith
    rw [Finset.sum_congr rfl hp_sum]
    simp [Finset.sum_const, hcard]
    ring
  refine ⟨4 / 5, 0, 0, S, by norm_num, by norm_num, le_rfl, htr, by rw [hwin]; linarith,
    by norm_num⟩

/-- Joint non-vacuity witness for `prop_chsh_trace_test` on `n = 1`, `ρ = 4 / 5`,
`Ψ = depolarizedEpr (4 / 5)`, `t = 1`, `p = 1 / 2`. -/
theorem witness_chsh_trace_test :
    ∃ (ρ : ℝ) (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hΨ : ChshNoiseModel ρ Ψ)
      (P Q : Bool → POVM Bool (Fin 1 → Fin 2)) (t : ℕ) (p δ : ℝ),
      0 < t ∧ 0 < p ∧ p < 1 ∧ δ = Real.sqrt (2 * Real.log (2 / p) / t) ∧
      (∀ x : Bool, ENNReal.ofReal p ≤
        (PMF.pi fun _ : Fin t =>
          (P x).measureDensity (partialTraceRight (bipartiteTensorPower 1 Ψ))
            (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceRight).toOuterMeasure
          {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ}) ∧
      (∀ y : Bool, ENNReal.ofReal p ≤
        (PMF.pi fun _ : Fin t =>
          (Q y).measureDensity (partialTraceLeft (bipartiteTensorPower 1 Ψ))
            (isDensityMatrix_bipartiteTensorPower hΨ.isDensity).partialTraceLeft).toOuterMeasure
          {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ}) := by
  have hΨ := chshNoiseModel_depolarizedEpr (ρ := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hZ : IsBinaryObservable (embedAt (0 : Fin 1) pauliZ₂) :=
    ⟨embedAt_isHermitian 0 (by rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _), by
      rw [embedAt_mul_same, pauliZ₂_eq, TauCeti.pauli_mul_self]
      have h : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      rw [h, Complex.ofReal_one, one_smul, embedAt_one]⟩
  let M : POVM Bool (Fin 1 → Fin 2) := binaryPOVM (embedAt 0 pauliZ₂) hZ
  set δ : ℝ := Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ))
  have hδ_ge1 : (1 : ℝ) ≤ δ := by
    have hlog1 : (1 : ℝ) ≤ Real.log 4 := by
      have hexp : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    have harg : (1 : ℝ) ≤ 2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ) := by norm_num; linarith
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt harg
  have huniv : {ω : Fin 1 → Bool | |empiricalFreqPlus ω - 1 / 2| ≤ δ} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, empiricalFreqPlus_sub_half Nat.one_pos ω,
      Fin.sum_univ_one, Nat.cast_one, mul_one]
    cases ω 0 <;> norm_num <;> linarith
  have hpass_any (q : PMF Bool) :
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        (PMF.pi fun _ : Fin 1 => q).toOuterMeasure
          {ω | |empiricalFreqPlus ω - 1 / 2| ≤ δ} := by
    rw [huniv, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, PMF.tsum_coe]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  exact ⟨4 / 5, depolarizedEpr (4 / 5), hΨ, fun _ => M, fun _ => M, 1, 1 / 2, δ,
    Nat.one_pos, by norm_num, by norm_num, rfl, fun _ => hpass_any _, fun _ => hpass_any _⟩

end HeadlineWitnesses

end Papers.arxiv_2509_20350
