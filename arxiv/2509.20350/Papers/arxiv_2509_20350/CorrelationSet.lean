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

public import Papers.arxiv_2509_20350.CHSH
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traceless Noisy CHSH Correlation Set (`arXiv:2509.20350`, §3.2)

This module formalizes Section 3.2 of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`), characterizing
the projection `(S, S̃)` of the traceless noisy CHSH correlation set as the exact Euclidean disk
`S² + S̃² ≤ 8 ρ²`:

* `chshViolationAlt`: orthogonal CHSH Bell functional `S̃ = P₀ ⊗ (Q₀ + Q₁) + P₁ ⊗ (Q₁ - Q₀)`.
* `thm_correlation_set_disk_upper`: `s² + s̃² ≤ 8 ρ²` for any `ChshNoiseModel ρ Ψ` and any
  traceless observables `P, Q`.
* `thm_correlation_set_disk_boundary`: every boundary point `s² + s̃² = 8 ρ²` is attained on
  `(depolarizedEpr ρ)^{⊗ n}` by single-register Pauli measurements.
* `thm_correlation_set_disk_achievable`: every point `(s, s̃)` with `s² + s̃² ≤ 8 ρ²` is
  attained on `(depolarizedEpr ρ)^{⊗ n}` by traceless single-register observables.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

section CorrelationSet

/-- The orthogonal CHSH Bell direction `S̃ = P₀ ⊗ (Q₀ + Q₁) + P₁ ⊗ (Q₁ - Q₀)` obtained by
exchanging Bob's two inputs (`main.tex:2615–2636`). -/
noncomputable def chshViolationAlt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) : ℝ :=
  (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q true - Q false)) * φ).trace).re

theorem chshViolationAlt_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) :
    chshViolationAlt φ P Q =
      (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q true - Q false)) * φ).trace).re := by rfl

/-- **Disk upper bound for the traceless noisy correlation set** (§3.2, `main.tex:2653–2721`):
for any `ChshNoiseModel ρ Ψ` and any traceless observables `P, Q`, the projected correlator pair
`(s, s̃) = (chshViolation, chshViolationAlt)` satisfies `s² + s̃² ≤ 8 ρ²`. -/
theorem thm_correlation_set_disk_upper {n : ℕ} {ρ : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q = 0) :
    chshViolation (bipartiteTensorPower n Ψ) P Q ^ 2 +
      chshViolationAlt (bipartiteTensorPower n Ψ) P Q ^ 2 ≤ 8 * ρ ^ 2 := by
  obtain ⟨U, V, c, hU, hV, hc0, _, hc1_nn, hc1_le, hc2_le, hc3_nn, hc3_le, _, hrep⟩ :=
    chshNoiseModel_epr_rep hΨ
  set Un := tensorProd (fun _ : Fin n => U)
  set Vn := tensorProd (fun _ : Fin n => V)
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  set A : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x => Un * P x * Unᴴ
  set B : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y => (Vn * Q y * Vnᴴ)ᵀ
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
  have hA : ∀ x, IsObservable (A x) := fun x => (hP x).conj_unitary hUn
  have hB : ∀ y, IsObservable (B y) := fun y => ((hQ y).conj_unitary hVn).transpose
  have htrA (x : Bool) : |(normTrace (A x)).re| ≤ 0 := by
    rw [normTrace_conj_unitary hUn]
    have hle := (chshTraceError_le_iff P Q 0).mp htr.le
    cases x
    · exact hle.1.1
    · exact hle.1.2
  have hc0' : c' StandardONB.zeroIdx = 1 := by
    have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
        by simpa [Fintype.card_fin] using (StandardONB.zeroIdx (ι := Fin 2)).isLt⟩ : Fin 4) = 0 :=
      Fin.ext StandardONB.zeroIdx_val
    change c (StandardONB.zeroIdx (ι := Fin 2)) = 1
    exact (congrArg c h0).trans hc0
  have hci' (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i ≠ StandardONB.zeroIdx) : |c' i| ≤ ρ := by
    have hval : i.val ≠ 0 := fun h0 => hi (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
    have hlt : i.val < 4 := by simpa [Fintype.card_fin] using i.isLt
    change |c ⟨i.val, hlt⟩| ≤ ρ
    have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h1 with h | h | h
    · have : (⟨i.val, hlt⟩ : Fin 4) = 1 := Fin.ext h
      rw [this, abs_of_nonneg hc1_nn]; exact hc1_le
    · have : (⟨i.val, hlt⟩ : Fin 4) = 2 := Fin.ext h
      rw [this]; exact hc2_le.trans hc1_le
    · have : (⟨i.val, hlt⟩ : Fin 4) = 3 := Fin.ext h
      rw [this, abs_of_nonneg hc3_nn]; exact hc3_le.trans (hc2_le.trans hc1_le)
  have hA'_sq (x : Bool) : normFrob (pauliBasis.noisyObs c' (A x)) ^ 2 ≤ ρ ^ 2 := by
    simpa using normFrob_noisyObs_sq_le pauliBasis c' hΨ.rho_pos.le hΨ.rho_lt_one.le hc0' hci'
      (hA x) (htrA x)
  set a : ℝ := (((P false ⊗ₖ (Q false + Q true)) * bipartiteTensorPower n Ψ).trace).re
  set b : ℝ := (((P true ⊗ₖ (Q false - Q true)) * bipartiteTensorPower n Ψ).trace).re
  have hs_eq : chshViolation (bipartiteTensorPower n Ψ) P Q = a + b := by
    rw [chshViolation_eq, add_mul, trace_add, Complex.add_re]
  have hst_eq : chshViolationAlt (bipartiteTensorPower n Ψ) P Q = a - b := by
    have hneg : P true ⊗ₖ (Q true - Q false) = -(P true ⊗ₖ (Q false - Q true)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.neg_apply, Matrix.sub_apply, kroneckerMap_apply]
      ring
    rw [chshViolationAlt_eq, hneg, add_mul, Matrix.neg_mul, trace_add, trace_neg, Complex.add_re,
      Complex.neg_re, ← sub_eq_add_neg]
  have ha_eq : a = (hsInner (pauliBasis.noisyObs c' (A false)) (B false + B true)).re := by
    have hbr := (trace_kronecker_bipartiteTensorPower_eq_noisyObs hU hV c hrep
      (hP false).isHermitian ((hQ false).isHermitian.add (hQ true).isHermitian)).2
    have hBadd : (Vn * (Q false + Q true) * Vnᴴ)ᵀ = B false + B true := by
      simp only [B, mul_add, add_mul, transpose_add]
    rw [hsInner_eq, (pauliBasis.noisyObs_isHermitian c' (A false)).eq, ← hBadd]
    exact hbr
  have hb_eq : b = (hsInner (pauliBasis.noisyObs c' (A true)) (B false - B true)).re := by
    have hbr := (trace_kronecker_bipartiteTensorPower_eq_noisyObs hU hV c hrep
      (hP true).isHermitian ((hQ false).isHermitian.sub (hQ true).isHermitian)).2
    have hBsub : (Vn * (Q false - Q true) * Vnᴴ)ᵀ = B false - B true := by
      simp only [B, mul_sub, sub_mul, transpose_sub]
    rw [hsInner_eq, (pauliBasis.noisyObs_isHermitian c' (A true)).eq, ← hBsub]
    exact hbr
  have ha_sq : a ^ 2 ≤ ρ ^ 2 * normFrob (B false + B true) ^ 2 := by
    have hcs := re_hsInner_le (pauliBasis.noisyObs c' (A false)) (B false + B true)
    rw [← ha_eq] at hcs
    have hsq : a ^ 2 ≤ (normFrob (pauliBasis.noisyObs c' (A false)) *
        normFrob (B false + B true)) ^ 2 := by
      rw [← sq_abs a]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (normFrob_nonneg _) (normFrob_nonneg _))).mpr hcs
    rw [mul_pow] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hA'_sq false) (sq_nonneg _))
  have hb_sq : b ^ 2 ≤ ρ ^ 2 * normFrob (B false - B true) ^ 2 := by
    have hcs := re_hsInner_le (pauliBasis.noisyObs c' (A true)) (B false - B true)
    rw [← hb_eq] at hcs
    have hsq : b ^ 2 ≤ (normFrob (pauliBasis.noisyObs c' (A true)) *
        normFrob (B false - B true)) ^ 2 := by
      rw [← sq_abs b]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (normFrob_nonneg _) (normFrob_nonneg _))).mpr hcs
    rw [mul_pow] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hA'_sq true) (sq_nonneg _))
  have hpara : normFrob (B false + B true) ^ 2 + normFrob (B false - B true) ^ 2 =
      2 * (normFrob (B false) ^ 2 + normFrob (B true) ^ 2) := by
    rw [normFrob_add_sq, normFrob_sub_sq]; ring
  have hB0 : normFrob (B false) ^ 2 ≤ 1 := by
    have := (hB false).normFrob_le_one; nlinarith [normFrob_nonneg (B false)]
  have hB1 : normFrob (B true) ^ 2 ≤ 1 := by
    have := (hB true).normFrob_le_one; nlinarith [normFrob_nonneg (B true)]
  rw [hs_eq, hst_eq]
  nlinarith [sq_nonneg ρ]

/-- Helper computing `chshViolation` and `chshViolationAlt` for `P₀ = Z^{(0)}, P₁ = X^{(0)}`,
`Q₀ = (u Z + v X)^{(0)}, Q₁ = (u Z - v X)^{(0)}` on `(depolarizedEpr ρ)^{⊗ n}`. -/
private theorem chsh_correlators_single_register {n : ℕ} [NeZero n] (ρ u v : ℝ) :
    let P : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun x => embedAt ⟨0, NeZero.pos n⟩ (if x then pauliX₂ else pauliZ₂)
    let Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun y => embedAt ⟨0, NeZero.pos n⟩
        ((u : ℂ) • pauliZ₂ + (if y then -(v : ℂ) else (v : ℂ)) • pauliX₂)
    chshTraceError P Q = 0 ∧
    chshViolation (bipartiteTensorPower n (depolarizedEpr ρ)) P Q = 2 * ρ * (u + v) ∧
    chshViolationAlt (bipartiteTensorPower n (depolarizedEpr ρ)) P Q = 2 * ρ * (u - v) := by
  intro P Q
  have hQ_pauli (y : Bool) :
      (u : ℂ) • pauliZ₂ + (if y then -(v : ℂ) else (v : ℂ)) • pauliX₂ =
        TauCeti.pauli ![if y then -v else v, 0, u] := by
    cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliZ₂_eq, pauliX₂_eq, TauCeti.pauli_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
  have htr0 : chshTraceError P Q = 0 := by
    have hle : chshTraceError P Q ≤ 0 := by
      rw [chshTraceError_le_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ pauliZ₂)).re| ≤ 0
        rw [normTrace_embedAt, normTrace_eq, pauliZ₂_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ pauliX₂)).re| ≤ 0
        rw [normTrace_embedAt, normTrace_eq, pauliX₂_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ _)).re| ≤ 0
        rw [hQ_pauli false, normTrace_embedAt, normTrace_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ _)).re| ≤ 0
        rw [hQ_pauli true, normTrace_embedAt, normTrace_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
    exact le_antisymm hle (chshTraceError_nonneg P Q)
  have hpair (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      ((embedAt ⟨0, NeZero.pos n⟩ M ⊗ₖ embedAt ⟨0, NeZero.pos n⟩ N) *
        bipartiteTensorPower n (depolarizedEpr ρ)).trace =
      ((M ⊗ₖ N) * depolarizedEpr ρ).trace := by
    rw [embedAt_eq, embedAt_eq, trace_kronecker_tensorProd_bipartiteTensorPower,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n))]
    simp only [Function.update_self]
    have hrest : ∏ t ∈ Finset.univ.erase (⟨0, NeZero.pos n⟩ : Fin n),
        ((Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨0, NeZero.pos n⟩ M t ⊗ₖ
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ⟨0, NeZero.pos n⟩ N t) *
          depolarizedEpr ρ).trace = 1 :=
      Finset.prod_eq_one fun t ht => by
        have hne : t ≠ ⟨0, NeZero.pos n⟩ := (Finset.mem_erase.mp ht).1
        simp only [Function.update_of_ne hne, one_kronecker_one, Matrix.one_mul]
        rw [depolarizedEpr_eq, depolarizingChannel_eq, trace_add, trace_smul, trace_smul,
          trace_smul, trace_one, normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled,
          Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        norm_num
    rw [hrest, mul_one]
  have hdep_ZZ : (((pauliZ₂ ⊗ₖ pauliZ₂) * depolarizedEpr ρ).trace).re = ρ := by
    have h := corrMatrix_depolarizedEpr ρ (3 : Fin 4) (3 : Fin 4)
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [ite_true, h30, ite_false] at h
    have hca := corrMatrix_apply (depolarizedEpr ρ) pauliBasis pauliConjBasis
      (⟨3, by norm_num⟩ : Fin (Fintype.card (Fin 2) ^ 2))
      (⟨3, by norm_num⟩ : Fin (Fintype.card (Fin 2) ^ 2))
    have hZ : pauliBasis.elem ⟨3, by norm_num⟩ = pauliZ₂ := by
      change pauliBasis.elem (3 : Fin 4) = pauliZ₂
      rw [pauliBasis_elem, pauliMat_three, ← pauliZ₂_eq]
    have hZstar : pauliConjBasis.elem ⟨3, by norm_num⟩ = pauliZ₂ := by
      change pauliConjBasis.elem (3 : Fin 4) = pauliZ₂
      rw [pauliConjBasis_elem, pauliMat_three, ← pauliZ₂_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ₂_eq, TauCeti.pauli_apply]
    rw [hZ, hZstar, trace_mul_comm] at hca
    exact hca.symm.trans h
  have hdep_XX : (((pauliX₂ ⊗ₖ pauliX₂) * depolarizedEpr ρ).trace).re = ρ := by
    have h := corrMatrix_depolarizedEpr ρ (1 : Fin 4) (1 : Fin 4)
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [ite_true, h10, ite_false] at h
    have hca := corrMatrix_apply (depolarizedEpr ρ) pauliBasis pauliConjBasis
      (⟨1, by norm_num⟩ : Fin (Fintype.card (Fin 2) ^ 2))
      (⟨1, by norm_num⟩ : Fin (Fintype.card (Fin 2) ^ 2))
    have hX : pauliBasis.elem ⟨1, by norm_num⟩ = pauliX₂ := by
      change pauliBasis.elem (1 : Fin 4) = pauliX₂
      rw [pauliBasis_elem, pauliMat_one, ← pauliX₂_eq]
    have hXstar : pauliConjBasis.elem ⟨1, by norm_num⟩ = pauliX₂ := by
      change pauliConjBasis.elem (1 : Fin 4) = pauliX₂
      rw [pauliConjBasis_elem, pauliMat_one, ← pauliX₂_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX₂_eq, TauCeti.pauli_apply]
    rw [hX, hXstar, trace_mul_comm] at hca
    exact hca.symm.trans h
  have hQ_add : Q false + Q true = embedAt ⟨0, NeZero.pos n⟩ (((2 * u : ℝ) : ℂ) • pauliZ₂) := by
    simp only [Q, Bool.false_eq_true, ite_false, ite_true, ← embedAt_add]
    congr 1; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hQ_sub : Q false - Q true = embedAt ⟨0, NeZero.pos n⟩ (((2 * v : ℝ) : ℂ) • pauliX₂) := by
    simp only [Q, Bool.false_eq_true, ite_false, ite_true, ← embedAt_sub]
    congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hQ_sub' :
      Q true - Q false = embedAt ⟨0, NeZero.pos n⟩ (((-(2 * v) : ℝ) : ℂ) • pauliX₂) := by
    simp only [Q, Bool.false_eq_true, ite_false, ite_true, ← embedAt_sub]
    congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hsm (M N : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ) :
      M ⊗ₖ ((r : ℂ) • N) = (r : ℂ) • (M ⊗ₖ N) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
  refine ⟨htr0, ?_, ?_⟩
  · rw [chshViolation_eq, hQ_add, hQ_sub, add_mul, trace_add, Complex.add_re]
    simp only [P, Bool.false_eq_true, ite_false, ite_true, hpair, hsm, Matrix.smul_mul, trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul, hdep_ZZ, hdep_XX]
    ring
  · rw [chshViolationAlt_eq, hQ_add, hQ_sub', add_mul, trace_add, Complex.add_re]
    simp only [P, Bool.false_eq_true, ite_false, ite_true, hpair, hsm, Matrix.smul_mul, trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul, hdep_ZZ, hdep_XX]
    ring

/-- **Boundary circle attainability** (§3.2, `main.tex:2780–2810`): for `n ≥ 1`, `ρ ∈ (0, 1)`,
and every `θ : ℝ`, the traceless observables `P₀ = Z^{(0)}, P₁ = X^{(0)}`,
`Q₀(θ) = (cos θ Z + sin θ X)^{(0)}`, `Q₁(θ) = (cos θ Z - sin θ X)^{(0)}` attain
`s(θ) = 2 ρ (cos θ + sin θ)`, `s̃(θ) = 2 ρ (cos θ - sin θ)`, and `s(θ)² + s̃(θ)² = 8 ρ²` on
`(depolarizedEpr ρ)^{⊗ n}`. -/
theorem thm_correlation_set_disk_boundary {n : ℕ} [NeZero n] (ρ θ : ℝ) :
    let P : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun x => embedAt ⟨0, NeZero.pos n⟩ (if x then pauliX₂ else pauliZ₂)
    let Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun y => embedAt ⟨0, NeZero.pos n⟩
        ((Real.cos θ : ℂ) • pauliZ₂ +
          (if y then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)) • pauliX₂)
    (∀ x, IsObservable (P x)) ∧ (∀ y, IsObservable (Q y)) ∧
    chshTraceError P Q = 0 ∧
    chshViolation (bipartiteTensorPower n (depolarizedEpr ρ)) P Q =
      2 * ρ * (Real.cos θ + Real.sin θ) ∧
    chshViolationAlt (bipartiteTensorPower n (depolarizedEpr ρ)) P Q =
      2 * ρ * (Real.cos θ - Real.sin θ) ∧
    chshViolation (bipartiteTensorPower n (depolarizedEpr ρ)) P Q ^ 2 +
      chshViolationAlt (bipartiteTensorPower n (depolarizedEpr ρ)) P Q ^ 2 = 8 * ρ ^ 2 := by
  intro P Q
  have hobs_pauli (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v ≤ 1) :
      IsObservable (embedAt ⟨0, NeZero.pos n⟩ (TauCeti.pauli v)) := by
    refine ⟨embedAt_isHermitian _ (TauCeti.isHermitian_pauli v), ?_⟩
    rw [embedAt_mul_same, TauCeti.pauli_mul_self, embedAt_smul, embedAt_one]
    have h1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) -
        ((v ⬝ᵥ v : ℝ) : ℂ) • 1 = ((1 - v ⬝ᵥ v : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1]
    exact PosSemidef.one.smul (by
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by linarith, rfl⟩)
  have hP : ∀ x, IsObservable (P x) := fun x => by
    cases x
    · simpa [P, pauliZ₂_eq] using
        hobs_pauli ![0, 0, 1] (by norm_num [dotProduct, Fin.sum_univ_three])
    · simpa [P, pauliX₂_eq] using
        hobs_pauli ![1, 0, 0] (by norm_num [dotProduct, Fin.sum_univ_three])
  have hQ : ∀ y, IsObservable (Q y) := fun y => by
    have hEq : (Real.cos θ : ℂ) • pauliZ₂ +
        (if y then -(Real.sin θ : ℂ) else (Real.sin θ : ℂ)) • pauliX₂ =
        TauCeti.pauli ![if y then -Real.sin θ else Real.sin θ, 0, Real.cos θ] := by
      cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliZ₂_eq, pauliX₂_eq, TauCeti.pauli_apply, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
    change IsObservable (embedAt ⟨0, NeZero.pos n⟩ _)
    rw [hEq]
    refine hobs_pauli _ ?_
    cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ← sq] <;>
      linarith [Real.sin_sq_add_cos_sq θ]
  obtain ⟨htr0, hs, hst⟩ := chsh_correlators_single_register (n := n) ρ (Real.cos θ) (Real.sin θ)
  refine ⟨hP, hQ, htr0, hs, hst, ?_⟩
  rw [hs, hst]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- **Full disk achievability for the traceless noisy correlation set** (Section 3.2,
`main.tex:2810–2813`): for `n ≥ 1`, `ρ > 0`, and EVERY point `(s, s̃)` in the disk
`s² + s̃² ≤ 8 ρ²`, there exist traceless observables `P, Q` on `Fin n → Fin 2` attaining exact
`(chshViolation, chshViolationAlt) = (s, s̃)` on `(depolarizedEpr ρ)^{⊗ n}`. -/
theorem thm_correlation_set_disk_achievable {n : ℕ} [NeZero n] {ρ s st : ℝ} (hρ : 0 < ρ)
    (hdisk : s ^ 2 + st ^ 2 ≤ 8 * ρ ^ 2) :
    ∃ P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      (∀ x, IsObservable (P x)) ∧ (∀ y, IsObservable (Q y)) ∧
      chshTraceError P Q = 0 ∧
      chshViolation (bipartiteTensorPower n (depolarizedEpr ρ)) P Q = s ∧
      chshViolationAlt (bipartiteTensorPower n (depolarizedEpr ρ)) P Q = st := by
  let u : ℝ := (s + st) / (4 * ρ)
  let v : ℝ := (s - st) / (4 * ρ)
  have huv : u ^ 2 + v ^ 2 ≤ 1 := by
    have hsum : u ^ 2 + v ^ 2 = (s ^ 2 + st ^ 2) / (8 * ρ ^ 2) := by
      simp only [u, v]; field_simp [hρ.ne']; ring
    rw [hsum, div_le_one (by positivity)]
    exact hdisk
  let P : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun x => embedAt ⟨0, NeZero.pos n⟩ (if x then pauliX₂ else pauliZ₂)
  let Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun y => embedAt ⟨0, NeZero.pos n⟩
      ((u : ℂ) • pauliZ₂ + (if y then -(v : ℂ) else (v : ℂ)) • pauliX₂)
  have hobs_pauli (w : Fin 3 → ℝ) (hw : w ⬝ᵥ w ≤ 1) :
      IsObservable (embedAt ⟨0, NeZero.pos n⟩ (TauCeti.pauli w)) := by
    refine ⟨embedAt_isHermitian _ (TauCeti.isHermitian_pauli w), ?_⟩
    rw [embedAt_mul_same, TauCeti.pauli_mul_self, embedAt_smul, embedAt_one]
    have h1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) -
        ((w ⬝ᵥ w : ℝ) : ℂ) • 1 = ((1 - w ⬝ᵥ w : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1]
    exact PosSemidef.one.smul (by
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by linarith, rfl⟩)
  have hP : ∀ x, IsObservable (P x) := fun x => by
    cases x
    · simpa [P, pauliZ₂_eq] using
        hobs_pauli ![0, 0, 1] (by norm_num [dotProduct, Fin.sum_univ_three])
    · simpa [P, pauliX₂_eq] using
        hobs_pauli ![1, 0, 0] (by norm_num [dotProduct, Fin.sum_univ_three])
  have hQ : ∀ y, IsObservable (Q y) := fun y => by
    have hEq : (u : ℂ) • pauliZ₂ + (if y then -(v : ℂ) else (v : ℂ)) • pauliX₂ =
        TauCeti.pauli ![if y then -v else v, 0, u] := by
      cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliZ₂_eq, pauliX₂_eq, TauCeti.pauli_apply, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
    change IsObservable (embedAt ⟨0, NeZero.pos n⟩ _)
    rw [hEq]
    refine hobs_pauli _ ?_
    cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ← sq] <;> linarith
  obtain ⟨htr0, hs, hst⟩ := chsh_correlators_single_register (n := n) ρ u v
  refine ⟨P, Q, hP, hQ, htr0, ?_, ?_⟩
  · rw [hs]; simp only [u, v]; field_simp [hρ.ne']; ring
  · rw [hst]; simp only [u, v]; field_simp [hρ.ne']; ring

end CorrelationSet

end Papers.arxiv_2509_20350
