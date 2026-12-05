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

public import Papers.arxiv_2509_20350.CorrelationMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qubit Pauli Geometry and Separability (`arXiv:2509.20350`, Appendix A)

This module formalizes the qubit-level Pauli geometry and separability facts from Appendix A of
Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):

* `fact_commute_anticommute` (`commute-anticommute`): algebraic characterization of commutation
  and anti-commutation for traceless `2 × 2` Hermitian matrices.
* `fact_onb_anticommute` (`ONB-anitcommute`): pairwise anti-commutation of non-identity elements
  in a standard orthonormal basis of `ℋ_2`.
* `fact_onb_to_pauli` (`ONBtoPauli`): unitary alignment of any standard orthonormal basis of
  `ℋ_2` with `{I, X, ±Y, Z}`.
* `fact_anti_commute_to_ZX` (`anti-commute-to-ZX`): unitary alignment of approximately
  anti-commuting qubit binary observables with `(Z, X)`.
* `fact_pre_not_separable` (`pre-not-separable`): Bell-diagonal states with nonnegative Pauli
  coefficients on `X ⊗ X, Y ⊗ Y, Z ⊗ Z` are separable (explicit 7-term convex decomposition).
* `fact_equiv_to_epr` (`EquivtoEPR`) and `chshNoiseModel_epr_rep`: local unitary equivalence to
  the EPR pair and unconditional Pauli-diagonal representation for `ChshNoiseModel`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Qubit Pauli algebra and `SU(2) → SO(3)` rotations -/

section QubitPauli

/-- Anti-commutator of two Pauli matrices equals `2 (a · b) I`. -/
theorem matAnticomm_pauli (a b : Fin 3 → ℝ) :
    matAnticomm (TauCeti.pauli a) (TauCeti.pauli b) =
      ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matAnticomm_eq, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm b a,
    ← cross_anticomm a b, map_neg, smul_neg]
  have h2 : ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) = ((a ⬝ᵥ b : ℝ) : ℂ) + ((a ⬝ᵥ b : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2, add_smul]
  abel

private theorem cross_dot_self_left (x y : Fin 3 → ℝ) : x ⬝ᵥ (x ⨯₃ y) = 0 := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private theorem cross_dot_cross (x y : Fin 3 → ℝ) :
    (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private theorem cross_cross_left_of_orthonorm {x y : Fin 3 → ℝ}
    (hx : x ⬝ᵥ x = 1) (hxy : x ⬝ᵥ y = 0) : (x ⨯₃ y) ⨯₃ x = y := by
  simp only [dotProduct, Fin.sum_univ_three] at hx hxy
  ext i
  fin_cases i
  · simp only [cross_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination y 0 * hx - x 0 * hxy
  · simp only [cross_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination y 1 * hx - x 1 * hxy
  · simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination y 2 * hx - x 2 * hxy

private theorem cross_cross_right_of_orthonorm {x y : Fin 3 → ℝ}
    (hx : x ⬝ᵥ x = 1) (hxy : x ⬝ᵥ y = 0) : x ⨯₃ (y ⨯₃ x) = y := by
  rw [← cross_anticomm (y ⨯₃ x) x, ← cross_anticomm x y, map_neg, LinearMap.neg_apply, neg_neg]
  exact cross_cross_left_of_orthonorm hx hxy

/-- Commutator of two Pauli matrices equals `2 i · pauli (a × b)`. -/
theorem matComm_pauli (a b : Fin 3 → ℝ) :
    matComm (TauCeti.pauli a) (TauCeti.pauli b) =
      (2 * Complex.I) • TauCeti.pauli (a ⨯₃ b) := by
  rw [matComm_eq, TauCeti.pauli_mul_sub_mul_pauli]

/-- Normalized Frobenius norm squared of `TauCeti.pauli v` equals `v · v`. -/
theorem normFrob_pauli_sq (v : Fin 3 → ℝ) :
    normFrob (TauCeti.pauli v) ^ 2 = v ⬝ᵥ v := by
  rw [normFrob_sq, hsInner_eq, (TauCeti.isHermitian_pauli v).eq, normTrace_eq,
    TauCeti.trace_pauli_mul_pauli, Fintype.card_fin]
  simp only [Nat.cast_ofNat, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- Normalized Frobenius norm of `{pauli a, pauli b}` equals `2 |a · b|`. -/
theorem normFrob_matAnticomm_pauli (a b : Fin 3 → ℝ) :
    normFrob (matAnticomm (TauCeti.pauli a) (TauCeti.pauli b)) = 2 * |a ⬝ᵥ b| := by
  rw [matAnticomm_pauli, normFrob_smul, normFrob_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Commutation and anti-commutation characterization** (`commute-anticommute`, Appendix A):
for traceless Hermitian `2 × 2` matrices `pauli a, pauli b` (`b ≠ 0`),
`{pauli a, pauli b} = 0 ↔ a · b = 0` and `[pauli a, pauli b] = 0 ↔ ∃ k : ℝ, a = k • b`. -/
theorem fact_commute_anticommute (a b : Fin 3 → ℝ) (hb : b ≠ 0) :
    (matAnticomm (TauCeti.pauli a) (TauCeti.pauli b) = 0 ↔ a ⬝ᵥ b = 0) ∧
    (matComm (TauCeti.pauli a) (TauCeti.pauli b) = 0 ↔ ∃ k : ℝ, a = k • b) := by
  constructor
  · rw [matAnticomm_pauli]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul,
        mul_one] at h00
      have hr : 2 * (a ⬝ᵥ b) = 0 := by exact_mod_cast h00
      linarith
    · intro h; simp [h]
  · rw [matComm_pauli]
    constructor
    · intro h
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hcross0 : a ⨯₃ b = 0 := by
        apply TauCeti.pauli_injective
        rw [map_zero]
        exact (smul_eq_zero.mp h).resolve_left h2i
      have hbb_pos : 0 < b ⬝ᵥ b := by
        have hnn : 0 ≤ b ⬝ᵥ b := by
          simp only [dotProduct, Fin.sum_univ_three]
          nlinarith [mul_self_nonneg (b 0), mul_self_nonneg (b 1), mul_self_nonneg (b 2)]
        refine lt_of_le_of_ne hnn fun heq => hb ?_
        have hsum : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0 := by
          simp only [dotProduct, Fin.sum_univ_three] at heq
          linarith
        have hb0 : b 0 = 0 := by nlinarith
        have hb1 : b 1 = 0 := by nlinarith
        have hb2 : b 2 = 0 := by nlinarith
        ext i; fin_cases i <;> assumption
      refine ⟨(a ⬝ᵥ b) / (b ⬝ᵥ b), ?_⟩
      set k := (a ⬝ᵥ b) / (b ⬝ᵥ b)
      have hlag : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 :=
        cross_dot_cross a b
      have h0 : (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 = 0 := by
        rw [← hlag, hcross0, dotProduct_zero]
      have hdiff : (a - k • b) ⬝ᵥ (a - k • b) = 0 := by
        have h1 : (a - k • b) ⬝ᵥ (a - k • b) =
            a ⬝ᵥ a - 2 * k * (a ⬝ᵥ b) + k ^ 2 * (b ⬝ᵥ b) := by
          simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          ring
        rw [h1]
        have hkb : k * (b ⬝ᵥ b) = a ⬝ᵥ b := div_mul_cancel₀ _ hbb_pos.ne'
        have h2 : (a ⬝ᵥ a - 2 * k * (a ⬝ᵥ b) + k ^ 2 * (b ⬝ᵥ b)) * (b ⬝ᵥ b) = 0 := by
          calc (a ⬝ᵥ a - 2 * k * (a ⬝ᵥ b) + k ^ 2 * (b ⬝ᵥ b)) * (b ⬝ᵥ b)
              = (a ⬝ᵥ a) * (b ⬝ᵥ b) - 2 * (k * (b ⬝ᵥ b)) * (a ⬝ᵥ b) +
                  (k * (b ⬝ᵥ b)) ^ 2 := by ring
            _ = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by rw [hkb]; ring
            _ = 0 := h0
        exact (mul_eq_zero.mp h2).resolve_right hbb_pos.ne'
      have hsum : (a 0 - k * b 0) ^ 2 + (a 1 - k * b 1) ^ 2 + (a 2 - k * b 2) ^ 2 = 0 := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three] at hdiff
        linarith
      have h0' : a 0 = k * b 0 := by nlinarith
      have h1' : a 1 = k * b 1 := by nlinarith
      have h2' : a 2 = k * b 2 := by nlinarith
      ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
      · exact h0'
      · exact h1'
      · exact h2'
    · rintro ⟨k, rfl⟩
      have hcr : (k • b) ⨯₃ b = 0 := by
        ext i; fin_cases i <;> simp
      rw [hcr, map_zero, smul_zero]

/-- **Orthonormal basis anti-commutation** (`ONB-anitcommute`, Appendix A):
every non-identity element of a `StandardONB (Fin 2)` is a traceless binary observable, and
distinct non-identity elements anti-commute. -/
theorem fact_onb_anticommute (A : StandardONB (Fin 2)) :
    (∀ i : Fin (Fintype.card (Fin 2) ^ 2), i.val ≠ 0 → IsTracelessBinary (A.elem i)) ∧
    (∀ i j : Fin (Fintype.card (Fin 2) ^ 2),
      i.val ≠ 0 → j.val ≠ 0 → i ≠ j → matAnticomm (A.elem i) (A.elem j) = 0) := by
  have htr0 (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i.val ≠ 0) : (A.elem i).trace = 0 := by
    have hi' : i ≠ StandardONB.zeroIdx (ι := Fin 2) :=
      fun e => hi (by simpa [StandardONB.zeroIdx_val] using congrArg Fin.val e)
    exact A.trace_elem_of_ne_zero hi'
  have hpauli (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i.val ≠ 0) :
      A.elem i = TauCeti.pauli (TauCeti.pauliCoord (A.elem i)) :=
    (TauCeti.pauli_pauliCoord (A.isHermitian i) (htr0 i hi)).symm
  have hdot (i j : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
      TauCeti.pauliCoord (A.elem i) ⬝ᵥ TauCeti.pauliCoord (A.elem j) = if i = j then 1 else 0 := by
    have htr := TauCeti.trace_pauli_mul_pauli (TauCeti.pauliCoord (A.elem i))
      (TauCeti.pauliCoord (A.elem j))
    rw [← hpauli i hi, ← hpauli j hj] at htr
    have h2c : ((Fintype.card (Fin 2) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    have horth := A.orthonormal i j
    rw [normTrace_eq, h2c, htr] at horth
    have hre := congrArg Complex.re horth
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    by_cases hij : i = j
    · subst hij; simp only [ite_true, Complex.one_re] at hre ⊢; linarith
    · simp only [hij, ite_false, Complex.zero_re] at hre ⊢; linarith
  constructor
  · intro i hi
    refine ⟨⟨A.isHermitian i, ?_⟩, htr0 i hi⟩
    rw [hpauli i hi, TauCeti.pauli_mul_self, hdot i i hi hi]
    simp
  · intro i j hi hj hij
    rw [hpauli i hi, hpauli j hj, matAnticomm_pauli, hdot i j hi hj]
    simp [hij]

/-- Any right-handed orthonormal triple `(x, y, x × y)` in `ℝ³` is sent to `(X, Y, Z)` under
conjugation by some `U ∈ U(2)`. -/
private theorem exists_unitary_pauli_frame (x y : Fin 3 → ℝ)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      U * TauCeti.pauli x * Uᴴ = pauliX₂ ∧
      U * TauCeti.pauli y * Uᴴ = pauliY₂ ∧
      U * TauCeti.pauli (x ⨯₃ y) * Uᴴ = pauliZ₂ := by
  set z : Fin 3 → ℝ := x ⨯₃ y
  have hxz : x ⬝ᵥ z = 0 := cross_dot_self_left x y
  have hzz : z ⬝ᵥ z = 1 := by
    rw [cross_dot_cross x y, hx, hy, hxy]; norm_num
  have hzx_cross : z ⨯₃ x = y := cross_cross_left_of_orthonorm hx hxy
  -- Step 1: Diagonalize `TauCeti.pauli z` to `pauliZ₂` via `V ∈ U(2)`.
  have hzH : (TauCeti.pauli z).IsHermitian := TauCeti.isHermitian_pauli z
  set W : Matrix (Fin 2) (Fin 2) ℂ := ↑hzH.eigenvectorUnitary
  have hW : W ∈ unitaryGroup (Fin 2) ℂ := hzH.eigenvectorUnitary.property
  have hW' : Wᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hW
  have hWHW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
  set lam : Fin 2 → ℝ := hzH.eigenvalues
  have hspec : TauCeti.pauli z = W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hzH.spectral_theorem
  have hdiag_z : Wᴴ * TauCeti.pauli z * W = diagonal (fun i => (lam i : ℂ)) := by
    rw [hspec]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul, Matrix.mul_one]
  have hlam_sq (i : Fin 2) : lam i ^ 2 = 1 := by
    have h1 : diagonal (fun j => (lam j : ℂ)) * diagonal (fun j => (lam j : ℂ)) = 1 := by
      rw [← hdiag_z]
      have hWW : W * Wᴴ = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
      calc Wᴴ * TauCeti.pauli z * W * (Wᴴ * TauCeti.pauli z * W)
          = Wᴴ * (TauCeti.pauli z * TauCeti.pauli z) * W := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul]
        _ = 1 := by rw [TauCeti.pauli_mul_self, hzz, Complex.ofReal_one, one_smul,
            Matrix.mul_one, hWHW]
    have hi := congrArg Complex.re (congrFun (congrFun h1 i) i)
    simpa [diagonal_mul_diagonal, sq] using hi
  have hlam_sum : lam 0 + lam 1 = 0 := by
    have htr : (TauCeti.pauli z).trace = (lam 0 : ℂ) + (lam 1 : ℂ) := by
      rw [hspec, trace_mul_cycle, hWHW, Matrix.one_mul, trace_diagonal, Fin.sum_univ_two]
    rw [TauCeti.trace_pauli] at htr
    have hre := congrArg Complex.re htr
    simpa using hre.symm
  have hX_herm : pauliX₂ᴴ = pauliX₂ := by
    rw [pauliX₂_eq]; exact (TauCeti.isHermitian_pauli _).eq
  have hX_sq : pauliX₂ * pauliX₂ = 1 := by
    rw [pauliX₂_eq, TauCeti.pauli_mul_self]; norm_num [dotProduct, Fin.sum_univ_three]
  have hX_unit : pauliX₂ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hX_herm, hX_sq]
  obtain ⟨V, hV, hVZ⟩ : ∃ V ∈ unitaryGroup (Fin 2) ℂ, V * TauCeti.pauli z * Vᴴ = pauliZ₂ := by
    rcases sq_eq_one_iff.mp (hlam_sq 0) with h0 | h0
    · have h1 : lam 1 = -1 := by linarith
      refine ⟨Wᴴ, hW', ?_⟩
      rw [conjTranspose_conjTranspose, hdiag_z]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliZ₂_eq, TauCeti.pauli_apply, h0, h1]
    · have h1 : lam 1 = 1 := by linarith
      refine ⟨pauliX₂ * Wᴴ, (unitaryGroup (Fin 2) ℂ).mul_mem hX_unit hW', ?_⟩
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hX_herm]
      calc pauliX₂ * Wᴴ * TauCeti.pauli z * (W * pauliX₂)
          = pauliX₂ * (Wᴴ * TauCeti.pauli z * W) * pauliX₂ := by simp only [Matrix.mul_assoc]
        _ = pauliX₂ * diagonal (fun i => (lam i : ℂ)) * pauliX₂ := by rw [hdiag_z]
        _ = pauliZ₂ := by
            ext a b; fin_cases a <;> fin_cases b <;>
              simp [pauliX₂_eq, pauliZ₂_eq, TauCeti.pauli_apply, Matrix.mul_apply,
                Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]
  have hVV : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV
  have hVHV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
  -- Step 2: Phase-rotate `M = V (pauli x) Vᴴ` to `pauliX₂` via diagonal `D = diag(1, M 0 1)`.
  set M := V * TauCeti.pauli x * Vᴴ
  have hMh : Mᴴ = M := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, (TauCeti.isHermitian_pauli x).eq,
      Matrix.mul_assoc]
  have hM2 : M * M = 1 := by
    calc V * TauCeti.pauli x * Vᴴ * (V * TauCeti.pauli x * Vᴴ)
        = V * (TauCeti.pauli x * TauCeti.pauli x) * Vᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul]
      _ = 1 := by rw [TauCeti.pauli_mul_self, hx, Complex.ofReal_one, one_smul,
          Matrix.mul_one, hVV]
  have hMZ : M * pauliZ₂ + pauliZ₂ * M = 0 := by
    rw [← hVZ]
    have hanti : TauCeti.pauli x * TauCeti.pauli z + TauCeti.pauli z * TauCeti.pauli x = 0 := by
      rw [← matAnticomm_eq, matAnticomm_pauli, hxz]; simp
    calc V * TauCeti.pauli x * Vᴴ * (V * TauCeti.pauli z * Vᴴ) +
            V * TauCeti.pauli z * Vᴴ * (V * TauCeti.pauli x * Vᴴ)
        = V * (TauCeti.pauli x * TauCeti.pauli z + TauCeti.pauli z * TauCeti.pauli x) * Vᴴ := by
          simp only [Matrix.mul_assoc, mul_add, add_mul]
          rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul]
      _ = 0 := by rw [hanti, Matrix.mul_zero, Matrix.zero_mul]
  have hZ00 : pauliZ₂ 0 0 = 1 := by rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num
  have hZ01 : pauliZ₂ 0 1 = 0 := by rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num
  have hZ10 : pauliZ₂ 1 0 = 0 := by rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num
  have hZ11 : pauliZ₂ 1 1 = -1 := by rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num
  have hM00 : M 0 0 = 0 := by
    have h := congrFun (congrFun hMZ 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, hZ00, hZ01,
      hZ10, mul_zero, zero_mul, add_zero, mul_one, one_mul] at h
    have h2 : (2 : ℂ) * M 0 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hM11 : M 1 1 = 0 := by
    have h := congrFun (congrFun hMZ 1) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, hZ11, hZ01,
      hZ10, mul_zero, zero_mul, zero_add, mul_neg, neg_mul, mul_one, one_mul] at h
    have h2 : (-2 : ℂ) * M 1 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hM10 : M 1 0 = star (M 0 1) := by
    have h := congrFun (congrFun hMh 1) 0
    simpa [conjTranspose_apply] using h.symm
  set ω : ℂ := M 0 1
  have hω : ω * (starRingEnd ℂ) ω = 1 := by
    have h := congrFun (congrFun hM2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hM00, hM10, zero_mul,
      zero_add, Complex.star_def] at h
    exact h
  have hω' : (starRingEnd ℂ) ω * ω = 1 := by rw [mul_comm]; exact hω
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, ω]
  have hD : D ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, hω']
  have hDZ : D * pauliZ₂ * Dᴴ = pauliZ₂ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, pauliZ₂_eq, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two, hω]
  have hDM : D * M * Dᴴ = pauliX₂ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, pauliX₂_eq, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two,
        hM00, hM11, hM10, ω, hω]
  set U := D * V
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := (unitaryGroup (Fin 2) ℂ).mul_mem hD hV
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hUX : U * TauCeti.pauli x * Uᴴ = pauliX₂ := by
    calc D * V * TauCeti.pauli x * (D * V)ᴴ
        = D * M * Dᴴ := by rw [conjTranspose_mul]; simp only [M, Matrix.mul_assoc]
      _ = pauliX₂ := hDM
  have hUZ : U * TauCeti.pauli z * Uᴴ = pauliZ₂ := by
    calc D * V * TauCeti.pauli z * (D * V)ᴴ
        = D * (V * TauCeti.pauli z * Vᴴ) * Dᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = pauliZ₂ := by rw [hVZ, hDZ]
  -- Step 3: `U (pauli y) Uᴴ = pauliY₂` from `pauli z * pauli x = I • pauli y` and `Z * X = I • Y`.
  have hUY : U * TauCeti.pauli y * Uᴴ = pauliY₂ := by
    have hzx_mul : TauCeti.pauli z * TauCeti.pauli x = Complex.I • TauCeti.pauli y := by
      rw [TauCeti.pauli_mul_pauli, dotProduct_comm, hxz, hzx_cross]; simp
    have hy_eq : TauCeti.pauli y = (-Complex.I) • (TauCeti.pauli z * TauCeti.pauli x) := by
      rw [hzx_mul, smul_smul]; simp
    have hZX_eq : (-Complex.I) • (pauliZ₂ * pauliX₂) = pauliY₂ := by
      rw [pauliZ₂_eq, pauliX₂_eq, pauliY₂_eq, TauCeti.pauli_mul_pauli]
      have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 0 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      have hcr : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ ![1, 0, 0] = ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [cross_apply]
      rw [hdot, hcr]; simp [smul_smul]
    calc U * TauCeti.pauli y * Uᴴ
        = (-Complex.I) • (U * (TauCeti.pauli z * TauCeti.pauli x) * Uᴴ) := by
          rw [hy_eq, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-Complex.I) • ((U * TauCeti.pauli z * Uᴴ) * (U * TauCeti.pauli x * Uᴴ)) := by
          congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = pauliY₂ := by rw [hUZ, hUX, hZX_eq]
  exact ⟨U, hU, hUX, hUY, hUZ⟩

/-- Any unit vector `x ∈ ℝ³` admits a unit vector `y ∈ ℝ³` orthogonal to `x`. -/
private theorem exists_unit_orth_fin3 (x : Fin 3 → ℝ) (_hx : x ⬝ᵥ x = 1) :
    ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 := by
  by_cases h2 : x 0 = 0 ∧ x 1 = 0
  · refine ⟨![1, 0, 0], by norm_num [dotProduct, Fin.sum_univ_three], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h2.1, h2.2]
  · have hr2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hnn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
      refine lt_of_le_of_ne hnn fun heq => h2 ⟨by nlinarith, by nlinarith⟩
    set r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    refine ⟨![-x 1 / r, x 0 / r, 0], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero]
      have hrsq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hr2_pos.le
      field_simp [hr_pos.ne']
      linarith
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero]
      ring

/-- Any traceless binary `2 × 2` observable is unitarily equivalent to `X` (and to `Z`). -/
theorem exists_unitary_conj_eq_pauliX {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsTracelessBinary M) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, U * M * Uᴴ = pauliX₂ := by
  set x := TauCeti.pauliCoord M
  have hMp : M = TauCeti.pauli x :=
    (TauCeti.pauli_pauliCoord hM.isBinary.isHermitian hM.trace_eq_zero).symm
  have hx : x ⬝ᵥ x = 1 := by
    have h1 := normFrob_pauli_sq x
    rw [← hMp, normFrob_sq, hsInner_eq, hM.isBinary.isHermitian.eq, hM.isBinary.mul_self,
      normTrace_one, Complex.one_re] at h1
    exact h1.symm
  obtain ⟨y, hy, hxy⟩ := exists_unit_orth_fin3 x hx
  obtain ⟨U, hU, hUX, _, _⟩ := exists_unitary_pauli_frame x y hx hy hxy
  exact ⟨U, hU, by rw [hMp]; exact hUX⟩

/-- **Unitary alignment of any `StandardONB (Fin 2)` with Pauli matrices** (`ONBtoPauli`,
Appendix A): there exists `U ∈ U(2)` with `U A_1 Uᴴ = X`, `U A_3 Uᴴ = Z`, and
`U A_2 Uᴴ = ±Y`. -/
theorem fact_onb_to_pauli (A : StandardONB (Fin 2)) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      U * A.elem 1 * Uᴴ = pauliX₂ ∧
      U * A.elem 3 * Uᴴ = pauliZ₂ ∧
      (U * A.elem 2 * Uᴴ = pauliY₂ ∨ U * A.elem 2 * Uᴴ = -pauliY₂) := by
  have ⟨hbin, hanti⟩ := fact_onb_anticommute A
  have h1 : A.elem 1 = TauCeti.pauli (TauCeti.pauliCoord (A.elem 1)) :=
    (TauCeti.pauli_pauliCoord (A.isHermitian 1) (hbin 1 (by decide)).trace_eq_zero).symm
  have h2 : A.elem 2 = TauCeti.pauli (TauCeti.pauliCoord (A.elem 2)) :=
    (TauCeti.pauli_pauliCoord (A.isHermitian 2) (hbin 2 (by decide)).trace_eq_zero).symm
  have h3 : A.elem 3 = TauCeti.pauli (TauCeti.pauliCoord (A.elem 3)) :=
    (TauCeti.pauli_pauliCoord (A.isHermitian 3) (hbin 3 (by decide)).trace_eq_zero).symm
  set x := TauCeti.pauliCoord (A.elem 1)
  set w := TauCeti.pauliCoord (A.elem 2)
  set z := TauCeti.pauliCoord (A.elem 3)
  have hx : x ⬝ᵥ x = 1 := by
    have := normFrob_pauli_sq x
    rw [← h1, normFrob_sq, hsInner_eq, (A.isHermitian 1).eq, (hbin 1 (by decide)).isBinary.mul_self,
      normTrace_one, Complex.one_re] at this; exact this.symm
  have hz : z ⬝ᵥ z = 1 := by
    have := normFrob_pauli_sq z
    rw [← h3, normFrob_sq, hsInner_eq, (A.isHermitian 3).eq, (hbin 3 (by decide)).isBinary.mul_self,
      normTrace_one, Complex.one_re] at this; exact this.symm
  have hxz : x ⬝ᵥ z = 0 := by
    have ha := hanti 1 3 (by decide) (by decide) (by decide)
    rw [h1, h3] at ha
    exact ((fact_commute_anticommute x z (by
      intro hz0; rw [hz0, dotProduct_zero] at hz; norm_num at hz)).1).mp ha
  -- Set `y := z ⨯₃ x` so `x ⨯₃ y = z`!
  set y : Fin 3 → ℝ := z ⨯₃ x
  have hy : y ⬝ᵥ y = 1 := by
    rw [cross_dot_cross z x, dotProduct_comm z x, hz, hx, hxz]; norm_num
  have hxy : x ⬝ᵥ y = 0 := by
    have hy_eq : y = -(x ⨯₃ z) := (cross_anticomm x z).symm
    rw [hy_eq, dotProduct_neg, cross_dot_self_left, neg_zero]
  have hcross : x ⨯₃ y = z := cross_cross_right_of_orthonorm hx hxz
  obtain ⟨U, hU, hUX, _, hUZ⟩ := exists_unitary_pauli_frame x y hx hy hxy
  rw [hcross, ← h3] at hUZ
  rw [← h1] at hUX
  refine ⟨U, hU, hUX, hUZ, ?_⟩
  -- `U * A.elem 2 * Uᴴ` is traceless Hermitian, binary, and anti-commutes with `X` and `Z`,
  -- hence its Pauli coords are `(0, ±1, 0)`, i.e., `±Y`!
  set M := U * A.elem 2 * Uᴴ
  have hM_herm : M.IsHermitian := by
    change (U * A.elem 2 * Uᴴ)ᴴ = U * A.elem 2 * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (A.isHermitian 2).eq,
      Matrix.mul_assoc]
  have hM_tr : M.trace = 0 := by
    have h1 := normTrace_conj_unitary hU (A.elem 2)
    rw [normTrace_eq, normTrace_eq, (hbin 2 (by decide)).trace_eq_zero, mul_zero] at h1
    have h2 := mul_eq_zero.mp h1
    exact h2.resolve_left (inv_ne_zero (by norm_num))
  set v := TauCeti.pauliCoord M
  have hMp : M = TauCeti.pauli v := (TauCeti.pauli_pauliCoord hM_herm hM_tr).symm
  have hUU' : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hantiX : matAnticomm M pauliX₂ = 0 := by
    rw [← hUX, matAnticomm_eq]
    have ha := hanti 2 1 (by decide) (by decide) (by decide)
    rw [matAnticomm_eq] at ha
    calc U * A.elem 2 * Uᴴ * (U * A.elem 1 * Uᴴ) + U * A.elem 1 * Uᴴ * (U * A.elem 2 * Uᴴ)
        = U * (A.elem 2 * A.elem 1 + A.elem 1 * A.elem 2) * Uᴴ := by
          simp only [Matrix.mul_assoc, mul_add, add_mul]
          rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      _ = 0 := by rw [ha, Matrix.mul_zero, Matrix.zero_mul]
  have hantiZ : matAnticomm M pauliZ₂ = 0 := by
    rw [← hUZ, matAnticomm_eq]
    have ha := hanti 2 3 (by decide) (by decide) (by decide)
    rw [matAnticomm_eq] at ha
    calc U * A.elem 2 * Uᴴ * (U * A.elem 3 * Uᴴ) + U * A.elem 3 * Uᴴ * (U * A.elem 2 * Uᴴ)
        = U * (A.elem 2 * A.elem 3 + A.elem 3 * A.elem 2) * Uᴴ := by
          simp only [Matrix.mul_assoc, mul_add, add_mul]
          rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      _ = 0 := by rw [ha, Matrix.mul_zero, Matrix.zero_mul]
  have hv0 : v 0 = 0 := by
    rw [hMp, pauliX₂_eq] at hantiX
    have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0; norm_num at this
    have hd := ((fact_commute_anticommute v ![1, 0, 0] hne).1).mp hantiX
    simpa [dotProduct, Fin.sum_univ_three] using hd
  have hv2 : v 2 = 0 := by
    rw [hMp, pauliZ₂_eq] at hantiZ
    have hne : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 2; norm_num at this
    have hd := ((fact_commute_anticommute v ![0, 0, 1] hne).1).mp hantiZ
    simpa [dotProduct, Fin.sum_univ_three] using hd
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := normFrob_pauli_sq v
    rw [← hMp, normFrob_conj_unitary hU, normFrob_sq, hsInner_eq, (A.isHermitian 2).eq,
      (hbin 2 (by decide)).isBinary.mul_self, normTrace_one, Complex.one_re] at h1
    exact h1.symm
  have hv1_sq : v 1 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, hv0, hv2] at hv_norm; linarith
  rcases sq_eq_one_iff.mp hv1_sq with hv1 | hv1
  · left
    rw [hMp, pauliY₂_eq]; congr 1; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  · right
    rw [hMp, pauliY₂_eq, ← map_neg]; congr 1; ext i; fin_cases i <;> simp [hv0, hv1, hv2]

/-- **Approximate anti-commutation alignment** (`anti-commute-to-ZX`, Appendix A):
for traceless binary `2 × 2` observables `A, B`, there exists `U ∈ U(2)` such that
`U A Uᴴ = Z` and `‖U B Uᴴ - X‖_2 ≤ ‖{A, B}‖_2`. -/
theorem fact_anti_commute_to_ZX {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsTracelessBinary A) (hB : IsTracelessBinary B) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      U * A * Uᴴ = pauliZ₂ ∧
      normFrob (U * B * Uᴴ - pauliX₂) ≤ normFrob (matAnticomm A B) := by
  set a := TauCeti.pauliCoord A
  set b := TauCeti.pauliCoord B
  have hAp : A = TauCeti.pauli a :=
    (TauCeti.pauli_pauliCoord hA.isBinary.isHermitian hA.trace_eq_zero).symm
  have hBp : B = TauCeti.pauli b :=
    (TauCeti.pauli_pauliCoord hB.isBinary.isHermitian hB.trace_eq_zero).symm
  have ha : a ⬝ᵥ a = 1 := by
    have h := normFrob_pauli_sq a
    rw [← hAp, normFrob_sq, hsInner_eq, hA.isBinary.isHermitian.eq, hA.isBinary.mul_self,
      normTrace_one, Complex.one_re] at h; exact h.symm
  have hb : b ⬝ᵥ b = 1 := by
    have h := normFrob_pauli_sq b
    rw [← hBp, normFrob_sq, hsInner_eq, hB.isBinary.isHermitian.eq, hB.isBinary.mul_self,
      normTrace_one, Complex.one_re] at h; exact h.symm
  set c : ℝ := a ⬝ᵥ b
  have hanti_norm : normFrob (matAnticomm A B) = 2 * |c| := by
    rw [hAp, hBp, normFrob_matAnticomm_pauli]
  set bperp : Fin 3 → ℝ := b - c • a
  have hbperp_sq : bperp ⬝ᵥ bperp = 1 - c ^ 2 := by
    simp only [bperp, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    simp only [dotProduct, Fin.sum_univ_three, c] at ha hb ⊢
    nlinarith
  have hc_sq_le : c ^ 2 ≤ 1 := by
    have hnn : 0 ≤ bperp ⬝ᵥ bperp := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [mul_self_nonneg (bperp 0), mul_self_nonneg (bperp 1), mul_self_nonneg (bperp 2)]
    linarith
  by_cases h0 : 1 - c ^ 2 = 0
  · -- `|c| = 1`, so `‖{A, B}‖_2 = 2`; any unitary sending `A ↦ Z` gives `‖U B Uᴴ - X‖_2 ≤ 2`!
    obtain ⟨x, hx, hax⟩ := exists_unit_orth_fin3 a ha
    have hxa : x ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hax
    set y : Fin 3 → ℝ := a ⨯₃ x
    have hy : y ⬝ᵥ y = 1 := by
      rw [cross_dot_cross a x, ha, hx, hax]; norm_num
    have hxy : x ⬝ᵥ y = 0 := by
      have hy_eq : y = -(x ⨯₃ a) := (cross_anticomm x a).symm
      rw [hy_eq, dotProduct_neg, cross_dot_self_left, neg_zero]
    have hcross : x ⨯₃ y = a := cross_cross_right_of_orthonorm hx hxa
    obtain ⟨U, hU, _, _, hUZ⟩ := exists_unitary_pauli_frame x y hx hy hxy
    rw [hcross, ← hAp] at hUZ
    refine ⟨U, hU, hUZ, ?_⟩
    have hc1 : |c| = 1 := by
      have hsq1 : |c| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg c]
    rw [hanti_norm, hc1, mul_one]
    calc normFrob (U * B * Uᴴ - pauliX₂)
        ≤ normFrob (U * B * Uᴴ) + normFrob (-pauliX₂) := by
          rw [sub_eq_add_neg]; exact normFrob_add_le _ _
      _ = normFrob B + normFrob pauliX₂ := by
          rw [normFrob_conj_unitary hU, normFrob_neg]
      _ ≤ 1 + 1 := add_le_add hB.isBinary.isObservable.normFrob_le_one
          (by
            have h1 : normFrob pauliX₂ ^ 2 = 1 := by
              rw [pauliX₂_eq, normFrob_pauli_sq]; norm_num [dotProduct, Fin.sum_univ_three]
            nlinarith [normFrob_nonneg pauliX₂])
      _ = 2 := by norm_num
  · have hpos : 0 < 1 - c ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    set s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hpos.le
    set x : Fin 3 → ℝ := s⁻¹ • bperp
    have hx : x ⬝ᵥ x = 1 := by
      simp only [x, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      simp only [dotProduct, Fin.sum_univ_three] at hbperp_sq
      have h1 : s⁻¹ * bperp 0 * (s⁻¹ * bperp 0) + s⁻¹ * bperp 1 * (s⁻¹ * bperp 1) +
          s⁻¹ * bperp 2 * (s⁻¹ * bperp 2) = (s ^ 2)⁻¹ * (bperp 0 * bperp 0 +
            bperp 1 * bperp 1 + bperp 2 * bperp 2) := by ring
      rw [h1, hbperp_sq, ← hs_sq, inv_mul_cancel₀ (pow_ne_zero 2 hs_pos.ne')]
    have hxa : x ⬝ᵥ a = 0 := by
      simp only [x, bperp, dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three]
      simp only [dotProduct, Fin.sum_univ_three, c] at ha ⊢
      have h1 : s⁻¹ * (b 0 - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 0) * a 0 +
          s⁻¹ * (b 1 - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 1) * a 1 +
          s⁻¹ * (b 2 - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * a 2) * a 2 =
          s⁻¹ * ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) *
            (1 - (a 0 * a 0 + a 1 * a 1 + a 2 * a 2))) := by
        ring
      rw [h1, ha]; ring
    set y : Fin 3 → ℝ := a ⨯₃ x
    have hy : y ⬝ᵥ y = 1 := by
      rw [cross_dot_cross a x, dotProduct_comm a x, ha, hx, hxa]; norm_num
    have hxy : x ⬝ᵥ y = 0 := by
      have hy_eq : y = -(x ⨯₃ a) := (cross_anticomm x a).symm
      rw [hy_eq, dotProduct_neg, cross_dot_self_left, neg_zero]
    have hcross : x ⨯₃ y = a := cross_cross_right_of_orthonorm hx hxa
    obtain ⟨U, hU, hUX, _, hUZ⟩ := exists_unitary_pauli_frame x y hx hy hxy
    rw [hcross, ← hAp] at hUZ
    have hb_decomp : b = s • x + c • a := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, bperp, Pi.sub_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]; ring
    have hUB : U * B * Uᴴ = (s : ℂ) • pauliX₂ + (c : ℂ) • pauliZ₂ := by
      have hB_lin : B = (s : ℂ) • TauCeti.pauli x + (c : ℂ) • TauCeti.pauli a := by
        rw [hBp, hb_decomp, map_add, map_smul, map_smul]
        ext p q; simp [Complex.real_smul]
      rw [hB_lin, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hUX, ← hAp, hUZ]
    refine ⟨U, hU, hUZ, ?_⟩
    rw [hUB, hanti_norm, ← sq_le_sq₀ (normFrob_nonneg _) (by positivity)]
    have hdiff : (s : ℂ) • pauliX₂ + (c : ℂ) • pauliZ₂ - pauliX₂ =
        TauCeti.pauli ![s - 1, 0, c] := by
      have h1 : (s : ℂ) • pauliX₂ + (c : ℂ) • pauliZ₂ - pauliX₂ =
          ((s - 1 : ℝ) : ℂ) • TauCeti.pauli ![1, 0, 0] + (c : ℂ) • TauCeti.pauli ![0, 0, 1] := by
        rw [pauliX₂_eq, pauliZ₂_eq, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        abel
      rw [h1]
      simp only [Complex.coe_smul]
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1; ext i; fin_cases i <;>
        simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hdiff, normFrob_pauli_sq]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero]
    have hsq : (2 * |c|) ^ 2 = 4 * c ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [hsq]
    nlinarith [hs_pos, hs_sq, sq_nonneg (s - 1)]

end QubitPauli

/-! ### Separability and EPR equivalence (`pre-not-separable`, `EquivtoEPR`) -/

section SeparabilityAndEPR

/-- Helper: `(1 ± pauli v) / 2` is a qubit density matrix whenever `v · v = 1`. -/
private theorem isDensityMatrix_half_one_add_pauli (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    IsDensityMatrix (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v)) := by
  set M := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v)
  have hMh : M.IsHermitian := by
    change (((2 : ℂ)⁻¹) • (1 + TauCeti.pauli v))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, (TauCeti.isHermitian_pauli v).eq]
    simp [M]
  have hM2 : M * M = M := by
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, TauCeti.pauli_mul_self, hv, Complex.ofReal_one, one_smul]
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  constructor
  · rw [← hM2, show M * M = Mᴴ * M by rw [hMh.eq]]
    exact posSemidef_conjTranspose_mul_self M
  · simp only [M, trace_smul, trace_add, trace_one, Fintype.card_fin, TauCeti.trace_pauli,
      add_zero, smul_eq_mul]
    norm_num

/-- **Separability of positive Bell-diagonal states** (`pre-not-separable`, Appendix A):
if `φ = (1/4)(I ⊗ I + a X ⊗ X + b Y ⊗ Y + c Z ⊗ Z)` with `a, b, c ∈ [0, 1]` is a valid density
matrix, then `a + b + c ≤ 1` and `φ` is separable (explicit 7-term convex combination). -/
theorem fact_pre_not_separable {a b c : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hφ : IsDensityMatrix (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
      (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂)))) :
    a + b + c ≤ 1 ∧
    IsSeparableState (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
      (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))) := by
  set φ := ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
      (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))
  -- Step 1: Evaluate `⟨Ψ⁻| φ |Ψ⁻⟩ = (1 - a - b - c) / 2 ≥ 0` on `|Ψ⁻⟩ = |01⟩ - |10⟩`.
  have hsum_le : a + b + c ≤ 1 := by
    let ψ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hnn : 0 ≤ (star ψ ⬝ᵥ (φ *ᵥ ψ)).re :=
      (Complex.nonneg_iff.mp (hφ.posSemidef.dotProduct_mulVec_nonneg ψ)).1
    have hval : (star ψ ⬝ᵥ (φ *ᵥ ψ)).re = (1 - a - b - c) / 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, ψ,
        φ, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply, smul_eq_mul,
        pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq, TauCeti.pauli_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      ring
    linarith
  refine ⟨hsum_le, ?_⟩
  rw [isSeparableState_iff]
  let p : Fin 7 → ℝ := ![a / 2, a / 2, b / 2, b / 2, c / 2, c / 2, 1 - a - b - c]
  let σ : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![((2 : ℂ)⁻¹) • (1 + pauliX₂), ((2 : ℂ)⁻¹) • (1 - pauliX₂),
      ((2 : ℂ)⁻¹) • (1 + pauliY₂), ((2 : ℂ)⁻¹) • (1 - pauliY₂),
      ((2 : ℂ)⁻¹) • (1 + pauliZ₂), ((2 : ℂ)⁻¹) • (1 - pauliZ₂),
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)]
  have hσ_dm : ∀ k : Fin 7, IsDensityMatrix (σ k) := by
    intro k
    fin_cases k
    · simpa [σ, pauliX₂_eq] using
        isDensityMatrix_half_one_add_pauli ![1, 0, 0] (by norm_num [dotProduct, Fin.sum_univ_three])
    · have hneg : -pauliX₂ = TauCeti.pauli ![-1, 0, 0] := by
        rw [pauliX₂_eq, ← map_neg]; congr 1; ext i; fin_cases i <;> simp
      simpa [σ, sub_eq_add_neg, hneg] using
        isDensityMatrix_half_one_add_pauli ![-1, 0, 0]
          (by norm_num [dotProduct, Fin.sum_univ_three])
    · simpa [σ, pauliY₂_eq] using
        isDensityMatrix_half_one_add_pauli ![0, 1, 0] (by norm_num [dotProduct, Fin.sum_univ_three])
    · have hneg : -pauliY₂ = TauCeti.pauli ![0, -1, 0] := by
        rw [pauliY₂_eq, ← map_neg]; congr 1; ext i; fin_cases i <;> simp
      simpa [σ, sub_eq_add_neg, hneg] using
        isDensityMatrix_half_one_add_pauli ![0, -1, 0]
          (by norm_num [dotProduct, Fin.sum_univ_three])
    · simpa [σ, pauliZ₂_eq] using
        isDensityMatrix_half_one_add_pauli ![0, 0, 1] (by norm_num [dotProduct, Fin.sum_univ_three])
    · have hneg : -pauliZ₂ = TauCeti.pauli ![0, 0, -1] := by
        rw [pauliZ₂_eq, ← map_neg]; congr 1; ext i; fin_cases i <;> simp
      simpa [σ, sub_eq_add_neg, hneg] using
        isDensityMatrix_half_one_add_pauli ![0, 0, -1]
          (by norm_num [dotProduct, Fin.sum_univ_three])
    · constructor
      · have hc : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
        exact PosSemidef.one.smul hc
      · simp [σ, trace_smul, trace_one]
  refine ⟨7, p, σ, σ, ?_, ?_, hσ_dm, hσ_dm, ?_⟩
  · intro k; fin_cases k <;> simp [p] <;> linarith
  · simp [p, Fin.sum_univ_succ]; ring
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [φ, p, σ, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      kroneckerMap_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring

/-- Local unitary conjugation preserves separability. -/
theorem isSeparableState_conj_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    {V : Matrix κ κ ℂ} (hV : V ∈ unitaryGroup κ ℂ)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hsep : IsSeparableState ρ) :
    IsSeparableState ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) := by
  rw [isSeparableState_iff] at hsep ⊢
  obtain ⟨m, p, σ, τ, hp0, hpsum, hσ, hτ, rfl⟩ := hsep
  refine ⟨m, p, fun k => U * σ k * Uᴴ, fun k => V * τ k * Vᴴ, hp0, hpsum, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(hσ k).posSemidef.mul_mul_conjTranspose_same U, ?_⟩
    have hUU' : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
    rw [trace_mul_cycle, hUU', Matrix.one_mul, (hσ k).trace_eq_one]
  · intro k
    refine ⟨(hτ k).posSemidef.mul_mul_conjTranspose_same V, ?_⟩
    have hVV' : Vᴴ * V = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
    rw [trace_mul_cycle, hVV', Matrix.one_mul, (hτ k).trace_eq_one]
  · simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- **Equivalence to EPR state** (`EquivtoEPR`, Appendix A):
if `φ = (1/4)(I ⊗ I + a A₁ ⊗ B₁ + b A₂ ⊗ B₂ + c A₃ ⊗ B₃)` with `a, b, c ≥ 0` is a non-separable
two-qubit density matrix, then `ϕ = (1/4) ∑ Aᵢ ⊗ Bᵢ` is locally unitarily equivalent to the EPR
state `eprState`. -/
theorem fact_equiv_to_epr (A B : StandardONB (Fin 2)) {a b c : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hφ : IsDensityMatrix (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
      (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3))))
    (hnotsep : ¬ IsSeparableState (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
      (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3)))) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ V ∈ unitaryGroup (Fin 2) ℂ,
      (U ⊗ₖ V) * (((4 : ℂ)⁻¹) • ∑ i : Fin 4, A.elem i ⊗ₖ B.elem i) * (U ⊗ₖ V)ᴴ = eprState := by
  obtain ⟨U, hU, hUX, hUZ, hUY⟩ := fact_onb_to_pauli A
  obtain ⟨V, hV, hVX, hVZ, hVY⟩ := fact_onb_to_pauli B
  have hU' : Uᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  have hV' : Vᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hV
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hVV : V * Vᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hVHV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
  have hUV : U ⊗ₖ V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul, hUHU, hVHV, one_kronecker_one]
  have hconj_kron (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      (U ⊗ₖ V) * (M ⊗ₖ N) * (U ⊗ₖ V)ᴴ = (U * M * Uᴴ) ⊗ₖ (V * N * Vᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hY_neg : (U * A.elem 2 * Uᴴ) ⊗ₖ (V * B.elem 2 * Vᴴ) = -(pauliY₂ ⊗ₖ pauliY₂) := by
    rcases hUY with hUYp | hUYm <;> rcases hVY with hVYp | hVYm
    · exfalso
      have hφ_conj : IsDensityMatrix (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
          (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
          (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))) := by
        have heq : (U ⊗ₖ V) * (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
            (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
            (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3))) * (U ⊗ₖ V)ᴴ =
            ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
              (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
              (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hconj_kron,
            Matrix.mul_one, hUU, hVV, hUX, hVX, hUYp, hVYp, hUZ, hVZ]
        rw [← heq]
        refine ⟨hφ.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ V), ?_⟩
        rw [trace_mul_cycle, show (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 from by
          simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUV,
          Matrix.one_mul, hφ.trace_eq_one]
      have hsep := (fact_pre_not_separable ha0 hb0 hc0 hφ_conj).2
      have hsep_orig := isSeparableState_conj_unitary hU' hV' hsep
      have hback : (Uᴴ ⊗ₖ Vᴴ) * (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
          (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
          (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))) * (Uᴴ ⊗ₖ Vᴴ)ᴴ =
          ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
            (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
            (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3)) := by
        have hback1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul,
            Matrix.mul_one]
        have hback2 (N : Matrix (Fin 2) (Fin 2) ℂ) : Vᴴ * (V * N * Vᴴ) * V = N := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
            Matrix.mul_one]
        have hbA1 : Uᴴ * pauliX₂ * U = A.elem 1 := by rw [← hUX]; exact hback1 _
        have hbB1 : Vᴴ * pauliX₂ * V = B.elem 1 := by rw [← hVX]; exact hback2 _
        have hbA2 : Uᴴ * pauliY₂ * U = A.elem 2 := by rw [← hUYp]; exact hback1 _
        have hbB2 : Vᴴ * pauliY₂ * V = B.elem 2 := by rw [← hVYp]; exact hback2 _
        have hbA3 : Uᴴ * pauliZ₂ * U = A.elem 3 := by rw [← hUZ]; exact hback1 _
        have hbB3 : Vᴴ * pauliZ₂ * V = B.elem 3 := by rw [← hVZ]; exact hback2 _
        simp only [conjTranspose_kronecker, conjTranspose_conjTranspose, Matrix.mul_smul,
          Matrix.smul_mul, mul_add, add_mul, ← mul_kronecker_mul, Matrix.mul_one, hUHU, hVHV,
          hbA1, hbB1, hbA2, hbB2, hbA3, hbB3]
      rw [hback] at hsep_orig
      exact hnotsep hsep_orig
    · rw [hUYp, hVYm]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
    · rw [hUYm, hVYp]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
    · exfalso
      have hneg : (-pauliY₂) ⊗ₖ (-pauliY₂) = pauliY₂ ⊗ₖ pauliY₂ := by
        ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
      have hφ_conj : IsDensityMatrix (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
          (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
          (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))) := by
        have heq : (U ⊗ₖ V) * (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
            (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
            (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3))) * (U ⊗ₖ V)ᴴ =
            ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
              (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
              (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hconj_kron,
            Matrix.mul_one, hUU, hVV, hUX, hVX, hUYm, hVYm, hneg, hUZ, hVZ]
        rw [← heq]
        refine ⟨hφ.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ V), ?_⟩
        rw [trace_mul_cycle, show (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 from by
          simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUV,
          Matrix.one_mul, hφ.trace_eq_one]
      have hsep := (fact_pre_not_separable ha0 hb0 hc0 hφ_conj).2
      have hsep_orig := isSeparableState_conj_unitary hU' hV' hsep
      have hback : (Uᴴ ⊗ₖ Vᴴ) * (((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
          (a : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (b : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
          (c : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂))) * (Uᴴ ⊗ₖ Vᴴ)ᴴ =
          ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
            (a : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (b : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
            (c : ℂ) • (A.elem 3 ⊗ₖ B.elem 3)) := by
        have hback1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Uᴴ * (U * M * Uᴴ) * U = M := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul,
            Matrix.mul_one]
        have hback2 (N : Matrix (Fin 2) (Fin 2) ℂ) : Vᴴ * (V * N * Vᴴ) * V = N := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hVHV, Matrix.one_mul,
            Matrix.mul_one]
        have hbA1 : Uᴴ * pauliX₂ * U = A.elem 1 := by rw [← hUX]; exact hback1 _
        have hbB1 : Vᴴ * pauliX₂ * V = B.elem 1 := by rw [← hVX]; exact hback2 _
        have hbA2 : Uᴴ * (-pauliY₂) * U = A.elem 2 := by rw [← hUYm]; exact hback1 _
        have hbB2 : Vᴴ * (-pauliY₂) * V = B.elem 2 := by rw [← hVYm]; exact hback2 _
        have hbA3 : Uᴴ * pauliZ₂ * U = A.elem 3 := by rw [← hUZ]; exact hback1 _
        have hbB3 : Vᴴ * pauliZ₂ * V = B.elem 3 := by rw [← hVZ]; exact hback2 _
        rw [← hneg]
        simp only [conjTranspose_kronecker, conjTranspose_conjTranspose, Matrix.mul_smul,
          Matrix.smul_mul, mul_add, add_mul, ← mul_kronecker_mul, Matrix.mul_one, hUHU, hVHV,
          hbA1, hbB1, hbA2, hbB2, hbA3, hbB3]
      rw [hback] at hsep_orig
      exact hnotsep hsep_orig
  refine ⟨U, hU, V, hV, ?_⟩
  rw [eprState_pauli_expansion, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  have hA0 : A.elem (0 : Fin 4) = 1 := A.elem_zero
  have hB0 : B.elem (0 : Fin 4) = 1 := B.elem_zero
  have hUX4 : U * A.elem (1 : Fin 4) * Uᴴ = pauliX₂ := hUX
  have hVX4 : V * B.elem (1 : Fin 4) * Vᴴ = pauliX₂ := hVX
  have hY4 : (U * A.elem (2 : Fin 4) * Uᴴ) ⊗ₖ (V * B.elem (2 : Fin 4) * Vᴴ) =
      -(pauliY₂ ⊗ₖ pauliY₂) := hY_neg
  have hUZ4 : U * A.elem (3 : Fin 4) * Uᴴ = pauliZ₂ := hUZ
  have hVZ4 : V * B.elem (3 : Fin 4) * Vᴴ = pauliZ₂ := hVZ
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [hconj_kron, hA0, hB0, Matrix.mul_one, hUU, hVV, hUX4, hVX4, hY4, hUZ4, hVZ4,
    pauliBasis_elem, pauliConjBasis_elem, pauliMat_zero, pauliMat_one,
    pauliMat_two, pauliMat_three, ← pauliX₂_eq, ← pauliY₂_eq, ← pauliZ₂_eq]
  have hI_star : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext p q; simp [Matrix.one_apply]
  have hX_star : pauliX₂.map star = pauliX₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX₂_eq, TauCeti.pauli_apply]
  have hY_star : pauliY₂.map star = -pauliY₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliY₂_eq, TauCeti.pauli_apply]
  have hZ_star : pauliZ₂.map star = pauliZ₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ₂_eq, TauCeti.pauli_apply]
  rw [hI_star, hX_star, hY_star, hZ_star]
  have hkr : pauliY₂ ⊗ₖ (-pauliY₂) = -(pauliY₂ ⊗ₖ pauliY₂) := by
    ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
  rw [hkr]

/-- **Unconditional Pauli-diagonal EPR representation for `ChshNoiseModel`**:
for EVERY two-qubit state `Ψ` satisfying `ChshNoiseModel ρ Ψ` (separable OR non-separable),
there exist local unitaries `U, V ∈ U(2)` and real correlation weights `c : Fin 4 → ℝ` such that:
* `c 0 = 1`, `c 1 = quantumMaximalCorrelation Ψ ∈ [0, ρ]`, `|c 2| ≤ c 1`, `0 ≤ c 3 ≤ |c 2|`;
* `(U ⊗ V) Ψ (U ⊗ V)ᴴ = (1/4) ∑ i, c i · (pauliBasis.elem i ⊗ pauliConjBasis.elem i)`;
* if `¬IsSeparableState Ψ`, then `0 ≤ c 2`. -/
theorem chshNoiseModel_epr_rep {ρ : ℝ} {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hΨ : ChshNoiseModel ρ Ψ) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ),
      U ∈ unitaryGroup (Fin 2) ℂ ∧
      V ∈ unitaryGroup (Fin 2) ℂ ∧
      c 0 = 1 ∧
      c 1 = quantumMaximalCorrelation Ψ ∧
      0 ≤ c 1 ∧ c 1 ≤ ρ ∧
      |c 2| ≤ c 1 ∧
      0 ≤ c 3 ∧ c 3 ≤ |c 2| ∧
      (¬ IsSeparableState Ψ → 0 ≤ c 2) ∧
      (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
        ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i) := by
  obtain ⟨A, B, c₀, hc0, hc_anti, hc_nn, _, hΨ_exp, hc1_eq⟩ :=
    fact_corr_diag hΨ.isDensity hΨ.maxMixed
  obtain ⟨U, hU, hUX, hUZ, hUY⟩ := fact_onb_to_pauli A
  obtain ⟨V, hV, hVX, hVZ, hVY⟩ := fact_onb_to_pauli B
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hVV : V * Vᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV
  have hconj_kron (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      (U ⊗ₖ V) * (M ⊗ₖ N) * (U ⊗ₖ V)ᴴ = (U * M * Uᴴ) ⊗ₖ (V * N * Vᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hI_star : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext p q; simp [Matrix.one_apply]
  have hX_star : pauliX₂.map star = pauliX₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX₂_eq, TauCeti.pauli_apply]
  have hY_star : pauliY₂.map star = -pauliY₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliY₂_eq, TauCeti.pauli_apply]
  have hZ_star : pauliZ₂.map star = pauliZ₂ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ₂_eq, TauCeti.pauli_apply]
  have hc1_val : c₀ 1 = quantumMaximalCorrelation Ψ :=
    hc1_eq (by norm_num : 1 < Fintype.card (Fin 2) ^ 2)
  have hc1_le : c₀ 1 ≤ ρ := hc1_val ▸ hΨ.maxCorr_le
  have hc2_le : c₀ 2 ≤ c₀ 1 := hc_anti (by decide : (1 : Fin 4) ≤ 2)
  have hc3_le : c₀ 3 ≤ c₀ 2 := hc_anti (by decide : (2 : Fin 4) ≤ 3)
  have hA0 : A.elem (0 : Fin 4) = 1 := A.elem_zero
  have hB0 : B.elem (0 : Fin 4) = 1 := B.elem_zero
  have hΨ_four : Ψ = ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
      (c₀ 1 : ℂ) • (A.elem 1 ⊗ₖ B.elem 1) + (c₀ 2 : ℂ) • (A.elem 2 ⊗ₖ B.elem 2) +
      (c₀ 3 : ℂ) • (A.elem 3 ⊗ₖ B.elem 3)) := by
    have hcard : Fintype.card (Fin 2) ^ 2 = 4 := by norm_num
    have hsum : ∑ i : Fin (Fintype.card (Fin 2) ^ 2),
          (c₀ i : ℂ) • (A.elem i ⊗ₖ B.elem i) =
        ∑ i : Fin 4, (c₀ i : ℂ) • (A.elem i ⊗ₖ B.elem i) :=
      Fintype.sum_equiv (finCongr hcard) _ _ fun _ => rfl
    have hc0' : c₀ (0 : Fin 4) = 1 := by
      have h0eq : (0 : Fin (Fintype.card (Fin 2) ^ 2)) = StandardONB.zeroIdx (ι := Fin 2) :=
        Fin.ext (by rw [StandardONB.zeroIdx_val]; rfl)
      exact h0eq ▸ hc0
    have h4 : ((Fintype.card (Fin 2) : ℂ) ^ 2)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    rw [hΨ_exp, hsum, Fin.sum_univ_four, h4, hc0', hA0, hB0, Complex.ofReal_one, one_smul]
    rfl
  -- Check whether `(U A_2 Uᴴ) ⊗ (V B_2 Vᴴ)` equals `-(Y ⊗ Y)` or `+(Y ⊗ Y)`.
  by_cases hneg_sign : (U * A.elem 2 * Uᴴ) ⊗ₖ (V * B.elem 2 * Vᴴ) = -(pauliY₂ ⊗ₖ pauliY₂)
  · let c : Fin 4 → ℝ := ![1, c₀ 1, c₀ 2, c₀ 3]
    refine ⟨U, V, c, hU, hV, rfl, hc1_val, hc_nn 1, hc1_le,
      by simp [c, abs_of_nonneg (hc_nn 2), hc2_le], hc_nn 3,
      by simp [c, abs_of_nonneg (hc_nn 2), hc3_le],
      fun _ => hc_nn 2, ?_⟩
    rw [hΨ_four]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hconj_kron, Matrix.mul_one,
      hUU, hVV, hUX, hVX, hneg_sign, hUZ, hVZ, Fin.sum_univ_four, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, pauliBasis_elem, pauliConjBasis_elem, pauliMat_zero, pauliMat_one,
      pauliMat_two, pauliMat_three, ← pauliX₂_eq, ← pauliY₂_eq, ← pauliZ₂_eq, hI_star, hX_star,
      hY_star, hZ_star, Complex.ofReal_one, one_smul]
    have hkr : pauliY₂ ⊗ₖ (-pauliY₂) = -(pauliY₂ ⊗ₖ pauliY₂) := by
      ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
    rw [hkr]
  · -- Then `(U A_2 Uᴴ) ⊗ (V B_2 Vᴴ) = +(Y ⊗ Y)`! In this case `Ψ` MUST be separable.
    have hpos_sign : (U * A.elem 2 * Uᴴ) ⊗ₖ (V * B.elem 2 * Vᴴ) = pauliY₂ ⊗ₖ pauliY₂ := by
      rcases hUY with h1 | h1 <;> rcases hVY with h2 | h2
      · rw [h1, h2]
      · exfalso; apply hneg_sign; rw [h1, h2]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
      · exfalso; apply hneg_sign; rw [h1, h2]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
      · rw [h1, h2]; ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
    have hsepΨ : IsSeparableState Ψ := by
      have hU' : Uᴴ ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact (mem_unitaryGroup_iff').mp hU
      have hV' : Vᴴ ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact (mem_unitaryGroup_iff').mp hV
      have hUHU : Uᴴ * U = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
      have hVHV : Vᴴ * V = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hV
      have hUV : U ⊗ₖ V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
          ← mul_kronecker_mul, hUHU, hVHV, one_kronecker_one]
      have hconj_eq : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
          ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
            (c₀ 1 : ℂ) • (pauliX₂ ⊗ₖ pauliX₂) + (c₀ 2 : ℂ) • (pauliY₂ ⊗ₖ pauliY₂) +
            (c₀ 3 : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂)) := by
        rw [hΨ_four]
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hconj_kron,
          Matrix.mul_one, hUU, hVV, hUX, hVX, hpos_sign, hUZ, hVZ]
      have hdens : IsDensityMatrix ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ) := by
        refine ⟨hΨ.isDensity.posSemidef.mul_mul_conjTranspose_same (U ⊗ₖ V), ?_⟩
        rw [trace_mul_cycle, show (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 from by
          simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUV,
          Matrix.one_mul, hΨ.isDensity.trace_eq_one]
      rw [hconj_eq] at hdens
      have hsep_conj := (fact_pre_not_separable (hc_nn 1) (hc_nn 2) (hc_nn 3) hdens).2
      have hsep_back := isSeparableState_conj_unitary hU' hV' hsep_conj
      rw [← hconj_eq] at hsep_back
      have hid : (Uᴴ ⊗ₖ Vᴴ) * ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ) * (Uᴴ ⊗ₖ Vᴴ)ᴴ = Ψ := by
        simp only [conjTranspose_kronecker, conjTranspose_conjTranspose, Matrix.mul_assoc]
        have h1 : (Uᴴ ⊗ₖ Vᴴ) * (U ⊗ₖ V) = 1 := by
          rw [← mul_kronecker_mul, hUHU, hVHV, one_kronecker_one]
        rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ Vᴴ), h1, Matrix.one_mul, Matrix.mul_one]
      rwa [hid] at hsep_back
    let c : Fin 4 → ℝ := ![1, c₀ 1, -c₀ 2, c₀ 3]
    refine ⟨U, V, c, hU, hV, rfl, hc1_val, hc_nn 1, hc1_le,
      by simp [c, abs_of_nonneg (hc_nn 2), hc2_le], hc_nn 3,
      by simp [c, abs_of_nonneg (hc_nn 2), hc3_le],
      fun hns => absurd hsepΨ hns, ?_⟩
    rw [hΨ_four]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hconj_kron, Matrix.mul_one,
      hUU, hVV, hUX, hVX, hpos_sign, hUZ, hVZ, Fin.sum_univ_four, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, pauliBasis_elem, pauliConjBasis_elem, pauliMat_zero, pauliMat_one,
      pauliMat_two, pauliMat_three, ← pauliX₂_eq, ← pauliY₂_eq, ← pauliZ₂_eq, hI_star, hX_star,
      hY_star, hZ_star, Complex.ofReal_one, one_smul, Complex.ofReal_neg]
    have hkr : pauliY₂ ⊗ₖ (-pauliY₂) = -(pauliY₂ ⊗ₖ pauliY₂) := by
      ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply]
    rw [hkr, neg_smul, smul_neg, neg_neg]

end SeparabilityAndEPR

end Papers.arxiv_2509_20350
