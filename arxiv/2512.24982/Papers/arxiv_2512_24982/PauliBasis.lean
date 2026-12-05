module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Papers.arxiv_2512_24982.CliffordAction

import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-!
# Hermitian Pauli Matrix Basis and Hilbert–Schmidt Parseval Identity

This module packages multi-qubit Hermitian Pauli strings `pauliStringMat x z` on `Fin n → Bool`
on top of the canonical `InformationTheory.Coding.PauliOp` carrier from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`, and proves the Pauli basis expansion
(`matrix_eq_pauli_expansion`) and Hilbert–Schmidt Parseval identity
(`sum_norm_sq_trace_pauliStringMat`).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset InformationTheory.Coding

/-! ### Hermitian Pauli strings on `Fin n → Bool` via `PaperLib` `PauliOp` -/

/-- The Hermitian multi-qubit Pauli string `⨂_q σ_{x_q, z_q}` (`I, X, Z, Y = i X Z`) as a
`PaperLib` `InformationTheory.Coding.PauliOp (Fin n)`. -/
def pauliStringOp {n : ℕ} (x z : Fin n → ZMod 2) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 fun q ↦ (x q, z q)

/-- Computational-basis matrix of the Hermitian Pauli string `⨂_q σ_{x_q, z_q}` on `Fin n → Bool`,
obtained by reindexing `PauliOp.toMatrix` along `vecBoolToZMod2.symm`. -/
noncomputable def pauliStringMat {n : ℕ} (x z : Fin n → ZMod 2) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.reindex vecBoolToZMod2.symm vecBoolToZMod2.symm (pauliStringOp x z).toMatrix

/-- Binary symplectic label `(x, z) ∈ (𝔽₂^n)²` of an unsigned Hermitian Pauli string. -/
abbrev PauliLabel (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

private lemma zmod4_cases (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
  revert α; decide

private lemma zmod2_cases_sn (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma I_pow_mod_four_sn (k : ℕ) : (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add (α β : ZMod 4) :
    (Complex.I : ℂ) ^ (α + β).val = Complex.I ^ α.val * Complex.I ^ β.val := by
  rw [← pow_add, I_pow_mod_four_sn (α + β).val, I_pow_mod_four_sn (α.val + β.val)]
  congr 1; revert α β; decide

private lemma reindex_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext y x
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e (fun z ↦ A (e.symm y) z * B z (e.symm x))
    (fun w ↦ A (e.symm y) (e.symm w) * B (e.symm w) (e.symm x))
    fun z ↦ by rw [e.symm_apply_apply]

private lemma reindex_conjTranspose {α β : Type*} (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  ext y x; rfl

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext y x
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.symm.injective.eq_iff]

private lemma reindex_smul {α β : Type*} (e : α ≃ β) (c : ℂ) (A : Matrix α α ℂ) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := rfl

private lemma pauliStringOp_mul_self {n : ℕ} (x z : Fin n → ZMod 2) :
    pauliStringOp x z * pauliStringOp x z = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self _

theorem pauliStringMat_apply {n : ℕ} (x z : Fin n → ZMod 2) (y w : Fin n → Bool) :
    pauliStringMat x z y w =
      if vecBoolToZMod2 y = vecBoolToZMod2 w + x then
        (Complex.I ^ (∑ q : Fin n, ((x q * z q).val : ZMod 4)).val) *
          ∏ q : Fin n, (-1 : ℂ) ^ (z q * vecBoolToZMod2 w q).val
      else 0 := by
  simp [pauliStringMat, pauliStringOp, PauliOp.ofLocalFactors_def, PauliOp.toMatrix_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]

theorem pauliStringMat_zero {n : ℕ} :
    pauliStringMat (0 : Fin n → ZMod 2) 0 = 1 := by
  have hop : pauliStringOp (0 : Fin n → ZMod 2) 0 = 1 := by
    ext q <;> simp [pauliStringOp, PauliOp.ofLocalFactors_def]
  simp [pauliStringMat, hop]

theorem pauliStringMat_mul_self {n : ℕ} (x z : Fin n → ZMod 2) :
    pauliStringMat x z * pauliStringMat x z = 1 := by
  rw [pauliStringMat, ← reindex_mul, ← PauliOp.toMatrix_mul,
    pauliStringOp_mul_self, PauliOp.toMatrix_one]
  exact reindex_one _

theorem pauliStringMat_conjTranspose_mul_self {n : ℕ} (x z : Fin n → ZMod 2) :
    (pauliStringMat x z)ᴴ * pauliStringMat x z = 1 := by
  rw [pauliStringMat, reindex_conjTranspose, ← reindex_mul,
    PauliOp.toMatrix_conjTranspose_mul_self]
  exact reindex_one _

theorem pauliStringMat_conjTranspose {n : ℕ} (x z : Fin n → ZMod 2) :
    (pauliStringMat x z)ᴴ = pauliStringMat x z := by
  calc (pauliStringMat x z)ᴴ
      = (pauliStringMat x z)ᴴ * (pauliStringMat x z * pauliStringMat x z) := by
          rw [pauliStringMat_mul_self, Matrix.mul_one]
    _ = ((pauliStringMat x z)ᴴ * pauliStringMat x z) * pauliStringMat x z := by
          rw [Matrix.mul_assoc]
    _ = pauliStringMat x z := by rw [pauliStringMat_conjTranspose_mul_self, Matrix.one_mul]

/-- The Hermitian Pauli string `pauliStringMat x z` equals an explicit `i^k` scalar multiple of
`pauliXZ x z`. -/
theorem pauliStringMat_eq_smul_pauliXZ {n : ℕ} (x z : Fin n → ZMod 2) :
    pauliStringMat x z =
      (Complex.I ^ (∑ q : Fin n, ((x q * z q).val : ZMod 4)).val) • (pauliXZ x z).1 := by
  ext y w
  rw [pauliStringMat_apply, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  by_cases h : vecBoolToZMod2 y = vecBoolToZMod2 w + x
  · rw [ite_eq_left h, ite_eq_left h]
    congr 1
    have hprod : ∀ (s : Finset (Fin n)),
        (∏ q ∈ s, (-1 : ℂ) ^ (z q * vecBoolToZMod2 w q).val) =
          (-1 : ℂ) ^ (∑ q ∈ s, z q * vecBoolToZMod2 w q).val := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
        have hadd : ∀ u v : ZMod 2,
            (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
          intro u v
          have h1v : (1 : ZMod 2).val = 1 := rfl
          rcases zmod2_cases_sn u with rfl | rfl <;>
            rcases zmod2_cases_sn v with rfl | rfl <;>
            simp [show (1 + 1 : ZMod 2) = 0 from rfl, h1v]
        exact (hadd _ _).symm
    exact hprod Finset.univ
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Product of two Hermitian Pauli strings is a power of `i` times the sum-label Pauli string. -/
theorem pauliStringMat_mul {n : ℕ} (a b : PauliLabel n) :
    ∃ α : ZMod 4, pauliStringMat a.1 a.2 * pauliStringMat b.1 b.2 =
      (Complex.I ^ α.val) • pauliStringMat (a.1 + b.1) (a.2 + b.2) := by
  let P := pauliStringOp a.1 a.2
  let Q := pauliStringOp b.1 b.2
  let R := pauliStringOp (a.1 + b.1) (a.2 + b.2)
  refine ⟨(P * Q).phase - R.phase, ?_⟩
  rw [pauliStringMat, pauliStringMat, pauliStringMat, ← reindex_mul, ← PauliOp.toMatrix_mul,
    ← reindex_smul]
  congr 1
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul, PauliOp.toMatrix_apply, PauliOp.toMatrix_apply]
  have hx : (P * Q).xVec = R.xVec := by
    funext q; simp [P, Q, R, pauliStringOp, PauliOp.ofLocalFactors_def]
  have hz : (P * Q).zVec = R.zVec := by
    funext q; simp [P, Q, R, pauliStringOp, PauliOp.ofLocalFactors_def]
  rw [hx, hz]
  by_cases h : u = v + R.xVec
  · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, ← I_pow_zmod4_add, sub_add_cancel]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem trace_pauliStringMat {n : ℕ} (x z : Fin n → ZMod 2) :
    (pauliStringMat x z).trace = if x = 0 ∧ z = 0 then (2 ^ n : ℂ) else 0 := by
  have htr : (pauliStringMat x z).trace = (pauliStringOp x z).toMatrix.trace := by
    simp only [pauliStringMat, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Fintype.sum_equiv vecBoolToZMod2 _ _ fun _ ↦ rfl
  rw [htr, PauliOp.trace_toMatrix]
  have hx : (pauliStringOp x z).xVec = x := by simp [pauliStringOp, PauliOp.ofLocalFactors_def]
  have hz : (pauliStringOp x z).zVec = z := by simp [pauliStringOp, PauliOp.ofLocalFactors_def]
  rw [hx, hz]
  by_cases h0 : x = 0 ∧ z = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hph : (pauliStringOp (0 : Fin n → ZMod 2) 0).phase = 0 := by
      simp [pauliStringOp, PauliOp.ofLocalFactors_def]
    simp [hph]
  · simp [h0]

/-- Trace orthogonality of Hermitian Pauli strings: `Tr(P_a P_b) = 2^n` iff `a = b`, else `0`. -/
theorem trace_pauliStringMat_mul {n : ℕ} (a b : PauliLabel n) :
    (pauliStringMat a.1 a.2 * pauliStringMat b.1 b.2).trace =
      if a = b then (2 ^ n : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, pauliStringMat_mul_self, Matrix.trace_one]
    simp
  · rw [ite_eq_right hab]
    obtain ⟨α, hmul⟩ := pauliStringMat_mul a b
    rw [hmul, Matrix.trace_smul, trace_pauliStringMat]
    have hne : ¬(a.1 + b.1 = 0 ∧ a.2 + b.2 = 0) := by
      rintro ⟨h1, h2⟩
      apply hab
      have hadd : ∀ u v : Fin n → ZMod 2, u + v = 0 → u = v := fun u v h ↦ by
        funext i
        have hi := congrFun h i
        rcases zmod2_cases_sn (u i) with hu | hu <;> rcases zmod2_cases_sn (v i) with hv | hv <;>
          simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
      exact Prod.ext (hadd _ _ h1) (hadd _ _ h2)
    rw [ite_eq_right hne, smul_zero]

/-! ### Pauli expansion and Parseval identity -/

/-- Exact Pauli-basis expansion of any complex `2^n × 2^n` matrix `M`:
`M = 2^{-n} ∑_a Tr(P_a M) P_a`. -/
theorem matrix_eq_pauli_expansion {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    M = ((2 ^ n : ℂ)⁻¹) • ∑ a : PauliLabel n, (pauliStringMat a.1 a.2 * M).trace •
      pauliStringMat a.1 a.2 := by
  -- Show both sides have equal `(y, w)` entries by expanding the inner sum over `a = (x, z)`.
  have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  ext y w
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hsum_entry :
      (∑ a : PauliLabel n, ((pauliStringMat a.1 a.2 * M).trace • pauliStringMat a.1 a.2) y w) =
      (2 ^ n : ℂ) * M y w := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    -- Swap sums: `∑ a, (∑ u, ∑ v, P_a u v * M v u) * P_a y w =`
    -- `∑ u, ∑ v, M v u * ∑ a, P_a u v * P_a y w`.
    trans (∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
        M v u * ∑ a : PauliLabel n, pauliStringMat a.1 a.2 u v * pauliStringMat a.1 a.2 y w)
    · calc ∑ a : PauliLabel n,
            (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, pauliStringMat a.1 a.2 u v * M v u) *
              pauliStringMat a.1 a.2 y w
          = ∑ a : PauliLabel n, ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
              M v u * (pauliStringMat a.1 a.2 u v * pauliStringMat a.1 a.2 y w) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ u : Fin n → Bool, ∑ a : PauliLabel n, ∑ v : Fin n → Bool,
              M v u * (pauliStringMat a.1 a.2 u v * pauliStringMat a.1 a.2 y w) :=
            Finset.sum_comm
        _ = ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, ∑ a : PauliLabel n,
              M v u * (pauliStringMat a.1 a.2 u v * pauliStringMat a.1 a.2 y w) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.mul_sum]
    -- Evaluate `∑ a, P_a u v * P_a y w = 2^n` if `u = w ∧ v = y`, else `0`!
    have hinner : ∀ u v : Fin n → Bool,
        (∑ a : PauliLabel n, pauliStringMat a.1 a.2 u v * pauliStringMat a.1 a.2 y w) =
          if u = w ∧ v = y then (2 ^ n : ℂ) else 0 := by
      intro u v
      rw [Fintype.sum_prod_type]
      let x0 : Fin n → ZMod 2 := vecBoolToZMod2 u + vecBoolToZMod2 v
      rw [Finset.sum_eq_single x0]
      · have huv : vecBoolToZMod2 u = vecBoolToZMod2 v + x0 := by
          funext q; simp only [x0, Pi.add_apply]
          rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
            rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
            simp [h1, h2, show (1 + 1 : ZMod 2) = 0 from rfl]
        by_cases hyw : vecBoolToZMod2 y = vecBoolToZMod2 w + x0
        · have hterm (z : Fin n → ZMod 2) :
              pauliStringMat x0 z u v * pauliStringMat x0 z y w =
                ∏ q : Fin n,
                  (-1 : ℂ) ^ (z q * (vecBoolToZMod2 v q + vecBoolToZMod2 w q + x0 q)).val := by
            rw [pauliStringMat_apply, pauliStringMat_apply, ite_eq_left huv, ite_eq_left hyw]
            have hI2 :
                (Complex.I ^ (∑ q : Fin n, ((x0 q * z q).val : ZMod 4)).val) *
                  (Complex.I ^ (∑ q : Fin n, ((x0 q * z q).val : ZMod 4)).val) =
                ∏ q : Fin n, (-1 : ℂ) ^ (z q * x0 q).val := by
              rw [← I_pow_zmod4_add]
              have hsum2 : ∀ (s : Finset (Fin n)),
                  (Complex.I : ℂ) ^ ((∑ q ∈ s, ((x0 q * z q).val : ZMod 4)) +
                    ∑ q ∈ s, ((x0 q * z q).val : ZMod 4)).val =
                  ∏ q ∈ s, (-1 : ℂ) ^ (z q * x0 q).val := by
                intro s
                induction s using Finset.induction with
                | empty => simp
                | insert a t hat ih =>
                  rw [Finset.sum_insert hat, Finset.prod_insert hat, ← ih]
                  have hre : ((x0 a * z a).val : ZMod 4) + ∑ q ∈ t, ((x0 q * z q).val : ZMod 4) +
                      (((x0 a * z a).val : ZMod 4) + ∑ q ∈ t, ((x0 q * z q).val : ZMod 4)) =
                      (((x0 a * z a).val : ZMod 4) + ((x0 a * z a).val : ZMod 4)) +
                      ((∑ q ∈ t, ((x0 q * z q).val : ZMod 4)) +
                        ∑ q ∈ t, ((x0 q * z q).val : ZMod 4)) := by ring
                  rw [hre, I_pow_zmod4_add]
                  congr 1
                  have h1v2 : (1 : ZMod 2).val = 1 := rfl
                  have h2v4 : (1 + 1 : ZMod 4).val = 2 := by decide
                  rcases zmod2_cases_sn (x0 a) with h1 | h1 <;>
                    rcases zmod2_cases_sn (z a) with h2 | h2 <;>
                    simp [h1, h2, h1v2, h2v4, Complex.I_sq]
              exact hsum2 Finset.univ
            calc (Complex.I ^ (∑ q, ((x0 q * z q).val : ZMod 4)).val *
                    ∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 v q).val) *
                  (Complex.I ^ (∑ q, ((x0 q * z q).val : ZMod 4)).val *
                    ∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 w q).val)
                = ((Complex.I ^ (∑ q, ((x0 q * z q).val : ZMod 4)).val) *
                    (Complex.I ^ (∑ q, ((x0 q * z q).val : ZMod 4)).val)) *
                  ((∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 v q).val) *
                    (∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 w q).val)) := by ring
              _ = (∏ q, (-1 : ℂ) ^ (z q * x0 q).val) *
                  ((∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 v q).val) *
                    (∏ q, (-1 : ℂ) ^ (z q * vecBoolToZMod2 w q).val)) := by rw [hI2]
              _ = ∏ q, (-1 : ℂ) ^ (z q * (vecBoolToZMod2 v q + vecBoolToZMod2 w q + x0 q)).val := by
                  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun q _ ↦ ?_
                  have h1v : (1 : ZMod 2).val = 1 := rfl
                  rcases zmod2_cases_sn (z q) with h1 | h1 <;>
                    rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
                    rcases zmod2_cases_sn (vecBoolToZMod2 w q) with h3 | h3 <;>
                    rcases zmod2_cases_sn (x0 q) with h4 | h4 <;>
                    simp [h1, h2, h3, h4, h1v, show (1 + 1 : ZMod 2) = 0 from rfl]
          simp_rw [hterm]
          let d : Fin n → ZMod 2 := fun q ↦ vecBoolToZMod2 v q + vecBoolToZMod2 w q + x0 q
          have hd_iff : d = 0 ↔ u = w ∧ v = y := by
            constructor
            · intro hd
              have huw : vecBoolToZMod2 u = vecBoolToZMod2 w := by
                funext q; have hq := congrFun hd q
                simp only [d, x0, Pi.zero_apply, Pi.add_apply] at hq
                rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
                  rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
                  rcases zmod2_cases_sn (vecBoolToZMod2 w q) with h3 | h3 <;>
                  simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
              have hvy : vecBoolToZMod2 v = vecBoolToZMod2 y := by
                funext q; have hq := congrFun hyw q
                have hqu := congrFun huw q
                simp only [x0, Pi.add_apply] at hq
                rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
                  rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
                  rcases zmod2_cases_sn (vecBoolToZMod2 w q) with h3 | h3 <;>
                  rcases zmod2_cases_sn (vecBoolToZMod2 y q) with h4 | h4 <;>
                  simp_all [show (1 + 1 : ZMod 2) = 0 from rfl]
              exact ⟨vecBoolToZMod2.injective huw, vecBoolToZMod2.injective hvy⟩
            · rintro ⟨rfl, rfl⟩
              funext q; simp only [d, x0, Pi.zero_apply, Pi.add_apply]
              rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
                rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
                simp [h1, h2, show (1 + 1 : ZMod 2) = 0 from rfl]
          by_cases hd0 : d = 0
          · rw [ite_eq_left (hd_iff.mp hd0)]
            have h1 : ∀ z : Fin n → ZMod 2,
                (∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) = 1 := fun z ↦
              Finset.prod_eq_one fun q _ ↦ by simp [congrFun hd0 q]
            change (∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) = _
            simp_rw [h1]
            simp
          · rw [ite_eq_right (mt hd_iff.mpr hd0)]
            obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hd0
            have hq₀1 : d q₀ = 1 := (zmod2_cases_sn (d q₀)).resolve_left hq₀
            let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
              fun z ↦ Function.update z q₀ (z q₀ + 1)
            have hflip_inv : Function.Involutive flip := fun z ↦ by
              funext q; by_cases hq : q = q₀
              · subst hq; simp [flip, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl]
              · simp [flip, hq]
            have hneg : ∀ z : Fin n → ZMod 2,
                (∏ q : Fin n, (-1 : ℂ) ^ (flip z q * d q).val) =
                  -(∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) := fun z ↦ by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀)]
              have hrest :
                  (∏ q ∈ Finset.univ.erase q₀, (-1 : ℂ) ^ (flip z q * d q).val) =
                  ∏ q ∈ Finset.univ.erase q₀, (-1 : ℂ) ^ (z q * d q).val :=
                Finset.prod_congr rfl fun q hq ↦ by
                  have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
                  simp [flip, Function.update_of_ne hne]
              rw [hrest, ← neg_mul]
              congr 1
              simp only [flip, Function.update_self, hq₀1, mul_one]
              have h1v : (1 : ZMod 2).val = 1 := rfl
              rcases zmod2_cases_sn (z q₀) with hz | hz <;>
                simp [hz, h1v, show (1 + 1 : ZMod 2) = 0 from rfl]
            have hsum_neg :
                (∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) =
                -(∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) := by
              rw [← Finset.sum_neg_distrib]
              refine (Fintype.sum_equiv hflip_inv.toPerm _ _ fun z ↦ ?_).symm
              exact (hneg z).symm
            have h2s : (2 : ℂ) * (∑ z : Fin n → ZMod 2, ∏ q : Fin n, (-1 : ℂ) ^ (z q * d q).val) =
                0 := by linear_combination hsum_neg
            exact (mul_eq_zero.mp h2s).resolve_left (by norm_num)
        · have hnot : ¬(u = w ∧ v = y) := by
            rintro ⟨rfl, rfl⟩
            apply hyw
            funext q; simp only [x0, Pi.add_apply]
            rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
              rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
              simp [h1, h2, show (1 + 1 : ZMod 2) = 0 from rfl]
          rw [ite_eq_right hnot]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [pauliStringMat_apply x0 z y w, ite_eq_right hyw, mul_zero]
      · intro x _ hxx0
        have hne : vecBoolToZMod2 u ≠ vecBoolToZMod2 v + x := fun h ↦ hxx0 (by
          funext q; have hq := congrFun h q
          simp only [x0, Pi.add_apply]
          rcases zmod2_cases_sn (vecBoolToZMod2 u q) with h1 | h1 <;>
            rcases zmod2_cases_sn (vecBoolToZMod2 v q) with h2 | h2 <;>
            rcases zmod2_cases_sn (x q) with h3 | h3 <;>
            simp_all [show (1 + 1 : ZMod 2) = 0 from rfl])
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [pauliStringMat_apply x z u v, ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ x0) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single y]
      · simp [mul_comm]
      · intro v _ hvy; simp [hvy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro u _ huw
      refine Finset.sum_eq_zero fun v _ ↦ by simp [huw]
    · intro h; exact absurd (Finset.mem_univ w) h
  rw [hsum_entry, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Hilbert–Schmidt Parseval identity for the Pauli basis:
`∑_a ‖Tr(P_a M)‖^2 = 2^n * Tr(Mᴴ M)` (evaluated on unitary `M`, giving `4^n`). -/
theorem sum_norm_sq_trace_pauliStringMat {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hM : Mᴴ * M = 1) :
    ∑ a : PauliLabel n, ‖(pauliStringMat a.1 a.2 * M).trace‖ ^ 2 = (4 ^ n : ℝ) := by
  have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have htr_id : (Mᴴ * M).trace = (2 ^ n : ℂ) := by
    rw [hM, Matrix.trace_one]; simp
  have hexp := matrix_eq_pauli_expansion M
  have hmul_tr :
      (2 ^ n : ℂ) = ((2 ^ n : ℂ)⁻¹) * ∑ a : PauliLabel n,
        star (pauliStringMat a.1 a.2 * M).trace * (pauliStringMat a.1 a.2 * M).trace := by
    calc (2 ^ n : ℂ) = (Mᴴ * M).trace := htr_id.symm
      _ = ((((2 ^ n : ℂ)⁻¹) • ∑ a : PauliLabel n,
            (pauliStringMat a.1 a.2 * M).trace • pauliStringMat a.1 a.2)ᴴ * M).trace := by
          rw [← hexp]
      _ = ((2 ^ n : ℂ)⁻¹) * ∑ a : PauliLabel n,
            star (pauliStringMat a.1 a.2 * M).trace * (pauliStringMat a.1 a.2 * M).trace := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.smul_mul,
            Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
          have hstar2 : star ((2 ^ n : ℂ)⁻¹) = (2 ^ n : ℂ)⁻¹ := by simp
          rw [hstar2, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.conjTranspose_smul, pauliStringMat_conjTranspose, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul]
  have hcomplex :
      (∑ a : PauliLabel n, (‖(pauliStringMat a.1 a.2 * M).trace‖ ^ 2 : ℂ)) = (4 ^ n : ℂ) := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = star z * z := fun z ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact (Complex.ofReal_pow ‖z‖ 2).symm
    simp_rw [hnorm]
    have h := congrArg ((2 ^ n : ℂ) * ·) hmul_tr
    rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at h
    rw [← h, ← mul_pow]; norm_num
  have hre := congrArg Complex.re hcomplex
  have hre_lhs : (∑ a : PauliLabel n, (‖(pauliStringMat a.1 a.2 * M).trace‖ ^ 2 : ℂ)).re =
      ∑ a : PauliLabel n, ‖(pauliStringMat a.1 a.2 * M).trace‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    norm_cast
  have hre_rhs : ((4 ^ n : ℂ)).re = (4 ^ n : ℝ) := by norm_cast
  rw [hre_lhs, hre_rhs] at hre
  exact hre

end Papers.arxiv_2512_24982
