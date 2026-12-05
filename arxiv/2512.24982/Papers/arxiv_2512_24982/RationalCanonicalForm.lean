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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized Jordan Normal Form and Binary Eigenspace Counting

This module proves Theorem 1 (`thm:rationalcanonicalform`, Generalized Jordan Normal Form / Primary
Rational Canonical Form over an arbitrary field `K`), constructs the explicit Pascal-triangle basis
change between `C_{(X + 1)^d}` and the lower-bidiagonal matrix `B_d` over `ZMod 2` (used in
Lemma 2), proves Lemma 9 (`thm:eigenblocks`, showing the number `c` of `(X + 1)^d` blocks equals
the dimension `λ` of the `1`-eigenspace over `ZMod 2`), and establishes the block-counting bound
`n - c' ≤ 2 * (n - c)` used in Theorem 8 (`thm:depthoptimalapprox`).

## Main definitions

- `companionMatrix`: the `d × d` Frobenius companion matrix `C_f` of a polynomial `f : K[X]`.
- `sigmaBlockDiag`: flattened `n × n` block-diagonal matrix from blocks of sizes `r : Fin s → ℕ`
  summing to `n`.
- `bidiagMatrix`, `pascalMatrix`: the lower-bidiagonal matrix `B_d` and upper-triangular Pascal
  involution `M_d` over `ZMod 2`.
- `PrimaryRCF`: bundled primary rational canonical form witness for a square matrix `A`.

## Main results

- `generalized_jordan_normal_form` (Theorem 1, `thm:rationalcanonicalform`): every `n × n` matrix
  over any field `K` is similar to a block-diagonal matrix of prime-power companion blocks
  `C_{q_i^{e_i}}`.
- `pascalMatrix_mul_self`, `bidiagMatrix_mul_pascalMatrix`: `M_d^2 = I` and
  `B_d * M_d = M_d * C_{(X + 1)^d}` over `ZMod 2`.
- `eigenblocks_eq_finrank_ker` (Lemma 9, `thm:eigenblocks`): for `M : GL (Fin n) (ZMod 2)`,
  the number `c` of `(X + 1)^e` elementary-divisor blocks equals
  `λ = Module.finrank (ZMod 2) (LinearMap.ker (M - 1).mulVecLin)`.
- `sub_oneBlocks_le_two_mul_sub_xp1Blocks`: `n - c' ≤ 2 * (n - c)`.
-/

public section

namespace Papers.arxiv_2512_24982

open Matrix Polynomial Finset
open scoped DirectSum

/-! ### Companion matrices and block-diagonal matrices -/

/-- The `d × d` companion matrix `C_f` of a polynomial `f = a_0 + a_1 X + ⋯ + a_{d-1} X^{d-1} + X^d`
with `1`s on the subdiagonal and `-a_i` in the last column (Theorem 1, `main.tex:167-173`). -/
def companionMatrix {R : Type*} [Ring R] (d : ℕ) (f : R[X]) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < d then (if i.1 = j.1 + 1 then 1 else 0) else -f.coeff i.1

theorem companionMatrix_apply {R : Type*} [Ring R] (d : ℕ) (f : R[X]) (i j : Fin d) :
    companionMatrix d f i j =
      if j.1 + 1 < d then (if i.1 = j.1 + 1 then 1 else 0) else -f.coeff i.1 := by
  unfold companionMatrix; rfl

private def sigmaBlockEntry {R : Type*} [Zero R] {s : ℕ} (r : Fin s → ℕ)
    (B : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) R)
    (pa pb : Σ i : Fin s, Fin (r i)) : R :=
  if h : pa.1 = pb.1 then B pa.1 pa.2 (Fin.cast (congrArg r h.symm) pb.2) else 0

/-- Flattened `n × n` block-diagonal matrix of blocks `B i` of sizes `r i` with `∑ i, r i = n`. -/
def sigmaBlockDiag {R : Type*} [Zero R] {s n : ℕ} (r : Fin s → ℕ)
    (hsum : ∑ i : Fin s, r i = n) (B : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) R) :
    Matrix (Fin n) (Fin n) R :=
  let e : (Σ i : Fin s, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  Matrix.of fun a b ↦ sigmaBlockEntry r B (e.symm a) (e.symm b)

theorem sigmaBlockDiag_apply_same {R : Type*} [Zero R] {s n : ℕ} (r : Fin s → ℕ)
    (hsum : ∑ i : Fin s, r i = n) (B : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) R)
    (k : Fin s) (j j' : Fin (r k)) :
    sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k, j'⟩)) = B k j j' := by
  unfold sigmaBlockDiag
  dsimp only [Matrix.of_apply]
  change sigmaBlockEntry r B
    ((finSigmaFinEquiv.trans (finCongr hsum)).symm
      ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨k, j⟩))
    ((finSigmaFinEquiv.trans (finCongr hsum)).symm
      ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨k, j'⟩)) = B k j j'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [sigmaBlockEntry]

theorem sigmaBlockDiag_apply_ne {R : Type*} [Zero R] {s n : ℕ} (r : Fin s → ℕ)
    (hsum : ∑ i : Fin s, r i = n) (B : ∀ i : Fin s, Matrix (Fin (r i)) (Fin (r i)) R)
    {k k' : Fin s} (hk : k ≠ k') (j : Fin (r k)) (j' : Fin (r k')) :
    sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨k', j'⟩)) = 0 := by
  unfold sigmaBlockDiag
  dsimp only [Matrix.of_apply]
  change sigmaBlockEntry r B
    ((finSigmaFinEquiv.trans (finCongr hsum)).symm
      ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨k, j⟩))
    ((finSigmaFinEquiv.trans (finCongr hsum)).symm
      ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨k', j'⟩)) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [sigmaBlockEntry, hk]

/-- Action of `companionMatrix (d + 1) q` on standard basis vectors `e_k` (`k < d`). -/
theorem companionMatrix_mulVec_single_castSucc {R : Type*} [Ring R] {d : ℕ} (q : R[X])
    (k : Fin d) :
    companionMatrix (d + 1) q *ᵥ Pi.single k.castSucc (1 : R) = Pi.single k.succ 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    companionMatrix_apply]
  have hlt : k.castSucc.1 + 1 < d + 1 := by simp [k.isLt]
  rw [ite_eq_left hlt]
  by_cases hi : i = k.succ
  · subst hi; simp
  · have hval : i.1 ≠ k.castSucc.1 + 1 := fun h ↦ hi (Fin.ext h)
    rw [ite_eq_right hval, Pi.single_eq_of_ne hi]

/-- Action of `companionMatrix (d + 1) q` on the last standard basis vector `e_d`. -/
theorem companionMatrix_mulVec_single_last {R : Type*} [Ring R] {d : ℕ} (q : R[X]) :
    companionMatrix (d + 1) q *ᵥ Pi.single (Fin.last d) (1 : R) =
      fun i : Fin (d + 1) ↦ -q.coeff i.1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    companionMatrix_apply]
  have hnot : ¬((Fin.last d).1 + 1 < d + 1) := by simp
  rw [ite_eq_right hnot]

/-- Powers `C_q^k * e_0 = e_k` for `k ≤ d`. -/
theorem companionMatrix_pow_mulVec_single_zero {R : Type*} [Ring R] {d : ℕ} (q : R[X])
    (k : Fin (d + 1)) :
    (companionMatrix (d + 1) q ^ k.1) *ᵥ Pi.single (0 : Fin (d + 1)) (1 : R) =
      Pi.single k 1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    rfl
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMatrix_mulVec_single_castSucc q ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Evaluating a polynomial `f` of degree `< d + 1` at `C_q` applied to `e_0` recovers the
coefficient vector of `f`. -/
theorem aeval_companionMatrix_mulVec_single_zero_of_lt {K : Type*} [Field K] {d : ℕ}
    (q f : K[X]) (hf : f.degree < (d + 1 : ℕ)) :
    (Polynomial.aeval (companionMatrix (d + 1) q) f) *ᵥ Pi.single (0 : Fin (d + 1)) (1 : K) =
      fun i : Fin (d + 1) ↦ f.coeff i.1 := by
  have hf_sum : f = ∑ i : Fin (d + 1), Polynomial.C (f.coeff i.1) * Polynomial.X ^ i.1 := by
    ext m
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m < d + 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hbm
        have hne : m ≠ b.1 := fun h ↦ hbm (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))]
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : m ≠ b.1 := by omega
      simp [hne]
  conv_lhs => rw [hf_sum]
  rw [map_sum, Matrix.sum_mulVec]
  ext i
  simp only [Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    companionMatrix_pow_mulVec_single_zero, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    rw [Pi.single_eq_of_ne (Ne.symm hbi), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `q(C_q) * e_0 = 0` for any monic polynomial `q` of degree `d + 1`. -/
theorem aeval_companionMatrix_self_mulVec_single_zero {K : Type*} [Field K] {d : ℕ}
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = d + 1) :
    (Polynomial.aeval (companionMatrix (d + 1) q) q) *ᵥ
      Pi.single (0 : Fin (d + 1)) (1 : K) = 0 := by
  have hsplit : q = Polynomial.X ^ (d + 1) +
      ∑ i : Fin (d + 1), Polynomial.C (q.coeff i.1) * Polynomial.X ^ i.1 := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    conv_rhs => arg 2; rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m < d + 1
    · rw [ite_eq_right (Nat.ne_of_lt hm), zero_add, Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hbm
        have hne : m ≠ b.1 := fun h ↦ hbm (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : (∑ i : Fin (d + 1), q.coeff i.1 * if m = i.1 then (1 : K) else 0) =
          0 := Finset.sum_eq_zero fun b _ ↦ by
        have hne : m ≠ b.1 := by omega
        simp [hne]
      rw [hsum0, add_zero]
      by_cases hmeq : m = d + 1
      · subst hmeq; rw [ite_eq_left rfl, ← hdeg]; exact hq.leadingCoeff
      · rw [ite_eq_right hmeq]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hpow : (companionMatrix (d + 1) q ^ (d + 1)) *ᵥ Pi.single (0 : Fin (d + 1)) (1 : K) =
      fun i ↦ -q.coeff i.1 := by
    have hlast := companionMatrix_pow_mulVec_single_zero q (Fin.last d)
    simp only [Fin.val_last] at hlast
    rw [pow_succ', ← Matrix.mulVec_mulVec, hlast]
    exact companionMatrix_mulVec_single_last q
  have hrewrite : Polynomial.aeval (companionMatrix (d + 1) q) q =
      Polynomial.aeval (companionMatrix (d + 1) q) (Polynomial.X ^ (d + 1) +
        ∑ i : Fin (d + 1), Polynomial.C (q.coeff i.1) * Polynomial.X ^ i.1) :=
    congrArg (Polynomial.aeval (companionMatrix (d + 1) q)) hsplit
  rw [hrewrite, map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec, map_sum, Matrix.sum_mulVec,
    hpow]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, companionMatrix_pow_mulVec_single_zero, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    rw [Pi.single_eq_of_ne (Ne.symm hbi), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `q(C_q) = 0` for any monic polynomial `q` of degree `d + 1`. -/
theorem aeval_companionMatrix_self {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) :
    Polynomial.aeval (companionMatrix (d + 1) q) q = 0 := by
  ext i j
  have hcol : (Polynomial.aeval (companionMatrix (d + 1) q) q *ᵥ Pi.single j (1 : K)) i = 0 := by
    rw [← companionMatrix_pow_mulVec_single_zero q j, Matrix.mulVec_mulVec]
    have hcomm : Polynomial.aeval (companionMatrix (d + 1) q) q * companionMatrix (d + 1) q ^ j.1 =
        companionMatrix (d + 1) q ^ j.1 * Polynomial.aeval (companionMatrix (d + 1) q) q := by
      have h1 : companionMatrix (d + 1) q ^ j.1 =
          Polynomial.aeval (companionMatrix (d + 1) q) (Polynomial.X ^ j.1 : K[X]) := by simp
      rw [h1, ← map_mul, mul_comm, map_mul]
    rw [hcomm, ← Matrix.mulVec_mulVec, aeval_companionMatrix_self_mulVec_single_zero hq hdeg,
      Matrix.mulVec_zero, Pi.zero_apply]
  simpa [Matrix.mulVec_single] using hcol

private lemma mem_span_singleton_iff_aeval_mulVec_zero {K : Type*} [Field K] {d : ℕ}
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = d + 1) (f : K[X]) :
    f ∈ Ideal.span ({q} : Set K[X]) ↔
      (Polynomial.aeval (companionMatrix (d + 1) q) f) *ᵥ Pi.single (0 : Fin (d + 1)) (1 : K) =
        0 := by
  have hdeg' : q.degree = (d + 1 : ℕ) := by rw [Polynomial.degree_eq_natDegree hq.ne_zero, hdeg]
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, aeval_companionMatrix_self hq hdeg, zero_mul, Matrix.zero_mulVec]
  · intro h
    have hrem_vec :
        (Polynomial.aeval (companionMatrix (d + 1) q) (f %ₘ q)) *ᵥ
          Pi.single (0 : Fin (d + 1)) (1 : K) = 0 := by
      have h1 : Polynomial.aeval (companionMatrix (d + 1) q) f =
          Polynomial.aeval (companionMatrix (d + 1) q) (f %ₘ q) := by
        conv_lhs => rw [← Polynomial.modByMonic_add_div f q]
        rw [map_add, map_mul, aeval_companionMatrix_self hq hdeg, zero_mul, add_zero]
      rwa [← h1]
    have hrem_deg : (f %ₘ q).degree < (d + 1 : ℕ) := hdeg' ▸ Polynomial.degree_modByMonic_lt f hq
    have hrem_zero : f %ₘ q = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      by_cases hm : m < d + 1
      · have hi := congrFun
          (aeval_companionMatrix_mulVec_single_zero_of_lt q (f %ₘ q) hrem_deg) ⟨m, hm⟩
        rw [hrem_vec, Pi.zero_apply] at hi
        exact hi.symm
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hq).mp hrem_zero

private noncomputable def cyclicQuotEquivCompanion {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) ≃ₗ[K] (Fin (d + 1) → K) :=
  let ev : K[X] →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := fun f ↦ (Polynomial.aeval (companionMatrix (d + 1) q) f) *ᵥ
        Pi.single (0 : Fin (d + 1)) (1 : K)
      map_add' := fun f₁ f₂ ↦ by rw [map_add, Matrix.add_mulVec]
      map_smul' := fun c f ↦ by
        rw [AlgHom.map_smul_of_tower, Matrix.smul_mulVec, RingHom.id_apply] }
  let desc : (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] (Fin (d + 1) → K) :=
    { toFun := Quotient.lift ev fun f₁ f₂ hrel ↦ by
        have hsub : f₁ - f₂ ∈ Ideal.span ({q} : Set K[X]) := (Submodule.quotientRel_def _).mp hrel
        exact sub_eq_zero.mp <| by
          rw [← map_sub]
          exact (mem_span_singleton_iff_aeval_mulVec_zero hq hdeg (f₁ - f₂)).mp hsub
      map_add' := fun x y ↦ by
        obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add ev f₁ f₂
      map_smul' := fun c x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact map_smul ev c f }
  LinearEquiv.ofBijective desc
    ⟨fun x y hxy ↦ by
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h0 : ev (f₁ - f₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      exact Ideal.Quotient.eq.mpr
        ((mem_span_singleton_iff_aeval_mulVec_zero hq hdeg (f₁ - f₂)).mpr h0),
    fun v ↦ by
      let f : K[X] := ∑ i : Fin (d + 1), Polynomial.C (v i) * Polynomial.X ^ i.1
      have hfdeg : f.degree < (d + 1 : ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i _
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (v i)) ?_
        exact WithBot.coe_lt_coe.mpr i.2
      refine ⟨Ideal.Quotient.mk _ f, ?_⟩
      change ev f = v
      change (Polynomial.aeval (companionMatrix (d + 1) q) f) *ᵥ Pi.single 0 1 = v
      rw [aeval_companionMatrix_mulVec_single_zero_of_lt q f hfdeg]
      ext i
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        have hne : i.1 ≠ b.1 := fun h ↦ hbi (Fin.ext h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi⟩

private lemma cyclicQuotEquivCompanion_X_smul {K : Type*} [Field K] {d : ℕ} {q : K[X]}
    (hq : q.Monic) (hdeg : q.natDegree = d + 1) (x : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    cyclicQuotEquivCompanion hq hdeg ((Polynomial.X : K[X]) • x) =
      (companionMatrix (d + 1) q).mulVecLin (cyclicQuotEquivCompanion hq hdeg x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (Polynomial.aeval (companionMatrix (d + 1) q) (Polynomial.X * f)) *ᵥ Pi.single 0 1 =
    companionMatrix (d + 1) q *ᵥ
      ((Polynomial.aeval (companionMatrix (d + 1) q) f) *ᵥ Pi.single 0 1)
  rw [map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec]

/-! ### Theorem 1: Generalized Jordan Normal Form -/

/-- A primary rational canonical form (Generalized Jordan Normal Form) decomposition of an `n × n`
matrix `A` over a field `K`: `S * A * S⁻¹ = diag(C_{q_1^{e_1}}, …, C_{q_s^{e_s}})` with each
`q_i` monic irreducible and `e_i ≥ 1`. -/
structure PrimaryRCF {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) where
  /-- Number of elementary-divisor companion blocks. -/
  numBlocks : ℕ
  /-- Monic irreducible base polynomial `q_i` of block `i`. -/
  irred : Fin numBlocks → K[X]
  /-- Positive multiplicity `e_i ≥ 1` of block `i`. -/
  exp : Fin numBlocks → ℕ
  /-- Each `q_i` is monic. -/
  irred_monic : ∀ i, (irred i).Monic
  /-- Each `q_i` is irreducible. -/
  irred_irreducible : ∀ i, Irreducible (irred i)
  /-- Each multiplicity is positive. -/
  exp_pos : ∀ i, 1 ≤ exp i
  /-- Block degrees sum to `n`. -/
  sum_deg : ∑ i : Fin numBlocks, (irred i ^ exp i).natDegree = n
  /-- Similarity change-of-basis matrix `S ∈ GL_n(K)`. -/
  basisChange : GL (Fin n) K
  /-- Exact similarity equation `S * A * S⁻¹ = diag(C_{q_i^{e_i}})`. -/
  conj_eq :
    (basisChange : Matrix (Fin n) (Fin n) K) * A *
        ((basisChange⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      sigmaBlockDiag (fun i ↦ (irred i ^ exp i).natDegree) sum_deg
        (fun i ↦ companionMatrix (irred i ^ exp i).natDegree (irred i ^ exp i))

/-- **Theorem 1 (`thm:rationalcanonicalform`, Generalized Jordan Normal Form)**:
Given any `n × n` matrix `A` over an arbitrary field `K`, there exist `k` prime-power polynomials
`f_i = q_i^{e_i} ∈ K[X]` (with `q_i` monic irreducible and `e_i ≥ 1`) whose degrees sum to `n` and
an invertible matrix `S ∈ GL_n(K)` such that `S A S⁻¹ = diag(C_{f_1}, …, C_{f_k})`. -/
theorem generalized_jordan_normal_form {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Nonempty (PrimaryRCF A) := by
  classical
  let φ : Module.End K (Fin n → K) := A.mulVecLin
  have htor : Module.IsTorsion K[X] (Module.AEval' φ) := fun m ↦ by
    refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    change (LinearMap.charpoly φ : K[X]) • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ, zero_smul, map_zero]
  obtain ⟨ι, fι, p₀, hp₀, e₀, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := Module.AEval' φ) htor
  let _ : Fintype ι := fι
  let W : ι → Type _ := fun i ↦ K[X] ⧸ Ideal.span ({p₀ i ^ e₀ i} : Set K[X])
  have hW_zero (i : ι) (hi : ¬ 1 ≤ e₀ i) (w : W i) : w = 0 := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.Quotient.eq_zero_iff_mem, Nat.eq_zero_of_not_pos hi, pow_zero,
      Ideal.span_singleton_one]
    exact Submodule.mem_top
  let dsEqv : (⨁ i : ι, W i) ≃ₗ[K] ∀ i : ι, W i := DirectSum.linearEquivFunOnFintype K ι W
  let e₁ : (Fin n → K) ≃ₗ[K] ∀ i : ι, W i :=
    (Module.AEval'.of φ).trans ((iso.restrictScalars K).trans dsEqv)
  have he₁ (v : Fin n → K) (i : ι) : e₁ (φ v) i = (Polynomial.X : K[X]) • e₁ v i := by
    change dsEqv (iso ((Module.AEval'.of φ) (φ v))) i =
      (Polynomial.X : K[X]) • dsEqv (iso ((Module.AEval'.of φ) v)) i
    rw [← Module.AEval'.X_smul_of, iso.map_smul]
    exact DFinsupp.smul_apply (Polynomial.X : K[X]) (iso ((Module.AEval'.of φ) v)) i
  let J := {i : ι // 1 ≤ e₀ i}
  let s : ℕ := Fintype.card J
  let es : J ≃ Fin s := Fintype.equivFin J
  let e₂a : (∀ i : ι, W i) ≃ₗ[K] ∀ j : J, W j.1 :=
    { toFun := fun u j ↦ u j.1
      invFun := fun w i ↦ if hi : 1 ≤ e₀ i then w ⟨i, hi⟩ else 0
      left_inv := fun u ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact (hW_zero i hi (u i)).symm
      right_inv := fun w ↦ funext fun j ↦ by dsimp only; exact dite_eq_left j.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e₂b : (∀ j : J, W j.1) ≃ₗ[K] ∀ k : Fin s, W (es.symm k).1 :=
    LinearEquiv.piCongrLeft' K (fun j : J ↦ W j.1) es
  let p : Fin s → K[X] := fun k ↦ normalize (p₀ (es.symm k).1)
  let e : Fin s → ℕ := fun k ↦ e₀ (es.symm k).1
  have hp_monic (k : Fin s) : (p k).Monic :=
    Polynomial.monic_normalize (hp₀ (es.symm k).1).ne_zero
  have hp_irr (k : Fin s) : Irreducible (p k) :=
    (associated_normalize (p₀ (es.symm k).1)).irreducible_iff.mp (hp₀ (es.symm k).1)
  have he_pos (k : Fin s) : 1 ≤ e k := (es.symm k).2
  have hp_deg_pos (k : Fin s) : 1 ≤ (p k).natDegree := by
    by_contra h0
    exact (hp_irr k).not_isUnit
      (Polynomial.eq_one_of_monic_natDegree_zero (hp_monic k) (Nat.eq_zero_of_not_pos h0) ▸
        isUnit_one)
  let r : Fin s → ℕ := fun k ↦ (p k ^ e k).natDegree
  have hr_pos (k : Fin s) : 1 ≤ r k := by
    dsimp only [r]; rw [(hp_monic k).natDegree_pow]; exact Nat.mul_pos (he_pos k) (hp_deg_pos k)
  have hspan (k : Fin s) :
      Ideal.span ({p₀ (es.symm k).1 ^ e₀ (es.symm k).1} : Set K[X]) =
        Ideal.span ({p k ^ e k} : Set K[X]) := by
    obtain ⟨u, hu⟩ := associated_normalize (p₀ (es.symm k).1)
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ e k, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  let ek_iso (k : Fin s) : W (es.symm k).1 ≃ₗ[K] (Fin (r k) → K) :=
    let hdeg : r k = (r k - 1) + 1 := (Nat.sub_add_cancel (hr_pos k)).symm
    (((Submodule.quotEquivOfEq _ _ (hspan k)).restrictScalars K).trans
      (cyclicQuotEquivCompanion ((hp_monic k).pow (e k)) hdeg)).trans
      { toFun := fun v i ↦ v (finCongr hdeg i)
        invFun := fun w j ↦ w (finCongr hdeg.symm j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hek_X (k : Fin s) (w : W (es.symm k).1) :
      ek_iso k ((Polynomial.X : K[X]) • w) =
        (companionMatrix (r k) (p k ^ e k)).mulVecLin (ek_iso k w) := by
    let hdeg : r k = (r k - 1) + 1 := (Nat.sub_add_cancel (hr_pos k)).symm
    let w' : K[X] ⧸ Ideal.span ({p k ^ e k} : Set K[X]) := Submodule.quotEquivOfEq _ _ (hspan k) w
    have hsmul : Submodule.quotEquivOfEq _ _ (hspan k) ((Polynomial.X : K[X]) • w) =
        (Polynomial.X : K[X]) • w' := LinearEquiv.map_smul _ _ _
    ext i
    change cyclicQuotEquivCompanion ((hp_monic k).pow (e k)) hdeg
        (Submodule.quotEquivOfEq _ _ (hspan k) ((Polynomial.X : K[X]) • w)) (finCongr hdeg i) =
      (companionMatrix (r k) (p k ^ e k) *ᵥ fun j ↦
        cyclicQuotEquivCompanion ((hp_monic k).pow (e k)) hdeg w' (finCongr hdeg j)) i
    rw [hsmul, cyclicQuotEquivCompanion_X_smul, mulVecLin_apply, mulVec, dotProduct, mulVec,
      dotProduct, ← (finCongr hdeg.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : finCongr hdeg (finCongr hdeg.symm j) = j := rfl
    have hj_lt : (j.1 + 1 < r k - 1 + 1) ↔ (j.1 + 1 < r k) := by omega
    rw [hj, companionMatrix_apply, companionMatrix_apply]
    congr 1
    change (if j.1 + 1 < r k - 1 + 1 then if i.1 = j.1 + 1 then (1 : K) else 0
        else -(p k ^ e k).coeff i.1) =
      (if j.1 + 1 < r k then if i.1 = j.1 + 1 then (1 : K) else 0
        else -(p k ^ e k).coeff i.1)
    simp only [hj_lt]
  let e₁₂₃ : (Fin n → K) ≃ₗ[K] ∀ k : Fin s, Fin (r k) → K :=
    e₁.trans (e₂a.trans (e₂b.trans (LinearEquiv.piCongrRight ek_iso)))
  have he₁₂₃ (v : Fin n → K) (k : Fin s) :
      e₁₂₃ (φ v) k = (companionMatrix (r k) (p k ^ e k)).mulVecLin (e₁₂₃ v k) := by
    change ek_iso k (e₁ (φ v) (es.symm k).1) =
      (companionMatrix (r k) (p k ^ e k)).mulVecLin (ek_iso k (e₁ v (es.symm k).1))
    rw [he₁, hek_X]
  have hsum : ∑ k : Fin s, r k = n := by
    have hdim := e₁₂₃.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at hdim
    simp_rw [Module.finrank_fin_fun] at hdim
    exact hdim.symm
  let B : ∀ k : Fin s, Matrix (Fin (r k)) (Fin (r k)) K :=
    fun k ↦ companionMatrix (r k) (p k ^ e k)
  let e_idx : (Σ k : Fin s, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let Φ : (Fin n → K) ≃ₗ[K] ∀ k : Fin s, Fin (r k) → K :=
    { toFun := fun v k j ↦ v (e_idx ⟨k, j⟩)
      invFun := fun w a ↦ w (e_idx.symm a).1 (e_idx.symm a).2
      left_inv := fun v ↦ funext fun a ↦ by
        obtain ⟨⟨k, j⟩, rfl⟩ := e_idx.surjective a
        dsimp only; rw [e_idx.symm_apply_apply]
      right_inv := fun w ↦ funext fun k ↦ funext fun j ↦ by
        dsimp only; rw [e_idx.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_mul (u : Fin n → K) (k : Fin s) (j : Fin (r k)) :
      Φ ((sigmaBlockDiag r hsum B).mulVecLin u) k j = (B k).mulVecLin (Φ u k) j := by
    change ((sigmaBlockDiag r hsum B) *ᵥ u) (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) =
      (B k *ᵥ fun j' ↦ u (Fin.cast hsum (finSigmaFinEquiv ⟨k, j'⟩))) j
    rw [mulVec, dotProduct, mulVec, dotProduct, ← e_idx.sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k, j'⟩)) * _ = _
      rw [sigmaBlockDiag_apply_same]; rfl
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨k', j'⟩)) * _ = 0
      rw [sigmaBlockDiag_apply_ne r hsum B hk'.symm, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ k) hmem
  let eV : (Fin n → K) ≃ₗ[K] (Fin n → K) := e₁₂₃.trans Φ.symm
  let S_mat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' eV.toLinearMap
  let S_inv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' eV.symm.toLinearMap
  have hS_mul : S_mat * S_inv = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    simp
  have hS_mul' : S_inv * S_mat = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    simp
  let S : GL (Fin n) K := ⟨S_mat, S_inv, hS_mul, hS_mul'⟩
  refine ⟨⟨s, p, e, hp_monic, hp_irr, he_pos, hsum, S, ?_⟩⟩
  apply LinearMap.toMatrix'.symm.injective
  apply LinearMap.ext
  intro u
  apply Φ.injective
  ext k j
  have hlin : (LinearMap.toMatrix'.symm
      ((S : Matrix (Fin n) (Fin n) K) * A *
        ((S⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))) u =
      eV (φ (eV.symm u)) := by
    have hSval : (S : Matrix (Fin n) (Fin n) K) = S_mat := rfl
    have hSinv : ((S⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = S_inv := rfl
    rw [hSval, hSinv]
    change (S_mat * A * S_inv) *ᵥ u = eV (φ (eV.symm u))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : S_inv *ᵥ u = eV.symm u := by
      change (LinearMap.toMatrix'.symm S_inv) u = eV.symm u
      simp [S_inv]
    have h2 : S_mat *ᵥ (A *ᵥ eV.symm u) = eV (φ (eV.symm u)) := by
      change (LinearMap.toMatrix'.symm S_mat) (φ (eV.symm u)) = eV (φ (eV.symm u))
      simp [S_mat]
    rw [h1, h2]
  rw [hlin]
  change Φ (Φ.symm (e₁₂₃ (φ (e₁₂₃.symm (Φ u))))) k j =
    Φ ((sigmaBlockDiag r hsum B).mulVecLin u) k j
  rw [LinearEquiv.apply_symm_apply, he₁₂₃, LinearEquiv.apply_symm_apply, hΦ_mul]

/-! ### Explicit bidiagonal & Pascal-triangle similarity for `C_{(X + 1)^d}` over `ZMod 2` -/

/-- The `d × d` lower-bidiagonal matrix `B_d` over `ZMod 2` with `1`s on the diagonal and
subdiagonal (`main.tex:227-232`). -/
def bidiagMatrix (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0

theorem bidiagMatrix_apply (d : ℕ) (i j : Fin d) :
    bidiagMatrix d i j = if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0 := by rfl

/-- The `d × d` upper-triangular Pascal-triangle basis-change matrix `M_d` over `ZMod 2` with
`(M_d)_{i, j} = C(j, i) mod 2` (`main.tex:234`). -/
def pascalMatrix (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j ↦ (Nat.choose j.1 i.1 : ZMod 2)

private lemma sum_choose_mul_choose_zmod2 (i k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (Nat.choose j i : ZMod 2) * (Nat.choose k j : ZMod 2)) =
      if i = k then 1 else 0 := by
  have hnat : (∑ j ∈ Finset.range (k + 1), Nat.choose j i * Nat.choose k j) =
      if i ≤ k then Nat.choose k i * 2 ^ (k - i) else 0 := by
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          Nat.choose j i * Nat.choose k j =
          if i ≤ j then Nat.choose k i * Nat.choose (k - i) (j - i) else 0 := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hij : i ≤ j
        · rw [ite_eq_left hij, mul_comm (Nat.choose j i)]
          exact Nat.choose_mul hij
        · rw [ite_eq_right hij, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hij), zero_mul]
      rw [Finset.sum_congr rfl hterm]
      have hsub : (∑ j ∈ Finset.range (k + 1),
          if i ≤ j then Nat.choose k i * Nat.choose (k - i) (j - i) else 0) =
          ∑ r ∈ Finset.range (k - i + 1), Nat.choose k i * Nat.choose (k - i) r := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun j ↦ j - i) (fun r ↦ r + i)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hj; omega)
          (fun r _ ↦ by omega)
          (fun j _ ↦ rfl)
      rw [hsub, ← Finset.mul_sum, Nat.sum_range_choose]
    · rw [ite_eq_right hik]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hcast : (∑ j ∈ Finset.range (k + 1),
      (Nat.choose j i : ZMod 2) * (Nat.choose k j : ZMod 2)) =
      ((∑ j ∈ Finset.range (k + 1), Nat.choose j i * Nat.choose k j : ℕ) : ZMod 2) := by
    push_cast; rfl
  rw [hcast, hnat]
  by_cases hik : i = k
  · subst hik; simp
  · rw [ite_eq_right hik]
    by_cases hle : i ≤ k
    · rw [ite_eq_left hle]
      have hpos : 0 < k - i := by omega
      have h2 : ((2 ^ (k - i) : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact zero_pow (Nat.ne_of_gt hpos)
      rw [Nat.cast_mul, h2, mul_zero]
    · simp [hle]

/-- `M_d * M_d = I` over `ZMod 2` (so `M_d` is an involution in `GL_d(ZMod 2)`). -/
theorem pascalMatrix_mul_self (d : ℕ) : pascalMatrix d * pascalMatrix d = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [pascalMatrix, Matrix.of_apply]
  have hsum : (∑ j : Fin d, (Nat.choose j.1 i.1 : ZMod 2) * (Nat.choose k.1 j.1 : ZMod 2)) =
      ∑ j ∈ Finset.range (k.1 + 1),
        (Nat.choose j i.1 : ZMod 2) * (Nat.choose k.1 j : ZMod 2) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ (Nat.choose j i.1 : ZMod 2) * (Nat.choose k.1 j : ZMod 2))]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    have hgt : k.1 < j := by
      simp only [Finset.mem_range] at hj; omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [hsum, sum_choose_mul_choose_zmod2]
  have hiff : i.1 = k.1 ↔ i = k := ⟨Fin.ext, congrArg Fin.val⟩
  exact if_congr hiff rfl rfl

/-- `pascalMatrix d` as an element of `GL (Fin d) (ZMod 2)`. -/
def pascalGL (d : ℕ) : GL (Fin d) (ZMod 2) :=
  ⟨pascalMatrix d, pascalMatrix d, pascalMatrix_mul_self d, pascalMatrix_mul_self d⟩

theorem pascalGL_inv (d : ℕ) : (pascalGL d)⁻¹ = pascalGL d := by
  apply Units.ext
  rfl

/-- `bidiagMatrix d` is invertible over `ZMod 2` (lower triangular with `1`s on the diagonal). -/
theorem isUnit_bidiagMatrix (d : ℕ) : IsUnit (bidiagMatrix d) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hlow : (bidiagMatrix d).IsLowerTriangular := by
    intro i j hij
    simp only [bidiagMatrix, Matrix.of_apply]
    have hlt : i.1 < j.1 := hij
    have hno : ¬(i.1 = j.1 ∨ i.1 = j.1 + 1) := by omega
    exact ite_eq_right hno
  rw [Matrix.det_of_isLowerTriangular (bidiagMatrix d) hlow]
  have hprod : (∏ i : Fin d, bidiagMatrix d i i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [bidiagMatrix]
  rw [hprod]
  exact isUnit_one

/-- `B_d * M_d = M_d * C_{(X + 1)^d}` over `ZMod 2` (so `C_{(X + 1)^d} = M_d⁻¹ B_d M_d`,
Lemma 2, `main.tex:233-235`). -/
theorem bidiagMatrix_mul_pascalMatrix (d : ℕ) :
    bidiagMatrix d * pascalMatrix d =
      pascalMatrix d * companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) := by
  ext i k
  have hLHS : (bidiagMatrix d * pascalMatrix d) i k = (Nat.choose (k.1 + 1) i.1 : ZMod 2) := by
    rw [Matrix.mul_apply]
    simp only [bidiagMatrix, pascalMatrix, Matrix.of_apply]
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      rw [Finset.sum_eq_single ⟨0, hi⟩]
      · simp
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hno : ¬(0 = j.1 ∨ 0 = j.1 + 1) := by omega
        rw [ite_eq_right hno, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ i' =>
      have hi'_lt : i' < d := Nat.lt_of_succ_lt hi
      have hpair : ({⟨i', hi'_lt⟩, ⟨i' + 1, hi⟩} : Finset (Fin d)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · have hne : (⟨i', hi'_lt⟩ : Fin d) ≠ ⟨i' + 1, hi⟩ := by
          intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
        rw [Finset.sum_pair hne]
        simp only [Nat.choose_succ_succ, Nat.cast_add, or_true, true_or, ↓reduceIte, one_mul,
          add_comm]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne1 : j.1 ≠ i' := fun h ↦ hj.1 (Fin.ext h)
        have hne2 : j.1 ≠ i' + 1 := fun h ↦ hj.2 (Fin.ext h)
        have hno : ¬(i' + 1 = j.1 ∨ i' + 1 = j.1 + 1) := by omega
        rw [ite_eq_right hno, zero_mul]
  rw [hLHS, Matrix.mul_apply]
  simp only [pascalMatrix, companionMatrix, Matrix.of_apply]
  by_cases hk : k.1 + 1 < d
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k.1 + 1, hk⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ k.1 + 1 := fun h ↦ hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceIte]
    have hkd : k.1 + 1 = d := by omega
    rw [hkd]
    have hcoeff (j : Fin d) :
        -((Polynomial.X + 1 : (ZMod 2)[X]) ^ d).coeff j.1 = (Nat.choose d j.1 : ZMod 2) := by
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      rw [hneg, add_comm, Polynomial.coeff_one_add_X_pow]
    simp_rw [hcoeff]
    have hsum : (∑ j : Fin d, (Nat.choose j.1 i.1 : ZMod 2) * (Nat.choose d j.1 : ZMod 2)) +
        (Nat.choose d i.1 : ZMod 2) = 0 := by
      have h1 : (∑ j ∈ Finset.range (d + 1),
          (Nat.choose j i.1 : ZMod 2) * (Nat.choose d j : ZMod 2)) = 0 := by
        rw [sum_choose_mul_choose_zmod2]
        exact ite_eq_right (Nat.ne_of_lt i.2)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at h1
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ (Nat.choose j i.1 : ZMod 2) * (Nat.choose d j : ZMod 2))]
      exact h1
    have hself : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact (hself _ _ hsum).symm

/-- Similarity `C_{(X + 1)^d} = M_d⁻¹ * B_d * M_d` over `ZMod 2`. -/
theorem companion_xp1_eq_conj_bidiag (d : ℕ) :
    companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) =
      (((pascalGL d)⁻¹ : GL (Fin d) (ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2)) *
        bidiagMatrix d * (pascalGL d : Matrix (Fin d) (Fin d) (ZMod 2)) := by
  change companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) =
    pascalMatrix d * bidiagMatrix d * pascalMatrix d
  rw [Matrix.mul_assoc, bidiagMatrix_mul_pascalMatrix, ← Matrix.mul_assoc, pascalMatrix_mul_self,
    Matrix.one_mul]

/-! ### Invertibility and Lemma 9 (`thm:eigenblocks`) -/

/-- Over any field `K`, a block `companionMatrix d f` with `d ≥ 1` and `f.coeff 0 = 0` is singular
(not a unit). -/
theorem coeff_zero_ne_zero_of_isUnit_companion {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {f : K[X]} (hu : IsUnit (companionMatrix d f)) : f.coeff 0 ≠ 0 := by
  intro h0
  have hrow0 : ∀ j : Fin d, companionMatrix d f ⟨0, hd⟩ j = 0 := by
    intro j
    rw [companionMatrix_apply]
    by_cases hlt : j.1 + 1 < d
    · rw [ite_eq_left hlt]
      exact ite_eq_right (Nat.zero_ne_add_one j.1)
    · rw [ite_eq_right hlt]
      simp [h0]
  have hdet0 : (companionMatrix d f).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, hd⟩ hrow0
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero hdet0

/-- Over `ZMod 2`, for any primary RCF of an invertible matrix `M : GL (Fin n) (ZMod 2)`, every
block polynomial `f_i = q_i^{e_i}` has `f_i.coeff 0 = 1` (equivalently `q_i ≠ X`). -/
theorem PrimaryRCF.coeff_zero_eq_one_of_gl {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF (M : Matrix (Fin n) (Fin n) (ZMod 2))) (i : Fin rcf.numBlocks) :
    (rcf.irred i ^ rcf.exp i).coeff 0 = 1 := by
  let r : Fin rcf.numBlocks → ℕ := fun k ↦ (rcf.irred k ^ rcf.exp k).natDegree
  let B : ∀ k : Fin rcf.numBlocks, Matrix (Fin (r k)) (Fin (r k)) (ZMod 2) :=
    fun k ↦ companionMatrix (r k) (rcf.irred k ^ rcf.exp k)
  let D : Matrix (Fin n) (Fin n) (ZMod 2) := sigmaBlockDiag r rcf.sum_deg B
  have hunit_diag : IsUnit D := by
    change IsUnit (sigmaBlockDiag (fun k ↦ (rcf.irred k ^ rcf.exp k).natDegree)
      rcf.sum_deg (fun k ↦ companionMatrix (rcf.irred k ^ rcf.exp k).natDegree
        (rcf.irred k ^ rcf.exp k)))
    rw [← rcf.conj_eq]
    exact (rcf.basisChange.isUnit.mul M.isUnit).mul (rcf.basisChange⁻¹).isUnit
  have hdeg_pos : 1 ≤ (rcf.irred i ^ rcf.exp i).natDegree := by
    rw [(rcf.irred_monic i).natDegree_pow]
    have hp : 1 ≤ (rcf.irred i).natDegree := by
      by_contra h0
      exact (rcf.irred_irreducible i).not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic i) (Nat.eq_zero_of_not_pos h0) ▸
          isUnit_one)
    exact Nat.mul_pos (rcf.exp_pos i) hp
  have hinj : Function.Injective (B i).mulVecLin := by
    intro v w hvw
    let e_idx : (Σ k : Fin rcf.numBlocks, Fin (r k)) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr rcf.sum_deg)
    let lift (u : Fin (r i) → ZMod 2) : Fin n → ZMod 2 :=
      fun a ↦ if h : (e_idx.symm a).1 = i then
        u (Fin.cast (congrArg r h) (e_idx.symm a).2)
      else 0
    have hlift_self (u : Fin (r i) → ZMod 2) (j : Fin (r i)) : lift u (e_idx ⟨i, j⟩) = u j := by
      dsimp only [lift]
      have hp : e_idx.symm (e_idx ⟨i, j⟩) = ⟨i, j⟩ := e_idx.symm_apply_apply ⟨i, j⟩
      generalize e_idx.symm (e_idx ⟨i, j⟩) = p at hp ⊢
      subst hp
      simp
    have hmul_lift (u : Fin (r i) → ZMod 2) : D *ᵥ lift u = lift (B i *ᵥ u) := by
      ext a
      obtain ⟨⟨k, j⟩, rfl⟩ := e_idx.surjective a
      rw [Matrix.mulVec, dotProduct, ← e_idx.sum_comp, Fintype.sum_sigma]
      by_cases hki : k = i
      · subst hki
        rw [Finset.sum_eq_single k]
        · rw [hlift_self, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [hlift_self]
          change sigmaBlockDiag r rcf.sum_deg B (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j'⟩)) * u j' = B k j j' * u j'
          rw [sigmaBlockDiag_apply_same]
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          simp only [lift, Equiv.symm_apply_apply, hk', ↓reduceDIte, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp only [lift, Equiv.symm_apply_apply, hki, ↓reduceDIte]
        refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        by_cases hk'i : k' = i
        · subst hk'i
          change sigmaBlockDiag r rcf.sum_deg B (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j⟩))
              (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k', j'⟩)) * _ = 0
          rw [sigmaBlockDiag_apply_ne r rcf.sum_deg B hki, zero_mul]
        · simp only [hk'i, ↓reduceDIte, mul_zero]
    have htot_inj : Function.Injective D.mulVecLin := by
      obtain ⟨U, hU⟩ := hunit_diag
      intro x y hxy
      have h1 : U.inv *ᵥ (U.val *ᵥ x) = U.inv *ᵥ (U.val *ᵥ y) := by
        simpa [← hU] using congrArg (fun z ↦ U.inv *ᵥ z) hxy
      simpa [Matrix.mulVec_mulVec] using h1
    have hlift_eq : lift v = lift w := htot_inj (by
      change D *ᵥ lift v = D *ᵥ lift w
      rw [hmul_lift, hmul_lift]
      exact congrArg lift hvw)
    ext j
    have hpt := congrFun hlift_eq (e_idx ⟨i, j⟩)
    rwa [hlift_self, hlift_self] at hpt
  have hu_block : IsUnit (B i) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hbij := LinearMap.injective_iff_surjective.mp hinj
    let eqv := LinearEquiv.ofBijective _ ⟨hinj, hbij⟩
    have hmul : B i * LinearMap.toMatrix' eqv.symm.toLinearMap = 1 := by
      have hto : LinearMap.toMatrix' eqv.toLinearMap = B i := by
        ext r' c'
        change (B i *ᵥ Pi.single c' 1) r' = B i r' c'
        simp [Matrix.mulVec_single]
      rw [← hto, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
      simp
    exact isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix' eqv.symm.toLinearMap).det,
      by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hne := coeff_zero_ne_zero_of_isUnit_companion hdeg_pos hu_block
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact (hz2 _).resolve_left hne

/-- Over `ZMod 2`, `dim ker(C_f - I) = 1` when `f = (X + 1)^d` (`d ≥ 1`), and `0` when
`f = q^e` with monic irreducible `q ≠ X + 1`. -/
theorem finrank_ker_companion_sub_one_xp1 (d : ℕ) (hd : 1 ≤ d) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) - 1).mulVecLin) =
      1 := by
  have hconj : companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) - 1 =
      pascalMatrix d * (bidiagMatrix d - 1) * pascalMatrix d := by
    rw [companion_xp1_eq_conj_bidiag]
    change pascalMatrix d * bidiagMatrix d * pascalMatrix d - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pascalMatrix_mul_self]
  let eM : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := (pascalMatrix d).mulVecLin
      invFun := (pascalMatrix d).mulVecLin
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, pascalMatrix_mul_self]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, pascalMatrix_mul_self]
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  have hker_iso :
      LinearMap.ker (companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) - 1).mulVecLin
        ≃ₗ[ZMod 2] LinearMap.ker (bidiagMatrix d - 1).mulVecLin :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨eM v, by
        rw [LinearMap.mem_ker] at hv ⊢
        change (bidiagMatrix d - 1) *ᵥ (pascalMatrix d *ᵥ v) = 0
        have h1 : pascalMatrix d *ᵥ ((bidiagMatrix d - 1) *ᵥ (pascalMatrix d *ᵥ v)) = 0 := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hconj]
          exact hv
        have h2 := congrArg (fun w ↦ pascalMatrix d *ᵥ w) h1
        rw [Matrix.mulVec_mulVec, pascalMatrix_mul_self, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h2
        exact h2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨eM w, by
        rw [LinearMap.mem_ker] at hw ⊢
        change (companionMatrix d ((Polynomial.X + 1 : (ZMod 2)[X]) ^ d) - 1) *ᵥ
            (pascalMatrix d *ᵥ w) = 0
        rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, pascalMatrix_mul_self,
          Matrix.mul_one, ← Matrix.mulVec_mulVec]
        change pascalMatrix d *ᵥ ((bidiagMatrix d - 1).mulVecLin w) = 0
        rw [hw, Matrix.mulVec_zero]⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eM.left_inv v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (eM.right_inv w)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eM _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eM _ _) }
  rw [hker_iso.finrank_eq]
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have hshift (v : Fin d → ZMod 2) (i : Fin d) :
      ((bidiagMatrix d - 1) *ᵥ v) i = if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.sub_apply, bidiagMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : 0 < i.1
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have h1 : i.1 = i.1 - 1 ∨ i.1 = (i.1 - 1) + 1 := Or.inr (by omega)
        have hne : i ≠ ⟨i.1 - 1, by omega⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; dsimp at hval; omega
        simp [h1, hne]
      · intro j _ hj
        by_cases hij : i = j
        · subst hij; simp
        · have hjne : j.1 ≠ i.1 - 1 := fun h ↦ hj (Fin.ext h)
          have hine : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          have hno : ¬(i.1 = j.1 ∨ i.1 = j.1 + 1) := by omega
          simp [hno, hij]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hine : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        have hno : ¬(i.1 = j.1 ∨ i.1 = j.1 + 1) := by omega
        simp [hno, hij]
  have hker_eq : LinearMap.ker (bidiagMatrix d - 1).mulVecLin =
      (ZMod 2) ∙ (Pi.single lastIdx (1 : ZMod 2)) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hv_eq : v = v lastIdx • Pi.single lastIdx (1 : ZMod 2) := by
        ext j
        by_cases hjl : j = lastIdx
        · subst hjl; simp
        · have hjlt : j.1 + 1 < d := by
            have hne : j.1 ≠ d - 1 := fun h ↦ hjl (Fin.ext h)
            omega
          have hi := congrFun hv ⟨j.1 + 1, hjlt⟩
          change ((bidiagMatrix d - 1) *ᵥ v) ⟨j.1 + 1, hjlt⟩ = 0 at hi
          rw [hshift v ⟨j.1 + 1, hjlt⟩, dite_eq_left (Nat.succ_pos _)] at hi
          have hjeq : (⟨j.1 + 1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by simp)
          rw [hjeq] at hi
          rw [hi, Pi.smul_apply, Pi.single_eq_of_ne hjl, smul_zero]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i
      change ((bidiagMatrix d - 1) *ᵥ Pi.single lastIdx (1 : ZMod 2)) i = 0
      rw [hshift]
      split_ifs with hi
      · rw [Pi.single_eq_of_ne]
        intro h
        have hval := congrArg Fin.val h
        dsimp only [lastIdx] at hval
        omega
      · rfl
  have hne : (Pi.single lastIdx (1 : ZMod 2) : Fin d → ZMod 2) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 lastIdx; simp at this
  rw [hker_eq, finrank_span_singleton hne]

/-- Over `ZMod 2`, if `q` is monic irreducible and `q ≠ X + 1`, then `C_{q^e} - I` is invertible
and hence has trivial kernel (`dim = 0`). -/
theorem finrank_ker_companion_sub_one_ne_xp1 {q : (ZMod 2)[X]} (hq : q.Monic)
    (hirr : Irreducible q) (hne : q ≠ Polynomial.X + 1) {e : ℕ} (he : 1 ≤ e) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (companionMatrix (q ^ e).natDegree (q ^ e) - 1).mulVecLin) = 0 := by
  have hirr_xp1 : Irreducible (Polynomial.X + 1 : (ZMod 2)[X]) :=
    Polynomial.irreducible_of_degree_eq_one (by
      simpa using Polynomial.degree_X_add_C (1 : ZMod 2))
  have hdeg_pos : 1 ≤ (q ^ e).natDegree := by
    rw [hq.natDegree_pow]
    have hq1 : 1 ≤ q.natDegree := by
      by_contra h0
      exact hirr.not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero hq (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
    exact Nat.mul_pos he hq1
  have hnot_dvd : ¬(Polynomial.X + 1 : (ZMod 2)[X]) ∣ q ^ e := by
    intro hdvd
    have hprime : Prime (Polynomial.X + 1 : (ZMod 2)[X]) := hirr_xp1.prime
    have hq_dvd : (Polynomial.X + 1 : (ZMod 2)[X]) ∣ q := hprime.dvd_of_dvd_pow hdvd
    obtain ⟨u, hu⟩ := hq_dvd
    rcases hirr.isUnit_or_isUnit hu with h1 | hu_unit
    · exact hirr_xp1.not_isUnit h1
    · have hassoc : Associated (Polynomial.X + 1 : (ZMod 2)[X]) q :=
        ⟨hu_unit.unit, by simpa [mul_comm] using hu.symm⟩
      have hmonic1 : (Polynomial.X + 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_add_C 1
      exact hne (Polynomial.eq_of_monic_of_associated hmonic1 hq hassoc).symm
  have hcop : IsCoprime (Polynomial.X + 1 : (ZMod 2)[X]) (q ^ e) :=
    hirr_xp1.coprime_iff_not_dvd.mpr hnot_dvd
  obtain ⟨a, b, hab⟩ := hcop
  set d := (q ^ e).natDegree
  have hdeg' : d = (d - 1) + 1 := (Nat.sub_add_cancel hdeg_pos).symm
  have hcomp_eval : Polynomial.aeval (companionMatrix d (q ^ e)) (q ^ e) = 0 := by
    have h := aeval_companionMatrix_self (d := d - 1) (hq.pow e) hdeg'
    let φe : Matrix (Fin ((d - 1) + 1)) (Fin ((d - 1) + 1)) (ZMod 2) ≃ₐ[ZMod 2]
        Matrix (Fin d) (Fin d) (ZMod 2) :=
      Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (finCongr hdeg'.symm)
    have hmat_eq : companionMatrix d (q ^ e) = φe (companionMatrix ((d - 1) + 1) (q ^ e)) := by
      ext i j
      simp only [φe, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        finCongr_symm, companionMatrix_apply]
      have hlt : (j.1 + 1 < d) ↔ (j.1 + 1 < d - 1 + 1) := by omega
      exact if_congr hlt rfl rfl
    rw [hmat_eq]
    change Polynomial.aeval (φe.toAlgHom (companionMatrix ((d - 1) + 1) (q ^ e))) (q ^ e) = 0
    rw [Polynomial.aeval_algHom_apply, h, map_zero]
  have hbez := congrArg (Polynomial.aeval (companionMatrix d (q ^ e))) hab
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X, hcomp_eval, mul_zero, add_zero] at hbez
  have hsub_eq : companionMatrix d (q ^ e) - 1 = companionMatrix d (q ^ e) + 1 := by
    have hneg : ∀ x y : ZMod 2, x - y = x + y := by decide
    ext i j; exact hneg _ _
  have hker_bot : LinearMap.ker (companionMatrix d (q ^ e) - 1).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv' : (companionMatrix d (q ^ e) + 1) *ᵥ v = 0 := by rwa [← hsub_eq]
    calc v = (1 : Matrix (Fin d) (Fin d) (ZMod 2)) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (Polynomial.aeval (companionMatrix d (q ^ e)) a *
            (companionMatrix d (q ^ e) + 1)) *ᵥ v := by rw [hbez]
      _ = Polynomial.aeval (companionMatrix d (q ^ e)) a *ᵥ
            ((companionMatrix d (q ^ e) + 1) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv', Matrix.mulVec_zero]
  rw [hker_bot, finrank_bot]

/-- **Lemma 9 (`thm:eigenblocks`)**: Given an invertible binary parity matrix
`M : GL (Fin n) (ZMod 2)` and any primary rational canonical form decomposition `rcf` of `M`,
the number `c` of blocks with elementary divisor `(X + 1)^d` equals
`λ = Module.finrank (ZMod 2) (LinearMap.ker ((M : Matrix _ _ (ZMod 2)) - 1).mulVecLin)`,
the number of linearly independent eigenvectors of `M` over `ZMod 2`. -/
theorem eigenblocks_eq_finrank_ker {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF (M : Matrix (Fin n) (Fin n) (ZMod 2))) :
    (Finset.univ.filter fun i : Fin rcf.numBlocks ↦ rcf.irred i = Polynomial.X + 1).card =
      Module.finrank (ZMod 2)
        (LinearMap.ker ((M : Matrix (Fin n) (Fin n) (ZMod 2)) - 1).mulVecLin) := by
  let r : Fin rcf.numBlocks → ℕ := fun i ↦ (rcf.irred i ^ rcf.exp i).natDegree
  let B : ∀ i : Fin rcf.numBlocks, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2) :=
    fun i ↦ companionMatrix (r i) (rcf.irred i ^ rcf.exp i)
  let D := sigmaBlockDiag r rcf.sum_deg B
  have hconj : rcf.basisChange.val * (M.val - 1) * rcf.basisChange.inv = D - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have hrcf : rcf.basisChange.val * M.val * rcf.basisChange.inv = D := rcf.conj_eq
    rw [hrcf, rcf.basisChange.val_inv]
  have hker_sim : Module.finrank (ZMod 2)
      (LinearMap.ker ((M : Matrix (Fin n) (Fin n) (ZMod 2)) - 1).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker (D - 1).mulVecLin) := by
    let eS : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := rcf.basisChange.val.mulVecLin
        invFun := rcf.basisChange.inv.mulVecLin
        left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
        right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
    let iso : LinearMap.ker (M.val - 1).mulVecLin ≃ₗ[ZMod 2]
        LinearMap.ker (D - 1).mulVecLin :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨eS v, by
          rw [LinearMap.mem_ker] at hv ⊢
          change (D - 1) *ᵥ (rcf.basisChange.val *ᵥ v) = 0
          rw [← hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            rcf.basisChange.inv_val, Matrix.mul_one, ← Matrix.mulVec_mulVec]
          change rcf.basisChange.val *ᵥ ((M.val - 1).mulVecLin v) = 0
          rw [hv, Matrix.mulVec_zero]⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨eS.symm w, by
          rw [LinearMap.mem_ker] at hw ⊢
          have h1 : (D - 1) *ᵥ w = 0 := hw
          rw [← hconj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
          have h2 := congrArg (fun u ↦ rcf.basisChange.inv *ᵥ u) h1
          rw [Matrix.mulVec_mulVec, rcf.basisChange.inv_val, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h2
          exact h2⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eS.left_inv v)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (eS.right_inv w)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eS _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eS _ _) }
    exact iso.finrank_eq
  rw [hker_sim]
  -- Split `ker (D - 1)` across the `rcf.numBlocks` diagonal blocks.
  let e_idx : (Σ k : Fin rcf.numBlocks, Fin (r k)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr rcf.sum_deg)
  let Φ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] ∀ k : Fin rcf.numBlocks, Fin (r k) → ZMod 2 :=
    { toFun := fun v k j ↦ v (e_idx ⟨k, j⟩)
      invFun := fun w a ↦ w (e_idx.symm a).1 (e_idx.symm a).2
      left_inv := fun v ↦ funext fun a ↦ by
        obtain ⟨⟨k, j⟩, rfl⟩ := e_idx.surjective a; dsimp only; rw [e_idx.symm_apply_apply]
      right_inv := fun w ↦ funext fun k ↦ funext fun j ↦ by
        dsimp only; rw [e_idx.symm_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_block (v : Fin n → ZMod 2) (k : Fin rcf.numBlocks) (j : Fin (r k)) :
      Φ ((D - 1) *ᵥ v) k j = ((B k - 1) *ᵥ (Φ v k)) j := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    change (D *ᵥ v) (e_idx ⟨k, j⟩) - v (e_idx ⟨k, j⟩) = (B k *ᵥ Φ v k) j - Φ v k j
    congr 1
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← e_idx.sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change sigmaBlockDiag r rcf.sum_deg B (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j'⟩)) * _ = _
      rw [sigmaBlockDiag_apply_same]; rfl
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      change sigmaBlockDiag r rcf.sum_deg B (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k, j⟩))
          (Fin.cast rcf.sum_deg (finSigmaFinEquiv ⟨k', j'⟩)) * _ = 0
      rw [sigmaBlockDiag_apply_ne r rcf.sum_deg B hk'.symm, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  let kerIso : LinearMap.ker (D - 1).mulVecLin ≃ₗ[ZMod 2]
      ∀ k : Fin rcf.numBlocks, LinearMap.ker (B k - 1).mulVecLin :=
    { toFun := fun ⟨v, hv⟩ k ↦ ⟨Φ v k, by
        rw [LinearMap.mem_ker] at hv ⊢
        ext j
        change ((B k - 1) *ᵥ Φ v k) j = 0
        rw [← hΦ_block v k j]
        change Φ ((D - 1).mulVecLin v) k j = 0
        rw [hv, map_zero]; rfl⟩
      invFun := fun w ↦ ⟨Φ.symm (fun k ↦ (w k).1), by
        rw [LinearMap.mem_ker]
        apply Φ.injective
        ext k j
        rw [map_zero]
        change Φ ((D - 1) *ᵥ Φ.symm (fun k ↦ (w k).1)) k j = 0
        rw [hΦ_block, LinearEquiv.apply_symm_apply]
        have hk := (w k).2
        rw [LinearMap.mem_ker] at hk
        exact congrFun hk j⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Φ.left_inv v)
      right_inv := fun w ↦ funext fun k ↦ Subtype.ext (congrFun (Φ.right_inv (fun k ↦ (w k).1)) k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [kerIso.finrank_eq, Module.finrank_pi_fintype, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hq : rcf.irred k = Polynomial.X + 1
  · rw [ite_eq_left hq]
    have hdeg_eq : r k = rcf.exp k := by
      dsimp only [r]
      have hmon : (Polynomial.X + 1 : (ZMod 2)[X]).Monic := Polynomial.monic_X_add_C 1
      rw [hq, hmon.natDegree_pow]
      simp
    have hB : Module.finrank (ZMod 2) (LinearMap.ker (B k - 1).mulVecLin) =
        Module.finrank (ZMod 2)
          (LinearMap.ker (companionMatrix (rcf.exp k)
            ((Polynomial.X + 1 : (ZMod 2)[X]) ^ rcf.exp k) - 1).mulVecLin) := by
      change (fun m (f : (ZMod 2)[X]) ↦
        Module.finrank (ZMod 2) (LinearMap.ker (companionMatrix m f - 1).mulVecLin))
        (r k) (rcf.irred k ^ rcf.exp k) = _
      rw [hdeg_eq, hq]
    rw [hB, finrank_ker_companion_sub_one_xp1 (rcf.exp k) (rcf.exp_pos k)]
  · rw [ite_eq_right hq]
    exact (finrank_ker_companion_sub_one_ne_xp1 (rcf.irred_monic k) (rcf.irred_irreducible k)
      hq (rcf.exp_pos k)).symm

/-- Combinatorial block-counting inequality for Theorem 8 (`thm:depthoptimalapprox`,
`main.tex:577-582`): letting `c` be the number of `(X + 1)^d` blocks and `c'` the number of
`1 × 1` blocks (`C_{X + 1} = I_1`), we have `c' ≤ c` and `n - c' ≤ 2 * (n - c)`. -/
theorem sub_oneBlocks_le_two_mul_sub_xp1Blocks {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (rcf : PrimaryRCF (M : Matrix (Fin n) (Fin n) (ZMod 2))) :
    let c := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦ rcf.irred i = Polynomial.X + 1).card
    let c' := (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
      (rcf.irred i ^ rcf.exp i).natDegree = 1).card
    c' ≤ c ∧ n - c' ≤ 2 * (n - c) := by
  intro c c'
  have hdeg_pos (i : Fin rcf.numBlocks) : 1 ≤ (rcf.irred i ^ rcf.exp i).natDegree := by
    rw [(rcf.irred_monic i).natDegree_pow]
    have hq1 : 1 ≤ (rcf.irred i).natDegree := by
      by_contra h0
      exact (rcf.irred_irreducible i).not_isUnit
        (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic i)
          (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
    exact Nat.mul_pos (rcf.exp_pos i) hq1
  -- Every degree-1 block of an invertible matrix over `ZMod 2` has `q_i = X + 1` and `e_i = 1`.
  have hone_sub : (Finset.univ.filter fun i : Fin rcf.numBlocks ↦
        (rcf.irred i ^ rcf.exp i).natDegree = 1) ⊆
      (Finset.univ.filter fun i : Fin rcf.numBlocks ↦ rcf.irred i = Polynomial.X + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [(rcf.irred_monic i).natDegree_pow] at hi
    have he1 : rcf.exp i = 1 := by
      have hpos := rcf.exp_pos i
      have hqpos : 1 ≤ (rcf.irred i).natDegree := by
        by_contra h0
        exact (rcf.irred_irreducible i).not_isUnit
          (Polynomial.eq_one_of_monic_natDegree_zero (rcf.irred_monic i)
            (Nat.eq_zero_of_not_pos h0) ▸ isUnit_one)
      nlinarith
    have hqdeg : (rcf.irred i).natDegree = 1 := by nlinarith
    have hc0 : (rcf.irred i).coeff 0 = 1 := by
      have h := rcf.coeff_zero_eq_one_of_gl M i
      rwa [he1, pow_one] at h
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [hc0]
    · by_cases hm1 : m = 1
      · subst hm1
        have hlc := (rcf.irred_monic i).leadingCoeff
        rw [Polynomial.leadingCoeff, hqdeg] at hlc
        rw [hlc, Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one]
        simp
      · have hgt : 1 < m := by omega
        have hdeg1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := by
          simp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg1]; exact hgt)]
  have hc'_le_c : c' ≤ c := Finset.card_le_card hone_sub
  refine ⟨hc'_le_c, ?_⟩
  let S₁ := Finset.univ.filter fun i : Fin rcf.numBlocks ↦
    (rcf.irred i ^ rcf.exp i).natDegree = 1
  let Sxp1 := Finset.univ.filter fun i : Fin rcf.numBlocks ↦ rcf.irred i = Polynomial.X + 1
  have hsum_ge : ∑ i ∈ Sxp1, (rcf.irred i ^ rcf.exp i).natDegree ≤ n := by
    calc ∑ i ∈ Sxp1, (rcf.irred i ^ rcf.exp i).natDegree
        ≤ ∑ i : Fin rcf.numBlocks, (rcf.irred i ^ rcf.exp i).natDegree :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = n := rcf.sum_deg
  have hsplit : ∑ i ∈ Sxp1, (rcf.irred i ^ rcf.exp i).natDegree =
      (∑ i ∈ S₁, (rcf.irred i ^ rcf.exp i).natDegree) +
      (∑ i ∈ Sxp1 \ S₁, (rcf.irred i ^ rcf.exp i).natDegree) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hone_sub]
  have hS1 : ∑ i ∈ S₁, (rcf.irred i ^ rcf.exp i).natDegree = c' := by
    calc ∑ i ∈ S₁, (rcf.irred i ^ rcf.exp i).natDegree
        = ∑ _i ∈ S₁, 1 := Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = S₁.card := by simp
      _ = c' := rfl
  have hS2 : 2 * (c - c') ≤ ∑ i ∈ Sxp1 \ S₁, (rcf.irred i ^ rcf.exp i).natDegree := by
    have hcard : (Sxp1 \ S₁).card = c - c' := Finset.card_sdiff_of_subset hone_sub
    calc 2 * (c - c')
        = ∑ _i ∈ Sxp1 \ S₁, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ i ∈ Sxp1 \ S₁, (rcf.irred i ^ rcf.exp i).natDegree := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hnot1 : (rcf.irred i ^ rcf.exp i).natDegree ≠ 1 := by
            intro h1
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hpos := hdeg_pos i
          omega
  omega

end Papers.arxiv_2512_24982
