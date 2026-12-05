module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01189.Basic
public import Papers.arxiv_2505_01189.CyclotomicIdeals
public import Papers.arxiv_2505_01189.MainTheorem

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Iterated Kronecker Products $F_2^{\otimes k}$ and Corollary 2

Formalization of Corollary 2 and the Walsh / Sylvester Hadamard remarks from
Weiqi Zhou, *Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$
and $\mathbb Z_2^k \times \mathbb Z_q$* (`arXiv:2505.01189`).

## Main declarations

- `iteratedHadamardTwo`: the $k$-fold Kronecker power $F_2^{\otimes k}$ over any ring `R`,
  indexed by `Fin (2 ^ k)`.
- `iteratedHadamardTwo_submatrix_walshIndexEquiv`: equivalence between `iteratedHadamardTwo R k`
  and the Fourier matrix `prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ (-1 : R))` on
  $\mathbb Z_2^k$.
- `walshPermTwo`, `walshPermThree`: explicit column permutations on `Fin 4` and `Fin 8` making
  every principal minor of $F_2^{\otimes 2}$ and $F_2^{\otimes 3}$ a signed power of $2$ (with
  exact count `8` valid permutations for $k = 2$).
- `isPrincipallyNonsingular_iteratedFourierTwo_one_kronecker`,
  `isPrincipallyNonsingularUponPerm_iteratedFourierTwo_kronecker`,
  `isPrincipallyNonsingularUponPerm_boolProdFourier_kronecker` (Corollary 2 / `\label{Cor2Q}`):
  for any odd prime `q` and $k \in \{1, 2, 3\}$, $F_2^{\otimes k} \otimes F_q$ (and the Fourier
  matrix on $\mathbb Z_2^k \times \mathbb Z_q$) is principally non-singular upon permutation,
  with the identity permutation sufficing for $k = 1$.

## Source correspondence

Corresponds to `fpq.tex`, Section 2, Corollary 2,
the Walsh system remark (line 175), and the Appendix verification for $k = 2, 3$.

## Formalization Notes

None.
-/

@[expose] public section

open Ideal
open scoped Matrix Kronecker

namespace Papers.arxiv_2505_01189

/-! ### Iterated Kronecker powers $F_2^{\otimes k}$ and Walsh indexing -/

section IteratedHadamard

/-- Canonical equivalence `(Fin 2 × Fin (2 ^ k)) ≃ Fin (2 ^ (k + 1))`. -/
def finTwoMulPowEquiv (k : ℕ) : (Fin 2 × Fin (2 ^ k)) ≃ Fin (2 ^ (k + 1)) :=
  (finProdFinEquiv (m := 2) (n := 2 ^ k)).trans
    (finCongr (by rw [pow_succ, mul_comm]))

/-- The $k$-fold Kronecker power $F_2^{\otimes k}$ over a ring `R`, where
$F_2 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def iteratedHadamardTwo (R : Type*) [Ring R] : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0 => 1
  | k + 1 =>
    ((fourierMatrix 2 (-1 : R)) ⊗ₖ iteratedHadamardTwo R k).submatrix
      (finTwoMulPowEquiv k).symm (finTwoMulPowEquiv k).symm

/-- Base case `k = 0`: `iteratedHadamardTwo R 0 = 1`. -/
@[simp]
theorem iteratedHadamardTwo_zero (R : Type*) [Ring R] :
    iteratedHadamardTwo R 0 = 1 :=
  rfl

/-- Inductive step for `iteratedHadamardTwo`. -/
theorem iteratedHadamardTwo_succ (R : Type*) [Ring R] (k : ℕ) :
    iteratedHadamardTwo R (k + 1) =
      ((fourierMatrix 2 (-1 : R)) ⊗ₖ iteratedHadamardTwo R k).submatrix
        (finTwoMulPowEquiv k).symm (finTwoMulPowEquiv k).symm :=
  rfl

/-- Ring homomorphisms commute with `iteratedHadamardTwo`. -/
theorem iteratedHadamardTwo_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) :
    (iteratedHadamardTwo R k).map f = iteratedHadamardTwo S k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    ext i j
    simp only [iteratedHadamardTwo_succ, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, map_mul]
    rw [← Matrix.map_apply (f := f) (M := iteratedHadamardTwo R k), ih]
    congr 1
    simp [fourierMatrix_apply]

/-- For `k = 1`, `iteratedHadamardTwo R 1` reindexed by `pow_one 2` equals
`fourierMatrix 2 (-1)`. -/
theorem iteratedHadamardTwo_one (R : Type*) [Ring R] :
    (iteratedHadamardTwo R 1).submatrix (finCongr (pow_one 2)) (finCongr (pow_one 2)) =
      fourierMatrix 2 (-1 : R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iteratedHadamardTwo_succ, finTwoMulPowEquiv, finProdFinEquiv, fourierMatrix_apply,
      Fin.divNat, Fin.modNat]

/-- Over `ℂ`, `iteratedHadamardTwo ℂ 1` reindexed by `pow_one 2` equals `complexFourierMatrix 2`. -/
theorem iteratedHadamardTwo_complex_one :
    (iteratedHadamardTwo ℂ 1).submatrix (finCongr (pow_one 2)) (finCongr (pow_one 2)) =
      complexFourierMatrix 2 := by
  have hζ : stdRootOfUnity 2 = -1 := by
    rw [stdRootOfUnity_def]
    convert Complex.exp_pi_mul_I using 2
    ring
  rw [iteratedHadamardTwo_one, complexFourierMatrix_def, hζ]

/-- Binary-tuple equivalence `(Fin k → Fin 2) ≃ Fin (2 ^ k)` identifying $\mathbb Z_2^k$ with
the index set of $F_2^{\otimes k}$. -/
def walshIndexEquiv : (k : ℕ) → (Fin k → Fin 2) ≃ Fin (2 ^ k)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ _ ↦ 0
      left_inv := fun u ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ Fin.ext (by omega) }
  | k + 1 =>
    (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (walshIndexEquiv k)).trans (finTwoMulPowEquiv k))

/-- `iteratedHadamardTwo R k` reindexed along `walshIndexEquiv k` equals the product Fourier
matrix `prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ (-1 : R))` on $\mathbb Z_2^k$. -/
theorem iteratedHadamardTwo_submatrix_walshIndexEquiv
    (R : Type*) [CommRing R] (k : ℕ) :
    (iteratedHadamardTwo R k).submatrix (walshIndexEquiv k) (walshIndexEquiv k) =
      prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ (-1 : R)) := by
  induction k with
  | zero =>
    ext u v
    have hu : u = v := funext fun i ↦ Fin.elim0 i
    rw [hu]
    simp [walshIndexEquiv, prodFourierMatrix_apply]
  | succ k ih =>
    ext u v
    have hprod :
        prodFourierMatrix (fun _ : Fin (k + 1) ↦ 2) (fun _ ↦ (-1 : R)) u v =
          (-1 : R) ^ ((u 0).1 * (v 0).1) *
            prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ (-1 : R))
              (Fin.tail u) (Fin.tail v) := by
      simp only [prodFourierMatrix_apply, Fin.prod_univ_succ, Fin.tail]
    rw [hprod, ← ih]
    simp [iteratedHadamardTwo_succ, walshIndexEquiv, finTwoMulPowEquiv, fourierMatrix_apply]

end IteratedHadamard

/-! ### Fraction-free integer determinant and principal-minor verification for $k = 1, 2, 3$ -/

section DecidableVerification

/-- Fraction-free integer Gaussian elimination returning `(scale, scaledDet)` such that
`scale ≠ 0` and `scale * M.det = scaledDet`. Uses only integer addition, subtraction, and
multiplication so kernel reduction (`decide`) executes instantaneously. -/
def intDetWithScale : {r : ℕ} → Matrix (Fin r) (Fin r) ℤ → ℤ × ℤ
  | 0, _ => (1, 1)
  | r + 1, M =>
    match (List.finRange (r + 1)).find? (fun i ↦ decide (M i 0 ≠ 0)) with
    | none => (1, 0)
    | some i =>
      let swap0i : Fin (r + 1) → Fin (r + 1) :=
        fun a ↦ if a = 0 then i else if a = i then 0 else a
      let M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := Matrix.of fun a b ↦ M (swap0i a) b
      let p := M₁ 0 0
      let S : Matrix (Fin r) (Fin r) ℤ :=
        Matrix.of fun a b ↦ p * M₁ a.succ b.succ - M₁ a.succ 0 * M₁ 0 b.succ
      let sd := intDetWithScale S
      let sgn : ℤ := if i = 0 then 1 else -1
      match r with
      | 0 => (sd.1, sgn * p * sd.2)
      | r' + 1 => (sd.1 * p ^ r', sgn * sd.2)

private lemma intDetWithScale_spec :
    ∀ {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ),
      (intDetWithScale M).1 ≠ 0 ∧ (intDetWithScale M).1 * M.det = (intDetWithScale M).2
  | 0, M => by
    simp [intDetWithScale, Matrix.det_isEmpty]
  | r + 1, M => by
    unfold intDetWithScale
    cases hfind : (List.finRange (r + 1)).find? (fun i ↦ decide (M i 0 ≠ 0)) with
    | none =>
      refine ⟨one_ne_zero, ?_⟩
      rw [one_mul]
      apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro i
      have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simpa using hnone
    | some i =>
      dsimp only
      have hi_dec := List.find?_some hfind
      have hi_ne : M i 0 ≠ 0 := by simpa using hi_dec
      let M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
        Matrix.of fun a b ↦ M (if a = 0 then i else if a = i then 0 else a) b
      have hM₁_sub : M₁ = M.submatrix (Equiv.swap 0 i) id := by
        ext a b
        simp [M₁, Equiv.swap_apply_def]
      have hp_eq : M₁ 0 0 = M i 0 := by simp [M₁]
      have hp_ne : M₁ 0 0 ≠ 0 := hp_eq ▸ hi_ne
      have hM₁_det : M₁.det = (if i = 0 then (1 : ℤ) else -1) * M.det := by
        rw [hM₁_sub, Matrix.det_permute (Equiv.swap 0 i) M]
        by_cases hi0 : i = 0
        · subst hi0
          simp
        · simp [hi0, Equiv.Perm.sign_swap (Ne.symm hi0)]
      let p := M₁ 0 0
      let S : Matrix (Fin r) (Fin r) ℤ :=
        Matrix.of fun a b ↦ p * M₁ a.succ b.succ - M₁ a.succ 0 * M₁ 0 b.succ
      let M₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
        Matrix.of fun a b ↦ if a = 0 then M₁ 0 b else p * M₁ a b - M₁ a 0 * M₁ 0 b
      have hM₂_det : M₂.det = p ^ r * M₁.det := by
        let step : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun k ↦
          Matrix.of fun a b ↦
            if 0 < a.1 ∧ a.1 ≤ k then p * M₁ a b - M₁ a 0 * M₁ 0 b else M₁ a b
        have hstep_zero : step 0 = M₁ := by
          ext a b
          dsimp only [step, Matrix.of_apply]
          have h0 : ¬ (0 < a.1 ∧ a.1 ≤ 0) := by omega
          simp only [h0, ite_false]
        have hstep_r : step r = M₂ := by
          ext a b
          dsimp only [step, M₂, Matrix.of_apply]
          have hlt : a.1 ≤ r := Nat.lt_succ_iff.mp a.2
          split_ifs with h1 h2 h3
          · subst h2
            simp at h1
          · rfl
          · subst h3
            rfl
          · exfalso
            exact h1 ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne h3), hlt⟩
        have hstep_ind : ∀ k ≤ r, (step k).det = p ^ k * M₁.det := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [hstep_zero, pow_zero, one_mul]
          | succ k ih =>
            intro hk
            let rowIdx : Fin (r + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
            have hrow_ne : rowIdx ≠ 0 := Fin.ext_iff.not.mpr (Nat.succ_ne_zero k)
            let step' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
              (step k).updateRow rowIdx (p • (step k) rowIdx)
            have hstep'_det : step'.det = p * (step k).det := by
              rw [Matrix.det_updateRow_smul]
              simp
            have hupd : step (k + 1) =
                step'.updateRow rowIdx (step' rowIdx + (-M₁ rowIdx 0) • step' 0) := by
              ext a b
              simp only [step', step, Matrix.of_apply, Matrix.updateRow_apply, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
              by_cases ha_eq : a = rowIdx
              · subst ha_eq
                have h1a : 0 < rowIdx.1 := Nat.succ_pos k
                have h1b : rowIdx.1 ≤ k + 1 := le_rfl
                have h2 : ¬ rowIdx.1 ≤ k := by dsimp [rowIdx]; omega
                have h0_ne : (0 : Fin (r + 1)) ≠ rowIdx := hrow_ne.symm
                have h0_not : ¬ 0 < (0 : Fin (r + 1)).1 := by simp
                simp only [h1a, h1b, h2, h0_ne, h0_not, false_and, true_and, and_true, ite_true,
                  ite_false]
                ring
              · have ha_val : a.1 ≠ k + 1 := Fin.val_ne_of_ne ha_eq
                have hiff : (0 < a.1 ∧ a.1 ≤ k + 1) ↔ (0 < a.1 ∧ a.1 ≤ k) := by omega
                simp only [ha_eq, ite_false, hiff]
            rw [hupd, Matrix.det_updateRow_add_smul_self step' hrow_ne, hstep'_det,
              ih (Nat.le_of_succ_le hk), pow_succ', mul_assoc]
        rw [← hstep_r]
        exact hstep_ind r le_rfl
      have hM₂_laplace : M₂.det = p * S.det := by
        rw [Matrix.det_succ_column_zero M₂, Fin.sum_univ_succ]
        have hzero_tail :
            (∑ x : Fin r, (-1 : ℤ) ^ (x.succ : ℕ) * M₂ x.succ 0 *
              (M₂.submatrix x.succ.succAbove Fin.succ).det) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hx0 : M₂ x.succ 0 = 0 := by
            simp only [M₂, Matrix.of_apply, Fin.succ_ne_zero, ite_false]
            ring
          simp [hx0]
        rw [hzero_tail, add_zero]
        have h00 : M₂ 0 0 = p := by simp [M₂, p]
        have hsub0 : M₂.submatrix (0 : Fin (r + 1)).succAbove Fin.succ = S := by
          ext a b
          simp [M₂, S, Fin.succAbove_zero]
        rw [h00, hsub0]
        simp
      obtain ⟨hs_ne, hs_eq⟩ := intDetWithScale_spec S
      have hsign_sq :
          (if i = 0 then (1 : ℤ) else -1) * ((if i = 0 then (1 : ℤ) else -1) * M.det) =
            M.det := by
        split_ifs <;> ring
      cases r with
      | zero =>
        dsimp only
        refine ⟨hs_ne, ?_⟩
        have hM₁_zero : M₁.det = p := by
          have h := hM₂_det
          rw [pow_zero, one_mul, hM₂_laplace, Matrix.det_isEmpty, mul_one] at h
          exact h.symm
        calc
          (intDetWithScale S).1 * M.det
            = (intDetWithScale S).1 * ((if i = 0 then (1 : ℤ) else -1) *
                ((if i = 0 then (1 : ℤ) else -1) * M.det)) := by rw [hsign_sq]
          _ = (if i = 0 then (1 : ℤ) else -1) * ((intDetWithScale S).1 * M₁.det) := by
              rw [hM₁_det]; ring
          _ = (if i = 0 then (1 : ℤ) else -1) * ((intDetWithScale S).1 * p) := by rw [hM₁_zero]
          _ = (if i = 0 then (1 : ℤ) else -1) * p * ((intDetWithScale S).1 * S.det) := by
              rw [Matrix.det_isEmpty, mul_one]; ring
          _ = (if i = 0 then (1 : ℤ) else -1) * p * (intDetWithScale S).2 := by rw [hs_eq]
      | succ r' =>
        dsimp only
        refine ⟨mul_ne_zero hs_ne (pow_ne_zero r' hp_ne), ?_⟩
        have hcancel : p * (p ^ r' * M₁.det) = p * S.det := by
          calc
            p * (p ^ r' * M₁.det) = p ^ (r' + 1) * M₁.det := by rw [pow_succ', mul_assoc]
            _ = M₂.det := hM₂_det.symm
            _ = p * S.det := hM₂_laplace
        have hpow_eq : p ^ r' * M₁.det = S.det := mul_left_cancel₀ hp_ne hcancel
        calc
          (intDetWithScale S).1 * p ^ r' * M.det
            = (intDetWithScale S).1 * p ^ r' *
                ((if i = 0 then (1 : ℤ) else -1) *
                  ((if i = 0 then (1 : ℤ) else -1) * M.det)) := by rw [hsign_sq]
          _ = (if i = 0 then (1 : ℤ) else -1) *
                ((intDetWithScale S).1 * (p ^ r' * M₁.det)) := by rw [hM₁_det]; ring
          _ = (if i = 0 then (1 : ℤ) else -1) * ((intDetWithScale S).1 * S.det) := by
              rw [hpow_eq]
          _ = (if i = 0 then (1 : ℤ) else -1) * (intDetWithScale S).2 := by rw [hs_eq]

/-- Boolean check that `(scale, scaledDet)` represents a signed power of `2` (`e < 15`). -/
def isPowTwoPair (p : ℤ × ℤ) : Bool :=
  p.1 != 0 && (List.range 15).any (fun e ↦ p.2.natAbs == p.1.natAbs * 2 ^ e)

/-- Boolean test checking whether the principal submatrix indexed by `L : List (Fin n)` of
`A.submatrix id σ` has determinant in `{± 2 ^ e | e < 15}`. -/
def isValidSubmatrixList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) : Bool :=
  let sub : Matrix (Fin L.length) (Fin L.length) ℤ :=
    Matrix.of fun a b ↦ A (L.get a) (σ (L.get b))
  isPowTwoPair (intDetWithScale sub)

private lemma natAbs_eq_two_pow_of_isValidSubmatrixList {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n))
    (hvalid : isValidSubmatrixList A σ ((List.finRange n).filter (· ∈ I)) = true) :
    ∃ e : ℕ, (principalMinor (A.submatrix id σ) I).natAbs = 2 ^ e := by
  classical
  let L : List (Fin n) := (List.finRange n).filter (· ∈ I)
  have hL_nodup : L.Nodup := (List.nodup_finRange n).filter _
  have hL_mem : ∀ x : Fin n, x ∈ L ↔ x ∈ I := by
    intro x
    simp [L]
  let fIdx : Fin L.length → I :=
    fun a ↦ ⟨L[a.1], (hL_mem L[a.1]).mp (List.getElem_mem a.2)⟩
  have hfIdx_bij : Function.Bijective fIdx := by
    refine ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩
    · have hval : L[a.1] = L[b.1] := Subtype.ext_iff.mp h
      exact Fin.ext (hL_nodup.getElem_inj_iff.mp hval)
    · obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hL_mem x.1).mpr x.2)
      exact ⟨⟨k, hk⟩, Subtype.ext hkx⟩
  let eIdx : Fin L.length ≃ I := Equiv.ofBijective fIdx hfIdx_bij
  let subℤ : Matrix (Fin L.length) (Fin L.length) ℤ :=
    Matrix.of fun a b ↦ (A.submatrix id σ) (L.get a) (L.get b)
  have hvalid' : isPowTwoPair (intDetWithScale subℤ) = true := hvalid
  simp only [isPowTwoPair, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    List.any_eq_true, List.mem_range] at hvalid'
  obtain ⟨hs_ne, ⟨e, _, he⟩⟩ := hvalid'
  obtain ⟨_, hs_eq⟩ := intDetWithScale_spec subℤ
  have habs_mul : (intDetWithScale subℤ).1.natAbs * subℤ.det.natAbs =
      (intDetWithScale subℤ).1.natAbs * 2 ^ e := by
    rw [← Int.natAbs_mul, hs_eq, he]
  have hs_abs_ne : (intDetWithScale subℤ).1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs_ne
  refine ⟨e, ?_⟩
  have hreindex : subℤ = (principalSubmatrix (A.submatrix id σ) I).reindex eIdx.symm eIdx.symm := by
    ext a b
    simp [subℤ, principalSubmatrix_apply, eIdx, fIdx]
  have hminor_eq : principalMinor (A.submatrix id σ) I = subℤ.det := by
    rw [principalMinor_def, hreindex, Matrix.det_reindex_self]
  rw [hminor_eq]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs_abs_ne) habs_mul

/-- Explicit valid column permutation `(0, 1, 3, 2)` on `Fin (2 ^ 2)` for $F_2^{\otimes 2}$. -/
def walshPermTwo : Equiv.Perm (Fin (2 ^ 2)) :=
  (finCongr (by decide : (2 ^ 2 : ℕ) = 4)).trans
    (({ toFun := ![0, 1, 3, 2]
        invFun := ![0, 1, 3, 2]
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl } : Equiv.Perm (Fin 4)).trans
      (finCongr (by decide : (4 : ℕ) = 2 ^ 2)))

/-- Explicit valid column permutation `(0, 1, 3, 6, 7, 4, 5, 2)` on `Fin (2 ^ 3)` for
$F_2^{\otimes 3}$. -/
def walshPermThree : Equiv.Perm (Fin (2 ^ 3)) :=
  (finCongr (by decide : (2 ^ 3 : ℕ) = 8)).trans
    (({ toFun := ![0, 1, 3, 6, 7, 4, 5, 2]
        invFun := ![0, 1, 7, 2, 5, 6, 3, 4]
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl } : Equiv.Perm (Fin 8)).trans
      (finCongr (by decide : (8 : ℕ) = 2 ^ 3)))

private lemma valid_perm_k1 :
    ∀ L ∈ (List.finRange 2).sublists,
      isValidSubmatrixList (iteratedHadamardTwo ℤ 1) 1 L = true := by
  decide

private lemma valid_perm_k2 :
    ∀ L ∈ (List.finRange (2 ^ 2)).sublists,
      isValidSubmatrixList (iteratedHadamardTwo ℤ 2) walshPermTwo L = true := by
  decide

/-- List of all 24 permutations of `[0, 1, 2, 3]` in `Fin 4`. -/
private def allPerms4 : List (List (Fin 4)) :=
  ((List.finRange 4).flatMap fun a ↦
    (List.finRange 4).flatMap fun b ↦
      (List.finRange 4).flatMap fun c ↦
        (List.finRange 4).map fun d ↦ [a, b, c, d]).filter fun l ↦ l.Nodup

/-- List-based check for a candidate image list `l : List (Fin 4)` of a permutation on `Fin 4`. -/
private def isValidPermList4 (l : List (Fin 4)) : Bool :=
  (List.finRange 4).sublists.all fun L ↦
    let sub : Matrix (Fin L.length) (Fin L.length) ℤ :=
      Matrix.of fun a b ↦ (iteratedHadamardTwo ℤ 2) (L.get a) (l.getD (L.get b).1 0)
    isPowTwoPair (intDetWithScale sub)

private lemma isValidPermList4_iff (σ : Equiv.Perm (Fin 4)) :
    isValidPermList4 [σ 0, σ 1, σ 2, σ 3] = true ↔
      ∀ L ∈ (List.finRange 4).sublists,
        isValidSubmatrixList (iteratedHadamardTwo ℤ 2) σ L = true := by
  simp only [isValidPermList4, isValidSubmatrixList, List.all_eq_true]
  refine forall₂_congr fun L _ ↦ ?_
  have hsub : (Matrix.of fun a b : Fin L.length ↦
      (iteratedHadamardTwo ℤ 2) (L.get a) ([σ 0, σ 1, σ 2, σ 3].getD (L.get b).1 0)) =
      (Matrix.of fun a b : Fin L.length ↦
        (iteratedHadamardTwo ℤ 2) (L.get a) (σ (L.get b))) := by
    refine congrArg Matrix.of (funext fun a ↦ funext fun b ↦ ?_)
    congr 1
    rcases L.get b with ⟨val, hlt⟩
    interval_cases val <;> rfl
  rw [hsub]

private lemma count_valid_permList4 :
    (allPerms4.filter isValidPermList4).length = 8 := by
  decide

/-- For $k = 2$, there are exactly `8` column permutations in $S_4$ making every principal minor
of $F_2^{\otimes 2}$ a signed power of $2$. -/
theorem card_valid_walshPermTwo_eq_eight :
    Nat.card {σ : Equiv.Perm (Fin 4) //
      ∀ L ∈ (List.finRange 4).sublists,
        isValidSubmatrixList (iteratedHadamardTwo ℤ 2) σ L = true} = 8 := by
  classical
  have hnodup_valid : (allPerms4.filter isValidPermList4).Nodup := by decide
  let toList :
      {σ : Equiv.Perm (Fin 4) //
        ∀ L ∈ (List.finRange 4).sublists,
          isValidSubmatrixList (iteratedHadamardTwo ℤ 2) σ L = true} →
      {l : List (Fin 4) // l ∈ allPerms4.filter isValidPermList4} :=
    fun σ ↦ ⟨[σ.1 0, σ.1 1, σ.1 2, σ.1 3], by
      rw [List.mem_filter]
      refine ⟨?_, (isValidPermList4_iff σ.1).mpr σ.2⟩
      simp only [allPerms4, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      refine ⟨⟨σ.1 0, σ.1 1, σ.1 2, σ.1 3, rfl⟩, ?_⟩
      exact decide_eq_true ((List.nodup_finRange 4).map σ.1.injective)⟩
  have hbij : Function.Bijective toList := by
    refine ⟨fun σ₁ σ₂ h ↦ ?_, fun l ↦ ?_⟩
    · have hval : [σ₁.1 0, σ₁.1 1, σ₁.1 2, σ₁.1 3] = [σ₂.1 0, σ₂.1 1, σ₂.1 2, σ₂.1 3] :=
        Subtype.ext_iff.mp h
      simp only [List.cons.injEq, and_true] at hval
      apply Subtype.ext
      ext x
      fin_cases x <;> simp_all
    · obtain ⟨hall, hval⟩ := List.mem_filter.mp l.2
      simp only [allPerms4, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hall
      obtain ⟨⟨a, b, c, d, hl_eq⟩, hnodup⟩ := hall
      rw [← hl_eq] at hnodup
      have hnd : [a, b, c, d].Nodup := decide_eq_true_eq.mp hnodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, ⟨hcd, _⟩⟩
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := ![a, b, c, d]
          invFun := fun y ↦ if y = a then 0 else if y = b then 1 else if y = c then 2 else 3
          left_inv := fun x ↦ by
            fin_cases x
            · simp
            · simp [Ne.symm hab]
            · simp [Ne.symm hac, Ne.symm hbc]
            · simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
          right_inv := fun y ↦ by
            have hall4 : y = a ∨ y = b ∨ y = c ∨ y = d := by
              fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
                simp_all
            rcases hall4 with rfl | rfl | rfl | rfl
            · simp
            · simp [Ne.symm hab]
            · simp [Ne.symm hac, Ne.symm hbc]
            · simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd] }
      have hσ_eq : [σ 0, σ 1, σ 2, σ 3] = [a, b, c, d] := rfl
      rw [← hl_eq, ← hσ_eq] at hval
      exact ⟨⟨σ, (isValidPermList4_iff σ).mp hval⟩, Subtype.ext hl_eq⟩
  rw [Nat.card_congr (Equiv.ofBijective toList hbij), Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (allPerms4.filter isValidPermList4).toFinset
      (fun _ ↦ List.mem_toFinset),
    List.toFinset_card_of_nodup hnodup_valid, count_valid_permList4]

/-- Shallow-recursion list of all sublists of a list (recursion depth equals `xs.length`). -/
private def allSublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let r := allSublists xs
    r ++ r.map (x :: ·)

private lemma mem_allSublists_of_sublist {α : Type*} {L xs : List α} (h : L.Sublist xs) :
    L ∈ allSublists xs := by
  induction h with
  | slnil => simp [allSublists]
  | cons a _ ih =>
    simp only [allSublists, List.mem_append]
    exact Or.inl ih
  | cons_cons a _ ih =>
    simp only [allSublists, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

/-- Precomputed $8 \times 8$ Sylvester Hadamard table for $F_2^{\otimes 3}$ for $O(1)$ lookup
during kernel reduction. -/
private def hadamard8Table : List (List ℤ) :=
  [[ 1,  1,  1,  1,  1,  1,  1,  1],
   [ 1, -1,  1, -1,  1, -1,  1, -1],
   [ 1,  1, -1, -1,  1,  1, -1, -1],
   [ 1, -1, -1,  1,  1, -1, -1,  1],
   [ 1,  1,  1,  1, -1, -1, -1, -1],
   [ 1, -1,  1, -1, -1,  1, -1,  1],
   [ 1,  1, -1, -1, -1, -1,  1,  1],
   [ 1, -1, -1,  1, -1,  1,  1, -1]]

private lemma hadamard8Table_spec (i j : Fin 8) :
    (hadamard8Table.getD i.1 []).getD j.1 0 =
      (iteratedHadamardTwo ℤ 3) ((finCongr (by decide : (8 : ℕ) = 2 ^ 3)) i)
        ((finCongr (by decide : (8 : ℕ) = 2 ^ 3)) j) := by
  revert i j
  decide

/-- Fast table-backed principal-minor check on `Fin 8` for `walshPermThree`. -/
private def isValidWalshThreeList (L : List (Fin 8)) : Bool :=
  let imgs : List (Fin 8) := [0, 1, 3, 6, 7, 4, 5, 2]
  let sub : Matrix (Fin L.length) (Fin L.length) ℤ :=
    Matrix.of fun a b ↦
      (hadamard8Table.getD (L.get a).1 []).getD (imgs.getD (L.get b).1 0).1 0
  isPowTwoPair (intDetWithScale sub)

private lemma valid_perm_k3_chunk (k : Fin 16) :
    ∀ L ∈ ((allSublists (List.finRange 8)).drop (16 * k.1)).take 16,
      isValidWalshThreeList L = true := by
  revert k
  decide

private lemma allSublists_length {α : Type*} (xs : List α) :
    (allSublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [allSublists, ih, pow_succ', two_mul]

private lemma mem_chunk_of_lt_256 {α : Type*} {x : α} {xs : List α} (hxs : xs.length = 256)
    (hx : x ∈ xs) :
    ∃ k : Fin 16, x ∈ (xs.drop (16 * k.1)).take 16 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [hxs] at hi
  refine ⟨⟨i / 16, by omega⟩, ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨i % 16, ?_, ?_⟩
  · rw [List.length_take, List.length_drop, hxs]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    dsimp only
    omega

private lemma valid_perm_k3_fin8 {L : List (Fin 8)} (hsub : L.Sublist (List.finRange 8)) :
    isValidWalshThreeList L = true := by
  have hlen : (allSublists (List.finRange 8)).length = 256 := by
    rw [allSublists_length, List.length_finRange]
    rfl
  obtain ⟨k, hk⟩ := mem_chunk_of_lt_256 hlen (mem_allSublists_of_sublist hsub)
  exact valid_perm_k3_chunk k L hk

private lemma intDetWithScale_congr {r s : ℕ} (h : r = s)
    (A : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin s) (Fin s) ℤ)
    (hAB : ∀ (i j : ℕ) (hi : i < r) (hj : j < r),
      A ⟨i, hi⟩ ⟨j, hj⟩ = B ⟨i, h ▸ hi⟩ ⟨j, h ▸ hj⟩) :
    intDetWithScale A = intDetWithScale B := by
  subst h
  have hmat : A = B := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    exact hAB i j hi hj
  rw [hmat]

private lemma walshPermOne_minor_two_pow (I : Finset (Fin (2 ^ 1))) :
    ∃ e : ℕ,
      (principalMinor ((iteratedHadamardTwo ℤ 1).submatrix id
        (1 : Equiv.Perm (Fin (2 ^ 1)))) I).natAbs = 2 ^ e :=
  natAbs_eq_two_pow_of_isValidSubmatrixList (iteratedHadamardTwo ℤ 1) 1 I
    (valid_perm_k1 ((List.finRange 2).filter (· ∈ I))
      (List.mem_sublists.mpr List.filter_sublist))

private lemma walshPermTwo_minor_two_pow (I : Finset (Fin (2 ^ 2))) :
    ∃ e : ℕ,
      (principalMinor ((iteratedHadamardTwo ℤ 2).submatrix id walshPermTwo) I).natAbs = 2 ^ e :=
  natAbs_eq_two_pow_of_isValidSubmatrixList (iteratedHadamardTwo ℤ 2) walshPermTwo I
    (valid_perm_k2 ((List.finRange (2 ^ 2)).filter (· ∈ I))
      (List.mem_sublists.mpr List.filter_sublist))

private lemma walshPermThree_minor_two_pow (I : Finset (Fin (2 ^ 3))) :
    ∃ e : ℕ,
      (principalMinor ((iteratedHadamardTwo ℤ 3).submatrix id walshPermThree) I).natAbs =
        2 ^ e := by
  classical
  let e8 : Fin (2 ^ 3) ≃ Fin 8 := finCongr (by decide : (2 ^ 3 : ℕ) = 8)
  let I8 : Finset (Fin 8) := I.map e8.toEmbedding
  let L8 : List (Fin 8) := (List.finRange 8).filter (· ∈ I8)
  have hL8 := valid_perm_k3_fin8 (L := L8) List.filter_sublist
  refine natAbs_eq_two_pow_of_isValidSubmatrixList
    (iteratedHadamardTwo ℤ 3) walshPermThree I ?_
  have hfin_eq : (List.finRange (2 ^ 3)).map e8 = List.finRange 8 := by decide
  have hL_eq : ((List.finRange (2 ^ 3)).filter (· ∈ I)).map e8 = L8 := by
    dsimp only [L8]
    rw [← hfin_eq, List.filter_map]
    congr 1
    refine List.filter_congr fun x _ ↦ ?_
    simp [I8]
  unfold isValidSubmatrixList
  unfold isValidWalshThreeList at hL8
  dsimp only at hL8 ⊢
  revert hL8
  generalize hLA : (List.finRange (2 ^ 3)).filter (· ∈ I) = LA at hL_eq ⊢
  rw [← hL_eq]
  intro hL8
  let M1 : Matrix (Fin LA.length) (Fin LA.length) ℤ :=
    Matrix.of fun a b : Fin LA.length ↦
      (iteratedHadamardTwo ℤ 3) (LA.get a) (walshPermThree (LA.get b))
  let M2 : Matrix (Fin (LA.map e8).length) (Fin (LA.map e8).length) ℤ :=
    Matrix.of fun a b : Fin (LA.map e8).length ↦
      (hadamard8Table.getD ((LA.map e8).get a).1 []).getD
        (([0, 1, 3, 6, 7, 4, 5, 2] : List (Fin 8)).getD ((LA.map e8).get b).1 0).1 0
  have hdet_eq : intDetWithScale M1 = intDetWithScale M2 := by
    refine intDetWithScale_congr (by simp : LA.length = (LA.map e8).length) M1 M2 fun i j hi hj ↦ ?_
    simp only [M1, M2, Matrix.of_apply, hadamard8Table_spec]
    congr 1
    · simp [e8]
    · simp only [List.get_eq_getElem, List.getElem_map]
      rcases LA[j] with ⟨val, hlt⟩
      interval_cases val <;> rfl
  change isPowTwoPair (intDetWithScale M1) = true
  rw [hdet_eq]
  exact hL8

end DecidableVerification

/-! ### Corollary 2: Principal non-singularity of $F_2^{\otimes k} \otimes F_q$ -/

section Corollary2Q

private lemma isPrincipallyNonsingular_of_all_minors_two_pow
    {n q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hpow : ∀ I : Finset (Fin n), ∃ e : ℕ, (principalMinor A I).natAbs = 2 ^ e) :
    IsPrincipallyNonsingular (A.map (Int.castRingHom (ZMod q))) := by
  have : Fact q.Prime := ⟨hq⟩
  intro I hzero
  rw [← map_principalMinor (Int.castRingHom (ZMod q))] at hzero
  have hdvd : (q : ℤ) ∣ principalMinor A I :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hzero
  have hdvd_nat : q ∣ (principalMinor A I).natAbs := Int.ofNat_dvd_left.mp hdvd
  obtain ⟨e, he⟩ := hpow I
  rw [he] at hdvd_nat
  exact hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd_nat))

private lemma isPrincipallyNonsingular_intMatrix_kronecker
    {n q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hpow : ∀ I : Finset (Fin n), ∃ e : ℕ, (principalMinor A I).natAbs = 2 ^ e) :
    IsPrincipallyNonsingular ((A.map (Int.castRingHom ℂ)) ⊗ₖ complexFourierMatrix q) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hReq : CyclotomicSubring (2 * q) = CyclotomicSubring q :=
    cyclotomicSubring_two_mul_prime_eq hq hq_odd
  let I : Ideal (CyclotomicSubring (2 * q)) := Ideal.span {1 - cyclotomicZetaRight 2 q}
  let eR : CyclotomicSubring (2 * q) ≃+* CyclotomicSubring q :=
    (Subalgebra.equivOfEq _ _ hReq).toRingEquiv
  have hgen : eR (1 - cyclotomicZetaRight 2 q) = 1 - cyclotomicZeta q := by
    ext
    simp [eR, coe_cyclotomicZetaRight]
  have hmap : Ideal.map eR.toRingHom I = Ideal.span {1 - cyclotomicZeta q} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) hgen
  have hI_prime : I.IsPrime := by
    have hiff : (Ideal.map eR.toRingHom I).IsPrime ↔ I.IsPrime := by
      constructor
      · intro h
        have hback : Ideal.map eR.symm.toRingHom (Ideal.map eR.toRingHom I) = I := by
          rw [Ideal.map_map]
          have hid : eR.symm.toRingHom.comp eR.toRingHom = RingHom.id _ := by
            ext x; simp
          rw [hid, Ideal.map_id]
        rw [← hback]
        exact Ideal.map_isPrime_of_equiv eR.symm
      · intro h
        exact Ideal.map_isPrime_of_equiv eR
    rw [← hiff, hmap]
    exact isPrime_span_one_sub_zeta_prime hq
  let eQuot : (CyclotomicSubring (2 * q) ⧸ I) ≃+* ZMod q :=
    (Ideal.quotientEquiv I (Ideal.span {1 - cyclotomicZeta q}) eR hmap.symm).trans
      (cyclotomicPrimeQuotientEquivZMod hq)
  have hchar : ringChar (CyclotomicSubring (2 * q) ⧸ I) = 0 ∨
      q ≤ ringChar (CyclotomicSubring (2 * q) ⧸ I) := by
    right
    have : CharP (CyclotomicSubring (2 * q) ⧸ I) q :=
      ⟨fun x ↦ by rw [← eQuot.map_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff]⟩
    rw [ringChar.eq (CyclotomicSubring (2 * q) ⧸ I) q]
  let F : Matrix (Fin n) (Fin n) (CyclotomicSubring (2 * q)) :=
    A.map (Int.castRingHom (CyclotomicSubring (2 * q)))
  have hF_map_quot :
      (F.map (Ideal.Quotient.mk I)).map eQuot.toRingHom =
        A.map (Int.castRingHom (ZMod q)) := by
    ext i j
    simp [F]
  have hF_nonsing : IsPrincipallyNonsingular (F.map (Ideal.Quotient.mk I)) := by
    have hZMod := isPrincipallyNonsingular_of_all_minors_two_pow hq hq_odd A hpow
    rw [← hF_map_quot] at hZMod
    intro J h0
    apply hZMod J
    rw [← map_principalMinor eQuot.toRingHom, h0, map_zero]
  have hF_val :
      F.map (Subalgebra.val (CyclotomicSubring (2 * q))) =
        A.map (Int.castRingHom ℂ) := by
    ext i j
    simp [F]
  rw [← hF_val]
  exact isPrincipallyNonsingular_kronecker_fourierMatrix F hI_prime hchar hF_nonsing

private lemma isPrincipallyNonsingular_iteratedHadamardTwo_perm_kronecker
    {k q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (σ : Equiv.Perm (Fin (2 ^ k)))
    (hpow : ∀ I : Finset (Fin (2 ^ k)),
      ∃ e : ℕ, (principalMinor ((iteratedHadamardTwo ℤ k).submatrix id σ) I).natAbs = 2 ^ e) :
    IsPrincipallyNonsingular
      (((iteratedHadamardTwo ℂ k).submatrix id σ) ⊗ₖ complexFourierMatrix q) := by
  have h := isPrincipallyNonsingular_intMatrix_kronecker hq hq_odd
    ((iteratedHadamardTwo ℤ k).submatrix id σ) hpow
  have hmap : (((iteratedHadamardTwo ℤ k).submatrix id σ).map (Int.castRingHom ℂ)) =
      (iteratedHadamardTwo ℂ k).submatrix id σ := by
    rw [← iteratedHadamardTwo_map (Int.castRingHom ℂ) k]
    rfl
  rwa [hmap] at h

private lemma isPrincipallyNonsingular_submatrix_equiv
    {α β R : Type*} [CommRing R]
    {A : Matrix α α R} (hA : IsPrincipallyNonsingular A) (e : β ≃ α) :
    IsPrincipallyNonsingular (A.submatrix e e) := by
  classical
  intro I
  let eI : I ≃ I.map e.toEmbedding :=
    { toFun := fun x ↦ ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hsub : principalSubmatrix (A.submatrix e e) I =
      (principalSubmatrix A (I.map e.toEmbedding)).reindex eI.symm eI.symm := by
    ext i j
    simp [principalSubmatrix_apply, eI]
  rw [principalMinor_def, hsub, Matrix.det_reindex_self, ← principalMinor_def]
  exact hA (I.map e.toEmbedding)

private lemma isPrincipallyNonsingularUponPerm_submatrix_equiv
    {α β R : Type*} [CommRing R]
    {A : Matrix α α R} (hA : IsPrincipallyNonsingularUponPerm A) (e : β ≃ α) :
    IsPrincipallyNonsingularUponPerm (A.submatrix e e) := by
  classical
  obtain ⟨σ, hσ⟩ := hA
  refine ⟨e.trans (σ.trans e.symm), ?_⟩
  have hsub : (A.submatrix e e).submatrix id (e.trans (σ.trans e.symm)) =
      (A.submatrix id σ).submatrix e e := by
    ext i j
    simp
  rw [hsub]
  exact isPrincipallyNonsingular_submatrix_equiv hσ e

private lemma isPrincipallyNonsingularUponPerm_iteratedFourierTwo_two_kronecker
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    IsPrincipallyNonsingularUponPerm (iteratedHadamardTwo ℂ 2 ⊗ₖ complexFourierMatrix q) :=
  isPrincipallyNonsingularUponPerm_kronecker_of_submatrix
    (A := iteratedHadamardTwo ℂ 2) (B := complexFourierMatrix q) (σ := walshPermTwo)
    (isPrincipallyNonsingular_iteratedHadamardTwo_perm_kronecker hq hq_odd walshPermTwo
      walshPermTwo_minor_two_pow)

private lemma isPrincipallyNonsingularUponPerm_iteratedFourierTwo_three_kronecker
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    IsPrincipallyNonsingularUponPerm (iteratedHadamardTwo ℂ 3 ⊗ₖ complexFourierMatrix q) :=
  isPrincipallyNonsingularUponPerm_kronecker_of_submatrix
    (A := iteratedHadamardTwo ℂ 3) (B := complexFourierMatrix q) (σ := walshPermThree)
    (isPrincipallyNonsingular_iteratedHadamardTwo_perm_kronecker hq hq_odd walshPermThree
      walshPermThree_minor_two_pow)

/-- **Corollary 2 (`\label{Cor2Q}`, case `k = 1`)**:
For every odd prime `q`, $F_2 \otimes F_q$ is principally non-singular (the identity permutation
suffices). -/
theorem isPrincipallyNonsingular_iteratedFourierTwo_one_kronecker
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    IsPrincipallyNonsingular (iteratedHadamardTwo ℂ 1 ⊗ₖ complexFourierMatrix q) := by
  have h1 := isPrincipallyNonsingular_iteratedHadamardTwo_perm_kronecker hq hq_odd
    (1 : Equiv.Perm (Fin (2 ^ 1))) walshPermOne_minor_two_pow
  have hsub : (iteratedHadamardTwo ℂ 1).submatrix id (1 : Equiv.Perm (Fin (2 ^ 1))) =
      iteratedHadamardTwo ℂ 1 := by
    ext i j
    rfl
  rwa [hsub] at h1

/-- **Corollary 2 (`\label{Cor2Q}`, complex Fourier matrix $F_2 \otimes F_q$)**:
For every odd prime `q`, `complexFourierMatrix 2 ⊗ₖ complexFourierMatrix q` is principally
non-singular. -/
theorem isPrincipallyNonsingular_complexFourierMatrix_two_kronecker
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) :
    IsPrincipallyNonsingular (complexFourierMatrix 2 ⊗ₖ complexFourierMatrix q) := by
  have h1 := isPrincipallyNonsingular_iteratedFourierTwo_one_kronecker hq hq_odd
  let e : (Fin 2 × Fin q) ≃ (Fin (2 ^ 1) × Fin q) :=
    (finCongr (pow_one 2).symm).prodCongr (Equiv.refl (Fin q))
  have hsub : (complexFourierMatrix 2 ⊗ₖ complexFourierMatrix q) =
      (iteratedHadamardTwo ℂ 1 ⊗ₖ complexFourierMatrix q).submatrix e e := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Equiv.prodCongr_apply, Equiv.coe_refl]
    congr 1
    exact congrFun (congrFun iteratedHadamardTwo_complex_one.symm i₁) j₁
  rw [hsub]
  exact isPrincipallyNonsingular_submatrix_perm h1 e

/-- **Corollary 2 (`\label{Cor2Q}`, $k \in \{1, 2, 3\}$)**:
For every odd prime `q` and every $k \in \{1, 2, 3\}$, $F_2^{\otimes k} \otimes F_q$ is principally
non-singular upon permutation. -/
theorem isPrincipallyNonsingularUponPerm_iteratedFourierTwo_kronecker
    {k q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    IsPrincipallyNonsingularUponPerm (iteratedHadamardTwo ℂ k ⊗ₖ complexFourierMatrix q) := by
  rcases hk with rfl | rfl | rfl
  · exact (isPrincipallyNonsingular_iteratedFourierTwo_one_kronecker hq hq_odd)
      |>.isPrincipallyNonsingularUponPerm
  · exact isPrincipallyNonsingularUponPerm_iteratedFourierTwo_two_kronecker hq hq_odd
  · exact isPrincipallyNonsingularUponPerm_iteratedFourierTwo_three_kronecker hq hq_odd

/-- **Corollary 2 (`\label{Cor2Q}`, product group $\mathbb Z_2^k \times \mathbb Z_q$)**:
For every odd prime `q` and every $k \in \{1, 2, 3\}$, the Fourier matrix on
$\mathbb Z_2^k \times \mathbb Z_q$ is principally non-singular upon permutation. -/
theorem isPrincipallyNonsingularUponPerm_boolProdFourier_kronecker
    {k q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    IsPrincipallyNonsingularUponPerm
      (prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ stdRootOfUnity 2) ⊗ₖ
        complexFourierMatrix q) := by
  have hζ : stdRootOfUnity 2 = -1 := by
    rw [stdRootOfUnity_def]
    convert Complex.exp_pi_mul_I using 2
    ring
  let e : ((Fin k → Fin 2) × Fin q) ≃ (Fin (2 ^ k) × Fin q) :=
    (walshIndexEquiv k).prodCongr (Equiv.refl (Fin q))
  have hmat :
      prodFourierMatrix (fun _ : Fin k ↦ 2) (fun _ ↦ stdRootOfUnity 2) ⊗ₖ
          complexFourierMatrix q =
        (iteratedHadamardTwo ℂ k ⊗ₖ complexFourierMatrix q).submatrix e e := by
    have hleft := iteratedHadamardTwo_submatrix_walshIndexEquiv ℂ k
    rw [← hζ] at hleft
    rw [← hleft]
    ext ⟨u, i⟩ ⟨v, j⟩
    rfl
  rw [hmat]
  exact isPrincipallyNonsingularUponPerm_submatrix_equiv
    (isPrincipallyNonsingularUponPerm_iteratedFourierTwo_kronecker hq hq_odd hk) e

end Corollary2Q

end Papers.arxiv_2505_01189
