module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Papers.arxiv_2505_14947.Defs
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cayley–Hamilton, Doubly-Infinite Newton Identities, and Uniform Remainder Bounds

This module formalizes Section 3 of Tianhong Zhao, *A finite dimensional trace formula*
(`arXiv:2505.14947v1`), establishing:

* evaluation of the characteristic polynomial at `1` (`sum_charpoly_coeff_eq_eval_one`,
  `charpoly_eval_one_eq_det_one_sub`, and its sign relation to `spectralDet`);
* the matrix Cayley–Hamilton expansion (`cayleyHamilton_matrix`, `cayleyHamilton_unitary`);
* the doubly-infinite `ℤ`-indexed Newton trace identities (`newton_identity_zpow` and
  `newton_identity_zpow_of_mem_unitaryGroup`);
* the boundary cancellation formula for `newtonRemainder U N k` (`newtonRemainder_eq_boundary_sum`)
  and the explicit uniform bound independent of `N` and `k` (`norm_newtonRemainder_le_uniform`,
  `exists_uniform_bound_newtonRemainder`);
* the division identity `(∑ j ∈ Icc (-N) N, tr(U(k)^j)) = R(n, N, k) / det(I - U(k))` away from
  roots of `spectralDet U` (`sum_trace_zpow_eq_newtonRemainder_div_det`).

## Main declarations

* `Papers.«arxiv-2505.14947».sum_charpoly_coeff_eq_eval_one`
* `Papers.«arxiv-2505.14947».charpoly_eval_one_eq_det_one_sub`
* `Papers.«arxiv-2505.14947».cayleyHamilton_matrix`
* `Papers.«arxiv-2505.14947».cayleyHamilton_unitary`
* `Papers.«arxiv-2505.14947».newton_identity_zpow`
* `Papers.«arxiv-2505.14947».newtonRemainder_eq_boundary_sum`
* `Papers.«arxiv-2505.14947».norm_charpoly_coeff_le_of_mem_unitaryGroup`
* `Papers.«arxiv-2505.14947».trace_zpow_norm_le_card`
* `Papers.«arxiv-2505.14947».norm_newtonRemainder_le_uniform`
* `Papers.«arxiv-2505.14947».exists_uniform_bound_newtonRemainder`
* `Papers.«arxiv-2505.14947».sum_trace_zpow_eq_newtonRemainder_div_det`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 3, *Visible of this result* (lines 224–251).

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2505_14947

section BoundaryAndPolynomialHelpers

/-- Shifting `[-N, N]` by `i ≥ 0` leaves at most `i` elements of `[-N, N]` outside
`[-N + i, N + i]`. -/
theorem card_Icc_sdiff_shift_le (N i : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ) \
      Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ))).card ≤ i := by
  have hsub :
      Finset.Icc (-(N : ℤ)) (N : ℤ) \
        Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) ⊆
        Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (i : ℤ)) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    refine ⟨hj.1.1, ?_⟩
    by_contra hge
    apply hj.2
    refine ⟨not_lt.mp hge, hj.1.2.trans (by omega)⟩
  calc
    (Finset.Icc (-(N : ℤ)) (N : ℤ) \
        Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ))).card
      ≤ (Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (i : ℤ))).card := Finset.card_le_card hsub
    _ = i := by simp [Int.card_Ico]

/-- Shifting `[-N, N]` by `i ≥ 0` leaves at most `i` elements of `[-N + i, N + i]` outside
`[-N, N]`. -/
theorem card_shift_sdiff_Icc_le (N i : ℕ) :
    (Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
      Finset.Icc (-(N : ℤ)) (N : ℤ)).card ≤ i := by
  have hsub :
      Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
        Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
        Finset.Ioc (N : ℤ) ((N : ℤ) + (i : ℤ)) := by
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
    rw [Finset.mem_Ioc]
    refine ⟨?_, hm.1.2⟩
    by_contra hle
    apply hm.2
    exact ⟨(by omega : -(N : ℤ) ≤ -(N : ℤ) + (i : ℤ)).trans hm.1.1, not_lt.mp hle⟩
  calc
    (Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
        Finset.Icc (-(N : ℤ)) (N : ℤ)).card
      ≤ (Finset.Ioc (N : ℤ) ((N : ℤ) + (i : ℤ))).card := Finset.card_le_card hsub
    _ = i := by simp [Int.card_Ioc]

private lemma norm_prod_X_sub_C_coeff_le {ι : Type*} (s : Finset ι) (d : ι → ℂ)
    (hd : ∀ r ∈ s, ‖d r‖ ≤ 1) (i : ℕ) :
    ‖(∏ r ∈ s, (Polynomial.X - Polynomial.C (d r))).coeff i‖ ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    have had : ‖d a‖ ≤ 1 := hd a (Finset.mem_insert_self a s)
    have hsd : ∀ r ∈ s, ‖d r‖ ≤ 1 := fun r hr ↦ hd r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    set P : Polynomial ℂ := ∏ r ∈ s, (Polynomial.X - Polynomial.C (d r))
    have hcoeff : ((Polynomial.X - Polynomial.C (d a)) * P).coeff i =
        (Polynomial.X * P).coeff i - d a * P.coeff i := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX : ‖(Polynomial.X * P).coeff i‖ ≤ (2 : ℝ) ^ s.card := by
      cases i with
      | zero => rw [Polynomial.coeff_X_mul_zero, norm_zero]; positivity
      | succ j => rw [Polynomial.coeff_X_mul]; exact ih hsd j
    have hC : ‖d a * P.coeff i‖ ≤ (2 : ℝ) ^ s.card := by
      rw [norm_mul]
      exact (mul_le_mul had (ih hsd i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hcoeff]
    exact (norm_sub_le _ _).trans ((add_le_add hX hC).trans_eq (by ring))

end BoundaryAndPolynomialHelpers

section NewtonIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the coefficients of `M.charpoly` over `0 ≤ i ≤ |n|` equals `M.charpoly.eval 1`. -/
theorem sum_charpoly_coeff_eq_eval_one (M : Matrix n n ℂ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1), M.charpoly.coeff i = M.charpoly.eval 1 := by
  have hdeg : M.charpoly.natDegree = Fintype.card n := Matrix.charpoly_natDegree_eq_dim M
  rw [← hdeg, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one]

/-- Evaluating the characteristic polynomial of `M` at `1` equals `det(I - M)`. -/
theorem charpoly_eval_one_eq_det_one_sub (M : Matrix n n ℂ) :
    M.charpoly.eval 1 = ((1 : Matrix n n ℂ) - M).det := by
  rw [Matrix.eval_charpoly]
  simp

/-- Relating `det(I - U(k))` to `spectralDet U k = det(U(k) - I)` by the sign `(-1)^{|n|}`. -/
theorem det_one_sub_eq_neg_one_pow_mul_spectralDet (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    ((1 : Matrix n n ℂ) - U k).det = (-1 : ℂ) ^ Fintype.card n * spectralDet U k := by
  have hneg : (1 : Matrix n n ℂ) - U k = -(U k - 1) := by abel
  rw [hneg, Matrix.det_neg, spectralDet_def]

/-- Relating `(U k).charpoly.eval 1` to `spectralDet U k` by the sign `(-1)^{|n|}`. -/
theorem charpoly_eval_one_eq_neg_one_pow_mul_spectralDet (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    (U k).charpoly.eval 1 = (-1 : ℂ) ^ Fintype.card n * spectralDet U k := by
  rw [charpoly_eval_one_eq_det_one_sub, det_one_sub_eq_neg_one_pow_mul_spectralDet]

/-- `(U k).charpoly.eval 1 = 0` if and only if `spectralDet U k = 0`. -/
theorem charpoly_eval_one_eq_zero_iff_spectralDet (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    (U k).charpoly.eval 1 = 0 ↔ spectralDet U k = 0 := by
  rw [charpoly_eval_one_eq_det_one_sub, ← spectralDet_eq_zero_iff_det_one_sub]

/-- Cayley–Hamilton identity for `M : Matrix n n ℂ` written as a finite sum over `0 ≤ i ≤ |n|`. -/
theorem cayleyHamilton_matrix (M : Matrix n n ℂ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1), M.charpoly.coeff i • M ^ i = 0 := by
  have hch : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim] at hch
  simpa [Algebra.smul_def] using hch

/-- Cayley–Hamilton identity evaluated along a matrix family `U` at parameter `k : ℝ`. -/
theorem cayleyHamilton_unitary (U : ℝ → Matrix n n ℂ) (k : ℝ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1), (U k).charpoly.coeff i • U k ^ i = 0 :=
  cayleyHamilton_matrix (U k)

/-- Doubly-infinite Newton trace identity for any invertible complex matrix `M` and `j : ℤ`:
`∑_{i=0}^{|n|} c_i tr(M^{i + j}) = 0`. -/
theorem newton_identity_zpow {M : Matrix n n ℂ} (hdet : IsUnit M.det) (j : ℤ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1),
      M.charpoly.coeff i * (M ^ ((i : ℤ) + j)).trace = 0 := by
  have hmul :
      (∑ i ∈ Finset.range (Fintype.card n + 1), M.charpoly.coeff i • M ^ i) * M ^ j = 0 := by
    rw [cayleyHamilton_matrix M, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hsum :
      ∑ i ∈ Finset.range (Fintype.card n + 1), M.charpoly.coeff i • M ^ ((i : ℤ) + j) = 0 := by
    refine Eq.trans ?_ hmul
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, ← zpow_natCast M i, ← Matrix.zpow_add hdet (i : ℤ) j]
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum, Matrix.trace_zero] at htr
  refine Eq.trans ?_ htr
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Doubly-infinite Newton trace identity for a unitary matrix `M` and any `j : ℤ`. -/
theorem newton_identity_zpow_of_mem_unitaryGroup {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) (j : ℤ) :
    ∑ i ∈ Finset.range (Fintype.card n + 1),
      M.charpoly.coeff i * (M ^ ((i : ℤ) + j)).trace = 0 :=
  newton_identity_zpow (Matrix.UnitaryGroup.det_isUnit ⟨M, hM⟩) j

/-- Boundary cancellation identity for the Newton remainder `newtonRemainder U N k` when
`U k` is invertible. -/
theorem newtonRemainder_eq_boundary_sum_of_isUnit {U : ℝ → Matrix n n ℂ} {N : ℕ} {k : ℝ}
    (hdet : IsUnit (U k).det) :
    newtonRemainder U N k =
      ∑ i ∈ Finset.range (Fintype.card n + 1), (U k).charpoly.coeff i *
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) \
            Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)), (U k ^ j).trace -
          ∑ m ∈ Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
            Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ m).trace) := by
  let A : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let t : ℤ → ℂ := fun m ↦ (U k ^ m).trace
  let c : ℕ → ℂ := fun i ↦ (U k).charpoly.coeff i
  have hzero :
      ∑ j ∈ A, ∑ i ∈ Finset.range (Fintype.card n + 1), c i * t ((i : ℤ) + j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ newton_identity_zpow hdet j
  have hexp : newtonRemainder U N k =
      ∑ i ∈ Finset.range (Fintype.card n + 1), c i * (∑ j ∈ A, t j - ∑ j ∈ A, t ((i : ℤ) + j)) := by
    calc
      newtonRemainder U N k
        = (∑ i ∈ Finset.range (Fintype.card n + 1), c i) * (∑ j ∈ A, t j) - 0 := by
          rw [newtonRemainder_def, sub_zero]
      _ = (∑ i ∈ Finset.range (Fintype.card n + 1), c i * ∑ j ∈ A, t j) -
            ∑ j ∈ A, ∑ i ∈ Finset.range (Fintype.card n + 1), c i * t ((i : ℤ) + j) := by
          rw [Finset.sum_mul, hzero]
      _ = (∑ i ∈ Finset.range (Fintype.card n + 1), c i * ∑ j ∈ A, t j) -
            ∑ i ∈ Finset.range (Fintype.card n + 1), c i * ∑ j ∈ A, t ((i : ℤ) + j) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (Fintype.card n + 1),
            c i * (∑ j ∈ A, t j - ∑ j ∈ A, t ((i : ℤ) + j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_sub]
  rw [hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let B : Finset ℤ := Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ))
  have hshift : ∑ j ∈ A, t ((i : ℤ) + j) = ∑ m ∈ B, t m := by
    refine Finset.sum_bij (fun j _ ↦ (i : ℤ) + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      ring
    · intro _ _; rfl
  rw [hshift]
  have hA : ∑ j ∈ A \ (A ∩ B), t j + ∑ j ∈ A ∩ B, t j = ∑ j ∈ A, t j :=
    Finset.sum_sdiff Finset.inter_subset_left
  have hB : ∑ m ∈ B \ (A ∩ B), t m + ∑ m ∈ A ∩ B, t m = ∑ m ∈ B, t m :=
    Finset.sum_sdiff Finset.inter_subset_right
  rw [Finset.sdiff_inter_self_left] at hA
  rw [Finset.sdiff_inter_self_right] at hB
  rw [← hA, ← hB]
  ring

/-- Boundary cancellation identity for `newtonRemainder U N k` when `U k` is unitary. -/
theorem newtonRemainder_eq_boundary_sum {U : ℝ → Matrix n n ℂ} {N : ℕ} {k : ℝ}
    (hUk : U k ∈ Matrix.unitaryGroup n ℂ) :
    newtonRemainder U N k =
      ∑ i ∈ Finset.range (Fintype.card n + 1), (U k).charpoly.coeff i *
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) \
            Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)), (U k ^ j).trace -
          ∑ m ∈ Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
            Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ m).trace) :=
  newtonRemainder_eq_boundary_sum_of_isUnit (Matrix.UnitaryGroup.det_isUnit ⟨U k, hUk⟩)

private lemma norm_diag_eq_one_of_unitary {M V : Matrix n n ℂ} {d : n → ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (hMVd : M = V * Matrix.diagonal d * star V) (r : n) :
    ‖d r‖ = 1 := by
  have hV_left : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hstarM : star M = V * Matrix.diagonal (star d) * star V := by
    rw [hMVd, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hcalc : star M * M = V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V := by
    rw [hstarM, hMVd]
    calc
      V * Matrix.diagonal (star d) * star V * (V * Matrix.diagonal d * star V)
        = V * (Matrix.diagonal (star d) * ((star V * V) * Matrix.diagonal d)) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V := by
          rw [hV_left, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          rfl
  rw [Matrix.mem_unitaryGroup_iff'.mp hM] at hcalc
  have hdiag : Matrix.diagonal (fun j ↦ star (d j) * d j) = 1 := by
    calc
      Matrix.diagonal (fun j ↦ star (d j) * d j)
        = star V * (V * Matrix.diagonal (fun j ↦ star (d j) * d j) * star V) * V := by
          simp only [Matrix.mul_assoc, hV_left, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hV_left, Matrix.one_mul]
      _ = 1 := by rw [← hcalc, Matrix.mul_one, hV_left]
  have hr := congrFun (congrFun hdiag r) r
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hr
  have hnsq : (‖d r‖ ^ 2 : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simpa [Complex.star_def] using hr
  have hsqR : ‖d r‖ ^ 2 = 1 := by exact_mod_cast hnsq
  nlinarith [norm_nonneg (d r)]

/-- Every characteristic polynomial coefficient of a unitary `|n| × |n|` complex matrix has
modulus at most `2 ^ |n|`. -/
theorem norm_charpoly_coeff_le_of_mem_unitaryGroup {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) (i : ℕ) :
    ‖M.charpoly.coeff i‖ ≤ (2 : ℝ) ^ Fintype.card n := by
  obtain ⟨V, hV, d, hMVd⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star M).mp
      (isStarNormal_of_mem_unitary hM)
  have hV_left : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hchar : M.charpoly = ∏ r : n, (Polynomial.X - Polynomial.C (d r)) := by
    have hdiag : M.charpoly = (Matrix.diagonal d).charpoly := by
      rw [hMVd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_left, Matrix.one_mul]
    rw [hdiag, Matrix.charpoly_diagonal]
  rw [hchar]
  have hbd : ∀ r ∈ (Finset.univ : Finset n), ‖d r‖ ≤ 1 := fun r _ ↦
    (norm_diag_eq_one_of_unitary hM hV hMVd r).le
  simpa [Finset.card_univ] using norm_prod_X_sub_C_coeff_le Finset.univ d hbd i

/-- Every integer power `M ^ m` of a unitary `|n| × |n|` complex matrix has trace bounded in
modulus by `Fintype.card n`. -/
theorem trace_zpow_norm_le_card {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) (m : ℤ) :
    ‖(M ^ m).trace‖ ≤ (Fintype.card n : ℝ) := by
  have hMm : M ^ m ∈ Matrix.unitaryGroup n ℂ := zpow_mem_unitaryGroup hM m
  have hdiag : ∀ r : n, ‖(M ^ m) r r‖ ≤ 1 := fun r ↦ by
    have hmul : (star (M ^ m) * (M ^ m)) r r = 1 := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hMm, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hmul
    have hre := congrArg Complex.re hmul
    rw [Complex.re_sum, Complex.one_re] at hre
    have hterm : ∀ s : n, (star (M ^ m) r s * (M ^ m) s r).re = ‖(M ^ m) s r‖ ^ 2 := fun s ↦ by
      rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hle : ‖(M ^ m) r r‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖(M ^ m) s r‖) (Finset.mem_univ r)
    nlinarith [norm_nonneg ((M ^ m) r r)]
  calc
    ‖(M ^ m).trace‖ = ‖∑ r : n, (M ^ m) r r‖ := rfl
    _ ≤ ∑ r : n, ‖(M ^ m) r r‖ := norm_sum_le _ _
    _ ≤ ∑ _r : n, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hdiag r
    _ = (Fintype.card n : ℝ) := by simp

/-- Explicit uniform bound on `‖newtonRemainder U N k‖` independent of `N : ℕ` and `k : ℝ`. -/
theorem norm_newtonRemainder_le_uniform {U : ℝ → Matrix n n ℂ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) (N : ℕ) (k : ℝ) :
    ‖newtonRemainder U N k‖ ≤
      (Fintype.card n + 1 : ℝ) * (2 : ℝ) ^ Fintype.card n * (2 * (Fintype.card n : ℝ) ^ 2) := by
  rw [newtonRemainder_eq_boundary_sum (hU k)]
  refine (norm_sum_le _ _).trans ?_
  let B : ℝ := (2 : ℝ) ^ Fintype.card n * (2 * (Fintype.card n : ℝ) ^ 2)
  have hterm : ∀ i ∈ Finset.range (Fintype.card n + 1),
      ‖(U k).charpoly.coeff i *
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) \
            Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)), (U k ^ j).trace -
          ∑ m ∈ Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
            Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ m).trace)‖ ≤ B := fun i hi ↦ by
    have hi_le : (i : ℝ) ≤ (Fintype.card n : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ‖(U k).charpoly.coeff i‖ ≤ (2 : ℝ) ^ Fintype.card n :=
      norm_charpoly_coeff_le_of_mem_unitaryGroup (hU k) i
    have hsum_bd : ∀ s : Finset ℤ, s.card ≤ i →
        ‖∑ j ∈ s, (U k ^ j).trace‖ ≤ (Fintype.card n : ℝ) ^ 2 := fun s hs ↦ by
      have hcard : (s.card : ℝ) ≤ (Fintype.card n : ℝ) :=
        le_trans (Nat.cast_le.mpr hs) hi_le
      calc
        ‖∑ j ∈ s, (U k ^ j).trace‖
          ≤ ∑ _j ∈ s, (Fintype.card n : ℝ) :=
            (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ ↦ trace_zpow_norm_le_card (hU k) j)
        _ = (s.card : ℝ) * (Fintype.card n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card n : ℝ) * (Fintype.card n : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
        _ = (Fintype.card n : ℝ) ^ 2 := (sq _).symm
    have hleft := hsum_bd _ (card_Icc_sdiff_shift_le N i)
    have hright := hsum_bd _ (card_shift_sdiff_Icc_le N i)
    have hdiff :
        ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) \
            Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)), (U k ^ j).trace -
          ∑ m ∈ Finset.Icc (-(N : ℤ) + (i : ℤ)) ((N : ℤ) + (i : ℤ)) \
            Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ m).trace‖ ≤
          2 * (Fintype.card n : ℝ) ^ 2 :=
      (norm_sub_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))
    rw [norm_mul]
    exact mul_le_mul hcoeff hdiff (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  calc
    ∑ _i ∈ Finset.range (Fintype.card n + 1), B
      = (Fintype.card n + 1 : ℝ) * B := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (Fintype.card n + 1 : ℝ) * (2 : ℝ) ^ Fintype.card n * (2 * (Fintype.card n : ℝ) ^ 2) := by
        dsimp [B]; ring

/-- Existence of a nonnegative uniform bound `R` on `‖newtonRemainder U N k‖` independent of
`N : ℕ` and `k : ℝ` for any unitary matrix family `U`. -/
theorem exists_uniform_bound_newtonRemainder {U : ℝ → Matrix n n ℂ}
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (N : ℕ) (k : ℝ), ‖newtonRemainder U N k‖ ≤ R :=
  ⟨(Fintype.card n + 1 : ℝ) * (2 : ℝ) ^ Fintype.card n * (2 * (Fintype.card n : ℝ) ^ 2),
    by positivity, fun N k ↦ norm_newtonRemainder_le_uniform hU N k⟩

/-- Section 3 division identity: wherever `det(I - U(k)) ≠ 0`, the symmetric partial trace
sum equals `R(n, N, k) / h(1, k) = R(n, N, k) / det(I - U(k))`. -/
theorem sum_trace_zpow_eq_newtonRemainder_div_det {U : ℝ → Matrix n n ℂ} {k : ℝ}
    (hdet : ((1 : Matrix n n ℂ) - U k).det ≠ 0) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ j).trace =
        newtonRemainder U N k / (U k).charpoly.eval 1 ∧
      newtonRemainder U N k / (U k).charpoly.eval 1 =
        newtonRemainder U N k / ((1 : Matrix n n ℂ) - U k).det := by
  have heval : (U k).charpoly.eval 1 = ((1 : Matrix n n ℂ) - U k).det :=
    charpoly_eval_one_eq_det_one_sub (U k)
  have heval_ne : (U k).charpoly.eval 1 ≠ 0 := heval.symm ▸ hdet
  refine ⟨?_, by rw [heval]⟩
  rw [newtonRemainder_def, sum_charpoly_coeff_eq_eval_one]
  exact (mul_div_cancel_left₀ _ heval_ne).symm

/-- Section 3 division identity phrased via `spectralDet U k ≠ 0`. -/
theorem sum_trace_zpow_eq_newtonRemainder_div_det_of_spectralDet_ne_zero
    {U : ℝ → Matrix n n ℂ} {k : ℝ} (hdet : spectralDet U k ≠ 0) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (U k ^ j).trace =
        newtonRemainder U N k / (U k).charpoly.eval 1 ∧
      newtonRemainder U N k / (U k).charpoly.eval 1 =
        newtonRemainder U N k / ((1 : Matrix n n ℂ) - U k).det :=
  sum_trace_zpow_eq_newtonRemainder_div_det
    ((spectralDet_eq_zero_iff_det_one_sub U k).not.mp hdet) N

end NewtonIdentities

end Papers.arxiv_2505_14947
