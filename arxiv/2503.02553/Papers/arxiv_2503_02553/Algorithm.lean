module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Lasha Ephremidze, Ronaldo
   García Reyes, Pedro Valdes-Sosa, "Exponential Speedup of the Janashia-Lagvilava Matrix
   Spectral Factorization Algorithm", arXiv:2503.02553v1, https://arxiv.org/abs/2503.02553.
   Original paper copyright © 2025 Ying Wang, Lasha Ephremidze, Ronaldo García Reyes,
   Pedro Valdes-Sosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02553.Theorem1

/-!
# Sections 3, 5, 6, and 7: Matrix Spectral Factorization Algorithms and Numerical Criteria

This module formalizes the mathematical structure and correctness theorems of Sections 3, 5, 6,
and 7 of `arXiv:2503.02553v1`:

1. **Section 3 & Para-Unitary Invariance** (`main.tex:162-188, 406-415, 456-459`):
   Algebraic and unit-circle spectral factorization $S(z) = S_+(z) \widetilde{S_+}(z)$
   ($S(e^{i\theta}) = S_+(e^{i\theta}) S_+^H(e^{i\theta})$) and invariance under right
   multiplication by sequences of para-unitary factors $\mathbf{U}_1, \dots, \mathbf{U}_L$.
2. **Section 5: The Old Janashia–Lagvilava Algorithm Step** (`main.tex:404-446`):
   Sequential $M = 1$ step making the leading $m \times m$ principal submatrix analytic using
   the strictly negative truncation $\zeta^{\{N\}}_j(z) = \sum_{n=-N}^{-1} c_n\{\zeta_j\} z^n$.
3. **Section 6: The New Doubling Block-Parallel Algorithm Step** (`main.tex:449-514`):
   Block $2 \times 2$ doubling step of block size $M = 2^m$ using **Theorem 1 / Remark 1** with
   both $\zeta_N(z) = \sum_{n=-N}^{-1} C_n\{\zeta\} z^n$ and
   $f_N(z) = \sum_{n=0}^N C_n\{f\} z^n$ (`main.tex:493-496`), parallel block-diagonal assembly
   preserving Section 6 invariants (i)–(iii), and the exponential stage-count reduction
   $p < 2^p - 1$.
4. **Section 7: Synthetic Test Matrix Function and Accuracy Criteria $C_1, C_2$**
   (`main.tex:516-548`, Equations `\label{Sgam}` and `\label{ifft}`):
   The synthetic spectral density $S(t) = S_n(t) \widetilde{S_n}(t)$ with
   $S_n(t) = \sum_{k=0}^n A_k t^k$, unit-circle evaluation nodes $z_j = \exp(2\pi i j / N)$,
   discrete Fourier coefficients on the $N$-point grid, and accuracy criteria $C_1$ and $C_2$.
-/

public section

namespace Papers.arxiv_2503_02553

open Matrix
open scoped BigOperators Matrix ComplexOrder

/-! ## Section 3: Polynomial Matrix Spectral Factorization and Para-Unitary Invariance -/

/-- A Laurent matrix polynomial $Q$ is an algebraic spectral factor of $S$ if
$S = Q \widetilde{Q}$ (`main.tex:176-178, 408`). -/
def IsAlgebraicSpectralFactor {n : Type*} [Fintype n]
    (S Q : Matrix n n (LaurentPolynomial ℂ)) : Prop :=
  S = Q * laurentAdjoint Q

/-- If $S = Q \widetilde{Q}$, then at every point $z$ on the unit circle $\|z\| = 1$ we have
$S(z) = Q(z) Q(z)^H$ (Equation (9.2), `main.tex:177, 408`). -/
theorem isAlgebraicSpectralFactor_eval_unit_circle {n : Type*} [Fintype n]
    {S Q : Matrix n n (LaurentPolynomial ℂ)} (hSQ : IsAlgebraicSpectralFactor S Q)
    {z : ℂ} (hz : ‖z‖ = 1) :
    laurentEval S z = laurentEval Q z * (laurentEval Q z)ᴴ := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  rw [hSQ, laurentEval_mul Q (laurentAdjoint Q) hz0,
    laurentEval_laurentAdjoint_of_norm_eq_one Q hz]

/-- Right multiplication of a factor $Q$ by any matrix $U$ satisfying $U \widetilde{U} = I$
preserves the algebraic spectral factorization $S = (Q U) \widetilde{(Q U)}$
(`main.tex:413-415, 458`). -/
theorem isAlgebraicSpectralFactor_mul_of_mul_laurentAdjoint_eq_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {S Q U : Matrix n n (LaurentPolynomial ℂ)}
    (hSQ : IsAlgebraicSpectralFactor S Q) (hU : U * laurentAdjoint U = 1) :
    IsAlgebraicSpectralFactor S (Q * U) := by
  dsimp [IsAlgebraicSpectralFactor] at hSQ ⊢
  rw [laurentAdjoint_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Q U (laurentAdjoint U),
    hU, Matrix.mul_one, hSQ]

/-- Right multiplication of a factor $Q$ by any para-unitary matrix $U$ preserves the pointwise
spectral factorization $S(z) = (Q(z) U(z)) (Q(z) U(z))^H$ on the unit circle $\|z\| = 1$
(`main.tex:413-415, 458`). -/
theorem eval_mul_paraUnitary_conjTranspose_on_circle
    {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n (LaurentPolynomial ℂ))
    {U : Matrix n n (LaurentPolynomial ℂ)} (hU : IsParaUnitary U)
    {z : ℂ} (hz : ‖z‖ = 1) :
    laurentEval (Q * U) z * (laurentEval (Q * U) z)ᴴ =
      laurentEval Q z * (laurentEval Q z)ᴴ := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hU_circle := (isParaUnitary_unitary_on_circle hU hz).1
  rw [laurentEval_mul Q U hz0, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (laurentEval Q z) (laurentEval U z) (laurentEval U z)ᴴ,
    hU_circle, Matrix.mul_one]

/-- Product of a list of algebraically para-unitary matrices satisfies
$L.\mathrm{prod} \cdot \widetilde{L.\mathrm{prod}} = 1$ and is para-unitary
(`main.tex:414, 458`). -/
theorem list_prod_mul_laurentAdjoint_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n (LaurentPolynomial ℂ)))
    (hL : ∀ U ∈ L, U * laurentAdjoint U = 1) :
    L.prod * laurentAdjoint L.prod = 1 := by
  induction L with
  | nil =>
    simp
  | cons U L ih =>
    have hU : U * laurentAdjoint U = 1 := hL U List.mem_cons_self
    have htail : ∀ V ∈ L, V * laurentAdjoint V = 1 :=
      fun V hV => hL V (List.mem_cons_of_mem U hV)
    have hP : L.prod * laurentAdjoint L.prod = 1 := ih htail
    rw [List.prod_cons, laurentAdjoint_mul]
    calc
      (U * L.prod) * (laurentAdjoint L.prod * laurentAdjoint U)
          = U * (L.prod * laurentAdjoint L.prod) * laurentAdjoint U := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hP, Matrix.mul_one, hU]

theorem isParaUnitary_list_prod {n : Type*} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n (LaurentPolynomial ℂ)))
    (hL : ∀ U ∈ L, U * laurentAdjoint U = 1) :
    IsParaUnitary L.prod := by
  have h1 := list_prod_mul_laurentAdjoint_eq_one L hL
  exact isParaUnitary_of_mul_laurentAdjoint_eq_one h1 (mul_eq_one_comm.mp h1)

/-! ## Section 5: Strict Negative-Degree Truncation and Old Sequential Algorithm Step -/

/-- The strictly negative degree-$\{-N, -1\}$ truncation
$\zeta^{\{N\}}(z) = \sum_{n=-N}^{-1} C_n\{\zeta\} z^n \in \mathcal{P}^-_N(M)$
(`main.tex:435, 493`). -/
noncomputable def strictMinusPart {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    LaurentMatrix M :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1), laurentMonomial n (laurentCoeff n P)

theorem strictMinusPart_mem_laurentMinusN {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    strictMinusPart N P ∈ laurentMinusN M N := by
  rw [mem_laurentMinusN_iff]
  intro n hn
  dsimp [strictMinusPart]
  rw [laurentCoeff_sum, Finset.sum_eq_zero]
  intro b hb
  rw [Finset.mem_Icc] at hb
  have hne : b ≠ n := by
    rcases hn with hlt | hgt <;> omega
  simp [hne]

/-- If $P$ has no nonzero Fourier coefficients below degree $-N$, then
$P - \zeta^{\{N\}} \in \mathcal{P}^+(M)$ (`main.tex:426, 435, 481-493`). -/
theorem sub_strictMinusPart_mem_laurentPlus {M N : ℕ} {P : LaurentMatrix M}
    (hP : ∀ n : ℤ, n < -(N : ℤ) → laurentCoeff n P = 0) :
    P - strictMinusPart N P ∈ laurentPlus M := by
  rw [mem_laurentPlus_iff]
  intro n hn
  rw [laurentCoeff_sub]
  dsimp [strictMinusPart]
  rw [laurentCoeff_sum]
  by_cases hge : -(N : ℤ) ≤ n
  · have hmem : n ∈ Finset.Icc (-(N : ℤ)) (-1) :=
      Finset.mem_Icc.mpr ⟨hge, by omega⟩
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro hnot
      exact False.elim (hnot hmem)
  · have hlt : n < -(N : ℤ) := not_le.mp hge
    rw [hP n hlt, Finset.sum_eq_zero]
    · exact sub_zero 0
    · intro b hb
      have hne : b ≠ n := by
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega
      simp [hne]

/-- The causal degree-$\{0, N\}$ truncation
$f_N(z) = \sum_{n=0}^N C_n\{f\} z^n \in \mathcal{P}^+_N(M)$ (`main.tex:495`). -/
noncomputable def plusTrunc {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    LaurentMatrix M :=
  ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), laurentMonomial n (laurentCoeff n P)

theorem plusTrunc_mem_laurentPlusN {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    plusTrunc N P ∈ laurentPlusN M N := by
  rw [mem_laurentPlusN_iff]
  intro n hn
  dsimp [plusTrunc]
  rw [laurentCoeff_sum, Finset.sum_eq_zero]
  intro b hb
  rw [Finset.mem_Icc] at hb
  have hne : b ≠ n := by
    rcases hn with hlt | hgt <;> omega
  simp [hne]

@[simp]
theorem laurentCoeff_zero_plusTrunc {M : ℕ} (N : ℕ) (P : LaurentMatrix M) :
    laurentCoeff 0 (plusTrunc N P) = laurentCoeff 0 P := by
  dsimp [plusTrunc]
  rw [laurentCoeff_sum, Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro b _ hb0
    simp [hb0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_refl _, Int.natCast_nonneg N⟩))

/-- For any causal $f \in \mathcal{P}^+(M)$ and any anti-causal $v \in \mathcal{P}^-_N(M)$,
the product $(f - f_N) v$ remains causal ($\in \mathcal{P}^+(M)$) because $f - f_N$ only has
powers $z^n$ with $n > N$ while $v$ has powers in $[-N, 0]$ (`main.tex:495-507`). -/
theorem sub_plusTrunc_mul_mem_laurentPlus {M N : ℕ}
    {f v : LaurentMatrix M} (hf : f ∈ laurentPlus M) (hv : v ∈ laurentMinusN M N) :
    (f - plusTrunc N f) * v ∈ laurentPlus M := by
  have hv_poly : v ∈ laurentPolySet M N 0 := by
    rw [mem_laurentPolySet_iff]
    simpa using (mem_laurentMinusN_iff.mp hv)
  rw [mem_laurentPlus_iff]
  intro n hn
  rw [laurentCoeff_mul_of_mem_laurentPolySet_right (f - plusTrunc N f) hv_poly n]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb_ge : -(N : ℤ) ≤ b := (Finset.mem_Icc.mp hb).1
  have hnb_le : n - b ≤ (N : ℤ) := by omega
  have hcoeff : laurentCoeff (n - b) (f - plusTrunc N f) = 0 := by
    rw [laurentCoeff_sub]
    dsimp [plusTrunc]
    rw [laurentCoeff_sum]
    by_cases hneg : n - b < 0
    · rw [(mem_laurentPlus_iff.mp hf) (n - b) hneg, Finset.sum_eq_zero]
      · exact sub_zero 0
      · intro a ha
        have ha0 := (Finset.mem_Icc.mp ha).1
        have hne : a ≠ n - b := by omega
        simp [hne]
    · have hmem : n - b ∈ Finset.Icc (0 : ℤ) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨not_lt.mp hneg, hnb_le⟩
      rw [Finset.sum_eq_single (n - b)]
      · simp
      · intro a _ ha
        simp [ha]
      · intro hnot
        exact False.elim (hnot hmem)
  rw [hcoeff, zero_mul]

/-- **Section 5 Old Algorithm Recurrent Step** (`main.tex:418-441`):
For scalar polynomial entries ($M = 1$) at step $m = k + 1$, given row entries
$\zeta_1, \dots, \zeta_k$ whose coefficients below $-N$ vanish and $f_m \in \mathcal{P}^+(1)$
with $\det C_0\{f_m\} \neq 0$, constructing $F$ from the truncated negative parts
$\zeta^{\{N\}}_j = \mathrm{strictMinusPart}\ N\ (\zeta_j)$ and
$f_{m,N} = \mathrm{plusTrunc}\ N\ f_m$ and applying **Theorem 1** yields a para-unitary $U$
with $\det U = 1$ such that the updated row blocks
$\sum_{r=1}^{m-1} \zeta_r u_{rj} + f_m \widetilde{u_{mj}}$ are analytic
($\in \mathcal{P}^+(1)$). -/
theorem oldAlgorithm_recurrent_step_analytic {N k : ℕ}
    {ζ : Fin k → LaurentMatrix 1}
    (hζ_tail : ∀ i : Fin k, ∀ n : ℤ, n < -(N : ℤ) → laurentCoeff n (ζ i) = 0)
    {fm : LaurentMatrix 1} (hfm : fm ∈ laurentPlus 1)
    (hfm0 : (laurentCoeff 0 fm).det ≠ 0) :
    ∃ u : Fin (k + 1) → Fin (k + 1) → LaurentMatrix 1,
      (∀ i j : Fin (k + 1), u i j ∈ laurentPlusN 1 N) ∧
      IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix u)) ∧
      (flattenBlock (jlParaUnitaryBlockMatrix u)).det = 1 ∧
      (∀ i j : Fin (k + 1),
        (jlInputBlockMatrix (fun r => strictMinusPart N (ζ r)) (plusTrunc N fm) *
          jlParaUnitaryBlockMatrix u) i j ∈ laurentPlusN 1 N) ∧
      (∀ j : Fin (k + 1),
        (∑ r : Fin k, ζ r * u r.castSucc j) + fm * laurentAdjoint (u (Fin.last k) j) ∈
          laurentPlus 1) := by
  let ζN : Fin k → LaurentMatrix 1 := fun r => strictMinusPart N (ζ r)
  let fmN : LaurentMatrix 1 := plusTrunc N fm
  have hζN : ∀ r : Fin k, ζN r ∈ laurentMinusN 1 N :=
    fun r => strictMinusPart_mem_laurentMinusN N (ζ r)
  have hfmN : fmN ∈ laurentPlusN 1 N := plusTrunc_mem_laurentPlusN N fm
  have hfmN0 : (laurentCoeff 0 fmN).det ≠ 0 := by
    simpa [fmN] using hfm0
  rcases theorem1_block_paraUnitary_factorization hζN hfmN hfmN0 with
    ⟨u, hu_plus, hu_unit, hu_det, _, hFU⟩
  refine ⟨u, hu_plus, hu_unit, hu_det, hFU, fun j => ?_⟩
  have hlast_plus :
      (∑ r : Fin k, ζN r * u r.castSucc j) + fmN * laurentAdjoint (u (Fin.last k) j) ∈
        laurentPlus 1 := by
    have h1 := hFU (Fin.last k) j
    rw [jlInputBlockMatrix_mul_last] at h1
    exact laurentPlusN_subset_laurentPlus 1 N h1
  have hsplit :
      (∑ r : Fin k, ζ r * u r.castSucc j) + fm * laurentAdjoint (u (Fin.last k) j) =
        ((∑ r : Fin k, ζN r * u r.castSucc j) + fmN * laurentAdjoint (u (Fin.last k) j)) +
          (∑ r : Fin k, (ζ r - ζN r) * u r.castSucc j) +
          (fm - fmN) * laurentAdjoint (u (Fin.last k) j) := by
    have hsum :
        (∑ r : Fin k, ζN r * u r.castSucc j) + (∑ r : Fin k, (ζ r - ζN r) * u r.castSucc j) =
          ∑ r : Fin k, ζ r * u r.castSucc j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sub_mul, add_sub_cancel]
    have hfm_split :
        fmN * laurentAdjoint (u (Fin.last k) j) +
            (fm - fmN) * laurentAdjoint (u (Fin.last k) j) =
          fm * laurentAdjoint (u (Fin.last k) j) := by
      rw [sub_mul, add_sub_cancel]
    rw [← hsum, ← hfm_split]
    abel
  rw [hsplit]
  refine add_mem_laurentPlus (add_mem_laurentPlus hlast_plus ?_) ?_
  · refine sum_mem_laurentPlus Finset.univ fun r _ => ?_
    exact mul_mem_laurentPlus
      (sub_strictMinusPart_mem_laurentPlus (hζ_tail r))
      (laurentPlusN_subset_laurentPlus 1 N (hu_plus r.castSucc j))
  · exact sub_plusTrunc_mul_mem_laurentPlus hfm
      (mem_laurentMinusN_laurentAdjoint_iff.mpr (hu_plus (Fin.last k) j))

/-! ## Section 6: The New Doubling Block-Parallel Algorithm Step ($M = 2^m$) -/

/-- A $2 \times 2$ block lower-triangular matrix of $M \times M$ Laurent matrix blocks
$Q_{\mathrm{block}} = \begin{pmatrix} Q_{11} & 0_M \\ \zeta & f \end{pmatrix}$
arising at a parallel subproblem $k \in \{1, \dots, 2^{p-m-1}\}$ of stage $m$ in Section 6
(`main.tex:468-489`), where $M = 2^m$. -/
noncomputable def blockLowerTriangular2x2 {M : ℕ}
    (Q₁₁ ζ f : LaurentMatrix M) : Matrix (Fin 2) (Fin 2) (LaurentMatrix M) :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then Q₁₁ else 0
    else
      if j = 0 then ζ else f

/-- **Section 6 New Doubling Algorithm Step** (`main.tex:476-511`):
Given a $2 \times 2$ block lower-triangular matrix
$Q_{\mathrm{block}} = \begin{pmatrix} Q_{11} & 0_M \\ \zeta & f \end{pmatrix}$ of block size
$M = 2^m$ whose diagonal blocks $Q_{11}, f \in \mathcal{P}^+(M)$ are analytic (with
$\det C_0\{f\} \neq 0$) and whose lower-left block $\zeta$ has vanishing coefficients below
degree $-N$, applying **Remark 1 / Theorem 1** ($m = 2$) to the truncated blocks
$\zeta_N = \mathrm{strictMinusPart}\ N\ \zeta \in \mathcal{P}^-_N(M)$ (`main.tex:493`) and
$f_N = \mathrm{plusTrunc}\ N\ f \in \mathcal{P}^+_N(M)$ (`main.tex:495`) produces a para-unitary
$2 \times 2$ block matrix $U = \mathrm{jlParaUnitaryBlockMatrix}\ u$ with
$u_{ij} \in \mathcal{P}^+_N(M)$ and $\det U(z) = 1$ such that **all four blocks** of the
updated $2^{m+1} \times 2^{m+1}$ block matrix $Q_{\mathrm{block}} U$ are analytic
($\in \mathcal{P}^+(M)$). -/
theorem newAlgorithm_doubling_step_analytic {M N : ℕ}
    {Q₁₁ ζ f : LaurentMatrix M}
    (hQ₁₁ : Q₁₁ ∈ laurentPlus M)
    (hζ_tail : ∀ n : ℤ, n < -(N : ℤ) → laurentCoeff n ζ = 0)
    (hf : f ∈ laurentPlus M)
    (hf0 : (laurentCoeff 0 f).det ≠ 0) :
    ∃ u : Fin 2 → Fin 2 → LaurentMatrix M,
      (∀ i j : Fin 2, u i j ∈ laurentPlusN M N) ∧
      IsParaUnitary (flattenBlock (jlParaUnitaryBlockMatrix u)) ∧
      (flattenBlock (jlParaUnitaryBlockMatrix u)).det = 1 ∧
      (∀ z : ℂ, z ≠ 0 →
        (laurentEval (flattenBlock (jlParaUnitaryBlockMatrix u)) z).det = 1) ∧
      (∀ i j : Fin 2,
        (jlInputBlockMatrix (fun _ : Fin 1 => strictMinusPart N ζ) (plusTrunc N f) *
          jlParaUnitaryBlockMatrix u) i j ∈ laurentPlusN M N) ∧
      (∀ i j : Fin 2,
        (blockLowerTriangular2x2 Q₁₁ ζ f * jlParaUnitaryBlockMatrix u) i j ∈
          laurentPlus M) := by
  let ζN := strictMinusPart N ζ
  let fN := plusTrunc N f
  have hζN : ζN ∈ laurentMinusN M N := strictMinusPart_mem_laurentMinusN N ζ
  have hfN : fN ∈ laurentPlusN M N := plusTrunc_mem_laurentPlusN N f
  have hfN0 : (laurentCoeff 0 fN).det ≠ 0 := by
    simpa [fN] using hf0
  rcases theorem1_m_eq_two hζN hfN hfN0 with
    ⟨u, hu_plus, hu_unit, hu_det, hu_eval_det, hFU⟩
  refine ⟨u, hu_plus, hu_unit, hu_det, hu_eval_det, hFU, fun i j => ?_⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · dsimp
    have h00 : blockLowerTriangular2x2 Q₁₁ ζ f 0 0 = Q₁₁ := rfl
    have h01 : blockLowerTriangular2x2 Q₁₁ ζ f 0 1 = 0 := rfl
    have hu0 : jlParaUnitaryBlockMatrix u 0 j = u 0 j :=
      jlParaUnitaryBlockMatrix_castSucc u 0 j
    rw [h00, h01, zero_mul, add_zero, hu0]
    exact mul_mem_laurentPlus hQ₁₁ (laurentPlusN_subset_laurentPlus M N (hu_plus 0 j))
  · dsimp
    have h10 : blockLowerTriangular2x2 Q₁₁ ζ f 1 0 = ζ := rfl
    have h11 : blockLowerTriangular2x2 Q₁₁ ζ f 1 1 = f := rfl
    have hu0 : jlParaUnitaryBlockMatrix u 0 j = u 0 j :=
      jlParaUnitaryBlockMatrix_castSucc u 0 j
    have hu1 : jlParaUnitaryBlockMatrix u 1 j = laurentAdjoint (u 1 j) :=
      jlParaUnitaryBlockMatrix_last u j
    rw [h10, h11, hu0, hu1]
    have hFU_last := laurentPlusN_subset_laurentPlus M N (hFU (Fin.last 1) j)
    rw [jlInputBlockMatrix_mul_last, Fin.sum_univ_one] at hFU_last
    change ζN * u 0 j + fN * laurentAdjoint (u 1 j) ∈ laurentPlus M at hFU_last
    have hsplit :
        ζ * u 0 j + f * laurentAdjoint (u 1 j) =
          (ζN * u 0 j + fN * laurentAdjoint (u 1 j)) + (ζ - ζN) * u 0 j +
            (f - fN) * laurentAdjoint (u 1 j) := by
      have h1 : ζN * u 0 j + (ζ - ζN) * u 0 j = ζ * u 0 j := by
        rw [sub_mul, add_sub_cancel]
      have h2 : fN * laurentAdjoint (u 1 j) + (f - fN) * laurentAdjoint (u 1 j) =
          f * laurentAdjoint (u 1 j) := by
        rw [sub_mul, add_sub_cancel]
      rw [← h1, ← h2]
      abel
    rw [hsplit]
    exact add_mem_laurentPlus
      (add_mem_laurentPlus hFU_last
        (mul_mem_laurentPlus (sub_strictMinusPart_mem_laurentPlus hζ_tail)
          (laurentPlusN_subset_laurentPlus M N (hu_plus 0 j))))
      (sub_plusTrunc_mul_mem_laurentPlus hf
        (mem_laurentMinusN_laurentAdjoint_iff.mpr (hu_plus (Fin.last 1) j)))

/-- Block-diagonal assembly of $K$ parallel para-unitary blocks $U^{(0)}, \dots, U^{(K-1)}$
in Step 3 of Section 6 (`main.tex:474, 509-511`): if each diagonal block $U^{(k)}$ satisfies
$U^{(k)} \widetilde{U^{(k)}} = I$, then the assembled block-diagonal matrix
$\mathrm{diag}(U^{(0)}, \dots, U^{(K-1)})$ is para-unitary. -/
noncomputable def parallelBlockDiag {K : ℕ} {n : Type*}
    (U : Fin K → Matrix n n (LaurentPolynomial ℂ)) :
    Matrix (Fin K) (Fin K) (Matrix n n (LaurentPolynomial ℂ)) :=
  Matrix.of fun k₁ k₂ => if k₁ = k₂ then U k₁ else 0

theorem isParaUnitary_flattenBlock_parallelBlockDiag {K : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (U : Fin K → Matrix n n (LaurentPolynomial ℂ))
    (hU1 : ∀ k : Fin K, U k * laurentAdjoint (U k) = 1) :
    IsParaUnitary (flattenBlock (parallelBlockDiag U)) := by
  have hright :
      flattenBlock (parallelBlockDiag U) *
        laurentAdjoint (flattenBlock (parallelBlockDiag U)) = 1 := by
    rw [laurentAdjoint_flattenBlock, ← flattenBlock_mul]
    have hdiag :
        parallelBlockDiag U *
          (Matrix.of fun i j : Fin K => laurentAdjoint (parallelBlockDiag U j i)) = 1 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp [parallelBlockDiag, hU1 i]
        · have hji : j ≠ i := Ne.symm hij
          simp [parallelBlockDiag, hij, hji]
      · intro r _ hri
        have hir : i ≠ r := Ne.symm hri
        simp [parallelBlockDiag, hir]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    rw [hdiag, flattenBlock_one]
  exact isParaUnitary_of_mul_laurentAdjoint_eq_one hright (mul_eq_one_comm.mp hright)

/-- **Section 6 Full Parallel Stage Invariant Preservation** (`main.tex:462-511`):
Multiplying a $K \times K$ block-lower-triangular matrix $Q$ of $2M \times 2M$ super-blocks
on the right by the block-diagonal parallel update $\mathbf{U} = \mathrm{diag}(U^{(0)}, \dots,
U^{(K-1)})$ preserves upper off-block-diagonal zeros (invariant (ii)) and updates each diagonal
super-block independently as $(Q \mathbf{U})_{k,k} = Q_{k,k} U^{(k)}$. -/
theorem mul_parallelBlockDiag_apply {K : ℕ} {n : Type*} [Fintype n]
    (Q : Matrix (Fin K) (Fin K) (Matrix n n (LaurentPolynomial ℂ)))
    (U : Fin K → Matrix n n (LaurentPolynomial ℂ)) (k₁ k₂ : Fin K) :
    (Q * parallelBlockDiag U) k₁ k₂ = Q k₁ k₂ * U k₂ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k₂]
  · simp [parallelBlockDiag]
  · intro r _ hr
    simp [parallelBlockDiag, hr]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ k₂))

/-- Exponential stage-count reduction (`main.tex:60, 416, 460`): for dimension $r = 2^p$ with
$p \ge 2$, the number of parallel doubling stages $p$ of the new algorithm is strictly smaller
than the $2^p - 1$ sequential steps of the old algorithm. -/
theorem parallel_stage_count_lt_sequential_steps {p : ℕ} (hp : 2 ≤ p) :
    p < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ]
    omega

/-! ## Section 7: Synthetic Test Matrix Function and Accuracy Criteria $C_1, C_2$ -/

/-- The causal degree-$n$ matrix polynomial $S_n(t) = \sum_{k=0}^n A_k t^k \in \mathcal{P}^+_n(r)$
used in the numerical simulation benchmark (`main.tex:520`). -/
noncomputable def syntheticCausalPoly {r n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ) : LaurentMatrix r :=
  polyOfCoeffs A

theorem syntheticCausalPoly_mem_laurentPlusN {r n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ) :
    syntheticCausalPoly A ∈ laurentPlusN r n :=
  polyOfCoeffs_mem_laurentPlusN A

/-- The synthetic spectral density matrix function
$S(t) = S_n(t) \widetilde{S_n}(t) = (\sum_{k=0}^n A_k t^k)(\sum_{k=0}^n A_k^H t^{-k})$
of Equation `\label{Sgam}` (`main.tex:524`). -/
noncomputable def syntheticSpectralDensity {r n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ) : LaurentMatrix r :=
  syntheticCausalPoly A * laurentAdjoint (syntheticCausalPoly A)

theorem syntheticCausalPoly_isAlgebraicSpectralFactor {r n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ) :
    IsAlgebraicSpectralFactor (syntheticSpectralDensity A) (syntheticCausalPoly A) := by
  rfl

/-- At every point $z$ on the unit circle $\|z\| = 1$, the synthetic spectral density matrix
$S(z) = S_n(z) S_n(z)^H$ is Hermitian positive semidefinite (`main.tex:518-525`). -/
theorem syntheticSpectralDensity_posSemidef_on_circle {r n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin r) (Fin r) ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (laurentEval (syntheticSpectralDensity A) z).PosSemidef := by
  rw [isAlgebraicSpectralFactor_eval_unit_circle
    (syntheticCausalPoly_isAlgebraicSpectralFactor A) hz]
  exact Matrix.posSemidef_self_mul_conjTranspose (laurentEval (syntheticCausalPoly A) z)

/-- The $N$-point unit-circle frequency sample nodes $z_j = \exp(2\pi i j / N)$
(`main.tex:526-527`). -/
noncomputable def unitCircleNode (N j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

theorem norm_unitCircleNode (N j : ℕ) : ‖unitCircleNode N j‖ = 1 := by
  dsimp [unitCircleNode]
  have harg :
      2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem unitCircleNode_ne_zero (N j : ℕ) : unitCircleNode N j ≠ 0 :=
  Complex.exp_ne_zero _

private theorem unitCircleNode_zpow (N j : ℕ) (m : ℤ) :
    (unitCircleNode N j) ^ m =
      (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))) ^ j := by
  dsimp [unitCircleNode]
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem sum_unitCircleNode_zpow {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ((N : ℂ)⁻¹) * ∑ l : Fin N, (unitCircleNode N l.val) ^ m =
      if (N : ℤ) ∣ m then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hsum_eq : (∑ l : Fin N, (unitCircleNode N l.val) ^ m) = ∑ l ∈ Finset.range N, ω ^ l := by
    rw [Fin.sum_univ_eq_sum_range (fun l => (unitCircleNode N l) ^ m)]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact unitCircleNode_zpow N l m
  rw [hsum_eq]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hω : ω = 1 := by
      dsimp [ω]
      have harg :
          2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω, hN_ne]
  · have hω_ne : ω ≠ 1 := by
      intro h1
      dsimp [ω] at h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          2 * Real.pi * Complex.I * ((m : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = 2 * Real.pi * Complex.I * (q : ℂ) := by ring
      have hmul_c : (m : ℂ) = ((N : ℤ) * q : ℤ) := by
        push_cast
        have := congr_arg (fun x => x * (N : ℂ)) hdiv
        field_simp [hN_ne] at this
        simpa [mul_comm] using this
      have hmul_z : m = (N : ℤ) * q := by exact_mod_cast hmul_c
      exact hdvd ⟨q, hmul_z⟩
    have hω_pow : ω ^ N = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have harg :
          (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

/-- The $j$-th discrete Fourier coefficient of a matrix function $S_+$ sampled at the $N$-point
unit-circle grid $z_l = \exp(2\pi i l / N)$,
$\frac{1}{N} \sum_{l=0}^{N-1} S_+(z_l) z_l^{-j}$ (`main.tex:146, 526, 534`). -/
noncomputable def discreteFourierCoeff {r : ℕ} (N : ℕ)
    (Splus : LaurentMatrix r) (j : ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  ((N : ℂ)⁻¹) • ∑ l : Fin N,
    (unitCircleNode N l.val) ^ (-j) • laurentEval Splus (unitCircleNode N l.val)

/-- For a band-limited Laurent matrix polynomial $S_+ \in \mathcal{P}_{\{-M_1, M_2\}}(r)$ with
$M_1 < N/2$ and $M_2 \le N/2$, the $N$-point discrete Fourier coefficient at index
$j \in \{N/2 + 1, \dots, N - 1\}$ recovers the exact negative Fourier coefficient
$C_{j - N}\{S_+\}$ without aliasing (`main.tex:534-536`). -/
theorem discreteFourierCoeff_eq_laurentCoeff_sub {r N M₁ M₂ j : ℕ}
    (hN : 0 < N) {Splus : LaurentMatrix r} (hS : Splus ∈ laurentPolySet r M₁ M₂)
    (hM₁ : M₁ < N / 2) (hM₂ : M₂ ≤ N / 2)
    (hj₁ : N / 2 + 1 ≤ j) (hj₂ : j ≤ N - 1) :
    discreteFourierCoeff N Splus (j : ℤ) =
      laurentCoeff ((j : ℤ) - (N : ℤ)) Splus := by
  have hsumS := eq_sum_Icc_of_mem_laurentPolySet hS
  dsimp [discreteFourierCoeff]
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have heval : ∀ l : Fin N,
      laurentEval Splus (unitCircleNode N l.val) a b =
        ∑ n ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ),
          (unitCircleNode N l.val) ^ n * laurentCoeff n Splus a b := by
    intro l
    conv_lhs => rw [hsumS]
    rw [laurentEval_sum _ _ (unitCircleNode_ne_zero N l.val), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [laurentEval_laurentMonomial n _ (unitCircleNode_ne_zero N l.val), Matrix.smul_apply,
      smul_eq_mul]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ),
      ∑ l : Fin N,
          ((N : ℂ)⁻¹) *
            ((unitCircleNode N l.val) ^ (-(j : ℤ)) *
              ((unitCircleNode N l.val) ^ n * laurentCoeff n Splus a b)) =
        (if (N : ℤ) ∣ (n - (j : ℤ)) then 1 else 0) * laurentCoeff n Splus a b := by
    intro n _
    rw [← Finset.mul_sum]
    have hpull :
        (∑ l : Fin N,
          (unitCircleNode N l.val) ^ (-(j : ℤ)) *
            ((unitCircleNode N l.val) ^ n * laurentCoeff n Splus a b)) =
          (∑ l : Fin N, (unitCircleNode N l.val) ^ (n - (j : ℤ))) *
            laurentCoeff n Splus a b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← zpow_add₀ (unitCircleNode_ne_zero N l.val)]
      congr 2
      omega
    rw [hpull, ← mul_assoc, sum_unitCircleNode_zpow hN (n - (j : ℤ))]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : (j : ℤ) - (N : ℤ) ∈ Finset.Icc (-(M₁ : ℤ)) (M₂ : ℤ)
  · rw [Finset.sum_eq_single ((j : ℤ) - (N : ℤ))]
    · simp
    · intro n hn hne
      have hn_bounds := Finset.mem_Icc.mp hn
      have hndvd : ¬((N : ℤ) ∣ (n - (j : ℤ))) := by
        rintro ⟨q, hq⟩
        have hlo : -(2 * (N : ℤ)) < (N : ℤ) * q := by omega
        have hhi : (N : ℤ) * q < 0 := by omega
        have hq_lo : -1 ≤ q := by nlinarith
        have hq_hi : q ≤ -1 := by nlinarith
        have hq_eq : q = -1 := by omega
        subst hq_eq
        omega
      simp [hndvd]
    · intro hnot
      exact False.elim (hnot hmem)
  · have hzero : laurentCoeff ((j : ℤ) - (N : ℤ)) Splus = 0 := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
      exact (mem_laurentPolySet_iff.mp hS) ((j : ℤ) - (N : ℤ)) hmem
    rw [hzero, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_bounds := Finset.mem_Icc.mp hn
    have hndvd : ¬((N : ℤ) ∣ (n - (j : ℤ))) := by
      rintro ⟨q, hq⟩
      have hlo : -(2 * (N : ℤ)) < (N : ℤ) * q := by omega
      have hhi : (N : ℤ) * q < 0 := by omega
      have hq_lo : -1 ≤ q := by nlinarith
      have hq_hi : q ≤ -1 := by nlinarith
      have hq_eq : q = -1 := by omega
      subst hq_eq
      have hEq : n = (j : ℤ) - (N : ℤ) := by omega
      rw [hEq] at hn
      exact hmem hn
    simp [hndvd]

/-- The factorization accuracy criterion
$C_1 = \max_{j=0,\dots,N-1} |S(z_j) - S_+(z_j) S_+^H(z_j)|_\infty$ on the $N$-point unit-circle
grid $z_j = \exp(2\pi i j / N)$ (`main.tex:526, 530`). -/
noncomputable def accuracyCriterionC1 {r : ℕ} (N : ℕ)
    (S Splus : LaurentMatrix r) : ℝ :=
  (Finset.univ : Finset (Fin N)).fold max (0 : ℝ) fun j =>
    matrixMaxNorm
      (laurentEval S (unitCircleNode N j.val) -
        laurentEval Splus (unitCircleNode N j.val) *
          (laurentEval Splus (unitCircleNode N j.val))ᴴ)

theorem accuracyCriterionC1_nonneg {r : ℕ} (N : ℕ)
    (S Splus : LaurentMatrix r) :
    0 ≤ accuracyCriterionC1 N S Splus := by
  dsimp [accuracyCriterionC1]
  generalize (Finset.univ : Finset (Fin N)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact le_max_of_le_right ih

/-- Any exact algebraic spectral factor $S_+$ (including $S_+ = S_n U$ for any para-unitary $U$)
achieves $C_1(S, S_+) = 0$ across all $N$ unit-circle frequency nodes (`main.tex:530`). -/
theorem accuracyCriterionC1_eq_zero_of_isAlgebraicSpectralFactor {r : ℕ} (N : ℕ)
    {S Splus : LaurentMatrix r} (h : IsAlgebraicSpectralFactor S Splus) :
    accuracyCriterionC1 N S Splus = 0 := by
  dsimp [accuracyCriterionC1]
  have hzero : ∀ j : Fin N,
      matrixMaxNorm
        (laurentEval S (unitCircleNode N j.val) -
          laurentEval Splus (unitCircleNode N j.val) *
            (laurentEval Splus (unitCircleNode N j.val))ᴴ) = 0 := fun j => by
    rw [isAlgebraicSpectralFactor_eval_unit_circle h (norm_unitCircleNode N j.val),
      sub_self, matrixMaxNorm_zero]
  have hfold_zero :
      ∀ (s : Finset (Fin N)) (f : Fin N → ℝ), (∀ x ∈ s, f x = 0) → s.fold max (0 : ℝ) f = 0 := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons ha, hf a (Finset.mem_cons_self _ _),
        ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)), max_self]
  exact hfold_zero _ _ fun j _ => hzero j

/-- The causality accuracy criterion
$C_2 = \max_{j = N/2 + 1, \dots, N - 1} |\mathrm{ifft}(S_+)(z_j)|_\infty$ measuring the maximum
entrywise magnitude of the upper-half (negative-frequency) discrete Fourier coefficients of $S_+$
on the $N$-point unit-circle grid (Equation `\label{ifft}`, `main.tex:534-536`). -/
noncomputable def accuracyCriterionC2 {r : ℕ} (N : ℕ)
    (Splus : LaurentMatrix r) : ℝ :=
  (Finset.Icc (N / 2 + 1) (N - 1)).fold max (0 : ℝ)
    fun j : ℕ => matrixMaxNorm (discreteFourierCoeff N Splus (j : ℤ))

theorem accuracyCriterionC2_nonneg {r : ℕ} (N : ℕ) (Splus : LaurentMatrix r) :
    0 ≤ accuracyCriterionC2 N Splus := by
  dsimp [accuracyCriterionC2]
  generalize Finset.Icc (N / 2 + 1) (N - 1) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha]
    exact le_max_of_le_right ih

/-- Any causal matrix polynomial $S_+ \in \mathcal{P}^+_d(r)$ resolved below the Nyquist
frequency ($d \le N / 2$) achieves $C_2(S_+) = 0$ (`main.tex:534-536`). -/
theorem accuracyCriterionC2_eq_zero_of_mem_laurentPlusN {r N d : ℕ}
    (hN : 0 < N) (hd : d ≤ N / 2)
    {Splus : LaurentMatrix r} (hSplus : Splus ∈ laurentPlusN r d) :
    accuracyCriterionC2 N Splus = 0 := by
  dsimp [accuracyCriterionC2]
  have hzero : ∀ j ∈ Finset.Icc (N / 2 + 1) (N - 1),
      matrixMaxNorm (discreteFourierCoeff N Splus (j : ℤ)) = 0 := by
    intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    have hN2 : 0 < N / 2 := by omega
    have hpoly : Splus ∈ laurentPolySet r 0 d := by
      rw [mem_laurentPolySet_iff]
      simpa using (mem_laurentPlusN_iff.mp hSplus)
    rw [discreteFourierCoeff_eq_laurentCoeff_sub hN hpoly hN2 hd hj_bounds.1 hj_bounds.2]
    have hneg : (j : ℤ) - (N : ℤ) < 0 := by omega
    rw [(mem_laurentPlusN_iff.mp hSplus) _ (Or.inl hneg), matrixMaxNorm_zero]
  have hfold_zero :
      ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, f x = 0) → s.fold max (0 : ℝ) f = 0 := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.fold_cons ha, hf a (Finset.mem_cons_self _ _),
        ih (fun x hx => hf x (Finset.mem_cons_of_mem hx)), max_self]
  exact hfold_zero _ _ hzero

end Papers.arxiv_2503_02553


