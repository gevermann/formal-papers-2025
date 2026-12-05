module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03697.Defs

/-!
# Matrix Representation, Barycentric Weights, and Tail Bounds for Half-Line Trap Sequences

Formalization of Section 5.2 (`\label{subsec:studyofsequence}`) and the tail-sum product bounds
(20)–(22) of Section 5.4 (`\label{subsec:characterization ratio}`) from `arXiv:2509.03697v1`:

1. **Strict lower triangularity and nilpotency of $M^{(n)}$ (`seqMatrix`)**:
   `seqMatrix_pow_apply_eq_zero`, `seqMatrix_pow_self`, `one_add_seqMatrix_mul_sum_pow`,
   `one_add_sum_pow_mul_seqMatrix`.
2. **Vector-matrix recurrences and explicit weight formulas**:
   `vecX`, `vecXSq`, `vecP`, `vecQ`, `vecOnes`, `vecP_eq_vecX_add_mulVec`,
   `vecQ_eq_vecXSq_add_mulVec`, `vecP_eq_sum_pow_mulVec`, `vecQ_eq_sum_pow_mulVec_sub`,
   `seqP_eq_sum_weightW`, `seqQ_eq_sum_weightW`, `weightW_self`, `weightW_eq_sum`,
   `IsTrapSeq.weightW_nonneg`, `IsTrapSeq.weightW_pos`.
3. **Barycentric coefficients $\mu_k^{(n)}$, decomposition $a_n = \varepsilon_n + u_n$, and (15)**:
   `IsTrapSeq.baryMu_nonneg`, `IsTrapSeq.baryMu_pos`, `sum_baryMu_eq_one`,
   `seqA_eq_baryEps_add_baryU`, `baryU_eq_seqA_sub_baryEps`, `baryEps_nonneg`,
   `baryEps_le_one`, `neg_one_le_baryEps`, `abs_baryEps_le_one`, `baryMu_eq_sum`.
4. **Tail sums $R_k^{(n)}$, Abel summation, Lemma 5.2, and product bounds (20)–(22)**:
   `tailR_zero`, `tailR_sub_succ`, `baryU_eq_add_sum_tailR`, `baryU_eq_add_sum_tailR_Ico`,
   `tendsto_seqA_atTop_iff_tendsto_baryU_atTop`, `tendsto_seqA_atTop_iff_tendsto_sum_tailR_atTop`,
   `cast_mul_one_sub_div_mul_tailR_le_baryMu`, `baryMu_le_cast_mul_tailR`,
   `div_one_add_cast_le_tailR`, `tailR_le_div_one_add`, `prod_inv_one_add_le_tailR`,
   `tailR_le_prod_inv`.
-/

@[expose] public section

namespace Papers.arxiv_2509_03697

open Filter Function Set
open scoped BigOperators Topology Matrix

/-! ### 1. Strict lower triangularity, nilpotency of $M$, and Neumann series identities -/

/-- The matrix $M^{(n)}$ (`seqMatrix x n`) vanishes on and above the main diagonal ($i \le j$). -/
theorem seqMatrix_apply_eq_zero_of_le (x : ℕ → ℤ) (n : ℕ) (i j : Fin n) (h : i ≤ j) :
    seqMatrix x n i j = 0 := by simp [seqMatrix_apply, not_lt_of_ge h]

/-- Powers of $M^{(n)}$ satisfy $((M^{(n)})^m)_{i,j} = 0$ whenever $i < j + m$. -/
theorem seqMatrix_pow_apply_eq_zero (x : ℕ → ℤ) (n : ℕ) :
    ∀ (m : ℕ) (i j : Fin n), i.1 < j.1 + m → ((seqMatrix x n) ^ m) i j = 0
  | 0, i, j, h => by
    have hne : i ≠ j := fun heq ↦ by subst heq; omega
    simp [hne]
  | m + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j < k
    · have hik : i.1 < k.1 + m := by have : j.1 + 1 ≤ k.1 := hjk; omega
      rw [seqMatrix_pow_apply_eq_zero x n m i k hik, zero_mul]
    · rw [seqMatrix_apply_eq_zero_of_le x n k j (le_of_not_gt hjk), mul_zero]

/-- The $n \times n$ strictly lower triangular matrix $M^{(n)}$ is nilpotent: $(M^{(n)})^n = 0$. -/
@[simp]
theorem seqMatrix_pow_self (x : ℕ → ℤ) (n : ℕ) : (seqMatrix x n) ^ n = 0 := by
  ext i j; exact seqMatrix_pow_apply_eq_zero x n n i j (by omega)

/-- Left Neumann series identity $I + M \sum_{m=0}^{n-1} M^m = \sum_{m=0}^{n-1} M^m$. -/
theorem one_add_seqMatrix_mul_sum_pow (x : ℕ → ℤ) (n : ℕ) :
    1 + seqMatrix x n * (∑ m ∈ Finset.range n, seqMatrix x n ^ m) =
      ∑ m ∈ Finset.range n, seqMatrix x n ^ m := by
  cases n with
  | zero => ext i j; exact Fin.elim0 i
  | succ k =>
    rw [Finset.mul_sum]
    have hpow : ∑ m ∈ Finset.range (k + 1), seqMatrix x (k + 1) * seqMatrix x (k + 1) ^ m =
        ∑ m ∈ Finset.range (k + 1), seqMatrix x (k + 1) ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ ↦ (pow_succ' (seqMatrix x (k + 1)) m).symm
    rw [hpow, Finset.sum_range_succ (fun m ↦ seqMatrix x (k + 1) ^ (m + 1)) k, seqMatrix_pow_self,
      add_zero, Finset.sum_range_succ' (fun m ↦ seqMatrix x (k + 1) ^ m) k, pow_zero,
      add_comm _ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)]

/-- Right Neumann series identity $I + (\sum_{m=0}^{n-1} M^m) M = \sum_{m=0}^{n-1} M^m$. -/
theorem one_add_sum_pow_mul_seqMatrix (x : ℕ → ℤ) (n : ℕ) :
    1 + (∑ m ∈ Finset.range n, seqMatrix x n ^ m) * seqMatrix x n =
      ∑ m ∈ Finset.range n, seqMatrix x n ^ m := by
  cases n with
  | zero => ext i j; exact Fin.elim0 i
  | succ k =>
    rw [Finset.sum_mul]
    have hpow : ∑ m ∈ Finset.range (k + 1), seqMatrix x (k + 1) ^ m * seqMatrix x (k + 1) =
        ∑ m ∈ Finset.range (k + 1), seqMatrix x (k + 1) ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ ↦ (pow_succ (seqMatrix x (k + 1)) m).symm
    rw [hpow, Finset.sum_range_succ (fun m ↦ seqMatrix x (k + 1) ^ (m + 1)) k, seqMatrix_pow_self,
      add_zero, Finset.sum_range_succ' (fun m ↦ seqMatrix x (k + 1) ^ m) k, pow_zero,
      add_comm _ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)]

/-! ### 2. Vector-matrix recurrence relations and explicit weight representations -/

/-- Vector $X = (x_{i+1})_{0 \le i < n} \in \mathbb{R}^n$ (Section 5.2, line 861). -/
def vecX (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : ℝ := (x (i.1 + 1) : ℝ)
@[simp] theorem vecX_apply (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : vecX x n i = (x (i.1 + 1) : ℝ) := rfl

/-- Vector $X^{(2)} = (x_{i+1}^2)_{0 \le i < n} \in \mathbb{R}^n$ (Section 5.2, line 861). -/
def vecXSq (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : ℝ := (x (i.1 + 1) : ℝ) ^ 2
@[simp] theorem vecXSq_apply (x : ℕ → ℤ) (n : ℕ) (i : Fin n) :
    vecXSq x n i = (x (i.1 + 1) : ℝ) ^ 2 := rfl

/-- Vector $P = (p_{i+1})_{0 \le i < n} \in \mathbb{R}^n$ (Section 5.2, line 862). -/
noncomputable def vecP (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : ℝ := seqP x (i.1 + 1)
@[simp] theorem vecP_apply (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : vecP x n i = seqP x (i.1 + 1) := rfl

/-- Vector $Q = (q_{i+1})_{0 \le i < n} \in \mathbb{R}^n$ (Section 5.2, line 862). -/
noncomputable def vecQ (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : ℝ := seqQ x (i.1 + 1)
@[simp] theorem vecQ_apply (x : ℕ → ℤ) (n : ℕ) (i : Fin n) : vecQ x n i = seqQ x (i.1 + 1) := rfl

/-- All-ones vector $\mathbf{1} = (1)_{0 \le i < n} \in \mathbb{R}^n$ (Section 5.2, line 862). -/
def vecOnes (n : ℕ) (_ : Fin n) : ℝ := 1
@[simp] theorem vecOnes_apply (n : ℕ) (i : Fin n) : vecOnes n i = 1 := rfl

private lemma mulVec_seqMatrix_apply (x : ℕ → ℤ) (n : ℕ) (v : ℕ → ℝ) (i : Fin n) :
    ((seqMatrix x n).mulVec (fun j : Fin n ↦ v (j.1 + 1))) i =
      ∑ k ∈ Finset.Ico 1 (i.1 + 1), ((x (i.1 + 1) : ℝ) - (x k : ℝ)) * v k := by
  rw [Matrix.mulVec, dotProduct]
  have hfilter : (∑ j : Fin n, seqMatrix x n i j * v (j.1 + 1)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ((x (i.1 + 1) : ℝ) - (x (j.1 + 1) : ℝ)) * v (j.1 + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seqMatrix_apply]; split_ifs <;> ring
  rw [hfilter]
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j hj
    have : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; ext; omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
    change k - 1 < i.1; omega
  · intro j _; rfl

/-- Matrix recurrence $P = X + M P$ (Section 5.2, line 868). -/
theorem vecP_eq_vecX_add_mulVec (x : ℕ → ℤ) (n : ℕ) :
    vecP x n = vecX x n + (seqMatrix x n).mulVec (vecP x n) := by
  ext i
  simp only [Pi.add_apply, vecP_apply, vecX_apply, seqP_eq x (by omega : 1 ≤ i.1 + 1)]
  exact congr_arg ((x (i.1 + 1) : ℝ) + ·) (mulVec_seqMatrix_apply x n (seqP x) i).symm

/-- Matrix recurrence $Q = X^{(2)} + M (Q + \mathbf{1})$ (Section 5.2, line 868). -/
theorem vecQ_eq_vecXSq_add_mulVec (x : ℕ → ℤ) (n : ℕ) :
    vecQ x n = vecXSq x n + (seqMatrix x n).mulVec (vecQ x n + vecOnes n) := by
  ext i
  simp only [Pi.add_apply, vecQ_apply, vecXSq_apply, seqQ_eq x (by omega : 1 ≤ i.1 + 1)]
  exact congr_arg ((x (i.1 + 1) : ℝ) ^ 2 + ·)
    (mulVec_seqMatrix_apply x n (fun k ↦ seqQ x k + 1) i).symm

private lemma eq_sum_pow_mulVec_of_eq_add_mulVec (x : ℕ → ℤ) (n : ℕ) (w u : Fin n → ℝ)
    (h : w = u + (seqMatrix x n).mulVec w) :
    w = (∑ m ∈ Finset.range n, seqMatrix x n ^ m).mulVec u := by
  set M := seqMatrix x n
  set N := ∑ m ∈ Finset.range n, M ^ m
  have h1 : N.mulVec w = w + (N * M).mulVec w := by
    calc N.mulVec w = (1 + N * M).mulVec w := by rw [one_add_sum_pow_mul_seqMatrix x n]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec w + (N * M).mulVec w :=
          Matrix.add_mulVec 1 (N * M) w
      _ = w + (N * M).mulVec w := by rw [Matrix.one_mulVec]
  have h2 : N.mulVec w = N.mulVec u + (N * M).mulVec w := by
    calc N.mulVec w = N.mulVec (u + M.mulVec w) := by rw [← h]
      _ = N.mulVec u + N.mulVec (M.mulVec w) := Matrix.mulVec_add N u (M.mulVec w)
      _ = N.mulVec u + (N * M).mulVec w := by rw [Matrix.mulVec_mulVec]
  ext i
  have hi1 := congr_fun h1 i
  have hi2 := congr_fun h2 i
  simp only [Pi.add_apply] at hi1 hi2; linarith

/-- Resolved matrix identity $P = (\sum_{m=0}^{n-1} M^m) X$ (Section 5.2, line 874). -/
theorem vecP_eq_sum_pow_mulVec (x : ℕ → ℤ) (n : ℕ) :
    vecP x n = (∑ m ∈ Finset.range n, seqMatrix x n ^ m).mulVec (vecX x n) :=
  eq_sum_pow_mulVec_of_eq_add_mulVec x n (vecP x n) (vecX x n) (vecP_eq_vecX_add_mulVec x n)

/-- Resolved matrix identity $Q = (\sum_{m=0}^{n-1} M^m) (X^{(2)} + \mathbf{1}) - \mathbf{1}$
(Section 5.2, line 874). -/
theorem vecQ_eq_sum_pow_mulVec_sub (x : ℕ → ℤ) (n : ℕ) :
    vecQ x n =
      (∑ m ∈ Finset.range n, seqMatrix x n ^ m).mulVec (vecXSq x n + vecOnes n) - vecOnes n := by
  have h : vecQ x n + vecOnes n =
      (vecXSq x n + vecOnes n) + (seqMatrix x n).mulVec (vecQ x n + vecOnes n) := by
    ext i
    have hi := congr_fun (vecQ_eq_vecXSq_add_mulVec x n) i
    simp only [Pi.add_apply] at hi ⊢; linarith
  have hsol :=
    eq_sum_pow_mulVec_of_eq_add_mulVec x n (vecQ x n + vecOnes n) (vecXSq x n + vecOnes n) h
  ext i
  have hi := congr_fun hsol i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- For $1 \le k \le n$, `weightW x n k` equals entry $(n - 1, k - 1)$ of $\sum_{m=0}^{n-1} M^m$. -/
theorem weightW_of_mem (x : ℕ → ℤ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    weightW x n k =
      (∑ m ∈ Finset.range n, seqMatrix x n ^ m) ⟨n - 1, by omega⟩ ⟨k - 1, by omega⟩ := by
  rw [weightW_def, dite_eq_left ⟨hk1, hkn⟩, Matrix.sum_apply]

private lemma mulVec_sum_pow_last_eq_sum_weightW (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ) :
    ((∑ m ∈ Finset.range n, seqMatrix x n ^ m).mulVec (fun j : Fin n ↦ v (j.1 + 1)))
        ⟨n - 1, by omega⟩ =
      ∑ k ∈ Finset.Icc 1 n, weightW x n k * v k := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h; ext; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _
    rw [weightW_of_mem x (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ n)]; rfl

/-- Explicit weight representation $p_n = \sum_{k=1}^n W_k^{(n)} x_k$ for $n \ge 1$ (line 879). -/
theorem seqP_eq_sum_weightW (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqP x n = ∑ k ∈ Finset.Icc 1 n, weightW x n k * (x k : ℝ) := by
  have hi := congr_fun (vecP_eq_sum_pow_mulVec x n) ⟨n - 1, by omega⟩
  simp only [vecP_apply, Nat.sub_add_cancel hn] at hi
  rw [hi]; exact mulVec_sum_pow_last_eq_sum_weightW x hn (fun k ↦ (x k : ℝ))

/-- Explicit weight representation $q_n = -1 + \sum_{k=1}^n W_k^{(n)} (x_k^2 + 1)$ for $n \ge 1$
(Section 5.2, line 879). -/
theorem seqQ_eq_sum_weightW (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    seqQ x n = -1 + ∑ k ∈ Finset.Icc 1 n, weightW x n k * ((x k : ℝ) ^ 2 + 1) := by
  have hi := congr_fun (vecQ_eq_sum_pow_mulVec_sub x n) ⟨n - 1, by omega⟩
  simp only [vecQ_apply, Pi.sub_apply, vecOnes_apply, Nat.sub_add_cancel hn] at hi
  have hmul := mulVec_sum_pow_last_eq_sum_weightW x hn (fun k ↦ (x k : ℝ) ^ 2 + 1)
  have hvec : (vecXSq x n + vecOnes n) = fun j : Fin n ↦ (x (j.1 + 1) : ℝ) ^ 2 + 1 := by
    ext j; rfl
  rw [hvec, hmul] at hi; linarith

/-- Boundary weight property $W_n^{(n)} = 1$ for $n \ge 1$ (Section 5.2, line 914). -/
@[simp]
theorem weightW_self (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) : weightW x n n = 1 := by
  rw [weightW_def, dite_eq_left ⟨hn, le_rfl⟩]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range m,
      (seqMatrix x (m + 1) ^ (i + 1)) ⟨m + 1 - 1, by omega⟩ ⟨m + 1 - 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ seqMatrix_pow_apply_eq_zero x (m + 1) (i + 1) _ _ (by omega)
  rw [hzero, zero_add, pow_zero, Matrix.one_apply_eq]

/-- Backward recurrence $W_k^{(n)} = \sum_{j=k+1}^n W_j^{(n)} (x_j - x_k)$ for $1 \le k < n$
(Section 5.2, line 917). -/
theorem weightW_eq_sum (x : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    weightW x n k = ∑ j ∈ Finset.Icc (k + 1) n, weightW x n j * ((x j : ℝ) - (x k : ℝ)) := by
  set i0 : Fin n := ⟨n - 1, by omega⟩
  set j0 : Fin n := ⟨k - 1, by omega⟩
  have hN := congr_fun (congr_fun (one_add_sum_pow_mul_seqMatrix x n) i0) j0
  have hij : i0 ≠ j0 := fun h ↦ by have : n - 1 = k - 1 := congr_arg Fin.val h; omega
  simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.mul_apply] at hN
  rw [weightW_of_mem x hk hkn.le, ← hN]
  have hfilter : (∑ r : Fin n, (∑ m ∈ Finset.range n, seqMatrix x n ^ m) i0 r *
        seqMatrix x n r j0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ j0 < r),
        (∑ m ∈ Finset.range n, seqMatrix x n ^ m) i0 r * ((x (r.1 + 1) : ℝ) - (x k : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [seqMatrix_apply]
    have hk_sub : j0.1 + 1 = k := by change k - 1 + 1 = k; omega
    rw [hk_sub]; split_ifs <;> ring
  rw [hfilter]
  refine Finset.sum_bij (fun (r : Fin n) _ ↦ r.1 + 1) ?_ ?_ ?_ ?_
  · intro r hr
    have : k - 1 < r.1 := (Finset.mem_filter.mp hr).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ _ r₂ _ h; ext; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
    change k - 1 < j - 1; omega
  · intro r _
    rw [weightW_of_mem x (by omega : 1 ≤ r.1 + 1) (by omega : r.1 + 1 ≤ n)]; rfl

private lemma seqMatrix_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) (n : ℕ) (i j : Fin n) :
    0 ≤ seqMatrix x n i j := by
  rw [seqMatrix_apply]
  split_ifs with h
  · have hle : (x (j.1 + 1) : ℝ) ≤ (x (i.1 + 1) : ℝ) := by
      exact_mod_cast (hx.lt_of_lt (by omega) (by omega)).le
    linarith
  · exact le_rfl

private lemma seqMatrix_pow_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) (n : ℕ) :
    ∀ (m : ℕ) (i j : Fin n), 0 ≤ ((seqMatrix x n) ^ m) i j
  | 0, i, j => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (seqMatrix_pow_nonneg hx n m i k) (seqMatrix_nonneg hx n k j)

/-- For a trap sequence $x$, all weights $W_k^{(n)}$ are non-negative. -/
theorem IsTrapSeq.weightW_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) (n k : ℕ) :
    0 ≤ weightW x n k := by
  rw [weightW_def]; split_ifs
  · exact Finset.sum_nonneg fun m _ ↦ seqMatrix_pow_nonneg hx n m _ _
  · exact le_rfl

/-- For a trap sequence $x$ and $1 \le k \le n$, $W_k^{(n)} > 0$. -/
theorem IsTrapSeq.weightW_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : 0 < weightW x n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [weightW_self x hk]; exact zero_lt_one
  · rw [weightW_eq_sum x hk hlt]
    have hn_mem : n ∈ Finset.Icc (k + 1) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hle : weightW x n n * ((x n : ℝ) - (x k : ℝ)) ≤
        ∑ j ∈ Finset.Icc (k + 1) n, weightW x n j * ((x j : ℝ) - (x k : ℝ)) := by
      refine Finset.single_le_sum (f := fun j ↦ weightW x n j * ((x j : ℝ) - (x k : ℝ)))
        (fun j hj ↦ ?_) hn_mem
      rw [Finset.mem_Icc] at hj
      have hxj : (x k : ℝ) ≤ (x j : ℝ) := by exact_mod_cast (hx.lt_of_lt hk (by omega)).le
      exact mul_nonneg (hx.weightW_nonneg n j) (sub_nonneg.mpr hxj)
    have hxn : (x k : ℝ) < (x n : ℝ) := by exact_mod_cast hx.lt_of_lt hk hlt
    have hpos : 0 < weightW x n n * ((x n : ℝ) - (x k : ℝ)) := by
      rw [weightW_self x (by omega), one_mul]; linarith
    exact lt_of_lt_of_le hpos hle

/-! ### 3. Barycentric coefficients $\mu_k^{(n)}$, decomposition $a_n = \varepsilon_n + u_n$, and
    relation (15) -/

@[simp] theorem baryMu_zero (x : ℕ → ℤ) (n : ℕ) : baryMu x n 0 = 0 := by
  rw [baryMu_def]; simp

theorem baryMu_of_gt (x : ℕ → ℤ) {n k : ℕ} (h : n < k) : baryMu x n k = 0 := by
  rw [baryMu_def, weightW_of_gt x h]; simp

/-- For a trap sequence $x$, all barycentric coefficients $\mu_k^{(n)}$ are non-negative. -/
theorem IsTrapSeq.baryMu_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) (n k : ℕ) :
    0 ≤ baryMu x n k := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [baryMu_def]
    exact div_nonneg (mul_nonneg (hx.cast_pos hk.1).le (hx.weightW_nonneg n k))
      (hx.seqP_pos (le_trans hk.1 hk.2)).le
  · rw [baryMu_def, weightW_def, dite_eq_right hk, mul_zero, zero_div]

/-- For a trap sequence $x$ and $1 \le k \le n$, $\mu_k^{(n)} > 0$. -/
theorem IsTrapSeq.baryMu_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : 0 < baryMu x n k := by
  rw [baryMu_def]
  exact div_pos (mul_pos (hx.cast_pos hk) (hx.weightW_pos hk hkn))
    (hx.seqP_pos (le_trans hk hkn))

/-- The barycentric weights $\mu_k^{(n)}$ sum to $1$: $\sum_{k=1}^n \mu_k^{(n)} = 1$
(`\eqref{eq:sommemu_nvaut1}`, line 884). -/
theorem sum_baryMu_eq_one {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, baryMu x n k = 1 := by
  simp only [baryMu_def, ← Finset.sum_div]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (x k : ℝ) * weightW x n k = seqP x n := by
    rw [seqP_eq_sum_weightW x hn]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum, div_self (hx.seqP_ne_zero hn)]

/-- Barycentric decomposition $a_n = \varepsilon_n + u_n$ (`\eqref{eq:sommemu_nvaut1}`). -/
theorem seqA_eq_baryEps_add_baryU {x : ℕ → ℤ} (_hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    seqA x n = baryEps x n + baryU x n := by
  rw [seqA_def, baryEps_def, baryU_def]
  simp only [baryMu_def]
  have hmul : ∑ k ∈ Finset.Icc 1 n, (x k : ℝ) * weightW x n k / seqP x n * (x k : ℝ) =
      (∑ k ∈ Finset.Icc 1 n, weightW x n k * (x k : ℝ) ^ 2) / seqP x n := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul, ← add_div]
  congr 1
  rw [seqQ_eq_sum_weightW x hn, add_assoc, ← Finset.sum_add_distrib]
  exact congr_arg (-1 + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Equivalent rearranged decomposition $u_n = a_n - \varepsilon_n$ (Section 5.2, line 900). -/
theorem baryU_eq_seqA_sub_baryEps {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    baryU x n = seqA x n - baryEps x n := by linarith [seqA_eq_baryEps_add_baryU hx hn]

/-- For a trap sequence $x$ and $n \ge 1$, $1 \le \sum_{k=1}^n W_k^{(n)}$. -/
theorem one_le_sum_weightW {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ∑ k ∈ Finset.Icc 1 n, weightW x n k := by
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  calc (1 : ℝ) = weightW x n n := (weightW_self x hn).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 n, weightW x n k :=
      Finset.single_le_sum (fun k _ ↦ hx.weightW_nonneg n k) hn_mem

/-- For a trap sequence $x$ and $n \ge 1$, $\sum_{k=1}^n W_k^{(n)} \le p_n$. -/
theorem sum_weightW_le_seqP {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, weightW x n k ≤ seqP x n := by
  rw [seqP_eq_sum_weightW x hn]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact le_mul_of_one_le_right (hx.weightW_nonneg n k) (hx.one_le_cast (Finset.mem_Icc.mp hk).1)

/-- For a trap sequence $x$ and $n \ge 1$, $0 \le \varepsilon_n$. -/
theorem baryEps_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ baryEps x n := by
  rw [baryEps_def]
  have h1 := one_le_sum_weightW hx hn
  exact div_nonneg (by linarith) (hx.seqP_pos hn).le

/-- For a trap sequence $x$ and $n \ge 1$, $\varepsilon_n \le 1$ (Section 5.2, line 895). -/
theorem baryEps_le_one {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    baryEps x n ≤ 1 := by
  rw [baryEps_def, div_le_iff₀ (hx.seqP_pos hn)]; linarith [sum_weightW_le_seqP hx hn]

/-- For a trap sequence $x$ and $n \ge 1$, $-1 \le \varepsilon_n$ (Section 5.2, line 895). -/
theorem neg_one_le_baryEps {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    -1 ≤ baryEps x n :=
  le_trans (by norm_num : (-1 : ℝ) ≤ 0) (baryEps_nonneg hx hn)

/-- For a trap sequence $x$ and $n \ge 1$, $|\varepsilon_n| \le 1$ (Section 5.2, line 895). -/
theorem abs_baryEps_le_one {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    |baryEps x n| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_baryEps hx hn, baryEps_le_one hx hn⟩

/-- Backward relation $\mu_k = x_k \sum_{j=k+1}^n \mu_j (1 - x_k / x_j)$ for $1 \le k < n$
(`\eqref{eq:relationmu_j}`, line 923). -/
theorem baryMu_eq_sum {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    baryMu x n k =
      (x k : ℝ) * ∑ j ∈ Finset.Icc (k + 1) n, baryMu x n j * (1 - (x k : ℝ) / (x j : ℝ)) := by
  rw [baryMu_def, weightW_eq_sum x hk hkn, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hxj : (x j : ℝ) ≠ 0 := (hx.cast_pos (by omega)).ne'
  rw [baryMu_def]; field_simp [hxj]

/-! ### 4. Tail sums $R_k^{(n)}$, Abel summation, and Lemma 5.2 -/

/-- At $k = 0$, the tail sum $R_0^{(n)} = \sum_{j=1}^n \mu_j^{(n)}$ equals $1$ (line 932). -/
theorem tailR_zero {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    tailR x n 0 = 1 := by rw [tailR_def, zero_add]; exact sum_baryMu_eq_one hx hn

/-- First-difference identity $R_{k-1}^{(n)} - R_k^{(n)} = \mu_k^{(n)}$ for $1 \le k \le n$
(Section 5.2, line 932). -/
theorem tailR_sub_succ (x : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    tailR x n (k - 1) - tailR x n k = baryMu x n k := by
  simp only [tailR_def, Nat.sub_add_cancel hk]
  have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hk_not : k ∉ Finset.Icc (k + 1) n := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hk_not, add_sub_cancel_right]

/-- Equivalent additive form $R_{k-1}^{(n)} = \mu_k^{(n)} + R_k^{(n)}$ for $1 \le k \le n$. -/
theorem tailR_pred_eq_add (x : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    tailR x n (k - 1) = baryMu x n k + tailR x n k := by linarith [tailR_sub_succ x hk hkn]

/-- For a trap sequence $x$, all tail sums $R_k^{(n)}$ are non-negative. -/
theorem IsTrapSeq.tailR_nonneg {x : ℕ → ℤ} (hx : IsTrapSeq x) (n k : ℕ) :
    0 ≤ tailR x n k := Finset.sum_nonneg fun j _ ↦ hx.baryMu_nonneg n j

/-- For a trap sequence $x$ and $k < n$, the tail sum $R_k^{(n)}$ is strictly positive. -/
theorem IsTrapSeq.tailR_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hkn : k < n) :
    0 < tailR x n k := by
  rw [tailR_def]
  have hn_mem : n ∈ Finset.Icc (k + 1) n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  exact lt_of_lt_of_le (hx.baryMu_pos (by omega) le_rfl)
    (Finset.single_le_sum (fun j _ ↦ hx.baryMu_nonneg n j) hn_mem)

/-- For a trap sequence $x$ and $n \ge 1$, every tail sum satisfies $R_k^{(n)} \le 1$. -/
theorem IsTrapSeq.tailR_le_one {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    tailR x n k ≤ 1 := by
  rw [tailR_def, ← sum_baryMu_eq_one hx hn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hx.baryMu_nonneg n j)
  intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega

private lemma sum_sub_mul_eq (R X : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (R (k - 1) - R k) * X k =
      R 0 * X 1 - R m * X (m + 1) + ∑ k ∈ Finset.Icc 1 m, R k * (X (k + 1) - X k) := by
  induction m, hm using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel]; ring

/-- Summation by parts for $u_n$: $u_n = x_1 + \sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k)$
(Section 5.2, line 937). -/
theorem baryU_eq_add_sum_tailR {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    baryU x n =
      (x 1 : ℝ) + ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
  rw [baryU_def]
  have hcongr : ∑ k ∈ Finset.Icc 1 n, baryMu x n k * (x k : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (tailR x n (k - 1) - tailR x n k) * (x k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [tailR_sub_succ x hk.1 hk.2]
  rw [hcongr, sum_sub_mul_eq (tailR x n) (fun k ↦ (x k : ℝ)) hn, tailR_zero hx hn, tailR_self]; ring

/-- Summation by parts for $u_n$ over `Finset.Ico 1 n` (since $R_n^{(n)} = 0$). -/
theorem baryU_eq_add_sum_tailR_Ico {x : ℕ → ℤ} (hx : IsTrapSeq x) {n : ℕ} (hn : 1 ≤ n) :
    baryU x n =
      (x 1 : ℝ) + ∑ k ∈ Finset.Ico 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) := by
  rw [baryU_eq_add_sum_tailR hx hn]; congr 1
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), tailR_self, zero_mul, zero_add]

/-- Asymptotic divergence equivalence $\lim_{n \to \infty} a_n = \infty \iff
\lim_{n \to \infty} u_n = \infty$ (Section 5.2, line 900). -/
theorem tendsto_seqA_atTop_iff_tendsto_baryU_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    Tendsto (seqA x) atTop atTop ↔ Tendsto (baryU x) atTop atTop := by
  simp only [Filter.tendsto_atTop, Filter.eventually_atTop]
  constructor
  · intro h b
    obtain ⟨N, hN⟩ := h (b + 1)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    linarith [hN n (le_of_max_le_left hn), baryEps_le_one hx hn1, baryU_eq_seqA_sub_baryEps hx hn1]
  · intro h b
    obtain ⟨N, hN⟩ := h b
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    linarith [hN n (le_of_max_le_left hn), baryEps_nonneg hx hn1, seqA_eq_baryEps_add_baryU hx hn1]

/-- Asymptotic divergence equivalence $\lim_{n \to \infty} u_n = \infty \iff
\lim_{n \to \infty} \sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k) = \infty$. -/
theorem tendsto_baryU_atTop_iff_tendsto_sum_tailR_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    Tendsto (baryU x) atTop atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)))
        atTop atTop := by
  simp only [Filter.tendsto_atTop, Filter.eventually_atTop]
  constructor
  · intro h b
    obtain ⟨N, hN⟩ := h (b + (x 1 : ℝ))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hU := hN n (le_of_max_le_left hn)
    rw [baryU_eq_add_sum_tailR hx (le_of_max_le_right hn)] at hU; linarith
  · intro h b
    obtain ⟨N, hN⟩ := h (b - (x 1 : ℝ))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    rw [baryU_eq_add_sum_tailR hx (le_of_max_le_right hn)]
    linarith [hN n (le_of_max_le_left hn)]

/-- **Lemma 5.2 (`\label{lemma:5.2}`, line 940)**: $a_n = q_n / p_n \to \infty$ as $n \to \infty$
if and only if $\sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k) \to \infty$ as $n \to \infty$. -/
theorem tendsto_seqA_atTop_iff_tendsto_sum_tailR_atTop {x : ℕ → ℤ} (hx : IsTrapSeq x) :
    Tendsto (seqA x) atTop atTop ↔
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)))
        atTop atTop :=
  (tendsto_seqA_atTop_iff_tendsto_baryU_atTop hx).trans
    (tendsto_baryU_atTop_iff_tendsto_sum_tailR_atTop hx)

/-- If the Abel tail sums $\sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k)$ are uniformly bounded above by
$M$ for all $n \ge 1$, then the sequence $(a_n)_{n \in \mathbb{N}}$ is bounded above. -/
theorem bddAbove_range_seqA_of_sum_tailR_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {M : ℝ}
    (hM : ∀ n ≥ 1, ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤ M) :
    BddAbove (Set.range (seqA x)) := by
  refine ⟨max 0 (1 + (x 1 : ℝ) + M), ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => rw [seqA_def]; simp
  | succ k =>
    have hn1 : 1 ≤ k + 1 := Nat.succ_pos k
    refine le_max_of_le_right ?_
    rw [seqA_eq_baryEps_add_baryU hx hn1, baryU_eq_add_sum_tailR hx hn1]
    linarith [baryEps_le_one hx hn1, hM (k + 1) hn1]

/-- If the Abel tail sums $\sum_{k=1}^n R_k^{(n)} (x_{k+1} - x_k)$ are uniformly bounded above by
$M$ for all $n \ge 1$, then $a_n$ does not diverge to $+\infty$. -/
theorem not_tendsto_seqA_atTop_of_sum_tailR_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {M : ℝ}
    (hM : ∀ n ≥ 1, ∑ k ∈ Finset.Icc 1 n, tailR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤ M) :
    ¬ Tendsto (seqA x) atTop atTop := by
  rw [tendsto_seqA_atTop_iff_tendsto_sum_tailR_atTop hx]
  simp only [Filter.tendsto_atTop, Filter.eventually_atTop]
  intro h
  obtain ⟨N, hN⟩ := h (M + 1)
  linarith [hN (max N 1) (le_max_left N 1), hM (max N 1) (le_max_right N 1)]

/-! ### 5. Section 5.4 inequalities (20)–(22): two-sided product bounds on $R_k^{(n)}$ -/

/-- Lower bound in equation (20) (Section 5.4, line 1188): for $1 \le k < n$,
$x_k (1 - x_k / x_{k+1}) R_k^{(n)} \le \mu_k^{(n)}$. -/
theorem cast_mul_one_sub_div_mul_tailR_le_baryMu {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (x k : ℝ) * (1 - (x k : ℝ) / (x (k + 1) : ℝ)) * tailR x n k ≤ baryMu x n k := by
  rw [baryMu_eq_sum hx hk hkn, tailR_def, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (hx.cast_pos hk).le
  rw [Finset.mem_Icc] at hj
  rw [mul_comm _ (baryMu x n j)]
  refine mul_le_mul_of_nonneg_left ?_ (hx.baryMu_nonneg n j)
  have hle : (x (k + 1) : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx.le_of_le (by omega) hj.1
  have hdiv : (x k : ℝ) / (x j : ℝ) ≤ (x k : ℝ) / (x (k + 1) : ℝ) :=
    div_le_div_of_nonneg_left (hx.cast_pos hk).le (hx.cast_pos (by omega)) hle
  linarith

/-- Upper bound in equation (20) (Section 5.4, line 1188): for $1 \le k < n$,
$\mu_k^{(n)} \le x_k R_k^{(n)}$. -/
theorem baryMu_le_cast_mul_tailR {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) : baryMu x n k ≤ (x k : ℝ) * tailR x n k := by
  rw [baryMu_eq_sum hx hk hkn, tailR_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (hx.cast_pos hk).le
  rw [Finset.mem_Icc] at hj
  have hdiv : 0 ≤ (x k : ℝ) / (x j : ℝ) :=
    div_nonneg (hx.cast_pos hk).le (hx.cast_pos (by omega)).le
  exact mul_le_of_le_one_right (hx.baryMu_nonneg n j) (by linarith)

/-- Lower bound in equation (21) (Section 5.4, line 1192): for $1 \le k < n$,
$R_{k-1}^{(n)} / (1 + x_k) \le R_k^{(n)}$. -/
theorem div_one_add_cast_le_tailR {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) : tailR x n (k - 1) / (1 + (x k : ℝ)) ≤ tailR x n k := by
  have hpos : (0 : ℝ) < 1 + (x k : ℝ) := by linarith [hx.cast_pos hk]
  rw [div_le_iff₀ hpos, tailR_pred_eq_add x hk hkn.le]
  linarith [baryMu_le_cast_mul_tailR hx hk hkn]

private lemma one_add_cast_mul_one_sub_div_pos {x : ℕ → ℤ} (hx : IsTrapSeq x) {k : ℕ}
    (hk : 1 ≤ k) :
    (0 : ℝ) < 1 + (x k : ℝ) * (1 - (x k : ℝ) / (x (k + 1) : ℝ)) := by
  have hxk : (0 : ℝ) < (x k : ℝ) := hx.cast_pos hk
  have hxk1 : (0 : ℝ) < (x (k + 1) : ℝ) := hx.cast_pos (by omega)
  have hlt : (x k : ℝ) < (x (k + 1) : ℝ) := by exact_mod_cast hx.2 k hk
  have hdiv : (x k : ℝ) / (x (k + 1) : ℝ) < 1 := (div_lt_one hxk1).mpr hlt
  nlinarith

/-- Upper bound in equation (21) (Section 5.4, line 1192): for $1 \le k < n$,
$R_k^{(n)} \le R_{k-1}^{(n)} / (1 + x_k (1 - x_k / x_{k+1}))$. -/
theorem tailR_le_div_one_add {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    tailR x n k ≤
      tailR x n (k - 1) / (1 + (x k : ℝ) * (1 - (x k : ℝ) / (x (k + 1) : ℝ))) := by
  rw [le_div_iff₀ (one_add_cast_mul_one_sub_div_pos hx hk), tailR_pred_eq_add x hk hkn.le]
  linarith [cast_mul_one_sub_div_mul_tailR_le_baryMu hx hk hkn]

/-- Lower product bound in equation (22) (`\eqref{eq:boundR_k}`, line 1199): for all $k < n$,
$\prod_{r=1}^k \frac{1}{1 + x_r} \le R_k^{(n)}$. -/
theorem prod_inv_one_add_le_tailR {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hkn : k < n) :
    ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ))) ≤ tailR x n k := by
  induction k with
  | zero => rw [tailR_zero hx (by omega)]; simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert hnot]
    have hpos : (0 : ℝ) < 1 + (x (k + 1) : ℝ) := by linarith [hx.cast_pos (by omega : 1 ≤ k + 1)]
    have hstep := div_one_add_cast_le_tailR hx (by omega : 1 ≤ k + 1) hkn
    simp only [Nat.add_sub_cancel] at hstep
    calc (1 / (1 + (x (k + 1) : ℝ))) * ∏ r ∈ Finset.Icc 1 k, (1 / (1 + (x r : ℝ)))
        ≤ (1 / (1 + (x (k + 1) : ℝ))) * tailR x n k :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = tailR x n k / (1 + (x (k + 1) : ℝ)) := one_div_mul_eq_div _ _
      _ ≤ tailR x n (k + 1) := hstep

/-- Upper product bound in equation (22) (`\eqref{eq:boundR_k}`, line 1199): for $1 \le n$ and
$k \le n$, $R_k^{(n)} \le \prod_{r=1}^k \frac{1}{1 + x_r (1 - x_r / x_{r+1})}$. -/
theorem tailR_le_prod_inv {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    tailR x n k ≤
      ∏ r ∈ Finset.Icc 1 k,
        (1 / (1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ)))) := by
  induction k with
  | zero => rw [tailR_zero hx hn]; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hkn with heq | hlt
    · rw [heq, tailR_self]
      refine Finset.prod_nonneg fun r hr ↦ ?_
      have hpos := one_add_cast_mul_one_sub_div_pos hx (Finset.mem_Icc.mp hr).1
      positivity
    · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot]
      have hpos := one_add_cast_mul_one_sub_div_pos hx (by omega : 1 ≤ k + 1)
      have hstep := tailR_le_div_one_add hx (by omega : 1 ≤ k + 1) hlt
      simp only [Nat.add_sub_cancel] at hstep
      calc tailR x n (k + 1)
          ≤ tailR x n k /
              (1 + (x (k + 1) : ℝ) * (1 - (x (k + 1) : ℝ) / (x (k + 2) : ℝ))) := hstep
        _ = (1 / (1 + (x (k + 1) : ℝ) * (1 - (x (k + 1) : ℝ) / (x (k + 2) : ℝ)))) *
              tailR x n k := (one_div_mul_eq_div _ _).symm
        _ ≤ (1 / (1 + (x (k + 1) : ℝ) * (1 - (x (k + 1) : ℝ) / (x (k + 2) : ℝ)))) *
              ∏ r ∈ Finset.Icc 1 k,
                (1 / (1 + (x r : ℝ) * (1 - (x r : ℝ) / (x (r + 1) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)

end Papers.arxiv_2509_03697
