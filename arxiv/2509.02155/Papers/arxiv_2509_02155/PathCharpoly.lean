module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2509_02155.Defs

/-!
# ABS Characteristic Polynomial of Path Graphs

Formalizes the closed-form recurrence expression for the atom--bond sum-connectivity ($ABS$)
characteristic polynomial $\phi(P_n : \mu) = \det(\mu I_n - \tilde{A}(P_n))$ of the path graph
$P_n$ (`SimpleGraph.pathGraph n`) for $n \ge 5$, proved under standard Lean axioms.

1. **Interior tridiagonal polynomial $\varOmega_m$ (`pathInteriorPoly`)**: defined by the
   three-term recurrence $\varOmega_0 = 1$, $\varOmega_1 = X$,
   $\varOmega_{m+2} = X \varOmega_{m+1} - \frac{1}{2} \varOmega_m$, and identified with the
   characteristic polynomial of the uniformly weighted path matrix
   $\sqrt{1/2} \, A(P_m)$ (`charpoly_scaled_pathGraph`).
2. **General symmetric tridiagonal characteristic polynomial recurrence**: Laplace cofactor
   expansion at index `0` and reversal invariance via `Fin.revPerm`.
3. **Vertex degrees and $ABS$ matrix of $P_n$**: endpoint degrees equal `1`, interior degrees
   equal `2`, terminal edges carry $ABS$ weight $\sqrt{1/3}$, and interior edges carry $ABS$
   weight $\sqrt{1/2}$.
4. **$ABS$ characteristic polynomial of $P_n$ (`n ≥ 5`)**:
   $\phi(P_n : \mu) = \mu^2 \varOmega_{n-2} - \frac{2}{3} \mu \varOmega_{n-3}
   + \frac{1}{9} \varOmega_{n-4}$, together with real evaluation and the explicit specialization
   at $n = 5$.

## Main declarations

- `Papers.arxiv_2509_02155.pathInteriorPoly`,
  `Papers.arxiv_2509_02155.pathInteriorPoly_zero`,
  `Papers.arxiv_2509_02155.pathInteriorPoly_one`,
  `Papers.arxiv_2509_02155.pathInteriorPoly_two`,
  `Papers.arxiv_2509_02155.pathInteriorPoly_add_two`,
  `Papers.arxiv_2509_02155.pathInteriorPoly_recurrence`,
  `Papers.arxiv_2509_02155.charpoly_scaled_pathGraph`.
- `Papers.arxiv_2509_02155.degree_pathGraph_zero`,
  `Papers.arxiv_2509_02155.degree_pathGraph_last`,
  `Papers.arxiv_2509_02155.degree_pathGraph_interior`,
  `Papers.arxiv_2509_02155.absMatrix_pathGraph_apply`.
- `Papers.arxiv_2509_02155.absCharpoly_pathGraph`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_pathGraph`,
  `Papers.arxiv_2509_02155.absCharpoly_pathGraph_five`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 2,
lines 306--476):
- Interior determinant sequence $\varOmega_m = \det(C_m)$ (lines 308--309, 334--344):
  `pathInteriorPoly`, `pathInteriorPoly_two`, `pathInteriorPoly_recurrence`,
  `charpoly_scaled_pathGraph`.
- Path-graph $ABS$ matrix $\tilde{A}(P_n)$ (lines 312--322): `degree_pathGraph_zero`,
  `degree_pathGraph_last`, `degree_pathGraph_interior`, `absMatrix_pathGraph_apply`.
- Theorem `\label{13}` (lines 306--310, proof lines 311--476): `absCharpoly_pathGraph`,
  `eval_absCharpoly_pathGraph`, `absCharpoly_pathGraph_five`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_02155

open SimpleGraph

/-! ### 1. Symmetric Tridiagonal Characteristic Polynomial Recurrence -/

/-- Internal symmetric tridiagonal `n × n` real matrix with super/subdiagonal weights `w k` on
edges `(k, k + 1)` and zero diagonal. -/
private noncomputable def symTridiag (w : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then w i.val
    else if j.val + 1 = i.val then w j.val
    else 0

private lemma symTridiag_congr {w₁ w₂ : ℕ → ℝ} {n : ℕ}
    (hw : ∀ k, k + 1 < n → w₁ k = w₂ k) :
    symTridiag w₁ n = symTridiag w₂ n := by
  ext i j
  simp only [symTridiag, Matrix.of_apply]
  split_ifs with h1 h2
  · exact hw i.val (h1 ▸ j.isLt)
  · exact hw j.val (h2 ▸ i.isLt)
  · rfl

private lemma charpoly_symTridiag_zero (w : ℕ → ℝ) :
    (symTridiag w 0).charpoly = 1 :=
  Matrix.charpoly_isEmpty

private lemma charpoly_symTridiag_one (w : ℕ → ℝ) :
    (symTridiag w 1).charpoly = Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  simp [symTridiag]

private lemma charmatrix_symTridiag_submatrix_succ (w : ℕ → ℝ) (n : ℕ) :
    (symTridiag w (n + 1)).charmatrix.submatrix Fin.succ Fin.succ =
      (symTridiag (fun k ↦ w (k + 1)) n).charmatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix_apply_eq, symTridiag]
  · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
    simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ hne,
      Matrix.charmatrix_apply_ne _ _ _ hij, symTridiag, Matrix.of_apply, Fin.val_succ]
    simp

private lemma charpoly_symTridiag_add_two (w : ℕ → ℝ) (n : ℕ) :
    (symTridiag w (n + 2)).charpoly =
      Polynomial.X * (symTridiag (fun k ↦ w (k + 1)) (n + 1)).charpoly -
        Polynomial.C (w 0 ^ 2) * (symTridiag (fun k ↦ w (k + 2)) n).charpoly := by
  set M := (symTridiag w (n + 2)).charmatrix with hM
  have hM00 : M 0 0 = Polynomial.X := by
    simp [hM, Matrix.charmatrix_apply_eq, symTridiag]
  have hM01 : M 0 (Fin.succ 0) = -Polynomial.C (w 0) := by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero 0).symm]
    simp [symTridiag]
  have hM10 : M (Fin.succ 0) 0 = -Polynomial.C (w 0) := by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero 0)]
    simp [symTridiag]
  have hM0_tail : ∀ j : Fin n, M 0 j.succ.succ = 0 := fun j ↦ by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm]
    simp [symTridiag]
  have hM_tail0 : ∀ i : Fin n, M i.succ.succ 0 = 0 := fun i ↦ by
    rw [hM, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _)]
    simp [symTridiag]
  have hminor0 : (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      (symTridiag (fun k ↦ w (k + 1)) (n + 1)).charpoly := by
    rw [show (0 : Fin (n + 2)).succAbove = Fin.succ from funext Fin.zero_succAbove, hM,
      charmatrix_symTridiag_submatrix_succ w (n + 1), Matrix.charpoly]
  have hminor1 : (M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det =
      -Polynomial.C (w 0) * (symTridiag (fun k ↦ w (k + 2)) n).charpoly := by
    set B := M.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    have hB00 : B 0 0 = -Polynomial.C (w 0) := by simpa [B] using hM10
    have hBtail : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by simpa [B] using hM_tail0 i
    have hBsub : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
        (symTridiag (fun k ↦ w (k + 2)) n).charmatrix := by
      rw [show B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
          (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ by ext i j; simp [B], hM,
        charmatrix_symTridiag_submatrix_succ w (n + 1),
        charmatrix_symTridiag_submatrix_succ (fun k ↦ w (k + 1)) n]
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [hBtail i], add_zero, Fin.val_zero, pow_zero,
      one_mul, hB00, hBsub, Matrix.charpoly]
  rw [Matrix.charpoly, ← hM, Matrix.det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ ↦ by simp [hM0_tail j], add_zero, Fin.val_zero, pow_zero, one_mul,
    hM00, hminor0, Fin.val_succ, Fin.val_zero, pow_one, hM01, hminor1, sq, map_mul]
  ring

private lemma reindex_revPerm_symTridiag (w : ℕ → ℝ) (n : ℕ) :
    Matrix.reindex Fin.revPerm Fin.revPerm (symTridiag w n) =
      symTridiag (fun k ↦ w (n - 2 - k)) n := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  change symTridiag w n i.rev j.rev = symTridiag (fun k ↦ w (n - 2 - k)) n i j
  simp only [symTridiag, Matrix.of_apply, Fin.val_rev]
  by_cases h1 : i.val + 1 = j.val
  · have hr1 : ¬ (n - (i.val + 1) + 1 = n - (j.val + 1)) := by omega
    have hr2 : n - (j.val + 1) + 1 = n - (i.val + 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1,
      ite_eq_left_iff.mpr fun h ↦ absurd hr2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    congr 1
    omega
  · by_cases h2 : j.val + 1 = i.val
    · have hr1 : n - (i.val + 1) + 1 = n - (j.val + 1) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      congr 1
      omega
    · have hr1 : ¬ (n - (i.val + 1) + 1 = n - (j.val + 1)) := by omega
      have hr2 : ¬ (n - (j.val + 1) + 1 = n - (i.val + 1)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hr2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private lemma charpoly_symTridiag_rev (w : ℕ → ℝ) (n : ℕ) :
    (symTridiag w n).charpoly = (symTridiag (fun k ↦ w (n - 2 - k)) n).charpoly := by
  rw [← reindex_revPerm_symTridiag, Matrix.charpoly_reindex]

/-! ### 2. Interior Tridiagonal Polynomial $\varOmega_m$ -/

/-- The interior path-determinant polynomial sequence $\varOmega_m(\mu)$ defined by
$\varOmega_0 = 1$, $\varOmega_1 = X$, and
$\varOmega_{m+2} = X \varOmega_{m+1} - \frac{1}{2} \varOmega_m$. -/
noncomputable def pathInteriorPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 =>
    Polynomial.X * pathInteriorPoly (m + 1) - Polynomial.C (1 / 2 : ℝ) * pathInteriorPoly m

/-- Base value $\varOmega_0 = 1$ of `pathInteriorPoly`. -/
@[simp]
theorem pathInteriorPoly_zero : pathInteriorPoly 0 = 1 := by rfl

/-- Base value $\varOmega_1 = X$ of `pathInteriorPoly`. -/
@[simp]
theorem pathInteriorPoly_one : pathInteriorPoly 1 = Polynomial.X := by rfl

/-- Defining three-term recurrence step for `pathInteriorPoly (m + 2)`. -/
@[simp]
theorem pathInteriorPoly_add_two (m : ℕ) :
    pathInteriorPoly (m + 2) =
      Polynomial.X * pathInteriorPoly (m + 1) -
        Polynomial.C (1 / 2 : ℝ) * pathInteriorPoly m := by
  rfl

/-- Explicit second polynomial $\varOmega_2 = X^2 - \frac{1}{2}$ in the interior path-determinant
sequence. -/
theorem pathInteriorPoly_two :
    pathInteriorPoly 2 = Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  change Polynomial.X * pathInteriorPoly 1 - Polynomial.C (1 / 2 : ℝ) * pathInteriorPoly 0 = _
  rw [pathInteriorPoly_one, pathInteriorPoly_zero, sq, mul_one]

/-- Three-term recurrence $\varOmega_m = X \varOmega_{m-1} - \frac{1}{2} \varOmega_{m-2}$ for all
`3 ≤ m`. -/
theorem pathInteriorPoly_recurrence {m : ℕ} (hm : 3 ≤ m) :
    pathInteriorPoly m =
      Polynomial.X * pathInteriorPoly (m - 1) -
        Polynomial.C (1 / 2 : ℝ) * pathInteriorPoly (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change pathInteriorPoly ((k + 1) + 2) =
    Polynomial.X * pathInteriorPoly (k + 2) - Polynomial.C (1 / 2 : ℝ) * pathInteriorPoly (k + 1)
  exact pathInteriorPoly_add_two (k + 1)

private lemma charpoly_symTridiag_const_sqrt_half (m : ℕ) :
    (symTridiag (fun _ ↦ Real.sqrt (1 / 2 : ℝ)) m).charpoly = pathInteriorPoly m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [charpoly_symTridiag_zero, pathInteriorPoly_zero]
  | one => rw [charpoly_symTridiag_one, pathInteriorPoly_one]
  | more k ih0 ih1 =>
    rw [charpoly_symTridiag_add_two, ih1, ih0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
      pathInteriorPoly_add_two]

/-- The characteristic polynomial $\det(\mu I_m - \sqrt{1/2} \, A(P_m))$ of the uniformly scaled
path adjacency matrix $C_m$ equals `pathInteriorPoly m`. -/
theorem charpoly_scaled_pathGraph (m : ℕ) :
    (Real.sqrt (1 / 2 : ℝ) • (SimpleGraph.pathGraph m).adjMatrix ℝ).charpoly =
      pathInteriorPoly m := by
  suffices hmat :
      Real.sqrt (1 / 2 : ℝ) • (SimpleGraph.pathGraph m).adjMatrix ℝ =
        symTridiag (fun _ ↦ Real.sqrt (1 / 2 : ℝ)) m by
    rw [hmat, charpoly_symTridiag_const_sqrt_half]
  ext i j
  simp only [Matrix.smul_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
    symTridiag, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]

/-! ### 3. Vertex Degrees and $ABS$ Matrix of `SimpleGraph.pathGraph n` -/

/-- For `2 ≤ n`, the initial endpoint vertex `0` of `SimpleGraph.pathGraph n` has degree `1`. -/
theorem degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  have hnbhd : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, Finset.card_singleton]

/-- For `2 ≤ n`, the terminal endpoint vertex `n - 1` of `SimpleGraph.pathGraph n` has degree
`1`. -/
theorem degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  have hnbhd :
      (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext j
    have hj := j.isLt
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, Finset.card_singleton]

/-- Every strictly interior vertex `i` of `SimpleGraph.pathGraph n` (`0 < i.val` and
`i.val + 1 < n`) has degree `2`. -/
theorem degree_pathGraph_interior {n : ℕ} {i : Fin n} (hi₀ : 0 < i.val) (hi₁ : i.val + 1 < n) :
    (SimpleGraph.pathGraph n).degree i = 2 := by
  have hnbhd :
      (SimpleGraph.pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, hi₁⟩} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, hi₁⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, Finset.card_pair hne]

private lemma absWeight_one_two : absWeight 1 2 = Real.sqrt (1 / 3 : ℝ) := by
  rw [absWeight_def]
  norm_num

private lemma absWeight_two_one : absWeight 2 1 = Real.sqrt (1 / 3 : ℝ) := by
  rw [absWeight_comm, absWeight_one_two]

private lemma absWeight_two_two : absWeight 2 2 = Real.sqrt (1 / 2 : ℝ) := by
  rw [absWeight_self]
  norm_num

private lemma absWeight_pathGraph_succ {n : ℕ} (hn : 4 ≤ n) {i j : Fin n}
    (hij : i.val + 1 = j.val) :
    absWeight ((SimpleGraph.pathGraph n).degree i) ((SimpleGraph.pathGraph n).degree j) =
      if i.val = 0 ∨ i.val + 2 = n then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ) := by
  have hj_lt := j.isLt
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hi0) h]
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hj_deg : (SimpleGraph.pathGraph n).degree j = 2 :=
      degree_pathGraph_interior (by omega) (by omega)
    rw [hi_eq, degree_pathGraph_zero (by omega), hj_deg]
    simp only [Nat.cast_one, Nat.cast_ofNat, absWeight_one_two]
  · by_cases hi_end : i.val + 2 = n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hi_end) h]
      have hi_deg : (SimpleGraph.pathGraph n).degree i = 2 :=
        degree_pathGraph_interior (by omega) (by omega)
      have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_deg, hj_eq, degree_pathGraph_last (by omega)]
      simp only [Nat.cast_ofNat, Nat.cast_one, absWeight_two_one]
    · have hi_deg : (SimpleGraph.pathGraph n).degree i = 2 :=
        degree_pathGraph_interior (by omega) (by omega)
      have hj_deg : (SimpleGraph.pathGraph n).degree j = 2 :=
        degree_pathGraph_interior (by omega) (by omega)
      have hcond : ¬ (i.val = 0 ∨ i.val + 2 = n) := by omega
      rw [hi_deg, hj_deg, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      simp only [Nat.cast_ofNat, absWeight_two_two]

/-- Entrywise formula for the $ABS$ matrix $\tilde{A}(P_n)$ of `SimpleGraph.pathGraph n` (`5 ≤ n`):
edges incident to either endpoint `0` or `n - 1` have weight $\sqrt{1/3}$, interior edges have
weight $\sqrt{1/2}$, and non-edges have entry `0`. -/
theorem absMatrix_pathGraph_apply {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    absMatrix (SimpleGraph.pathGraph n) i j =
      if (SimpleGraph.pathGraph n).Adj i j then
        if i.val = 0 ∨ j.val = 0 ∨ i.val + 1 = n ∨ j.val + 1 = n then
          Real.sqrt (1 / 3 : ℝ)
        else
          Real.sqrt (1 / 2 : ℝ)
      else 0 := by
  rw [absMatrix_apply]
  by_cases hadj : (SimpleGraph.pathGraph n).Adj i j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
    · rw [absWeight_pathGraph_succ (by omega) h1]
      split_ifs <;> first | rfl | omega
    · rw [absWeight_comm, absWeight_pathGraph_succ (by omega) h2]
      split_ifs <;> first | rfl | omega
  · simp [hadj]

private lemma absMatrix_pathGraph_eq_symTridiag {n : ℕ} (hn : 5 ≤ n) :
    absMatrix (SimpleGraph.pathGraph n) =
      symTridiag
        (fun k ↦
          if k = 0 ∨ k + 2 = n then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
        n := by
  ext i j
  rw [absMatrix_apply]
  simp only [SimpleGraph.pathGraph_adj, symTridiag, Matrix.of_apply]
  by_cases h1 : i.val + 1 = j.val
  · simp only [h1, true_or, ↓reduceIte]
    exact absWeight_pathGraph_succ (by omega) h1
  · by_cases h2 : j.val + 1 = i.val
    · simp only [h1, h2, or_true, ↓reduceIte]
      rw [absWeight_comm]
      exact absWeight_pathGraph_succ (by omega) h2
    · simp [h1, h2]

/-! ### 4. $ABS$ Characteristic Polynomial of `SimpleGraph.pathGraph n` -/

/-- Characteristic polynomial of the right-bordered tridiagonal matrix of size `d + 2`, whose
edges carry weight $\sqrt{1/2}$ except for the final edge `(d, d + 1)` of weight $\sqrt{1/3}$. -/
private lemma charpoly_symTridiag_rightBorder (d : ℕ) :
    (symTridiag
      (fun k ↦ if k + 2 = d + 2 then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
      (d + 2)).charpoly =
      Polynomial.X * pathInteriorPoly (d + 1) -
        Polynomial.C (1 / 3 : ℝ) * pathInteriorPoly d := by
  rw [charpoly_symTridiag_rev]
  have hcongr :
      symTridiag
        (fun k ↦
          if d + 2 - 2 - k + 2 = d + 2 then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
        (d + 2) =
      symTridiag (fun k ↦ if k = 0 then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
        (d + 2) := by
    refine symTridiag_congr fun k hk ↦ ?_
    split_ifs <;> first | rfl | omega
  rw [hcongr, charpoly_symTridiag_add_two]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, OfNat.ofNat_ne_zero]
  rw [charpoly_symTridiag_const_sqrt_half (d + 1), charpoly_symTridiag_const_sqrt_half d,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- For every `n ≥ 5`, the $ABS$ characteristic polynomial of the path graph
`SimpleGraph.pathGraph n` satisfies
$\phi(P_n : X) = X^2 \varOmega_{n-2} - \frac{2}{3} X \varOmega_{n-3}
+ \frac{1}{9} \varOmega_{n-4}$. -/
theorem absCharpoly_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    absCharpoly (SimpleGraph.pathGraph n) =
      Polynomial.X ^ 2 * pathInteriorPoly (n - 2) -
        Polynomial.C (2 / 3 : ℝ) * Polynomial.X * pathInteriorPoly (n - 3) +
        Polynomial.C (1 / 9 : ℝ) * pathInteriorPoly (n - 4) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [absCharpoly_def, absMatrix_pathGraph_eq_symTridiag (by omega : 5 ≤ d + 5),
    show d + 5 - 2 = d + 3 by omega, show d + 5 - 3 = d + 2 by omega,
    show d + 5 - 4 = d + 1 by omega]
  change (symTridiag _ ((d + 3) + 2)).charpoly = _
  rw [charpoly_symTridiag_add_two]
  have hw0 :
      (if (0 : ℕ) = 0 ∨ 0 + 2 = d + 5 then Real.sqrt (1 / 3 : ℝ)
        else Real.sqrt (1 / 2 : ℝ)) ^ 2 = (1 / 3 : ℝ) := by
    simp only [true_or, ↓reduceIte]
    exact Real.sq_sqrt (by norm_num)
  have hshift1 :
      symTridiag
        (fun k ↦ if k + 1 = 0 ∨ k + 1 + 2 = d + 5 then Real.sqrt (1 / 3 : ℝ)
          else Real.sqrt (1 / 2 : ℝ))
        (d + 3 + 1) =
      symTridiag
        (fun k ↦ if k + 2 = (d + 2) + 2 then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
        ((d + 2) + 2) :=
    symTridiag_congr fun _ _ ↦ ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hshift2 :
      symTridiag
        (fun k ↦ if k + 2 = 0 ∨ k + 2 + 2 = d + 5 then Real.sqrt (1 / 3 : ℝ)
          else Real.sqrt (1 / 2 : ℝ))
        (d + 3) =
      symTridiag
        (fun k ↦ if k + 2 = (d + 1) + 2 then Real.sqrt (1 / 3 : ℝ) else Real.sqrt (1 / 2 : ℝ))
        ((d + 1) + 2) :=
    symTridiag_congr fun _ _ ↦ ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hc23 : Polynomial.C (2 / 3 : ℝ) = 2 * Polynomial.C (1 / 3 : ℝ) := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
    norm_num
  have hc19 :
      Polynomial.C (1 / 9 : ℝ) = Polynomial.C (1 / 3 : ℝ) * Polynomial.C (1 / 3 : ℝ) := by
    rw [← Polynomial.C_mul]
    norm_num
  rw [hw0, hshift1, hshift2, charpoly_symTridiag_rightBorder (d + 2),
    charpoly_symTridiag_rightBorder (d + 1), hc23, hc19]
  ring

/-- Real evaluation form of `absCharpoly_pathGraph`: for every `n ≥ 5` and `μ : ℝ`,
$\phi(P_n : \mu) = \mu^2 \varOmega_{n-2}(\mu) - \frac{2}{3} \mu \varOmega_{n-3}(\mu)
+ \frac{1}{9} \varOmega_{n-4}(\mu)$. -/
theorem eval_absCharpoly_pathGraph {n : ℕ} (hn : 5 ≤ n) (μ : ℝ) :
    (absCharpoly (SimpleGraph.pathGraph n)).eval μ =
      μ ^ 2 * (pathInteriorPoly (n - 2)).eval μ -
        (2 / 3 : ℝ) * μ * (pathInteriorPoly (n - 3)).eval μ +
        (1 / 9 : ℝ) * (pathInteriorPoly (n - 4)).eval μ := by
  rw [absCharpoly_pathGraph hn]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Explicit $ABS$ characteristic polynomial of the 5-vertex path graph `SimpleGraph.pathGraph 5`:
$\phi(P_5 : X) = X^5 - \frac{5}{3} X^3 + \frac{4}{9} X$. -/
theorem absCharpoly_pathGraph_five :
    absCharpoly (SimpleGraph.pathGraph 5) =
      Polynomial.X ^ 5 - Polynomial.C (5 / 3 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (4 / 9 : ℝ) * Polynomial.X := by
  have h3 : pathInteriorPoly 3 = Polynomial.X ^ 3 - Polynomial.X := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pathInteriorPoly_add_two, pathInteriorPoly_two,
      pathInteriorPoly_one]
    have htwo : (2 : ℝ[X]) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
      norm_num
    linear_combination -Polynomial.X * htwo
  rw [absCharpoly_pathGraph (le_refl 5), show 5 - 2 = 3 from rfl, show 5 - 3 = 2 from rfl,
    show 5 - 4 = 1 from rfl, h3, pathInteriorPoly_two, pathInteriorPoly_one]
  have hc53 : Polynomial.C (5 / 3 : ℝ) = 1 + Polynomial.C (2 / 3 : ℝ) := by
    rw [← Polynomial.C_1, ← Polynomial.C_add]
    norm_num
  have hc49 :
      Polynomial.C (4 / 9 : ℝ) =
        Polynomial.C (2 / 3 : ℝ) * Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 9 : ℝ) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_add]
    norm_num
  rw [hc53, hc49]
  ring

end Papers.arxiv_2509_02155
