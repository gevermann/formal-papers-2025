module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2502_08304.Defs
public import Papers.arxiv_2502_08304.Energy
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
import PaperLib.LinearAlgebra.TraceNorm.DaySo
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Euler-Sombor Energy Bound for Path Graphs and Non-Vacuity Witnesses

This module formalizes the path-graph Euler-Sombor energy upper bound (Theorem 4.8) from Section 4
of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`), together with concrete intended-domain non-vacuity witnesses for regular,
complete bipartite, and path graphs.

## Main declarations

* `Papers.arxiv_2502_08304.esEnergy_pathGraph_le`: upper bound
  $E_{ES}(P_n) \le \sqrt{12}\,E(P_n) + 2(\sqrt{7} - \sqrt{12})$ for all $n \ge 4$.
* `Papers.arxiv_2502_08304.witness_regular_connected_esEnergy`: witness on $K_3$.
* `Papers.arxiv_2502_08304.witness_bipartite_complete_fin_two_two`: witness on $K_{2,2}$.
* `Papers.arxiv_2502_08304.witness_pathGraph_four`: witness on $P_4$.

## Source correspondence

* `main.tex`, lines 418–456 (Theorem 4.8).
* Mathematical proof note: in `main.tex` lines 450–455, the preprint's proof applies Lemma 4.7
  directly to the perturbation $\alpha B$ ($\alpha = \sqrt{7} - \sqrt{12} < 0$), which by the
  triangle inequality would yield the weaker upper bound $\sqrt{12}\,E(P_n) + 4(\sqrt{12}-\sqrt{7})$
  because $\sum_i |\nu_i(\alpha B)| = 4(\sqrt{12} - \sqrt{7}) > 0$. The formalization proves the
  actual stated theorem $E_{ES}(P_n) \le \sqrt{12}\,E(P_n) + 2(\sqrt{7} - \sqrt{12})$ directly via
  variational trace duality against $Q = \mathrm{sgn}(ES(P_n))$ and the quartic polynomial minorant
  $|t| \ge t^2 / 3 - 4 t^4 / 729$.

## Formalization Notes

None in this module (Theorem 4.8 holds as stated for all $n \ge 4$).
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private spectral and path-degree helpers -/

private lemma eulerSomborWeight_one_two :
    SimpleGraph.eulerSomborWeight 1 2 = Real.sqrt 7 := by
  rw [SimpleGraph.eulerSomborWeight_def]
  norm_num

private lemma eulerSomborWeight_two_one :
    SimpleGraph.eulerSomborWeight 2 1 = Real.sqrt 7 := by
  rw [SimpleGraph.eulerSomborWeight_def]
  norm_num

private lemma eulerSomborWeight_two_two :
    SimpleGraph.eulerSomborWeight 2 2 = Real.sqrt 12 := by
  rw [SimpleGraph.eulerSomborWeight_def]
  norm_num

private lemma unitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) : Uᵀ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp hU)

private lemma unitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ) : U * Uᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp hU)

private lemma hermitian_spectral_eq_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

private lemma pathGraph_esMatrix_eq_decomp {n : ℕ} (hn : 4 ≤ n) :
    let B : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
            (i.val = n - 2 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = n - 2) then 1 else 0
    esMatrix (pathGraph n) =
      Real.sqrt 12 • (pathGraph n).adjMatrix ℝ + (Real.sqrt 7 - Real.sqrt 12) • B := by
  intro B
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
    esMatrix_apply, B, Matrix.of_apply]
  by_cases hadj : (pathGraph n).Adj i j
  · have hadj' : i.val + 1 = j.val ∨ j.val + 1 = i.val := SimpleGraph.pathGraph_adj.mp hadj
    by_cases hbd : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = n - 2 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = n - 2)
    · have hweight : eulerSomborWeight ((pathGraph n).degree i) ((pathGraph n).degree j) =
          Real.sqrt 7 := by
        rcases hbd with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          have hj1 : 0 < j.val ∧ j.val + 1 < n := by omega
          rw [hi0, degree_pathGraph_zero (by omega),
            degree_pathGraph_of_interior hj1.1 hj1.2,
            Nat.cast_one, Nat.cast_ofNat, eulerSomborWeight_one_two]
        · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
          have hi1 : 0 < i.val ∧ i.val + 1 < n := by omega
          rw [hj0, degree_pathGraph_zero (by omega),
            degree_pathGraph_of_interior hi1.1 hi1.2,
            Nat.cast_one, Nat.cast_ofNat, eulerSomborWeight_two_one]
        · have hj_last : j = ⟨n - 1, by omega⟩ := Fin.ext hj
          have hi_int : 0 < i.val ∧ i.val + 1 < n := by omega
          rw [hj_last, degree_pathGraph_last (by omega),
            degree_pathGraph_of_interior hi_int.1 hi_int.2,
            Nat.cast_one, Nat.cast_ofNat, eulerSomborWeight_two_one]
        · have hi_last : i = ⟨n - 1, by omega⟩ := Fin.ext hi
          have hj_int : 0 < j.val ∧ j.val + 1 < n := by omega
          rw [hi_last, degree_pathGraph_last (by omega),
            degree_pathGraph_of_interior hj_int.1 hj_int.2,
            Nat.cast_one, Nat.cast_ofNat, eulerSomborWeight_one_two]
      simp [hadj, hbd, hweight]
    · have hi_int : 0 < i.val ∧ i.val + 1 < n := by omega
      have hj_int : 0 < j.val ∧ j.val + 1 < n := by omega
      rw [degree_pathGraph_of_interior hi_int.1 hi_int.2,
        degree_pathGraph_of_interior hj_int.1 hj_int.2,
        Nat.cast_ofNat, eulerSomborWeight_two_two]
      simp [hadj, hbd]
  · have hnbd : ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = n - 2 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = n - 2)) := by
      intro h
      apply hadj
      rw [SimpleGraph.pathGraph_adj]
      omega
    simp [hadj, hnbd]

private lemma abs_ge_poly_quartic (t : ℝ) :
    (1 / 3 : ℝ) * t ^ 2 - (4 / 729 : ℝ) * t ^ 4 ≤ |t| := by
  have hdiff : |t| - ((1 / 3 : ℝ) * t ^ 2 - (4 / 729 : ℝ) * t ^ 4) =
      (4 / 729 : ℝ) * |t| * (|t| - 9 / 2) ^ 2 * (|t| + 9) := by
    have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc
        |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [h2]
        _ = t ^ 4 := by ring
    nlinarith [h2, h4]
  have hnonneg : 0 ≤ (4 / 729 : ℝ) * |t| * (|t| - 9 / 2) ^ 2 * (|t| + 9) := by positivity
  linarith

private lemma pathGraph_esMatrix_sq_zero_apply {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    (esMatrix (pathGraph n) ^ 2) ⟨0, by omega⟩ j =
      if j = ⟨0, by omega⟩ then 7
      else if j = ⟨2, by omega⟩ then Real.sqrt 7 * Real.sqrt 12 else 0 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hdeg0 : (pathGraph n).degree v0 = 1 := degree_pathGraph_zero (by omega)
  have hdeg1 : (pathGraph n).degree v1 = 2 :=
    degree_pathGraph_of_interior (by dsimp [v1]; omega) (by dsimp [v1]; omega)
  have hdeg2 : (pathGraph n).degree v2 = 2 :=
    degree_pathGraph_of_interior (by dsimp [v2]; omega) (by dsimp [v2]; omega)
  have h01 : (pathGraph n).Adj v0 v1 := by rw [SimpleGraph.pathGraph_adj]; dsimp [v0, v1]; omega
  have h10 : (pathGraph n).Adj v1 v0 := h01.symm
  have h12 : (pathGraph n).Adj v1 v2 := by rw [SimpleGraph.pathGraph_adj]; dsimp [v1, v2]; omega
  change (esMatrix (pathGraph n) ^ 2) v0 j =
    if j = v0 then 7 else if j = v2 then Real.sqrt 7 * Real.sqrt 12 else 0
  rw [sq, Matrix.mul_apply]
  have h0_single : ∀ k : Fin n,
      esMatrix (pathGraph n) v0 k = if k = v1 then Real.sqrt 7 else 0 := fun k ↦ by
    rw [esMatrix_apply]
    by_cases hk : k = v1
    · subst hk
      rw [ite_eq_left (rfl : v1 = v1), ite_eq_left h01, hdeg0, hdeg1, Nat.cast_one,
        Nat.cast_ofNat, eulerSomborWeight_one_two]
    · have hnot : ¬ (pathGraph n).Adj v0 k := by
        rw [SimpleGraph.pathGraph_adj]
        intro h
        exact hk (Fin.ext (by dsimp [v0, v1] at h ⊢; omega))
      rw [ite_eq_right hk, ite_eq_right hnot]
  rw [Finset.sum_eq_single v1]
  · rw [h0_single v1, ite_eq_left (rfl : v1 = v1), esMatrix_apply]
    by_cases hj0 : j = v0
    · subst hj0
      rw [ite_eq_left h10, ite_eq_left (rfl : v0 = v0), hdeg1, hdeg0, Nat.cast_one,
        Nat.cast_ofNat, eulerSomborWeight_two_one, Real.mul_self_sqrt (by norm_num)]
    · rw [ite_eq_right hj0]
      by_cases hj2 : j = v2
      · subst hj2
        rw [ite_eq_left h12, ite_eq_left (rfl : v2 = v2), hdeg1, hdeg2, Nat.cast_ofNat,
          eulerSomborWeight_two_two]
      · have hnot : ¬ (pathGraph n).Adj v1 j := by
          rw [SimpleGraph.pathGraph_adj]
          intro h
          rcases h with h | h
          · exact hj2 (Fin.ext (by dsimp [v1, v2] at h ⊢; omega))
          · exact hj0 (Fin.ext (by dsimp [v0, v1] at h ⊢; omega))
        rw [ite_eq_right hj2, ite_eq_right hnot, mul_zero]
  · intro k _ hk
    rw [h0_single k, ite_eq_right hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma pathGraph_esMatrix_sq_last_apply {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    (esMatrix (pathGraph n) ^ 2) ⟨n - 1, by omega⟩ j =
      if j = ⟨n - 1, by omega⟩ then 7
      else if j = ⟨n - 3, by omega⟩ then Real.sqrt 7 * Real.sqrt 12 else 0 := by
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn3 : Fin n := ⟨n - 3, by omega⟩
  have hdegn1 : (pathGraph n).degree vn1 = 1 := degree_pathGraph_last (by omega)
  have hdegn2 : (pathGraph n).degree vn2 = 2 :=
    degree_pathGraph_of_interior (by dsimp [vn2]; omega) (by dsimp [vn2]; omega)
  have hdegn3 : (pathGraph n).degree vn3 = 2 :=
    degree_pathGraph_of_interior (by dsimp [vn3]; omega) (by dsimp [vn3]; omega)
  have h12 : (pathGraph n).Adj vn1 vn2 := by
    rw [SimpleGraph.pathGraph_adj]; dsimp [vn1, vn2]; omega
  have h21 : (pathGraph n).Adj vn2 vn1 := h12.symm
  have h23 : (pathGraph n).Adj vn2 vn3 := by
    rw [SimpleGraph.pathGraph_adj]; dsimp [vn2, vn3]; omega
  change (esMatrix (pathGraph n) ^ 2) vn1 j =
    if j = vn1 then 7 else if j = vn3 then Real.sqrt 7 * Real.sqrt 12 else 0
  rw [sq, Matrix.mul_apply]
  have hlast_single : ∀ k : Fin n,
      esMatrix (pathGraph n) vn1 k = if k = vn2 then Real.sqrt 7 else 0 := fun k ↦ by
    rw [esMatrix_apply]
    by_cases hk : k = vn2
    · subst hk
      rw [ite_eq_left (rfl : vn2 = vn2), ite_eq_left h12, hdegn1, hdegn2, Nat.cast_one,
        Nat.cast_ofNat, eulerSomborWeight_one_two]
    · have hnot : ¬ (pathGraph n).Adj vn1 k := by
        rw [SimpleGraph.pathGraph_adj]
        intro h
        exact hk (Fin.ext (by dsimp [vn1, vn2] at h ⊢; omega))
      rw [ite_eq_right hk, ite_eq_right hnot]
  rw [Finset.sum_eq_single vn2]
  · rw [hlast_single vn2, ite_eq_left (rfl : vn2 = vn2), esMatrix_apply]
    by_cases hj1 : j = vn1
    · subst hj1
      rw [ite_eq_left h21, ite_eq_left (rfl : vn1 = vn1), hdegn2, hdegn1, Nat.cast_one,
        Nat.cast_ofNat, eulerSomborWeight_two_one, Real.mul_self_sqrt (by norm_num)]
    · rw [ite_eq_right hj1]
      by_cases hj3 : j = vn3
      · subst hj3
        rw [ite_eq_left h23, ite_eq_left (rfl : vn3 = vn3), hdegn2, hdegn3, Nat.cast_ofNat,
          eulerSomborWeight_two_two]
      · have hnot : ¬ (pathGraph n).Adj vn2 j := by
          rw [SimpleGraph.pathGraph_adj]
          intro h
          rcases h with h | h
          · exact hj1 (Fin.ext (by dsimp [vn1, vn2] at h ⊢; omega))
          · exact hj3 (Fin.ext (by dsimp [vn2, vn3] at h ⊢; omega))
        rw [ite_eq_right hj3, ite_eq_right hnot, mul_zero]
  · intro k _ hk
    rw [hlast_single k, ite_eq_right hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Path-Graph Upper Bound (Theorem 4.8) -/

/-- Upper bound for the Euler-Sombor energy of a path graph $P_n$ ($n \ge 4$):
$E_{ES}(P_n) \le \sqrt{12}\, E(P_n) + 2(\sqrt{7} - \sqrt{12})$. -/
theorem esEnergy_pathGraph_le {n : ℕ} (hn : 4 ≤ n) :
    esEnergy (pathGraph n) ≤
      Real.sqrt 12 * (pathGraph n).energy + 2 * (Real.sqrt 7 - Real.sqrt 12) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let vn1 : Fin n := ⟨n - 1, by omega⟩
  let vn2 : Fin n := ⟨n - 2, by omega⟩
  let vn3 : Fin n := ⟨n - 3, by omega⟩
  let M : Matrix (Fin n) (Fin n) ℝ := esMatrix (pathGraph n)
  let hM : M.IsHermitian := isHermitian_esMatrix (pathGraph n)
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hM.eigenvalues
  let sgn : Fin n → ℝ := fun k ↦ if 0 ≤ μ k then 1 else -1
  let Q : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal sgn * Uᵀ
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hM.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := unitary_mul_transpose_self hM.eigenvectorUnitary.2
  have hM_spec : M = U * Matrix.diagonal μ * Uᵀ := hermitian_spectral_eq_mul_diagonal hM
  have hQ_symm : Qᵀ = Q := by
    simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hQ_sq : Q * Q = 1 := by
    have hdiag : Matrix.diagonal sgn * Matrix.diagonal sgn = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have hfun : (fun k : Fin n ↦ sgn k * sgn k) = fun _ ↦ 1 := funext fun k ↦ by
        dsimp [sgn]; split_ifs <;> norm_num
      rw [hfun, Matrix.diagonal_one]
    calc
      Q * Q = U * Matrix.diagonal sgn * (Uᵀ * U) * Matrix.diagonal sgn * Uᵀ := by
            simp only [Q, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal sgn) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUUt]
  have hQtQ : Qᵀ * Q = 1 := by rw [hQ_symm, hQ_sq]
  have hQM_eq : Q * M = U * Matrix.diagonal (fun k ↦ |μ k|) * Uᵀ := by
    have hsm : Matrix.diagonal sgn * Matrix.diagonal μ = Matrix.diagonal (fun k ↦ |μ k|) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      dsimp [sgn]
      split_ifs with hk
      · rw [one_mul, abs_of_nonneg hk]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hk)]
    calc
      Q * M = U * Matrix.diagonal sgn * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by
            conv_lhs => rw [hM_spec]
            simp only [Q, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal μ) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ |μ k|) * Uᵀ := by rw [hsm]
  have hMQ_eq : M * Q = U * Matrix.diagonal (fun k ↦ |μ k|) * Uᵀ := by
    have hms : Matrix.diagonal μ * Matrix.diagonal sgn = Matrix.diagonal (fun k ↦ |μ k|) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      dsimp [sgn]
      split_ifs with hk
      · rw [mul_one, abs_of_nonneg hk]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hk)]
    calc
      M * Q = U * Matrix.diagonal μ * (Uᵀ * U) * Matrix.diagonal sgn * Uᵀ := by
            conv_lhs => rw [hM_spec]
            simp only [Q, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ * Matrix.diagonal sgn) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ |μ k|) * Uᵀ := by rw [hms]
  have hQM_trace : (Q * M).trace = esEnergy (pathGraph n) := by
    rw [hQM_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal, esEnergy_eq_isHermitian_energy, Matrix.IsHermitian.energy_def]
  have hMQ_diag : ∀ i : Fin n, (M * Q) i i = ∑ k : Fin n, |μ k| * U i k ^ 2 := fun i ↦ by
    rw [hMQ_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hM2_eq : M ^ 2 = U * Matrix.diagonal (fun k ↦ μ k ^ 2) * Uᵀ := by
    rw [sq]
    calc
      M * M = U * Matrix.diagonal μ * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by
            conv_lhs => rw [hM_spec]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ * Matrix.diagonal μ) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ μ k ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext k
            exact (sq (μ k)).symm
  have hM4_eq : M ^ 4 = U * Matrix.diagonal (fun k ↦ μ k ^ 4) * Uᵀ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    calc
      M ^ 2 * M ^ 2 = U * Matrix.diagonal (fun k ↦ μ k ^ 2) * (Uᵀ * U) *
          Matrix.diagonal (fun k ↦ μ k ^ 2) * Uᵀ := by
            rw [hM2_eq]
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k ↦ μ k ^ 2) * Matrix.diagonal (fun k ↦ μ k ^ 2)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k ↦ μ k ^ 4) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext k
            ring
  have hM2_diag : ∀ i : Fin n, (M ^ 2) i i = ∑ k : Fin n, μ k ^ 2 * U i k ^ 2 := fun i ↦ by
    rw [hM2_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hM4_diag : ∀ i : Fin n, (M ^ 4) i i = ∑ k : Fin n, μ k ^ 4 * U i k ^ 2 := fun i ↦ by
    rw [hM4_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hpoly_diag : ∀ i : Fin n,
      (1 / 3 : ℝ) * (M ^ 2) i i - (4 / 729 : ℝ) * (M ^ 4) i i ≤ (M * Q) i i := fun i ↦ by
    rw [hM2_diag, hM4_diag, hMQ_diag, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      (1 / 3 : ℝ) * (μ k ^ 2 * U i k ^ 2) - (4 / 729 : ℝ) * (μ k ^ 4 * U i k ^ 2)
          = ((1 / 3 : ℝ) * μ k ^ 2 - (4 / 729 : ℝ) * μ k ^ 4) * U i k ^ 2 := by ring
      _ ≤ |μ k| * U i k ^ 2 :=
          mul_le_mul_of_nonneg_right (abs_ge_poly_quartic (μ k)) (sq_nonneg _)
  have hsymm2 : (M ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, (isSymm_esMatrix (pathGraph n)).eq]
  have hM2_00 : (M ^ 2) v0 v0 = 7 := by
    rw [show (M ^ 2) v0 v0 = (esMatrix (pathGraph n) ^ 2) ⟨0, by omega⟩ v0 from rfl,
      pathGraph_esMatrix_sq_zero_apply hn v0, ite_eq_left (rfl : v0 = ⟨0, by omega⟩)]
  have hM4_00 : (M ^ 4) v0 v0 = 133 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply]
    have hsum : ∑ j : Fin n, (M ^ 2) v0 j * (M ^ 2) j v0 = ∑ j : Fin n, (M ^ 2) v0 j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm2.apply v0 j, ← sq]
    have hsq_term : ∀ j : Fin n,
        (M ^ 2) v0 j ^ 2 = (if j = v0 then (49 : ℝ) else 0) + (if j = v2 then 84 else 0) :=
      fun j ↦ by
        rw [show (M ^ 2) v0 j = (esMatrix (pathGraph n) ^ 2) ⟨0, by omega⟩ j from rfl,
          pathGraph_esMatrix_sq_zero_apply hn j]
        by_cases hj0 : j = v0
        · subst hj0; simp [Fin.ext_iff, v0, v2]; norm_num
        · by_cases hj2 : j = v2
          · subst hj2
            simp [Fin.ext_iff, v2, mul_pow]
            norm_num
          · have hj0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hj2' : j.val ≠ 2 := fun h ↦ hj2 (Fin.ext h)
            dsimp [v0, v2]
            simp [Fin.ext_iff, hj0', hj2']
    rw [hsum]
    simp_rw [hsq_term]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    norm_num
  have hM2_last : (M ^ 2) vn1 vn1 = 7 := by
    rw [show (M ^ 2) vn1 vn1 = (esMatrix (pathGraph n) ^ 2) ⟨n - 1, by omega⟩ vn1 from rfl,
      pathGraph_esMatrix_sq_last_apply hn vn1, ite_eq_left (rfl : vn1 = ⟨n - 1, by omega⟩)]
  have hM4_last : (M ^ 4) vn1 vn1 = 133 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Matrix.mul_apply]
    have hsum : ∑ j : Fin n, (M ^ 2) vn1 j * (M ^ 2) j vn1 =
        ∑ j : Fin n, (M ^ 2) vn1 j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm2.apply vn1 j, ← sq]
    have hsq_term : ∀ j : Fin n,
        (M ^ 2) vn1 j ^ 2 = (if j = vn1 then (49 : ℝ) else 0) + (if j = vn3 then 84 else 0) :=
      fun j ↦ by
        rw [show (M ^ 2) vn1 j = (esMatrix (pathGraph n) ^ 2) ⟨n - 1, by omega⟩ j from rfl,
          pathGraph_esMatrix_sq_last_apply hn j]
        by_cases hj1 : j = vn1
        · subst hj1
          have hne : n - 1 ≠ n - 3 := by omega
          simp [Fin.ext_iff, vn1, vn3, hne]
          norm_num
        · by_cases hj3 : j = vn3
          · subst hj3
            have hne : n - 3 ≠ n - 1 := by omega
            simp [Fin.ext_iff, vn1, vn3, hne, mul_pow]
            norm_num
          · have hj1' : j.val ≠ n - 1 := fun h ↦ hj1 (Fin.ext h)
            have hj3' : j.val ≠ n - 3 := fun h ↦ hj3 (Fin.ext h)
            dsimp [vn1, vn3]
            simp [Fin.ext_iff, hj1', hj3']
    rw [hsum]
    simp_rw [hsq_term]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    norm_num
  have hMQ_00 : (M * Q) v0 v0 = Real.sqrt 7 * Q v0 v1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v1]
    · have hadj : (pathGraph n).Adj v0 v1 := by
        rw [SimpleGraph.pathGraph_adj]; dsimp [v0, v1]; omega
      have hdeg0 : (pathGraph n).degree v0 = 1 := degree_pathGraph_zero (by omega)
      have hdeg1 : (pathGraph n).degree v1 = 2 :=
        degree_pathGraph_of_interior (by dsimp [v1]; omega) (by dsimp [v1]; omega)
      have hM01 : M v0 v1 = Real.sqrt 7 := by
        rw [show M v0 v1 = esMatrix (pathGraph n) v0 v1 from rfl, esMatrix_apply,
          ite_eq_left hadj, hdeg0, hdeg1, Nat.cast_one, Nat.cast_ofNat, eulerSomborWeight_one_two]
      rw [hM01, show Q v1 v0 = Q v0 v1 by rw [← Matrix.transpose_apply Q v0 v1, hQ_symm]]
    · intro k _ hk
      have hnot : ¬ (pathGraph n).Adj v0 k := by
        rw [SimpleGraph.pathGraph_adj]
        intro h
        exact hk (Fin.ext (by dsimp [v0, v1] at h ⊢; omega))
      rw [show M v0 k = esMatrix (pathGraph n) v0 k from rfl, esMatrix_apply, ite_eq_right hnot,
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hMQ_last : (M * Q) vn1 vn1 = Real.sqrt 7 * Q vn1 vn2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single vn2]
    · have hadj : (pathGraph n).Adj vn1 vn2 := by
        rw [SimpleGraph.pathGraph_adj]; dsimp [vn1, vn2]; omega
      have hdegn1 : (pathGraph n).degree vn1 = 1 := degree_pathGraph_last (by omega)
      have hdegn2 : (pathGraph n).degree vn2 = 2 :=
        degree_pathGraph_of_interior (by dsimp [vn2]; omega) (by dsimp [vn2]; omega)
      have hMl : M vn1 vn2 = Real.sqrt 7 := by
        rw [show M vn1 vn2 = esMatrix (pathGraph n) vn1 vn2 from rfl, esMatrix_apply,
          ite_eq_left hadj, hdegn1, hdegn2, Nat.cast_one, Nat.cast_ofNat,
          eulerSomborWeight_one_two]
      rw [hMl, show Q vn2 vn1 = Q vn1 vn2 by rw [← Matrix.transpose_apply Q vn1 vn2, hQ_symm]]
    · intro k _ hk
      have hnot : ¬ (pathGraph n).Adj vn1 k := by
        rw [SimpleGraph.pathGraph_adj]
        intro h
        exact hk (Fin.ext (by dsimp [vn1, vn2] at h ⊢; omega))
      rw [show M vn1 k = esMatrix (pathGraph n) vn1 k from rfl, esMatrix_apply, ite_eq_right hnot,
        zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsqrt7_lt_3 : Real.sqrt 7 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hQ01_gt : (1 / 2 : ℝ) < Q v0 v1 := by
    have h1 := hpoly_diag v0
    rw [hM2_00, hM4_00, hMQ_00] at h1
    have hsqrt7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : Real.sqrt 7 * (1 / 2 : ℝ) < Real.sqrt 7 * Q v0 v1 := by linarith
    exact lt_of_mul_lt_mul_left hmul hsqrt7_pos.le
  have hQlast_gt : (1 / 2 : ℝ) < Q vn1 vn2 := by
    have h1 := hpoly_diag vn1
    rw [hM2_last, hM4_last, hMQ_last] at h1
    have hsqrt7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : Real.sqrt 7 * (1 / 2 : ℝ) < Real.sqrt 7 * Q vn1 vn2 := by linarith
    exact lt_of_mul_lt_mul_left hmul hsqrt7_pos.le
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (i.val = n - 2 ∧ j.val = n - 1) ∨ (i.val = n - 1 ∧ j.val = n - 2) then 1 else 0
  have hM_decomp : M =
      Real.sqrt 12 • (pathGraph n).adjMatrix ℝ + (Real.sqrt 7 - Real.sqrt 12) • B :=
    pathGraph_esMatrix_eq_decomp hn
  have hQA_le : (Q * (pathGraph n).adjMatrix ℝ).trace ≤ (pathGraph n).energy := by
    have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQtQ
    calc
      (Q * (pathGraph n).adjMatrix ℝ).trace
          ≤ ((pathGraph n).adjMatrix ℝ).traceNorm :=
            Matrix.trace_orthogonal_mul_le_traceNorm ((pathGraph n).adjMatrix ℝ) hQ_orth
      _ = (pathGraph n).energy := by
            rw [(pathGraph n).isHermitian_adjMatrix_real.traceNorm_eq_sum_abs_eigenvalues₀,
              SimpleGraph.energy_def]
            simp_rw [SimpleGraph.adjEigenvalues_def]
  have hQB_eq : (Q * B).trace = 2 * Q v0 v1 + 2 * Q vn1 vn2 := by
    have hv01 : v0 ≠ v1 := Fin.ne_of_val_ne (by dsimp [v0, v1]; omega)
    have hv02 : v0 ≠ vn2 := Fin.ne_of_val_ne (by dsimp [v0, vn2]; omega)
    have hv03 : v0 ≠ vn1 := Fin.ne_of_val_ne (by dsimp [v0, vn1]; omega)
    have hv12 : v1 ≠ vn2 := Fin.ne_of_val_ne (by dsimp [v1, vn2]; omega)
    have hv13 : v1 ≠ vn1 := Fin.ne_of_val_ne (by dsimp [v1, vn1]; omega)
    have hv23 : vn2 ≠ vn1 := Fin.ne_of_val_ne (by dsimp [vn2, vn1]; omega)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B, Matrix.of_apply]
    have hrow : ∀ i : Fin n, ∑ j : Fin n,
        Q i j * (if (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0) ∨
            (j.val = n - 2 ∧ i.val = n - 1) ∨ (j.val = n - 1 ∧ i.val = n - 2) then 1 else 0) =
        (if i = v0 then Q v0 v1 else 0) + (if i = v1 then Q v1 v0 else 0) +
          (if i = vn2 then Q vn2 vn1 else 0) + (if i = vn1 then Q vn1 vn2 else 0) :=
      fun i ↦ by
        by_cases hi0 : i = v0
        · subst hi0
          rw [Finset.sum_eq_single v1]
          · rw [ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl⟩)), mul_one,
              ite_eq_left (rfl : v0 = v0), ite_eq_right hv01, ite_eq_right hv02,
              ite_eq_right hv03]
            ring
          · intro j _ hj
            have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext (by dsimp [v1]; omega))
            dsimp [v0]
            simp [hj1, show (0 : ℕ) ≠ n - 2 by omega, show (0 : ℕ) ≠ n - 1 by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hi1 : i = v1
          · subst hi1
            rw [Finset.sum_eq_single v0]
            · rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), mul_one,
                ite_eq_right hv01.symm, ite_eq_left (rfl : v1 = v1), ite_eq_right hv12,
                ite_eq_right hv13]
              ring
            · intro j _ hj
              have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext (by dsimp [v0]; omega))
              dsimp [v1]
              simp [hj0, show (1 : ℕ) ≠ n - 2 by omega, show (1 : ℕ) ≠ n - 1 by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hi2 : i = vn2
            · subst hi2
              rw [Finset.sum_eq_single vn1]
              · rw [ite_eq_left (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), mul_one,
                  ite_eq_right hv02.symm, ite_eq_right hv12.symm, ite_eq_left (rfl : vn2 = vn2),
                  ite_eq_right hv23]
                ring
              · intro j _ hj
                have hj1 : j.val ≠ n - 1 := fun h ↦ hj (Fin.ext (by dsimp [vn1]; omega))
                dsimp [vn2]
                simp [hj1, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega,
                  show n - 2 ≠ n - 1 by omega]
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases hi3 : i = vn1
              · subst hi3
                rw [Finset.sum_eq_single vn2]
                · rw [ite_eq_left (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), mul_one,
                    ite_eq_right hv03.symm, ite_eq_right hv13.symm, ite_eq_right hv23.symm,
                    ite_eq_left (rfl : vn1 = vn1)]
                  ring
                · intro j _ hj
                  have hj2 : j.val ≠ n - 2 := fun h ↦ hj (Fin.ext (by dsimp [vn2]; omega))
                  dsimp [vn1]
                  simp [hj2, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
                    show n - 1 ≠ n - 2 by omega]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have hiv0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
                have hiv1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
                have hiv2 : i.val ≠ n - 2 := fun h ↦ hi2 (Fin.ext h)
                have hiv3 : i.val ≠ n - 1 := fun h ↦ hi3 (Fin.ext h)
                rw [Finset.sum_eq_zero]
                · simp [hi0, hi1, hi2, hi3]
                · intro j _
                  simp [hiv0, hiv1, hiv2, hiv3]
    simp_rw [hrow]
    suffices hsum : Q v0 v1 + Q v1 v0 + Q vn2 vn1 + Q vn1 vn2 = 2 * Q v0 v1 + 2 * Q vn1 vn2 by
      simpa [Finset.sum_add_distrib, Finset.sum_ite_eq'] using hsum
    have hq1 : Q v1 v0 = Q v0 v1 := by rw [← Matrix.transpose_apply Q v0 v1, hQ_symm]
    have hq2 : Q vn2 vn1 = Q vn1 vn2 := by rw [← Matrix.transpose_apply Q vn1 vn2, hQ_symm]
    rw [hq1, hq2]
    ring
  have hQB_gt : 2 < (Q * B).trace := by
    rw [hQB_eq]
    linarith
  have halpha_neg : Real.sqrt 7 - Real.sqrt 12 ≤ 0 := by
    have hlt : Real.sqrt 7 < Real.sqrt 12 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  calc
    esEnergy (pathGraph n) = (Q * M).trace := hQM_trace.symm
    _ = Real.sqrt 12 * (Q * (pathGraph n).adjMatrix ℝ).trace +
          (Real.sqrt 7 - Real.sqrt 12) * (Q * B).trace := by
        rw [hM_decomp, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    _ ≤ Real.sqrt 12 * (pathGraph n).energy + (Real.sqrt 7 - Real.sqrt 12) * 2 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hQA_le (Real.sqrt_nonneg _)
        · exact mul_le_mul_of_nonpos_left hQB_gt.le halpha_neg
    _ = Real.sqrt 12 * (pathGraph n).energy + 2 * (Real.sqrt 7 - Real.sqrt 12) := by ring

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness on the complete graph $K_3$: connected, $2$-regular of order $3$, with
$E_{ES}(K_3) = 8 \sqrt{3}$. -/
theorem witness_regular_connected_esEnergy :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      Fintype.card (Fin 3) = 3 ∧
      esEnergy (⊤ : SimpleGraph (Fin 3)) = 8 * Real.sqrt 3 := by
  refine ⟨SimpleGraph.connected_top, ?_, Fintype.card_fin 3, ?_⟩
  · simpa only [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
  · rw [esEnergy_completeGraph_eq (by omega)]
    norm_num

/-- Non-vacuity witness on the complete bipartite graph $K_{2,2}$: connected, bipartite of order
$4$, with $E_{ES}(K_{2,2}) = 4 \sqrt{12}$. -/
theorem witness_bipartite_complete_fin_two_two
    (d : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsBipartite ∧
      Fintype.card (Fin 2 ⊕ Fin 2) = 4 ∧
      @esEnergy (Fin 2 ⊕ Fin 2) _ _ (completeBipartiteGraph (Fin 2) (Fin 2)) d =
        4 * Real.sqrt 12 := by
  let _ := d
  refine ⟨⟨fun u v ↦ ?_⟩, SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2),
      by simp, ?_⟩
  · rcases u with a | b <;> rcases v with a' | b'
    · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
        (.inl a) (.inr 0))).trans
        (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
          (.inr 0) (.inl a')))
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
        (.inr b) (.inl 0))).trans
        (Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
          (.inl 0) (.inr b')))
  · rw [@esEnergy_completeBipartiteGraph_eq 2 2 d]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Non-vacuity witness on the path graph $P_4$: order $4 \ge 4$, connected, bipartite, and
satisfying the path-graph upper bound. -/
theorem witness_pathGraph_four :
    (4 : ℕ) ≤ Fintype.card (Fin 4) ∧
      (pathGraph 4).Connected ∧
      (pathGraph 4).IsBipartite ∧
      esEnergy (pathGraph 4) ≤
        Real.sqrt 12 * (pathGraph 4).energy + 2 * (Real.sqrt 7 - Real.sqrt 12) :=
  ⟨by simp, SimpleGraph.connected_pathGraph_add_one 3, SimpleGraph.IsBipartite.pathGraph 4,
    esEnergy_pathGraph_le (by omega)⟩

end Papers.arxiv_2502_08304
