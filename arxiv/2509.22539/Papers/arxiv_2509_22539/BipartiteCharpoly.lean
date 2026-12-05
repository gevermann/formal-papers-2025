module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2509_22539.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Randić Characteristic Polynomial and Bipartite Spectral Symmetry

This module defines the Randić characteristic polynomial `randicCharpoly` and establishes the
signed-involution characteristic polynomial identities needed both for bipartite spectral symmetry
(Section 5 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a
vertex"*, `arXiv:2509.22539v1`) and for the Coulson integral comparisons of bipartite vertex
energies.

## Main declarations

- `randicCharpoly`, `randicCharpoly_def`
- `charpoly_neg_eq_of_diagonal_sign`, `signed_charpoly_coeff_odd_eq_zero`,
  `isSymm_signed_charpoly_coeff_even_nonneg`, `signed_charpoly_eval_I_mul`
- `exists_bipartite_sign_randicMatrix`, `randicCharpoly_coeff_odd_eq_zero_of_isBipartite`,
  `randicCharpoly_coeff_even_nonneg_of_isBipartite`, `randicCharpoly_eq_sum_even_of_isBipartite`

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 5 (lines 576–585):
- Characteristic polynomial $\psi_R(G; x) = \det(xI - R(G))$: `randicCharpoly`.
- Bipartite alternating-sign even-codimension expansion:
  `randicCharpoly_coeff_odd_eq_zero_of_isBipartite`,
  `randicCharpoly_coeff_even_nonneg_of_isBipartite`, `randicCharpoly_eq_sum_even_of_isBipartite`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial BigOperators Finset

namespace Papers.arxiv_2509_22539

section BipartiteCharpoly

/-- The **Randić characteristic polynomial** $\psi_R(G; x) = \det(xI - R(G))$ of a finite simple
graph `G`. -/
noncomputable def randicCharpoly {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ[X] :=
  (randicMatrix G).charpoly

/-- Definitional expansion of `randicCharpoly`. -/
theorem randicCharpoly_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randicCharpoly G = (randicMatrix G).charpoly := by rfl

/-- If `S = Matrix.diagonal s` is a diagonal sign involution (`∀ i, s i ^ 2 = 1`) anti-commuting
with `M` (`S * M * S = -M`), then `(-M).charpoly = M.charpoly`. -/
theorem charpoly_neg_eq_of_diagonal_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M) :
    (-M).charpoly = M.charpoly := by
  let S : Matrix ι ι ℝ := Matrix.diagonal s
  have hSS : S * S = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
      simpa [sq] using hs i
    · simp [S, hij]
  calc
    (-M).charpoly = ((S * M) * S).charpoly := by rw [← hSMS]
    _ = (S * (S * M)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((S * S) * M).charpoly := by rw [Matrix.mul_assoc]
    _ = M.charpoly := by rw [hSS, Matrix.one_mul]

private lemma neg_charpoly_coeff_eq_neg_one_pow_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (-M).charpoly.coeff (Fintype.card ι - k) =
      (-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - k) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors (-M) k hk,
    Matrix.charpoly_coeff_eq_sum_minors M k hk]
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard k,
        ((-M).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) =
      (-1 : ℝ) ^ k *
        ∑ s ∈ Finset.univ.powersetCard k,
          (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hscard : Fintype.card s = k := by
      rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp hs).2
    have hneg_sub :
        (-M).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
          -(M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)) := rfl
    rw [hneg_sub, Matrix.det_neg, hscard]
  rw [hsum]

/-- For a real matrix `M` anti-commuting with a diagonal sign involution, every odd-codimension
coefficient `M.charpoly.coeff (Fintype.card ι - k)` (`Odd k`) vanishes. -/
theorem signed_charpoly_coeff_odd_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M)
    {k : ℕ} (hk : Odd k) (hle : k ≤ Fintype.card ι) :
    M.charpoly.coeff (Fintype.card ι - k) = 0 := by
  have hcp := charpoly_neg_eq_of_diagonal_sign M s hs hSMS
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (Fintype.card ι - k)) hcp
  rw [neg_charpoly_coeff_eq_neg_one_pow_mul M hle, hk.neg_one_pow] at hcoeff
  linarith

private lemma isHermitian_eigenvalues₀_symm_of_charpoly_neg_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hH : M.IsHermitian) (hcp : (-M).charpoly = M.charpoly) :
    ∀ r : Fin (Fintype.card ι), hH.eigenvalues₀ (Fin.rev r) = -hH.eigenvalues₀ r := by
  have hnegH : (-M).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
  have hfn_eq : List.ofFn hnegH.eigenvalues₀ = List.ofFn hH.eigenvalues₀ := by
    have hs1 := hnegH.sort_roots_charpoly_eq_eigenvalues₀
    rw [hcp, hH.sort_roots_charpoly_eq_eigenvalues₀] at hs1; exact hs1.symm
  have hneg_eig_apply : ∀ r : Fin (Fintype.card ι), hnegH.eigenvalues₀ r = hH.eigenvalues₀ r :=
    fun r ↦ by simpa using congrArg (fun l ↦ l[r.val]?) hfn_eq
  have hrev_spec :
      ∀ r : Fin (Fintype.card ι), hnegH.eigenvalues₀ r = -hH.eigenvalues₀ (Fin.rev r) := by
    let origB := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
      finrank_euclideanSpace
    let negB : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
      origB.reindex Fin.revPerm
    have hanti :
        Antitone (fun r : Fin (Fintype.card ι) ↦ -hH.eigenvalues₀ (Fin.rev r)) :=
      fun _ _ hrl ↦ neg_le_neg (hH.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrl))
    have heig_neg :
        ∀ r : Fin (Fintype.card ι),
          (-M).toEuclideanLin (negB r) = (-hH.eigenvalues₀ (Fin.rev r)) • negB r := fun r ↦ by
      have hneg_vec : (-M).toEuclideanLin (negB r) = -(M.toEuclideanLin (negB r)) := by
        ext u; simp [Matrix.toLpLin_apply]
      have happ : M.toEuclideanLin (origB (Fin.rev r)) =
          (hH.eigenvalues₀ (Fin.rev r)) • (origB (Fin.rev r)) :=
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).apply_eigenvectorBasis
          finrank_euclideanSpace (Fin.rev r)
      rw [hneg_vec, show negB r = origB (Fin.rev r) by simp [negB], happ, neg_smul]
    exact fun r ↦ congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hnegH)
      finrank_euclideanSpace negB hanti heig_neg) r
  intro r
  have h1 := hneg_eig_apply (Fin.rev r)
  rw [hrev_spec (Fin.rev r), Fin.rev_rev] at h1; linarith

private lemma coeff_nonneg_of_prod_X_add_C_nonneg (m : ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (d : ℕ) :
    0 ≤ (∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (a j))).coeff d := by
  induction m generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, Polynomial.coeff_mul]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; split_ifs <;> linarith [ha m]

/-- For a real symmetric matrix `M` anti-commuting with a diagonal sign involution, the
alternating even-codimension coefficients `(-1)^k * M.charpoly.coeff (Fintype.card ι - 2 * k)`
are nonnegative. -/
theorem isSymm_signed_charpoly_coeff_even_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M)
    (k : ℕ) (hle : 2 * k ≤ Fintype.card ι) :
    0 ≤ (-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - 2 * k) := by
  have hH : M.IsHermitian := hM
  have hsymm := isHermitian_eigenvalues₀_symm_of_charpoly_neg_eq hH
    (charpoly_neg_eq_of_diagonal_sign M s hs hSMS)
  set n : ℕ := Fintype.card ι with hn
  set m : ℕ := n / 2 with hm
  have hm_le : m ≤ n := Nat.div_le_self n 2
  let e := Fintype.equivOfCardEq (Fintype.card_fin n)
  let μ : Fin n → ℝ := hH.eigenvalues₀
  let f : ℕ → ℝ[X] := fun j ↦ if hj : j < n then Polynomial.X - Polynomial.C (μ ⟨j, hj⟩) else 1
  let a : ℕ → ℝ := fun j ↦ if hj : j < n then μ ⟨j, hj⟩ ^ 2 else 0
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by dsimp [a]; split_ifs <;> positivity
  have hcp_prod :
      M.charpoly =
        Polynomial.X ^ (n % 2) *
          ∏ j ∈ Finset.range m, (Polynomial.X ^ 2 - Polynomial.C (a j)) := by
    rw [hH.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hreindex :
        (∏ i : ι, (Polynomial.X - Polynomial.C (hH.eigenvalues i))) =
          ∏ r : Fin n, (Polynomial.X - Polynomial.C (μ r)) :=
      Fintype.prod_bijective e.symm e.symm.bijective
        (fun i ↦ Polynomial.X - Polynomial.C (hH.eigenvalues i))
        (fun r ↦ Polynomial.X - Polynomial.C (μ r)) fun _ ↦ rfl
    have hsplit_n : n = m + (n % 2 + m) := by omega
    rw [hreindex, show (∏ r : Fin n, (Polynomial.X - Polynomial.C (μ r))) =
        ∏ r : Fin n, f r.val from Fintype.prod_congr _ _ fun r ↦ by simp [f, r.isLt],
      Fin.prod_univ_eq_prod_range f n]
    conv_lhs => rw [hsplit_n]
    rw [Finset.prod_range_add f m (n % 2 + m),
      Finset.prod_range_add (fun t ↦ f (m + t)) (n % 2) m,
      ← Finset.prod_range_reflect (fun j ↦ f (m + (n % 2 + j))) m]
    have hpair :
        (∏ j ∈ Finset.range m, f j) *
            ∏ j ∈ Finset.range m, f (m + (n % 2 + (m - 1 - j))) =
          ∏ j ∈ Finset.range m, (Polynomial.X ^ 2 - Polynomial.C (a j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_m : j < m := Finset.mem_range.mp hj
      have hj_n : j < n := lt_of_lt_of_le hj_m hm_le
      have hm_eq : 2 * m + n % 2 = n := by dsimp [m]; omega
      have hrev_idx : (⟨n - 1 - j, by omega⟩ : Fin n) = Fin.rev ⟨j, hj_n⟩ := by
        ext; simp only [Fin.val_rev]; omega
      have hrev_n : m + (n % 2 + (m - 1 - j)) = n - 1 - j := by omega
      have hlt_rev : n - 1 - j < n := by omega
      have hsymm_mu : μ (Fin.rev ⟨j, hj_n⟩) = -μ ⟨j, hj_n⟩ := hsymm ⟨j, hj_n⟩
      rw [hrev_n]
      simp only [f, hj_n, ↓reduceDIte, hlt_rev, hrev_idx, hsymm_mu, a, map_neg,
        sub_neg_eq_add, map_pow]
      ring
    have hmid : (∏ x ∈ Finset.range (n % 2), f (m + x)) = Polynomial.X ^ (n % 2) := by
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod <;> rw [hmod]
      · simp
      · have hm_lt : m < n := by omega
        have hmid0 : μ ⟨m, hm_lt⟩ = 0 := by
          have hs0 := hsymm ⟨m, hm_lt⟩
          rw [show Fin.rev (⟨m, hm_lt⟩ : Fin n) = ⟨m, hm_lt⟩ by
            ext; simp only [Fin.val_rev]; omega] at hs0
          linarith
        simp [f, hm_lt, hmid0]
    rw [hmid, ← mul_assoc, mul_right_comm, hpair, mul_comm]
  let Q : ℝ[X] := ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (a j))
  have hQ_comp :
      Q.comp (-Polynomial.X ^ 2) =
        Polynomial.C ((-1 : ℝ) ^ m) *
          ∏ j ∈ Finset.range m, (Polynomial.X ^ 2 - Polynomial.C (a j)) := by
    have hC : Polynomial.C ((-1 : ℝ) ^ m) = ∏ _j ∈ Finset.range m, Polynomial.C (-1 : ℝ) := by simp
    change (∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (a j))).comp (-Polynomial.X ^ 2) = _
    rw [Polynomial.prod_comp, hC, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg, map_one]; ring
  have hQ_deg : Q.natDegree ≤ m := (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_X_add_C (a j)).le).trans (by simp)
  have hQ_comp_coeff :
      (Q.comp (-Polynomial.X ^ 2)).coeff (2 * (m - k)) = (-1 : ℝ) ^ (m - k) * Q.coeff (m - k) := by
    conv_lhs => rw [Polynomial.as_sum_range' Q (m + 1) (Nat.lt_succ_of_le hQ_deg)]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hterm :
        ∀ i ∈ Finset.range (m + 1),
          ((Polynomial.monomial i (Q.coeff i)).comp (-Polynomial.X ^ 2)).coeff (2 * (m - k)) =
            if i = m - k then (-1 : ℝ) ^ (m - k) * Q.coeff (m - k) else 0 := fun i _ ↦ by
      rw [Polynomial.monomial_comp,
        show (-Polynomial.X ^ 2 : ℝ[X]) ^ i =
            Polynomial.C ((-1 : ℝ) ^ i) * Polynomial.X ^ (2 * i) by
          rw [neg_pow, ← pow_mul, map_pow, map_neg, map_one],
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial]
      by_cases hik : i = m - k
      · subst hik; simp [mul_comm]
      · simp [hik, show 2 * i ≠ 2 * (m - k) by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim]
  have hcoeff_rel :
      M.charpoly.coeff (n - 2 * k) = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m - k) * Q.coeff (m - k)) := by
    rw [hcp_prod, show n - 2 * k = 2 * (m - k) + n % 2 by omega, Polynomial.coeff_X_pow_mul]
    have hmulC :
        (Polynomial.C ((-1 : ℝ) ^ m) *
          ∏ j ∈ Finset.range m, (Polynomial.X ^ 2 - Polynomial.C (a j))).coeff
            (2 * (m - k)) = (-1 : ℝ) ^ (m - k) * Q.coeff (m - k) := by
      rw [← hQ_comp, hQ_comp_coeff]
    rw [Polynomial.coeff_C_mul] at hmulC
    have hm1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← hmulC, ← mul_assoc, hm1, one_mul]
  have hp : (-1 : ℝ) ^ k * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) = 1 := by
    rw [← pow_add, ← pow_add, show k + m + (m - k) = 2 * m by omega, pow_mul]; norm_num
  rw [hcoeff_rel, show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m - k) * Q.coeff (m - k))) =
    ((-1 : ℝ) ^ k * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k)) * Q.coeff (m - k) by ring, hp, one_mul]
  exact coeff_nonneg_of_prod_X_add_C_nonneg m a ha_nonneg (m - k)

/-- Evaluation of `M.charpoly` along the imaginary axis `I * x` (`x ≠ 0`) for a real matrix `M`
anti-commuting with a diagonal sign involution. -/
theorem signed_charpoly_eval_I_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (s : ι → ℝ) (hs : ∀ i : ι, s i ^ 2 = 1)
    (hSMS : Matrix.diagonal s * M * Matrix.diagonal s = -M) {x : ℝ} (hx : x ≠ 0) :
    M.charpoly.eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
      (Complex.I * (x : ℂ)) ^ Fintype.card ι *
        ∑ k ∈ Finset.range (Fintype.card ι / 2 + 1),
          (((-1 : ℝ) ^ k * M.charpoly.coeff (Fintype.card ι - 2 * k) : ℝ) : ℂ) *
            ((x : ℂ) ^ (2 * k))⁻¹ := by
  set n : ℕ := Fintype.card ι with hn
  let z : ℂ := Complex.I * (x : ℂ)
  have hdeg : M.charpoly.natDegree = n := Matrix.charpoly_natDegree_eq_dim M
  have hexp :
      M.charpoly =
        ∑ j ∈ Finset.range (n + 1), Polynomial.monomial (n - j) (M.charpoly.coeff (n - j)) := by
    refine (Polynomial.as_sum_range' M.charpoly (n + 1) (by omega)).trans ?_
    simpa only [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun i ↦ Polynomial.monomial i (M.charpoly.coeff i)) (n + 1)).symm
  have heval_sum :
      M.charpoly.eval₂ (algebraMap ℝ ℂ) z =
        ∑ j ∈ Finset.range (n + 1), (M.charpoly.coeff (n - j) : ℂ) * z ^ (n - j) := by
    conv_lhs => rw [hexp]
    change Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z
      (∑ j ∈ Finset.range (n + 1), Polynomial.monomial (n - j) (M.charpoly.coeff (n - j))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.eval₂RingHom]
  have hsplit :
      (∑ j ∈ Finset.range (n + 1), (M.charpoly.coeff (n - j) : ℂ) * z ^ (n - j)) =
        ∑ k ∈ Finset.range (n / 2 + 1), (M.charpoly.coeff (n - 2 * k) : ℂ) * z ^ (n - 2 * k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
    have hodd0 :
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
          (M.charpoly.coeff (n - j) : ℂ) * z ^ (n - j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hj_lt, hj_not_even⟩ := Finset.mem_filter.mp hj
        rw [signed_charpoly_coeff_odd_eq_zero s hs hSMS
          (Nat.not_even_iff_odd.mp hj_not_even) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt))]
        simp
    rw [hodd0, add_zero]
    refine (Finset.sum_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), even_two_mul k⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun j hj ↦ by
        obtain ⟨hj_lt, k, rfl⟩ := Finset.mem_filter.mp hj
        have hj' := Finset.mem_range.mp hj_lt
        exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩)
      (fun _ _ ↦ rfl)).symm
  rw [heval_sum, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hz_pow : z ^ (2 * k) = (-1 : ℂ) ^ k * (x : ℂ) ^ (2 * k) := by
    simp only [z, mul_pow, pow_mul, Complex.I_sq]
  have hz_split : z ^ n = z ^ (n - 2 * k) * z ^ (2 * k) := by
    rw [← pow_add, Nat.sub_add_cancel hkle]
  have h1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 : (x : ℂ) ^ (2 * k) * ((x : ℂ) ^ (2 * k))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx))
  push_cast
  calc
    (M.charpoly.coeff (n - 2 * k) : ℂ) * z ^ (n - 2 * k)
        = (M.charpoly.coeff (n - 2 * k) : ℂ) * z ^ (n - 2 * k) *
            (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((x : ℂ) ^ (2 * k) * ((x : ℂ) ^ (2 * k))⁻¹)) := by
          rw [h1, h2, mul_one, mul_one]
    _ = z ^ n * (((-1 : ℂ) ^ k * (M.charpoly.coeff (n - 2 * k) : ℂ)) * ((x : ℂ) ^ (2 * k))⁻¹) := by
          rw [hz_split, hz_pow]; ring

/-- A bipartite graph admits a `±1`-valued vertex signature anti-commuting with
`randicMatrix G`. -/
theorem exists_bipartite_sign_randicMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    ∃ s : V → ℝ, (∀ v : V, s v ^ 2 = 1) ∧
      Matrix.diagonal s * randicMatrix G * Matrix.diagonal s = -randicMatrix G := by
  classical
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  let s : V → ℝ := fun v ↦ if v ∈ A then 1 else -1
  refine ⟨s, fun v ↦ by by_cases hv : v ∈ A <;> simp [s, hv], ?_⟩
  ext u v
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.neg_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hadj : G.Adj u v
  · have hprod : s u * s v = -1 := by
      rcases hAB.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp [s, hu, Set.disjoint_right.mp hAB.disjoint hv]
      · simp [s, Set.disjoint_right.mp hAB.disjoint hu, hv]
    calc
      s u * randicMatrix G u v * s v = (s u * s v) * randicMatrix G u v := by ring
      _ = -randicMatrix G u v := by rw [hprod]; ring
  · simp [randicMatrix_apply, hadj]

/-- For a bipartite graph `G`, all odd-codimension coefficients of `randicCharpoly G` vanish. -/
theorem randicCharpoly_coeff_odd_eq_zero_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k : ℕ} (hk : Odd k) (hle : k ≤ Fintype.card V) :
    (randicCharpoly G).coeff (Fintype.card V - k) = 0 := by
  obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
  rw [randicCharpoly_def]
  exact signed_charpoly_coeff_odd_eq_zero s hs hSMS hk hle

/-- For a bipartite graph `G`, the alternating even-codimension coefficients
`(-1)^k * (randicCharpoly G).coeff (Fintype.card V - 2 * k)` are nonnegative. -/
theorem randicCharpoly_coeff_even_nonneg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (k : ℕ) (hle : 2 * k ≤ Fintype.card V) :
    0 ≤ (-1 : ℝ) ^ k * (randicCharpoly G).coeff (Fintype.card V - 2 * k) := by
  obtain ⟨s, hs, hSMS⟩ := exists_bipartite_sign_randicMatrix hbip
  rw [randicCharpoly_def]
  exact isSymm_signed_charpoly_coeff_even_nonneg (isSymm_randicMatrix G) s hs hSMS k hle

/-- **Bipartite Randić characteristic polynomial expansion**: for a bipartite graph `G` with
$n = |V|$ vertices, $\psi_R(G; x) = \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k b_{2k} x^{n - 2k}$
where $b_{2k} = (-1)^k a_{n - 2k} \ge 0$. -/
theorem randicCharpoly_eq_sum_even_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    let n := Fintype.card V
    let b := fun k : ℕ ↦ (-1 : ℝ) ^ k * (randicCharpoly G).coeff (n - 2 * k)
    randicCharpoly G =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ k * b k) * Polynomial.X ^ (n - 2 * k) := by
  intro n b
  have hdeg : (randicCharpoly G).natDegree = n := by
    rw [randicCharpoly_def]
    exact Matrix.charpoly_natDegree_eq_dim (randicMatrix G)
  have hexp :
      randicCharpoly G =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.monomial (n - j) ((randicCharpoly G).coeff (n - j)) := by
    refine (Polynomial.as_sum_range' (randicCharpoly G) (n + 1) (by omega)).trans ?_
    simpa only [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect
        (fun i ↦ Polynomial.monomial i ((randicCharpoly G).coeff i)) (n + 1)).symm
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd0 :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
        Polynomial.monomial (n - j) ((randicCharpoly G).coeff (n - j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj_lt, hj_not_even⟩ := Finset.mem_filter.mp hj
      rw [randicCharpoly_coeff_odd_eq_zero_of_isBipartite hbip
        (Nat.not_even_iff_odd.mp hj_not_even) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_lt)),
        map_zero]
  rw [hodd0, add_zero]
  refine (Finset.sum_bij (fun k _ ↦ 2 * k)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), even_two_mul k⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun j hj ↦ by
      obtain ⟨hj_lt, k, rfl⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_range.mp hj_lt
      exact ⟨k, Finset.mem_range.mpr (by omega), by ring⟩)
    (fun k _ ↦ by
      have hm1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      dsimp [b]
      rw [Polynomial.C_mul_X_pow_eq_monomial,
        show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (randicCharpoly G).coeff (n - 2 * k)) =
          (randicCharpoly G).coeff (n - 2 * k) by
          rw [← mul_assoc, hm1, one_mul]])).symm

end BipartiteCharpoly

end Papers.arxiv_2509_22539
