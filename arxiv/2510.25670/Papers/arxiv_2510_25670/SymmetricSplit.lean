module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_25670.ContourBootstrap
public import Papers.arxiv_2510_25670.Defs

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Lattice
import Papers.arxiv_2510_25670.SegmentIntegrals
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Symmetric Indefinite Two-Sided Singular Split and Theorem 4.1

This module formalizes the two-sided singular-split framework, Weyl sign preservation, the
eigengap-without-singular-value-gap counterexample, contour segment bounds, and Theorem 4.1 of
Section 4 (`\label{fullversionLA}`) in `arXiv:2510.25670v1`:

1. `TopSingularSplitAndWeyl`: two-sided top-`p` singular split `IsTopSingularSplit` on
   `topSymmIndexSet`, negation duality (`isTopSingularSplit_neg`), and Weyl sign/split
   preservation (`weyl_preserves_topSingularSplit`).
2. `CounterexampleWithoutSingValGap`: explicit `2 × 2` counterexample showing an eigengap alone
   does not prevent singular-vector flips (`counterexample_eigengap_without_singVal_gap`).
3. `ContourSegmentIntegrals`: scalar contour segment integrals `symmContourN1`–`symmContourN4`,
   `symmContourM1`, Lemmas 4.2–4.4 (`lemma_symmContourN1_bound`, `lemma_symmContourN3_bound`,
   `lemma_symmContourN2_N4_bound`), and half-contour bounds `symm_contourF1_pos_bound` and
   `symm_contourF1_neg_bound`.
4. `TheoremFourOne`: upper/lower spectral subsum bounds and Theorem 4.1
   (`symm_spectral_perturbation_bound`).

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_25670

section TopSingularSplitAndWeyl

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Two-sided index set `{0, ..., k - 1} ∪ {n - (p - k), ..., n - 1}` of `Fin n` selecting the
top `k` and bottom `p - k` eigenvalues of an `n × n` Hermitian matrix. -/
def topSymmIndexSet (n p k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.val < k ∨ n - (p - k) ≤ i.val)

/-- Definitional formula for `topSymmIndexSet`. -/
theorem topSymmIndexSet_def (n p k : ℕ) :
    topSymmIndexSet n p k =
      Finset.univ.filter (fun i : Fin n ↦ i.val < k ∨ n - (p - k) ≤ i.val) := by rfl

/-- Membership characterization for `topSymmIndexSet`. -/
@[simp]
theorem mem_topSymmIndexSet {n p k : ℕ} (i : Fin n) :
    i ∈ topSymmIndexSet n p k ↔ i.val < k ∨ n - (p - k) ≤ i.val := by
  simp [topSymmIndexSet_def]

/-- Cardinality of `topSymmIndexSet n p k` equals `p` whenever `k ≤ p ≤ n`. -/
theorem card_topSymmIndexSet {n p k : ℕ} (hkp : k ≤ p) (hpn : p ≤ n) :
    (topSymmIndexSet n p k).card = p := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - (p - k) ≤ i.val
  have hun : topSymmIndexSet n p k = S₁ ∪ S₂ := by ext i; simp [topSymmIndexSet_def, S₁, S₂]
  have hdj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hS₂ : S₂ = (Finset.univ.filter fun j : Fin n ↦ j.val < p - k).map
      Fin.revPerm.toEmbedding := by
    ext i; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun hi ↦ ⟨i.rev, by rw [Fin.val_rev]; omega, Fin.rev_rev i⟩,
      by rintro ⟨j, hj, rfl⟩; rw [Fin.val_rev]; omega⟩
  rw [hun, Finset.card_union_of_disjoint hdj, Fin.card_filter_val_lt,
    min_eq_right (hkp.trans hpn), hS₂, Finset.card_map, Fin.card_filter_val_lt,
    min_eq_right (by omega)]
  omega

/-- Predicate asserting that the top `p` singular values of a Hermitian matrix `A` split cleanly
into the top `k` positive eigenvalues `λ_0, ..., λ_{k-1} > 0` and bottom `p - k` nonpositive
eigenvalues `λ_{n-(p-k)}, ..., λ_{n-1} ≤ 0`. -/
def IsTopSingularSplit {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (p k : ℕ) : Prop :=
  1 ≤ k ∧ k < p ∧ p < n ∧ (∀ i : Fin n, i.val < k → 0 < eigval hA i) ∧
    (∀ i : Fin n, n - (p - k) ≤ i.val → eigval hA i ≤ 0) ∧
    (∀ i ∈ topSymmIndexSet n p k, ∀ j ∉ topSymmIndexSet n p k, |eigval hA j| ≤ |eigval hA i|)

/-- Definitional formula for `IsTopSingularSplit`. -/
theorem isTopSingularSplit_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (p k : ℕ) :
    IsTopSingularSplit hA p k ↔
      1 ≤ k ∧ k < p ∧ p < n ∧ (∀ i : Fin n, i.val < k → 0 < eigval hA i) ∧
        (∀ i : Fin n, n - (p - k) ≤ i.val → eigval hA i ≤ 0) ∧
        (∀ i ∈ topSymmIndexSet n p k, ∀ j ∉ topSymmIndexSet n p k,
          |eigval hA j| ≤ |eigval hA i|) := by rfl

/-- Simplification characterization of `IsTopSingularSplit`. -/
@[simp]
theorem isTopSingularSplit_iff {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian} {p k : ℕ} :
    IsTopSingularSplit hA p k ↔
      1 ≤ k ∧ k < p ∧ p < n ∧ (∀ i : Fin n, i.val < k → 0 < eigval hA i) ∧
        (∀ i : Fin n, n - (p - k) ≤ i.val → eigval hA i ≤ 0) ∧
        (∀ i ∈ topSymmIndexSet n p k, ∀ j ∉ topSymmIndexSet n p k,
          |eigval hA j| ≤ |eigval hA i|) := by rfl

/-- Extraction of `1 ≤ k` from `IsTopSingularSplit hA p k`. -/
theorem IsTopSingularSplit.one_le_k {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian}
    {p k : ℕ} (h : IsTopSingularSplit hA p k) : 1 ≤ k := (isTopSingularSplit_iff.mp h).1

/-- Extraction of `k < p` from `IsTopSingularSplit hA p k`. -/
theorem IsTopSingularSplit.k_lt_p {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian}
    {p k : ℕ} (h : IsTopSingularSplit hA p k) : k < p := (isTopSingularSplit_iff.mp h).2.1

/-- Extraction of `p < n` from `IsTopSingularSplit hA p k`. -/
theorem IsTopSingularSplit.p_lt_n {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian}
    {p k : ℕ} (h : IsTopSingularSplit hA p k) : p < n := (isTopSingularSplit_iff.mp h).2.2.1

/-- Extraction of `k < n` from `IsTopSingularSplit hA p k`. -/
theorem IsTopSingularSplit.k_lt_n {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian}
    {p k : ℕ} (h : IsTopSingularSplit hA p k) : k < n := lt_trans h.k_lt_p h.p_lt_n

/-- Negating a matrix preserves all of its singular values. -/
theorem singVal_neg (A : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) :
    singVal (-A) i = singVal A i := by
  by_cases hi : i < n
  · refine (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp ?_
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let u := orderedEigenbasis hG
    have hhe (M : Matrix (Fin n) (Fin n) 𝕜) (hM : Mᴴ * M = Aᴴ * A) (k : Fin n) :
        (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (u k) =
          (eigval hG k : 𝕜) • u k := by
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hM]
      exact isOrderedEigenbasis_iff.mp (isOrderedEigenbasis_orderedEigenbasis hG) k
    rw [singVal_def, singVal_def,
      (-A).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis u
        (eigval_antitone hG) (hhe (-A) (by rw [Matrix.conjTranspose_neg, neg_mul_neg])) ⟨i, hi⟩,
      A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis u
        (eigval_antitone hG) (hhe A rfl) ⟨i, hi⟩]
  · rw [singVal_of_ge _ (not_lt.mp hi), singVal_of_ge _ (not_lt.mp hi)]

/-- Negating a Hermitian matrix equates the `(p - k)`-th eigengap of `-A` with the
`(n - (p - k))`-th eigengap of `A`. -/
theorem eigengap_neg_eq {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {p k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    eigengap hA.neg (p - k) (by omega) (by omega) =
      eigengap hA (n - (p - k)) (by omega) (by omega) := by
  have h1 : (⟨p - k - 1, by omega⟩ : Fin n).rev = ⟨n - (p - k), by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have h2 : (⟨p - k, by omega⟩ : Fin n).rev = ⟨n - (p - k) - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [eigengap_def, eigengap_def, eigval_neg hA, eigval_neg hA, h1, h2]; ring

private lemma singVal_pred_le_abs_eigval_of_topSplit {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) :
    (∀ i ∈ topSymmIndexSet n p k, singVal A (p - 1) ≤ |eigval hA i|) ∧
      (∀ j ∉ topSymmIndexSet n p k, |eigval hA j| ≤ singVal A p) := by
  classical
  obtain ⟨hk1, hkp, hpn, _, _, hord⟩ := isTopSingularSplit_iff.mp hsplit
  let S := topSymmIndexSet n p k
  have hpS : S.card = p := card_topSymmIndexSet hkp.le hpn.le
  obtain ⟨σ, hσ⟩ := exists_perm_singVal_eq_abs_eigval hA
  have hanti : Antitone (fun m : Fin n ↦ |eigval hA (σ m)|) := fun a b hab ↦ by
    dsimp only; rw [← hσ a, ← hσ b]; exact singVal_antitone A hab
  have hlb (m : Fin n) (hm : m.val < p) : singVal A (p - 1) ≤ |eigval hA (σ m)| := by
    rw [hσ ⟨p - 1, by omega⟩]; exact hanti (Fin.le_def.mpr (by dsimp; omega))
  have hub (m : Fin n) (hm : p ≤ m.val) : |eigval hA (σ m)| ≤ singVal A p := by
    rw [hσ ⟨p, hpn⟩]; exact hanti (Fin.le_def.mpr hm)
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    let F := Finset.univ.filter fun m : Fin n ↦ m.val < p
    have hTS : F.map σ.toEmbedding = S := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨m, hmF, rfl⟩ := Finset.mem_map.mp hx; by_contra hxS
      exact (hlb m (Finset.mem_filter.mp hmF).2).not_gt ((hord i hi (σ m) hxS).trans_lt hlt))
      (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hpn.le, hpS])
    have hi' : i ∈ S := hi; rw [← hTS] at hi'
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_map.mp hi'
    exact (hlb m (Finset.mem_filter.mp hmF).2).not_gt hlt
  · by_contra hgt; push Not at hgt
    let F := Finset.univ.filter fun m : Fin n ↦ p ≤ m.val
    have hFc : F.card = n - p := by
      rw [show F = (Finset.univ.filter fun m : Fin n ↦ m.val < p)ᶜ from by ext m; simp [F],
        Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hpn.le]
    have hTS : F.map σ.toEmbedding = Sᶜ := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨m, hmF, rfl⟩ := Finset.mem_map.mp hx
      rw [Finset.mem_compl]; intro hxS
      linarith [hub m (Finset.mem_filter.mp hmF).2, hord (σ m) hxS j hj])
      (by rw [Finset.card_map, hFc, Finset.card_compl, Fintype.card_fin, hpS])
    have hj' : j ∈ Sᶜ := Finset.mem_compl.mpr hj; rw [← hTS] at hj'
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_map.mp hj'
    exact (hub m (Finset.mem_filter.mp hmF).2).not_gt hgt

/-- Strict singular-value gap `σ_p < σ_{p-1}` forces strict absolute-eigenvalue separation
between `topSymmIndexSet n p k` and its complement. -/
theorem strict_abs_eigval_sep_of_singVal_lt {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    ∀ i ∈ topSymmIndexSet n p k, ∀ j ∉ topSymmIndexSet n p k, |eigval hA j| < |eigval hA i| := by
  obtain ⟨h1, h2⟩ := singVal_pred_le_abs_eigval_of_topSplit hA hsplit
  exact fun i hi j hj ↦ (h2 j hj).trans_lt (hsv.trans_le (h1 i hi))

/-- Under `IsTopSingularSplit hA p k` and `singVal A p < singVal A (p - 1)`, the negated matrix
`-A` satisfies `IsTopSingularSplit hA.neg p (p - k)`. -/
theorem isTopSingularSplit_neg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {p k : ℕ}
    (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    IsTopSingularSplit hA.neg p (p - k) := by
  have hsep := strict_abs_eigval_sep_of_singVal_lt hA hsplit hsv
  obtain ⟨hk1, hkp, hpn, hpos, hnonpos, hord⟩ := isTopSingularSplit_iff.mp hsplit
  let q := n - (p - k)
  have hq_ne : eigval hA ⟨q, by omega⟩ ≠ 0 := fun h0 ↦ by
    have hlt := hsep ⟨q, by omega⟩ (by rw [mem_topSymmIndexSet]; right; dsimp [q]; omega)
      ⟨k, by omega⟩ (by rw [mem_topSymmIndexSet]; push Not; dsimp; omega)
    rw [h0, abs_zero] at hlt; exact (abs_nonneg _).not_gt hlt
  have hq_neg := lt_of_le_of_ne (hnonpos ⟨q, by omega⟩ (by dsimp [q]; omega)) hq_ne
  rw [isTopSingularSplit_iff]
  refine ⟨by omega, by omega, hpn, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [eigval_neg hA]
    linarith [eigval_antitone hA (Fin.le_def.mpr (by rw [Fin.val_rev]; dsimp [q]; omega) :
      (⟨q, by omega⟩ : Fin n) ≤ i.rev)]
  · rw [eigval_neg hA]; linarith [hpos i.rev (by rw [Fin.val_rev]; omega)]
  · have hi_r : i.rev ∈ topSymmIndexSet n p k := by
      rw [mem_topSymmIndexSet] at hi ⊢; rw [Fin.val_rev]; rcases hi with h1 | h2 <;> omega
    have hj_r : j.rev ∉ topSymmIndexSet n p k := by
      rw [mem_topSymmIndexSet] at hj ⊢; rw [Fin.val_rev]; push Not at hj ⊢; omega
    rw [eigval_neg hA, eigval_neg hA, abs_neg, abs_neg]; exact hord i.rev hi_r j.rev hj_r

/-- Automatic positivity and scale bounds implied by `IsTopSingularSplit hA p k` and
`singVal A p < singVal A (p - 1)`. -/
theorem topSingularSplit_pos_and_scale_bounds {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    0 < singVal A 0 ∧
      0 < eigengap hA k hsplit.one_le_k hsplit.k_lt_n ∧
      0 < eigengap hA (n - (p - k))
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega) ∧
      eigengap hA k hsplit.one_le_k hsplit.k_lt_n ≤ 2 * singVal A 0 ∧
      0 ≤ eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
        eigengap hA k hsplit.one_le_k hsplit.k_lt_n / 2 := by
  have hsep := strict_abs_eigval_sep_of_singVal_lt hA hsplit hsv
  obtain ⟨hk1, hkp, hpn, hpos, hnonpos, _⟩ := isTopSingularSplit_iff.mp hsplit
  let q := n - (p - k)
  have hsk := hsep ⟨k - 1, by omega⟩ (by rw [mem_topSymmIndexSet]; left; dsimp; omega)
    ⟨k, by omega⟩ (by rw [mem_topSymmIndexSet]; push Not; dsimp; omega)
  rw [abs_of_pos (hpos ⟨k - 1, by omega⟩ (by dsimp; omega))] at hsk
  have hsq := hsep ⟨q, by omega⟩ (by rw [mem_topSymmIndexSet]; right; dsimp [q]; omega)
    ⟨q - 1, by omega⟩ (by rw [mem_topSymmIndexSet]; push Not; dsimp [q]; omega)
  rw [abs_of_nonpos (hnonpos ⟨q, by omega⟩ (by dsimp [q]; omega))] at hsq
  refine ⟨(singVal_nonneg A p).trans_lt (hsv.trans_le (singVal_antitone A (Nat.zero_le _))),
    by rw [eigengap_def]; linarith [le_abs_self (eigval hA ⟨k, by omega⟩)],
    by rw [eigengap_def]; linarith [neg_le_abs (eigval hA ⟨q - 1, by omega⟩)],
    by rw [singVal_zero_eq_l2_opNorm]; exact eigengap_le_two_mul_l2_opNorm hA k hk1 (by omega),
    by rw [eigengap_def]; linarith [neg_le_abs (eigval hA ⟨k, by omega⟩)]⟩

/-- **Weyl Sign and Two-Sided Singular-Split Preservation.** Under `2 * ‖E‖ < σ_p - σ_{p+1}`,
a Hermitian perturbation `E` preserves `IsTopSingularSplit` at `(p, k)`, preserves the index set
of the top `p` singular values in `Matrix.truncatedSVD p`, and splits the approximation error
into top-`k` and bottom-`(p - k)` spectral subsum differences. -/
theorem weyl_preserves_topSingularSplit {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hsvgap : 2 * ‖E‖ < singVal A (p - 1) - singVal A p) :
    (∀ i ∈ topSymmIndexSet n p k, ∀ j ∉ topSymmIndexSet n p k,
        |eigval hA j| < |eigval hA i| ∧ |eigval (hA.add hE) j| < |eigval (hA.add hE) i|) ∧
      IsTopSingularSplit (hA.add hE) p k ∧
      0 < eigval (hA.add hE)
        ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ ∧
      eigval (hA.add hE) ⟨n - (p - k), by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega⟩ < 0 ∧
      A.truncatedSVD p = spectralSubsum hA u (topSymmIndexSet n p k) ∧
      (A + E).truncatedSVD p = spectralSubsum (hA.add hE) v (topSymmIndexSet n p k) ∧
      ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
        ‖spectralSubsum (hA.add hE) v (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) -
            spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ i.val < k))‖ +
          ‖spectralSubsum (hA.add hE) v
              (Finset.univ.filter (fun i : Fin n ↦ n - (p - k) ≤ i.val)) -
            spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ n - (p - k) ≤ i.val))‖ := by
  classical
  have hsv : singVal A p < singVal A (p - 1) := by linarith [norm_nonneg E]
  obtain ⟨hsv_in, hsv_out⟩ := singVal_pred_le_abs_eigval_of_topSplit hA hsplit
  have hsepA := strict_abs_eigval_sep_of_singVal_lt hA hsplit hsv
  obtain ⟨hk1, hkp, hpn, hpos, hnonpos, _⟩ := isTopSingularSplit_iff.mp hsplit
  let S := topSymmIndexSet n p k
  have hw : ∀ i : Fin n, |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ := fun i ↦ by
    simpa using abs_eigval_sub_le (hA.add hE) hA i
  have hsepAE : ∀ i ∈ S, ∀ j ∉ S, |eigval (hA.add hE) j| < |eigval (hA.add hE) i| := by
    intro i hi j hj
    have h1 := abs_sub_abs_le_abs_sub (eigval hA i) (eigval (hA.add hE) i)
    have h2 := abs_sub_abs_le_abs_sub (eigval (hA.add hE) j) (eigval hA j)
    rw [abs_sub_comm] at h1; linarith [hw i, hw j, hsv_in i hi, hsv_out j hj]
  have hk_pos : 0 < eigval (hA.add hE) ⟨k - 1, by omega⟩ := by
    have h1 := (abs_le.mp (hw ⟨k - 1, by omega⟩)).1
    have h2 := hsv_in ⟨k - 1, by omega⟩ (by rw [mem_topSymmIndexSet]; left; dsimp; omega)
    rw [abs_of_pos (hpos ⟨k - 1, by omega⟩ (by dsimp; omega))] at h2
    linarith [singVal_nonneg A p]
  have hq_neg : eigval (hA.add hE) ⟨n - (p - k), by omega⟩ < 0 := by
    have h1 := (abs_le.mp (hw ⟨n - (p - k), by omega⟩)).2
    have h2 := hsv_in ⟨n - (p - k), by omega⟩ (by rw [mem_topSymmIndexSet]; right; dsimp; omega)
    rw [abs_of_nonpos (hnonpos ⟨n - (p - k), by omega⟩ (by dsimp; omega))] at h2
    linarith [singVal_nonneg A p]
  have hsplitAE : IsTopSingularSplit (hA.add hE) p k := by
    rw [isTopSingularSplit_iff]
    refine ⟨hk1, hkp, hpn, fun i hi ↦ hk_pos.trans_le (eigval_antitone (hA.add hE)
        (Fin.le_def.mpr (by dsimp; omega))),
      fun i hi ↦ ((eigval_antitone (hA.add hE) (Fin.le_def.mpr (by dsimp; omega))).trans_lt
        hq_neg).le,
      fun i hi j hj ↦ (hsepAE i hi j hj).le⟩
  have hpS : S.card = p := card_topSymmIndexSet hkp.le hpn.le
  have hsvdA := truncatedSVD_eq_spectralSubsum_of_gap hA hu hpS hsepA
  have hsvdAE := truncatedSVD_eq_spectralSubsum_of_gap (hA.add hE) hv hpS hsepAE
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - (p - k) ≤ i.val
  have hun : S = S₁ ∪ S₂ := by ext i; simp [S, S₁, S₂, topSymmIndexSet_def]
  have hdj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hsp : ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      ‖spectralSubsum (hA.add hE) v S₁ - spectralSubsum hA u S₁‖ +
        ‖spectralSubsum (hA.add hE) v S₂ - spectralSubsum hA u S₂‖ := by
    rw [hsvdAE, hsvdA, hun, spectralSubsum_union_disjoint (hA.add hE) v hdj,
      spectralSubsum_union_disjoint hA u hdj,
      show (spectralSubsum (hA.add hE) v S₁ + spectralSubsum (hA.add hE) v S₂) -
          (spectralSubsum hA u S₁ + spectralSubsum hA u S₂) =
        (spectralSubsum (hA.add hE) v S₁ - spectralSubsum hA u S₁) +
          (spectralSubsum (hA.add hE) v S₂ - spectralSubsum hA u S₂) by abel]
    exact norm_add_le _ _
  exact ⟨fun i hi j hj ↦ ⟨hsepA i hi j hj, hsepAE i hi j hj⟩,
    hsplitAE, hk_pos, hq_neg, hsvdA, hsvdAE, hsp⟩

end TopSingularSplitAndWeyl

section CounterexampleWithoutSingValGap

private lemma isHermitian_diagonal_two (a b : ℝ) :
    (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl

private lemma eigval_diagonal_two {a b : ℝ} (hba : b ≤ a)
    (hM : (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) (i : Fin 2) :
    eigval hM i = ![a, b] i :=
  eigval_eq_of_eigenbasis hM (EuclideanSpace.basisFun (Fin 2) ℝ)
    (fun j k hjk ↦ by fin_cases j <;> fin_cases k <;> simp_all)
    (fun k ↦ by ext j; fin_cases k <;> fin_cases j <;> simp [Matrix.toLpLin_apply]) i

private lemma l2_opNorm_diagonal_two (a b : ℝ) :
    ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max |a| |b| := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; simp [Real.norm_eq_abs]

private lemma diag2_rank1_svd {a b : ℝ} (hba : b ≤ a) (j₀ : Fin 2)
    (hsep : ∀ i ∈ ({j₀} : Finset (Fin 2)), ∀ j ∉ ({j₀} : Finset (Fin 2)),
      |![a, b] j| < |![a, b] i|) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    singVal M 0 = |![a, b] j₀| ∧ singVal M 1 = (if j₀ = 0 then |b| else |a|) ∧
      M.truncatedSVD 1 = Matrix.diagonal (if j₀ = 0 then ![a, 0] else ![0, b]) := by
  intro M
  have hM := isHermitian_diagonal_two a b
  have heig := eigval_diagonal_two hba hM
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu : IsOrderedEigenbasis hM u := isOrderedEigenbasis_iff.mpr fun i ↦ by
    rw [heig i]; ext j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.toLpLin_apply]
  have hsepM : ∀ i ∈ ({j₀} : Finset (Fin 2)), ∀ j ∉ ({j₀} : Finset (Fin 2)),
      |eigval hM j| < |eigval hM i| := fun i hi j hj ↦ by
    rw [heig i, heig j]; exact hsep i hi j hj
  obtain ⟨⟨i, hi, h0⟩, _⟩ :=
    exists_singVal_pred_eq_of_gap hM (Finset.card_singleton j₀) le_rfl hsepM
  obtain ⟨⟨j, hj, h1⟩, _⟩ :=
    exists_singVal_eq_of_gap hM (Finset.card_singleton j₀) (by decide) hsepM
  have hsvd : M.truncatedSVD 1 = Matrix.diagonal (if j₀ = 0 then ![a, 0] else ![0, b]) := by
    rw [truncatedSVD_eq_spectralSubsum_of_gap hM hu (Finset.card_singleton j₀) hsepM,
      spectralSubsum_def, Finset.sum_singleton, heig j₀]
    fin_cases j₀ <;> ext p q <;> fin_cases p <;> fin_cases q <;> simp [u, outerMatrix_apply]
  refine ⟨by rw [h0, Finset.mem_singleton.mp hi, heig j₀], ?_, hsvd⟩
  rw [h1, heig j]; fin_cases j₀ <;> fin_cases j <;> simp_all

/-- **Explicit `2 × 2` Counterexample Without Singular-Value Gap.** For `A = diag(30√m, -28√m)`
and `E = diag(-2√m, -2√m)` (`1 ≤ m`), the eigenvalue gap satisfies `4 * ‖E‖ ≤ δ_1`, yet
`2 * ‖E‖ > σ_1 - σ_2` and the rank-`1` truncated SVD flips from the first to the second
coordinate with jump `‖(A + E)_1 - A_1‖ = 30√m`. -/
theorem counterexample_eigengap_without_singVal_gap {m : ℕ} (hm : 1 ≤ m) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![30 * Real.sqrt m, -28 * Real.sqrt m]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2 * Real.sqrt m, -2 * Real.sqrt m]
    ∃ (hA : A.IsHermitian) (hE : E.IsHermitian),
      4 * ‖E‖ ≤ eigengap hA 1 le_rfl (by omega) ∧
      singVal A 0 - singVal A 1 < 2 * ‖E‖ ∧ singVal A 0 = |eigval hA 0| ∧
      A.truncatedSVD 1 = Matrix.diagonal ![30 * Real.sqrt m, 0] ∧
      |eigval (hA.add hE) 0| < singVal (A + E) 0 ∧
      (A + E).truncatedSVD 1 = Matrix.diagonal ![0, -30 * Real.sqrt m] ∧
      ‖(A + E).truncatedSVD 1 - A.truncatedSVD 1‖ = 30 * Real.sqrt m := by
  intro A E
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hA := isHermitian_diagonal_two (30 * Real.sqrt m) (-28 * Real.sqrt m)
  have hE := isHermitian_diagonal_two (-2 * Real.sqrt m) (-2 * Real.sqrt m)
  have hnormE : ‖E‖ = 2 * Real.sqrt m := by
    rw [l2_opNorm_diagonal_two, max_self, abs_of_neg (by linarith)]; ring
  have heigA := eigval_diagonal_two (by linarith) hA
  have hgapA : eigengap hA 1 le_rfl (by omega) = 58 * Real.sqrt m := by
    rw [eigengap_def, show (⟨1 - 1, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, heigA 0, heigA 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  obtain ⟨hsvA0, hsvA1, hsvdA⟩ := diag2_rank1_svd (a := 30 * Real.sqrt m)
    (b := -28 * Real.sqrt m) (by linarith) 0 fun i hi j hj ↦ by
      obtain rfl := Finset.mem_singleton.mp hi; fin_cases j
      · simp at hj
      · change |-28 * Real.sqrt m| < |30 * Real.sqrt m|
        rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  simp only [↓reduceIte, Matrix.cons_val_zero] at hsvA0 hsvA1 hsvdA
  have hAE_eq : A + E = Matrix.diagonal ![28 * Real.sqrt m, -30 * Real.sqrt m] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, E] <;> ring
  have hD := isHermitian_diagonal_two (28 * Real.sqrt m) (-30 * Real.sqrt m)
  have heigAE : ∀ i : Fin 2, eigval (hA.add hE) i = ![28 * Real.sqrt m, -30 * Real.sqrt m] i :=
    fun i ↦ (eigval_congr hAE_eq (hA.add hE) hD i).trans (eigval_diagonal_two (by linarith) hD i)
  obtain ⟨hsvAE0, _, hsvdAE⟩ := diag2_rank1_svd (a := 28 * Real.sqrt m)
    (b := -30 * Real.sqrt m) (by linarith) 1 fun i hi j hj ↦ by
      obtain rfl := Finset.mem_singleton.mp hi; fin_cases j
      · change |28 * Real.sqrt m| < |-30 * Real.sqrt m|
        rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
      · simp at hj
  simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_one] at hsvAE0 hsvdAE
  rw [← hAE_eq] at hsvAE0 hsvdAE
  have hdiff : (A + E).truncatedSVD 1 - A.truncatedSVD 1 =
      Matrix.diagonal ![-30 * Real.sqrt m, -30 * Real.sqrt m] := by
    rw [hsvdAE, hsvdA]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hA, hE, by linarith,
    by rw [hsvA0, hsvA1, abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith,
    by rw [hsvA0, heigA 0]; rfl, hsvdA,
    by rw [hsvAE0, heigAE 0]; simp only [Matrix.cons_val_zero]
       rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith,
    hsvdAE, by rw [hdiff, l2_opNorm_diagonal_two, max_self, abs_of_neg (by linarith)]; ring⟩

end CounterexampleWithoutSingValGap

section ContourSegmentIntegrals

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Scalar left vertical segment integral `N₁` along `x = a₀, y ∈ [-T, T]`. -/
noncomputable def symmContourN1 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ T : ℝ) : ℝ :=
  ∫ t : ℝ in (-T)..T, ‖(a₀ : ℂ) + (t : ℂ) * Complex.I‖ /
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
      ‖(a₀ : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2)

/-- Definitional formula for `symmContourN1`. -/
theorem symmContourN1_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ T : ℝ) :
    symmContourN1 hA hn a₀ T = ∫ t : ℝ in (-T)..T, ‖(a₀ : ℂ) + (t : ℂ) * Complex.I‖ /
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
        ‖(a₀ : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2) := by rfl

/-- Scalar top horizontal segment integral `N₂` along `x ∈ [a₀, a₁], y = T`. -/
noncomputable def symmContourN2 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ a₁ T : ℝ) : ℝ :=
  ∫ x : ℝ in a₀..a₁, ‖(x : ℂ) + (T : ℂ) * Complex.I‖ /
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
      ‖(x : ℂ) + (T : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2)

/-- Definitional formula for `symmContourN2`. -/
theorem symmContourN2_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ a₁ T : ℝ) :
    symmContourN2 hA hn a₀ a₁ T = ∫ x : ℝ in a₀..a₁, ‖(x : ℂ) + (T : ℂ) * Complex.I‖ /
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
        ‖(x : ℂ) + (T : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2) := by rfl

/-- Scalar right vertical segment integral `N₃` along `x = a₁, y ∈ [-T, T]`. -/
noncomputable def symmContourN3 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₁ T : ℝ) : ℝ :=
  ∫ t : ℝ in (-T)..T, ‖(a₁ : ℂ) + (t : ℂ) * Complex.I‖ /
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
      ‖(a₁ : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2)

/-- Definitional formula for `symmContourN3`. -/
theorem symmContourN3_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₁ T : ℝ) :
    symmContourN3 hA hn a₁ T = ∫ t : ℝ in (-T)..T, ‖(a₁ : ℂ) + (t : ℂ) * Complex.I‖ /
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
        ‖(a₁ : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2) := by rfl

/-- Scalar bottom horizontal segment integral `N₄` along `x ∈ [a₀, a₁], y = -T`. -/
noncomputable def symmContourN4 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ a₁ T : ℝ) : ℝ :=
  ∫ x : ℝ in a₀..a₁, ‖(x : ℂ) - (T : ℂ) * Complex.I‖ /
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
      ‖(x : ℂ) - (T : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2)

/-- Definitional formula for `symmContourN4`. -/
theorem symmContourN4_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hn : 1 ≤ n) (a₀ a₁ T : ℝ) :
    symmContourN4 hA hn a₀ a₁ T = ∫ x : ℝ in a₀..a₁, ‖(x : ℂ) - (T : ℂ) * Complex.I‖ /
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
        ‖(x : ℂ) - (T : ℂ) * Complex.I - (eigval hA i : ℂ)‖ ^ 2) := by rfl

/-- Left vertical resolvent contour integral `M₁ = ∫_{-T}^T ‖z (zI - A)^{-1} E (zI - A)^{-1}‖ dt`
at `z = a₀ + i t`. -/
noncomputable def symmContourM1 (A E : Matrix (Fin n) (Fin n) 𝕜) (a₀ T : ℝ) : ℝ :=
  ∫ t : ℝ in (-T)..T, ‖((a₀ : ℂ) + (t : ℂ) * Complex.I) •
    (matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I) *
      toComplexMatrix E * matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I))‖

/-- Definitional formula for `symmContourM1`. -/
theorem symmContourM1_def (A E : Matrix (Fin n) (Fin n) 𝕜) (a₀ T : ℝ) :
    symmContourM1 A E a₀ T = ∫ t : ℝ in (-T)..T, ‖((a₀ : ℂ) + (t : ℂ) * Complex.I) •
      (matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I) *
        toComplexMatrix E * matResolvent (toComplexMatrix A) ((a₀ : ℂ) + (t : ℂ) * Complex.I))‖ :=
  by rfl

private lemma norm_ofReal_add_ofReal_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal (x y r : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 = (x - r) ^ 2 + y ^ 2 := by
  rw [show (x : ℂ) + (y : ℂ) * Complex.I - (r : ℂ) = ((x - r : ℝ) : ℂ) + (y : ℂ) * Complex.I by
    push_cast; ring, norm_ofReal_add_ofReal_mul_I, Real.sq_sqrt (by positivity)]

private lemma norm_sq_ofReal_sub_ofReal_mul_I_sub_ofReal (x y r : ℝ) :
    ‖(x : ℂ) - (y : ℂ) * Complex.I - (r : ℂ)‖ ^ 2 = (x - r) ^ 2 + y ^ 2 := by
  rw [show (x : ℂ) - (y : ℂ) * Complex.I - (r : ℂ) =
      ((x - r : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_ofReal_add_ofReal_mul_I, Real.sq_sqrt (by positivity), neg_sq]

/-- Any matrix whose eigenvalues avoid `a` and `b` has no eigenvalues on
`rectFrontierSet a b T`. -/
theorem avoid_rectFrontierSet_of_ne {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {a b T : ℝ} (hT : 0 < T) (havoid : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b) :
    ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ) := by
  intro z hz i heq; rw [rectFrontierSet_def] at hz
  rcases hz with ((⟨t, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨x, _, rfl⟩
  · have h := congrArg Complex.re heq; simp at h; exact (havoid i).1 h.symm
  · have h := congrArg Complex.im heq; simp at h; linarith
  · have h := congrArg Complex.re heq; simp at h; exact (havoid i).2 h.symm
  · have h := congrArg Complex.im heq; simp at h; linarith

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `z ↦ ‖z • ((zI - A)⁻¹ E (zI - A)⁻¹)‖` on any set `S ⊆ ℂ` avoiding the
eigenvalues of `A`. -/
theorem continuousOn_resolventSandwichNorm {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (E : Matrix (Fin n) (Fin n) 𝕜) {S : Set ℂ}
    (havoid : ∀ z ∈ S, ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    ContinuousOn (fun z : ℂ ↦ ‖z • (matResolvent (toComplexMatrix A) z * toComplexMatrix E *
      matResolvent (toComplexMatrix A) z)‖) S := by
  let u := orderedEigenbasis hA
  have hres : Set.EqOn (matResolvent (toComplexMatrix A))
      (fun z ↦ ∑ i : Fin n,
        (z - (eigval hA i : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u i) (u i))) S :=
    fun z hz ↦ matResolvent_toComplexMatrix_eq_sum hA (isOrderedEigenbasis_orderedEigenbasis hA)
      (havoid z hz)
  have hc_res : ContinuousOn (matResolvent (toComplexMatrix A)) S :=
    (continuousOn_sum Finset.univ fun i _ ↦ ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz ↦ sub_ne_zero.mpr (havoid z hz i)).smul continuousOn_const).congr hres
  exact (continuousOn_id.smul ((hc_res.mul continuousOn_const).mul hc_res)).norm

private lemma continuous_dsq_comp {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) {γ : ℝ → ℂ} (hγ : Continuous γ) :
    Continuous (fun t : ℝ ↦ Finset.univ.inf' hne fun i : Fin n ↦ ‖γ t - (eigval hA i : ℂ)‖ ^ 2) :=
  Continuous.finset_inf'_apply hne (f := fun i t ↦ ‖γ t - (eigval hA i : ℂ)‖ ^ 2) fun _ _ ↦
    ((hγ.sub continuous_const).norm).pow 2

/-- Bounds a segment integral of `‖γ(t) • ((γ(t)I - A)⁻¹ E (γ(t)I - A)⁻¹)‖` along a
rectangular contour segment `γ` by `‖E‖` times the scalar minimum-distance-squared integral. -/
theorem seg_resolvent_le_mul_scalar {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) (hn : 1 ≤ n) {a b T c d : ℝ} (hcd : c ≤ d) (hT : 0 < T)
    (havoid : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b) {γ : ℝ → ℂ} (hγc : Continuous γ)
    (hγm : ∀ t ∈ Set.Icc c d, γ t ∈ rectFrontierSet a b T) :
    (∫ t : ℝ in c..d, ‖(γ t) • (matResolvent (toComplexMatrix A) (γ t) * toComplexMatrix E *
        matResolvent (toComplexMatrix A) (γ t))‖) ≤
      ‖E‖ * ∫ t : ℝ in c..d,
        ‖γ t‖ / (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i : Fin n ↦
          ‖γ t - (eigval hA i : ℂ)‖ ^ 2) := by
  have hav_fr := avoid_rectFrontierSet_of_ne hA hT havoid
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let dsq : ℂ → ℝ := fun z ↦ Finset.univ.inf' hne fun i : Fin n ↦ ‖z - (eigval hA i : ℂ)‖ ^ 2
  have hdsq_pos : ∀ z ∈ rectFrontierSet a b T, 0 < dsq z := fun z hz ↦
    (Finset.lt_inf'_iff _).mpr fun i _ ↦
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hav_fr z hz i)))
  have hγu : ∀ t ∈ Set.uIcc c d, γ t ∈ rectFrontierSet a b T := fun t ht ↦ by
    rw [Set.uIcc_of_le hcd] at ht; exact hγm t ht
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hcd
    (((continuousOn_resolventSandwichNorm hA E hav_fr).comp
      hγc.continuousOn hγu).intervalIntegrable)
    ((((continuous_norm.comp hγc).continuousOn.div (continuous_dsq_comp hA hne hγc).continuousOn
      fun t ht ↦ (hdsq_pos (γ t) (hγu t ht)).ne').intervalIntegrable).const_mul ‖E‖)
    fun t ht ↦ ?_
  have hd_pos : 0 < Real.sqrt (dsq (γ t)) := Real.sqrt_pos.mpr (hdsq_pos (γ t) (hγm t ht))
  have hres := l2_opNorm_matResolvent_toComplexMatrix_le hA hd_pos fun i ↦
    (sq_le_sq₀ hd_pos.le (norm_nonneg _)).mp (by
      rw [Real.sq_sqrt (hdsq_pos (γ t) (hγm t ht)).le]
      exact Finset.inf'_le (f := fun j : Fin n ↦ ‖γ t - (eigval hA j : ℂ)‖ ^ 2)
        (Finset.mem_univ i))
  have hprod : ‖matResolvent (toComplexMatrix A) (γ t) * toComplexMatrix E *
      matResolvent (toComplexMatrix A) (γ t)‖ ≤ (dsq (γ t))⁻¹ * ‖E‖ := by
    calc ‖matResolvent (toComplexMatrix A) (γ t) * toComplexMatrix E *
            matResolvent (toComplexMatrix A) (γ t)‖
        ≤ ‖matResolvent (toComplexMatrix A) (γ t)‖ * ‖toComplexMatrix E‖ *
            ‖matResolvent (toComplexMatrix A) (γ t)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.sqrt (dsq (γ t)))⁻¹ * ‖E‖ * (Real.sqrt (dsq (γ t)))⁻¹ := by
          rw [l2_opNorm_toComplexMatrix]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hres (norm_nonneg E)) hres (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hd_pos.le) (norm_nonneg E))
      _ = (dsq (γ t))⁻¹ * ‖E‖ := by
          rw [mul_assoc, mul_comm ‖E‖, ← mul_assoc, ← sq, inv_pow,
            Real.sq_sqrt (hdsq_pos (γ t) (hγm t ht)).le]
  rw [norm_smul, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)

private lemma seg_inv_dsq_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hn : 1 ≤ n)
    {c d : ℝ} (hcd : c ≤ d) {γ : ℝ → ℂ} (hγ : Continuous γ) {ψ φ : ℝ → ℝ}
    (hψ : Continuous ψ) (hφ : Continuous φ) (hφ_pos : ∀ t, 0 < φ t) (hnorm : ∀ t, ‖γ t‖ = ψ t)
    (hdist : ∀ t ∈ Set.Icc c d, ∀ i : Fin n, φ t ≤ ‖γ t - (eigval hA i : ℂ)‖ ^ 2) :
    (∫ t : ℝ in c..d, ‖γ t‖ / (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun i : Fin n ↦ ‖γ t - (eigval hA i : ℂ)‖ ^ 2)) ≤
      ∫ t : ℝ in c..d, ψ t / φ t := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let dsq : ℝ → ℝ := fun t ↦ Finset.univ.inf' hne fun i : Fin n ↦ ‖γ t - (eigval hA i : ℂ)‖ ^ 2
  have hle_dsq : ∀ t ∈ Set.Icc c d, φ t ≤ dsq t := fun t ht ↦ Finset.le_inf' hne _ fun i _ ↦
    hdist t ht i
  have hu : ∀ t ∈ Set.uIcc c d, 0 < dsq t := fun t ht ↦ by
    rw [Set.uIcc_of_le hcd] at ht; exact lt_of_lt_of_le (hφ_pos t) (hle_dsq t ht)
  refine intervalIntegral.integral_mono_on hcd
    (((hγ.norm).continuousOn.div (continuous_dsq_comp hA hne hγ).continuousOn
      fun t ht ↦ (hu t ht).ne').intervalIntegrable)
    ((hψ.continuousOn.div hφ.continuousOn fun t _ ↦ (hφ_pos t).ne').intervalIntegrable)
    fun t ht ↦ ?_
  rw [hnorm t]; exact div_le_div_of_nonneg_left (hnorm t ▸ norm_nonneg _) (hφ_pos t) (hle_dsq t ht)

/-- Decomposition of `2 * π * F₁(id)` into `symmContourM1` plus the remaining three scalar
segment integrals `symmContourN2`, `symmContourN3`, and `symmContourN4`. -/
theorem two_pi_mul_contourF1_le_symmContourM1_add_N {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (E : Matrix (Fin n) (Fin n) 𝕜) (hn : 1 ≤ n)
    {a₀ a₁ T : ℝ} (hab : a₀ ≤ a₁) (hT : 0 < T)
    (havoid : ∀ i : Fin n, eigval hA i ≠ a₀ ∧ eigval hA i ≠ a₁) :
    2 * Real.pi * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ T ≤
      symmContourM1 A E a₀ T +
        ‖E‖ * (symmContourN2 hA hn a₀ a₁ T + symmContourN3 hA hn a₁ T +
          symmContourN4 hA hn a₀ a₁ T) := by
  have h2 := seg_resolvent_le_mul_scalar hA E hn hab hT havoid
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * Complex.I)
    fun _ hx ↦ mem_rectFrontierSet_top hx
  have h3 := seg_resolvent_le_mul_scalar hA E hn (by linarith : -T ≤ T) hT havoid
    (by fun_prop : Continuous fun t : ℝ ↦ (a₁ : ℂ) + (t : ℂ) * Complex.I)
    fun _ ht ↦ mem_rectFrontierSet_right ht
  have h4 := seg_resolvent_le_mul_scalar hA E hn hab hT havoid
    (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) - (T : ℂ) * Complex.I)
    fun _ hx ↦ mem_rectFrontierSet_bottom hx
  rw [contourF1_def, rectArcIntegral_def, symmContourM1_def, symmContourN2_def,
    symmContourN3_def, symmContourN4_def]
  simp only [id_eq]; rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]; linarith

/-- Non-interaction bound `2 * π * F₁(id) ≤ ‖E‖ * (N₁ + N₂ + N₃ + N₄)` over the four
rectangle segments. -/
theorem two_pi_mul_contourF1_le_sum_symmContourN {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (E : Matrix (Fin n) (Fin n) 𝕜) (hn : 1 ≤ n)
    {a₀ a₁ T : ℝ} (hab : a₀ ≤ a₁) (hT : 0 < T)
    (havoid : ∀ i : Fin n, eigval hA i ≠ a₀ ∧ eigval hA i ≠ a₁) :
    2 * Real.pi * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ T ≤
      ‖E‖ * (symmContourN1 hA hn a₀ T + symmContourN2 hA hn a₀ a₁ T +
        symmContourN3 hA hn a₁ T + symmContourN4 hA hn a₀ a₁ T) := by
  have h1 : symmContourM1 A E a₀ T ≤ ‖E‖ * symmContourN1 hA hn a₀ T := by
    rw [symmContourM1_def, symmContourN1_def]
    exact seg_resolvent_le_mul_scalar hA E hn (by linarith) hT havoid
      (by fun_prop : Continuous fun t : ℝ ↦ (a₀ : ℂ) + (t : ℂ) * Complex.I)
      fun _ ht ↦ mem_rectFrontierSet_left ht
  linarith [two_pi_mul_contourF1_le_symmContourM1_add_N hA E hn hab hT havoid]

/-- Geometric separation and eigenvalue-containment properties of the upper-spectrum contour
interval `[a₀, a₁] = [λ_k - δ_k / 2, 2 σ_1]` under `IsTopSingularSplit hA p k`. -/
theorem symmTopContour_gap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    a₀ ≤ a₁ ∧ a₀ < a₁ ∧ δ_k / 2 ≤ a₁ ∧
      (∀ i : Fin n, δ_k / 2 ≤ |a₀ - eigval hA i| ∧ δ_k / 2 ≤ |a₁ - eigval hA i|) ∧
      (∀ i : Fin n, eigval hA i ≠ a₀ ∧ eigval hA i ≠ a₁) ∧
      Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a₀ a₁) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
  dsimp only
  have hk1 := hsplit.one_le_k; have hkn := hsplit.k_lt_n
  set δ_k := eigengap hA k hk1 hkn
  set a₀ := eigval hA ⟨k - 1, by omega⟩ - δ_k / 2; set a₁ := 2 * singVal A 0
  obtain ⟨hsv0, hδ_pos, _, hδ_le, _⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  have hle_sig (i : Fin n) : eigval hA i ≤ singVal A 0 := by
    rw [singVal_zero_eq_l2_opNorm]; exact (le_abs_self _).trans (abs_eigval_le_l2_opNorm hA i)
  have ha₀_eq : a₀ = eigval hA ⟨k, hkn⟩ + δ_k / 2 := by dsimp [a₀, δ_k]; rw [eigengap_def]; ring
  have ha₀_lt_a₁ : a₀ < a₁ := by dsimp [a₀, a₁]; linarith [hle_sig ⟨k - 1, by omega⟩]
  have hgap : ∀ i : Fin n, δ_k / 2 ≤ |a₀ - eigval hA i| ∧ δ_k / 2 ≤ |a₁ - eigval hA i| := fun i ↦ by
    refine ⟨?_, ?_⟩
    · by_cases hi : i.val < k
      · have := eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨k - 1, by omega⟩)
        rw [abs_of_nonpos (by dsimp [a₀]; linarith)]; dsimp [a₀]; linarith
      · have := eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega) : ⟨k, hkn⟩ ≤ i)
        rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by dsimp [a₁]; linarith [hle_sig i])]; dsimp [a₁]; linarith [hle_sig i]
  have havoid : ∀ i : Fin n, eigval hA i ≠ a₀ ∧ eigval hA i ≠ a₁ := fun i ↦
    ⟨fun h ↦ by have := (hgap i).1; rw [h, sub_self, abs_zero] at this; linarith,
      fun h ↦ by have := (hgap i).2; rw [h, sub_self, abs_zero] at this; linarith⟩
  have hS_eq : Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a₀ a₁) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
    refine ⟨fun ⟨hgt, _⟩ ↦ by_contra fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have := eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega) : ⟨k, hkn⟩ ≤ i); linarith
    · have := eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨k - 1, by omega⟩)
      exact ⟨by dsimp [a₀]; linarith, by dsimp [a₁]; linarith [hle_sig i]⟩
  exact ⟨ha₀_lt_a₁.le, ha₀_lt_a₁, by dsimp [a₁]; linarith, hgap, havoid, hS_eq⟩

/-- Left vertical segment integral estimate for `symmContourN1` at abscissa `a₀`. -/
theorem lemma_symmContourN1_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let T : ℝ := 2 * singVal A 0
    symmContourN1 hA (by have := hsplit.p_lt_n; omega) a₀ T ≤
      2 * Real.pi * a₀ / δ_k + 4 * Real.log |3 * T / δ_k| := by
  dsimp only
  obtain ⟨_, hδ_pos, _, hδ_le, ha₀⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨_, _, _, hgap, _, _⟩ := symmTopContour_gap hA hsplit hsv
  set δ_k := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
  set a₀ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ - δ_k / 2
  rw [symmContourN1_def]
  refine le_trans (seg_inv_dsq_le hA (by have := hsplit.p_lt_n; omega)
      (by linarith [singVal_nonneg A 0]) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ↦ by positivity) (fun t ↦ norm_ofReal_add_ofReal_mul_I a₀ t) fun t _ i ↦ ?_)
    (vertical_left_segment_bound_four_log ha₀ hδ_pos hδ_le)
  rw [norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal]
  have hsq : (δ_k / 2) ^ 2 ≤ (a₀ - eigval hA i) ^ 2 := by
    rw [← sq_abs (a₀ - eigval hA i)]; exact pow_le_pow_left₀ (by positivity) (hgap i).1 2
  linarith

/-- Right vertical segment integral estimate for `symmContourN3` together with its uniform
`2 * √2 * π` bound. -/
theorem lemma_symmContourN3_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let a₁ : ℝ := 2 * singVal A 0
    let T : ℝ := 2 * singVal A 0
    let lam₁ : ℝ := eigval hA ⟨0, by have := hsplit.p_lt_n; omega⟩
    symmContourN3 hA (by have := hsplit.p_lt_n; omega) a₁ T ≤
        Real.pi * a₁ / |a₁ - lam₁| + 4 * Real.log |3 * T / (a₁ - lam₁)| ∧
      symmContourN3 hA (by have := hsplit.p_lt_n; omega) a₁ T ≤ 2 * Real.sqrt 2 * Real.pi := by
  intro a₁ T lam₁
  obtain ⟨hsv0, _, _, _, _⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  have hlam₁_le : lam₁ ≤ singVal A 0 := by
    rw [singVal_zero_eq_l2_opNorm]; exact (le_abs_self lam₁).trans (abs_eigval_le_l2_opNorm hA _)
  have hd_pos : 0 < a₁ - lam₁ := by dsimp [a₁]; linarith
  have hlam₁_pos : 0 < lam₁ := (isTopSingularSplit_iff.mp hsplit).2.2.2.1
    ⟨0, by have := hsplit.p_lt_n; omega⟩ (by dsimp; have := hsplit.one_le_k; omega)
  have hd_le_T : a₁ - lam₁ ≤ T := by dsimp [a₁, T]; linarith
  have hmono : symmContourN3 hA (by have := hsplit.p_lt_n; omega) a₁ T ≤
      ∫ t : ℝ in (-T)..T, Real.sqrt (a₁ ^ 2 + t ^ 2) / ((a₁ - lam₁) ^ 2 + t ^ 2) := by
    rw [symmContourN3_def]
    refine seg_inv_dsq_le hA (by have := hsplit.p_lt_n; omega) (by linarith) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun t ↦ by positivity)
      (fun t ↦ norm_ofReal_add_ofReal_mul_I a₁ t) fun t _ i ↦ ?_
    rw [norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal]
    have hi_le : eigval hA i ≤ lam₁ := eigval_antitone hA (Fin.le_def.mpr (Nat.zero_le _))
    linarith [pow_le_pow_left₀ hd_pos.le (by linarith : a₁ - lam₁ ≤ a₁ - eigval hA i) 2]
  refine ⟨hmono.trans (vertical_right_segment_bound (by positivity) hd_pos hd_le_T), ?_⟩
  have hsharp := vertical_right_segment_sharp_bound hd_pos (by positivity : 0 ≤ T)
  have hdiv_le : Real.sqrt 2 * Real.pi * T / (a₁ - lam₁) ≤ 2 * Real.sqrt 2 * Real.pi := by
    refine (div_le_iff₀ hd_pos).mpr ?_
    calc Real.sqrt 2 * Real.pi * T
        ≤ Real.sqrt 2 * Real.pi * (2 * (a₁ - lam₁)) :=
          mul_le_mul_of_nonneg_left (by dsimp [a₁, T]; linarith) (by positivity)
      _ = 2 * Real.sqrt 2 * Real.pi * (a₁ - lam₁) := by ring
  exact hmono.trans ((hsharp.trans_eq rfl).trans hdiv_le)

/-- Horizontal segment integral estimates for `symmContourN2` and `symmContourN4` at height `±T`.
-/
theorem lemma_symmContourN2_N4_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    let T : ℝ := 2 * singVal A 0
    symmContourN2 hA (by have := hsplit.p_lt_n; omega) a₀ a₁ T ≤ Real.sqrt 2 * (a₁ - a₀) / T ∧
      symmContourN4 hA (by have := hsplit.p_lt_n; omega) a₀ a₁ T ≤
        Real.sqrt 2 * (a₁ - a₀) / T := by
  dsimp only
  obtain ⟨hsv0, _, _, _, ha₀_nonneg⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨ha₀_le_a₁, _⟩ := symmTopContour_gap hA hsplit hsv
  set δ_k := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
  set a₀ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ - δ_k / 2
  set a₁ := 2 * singVal A 0
  have hhor := horizontal_segment_bound ha₀_nonneg ha₀_le_a₁ (le_refl a₁) (by positivity)
  refine ⟨le_trans ?_ hhor, le_trans ?_ hhor⟩
  · rw [symmContourN2_def]
    refine seg_inv_dsq_le hA (by have := hsplit.p_lt_n; omega) ha₀_le_a₁ (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
      (fun x ↦ norm_ofReal_add_ofReal_mul_I x a₁) fun x _ i ↦ ?_
    rw [norm_sq_ofReal_add_ofReal_mul_I_sub_ofReal]; linarith [sq_nonneg (x - eigval hA i)]
  · rw [symmContourN4_def]
    refine seg_inv_dsq_le hA (by have := hsplit.p_lt_n; omega) ha₀_le_a₁ (by fun_prop)
      (by fun_prop) (by fun_prop) (fun _ ↦ by positivity) (fun x ↦ by
        rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, norm_ofReal_add_ofReal_mul_I, neg_sq])
      fun x _ i ↦ ?_
    rw [norm_sq_ofReal_sub_ofReal_mul_I_sub_ofReal]; linarith [sq_nonneg (x - eigval hA i)]

/-- Uniform `√2` upper bound on the horizontal contour integrals `N₂` and `N₄` for `Γ^[1]`. -/
theorem symmContourN2_N4_le_sqrt2 {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    symmContourN2 hA (by have := hsplit.p_lt_n; omega) a₀ a₁ a₁ ≤ Real.sqrt 2 ∧
      symmContourN4 hA (by have := hsplit.p_lt_n; omega) a₀ a₁ a₁ ≤ Real.sqrt 2 := by
  dsimp only
  obtain ⟨hsv0, _, _, _, ha₀_nn⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  have hN24 := lemma_symmContourN2_N4_bound hA hsplit hsv; dsimp only at hN24
  have ha₁_pos : 0 < 2 * singVal A 0 := by positivity
  have hnum := mul_le_mul_of_nonneg_left (by linarith : 2 * singVal A 0 - (eigval hA ⟨k - 1,
    by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
    eigengap hA k hsplit.one_le_k hsplit.k_lt_n / 2) ≤ 2 * singVal A 0) (Real.sqrt_nonneg 2)
  exact ⟨hN24.1.trans ((div_le_iff₀ ha₁_pos).mpr hnum),
    hN24.2.trans ((div_le_iff₀ ha₁_pos).mpr hnum)⟩

/-- Negation duality relations matching the lower-spectrum contour parameters of `A` to the
upper-spectrum contour parameters of `-A`. -/
theorem neg_contour_params {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) :
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hpk1 : 1 ≤ p - k := by have := hsplit.k_lt_p; omega
    let hpkn : p - k < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    eigengap hA.neg (p - k) hpk1 hpkn = eigengap hA q hq1 hqn ∧
      eigval hA.neg ⟨p - k - 1, by omega⟩ = -eigval hA ⟨q, hqn⟩ ∧
      eigval hA ⟨q, hqn⟩ ≤ 0 ∧
      -(eigval hA ⟨q, hqn⟩ + eigengap hA q hq1 hqn / 2) =
        eigval hA.neg ⟨p - k - 1, by omega⟩ - eigengap hA.neg (p - k) hpk1 hpkn / 2 := by
  intro q hq1 hqn hpk1 hpkn
  have hg := eigengap_neg_eq hA hsplit.one_le_k hsplit.k_lt_p hsplit.p_lt_n
  have hrev : (⟨p - k - 1, by omega⟩ : Fin n).rev = ⟨q, hqn⟩ := by
    ext; simp only [Fin.val_rev]; dsimp [q]; omega
  have he : eigval hA.neg ⟨p - k - 1, by omega⟩ = -eigval hA ⟨q, hqn⟩ := by rw [eigval_neg hA, hrev]
  exact ⟨hg, he, (isTopSingularSplit_iff.mp hsplit).2.2.2.2.1 ⟨q, hqn⟩ (by dsimp [q]; omega),
    by rw [hg, he]; ring⟩

/-- Upper-spectrum half-contour bound on `contourF1` over `[a₀, a₁] × [-a₁, a₁]`. -/
theorem symm_contourF1_pos_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hsv : singVal A p < singVal A (p - 1)) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ ≤
      3 * ‖E‖ * (Real.log (6 * singVal A 0 / δ_k) +
        eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ / δ_k) := by
  dsimp only
  obtain ⟨hsv0, hδ_pos, _, hδ_le, ha₀_nn⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨ha₀_le_a₁, _, _, _, havoid, _⟩ := symmTopContour_gap hA hsplit hsv
  set δ_k := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
  set lam_k := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩
  set a₀ := lam_k - δ_k / 2; set a₁ := 2 * singVal A 0
  have ha₁_pos : 0 < a₁ := by positivity
  have hn1 : 1 ≤ n := by have := hsplit.p_lt_n; omega
  have hsum := two_pi_mul_contourF1_le_sum_symmContourN hA E hn1 ha₀_le_a₁ ha₁_pos havoid
  have hN1 := lemma_symmContourN1_bound hA hsplit hsv
  obtain ⟨hN2', hN4'⟩ := symmContourN2_N4_le_sqrt2 hA hsplit hsv
  have hN3 := (lemma_symmContourN3_bound hA hsplit hsv).1
  dsimp only at hN1 hN2' hN4' hN3
  have ha₀_le_lamk : a₀ ≤ lam_k := by dsimp [a₀]; linarith
  have hN1' : symmContourN1 hA hn1 a₀ a₁ ≤
      2 * Real.pi * (lam_k / δ_k) + 4 * Real.log (6 * singVal A 0 / δ_k) := by
    have hdiv1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀_le_lamk (by positivity :
      0 ≤ 2 * Real.pi)) hδ_pos.le
    rw [show |3 * a₁ / δ_k| = 6 * singVal A 0 / δ_k by
      rw [abs_of_pos (by positivity)]; dsimp [a₁]; ring] at hN1
    linarith [show 2 * Real.pi * (lam_k / δ_k) = 2 * Real.pi * lam_k / δ_k by ring]
  have hlam₁_le : eigval hA ⟨0, by omega⟩ ≤ singVal A 0 := by
    rw [singVal_zero_eq_l2_opNorm]; exact (le_abs_self _).trans (abs_eigval_le_l2_opNorm hA _)
  have hd_pos : 0 < a₁ - eigval hA ⟨0, by omega⟩ := by dsimp [a₁]; linarith
  have hN3' : symmContourN3 hA hn1 a₁ a₁ ≤ 2 * Real.pi + 4 * Real.log 6 := by
    have h1 : Real.pi * a₁ / |a₁ - eigval hA ⟨0, by omega⟩| ≤ 2 * Real.pi := by
      rw [abs_of_pos hd_pos, div_le_iff₀ hd_pos]; dsimp [a₁]; nlinarith [Real.pi_pos]
    have h2 : 4 * Real.log |3 * a₁ / (a₁ - eigval hA ⟨0, by omega⟩)| ≤ 4 * Real.log 6 := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) ((div_le_iff₀ hd_pos).mpr (by dsimp [a₁]; nlinarith)))
        (by norm_num)
    linarith
  set s := singVal A 0 / δ_k; set r := lam_k / δ_k
  have hs : 1 / 2 ≤ s := (div_le_div_iff₀ (by norm_num) hδ_pos).mpr (by linarith)
  have hr : 0 ≤ r := div_nonneg (ha₀_nn.trans ha₀_le_lamk) hδ_pos.le
  have h6s : 6 * singVal A 0 / δ_k = 6 * s := by dsimp [s]; ring
  have hsumN : symmContourN1 hA hn1 a₀ a₁ + symmContourN2 hA hn1 a₀ a₁ a₁ +
      symmContourN3 hA hn1 a₁ a₁ + symmContourN4 hA hn1 a₀ a₁ a₁ ≤
      2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 + 2 * Real.pi * r + 4 * Real.log (6 * s) := by
    rw [h6s] at hN1'; linarith
  have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mpr
    (hsum.trans (mul_le_mul_of_nonneg_left hsumN (norm_nonneg E)))
  calc contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁
      ≤ ‖E‖ * ((2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 + 2 * Real.pi * r +
          4 * Real.log (6 * s)) / (2 * Real.pi)) := by simpa only [r, mul_div_assoc] using hdiv
    _ ≤ ‖E‖ * (3 * (Real.log (6 * s) + r)) :=
        mul_le_mul_of_nonneg_left (symm_contour_numeric_bound hs hr) (norm_nonneg E)
    _ = 3 * ‖E‖ * (Real.log (6 * singVal A 0 / δ_k) + lam_k / δ_k) := by rw [h6s]; dsimp [r]; ring

/-- Lower-spectrum half-contour bound on `contourF1` via negation duality
`(A, E) ↦ (-A, -E)`. -/
theorem symm_contourF1_neg_bound {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜) {p k : ℕ} (hsplit : IsTopSingularSplit hA p k)
    (hsv : singVal A p < singVal A (p - 1)) :
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let δ_q : ℝ := eigengap hA q hq1 hqn
    let b₀ : ℝ := eigval hA ⟨q, hqn⟩ + δ_q / 2
    let b₁ : ℝ := -(2 * singVal A 0)
    let T : ℝ := 2 * singVal A 0
    contourF1 (toComplexMatrix A) (toComplexMatrix E) id b₁ b₀ T ≤
      3 * ‖E‖ * (Real.log (6 * singVal A 0 / δ_q) + |eigval hA ⟨q, hqn⟩| / δ_q) := by
  intro q hq1 hqn δ_q b₀ b₁ T
  have hpos := symm_contourF1_pos_bound hA.neg (-E) (isTopSingularSplit_neg hA hsplit hsv)
    (by simpa only [singVal_neg] using hsv)
  dsimp only at hpos
  obtain ⟨hgap_eq, heig_eq, hq_nonpos, hb₀_neg⟩ := neg_contour_params hA hsplit
  rw [contourF1_id_neg A E b₁ b₀ T, hb₀_neg,
    show -b₁ = 2 * singVal (-A) 0 by dsimp [b₁]; rw [singVal_neg]; ring,
    show T = 2 * singVal (-A) 0 by dsimp [T]; rw [singVal_neg]]
  exact hpos.trans_eq (by rw [norm_neg, singVal_neg, hgap_eq, abs_of_nonpos hq_nonpos, heig_eq])

end ContourSegmentIntegrals

section TheoremFourOne

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Top-`k` positive spectral subsum perturbation bound via rectangular contour `Γ^[1]`. -/
theorem l2_opNorm_topPosSubsum_sub_le_two_mul_contourF1
    {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1))
    (hgap_k : 4 * ‖E‖ ≤ eigengap hA k hsplit.one_le_k hsplit.k_lt_n) :
    let δ_k : ℝ := eigengap hA k hsplit.one_le_k hsplit.k_lt_n
    let a₀ : ℝ := eigval hA ⟨k - 1, by have := hsplit.one_le_k; have := hsplit.k_lt_n; omega⟩ -
      δ_k / 2
    let a₁ : ℝ := 2 * singVal A 0
    ‖spectralSubsum (hA.add hE) v (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) -
        spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ i.val < k))‖ ≤
      2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a₀ a₁ a₁ := by
  dsimp only
  obtain ⟨_, hδ_pos, _, _, _⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  obtain ⟨_, hab, hT, hgap_dist, _, hS_eq⟩ := symmTopContour_gap hA hsplit hsv
  have hb := l2_opNorm_spectralSubsum_sub_le_two_mul_contourF1_id hA hE hu hv hab hδ_pos hT hgap_k
    hgap_dist
  dsimp only at hb; rwa [hS_eq] at hb

/-- Reindexing an ordered eigenbasis of `A` by `Fin.revPerm` yields an ordered eigenbasis of
`-A`. -/
theorem isOrderedEigenbasis_neg_rev {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u) :
    IsOrderedEigenbasis hA.neg (u.reindex Fin.revPerm) := isOrderedEigenbasis_iff.mpr fun i ↦ by
  simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    eigval_neg hA, map_neg, LinearMap.neg_apply, neg_smul]
  rw [isOrderedEigenbasis_iff.mp hu i.rev]

private lemma spectralSubsum_neg_rev {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {q m : ℕ} (hq : q + m = n) :
    spectralSubsum hA.neg (u.reindex Fin.revPerm) (Finset.univ.filter (fun i : Fin n ↦ i.val < m)) =
      -spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)) := by
  rw [spectralSubsum_def, spectralSubsum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢; omega,
      Fin.rev_rev j⟩)
    (fun i _ ↦ by rw [eigval_neg hA]; simp [RCLike.ofReal_neg, neg_smul])

/-- Bottom-`(p - k)` nonpositive spectral subsum perturbation bound via rectangular contour `Γ^[2]`.
-/
theorem l2_opNorm_bottomNegSubsum_sub_le_two_mul_contourF1
    {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {p k : ℕ} (hsplit : IsTopSingularSplit hA p k) (hsv : singVal A p < singVal A (p - 1))
    (hgap_q : 4 * ‖E‖ ≤ eigengap hA (n - (p - k))
      (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
      (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)) :
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let δ_q : ℝ := eigengap hA q hq1 hqn
    let b₀ : ℝ := eigval hA ⟨q, hqn⟩ + δ_q / 2
    let b₁ : ℝ := -(2 * singVal A 0)
    let T : ℝ := 2 * singVal A 0
    ‖spectralSubsum (hA.add hE) v (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)) -
        spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val))‖ ≤
      2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id b₁ b₀ T := by
  intro q hq1 hqn δ_q b₀ b₁ T
  have hsplit_neg := isTopSingularSplit_neg hA hsplit hsv
  have hsv_neg : singVal (-A) p < singVal (-A) (p - 1) := by simpa only [singVal_neg] using hsv
  obtain ⟨hgap_eq, _, _, hb₀_neg⟩ := neg_contour_params hA hsplit
  have hgap_neg : 4 * ‖-E‖ ≤ eigengap hA.neg (p - k) (by omega) (by omega) := by
    rw [norm_neg, hgap_eq]; exact hgap_q
  let u' := u.reindex Fin.revPerm; let v' := v.reindex Fin.revPerm
  have hneg_add : (-A) + (-E) = -(A + E) := (neg_add A E).symm
  have hv' : IsOrderedEigenbasis (hA.neg.add hE.neg) v' := isOrderedEigenbasis_iff.mpr fun i ↦ by
    have hi := isOrderedEigenbasis_iff.mp (isOrderedEigenbasis_neg_rev (hA.add hE) hv) i
    rw [eigval_congr hneg_add (hA.neg.add hE.neg) (hA.add hE).neg i]; simpa only [hneg_add] using hi
  have hpos := l2_opNorm_topPosSubsum_sub_le_two_mul_contourF1 hA.neg hE.neg
    (isOrderedEigenbasis_neg_rev hA hu) hv' hsplit_neg hsv_neg hgap_neg
  dsimp only at hpos
  have hsA := spectralSubsum_neg_rev hA u (by dsimp [q]; omega : q + (p - k) = n)
  have hsAE :
      spectralSubsum (hA.neg.add hE.neg) v' (Finset.univ.filter (fun i : Fin n ↦ i.val < p - k)) =
        -spectralSubsum (hA.add hE) v (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)) := by
    rw [← spectralSubsum_neg_rev (hA.add hE) v (by dsimp [q]; omega : q + (p - k) = n),
      spectralSubsum_def, spectralSubsum_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [eigval_congr hneg_add (hA.neg.add hE.neg) (hA.add hE).neg i]
  have hnorm_eq :
      ‖spectralSubsum (hA.add hE) v (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val)) -
          spectralSubsum hA u (Finset.univ.filter (fun i : Fin n ↦ q ≤ i.val))‖ =
        ‖spectralSubsum (hA.neg.add hE.neg) v'
            (Finset.univ.filter (fun i : Fin n ↦ i.val < p - k)) -
          spectralSubsum hA.neg u' (Finset.univ.filter (fun i : Fin n ↦ i.val < p - k))‖ := by
    rw [hsAE, hsA, show -spectralSubsum (hA.add hE) v _ - -spectralSubsum hA u _ =
      -(spectralSubsum (hA.add hE) v _ - spectralSubsum hA u _) by abel, norm_neg]
  rw [hnorm_eq, contourF1_id_neg A E b₁ b₀ T, hb₀_neg,
    show -b₁ = 2 * singVal (-A) 0 by dsimp [b₁]; rw [singVal_neg]; ring,
    show T = 2 * singVal (-A) 0 by dsimp [T]; rw [singVal_neg]]
  exact hpos

/-- **Symmetric Indefinite Spectral Perturbation Bound.**
Under `4 * ‖E‖ ≤ min {δ_k, δ_{n-(p-k)}}` and `2 * ‖E‖ < σ_p - σ_{p+1}`, the rank-`p` truncated
SVD perturbation of an indefinite Hermitian matrix satisfies the two-sided spectral gap bound. -/
theorem symm_spectral_perturbation_bound {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {p k : ℕ}
    (hsplit : IsTopSingularSplit hA p k)
    (hgap : 4 * ‖E‖ ≤ min (eigengap hA k hsplit.one_le_k hsplit.k_lt_n)
      (eigengap hA (n - (p - k))
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)
        (by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega)))
    (hsvgap : 2 * ‖E‖ < singVal A (p - 1) - singVal A p) :
    let hk1 : 1 ≤ k := hsplit.one_le_k
    let hkn : k < n := hsplit.k_lt_n
    let q : ℕ := n - (p - k)
    let hq1 : 1 ≤ q := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let hqn : q < n := by have := hsplit.k_lt_p; have := hsplit.p_lt_n; omega
    let δ_k : ℝ := eigengap hA k hk1 hkn
    let δ_q : ℝ := eigengap hA q hq1 hqn
    let lam_k : ℝ := eigval hA ⟨k - 1, by omega⟩
    let lam_q_succ : ℝ := eigval hA ⟨q, hqn⟩
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      6 * ‖E‖ * (Real.log (6 * singVal A 0 / δ_k) + lam_k / δ_k +
        Real.log |6 * singVal A 0 / δ_q| + |lam_q_succ| / δ_q) := by
  dsimp only
  have hsv : singVal A p < singVal A (p - 1) := by linarith [norm_nonneg E]
  obtain ⟨hsv0, _, hδ_q_pos, _, _⟩ := topSingularSplit_pos_and_scale_bounds hA hsplit hsv
  let u := orderedEigenbasis hA; let v := orderedEigenbasis (hA.add hE)
  have hu := isOrderedEigenbasis_orderedEigenbasis hA
  have hv := isOrderedEigenbasis_orderedEigenbasis (hA.add hE)
  have hweyl := (weyl_preserves_topSingularSplit hA hE hu hv hsplit hsvgap).2.2.2.2.2.2
  have hpos := (l2_opNorm_topPosSubsum_sub_le_two_mul_contourF1 hA hE hu hv hsplit hsv
    (hgap.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (symm_contourF1_pos_bound hA E hsplit hsv) (by norm_num))
  have hneg := (l2_opNorm_bottomNegSubsum_sub_le_two_mul_contourF1 hA hE hu hv hsplit hsv
    (hgap.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (symm_contourF1_neg_bound hA E hsplit hsv) (by norm_num))
  rw [abs_of_pos (by positivity : 0 < 6 * singVal A 0 / _)]
  linarith [hweyl, hpos, hneg]

end TheoremFourOne

end Papers.arxiv_2510_25670
