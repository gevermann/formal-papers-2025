module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BiInfiniteJacobi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import PaperLib.FieldTheory.Minpoly.Charpoly
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Empirical Spectral Distributions, Similarity Invariance, and Eigenvalue Counting Bounds

Formalization of the empirical cumulative density of states $D(A, \lambda)$ (`main.tex:356-360`),
the associated empirical spectral probability measure $D(A, d\lambda)$, strict Jacobi eigenvalue
simplicity, similarity invariance $D(\mathcal{C}^\gamma, d\lambda) =
D(V^{1/2} J^\gamma V^{1/2}, d\lambda)$, rank-perturbation bounds, submatrix Cauchy
interlacing bounds, and block-diagonal eigenvalue counting additivity for Section 3 of Ammari,
Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk
localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `empiricalSpectralCDF`, `empiricalSpectralCDF_eq_card_eigenvalues`, `IsStrictSymmJacobi`,
  `empiricalSpectralCDF_eq_card_spectrum`, `empiricalSpectralMeasure`,
  `cdf_empiricalSpectralMeasure`, `cdf_spectralMeasure`,
  `empiricalSpectralMeasure_eq_spectralMeasure`, `map_empiricalSpectralMeasure_ofReal`:
  empirical CDF, empirical spectral probability measure via
  `TauCeti.Probability.empiricalMeasureOfFintype`, and equivalence with `TauCeti`'s canonical
  `Matrix.spectralMeasure` and `Matrix.eigenvalueMeasure`.
- `empiricalSpectralCDF_conj_inv`, `empiricalSpectralMeasure_conj_inv`,
  `ResonatorChain.empiricalSpectralMeasure_genGaugeCapacitance_eq_symmWeighted`,
  `ResonatorChain.empiricalSpectralMeasure_genGaugeCapacitance_eq_spectralMeasure`: similarity
  invariance between $\mathcal{C}^\gamma$ and $V^{1/2} J^\gamma V^{1/2}$.
- `eigCount`, `abs_empiricalSpectralCDF_sub_le_rank`, `abs_eigCount_sub_le_rows`,
  `abs_eigCount_submatrix_sub_le`, `eigCount_blockDiagonal'`: perturbation, interlacing, and
  block-diagonal counting bounds.

## Source correspondence

- Empirical cumulative density of states $D(A, \lambda)$: Section 3.1 (`main.tex:356-360`).
- Similarity $V^{1/2} J^\gamma V^{1/2} \sim V J^\gamma \sim \mathcal{C}^\gamma$: Section 3.2
  (`main.tex:427-430`).
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2507_02096

/-! ### Empirical Cumulative Density of States and Spectral Probability Measure -/

/-- Empirical cumulative density of states $D(A, \lambda)$ of an $N \times N$ real matrix $A$,
counting characteristic-polynomial roots in $(-\infty, \lambda]$ normalized by $1 / N$. -/
def empiricalSpectralCDF {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lambda : ℝ) : ℝ :=
  if N = 0 then 0 else ((A.charpoly.roots.filter (· ≤ lambda)).card : ℝ) / (N : ℝ)

lemma empiricalSpectralCDF_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lambda : ℝ) :
    empiricalSpectralCDF A lambda =
      if N = 0 then 0 else ((A.charpoly.roots.filter (· ≤ lambda)).card : ℝ) / (N : ℝ) := by rfl

/-- Nonnegativity $0 \le D(A, \lambda)$ of the empirical cumulative density of states. -/
lemma empiricalSpectralCDF_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lambda : ℝ) :
    0 ≤ empiricalSpectralCDF A lambda := by
  rw [empiricalSpectralCDF_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Upper bound $D(A, \lambda) \le 1$ of the empirical cumulative density of states. -/
lemma empiricalSpectralCDF_le_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (lambda : ℝ) :
    empiricalSpectralCDF A lambda ≤ 1 := by
  rw [empiricalSpectralCDF_def]
  split_ifs with hN
  · exact zero_le_one
  · have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hpos]
    exact_mod_cast (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((Polynomial.card_roots' A.charpoly).trans (by simp [Matrix.charpoly_natDegree_eq_dim]))

private lemma multiset_card_filter_le_of_imp (s : Multiset ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (s.filter (· ≤ x)).card ≤ (s.filter (· ≤ y)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons]
    by_cases hax : a ≤ x
    · have hay : a ≤ y := le_trans hax hxy
      simp only [hax, hay, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
      omega
    · simp only [hax, ↓reduceIte, zero_add]
      by_cases hay : a ≤ y
      · simp only [hay, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
        omega
      · simp only [hay, ↓reduceIte, zero_add]
        exact ih

/-- Monotonicity of $\lambda \mapsto D(A, \lambda)$. -/
lemma monotone_empiricalSpectralCDF {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Monotone (empiricalSpectralCDF A) := by
  intro x y hxy
  rw [empiricalSpectralCDF_def, empiricalSpectralCDF_def]
  split_ifs with hN
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast multiset_card_filter_le_of_imp A.charpoly.roots hxy

/-- Matrices with equal characteristic polynomials have identical empirical cumulative densities of
states. -/
theorem empiricalSpectralCDF_eq_of_charpoly_eq {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hchar : A.charpoly = B.charpoly) (lambda : ℝ) :
    empiricalSpectralCDF A lambda = empiricalSpectralCDF B lambda := by
  simp [empiricalSpectralCDF_def, hchar]

private lemma charpoly_conj_inv {N : ℕ} (A P : Matrix (Fin N) (Fin N) ℝ) (hP : IsUnit P.det) :
    (P⁻¹ * A * P).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

/-- Similarity invariance $D(P^{-1} A P, \lambda) = D(A, \lambda)$ for invertible $P$. -/
theorem empiricalSpectralCDF_conj_inv {N : ℕ} (A P : Matrix (Fin N) (Fin N) ℝ)
    (hP : IsUnit P.det) (lambda : ℝ) :
    empiricalSpectralCDF (P⁻¹ * A * P) lambda = empiricalSpectralCDF A lambda :=
  empiricalSpectralCDF_eq_of_charpoly_eq (charpoly_conj_inv A P hP) lambda

/-- Every real symmetric $N \times N$ matrix has exactly $N$ real characteristic roots counted with
multiplicity. -/
theorem card_roots_charpoly_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : A.charpoly.roots.card = N := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp

/-- For a real symmetric matrix $A$, $D(A, \lambda)$ equals the fraction of eigenvalues
$\lambda_k(A) \le \lambda$. -/
theorem empiricalSpectralCDF_eq_card_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (lambda : ℝ) :
    empiricalSpectralCDF A lambda =
      ((Finset.filter (fun k : Fin N ↦ hA.eigenvalues k ≤ lambda) Finset.univ).card : ℝ) /
        (N : ℝ) := by
  rw [empiricalSpectralCDF_def]
  split_ifs with hN
  · subst hN; simp
  · congr 1
    have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
      simpa using hA.roots_charpoly_eq_eigenvalues
    rw [hroots, Multiset.filter_map, Multiset.card_map]
    rfl

/-- Symmetric tridiagonal matrix with strictly nonzero super-diagonal couplings, whose eigenvalues
are consequently all simple. -/
def IsStrictSymmJacobi {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsHermitian ∧
  (∀ i j : Fin N, (i : ℕ) + 1 < (j : ℕ) → A i j = 0) ∧
  (∀ (i : Fin N) (hi : (i : ℕ) + 1 < N), A i ⟨(i : ℕ) + 1, hi⟩ ≠ 0)

lemma isStrictSymmJacobi_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictSymmJacobi A ↔
      A.IsHermitian ∧
      (∀ i j : Fin N, (i : ℕ) + 1 < (j : ℕ) → A i j = 0) ∧
      (∀ (i : Fin N) (hi : (i : ℕ) + 1 < N), A i ⟨(i : ℕ) + 1, hi⟩ ≠ 0) := by rfl

private lemma eq_zero_of_strictSymmJacobi_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsStrictSymmJacobi A) (hN : 0 < N) {lam : ℝ} {v : Fin N → ℝ}
    (hv : A *ᵥ v = lam • v) (hv0 : v ⟨0, hN⟩ = 0) : v = 0 := by
  rw [isStrictSymmJacobi_def] at hJ
  have hall : ∀ m : ℕ, (hm : m < N) → v ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | i
      · exact hv0
      · have hi : i < N := Nat.lt_of_succ_lt hm
        have hrow := congrFun hv ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
        rw [ih i (Nat.lt_succ_self i) hi, mul_zero] at hrow
        rw [Finset.sum_eq_single ⟨i + 1, hm⟩] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hJ.2.2 ⟨i, hi⟩ hm)
        · intro j _ hj
          by_cases hle : (j : ℕ) ≤ i
          · rw [ih j (Nat.lt_succ_of_le hle) j.2, mul_zero]
          · have hgt : i + 1 < (j : ℕ) := by
              have hne : (j : ℕ) ≠ i + 1 := fun h ↦ hj (Fin.ext h)
              omega
            rw [hJ.2.1 ⟨i, hi⟩ j hgt, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
  ext j
  exact hall j.1 j.2

/-- Every strict symmetric Jacobi matrix has simple eigenvalues (`hA.eigenvalues` is injective). -/
theorem IsStrictSymmJacobi.injective_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hJ : IsStrictSymmJacobi A) : Function.Injective hA.eigenvalues := by
  intro k₁ k₂ heq
  by_contra hne
  have hN : 0 < N := k₁.pos
  set u₁ : Fin N → ℝ := ⇑(hA.eigenvectorBasis k₁)
  set u₂ : Fin N → ℝ := ⇑(hA.eigenvectorBasis k₂)
  set lam : ℝ := hA.eigenvalues k₁
  have hu₁ : A *ᵥ u₁ = lam • u₁ := hA.mulVec_eigenvectorBasis k₁
  have hu₂ : A *ᵥ u₂ = lam • u₂ := by simpa only [← heq] using hA.mulVec_eigenvectorBasis k₂
  let v : Fin N → ℝ := u₂ ⟨0, hN⟩ • u₁ - u₁ ⟨0, hN⟩ • u₂
  have hv_eig : A *ᵥ v = lam • v := by
    dsimp [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu₁, hu₂, smul_comm,
      smul_comm (u₁ ⟨0, hN⟩), smul_sub]
  have hv_zero : v = 0 := eq_zero_of_strictSymmJacobi_mulVec hJ hN hv_eig (by simp [v, mul_comm])
  let Ustar : Matrix (Fin N) (Fin N) ℝ := star (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hproj_eq : Ustar *ᵥ v =
      u₂ ⟨0, hN⟩ • Pi.single k₁ (1 : ℝ) - u₁ ⟨0, hN⟩ • Pi.single k₂ (1 : ℝ) := by
    dsimp [v, Ustar, u₁, u₂]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hA.star_eigenvectorUnitary_mulVec, hA.star_eigenvectorUnitary_mulVec]
  have hk₁ := congrFun (hproj_eq.symm.trans (by rw [hv_zero, Matrix.mulVec_zero])) k₁
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul,
    mul_one, mul_zero, sub_zero, Pi.zero_apply] at hk₁
  have hu₂_zero : u₂ = 0 := eq_zero_of_strictSymmJacobi_mulVec hJ hN hu₂ hk₁
  have hk₂ := congrFun (hA.star_eigenvectorUnitary_mulVec k₂) k₂
  rw [show (⇑(hA.eigenvectorBasis k₂) : Fin N → ℝ) = u₂ from rfl, hu₂_zero,
    Matrix.mulVec_zero] at hk₂
  simp at hk₂

/-- For any strict symmetric Jacobi matrix $A$, the empirical cumulative density of states agrees
with $\frac{1}{N} |\sigma(A) \cap (-\infty, \lambda]|$. -/
theorem empiricalSpectralCDF_eq_card_spectrum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsStrictSymmJacobi A) (lambda : ℝ) :
    empiricalSpectralCDF A lambda =
      (Set.ncard (spectrum ℝ A ∩ Set.Iic lambda) : ℝ) / (N : ℝ) := by
  have hA : A.IsHermitian := (isStrictSymmJacobi_def A |>.mp hJ).1
  rw [empiricalSpectralCDF_eq_card_eigenvalues hA lambda]
  have hset : spectrum ℝ A ∩ Set.Iic lambda =
      hA.eigenvalues ''
        (Finset.filter (fun k : Fin N ↦ hA.eigenvalues k ≤ lambda) Finset.univ : Set (Fin N)) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hk⟩, hx⟩
      exact ⟨k, hk.symm ▸ hx, hk⟩
    · rintro ⟨k, hk, hkx⟩
      exact ⟨⟨k, hkx⟩, hkx ▸ hk⟩
  rw [hset, Set.ncard_image_of_injective _ (hJ.injective_eigenvalues hA), Set.ncard_coe_finset]

/-- Strict symmetric Jacobi property of $J^\gamma$. -/
theorem ResonatorChain.isStrictSymmJacobi_symmGaugeCapacitanceMatrix {N : ℕ}
    (c : ResonatorChain N) : IsStrictSymmJacobi c.symmGaugeCapacitanceMatrix := by
  rw [isStrictSymmJacobi_def]
  refine ⟨c.isHermitian_symmGaugeCapacitanceMatrix, ?_, ?_⟩
  · intro i j hij
    rw [c.symmGaugeCapacitanceMatrix_apply]
    by_cases hN : N ≤ 1
    · simp [hN]
    · simp [hN, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) + 1 ≠ (j : ℕ) by omega,
        show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
  · intro i hi
    have hN : ¬(N ≤ 1) := by omega
    have h1 : (i : ℕ) ≠ (i : ℕ) + 1 := by omega
    rw [c.symmGaugeCapacitanceMatrix_apply]
    simp only [hN, h1, ↓reduceDIte, ↓reduceIte]
    exact neg_ne_zero.mpr (c.symmOffDiag_pos i hi).ne'

/-- Strict symmetric Jacobi property of $V^{1/2} J^\gamma V^{1/2}$. -/
theorem ResonatorChain.isStrictSymmJacobi_symmWeightedCapacitance {N : ℕ}
    (c : ResonatorChain N) : IsStrictSymmJacobi c.symmWeightedCapacitance := by
  have hJ := (isStrictSymmJacobi_def _).mp c.isStrictSymmJacobi_symmGaugeCapacitanceMatrix
  rw [isStrictSymmJacobi_def]
  refine ⟨c.isHermitian_symmWeightedCapacitance, ?_, ?_⟩
  · intro i j hij
    rw [c.symmWeightedCapacitance_def, c.sqrtMaterialMatrix_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hJ.2.1 i j hij, mul_zero, zero_mul]
  · intro i hi
    rw [c.symmWeightedCapacitance_def, c.sqrtMaterialMatrix_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    have hvi : c.speed i / Real.sqrt (c.ell i) ≠ 0 :=
      div_ne_zero (c.speed_pos i).ne' (Real.sqrt_pos.mpr (c.ell_pos i)).ne'
    have hvj : c.speed ⟨(i : ℕ) + 1, hi⟩ / Real.sqrt (c.ell ⟨(i : ℕ) + 1, hi⟩) ≠ 0 :=
      div_ne_zero (c.speed_pos _).ne' (Real.sqrt_pos.mpr (c.ell_pos _)).ne'
    exact mul_ne_zero (mul_ne_zero hvi (hJ.2.2 i hi)) hvj

/-- Strict symmetric Jacobi property of every $K$-truncation of
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$. -/
theorem isStrictSymmJacobi_operatorTruncation_infiniteSymmWeightedJacobi {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (K : ℕ) :
    IsStrictSymmJacobi (operatorTruncation (infiniteSymmWeightedJacobi blocks chi) K) := by
  rw [isStrictSymmJacobi_def]
  refine ⟨isHermitian_operatorTruncation_infiniteSymmWeightedJacobi blocks chi K, ?_, ?_⟩
  · intro r s hrs
    rw [infiniteSymmWeightedJacobi_def, operatorTruncation_jacobiOperator]
    simp [show r ≠ s by intro h; subst h; omega, show (s : ℕ) ≠ (r : ℕ) + 1 by omega,
      show (r : ℕ) ≠ (s : ℕ) + 1 by omega]
  · intro r hr
    rw [infiniteSymmWeightedJacobi_def, operatorTruncation_jacobiOperator]
    have h1 : r ≠ ⟨(r : ℕ) + 1, hr⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [h1, ↓reduceIte, biInfiniteWeightedOffDiag_apply]
    exact (biInfiniteWeightedOffDiagSeq_neg blocks chi (truncIdx K r)).ne

/-- Characteristic polynomial equality between $\mathcal{C}^\gamma = V C^\gamma$ and
$V^{1/2} J^\gamma V^{1/2}$. -/
theorem ResonatorChain.charpoly_genGaugeCapacitanceMatrix {N : ℕ} (c : ResonatorChain N) :
    c.genGaugeCapacitanceMatrix.charpoly = c.symmWeightedCapacitance.charpoly := by
  have hunit : IsUnit (c.sqrtMaterialMatrix * c.transformMatrix).det := by
    rw [Matrix.det_mul]
    exact c.isUnit_det_sqrtMaterialMatrix.mul c.isUnit_det_transformMatrix
  rw [← c.symmWeightedCapacitance_similar_genGaugeCapacitance]
  exact (charpoly_conj_inv c.genGaugeCapacitanceMatrix _ hunit).symm

/-- Real spectrum equality between $\mathcal{C}^\gamma = V C^\gamma$ and
$V^{1/2} J^\gamma V^{1/2}$. -/
theorem ResonatorChain.spectrum_genGaugeCapacitanceMatrix {N : ℕ} (c : ResonatorChain N) :
    spectrum ℝ c.genGaugeCapacitanceMatrix = spectrum ℝ c.symmWeightedCapacitance := by
  let P := c.sqrtMaterialMatrix * c.transformMatrix
  have hP : IsUnit P.det := by
    dsimp [P]; rw [Matrix.det_mul]
    exact c.isUnit_det_sqrtMaterialMatrix.mul c.isUnit_det_transformMatrix
  have hPne : P.det ≠ 0 := isUnit_iff_ne_zero.mp hP
  have hPinv_ne : P⁻¹.det ≠ 0 := fun h0 ↦ by
    have hmul : P⁻¹.det * P.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul P hP, Matrix.det_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  rw [← c.symmWeightedCapacitance_similar_genGaugeCapacitance]
  ext x
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  have hconj : algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) x - P⁻¹ * c.genGaugeCapacitanceMatrix * P =
      P⁻¹ * (algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) x - c.genGaugeCapacitanceMatrix) * P := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul P hP]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  exact ⟨fun h ↦ mul_ne_zero (mul_ne_zero hPinv_ne h) hPne,
    fun h ↦ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2⟩

/-- Every generalised gauge capacitance matrix $\mathcal{C}^\gamma$ has $N$ real characteristic
roots counted with multiplicity. -/
theorem ResonatorChain.card_roots_charpoly_genGaugeCapacitanceMatrix {N : ℕ}
    (c : ResonatorChain N) : c.genGaugeCapacitanceMatrix.charpoly.roots.card = N := by
  rw [c.charpoly_genGaugeCapacitanceMatrix]
  exact card_roots_charpoly_of_isHermitian c.isHermitian_symmWeightedCapacitance

/-- Equality of empirical cumulative densities of states between $\mathcal{C}^\gamma$ and
$V^{1/2} J^\gamma V^{1/2}$. -/
theorem ResonatorChain.empiricalSpectralCDF_genGaugeCapacitance_eq_symmWeighted {N : ℕ}
    (c : ResonatorChain N) (lambda : ℝ) :
    empiricalSpectralCDF c.genGaugeCapacitanceMatrix lambda =
      empiricalSpectralCDF c.symmWeightedCapacitance lambda :=
  empiricalSpectralCDF_eq_of_charpoly_eq c.charpoly_genGaugeCapacitanceMatrix lambda

/-- Set-cardinality formula $D(\mathcal{C}^\gamma, \lambda) =
\frac{1}{N} |\sigma(\mathcal{C}^\gamma) \cap (-\infty, \lambda]|$ for $\mathcal{C}^\gamma$. -/
theorem ResonatorChain.empiricalSpectralCDF_genGaugeCapacitance_eq_card_spectrum {N : ℕ}
    (c : ResonatorChain N) (lambda : ℝ) :
    empiricalSpectralCDF c.genGaugeCapacitanceMatrix lambda =
      (Set.ncard (spectrum ℝ c.genGaugeCapacitanceMatrix ∩ Set.Iic lambda) : ℝ) / (N : ℝ) := by
  rw [c.empiricalSpectralCDF_genGaugeCapacitance_eq_symmWeighted,
    c.spectrum_genGaugeCapacitanceMatrix,
    empiricalSpectralCDF_eq_card_spectrum c.isStrictSymmJacobi_symmWeightedCapacitance]

private lemma nonempty_roots_of_card_eq {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hsplit : A.charpoly.roots.card = N) :
    Nonempty A.charpoly.roots :=
  Fintype.card_pos_iff.mp (by simpa [hsplit] using hN)

/-- Empirical spectral probability measure $D(A, d\lambda) = \frac{1}{N} \sum_{j=1}^N
\delta_{\lambda_j}$ of an $N \times N$ real matrix $A$ whose characteristic polynomial splits over
$\mathbb{R}$. -/
def empiricalSpectralMeasure {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hsplit : A.charpoly.roots.card = N) : MeasureTheory.ProbabilityMeasure ℝ :=
  have : Nonempty A.charpoly.roots := nonempty_roots_of_card_eq hN hsplit
  TauCeti.Probability.empiricalMeasureOfFintype fun lam : A.charpoly.roots ↦ (lam : ℝ)

lemma empiricalSpectralMeasure_def {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hsplit : A.charpoly.roots.card = N) :
    (empiricalSpectralMeasure hN A hsplit : MeasureTheory.Measure ℝ) =
      ((N : ℕ) : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map MeasureTheory.Measure.dirac).sum := by
  have : Nonempty A.charpoly.roots := nonempty_roots_of_card_eq hN hsplit
  rw [empiricalSpectralMeasure, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    ← Finset.smul_sum, Finset.sum_eq_multiset_sum, Multiset.map_univ, Multiset.card_coe, hsplit]

private lemma multiset_dirac_sum_apply (s : Multiset ℝ) {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x : ℝ | p x}) :
    (s.map MeasureTheory.Measure.dirac).sum {x : ℝ | p x} = ((s.filter p).card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply,
      MeasureTheory.Measure.dirac_apply' a hp, ih, Multiset.filter_cons]
    by_cases ha : p a
    · simp [ha, Set.indicator_of_mem, add_comm]
    · simp [ha, Set.indicator_of_notMem]

/-- The cumulative distribution function of `empiricalSpectralMeasure` equals
`empiricalSpectralCDF`. -/
@[simp] theorem cdf_empiricalSpectralMeasure {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hsplit : A.charpoly.roots.card = N) (lambda : ℝ) :
    ProbabilityTheory.cdf (empiricalSpectralMeasure hN A hsplit : MeasureTheory.Measure ℝ) lambda =
      empiricalSpectralCDF A lambda := by
  rw [ProbabilityTheory.cdf_eq_real, MeasureTheory.measureReal_def, empiricalSpectralMeasure_def,
    smul_apply, smul_eq_mul]
  have hIic : Set.Iic lambda = {x : ℝ | x ≤ lambda} := rfl
  rw [hIic, multiset_dirac_sum_apply _ measurableSet_Iic, empiricalSpectralCDF_def]
  simp only [hN.ne', ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div]

/-- For any nonempty real Hermitian matrix, `empiricalSpectralMeasure` agrees identically with
`TauCeti`'s canonical `Matrix.spectralMeasure`. -/
theorem empiricalSpectralMeasure_eq_spectralMeasure {N : ℕ} [Nonempty (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    empiricalSpectralMeasure (Fin.pos (Classical.arbitrary (Fin N))) A
        (card_roots_charpoly_of_isHermitian hA) =
      A.spectralMeasure hA := by
  have hN : 0 < N := Fin.pos (Classical.arbitrary (Fin N))
  have : Nonempty A.charpoly.roots :=
    nonempty_roots_of_card_eq hN (card_roots_charpoly_of_isHermitian hA)
  rw [empiricalSpectralMeasure, Matrix.spectralMeasure_def]
  refine TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq ?_
  simpa using hA.roots_charpoly_eq_eigenvalues

/-- Pushforward along `ℝ → ℂ` identifies `empiricalSpectralMeasure` with `Matrix.eigenvalueMeasure`
of the complexified matrix. -/
theorem map_empiricalSpectralMeasure_ofReal {N : ℕ} [Nonempty (Fin N)]
    (A : Matrix (Fin N) (Fin N) ℝ) (hsplit : A.charpoly.roots.card = N) :
    (empiricalSpectralMeasure (Fin.pos (Classical.arbitrary (Fin N))) A hsplit).map
        Complex.ofReal =
      (A.map Complex.ofReal).eigenvalueMeasure := by
  have hN : 0 < N := Fin.pos (Classical.arbitrary (Fin N))
  have : Nonempty A.charpoly.roots := nonempty_roots_of_card_eq hN hsplit
  rw [empiricalSpectralMeasure,
    TauCeti.Probability.map_empiricalMeasureOfFintype Complex.measurable_ofReal,
    Matrix.eigenvalueMeasure_def]
  refine TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq ?_
  have hchar : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map A Complex.ofRealHom
  have hL :
      Multiset.map (Complex.ofReal ∘ fun lam : A.charpoly.roots ↦ (lam : ℝ)) Finset.univ.val =
        A.charpoly.roots.map Complex.ofReal := by
    rw [← Multiset.map_map]; simp
  have hR :
      Multiset.map (fun z : (A.map Complex.ofReal).charpoly.roots ↦ (z : ℂ)) Finset.univ.val =
        (A.map Complex.ofReal).charpoly.roots := by
    simp
  rw [hL, hR, hchar]
  exact (Polynomial.splits_iff_card_roots.mpr (by
    rw [hsplit, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])).roots_map
      Complex.ofRealHom |>.symm

/-- Matrices with equal characteristic polynomials have identical empirical spectral probability
measures. -/
theorem empiricalSpectralMeasure_eq_of_charpoly_eq {N : ℕ} (hN : 0 < N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hchar : A.charpoly = B.charpoly)
    (hA : A.charpoly.roots.card = N) (hB : B.charpoly.roots.card = N) :
    empiricalSpectralMeasure hN A hA = empiricalSpectralMeasure hN B hB := by
  apply MeasureTheory.ProbabilityMeasure.toMeasure_injective
  simp [empiricalSpectralMeasure_def, hchar]

/-- Similarity invariance $D(P^{-1} A P, d\lambda) = D(A, d\lambda)$ of the empirical spectral
probability measure. -/
theorem empiricalSpectralMeasure_conj_inv {N : ℕ} (hN : 0 < N)
    (A P : Matrix (Fin N) (Fin N) ℝ) (hP : IsUnit P.det)
    (hconj : (P⁻¹ * A * P).charpoly.roots.card = N) (hA : A.charpoly.roots.card = N) :
    empiricalSpectralMeasure hN (P⁻¹ * A * P) hconj = empiricalSpectralMeasure hN A hA :=
  empiricalSpectralMeasure_eq_of_charpoly_eq hN (charpoly_conj_inv A P hP) hconj hA

/-- Equality $D(\mathcal{C}^\gamma, d\lambda) = D(V^{1/2} J^\gamma V^{1/2}, d\lambda)$ of empirical
spectral probability measures for any nonempty resonator chain. -/
theorem ResonatorChain.empiricalSpectralMeasure_genGaugeCapacitance_eq_symmWeighted {N : ℕ}
    (hN : 0 < N) (c : ResonatorChain N) :
    empiricalSpectralMeasure hN c.genGaugeCapacitanceMatrix
        c.card_roots_charpoly_genGaugeCapacitanceMatrix =
      empiricalSpectralMeasure hN c.symmWeightedCapacitance
        (card_roots_charpoly_of_isHermitian c.isHermitian_symmWeightedCapacitance) :=
  empiricalSpectralMeasure_eq_of_charpoly_eq hN c.charpoly_genGaugeCapacitanceMatrix _ _

/-- Identification of $D(\mathcal{C}^\gamma, d\lambda)$ with `TauCeti`'s canonical
`Matrix.spectralMeasure` of the symmetrised capacitance matrix $V^{1/2} J^\gamma V^{1/2}$. -/
theorem ResonatorChain.empiricalSpectralMeasure_genGaugeCapacitance_eq_spectralMeasure {N : ℕ}
    [Nonempty (Fin N)] (c : ResonatorChain N) :
    empiricalSpectralMeasure (Fin.pos (Classical.arbitrary (Fin N))) c.genGaugeCapacitanceMatrix
        c.card_roots_charpoly_genGaugeCapacitanceMatrix =
      c.symmWeightedCapacitance.spectralMeasure c.isHermitian_symmWeightedCapacitance :=
  (c.empiricalSpectralMeasure_genGaugeCapacitance_eq_symmWeighted
    (Fin.pos (Classical.arbitrary (Fin N)))).trans
    (empiricalSpectralMeasure_eq_spectralMeasure c.isHermitian_symmWeightedCapacitance)

/-! ### Eigenvalue Counting Perturbation, Submatrix Interlacing, and Block-Diagonal Additivity -/

/-- Number of eigenvalues of a real Hermitian matrix $A$ not exceeding $\lambda$. -/
def eigCount {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (lambda : ℝ) : ℕ :=
  (Finset.filter (fun k : Fin (Fintype.card ι) ↦ hA.eigenvalues₀ k ≤ lambda) Finset.univ).card

lemma eigCount_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (lambda : ℝ) :
    eigCount hA lambda =
      (Finset.filter (fun k : Fin (Fintype.card ι) ↦ hA.eigenvalues₀ k ≤ lambda)
        Finset.univ).card := by rfl

lemma card_roots_filter_eq_eigCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (lambda : ℝ) :
    (A.charpoly.roots.filter (· ≤ lambda)).card = eigCount hA lambda := by
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa using hA.roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  rfl

lemma empiricalSpectralCDF_eq_eigCount_div {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (lambda : ℝ) :
    empiricalSpectralCDF A lambda = (eigCount hA lambda : ℝ) / (N : ℝ) := by
  rw [empiricalSpectralCDF_def, card_roots_filter_eq_eigCount hA]
  simp [hN.ne']

/-- The cumulative distribution function of `TauCeti`'s canonical `Matrix.spectralMeasure` equals
`empiricalSpectralCDF` for any nonempty real Hermitian matrix. -/
theorem cdf_spectralMeasure {N : ℕ} [Nonempty (Fin N)] {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (lambda : ℝ) :
    ProbabilityTheory.cdf (A.spectralMeasure hA : MeasureTheory.Measure ℝ) lambda =
      empiricalSpectralCDF A lambda := by
  rw [← empiricalSpectralMeasure_eq_spectralMeasure hA, cdf_empiricalSpectralMeasure]

/-- Rank-perturbation bound $|D(A, \lambda) - D(B, \lambda)| \le \mathrm{rank}(A - B) / N$ for
real symmetric matrices $A, B \in \mathbb{R}^{N \times N}$. -/
theorem abs_empiricalSpectralCDF_sub_le_rank {N : ℕ} (hN : 0 < N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (lambda : ℝ) :
    |empiricalSpectralCDF A lambda - empiricalSpectralCDF B lambda| ≤
      ((A - B).rank : ℝ) / (N : ℝ) := by
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_pos (Nat.cast_pos.mpr hN)
  rw [empiricalSpectralCDF_eq_eigCount_div hN hA, empiricalSpectralCDF_eq_eigCount_div hN hB,
    ← sub_div, abs_div, hNabs]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  dsimp [eigCount]
  exact_mod_cast hA.abs_card_eigenvalues₀_le_sub_card_le_rank hB lambda

private lemma rank_le_card_of_rows_subset {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℝ) (S : Finset ι) (hS : ∀ i ∉ S, ∀ j, E i j = 0) :
    E.rank ≤ S.card := by
  classical
  rw [Matrix.rank]
  let L : (S → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w ↦ ∑ i : S, w i • Pi.single i.1 (1 : ℝ)
      map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [smul_smul, Finset.smul_sum] }
  have hle : LinearMap.range E.mulVecLin ≤ LinearMap.range L := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i : S ↦ (E *ᵥ v) i.1, ?_⟩
    ext k
    change (∑ i : S, (E *ᵥ v) i.1 • Pi.single i.1 (1 : ℝ)) k = (E *ᵥ v) k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : S)]
      · simp
      · intro b _ hne; simp [show k ≠ b.1 from fun h ↦ hne (Subtype.ext h.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · simp [Matrix.mulVec, dotProduct, hS k hk]
      · intro b _; simp [show k ≠ b.1 from fun h ↦ hk (h ▸ b.2)]
  calc Module.finrank ℝ (LinearMap.range E.mulVecLin)
      ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (S → ℝ) := LinearMap.finrank_range_le L
    _ = Fintype.card S := Module.finrank_pi ℝ
    _ = S.card := Fintype.card_coe S

lemma abs_eigCount_sub_le_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (S : Finset ι) (hS : ∀ i ∉ S, ∀ j, A i j = B i j) (lambda : ℝ) :
    |(eigCount hA lambda : ℤ) - (eigCount hB lambda : ℤ)| ≤ (S.card : ℤ) := by
  dsimp [eigCount]
  exact (hA.abs_card_eigenvalues₀_le_sub_card_le_rank hB lambda).trans (Nat.cast_le.mpr
    (rank_le_card_of_rows_subset (A - B) S fun i hi j ↦ sub_eq_zero.mpr (hS i hi j)))

lemma abs_eigCount_submatrix_sub_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n)
    (lambda : ℝ) :
    |(eigCount hA lambda : ℤ) - (eigCount (hA.submatrix f) lambda : ℤ)| ≤
      ((Fintype.card n - Fintype.card m : ℕ) : ℤ) := by
  set hB := hA.submatrix f
  have hcard : Fintype.card m ≤ Fintype.card n := Fintype.card_le_of_embedding f
  have hlow : eigCount hB lambda ≤ eigCount hA lambda := by
    let g : Fin (Fintype.card m) → Fin (Fintype.card n) := fun i ↦
      Fin.cast (Nat.add_sub_of_le hcard) (i.addNat (Fintype.card n - Fintype.card m))
    refine Finset.card_le_card_of_injOn g (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hA.eigenvalues₀_le_eigenvalues₀_submatrix f i).trans hi
    · have hval := congrArg Fin.val h
      simp only [g, Fin.val_cast, Fin.val_addNat] at hval
      exact Fin.ext (by omega)
  have hhigh : eigCount hA lambda ≤ eigCount hB lambda + (Fintype.card n - Fintype.card m) := by
    let S_low := Finset.filter (fun j : Fin (Fintype.card n) ↦
      hA.eigenvalues₀ j ≤ lambda ∧ (j : ℕ) < Fintype.card m) Finset.univ
    let S_rem := Finset.filter (fun j : Fin (Fintype.card n) ↦
      Fintype.card m ≤ (j : ℕ)) Finset.univ
    have hsub : Finset.filter (fun j : Fin (Fintype.card n) ↦ hA.eigenvalues₀ j ≤ lambda)
        Finset.univ ⊆ S_low ∪ S_rem := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_low, S_rem]
        at hj ⊢
      exact (lt_or_ge (j : ℕ) (Fintype.card m)).imp (fun h ↦ ⟨hj, h⟩) id
    have hlow_card : S_low.card ≤ eigCount hB lambda := by
      by_cases hm0 : Fintype.card m = 0
      · have hempty : S_low = ∅ := by ext j; simp [S_low, hm0]
        simp [hempty]
      · have hm_pos : 0 < Fintype.card m := Nat.pos_of_ne_zero hm0
        let mapFn : Fin (Fintype.card n) → Fin (Fintype.card m) := fun j ↦
          if h : (j : ℕ) < Fintype.card m then ⟨j.1, h⟩ else ⟨0, hm_pos⟩
        refine Finset.card_le_card_of_injOn mapFn (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_low] at hj
          simp only [mapFn, hj.2, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact (hA.eigenvalues₀_submatrix_le f ⟨j.1, hj.2⟩).trans hj.1
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_low]
            at hj₁ hj₂
          simp only [mapFn, hj₁.2, hj₂.2, ↓reduceDIte, Fin.ext_iff] at heq
          exact Fin.ext heq
    have hrem_card : S_rem.card ≤ Fintype.card n - Fintype.card m := by
      have hbi : S_rem = Finset.image
          (fun k : Fin (Fintype.card n - Fintype.card m) ↦
            (⟨Fintype.card m + k.1, by omega⟩ : Fin (Fintype.card n))) Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
          S_rem]
        exact ⟨fun hj ↦ ⟨⟨j.1 - Fintype.card m, by omega⟩, by dsimp; omega⟩,
          fun ⟨k, hk⟩ ↦ by omega⟩
      rw [hbi]
      exact Finset.card_image_le.trans (by simp)
    calc eigCount hA lambda ≤ (S_low ∪ S_rem).card := Finset.card_le_card hsub
      _ ≤ S_low.card + S_rem.card := Finset.card_union_le _ _
      _ ≤ eigCount hB lambda + (Fintype.card n - Fintype.card m) := add_le_add hlow_card hrem_card
  rw [abs_le]
  omega

private lemma multiset_card_filter_bind {α : Type*} (s : Multiset α) (f : α → Multiset ℝ)
    (lambda : ℝ) :
    ((s.bind f).filter (· ≤ lambda)).card =
      (s.map fun a ↦ ((f a).filter (· ≤ lambda)).card).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.cons_bind, Multiset.filter_add, Multiset.card_add, Multiset.map_cons,
      Multiset.sum_cons, ih]

lemma eigCount_blockDiagonal' {α : Type*} [Fintype α] [DecidableEq α]
    {ι : α → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {M : ∀ a, Matrix (ι a) (ι a) ℝ} (hM : ∀ a, (M a).IsHermitian)
    (hBD : (Matrix.blockDiagonal' M).IsHermitian) (lambda : ℝ) :
    eigCount hBD lambda = ∑ a : α, eigCount (hM a) lambda := by
  rw [← card_roots_filter_eq_eigCount hBD]
  have hchar : (Matrix.blockDiagonal' M).charpoly = ∏ a : α, (M a).charpoly :=
    Matrix.charpoly_blockDiagonal' M
  have hprod_ne : ∏ a ∈ (Finset.univ : Finset α), (M a).charpoly ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ (Matrix.charpoly_monic (M a)).ne_zero
  rw [hchar, Polynomial.roots_prod _ Finset.univ hprod_ne, multiset_card_filter_bind]
  change ∑ a : α, (((M a).charpoly.roots).filter (· ≤ lambda)).card =
    ∑ a : α, eigCount (hM a) lambda
  exact Finset.sum_congr rfl fun a _ ↦ card_roots_filter_eq_eigCount (hM a) lambda


end Papers.arxiv_2507_02096
