module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Anahita Riahi, "Image
   reconstruction from structured subsampled 2D Fourier data", arXiv:2510.18045,
   https://arxiv.org/abs/2510.18045, DOI: https://doi.org/10.1007/s00041-025-10230-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18045.CenteredDFT
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Structured Fourier Subsampling, Interpolation, Zero Refilling, and Low-Rank Bounds

Formalization of Sections 1 and 2.1–2.4 of `arXiv:2510.18045` (*Image reconstruction from
structured subsampled 2D Fourier data*, G. Plonka and A. Riahi, *J. Fourier Anal. Appl.*, 2026).
Covers index-set cardinalities/symmetries and 2D DFT real/imaginary separation (Sec 1), periodic
linear interpolation (`\label{thm:linear}`, Sec 2.1), zero-refilling spatial
convolution, truncated IDFT, error & Dirichlet kernel filtering (`\label{error}`, Sec 2.2),
non-adaptive Frobenius/spectral bounds (`\label{na}`, Sec 2.3), and low-rank bounds (Sec 2.4).
See `README.md#formalization-notes` for L217/L507 odd-`l` cardinality, L266--267 missing `I`,
L319--320 `\Lambda_N^{(2)}`, L467--471/L488 cyclic convolution & Dirichlet scaling, and L565
`N*M - M*|Λ ∩ Λ_N|`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2510_18045

/-! ### 1. Index Sets, Symmetries, 2D DFT Evaluation, and Real/Imaginary Separation -/

section IndexSetsAndSymmetry

/-- Cardinality of the centered 1D index set `centeredIdx N`. -/
theorem card_centeredIdx (N : ℕ) : (centeredIdx N).card = N := by
  rw [centeredIdx_def]; split_ifs with hN
  · subst hN; simp
  · rw [Int.card_Icc]; omega

/-- Cardinality of the strided every-second index set `stridedTwoIdx K`. -/
theorem card_stridedTwoIdx (K : ℕ) : (stridedTwoIdx K).card = K := by
  rw [stridedTwoIdx_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_range]

/-- Every element of `stridedTwoIdx K` lies in `centeredIdx (2 * K)`. -/
theorem stridedTwoIdx_subset_centeredIdx_two_mul (K : ℕ) :
    stridedTwoIdx K ⊆ centeredIdx (2 * K) := by
  intro k hk; rw [stridedTwoIdx_def, Finset.mem_image] at hk
  obtain ⟨i, hi, rfl⟩ := hk; rw [Finset.mem_range] at hi
  rw [mem_centeredIdx_iff (by omega)]; omega

/-- For even `K`, every element of `stridedTwoIdx K` is odd. -/
theorem odd_of_mem_stridedTwoIdx {K : ℕ} (hK : Even K) {k : ℤ} (hk : k ∈ stridedTwoIdx K) :
    Odd k := by
  rw [stridedTwoIdx_def, Finset.mem_image] at hk; obtain ⟨i, _, rfl⟩ := hk; obtain ⟨m, rfl⟩ := hK
  exact ⟨(i : ℤ) - (m : ℤ), by push_cast; ring⟩

/-- Witness refuting `L319–320`'s `\Lambda_N^{(2)}` (for `N = 8, n = 4`): `stridedTwoIdx 8`
has cardinality `8 ≠ 4` and is not a subset of `centeredIdx 8`. -/
theorem stridedTwoIdx_eight_not_subset_centeredIdx :
    ¬ stridedTwoIdx 8 ⊆ centeredIdx 8 ∧ (stridedTwoIdx 8).card ≠ 4 := by
  refine ⟨fun h ↦ ?_, by rw [card_stridedTwoIdx]; norm_num⟩
  have hmem : (5 : ℤ) ∈ stridedTwoIdx 8 := by
    rw [stridedTwoIdx_def, Finset.mem_image]
    exact ⟨6, Finset.mem_range.mpr (by omega), by norm_num⟩
  have hc := h hmem; rw [mem_centeredIdx_iff (by norm_num)] at hc; omega

private lemma inter_centeredIdx_stridedTwoIdx {l K : ℕ} (hK : Even K) (hl : l < K) :
    centeredIdx (2 * l + 1) ∩ stridedTwoIdx K = stridedTwoIdx (2 * ((l + 1) / 2)) := by
  obtain ⟨m, rfl⟩ := hK; rw [show m + m = 2 * m by ring]; set q := (l + 1) / 2; ext k
  simp only [Finset.mem_inter, mem_centeredIdx_iff (by omega : 2 * l + 1 ≠ 0),
    stridedTwoIdx_def, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨i, _, rfl⟩⟩; exact ⟨i + q - m, by omega, by omega⟩
  · rintro ⟨j, _, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨j + m - q, by omega, by omega⟩⟩

/-- Exact cardinality of `samplingRowIdx (2 * l + 1) K` for even `K` and `l < K`. -/
theorem card_samplingRowIdx {l K : ℕ} (hK : Even K) (hl : l < K) :
    (samplingRowIdx (2 * l + 1) K).card = (2 * l + 1) + (K - 2 * ((l + 1) / 2)) := by
  have hc := Finset.card_union_add_card_inter (centeredIdx (2 * l + 1)) (stridedTwoIdx K)
  rw [← samplingRowIdx_def, inter_centeredIdx_stridedTwoIdx hK hl, card_centeredIdx,
    card_stridedTwoIdx, card_stridedTwoIdx] at hc
  obtain ⟨m, rfl⟩ := hK; omega

/-- Cardinality `(2 * l + 1) + (K - l)` of `samplingRowIdx (2 * l + 1) K` for even `l < K`. -/
theorem card_samplingRowIdx_of_even {l K : ℕ} (hl_even : Even l) (hK : Even K) (hl : l < K) :
    (samplingRowIdx (2 * l + 1) K).card = (2 * l + 1) + (K - l) := by
  rw [card_samplingRowIdx hK hl]; obtain ⟨t, rfl⟩ := hl_even; omega

/-- Cardinality `(2 * l + 1) + (K - l - 1)` of `samplingRowIdx (2 * l + 1) K` for odd `l < K`. -/
theorem card_samplingRowIdx_of_odd {l K : ℕ} (hl_odd : Odd l) (hK : Even K) (hl : l < K) :
    (samplingRowIdx (2 * l + 1) K).card = (2 * l + 1) + (K - l - 1) := by
  rw [card_samplingRowIdx hK hl]; obtain ⟨t, rfl⟩ := hl_odd; omega

/-- Counterexample refuting the paper's `L + (K - l)` claim for odd `l` (`L = 43`, `K = 62`). -/
theorem card_samplingRowIdx_43_62_counterexample :
    (samplingRowIdx 43 62).card = 83 ∧ (samplingRowIdx 43 62).card ≠ 43 + (62 - 21) ∧
      (samplingRowIdx 43 62).card ≠ 85 := by
  have h := card_samplingRowIdx (l := 21) (K := 62) ⟨31, rfl⟩ (by omega); norm_num at h; omega

/-- Negation invariance of `centeredIdx N` for odd `N`. -/
theorem neg_mem_centeredIdx_iff_of_odd {N : ℕ} (hN : Odd N) {k : ℤ} :
    -k ∈ centeredIdx N ↔ k ∈ centeredIdx N := by
  obtain ⟨t, rfl⟩ := hN; simp only [mem_centeredIdx_iff (by omega : 2 * t + 1 ≠ 0)]; omega

/-- Negation invariance of `stridedTwoIdx K`. -/
theorem neg_mem_stridedTwoIdx_iff (K : ℕ) {k : ℤ} :
    -k ∈ stridedTwoIdx K ↔ k ∈ stridedTwoIdx K := by
  simp only [stridedTwoIdx_def, Finset.mem_image, Finset.mem_range]
  constructor <;> rintro ⟨i, _, _⟩ <;> exact ⟨K - 1 - i, by omega, by omega⟩

/-- Negation invariance of `samplingRowIdx L K` when `L` is odd. -/
theorem neg_mem_samplingRowIdx_iff {L K : ℕ} (hL : Odd L) {k : ℤ} :
    -k ∈ samplingRowIdx L K ↔ k ∈ samplingRowIdx L K := by
  simp only [mem_samplingRowIdx_iff, neg_mem_centeredIdx_iff_of_odd hL, neg_mem_stridedTwoIdx_iff]

/-- Negation invariance of `samplingRowIdx 0 K`. -/
theorem neg_mem_samplingRowIdx_zero_iff (K : ℕ) {k : ℤ} :
    -k ∈ samplingRowIdx 0 K ↔ k ∈ samplingRowIdx 0 K := by
  simp only [mem_samplingRowIdx_iff, centeredIdx_def, ↓reduceIte, Finset.notMem_empty, false_or,
    neg_mem_stridedTwoIdx_iff]

private lemma centerShift_negModIdx_of_neg_mem {N : ℕ} [NeZero N] (i : Fin N)
    (hi : -centerShift N i ∈ centeredIdx N) : centerShift N (negModIdx N i) = -centerShift N i :=
  negModIdx_def N i ▸ centerShift_uncenterIdx_of_mem hi

/-- On `Fin N`, `rowMaskVec S` is invariant under `negModIdx N` for negation-symmetric `S`. -/
theorem rowMaskVec_negModIdx {N : ℕ} [NeZero N] {S : Finset ℤ} (hS : ∀ k, -k ∈ S ↔ k ∈ S)
    (i : Fin N) : rowMaskVec S (negModIdx N i) = rowMaskVec S i := by
  by_cases hmem : -centerShift N i ∈ centeredIdx N
  · simp only [rowMaskVec_apply, centerShift_negModIdx_of_neg_mem i hmem, hS]
  · have hi_mem := centerShift_mem_centeredIdx i
    rw [mem_centeredIdx_iff (NeZero.ne N)] at hi_mem hmem
    have hshift : centerShift N i = -((N / 2 : ℕ) : ℤ) := by omega
    have hi0 : (i : ℕ) = 0 := by rw [centerShift_apply] at hshift; omega
    suffices negModIdx N i = i by rw [this]
    ext; simp only [negModIdx_def, uncenterIdx_def, hshift, neg_neg, hi0]
    rw [show ((N / 2 : ℕ) : ℤ) + ((N / 2 : ℕ) : ℤ) = (N : ℤ) by omega, Int.emod_self]; simp

/-- `rowMaskMatrix S` invariance under `(negModIdx N, negModIdx M)` for symmetric `S`. -/
theorem rowMaskMatrix_negModIdx {N M : ℕ} [NeZero N] [NeZero M] {S : Finset ℤ}
    (hS : ∀ k, -k ∈ S ↔ k ∈ S) (i : Fin N) (j : Fin M) :
    rowMaskMatrix S (negModIdx N i) (negModIdx M j) = rowMaskMatrix S i j := by
  simp only [rowMaskMatrix_apply, rowMaskVec_negModIdx hS]

/-- `rowMaskVec S` takes only values `0` and `1`. -/
theorem rowMaskVec_binary {N : ℕ} (S : Finset ℤ) (i : Fin N) :
    rowMaskVec S i = 0 ∨ rowMaskVec S i = 1 := by rw [rowMaskVec_apply]; split_ifs <;> simp

/-- `rowMaskMatrix S` takes only values `0` and `1`. -/
theorem rowMaskMatrix_binary {N M : ℕ} (S : Finset ℤ) (i : Fin N) (j : Fin M) :
    rowMaskMatrix S i j = 0 ∨ rowMaskMatrix S i j = 1 :=
  rowMaskMatrix_apply S i j ▸ rowMaskVec_binary S i

/-- Entrywise expansion of `dft2D A` matching the centered double sum formula. -/
theorem dft2D_apply {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) (ν₁ : Fin N) (ν₂ : Fin M) :
    dft2D A ν₁ ν₂ = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
      ∑ k₁ : Fin N, ∑ k₂ : Fin M, A k₁ k₂ *
        Complex.exp (-2 * Real.pi * Complex.I * (centerShift N k₁ : ℂ) *
          (centerShift N ν₁ : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (centerShift M k₂ : ℂ) *
          (centerShift M ν₂ : ℂ) / (M : ℂ)) := by
  rw [dft2D_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, centeredDFT_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [mul_right_comm (-2 * Real.pi * Complex.I) (centerShift N ν₁ : ℂ) (centerShift N k₁ : ℂ)]
  ring

/-- Row-wise inverse DFT after row masking recovers `P^(S) ⊙ (F_N A)`. -/
theorem rowMaskMatrix_hadamard_dft2D_mul_conjTranspose {N M : ℕ} [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    (ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A) * (centeredDFT M)ᴴ =
      ofRealMatrix (rowMaskMatrix S) ⊙ (centeredDFT N * A) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.hadamard_apply, ofRealMatrix_apply,
    rowMaskMatrix_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; change (dft2D A * (centeredDFT M)ᴴ) i j = (centeredDFT N * A) i j
  rw [dft2D_def, Matrix.mul_assoc, centeredDFT_mul_conjTranspose_self M, Matrix.mul_one]

private lemma dft2D_negModIdx_decomp {N M : ℕ} [NeZero N] [NeZero M]
    (A : Matrix (Fin N) (Fin M) ℂ) (ν₁ : Fin N) (ν₂ : Fin M) :
    dft2D A ν₁ ν₂ = dft2D (ofRealMatrix (rePartMatrix A)) ν₁ ν₂ +
        Complex.I * dft2D (ofRealMatrix (imPartMatrix A)) ν₁ ν₂ ∧
      star (dft2D A (negModIdx N ν₁) (negModIdx M ν₂)) =
        dft2D (ofRealMatrix (rePartMatrix A)) ν₁ ν₂ -
          Complex.I * dft2D (ofRealMatrix (imPartMatrix A)) ν₁ ν₂ := by
  have hA : A = ofRealMatrix (rePartMatrix A) + Complex.I • ofRealMatrix (imPartMatrix A) := by
    ext i j; simp [mul_comm Complex.I, Complex.re_add_im]
  have hdft (x : Fin N) (y : Fin M) : dft2D A x y =
      dft2D (ofRealMatrix (rePartMatrix A)) x y +
        Complex.I * dft2D (ofRealMatrix (imPartMatrix A)) x y := by
    conv_lhs => rw [hA, dft2D_add, dft2D_smul]
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨hdft ν₁ ν₂, ?_⟩
  rw [hdft (negModIdx N ν₁) (negModIdx M ν₂), dft2D_ofRealMatrix_negModIdx (rePartMatrix A),
    dft2D_ofRealMatrix_negModIdx (imPartMatrix A)]
  simp only [star_add, star_mul, RCLike.star_def, Complex.conj_I, Complex.conj_conj]; ring

/-- Real-part Fourier recovery via Hermitian conjugation `(Â_ν + star Â_{-ν}) / 2`. -/
theorem dft2D_rePartMatrix {N M : ℕ} [NeZero N] [NeZero M] (A : Matrix (Fin N) (Fin M) ℂ)
    (ν₁ : Fin N) (ν₂ : Fin M) :
    (dft2D A ν₁ ν₂ + star (dft2D A (negModIdx N ν₁) (negModIdx M ν₂))) / 2 =
      dft2D (ofRealMatrix (rePartMatrix A)) ν₁ ν₂ := by
  obtain ⟨h1, h2⟩ := dft2D_negModIdx_decomp A ν₁ ν₂; rw [h1, h2]; ring

/-- Corrected imaginary-part Fourier recovery `(Â_ν - star Â_{-ν}) / (2i)`. -/
theorem dft2D_imPartMatrix {N M : ℕ} [NeZero N] [NeZero M] (A : Matrix (Fin N) (Fin M) ℂ)
    (ν₁ : Fin N) (ν₂ : Fin M) :
    (dft2D A ν₁ ν₂ - star (dft2D A (negModIdx N ν₁) (negModIdx M ν₂))) / (2 * Complex.I) =
      dft2D (ofRealMatrix (imPartMatrix A)) ν₁ ν₂ := by
  obtain ⟨h1, h2⟩ := dft2D_negModIdx_decomp A ν₁ ν₂; rw [h1, h2]
  field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring

/-- Counterexample refuting the omitted factor `i` in the denominator of L266--267. -/
theorem dft2D_imPartMatrix_missing_I_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    (dft2D A 0 0 - star (dft2D A (negModIdx 1 0) (negModIdx 1 0))) / 2 ≠
      dft2D (ofRealMatrix (imPartMatrix A)) 0 0 := by
  intro A h; have hcs : centerShift 1 0 = 0 := by simp [centerShift_apply]
  have h1 : dft2D A 0 0 = Complex.I := by rw [dft2D_apply]; simp [A, hcs]
  have h2 : dft2D (ofRealMatrix (imPartMatrix A)) 0 0 = 1 := by rw [dft2D_apply]; simp [A, hcs]
  rw [Subsingleton.elim (negModIdx 1 0) 0, h1, h2] at h
  simp only [RCLike.star_def, Complex.conj_I, sub_neg_eq_add] at h
  exact absurd (congrArg Complex.im (show Complex.I = 1 by linear_combination h)) (by simp)

/-- Every element of `samplingRealRowIdx L K` lies in `samplingRowIdx L K` when `K` is even. -/
theorem samplingRealRowIdx_subset_samplingRowIdx {L K : ℕ} (hK : Even K) :
    samplingRealRowIdx L K ⊆ samplingRowIdx L K := by
  intro k hk; rw [samplingRealRowIdx_def, Finset.mem_union] at hk; rw [mem_samplingRowIdx_iff]
  rcases hk with hk | hk
  · left; split_ifs at hk with hL
    · simp at hk
    · rw [Finset.mem_Icc] at hk; rw [mem_centeredIdx_iff hL]; omega
  · right; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk; rw [Finset.mem_range] at hi
    obtain ⟨m, rfl⟩ := hK; rw [stridedTwoIdx_def, Finset.mem_image]
    exact ⟨m + i, Finset.mem_range.mpr (by omega), by omega⟩

/-- For `L` odd or `0` and even `K`, `k ∈ samplingRowIdx L K` implies `k` or `-k` is in
`samplingRealRowIdx L K`. -/
theorem mem_or_neg_mem_samplingRealRowIdx_of_mem_samplingRowIdx {L K : ℕ} (hL : L = 0 ∨ Odd L)
    (hK : Even K) {k : ℤ} (hk : k ∈ samplingRowIdx L K) :
    k ∈ samplingRealRowIdx L K ∨ -k ∈ samplingRealRowIdx L K := by
  rw [mem_samplingRowIdx_iff] at hk; rw [samplingRealRowIdx_def]
  rcases hk with hk | hk
  · rcases hL with rfl | ⟨t, rfl⟩
    · simp [centeredIdx_def] at hk
    · rw [mem_centeredIdx_iff (by omega : 2 * t + 1 ≠ 0)] at hk
      by_cases h0 : 0 ≤ k
      · left; exact Finset.mem_union_left _ (by simp [Finset.mem_Icc]; omega)
      · right; exact Finset.mem_union_left _ (by simp [Finset.mem_Icc]; omega)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (stridedTwoIdx_def K ▸ hk)
    rw [Finset.mem_range] at hi; obtain ⟨m, rfl⟩ := hK
    by_cases him : m ≤ i
    · exact Or.inl <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨i - m, Finset.mem_range.mpr (by omega), by omega⟩
    · exact Or.inr <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨m - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩

/-- For real `A`, `dft2D (ofRealMatrix A)` on `samplingRealRowIdx L K` determines all acquired
rows `samplingRowIdx L K` via Hermitian symmetry. -/
theorem dft2D_ofRealMatrix_eq_on_samplingRowIdx_of_eq_on_samplingRealRowIdx {N M L K : ℕ}
    [NeZero N] [NeZero M] (hL : L = 0 ∨ Odd L) (hK : Even K)
    (hsub : samplingRowIdx L K ⊆ centeredIdx N) {A₁ A₂ : Matrix (Fin N) (Fin M) ℝ}
    (heq : ∀ i : Fin N, ∀ j : Fin M, centerShift N i ∈ samplingRealRowIdx L K →
      dft2D (ofRealMatrix A₁) i j = dft2D (ofRealMatrix A₂) i j) :
    ofRealMatrix (rowMaskMatrix (samplingRowIdx L K)) ⊙ dft2D (ofRealMatrix A₁) =
      ofRealMatrix (rowMaskMatrix (samplingRowIdx L K)) ⊙ dft2D (ofRealMatrix A₂) := by
  ext i j
  simp only [Matrix.hadamard_apply, ofRealMatrix_apply, rowMaskMatrix_apply, rowMaskVec_apply]
  split_ifs with hi
  · simp only [Complex.ofReal_one, one_mul]
    rcases mem_or_neg_mem_samplingRealRowIdx_of_mem_samplingRowIdx hL hK hi with hpos | hneg
    · exact heq i j hpos
    · have hcs := centerShift_negModIdx_of_neg_mem i
        (hsub (samplingRealRowIdx_subset_samplingRowIdx hK hneg))
      have h1 (B : Matrix (Fin N) (Fin M) ℝ) : dft2D (ofRealMatrix B) i j =
          star (dft2D (ofRealMatrix B) (negModIdx N i) (negModIdx M j)) := by
        rw [dft2D_ofRealMatrix_negModIdx, star_star]
      rw [h1 A₁, h1 A₂, heq (negModIdx N i) (negModIdx M j) (by rwa [hcs])]
  · simp

/-- Explicit Hermitian recovery formula on negative acquired rows of `samplingRowIdx L K`. -/
theorem dft2D_ofRealMatrix_of_neg_mem_samplingRowIdx {N M L K : ℕ} [NeZero N] [NeZero M]
    (hL : L = 0 ∨ Odd L) (hK : Even K) (hsub : samplingRowIdx L K ⊆ centeredIdx N)
    (A : Matrix (Fin N) (Fin M) ℝ) {i : Fin N} (hi : centerShift N i ∈ samplingRowIdx L K)
    (hneg : centerShift N i < 0) (j : Fin M) :
    centerShift N (negModIdx N i) ∈ samplingRealRowIdx L K ∧
      dft2D (ofRealMatrix A) i j =
        star (dft2D (ofRealMatrix A) (negModIdx N i) (negModIdx M j)) := by
  rcases mem_or_neg_mem_samplingRealRowIdx_of_mem_samplingRowIdx hL hK hi with hpos | hmem
  · exfalso; rw [samplingRealRowIdx_def, Finset.mem_union] at hpos
    rcases hpos with h1 | h1
    · split_ifs at h1 with hL0 <;> simp_all [Finset.mem_Icc]; omega
    · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h1; omega
  · have hcs := centerShift_negModIdx_of_neg_mem i
      (hsub (samplingRealRowIdx_subset_samplingRowIdx hK hmem))
    exact ⟨by rwa [hcs], by rw [dft2D_ofRealMatrix_negModIdx, star_star]⟩

end IndexSetsAndSymmetry

/-! ### 2. Importance of the Low-Pass Set and Linear Interpolation -/

section LowPassInterpolation

private lemma centeredRoot_ne_zero (N : ℕ) : centeredRoot N ≠ 0 :=
  centeredRoot_def N ▸ Complex.exp_ne_zero _

private lemma centeredRoot_zpow (N : ℕ) [NeZero N] (z : ℤ) :
    centeredRoot N ^ z = Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ) / (N : ℂ)) := by
  rw [centeredRoot_def, ← Complex.exp_int_mul]; congr 1
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

private lemma centeredRoot_zpow_of_dvd {N : ℕ} [NeZero N] {a b : ℤ} (h : (N : ℤ) ∣ a - b) :
    centeredRoot N ^ a = centeredRoot N ^ b := by
  obtain ⟨q, hq⟩ := h
  have h1 : centeredRoot N ^ (q * (N : ℤ)) = 1 := by
    rw [centeredRoot_zpow, show -2 * Real.pi * Complex.I * ((q * (N : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)],
      Complex.exp_int_mul_two_pi_mul_I]
  rw [show a = b + q * (N : ℤ) by linear_combination hq, zpow_add₀ (centeredRoot_ne_zero N),
    h1, mul_one]

private lemma dvd_centerShift_uncenterIdx_sub (N : ℕ) [NeZero N] (k : ℤ) :
    (N : ℤ) ∣ centerShift N (uncenterIdx N k) - k := by
  have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
  rw [centerShift_apply, uncenterIdx_def, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  have hd := Int.mul_ediv_add_emod (k + ((N / 2 : ℕ) : ℤ)) N
  exact ⟨-((k + ((N / 2 : ℕ) : ℤ)) / N), by linear_combination hd⟩

private lemma centeredRoot_zpow_mul_cs {N : ℕ} [NeZero N] (r k : ℤ) :
    centeredRoot N ^ (r * centerShift N (uncenterIdx N k)) = centeredRoot N ^ (r * k) :=
  let ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub N k
  centeredRoot_zpow_of_dvd ⟨r * q, by linear_combination r * hq⟩

private lemma centeredRoot_zpow_cs_mul (N : ℕ) [NeZero N] (k ν : ℤ) :
    centeredRoot N ^ (-(centerShift N (uncenterIdx N k) * ν)) = centeredRoot N ^ (-(k * ν)) := by
  rw [show -(centerShift N (uncenterIdx N k) * ν) = (-ν) * centerShift N (uncenterIdx N k)
      by ring, centeredRoot_zpow_mul_cs (-ν) k]; ring_nf

private lemma centeredRoot_two_mul_zpow (n : ℕ) [NeZero n] (k : ℤ) :
    centeredRoot (2 * n) ^ (2 * k) = centeredRoot n ^ k := by
  rw [centeredRoot_zpow, centeredRoot_zpow]; congr 1
  push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

private lemma uncenterIdx_eq_iff (N : ℕ) [NeZero N] (a b : ℤ) :
    uncenterIdx N a = uncenterIdx N b ↔ (N : ℤ) ∣ a - b := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ by
    ext; simp only [uncenterIdx_def]
    rw [show a + ((N / 2 : ℕ) : ℤ) = b + ((N / 2 : ℕ) : ℤ) + (N : ℤ) * q by
      linear_combination hq, Int.add_mul_emod_self_left]⟩
  obtain ⟨qa, hqa⟩ := dvd_centerShift_uncenterIdx_sub N a
  obtain ⟨qb, hqb⟩ := dvd_centerShift_uncenterIdx_sub N b
  rw [congrArg (centerShift N) h] at hqa; exact ⟨qb - qa, by linear_combination hqb - hqa⟩

private lemma eq_of_mem_centeredIdx_of_dvd {N : ℕ} [NeZero N] {a b : ℤ}
    (ha : a ∈ centeredIdx N) (hb : b ∈ centeredIdx N) (h : (N : ℤ) ∣ a - b) : a = b := by
  rw [mem_centeredIdx_iff (NeZero.ne N)] at ha hb; obtain ⟨q, hq⟩ := h
  have hdiv : ((N / 2 : ℕ) : ℤ) + (((N - 1) / 2 : ℕ) : ℤ) + 1 = N := by
    have := NeZero.pos N; omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq; omega

private lemma sum_fin_eq_sum_centeredIdx {α : Type*} [AddCommMonoid α] (N : ℕ) [NeZero N]
    (f : Fin N → α) : ∑ i : Fin N, f i = ∑ k ∈ centeredIdx N, f (uncenterIdx N k) :=
  Finset.sum_bij (fun i _ ↦ centerShift N i) (fun i _ ↦ centerShift_mem_centeredIdx i)
    (fun _ _ _ _ h ↦ centerShift_injective N h)
    (fun k hk ↦ ⟨uncenterIdx N k, Finset.mem_univ _, centerShift_uncenterIdx_of_mem hk⟩)
    fun i _ ↦ by rw [uncenterIdx_centerShift]

private lemma sum_centeredIdx_sub_periodic {α : Type*} [AddCommMonoid α] (N : ℕ) [NeZero N]
    (ℓ : ℤ) (f : ℤ → α) (hf : ∀ a b : ℤ, (N : ℤ) ∣ a - b → f a = f b) :
    ∑ k ∈ centeredIdx N, f (k - ℓ) = ∑ k ∈ centeredIdx N, f k := by
  refine Finset.sum_bij (fun k _ ↦ centerShift N (uncenterIdx N (k - ℓ)))
    (fun _ _ ↦ centerShift_mem_centeredIdx _) ?_ ?_ fun k _ ↦ ?_
  · intro a ha b hb hab
    obtain ⟨q, hq⟩ := (uncenterIdx_eq_iff N _ _).mp (centerShift_injective N hab)
    exact eq_of_mem_centeredIdx_of_dvd ha hb ⟨q, by omega⟩
  · intro m hm
    refine ⟨centerShift N (uncenterIdx N (m + ℓ)), centerShift_mem_centeredIdx _, ?_⟩
    refine (congrArg (centerShift N) ((uncenterIdx_eq_iff N _ m).mpr ?_)).trans
      (centerShift_uncenterIdx_of_mem hm)
    obtain ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub N (m + ℓ)
    exact ⟨q, by linear_combination hq⟩
  · obtain ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub N (k - ℓ)
    exact (hf _ _ ⟨q, hq⟩).symm

private lemma uncenterIdx_and_centeredRoot_of_dvd (K : ℕ) [NeZero K] {r a b : ℤ}
    (h : (K : ℤ) ∣ a - b) :
    uncenterIdx K a = uncenterIdx K b ∧
      centeredRoot K ^ (-(r * a)) = centeredRoot K ^ (-(r * b)) :=
  let ⟨q, hq⟩ := h
  ⟨(uncenterIdx_eq_iff K a b).mpr ⟨q, hq⟩,
    centeredRoot_zpow_of_dvd ⟨-r * q, by linear_combination -r * hq⟩⟩

private lemma idft2D_apply_eq_centeredRoot {N M : ℕ} [NeZero N] [NeZero M]
    (B : Matrix (Fin N) (Fin M) ℂ) (i : Fin N) (j : Fin M) :
    idft2D B i j = ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
      ∑ ν₁ ∈ centeredIdx N, ∑ ν₂ ∈ centeredIdx M, B (uncenterIdx N ν₁) (uncenterIdx M ν₂) *
        centeredRoot N ^ (-(centerShift N i * ν₁)) *
        centeredRoot M ^ (-(centerShift M j * ν₂)) := by
  rw [idft2D_def, Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    centeredDFT_apply, Finset.sum_mul, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hconj (a b : ℤ) (K : ℕ) [NeZero K] :
      Complex.exp (starRingEnd ℂ (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (K : ℂ))) =
        centeredRoot K ^ (-(a * b)) := by
    rw [show starRingEnd ℂ (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (K : ℂ)) =
        -2 * Real.pi * Complex.I * ((-(a * b) : ℤ) : ℂ) / (K : ℂ) by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring,
      ← centeredRoot_zpow]
  rw [Finset.sum_comm, sum_fin_eq_sum_centeredIdx N]; symm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_; rw [sum_fin_eq_sum_centeredIdx M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₂ hν₂ ↦ ?_
  rw [hconj _ (centerShift N i) N, hconj (centerShift M j) _ M,
    centerShift_uncenterIdx_of_mem hν₁, centerShift_uncenterIdx_of_mem hν₂]
  simp only [mul_comm ν₁ (centerShift N i)]; ring

private lemma sum_centeredIdx_two_mul_filter {α : Type*} [AddCommMonoid α] (n : ℕ) [NeZero n]
    (r : ℤ) (f : ℤ → α) (hf : ∀ a b : ℤ, ((2 * n : ℕ) : ℤ) ∣ a - b → f a = f b) :
    ∑ u ∈ (centeredIdx (2 * n)).filter (fun u ↦ u % 2 = r % 2), f u =
      ∑ ν ∈ centeredIdx n, f (2 * ν + r) := by
  refine (Finset.sum_bij (fun ν _ ↦ centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν + r)))
    (fun ν _ ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun u hu ↦ ?_) (fun ν _ ↦ ?_)).symm
  · obtain ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub (2 * n) (2 * ν + r)
    refine Finset.mem_filter.mpr ⟨centerShift_mem_centeredIdx _, ?_⟩
    rw [show centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν + r)) = 2 * (ν + (n : ℤ) * q) + r by
      push_cast at hq; linear_combination hq]; omega
  · obtain ⟨q, hq⟩ := (uncenterIdx_eq_iff (2 * n) (2 * a + r) (2 * b + r)).mp
      (centerShift_injective (2 * n) hab)
    push_cast at hq; exact eq_of_mem_centeredIdx_of_dvd ha hb ⟨q, by linarith⟩
  · simp only [Finset.mem_filter] at hu
    set q : ℤ := (u - r) / 2; have hqu : u = 2 * q + r := by omega
    refine ⟨centerShift n (uncenterIdx n q), centerShift_mem_centeredIdx _, ?_⟩
    rw [← centerShift_uncenterIdx_of_mem hu.1]; congr 1; rw [uncenterIdx_eq_iff]
    obtain ⟨s, hs⟩ := dvd_centerShift_uncenterIdx_sub n q
    exact ⟨s, by push_cast; linear_combination 2 * hs - hqu⟩
  · obtain ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub (2 * n) (2 * ν + r)
    exact hf _ _ ⟨-q, by linear_combination -hq⟩

private lemma sum_centeredIdx_two_mul_split {α : Type*} [AddCommMonoid α] (n : ℕ) [NeZero n]
    (f : ℤ → α) (hf : ∀ a b : ℤ, ((2 * n : ℕ) : ℤ) ∣ a - b → f a = f b) :
    ∑ u ∈ centeredIdx (2 * n), f u =
      (∑ ν₁ ∈ centeredIdx n, f (2 * ν₁ + 1)) + ∑ ν₁ ∈ centeredIdx n, f (2 * ν₁) := by
  rw [← Finset.sum_filter_add_sum_filter_not (centeredIdx (2 * n)) (fun u ↦ u % 2 = 1) f]
  congr 1
  · exact sum_centeredIdx_two_mul_filter n 1 f hf
  · have hfilt : (centeredIdx (2 * n)).filter (fun u ↦ ¬ u % 2 = 1) =
        (centeredIdx (2 * n)).filter (fun u ↦ u % 2 = (0 : ℤ) % 2) := by
      ext u; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
    rw [hfilt]; simpa only [add_zero] using sum_centeredIdx_two_mul_filter n 0 f hf

/-- Relate `halfRowPartner` on the lower-index positive block `0 ≤ k₁ < n` to `k₁ - n`. -/
theorem halfRowPartner_uncenterIdx {n M : ℕ} [NeZero n] {k₁ : ℤ}
    (hk₁ : k₁ ∈ Finset.Icc 0 ((n : ℤ) - 1)) (j : Fin M) :
    (halfRowPartner n M (uncenterIdx (2 * n) k₁, j)).1 = uncenterIdx (2 * n) (k₁ - n) := by
  rw [Finset.mem_Icc] at hk₁; ext; simp only [halfRowPartner_def, uncenterIdx_def]
  rw [show 2 * n / 2 = n by omega, Int.emod_eq_of_lt (by omega) (by omega),
    show k₁ - (n : ℤ) + (n : ℤ) = k₁ by ring, Int.emod_eq_of_lt (by omega) (by omega),
    show (k₁ + (n : ℤ)).toNat = k₁.toNat + n by omega]
  split_ifs <;> omega

private lemma centeredRoot_half_pow (n : ℕ) [NeZero n] (u : ℤ) :
    centeredRoot (2 * n) ^ ((n : ℤ) * u) = if u % 2 = 1 then -1 else 1 := by
  rw [centeredRoot_zpow]; have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set q : ℤ := u / 2; split_ifs with h1
  · rw [show -2 * Real.pi * Complex.I * ((n : ℤ) * u : ℤ) / ((2 * n : ℕ) : ℂ) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) by
      rw [show u = 2 * q + 1 by omega]; push_cast; field_simp [hn]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg_one]
  · rw [show -2 * Real.pi * Complex.I * ((n : ℤ) * u : ℤ) / ((2 * n : ℕ) : ℂ) =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [show u = 2 * q by omega]; push_cast; field_simp [hn],
      Complex.exp_int_mul_two_pi_mul_I]

private lemma idft2D_two_mul_clean_split {n M : ℕ} [NeZero n] [NeZero M]
    (B : Matrix (Fin (2 * n)) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    idft2D B (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) =
      ((Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
        ((∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
          B (uncenterIdx (2 * n) (2 * ν₁ + 1)) (uncenterIdx M ν₂) *
            centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + 1))) * centeredRoot M ^ (-(k₂ * ν₂))) +
         (∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
          B (uncenterIdx (2 * n) (2 * ν₁)) (uncenterIdx M ν₂) *
            centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁))) * centeredRoot M ^ (-(k₂ * ν₂)))) := by
  have hper : ∀ a b : ℤ, ((2 * n : ℕ) : ℤ) ∣ a - b →
      (∑ ν₂ ∈ centeredIdx M, B (uncenterIdx (2 * n) a) (uncenterIdx M ν₂) *
        centeredRoot (2 * n) ^ (-(k₁ * a)) * centeredRoot M ^ (-(k₂ * ν₂))) =
      (∑ ν₂ ∈ centeredIdx M, B (uncenterIdx (2 * n) b) (uncenterIdx M ν₂) *
        centeredRoot (2 * n) ^ (-(k₁ * b)) * centeredRoot M ^ (-(k₂ * ν₂))) :=
    fun a b h ↦ Finset.sum_congr rfl fun ν₂ _ ↦ by
      obtain ⟨h1, h2⟩ := uncenterIdx_and_centeredRoot_of_dvd (2 * n) (r := k₁) h; rw [h1, h2]
  rw [idft2D_apply_eq_centeredRoot]; congr 1
  simp_rw [centeredRoot_zpow_cs_mul]
  exact sum_centeredIdx_two_mul_split n _ hper

private lemma dft2D_half_row_split {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    let c : ℂ := (Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹
    let S_odd : ℂ := ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
      dft2D A (uncenterIdx (2 * n) (2 * ν₁ + 1)) (uncenterIdx M ν₂) *
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + 1))) * centeredRoot M ^ (-(k₂ * ν₂))
    let S_even : ℂ := ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
      dft2D A (uncenterIdx (2 * n) (2 * ν₁)) (uncenterIdx M ν₂) *
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁))) * centeredRoot M ^ (-(k₂ * ν₂))
    A (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) = c * (S_odd + S_even) ∧
      A (uncenterIdx (2 * n) (k₁ - n)) (uncenterIdx M k₂) = c * (-S_odd + S_even) := by
  have hid (i : Fin (2 * n)) (j : Fin M) : A i j = idft2D (dft2D A) i j :=
    congrArg (fun X : Matrix (Fin (2 * n)) (Fin M) ℂ ↦ X i j) (idft2D_dft2D A).symm
  refine ⟨by rw [hid, idft2D_two_mul_clean_split], ?_⟩
  rw [hid, idft2D_two_mul_clean_split]; congr 1
  have hodd (ν₁ : ℤ) :
      centeredRoot (2 * n) ^ (-((k₁ - n) * (2 * ν₁ + 1))) =
        -centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + 1))) := by
    rw [show -((k₁ - n) * (2 * ν₁ + 1)) = -(k₁ * (2 * ν₁ + 1)) + (n : ℤ) * (2 * ν₁ + 1) by ring,
      zpow_add₀ (centeredRoot_ne_zero (2 * n)), centeredRoot_half_pow]
    simp [show (2 * ν₁ + 1) % 2 = 1 by omega]
  have heven (ν₁ : ℤ) :
      centeredRoot (2 * n) ^ (-((k₁ - n) * (2 * ν₁))) =
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁))) := by
    rw [show -((k₁ - n) * (2 * ν₁)) = -(k₁ * (2 * ν₁)) + (n : ℤ) * (2 * ν₁) by ring,
      zpow_add₀ (centeredRoot_ne_zero (2 * n)), centeredRoot_half_pow]; simp
  simp_rw [hodd, heven, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Odd-row Fourier difference identity (`\ref{two}`): odd rows determine `(A_{k₁} - A_{k₁-n})/2`.
-/
theorem oddRow_sub_identity {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    (1 / 2 : ℂ) * (A (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) -
        A (uncenterIdx (2 * n) (k₁ - n)) (uncenterIdx M k₂)) =
      ((Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
        ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
          dft2D A (uncenterIdx (2 * n) (2 * ν₁ + 1)) (uncenterIdx M ν₂) *
            centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + 1))) * centeredRoot M ^ (-(k₂ * ν₂)) := by
  obtain ⟨h1, h2⟩ := dft2D_half_row_split A k₁ k₂; rw [h1, h2]; ring

/-- Even-row Fourier sum identity: even rows determine `(A_{k₁} + A_{k₁-n})/2`. -/
theorem evenRow_add_identity {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    (1 / 2 : ℂ) * (A (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) +
        A (uncenterIdx (2 * n) (k₁ - n)) (uncenterIdx M k₂)) =
      ((Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) *
        ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
          dft2D A (uncenterIdx (2 * n) (2 * ν₁)) (uncenterIdx M ν₂) *
            centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁))) * centeredRoot M ^ (-(k₂ * ν₂)) := by
  obtain ⟨h1, h2⟩ := dft2D_half_row_split A k₁ k₂; rw [h1, h2]; ring

/-- Scaled 2D inverse Fourier transform `√(M n) F_n⁻¹ W F_M⁻¹` of `W ∈ ℂ^{n × M}`. -/
noncomputable def periodicWeightIDFT {n M : ℕ} (W : Matrix (Fin n) (Fin M) ℂ) :
    Matrix (Fin n) (Fin M) ℂ :=
  ((Real.sqrt (M * n) : ℝ) : ℂ) • ((centeredDFT n)ᴴ * W * (centeredDFT M)ᴴ)

/-- Definitional expansion of `periodicWeightIDFT`. -/
theorem periodicWeightIDFT_def {n M : ℕ} (W : Matrix (Fin n) (Fin M) ℂ) :
    periodicWeightIDFT W =
      ((Real.sqrt (M * n) : ℝ) : ℂ) • ((centeredDFT n)ᴴ * W * (centeredDFT M)ᴴ) := (rfl)

/-- Periodic linear interpolation spectrum retaining odd rows and interpolating even rows via
`W`. -/
noncomputable def oddInterpSpectrum {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) :
    Matrix (Fin (2 * n)) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    let u := centerShift (2 * n) i; let ν₂ := centerShift M j
    if Odd u then dft2D A i j
    else ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
      W (uncenterIdx n (u / 2 - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
        dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + 1)) (uncenterIdx M ℓ₂)

/-- Definitional expansion of `oddInterpSpectrum`. -/
theorem oddInterpSpectrum_def {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) :
    oddInterpSpectrum A W = Matrix.of fun i j ↦
      let u := centerShift (2 * n) i; let ν₂ := centerShift M j
      if Odd u then dft2D A i j
      else ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (u / 2 - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + 1)) (uncenterIdx M ℓ₂) := (rfl)

private lemma centerShift_two_mul_eq (n : ℕ) [NeZero n] (ν r : ℤ) :
    ∃ q : ℤ, centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν + r)) = 2 * (ν + n * q) + r :=
  let ⟨q, hq⟩ := dvd_centerShift_uncenterIdx_sub (2 * n) (2 * ν + r)
  ⟨q, by push_cast at hq; linear_combination hq⟩

private lemma periodic_conv_shift {n M : ℕ} [NeZero n] [NeZero M] (W : Matrix (Fin n) (Fin M) ℂ)
    (F : ℤ → ℤ → ℂ) (ν₁ ν₂ q : ℤ) :
    ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ + (n : ℤ) * q - ℓ₁))
          (uncenterIdx M (centerShift M (uncenterIdx M ν₂) - ℓ₂)) * F ℓ₁ ℓ₂ =
      ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) * F ℓ₁ ℓ₂ := by
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  obtain ⟨r, hr⟩ := dvd_centerShift_uncenterIdx_sub M ν₂
  rw [(uncenterIdx_eq_iff n (ν₁ + (n : ℤ) * q - ℓ₁) (ν₁ - ℓ₁)).mpr ⟨q, by ring⟩,
    (uncenterIdx_eq_iff M (centerShift M (uncenterIdx M ν₂) - ℓ₂) (ν₂ - ℓ₂)).mpr
      ⟨r, by linear_combination hr⟩]

/-- On odd rows `2 * ν₁ + 1`, `oddInterpSpectrum` agrees with `dft2D A`. -/
theorem oddInterpSpectrum_odd {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (ν₁ : ℤ) (j : Fin M) :
    oddInterpSpectrum A W (uncenterIdx (2 * n) (2 * ν₁ + 1)) j =
      dft2D A (uncenterIdx (2 * n) (2 * ν₁ + 1)) j := by
  obtain ⟨q, hcs⟩ := centerShift_two_mul_eq n ν₁ 1
  simp [oddInterpSpectrum_def, show Odd (centerShift (2 * n) _) from ⟨ν₁ + n * q, hcs⟩]

/-- On even rows `2 * ν₁`, `oddInterpSpectrum` matches periodic convolution of odd rows with
`W`. -/
theorem oddInterpSpectrum_even {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (ν₁ ν₂ : ℤ) :
    oddInterpSpectrum A W (uncenterIdx (2 * n) (2 * ν₁)) (uncenterIdx M ν₂) =
      ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + 1)) (uncenterIdx M ℓ₂) := by
  obtain ⟨q, hcs⟩ := centerShift_two_mul_eq n ν₁ 0; simp only [add_zero] at hcs
  have hno : ¬ Odd (centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν₁))) :=
    hcs ▸ Int.not_odd_iff_even.mpr ⟨ν₁ + n * q, by ring⟩
  rw [oddInterpSpectrum_def, Matrix.of_apply]; dsimp only; simp only [hno, ↓reduceIte]
  rw [hcs, Int.mul_ediv_cancel_left _ two_ne_zero]; exact periodic_conv_shift W _ ν₁ ν₂ q

/-- Periodic linear interpolation spectrum retaining even rows and interpolating odd rows via
`W`. -/
noncomputable def evenInterpSpectrum {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) :
    Matrix (Fin (2 * n)) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    let u := centerShift (2 * n) i; let ν₂ := centerShift M j
    if Odd u then ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
      W (uncenterIdx n ((u - 1) / 2 - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
        dft2D A (uncenterIdx (2 * n) (2 * ℓ₁)) (uncenterIdx M ℓ₂)
    else dft2D A i j

/-- Definitional expansion of `evenInterpSpectrum`. -/
theorem evenInterpSpectrum_def {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) :
    evenInterpSpectrum A W = Matrix.of fun i j ↦
      let u := centerShift (2 * n) i; let ν₂ := centerShift M j
      if Odd u then ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n ((u - 1) / 2 - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁)) (uncenterIdx M ℓ₂)
      else dft2D A i j := (rfl)

/-- On even rows `2 * ν₁`, `evenInterpSpectrum` agrees with `dft2D A`. -/
theorem evenInterpSpectrum_even {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (ν₁ : ℤ) (j : Fin M) :
    evenInterpSpectrum A W (uncenterIdx (2 * n) (2 * ν₁)) j =
      dft2D A (uncenterIdx (2 * n) (2 * ν₁)) j := by
  obtain ⟨q, hcs⟩ := centerShift_two_mul_eq n ν₁ 0; simp only [add_zero] at hcs
  have hno : ¬ Odd (centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν₁))) :=
    hcs ▸ Int.not_odd_iff_even.mpr ⟨ν₁ + n * q, by ring⟩
  simp [evenInterpSpectrum_def, hno]

/-- On odd rows `2 * ν₁ + 1`, `evenInterpSpectrum` matches periodic convolution of even rows with
`W`. -/
theorem evenInterpSpectrum_odd {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (ν₁ ν₂ : ℤ) :
    evenInterpSpectrum A W (uncenterIdx (2 * n) (2 * ν₁ + 1)) (uncenterIdx M ν₂) =
      ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁)) (uncenterIdx M ℓ₂) := by
  obtain ⟨q, hcs⟩ := centerShift_two_mul_eq n ν₁ 1
  have hodd : Odd (centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν₁ + 1))) := ⟨ν₁ + n * q, hcs⟩
  rw [evenInterpSpectrum_def, Matrix.of_apply]; dsimp only; simp only [hodd, ↓reduceIte]
  rw [show centerShift (2 * n) (uncenterIdx (2 * n) (2 * ν₁ + 1)) - 1 = 2 * (ν₁ + n * q) by omega,
    Int.mul_ediv_cancel_left _ two_ne_zero]; exact periodic_conv_shift W _ ν₁ ν₂ q

private lemma periodicWeightIDFT_apply_eq {n M : ℕ} [NeZero n] [NeZero M]
    (W : Matrix (Fin n) (Fin M) ℂ) (k₁ k₂ ℓ₁ ℓ₂ : ℤ) :
    periodicWeightIDFT W (uncenterIdx n k₁) (uncenterIdx M k₂) =
      ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          centeredRoot n ^ (-(k₁ * (ν₁ - ℓ₁))) * centeredRoot M ^ (-(k₂ * (ν₂ - ℓ₂))) := by
  rw [periodicWeightIDFT_def, Matrix.smul_apply, smul_eq_mul, ← idft2D_def,
    idft2D_apply_eq_centeredRoot]
  have h0 (K : ℕ) [NeZero K] : (Real.sqrt K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos K)))
  rw [← mul_assoc, show ((Real.sqrt ((M : ℝ) * (n : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt M : ℂ)⁻¹) = 1 by
    rw [Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul]; field_simp [h0 n, h0 M], one_mul]
  simp_rw [centeredRoot_zpow_cs_mul]
  refine (Finset.sum_congr rfl fun ν₁ _ ↦ (sum_centeredIdx_sub_periodic M ℓ₂ _ fun a b h ↦ by
      obtain ⟨h1, h2⟩ := uncenterIdx_and_centeredRoot_of_dvd M (r := k₂) h
      rw [h1, h2]).symm).trans
    (sum_centeredIdx_sub_periodic n ℓ₁ _ fun a b h ↦ Finset.sum_congr rfl fun ν₂ _ ↦ by
      obtain ⟨h1, h2⟩ := uncenterIdx_and_centeredRoot_of_dvd n (r := k₁) h; rw [h1, h2]).symm

private lemma periodic_conv_sum_eval {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ)
    (k₁ k₂ srcOff dstOff : ℤ) :
    ∑ ν₁ ∈ centeredIdx n, ∑ ν₂ ∈ centeredIdx M,
      (∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
        W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + srcOff)) (uncenterIdx M ℓ₂)) *
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + dstOff))) * centeredRoot M ^ (-(k₂ * ν₂)) =
      centeredRoot (2 * n) ^ (k₁ * (srcOff - dstOff)) *
        periodicWeightIDFT W (uncenterIdx n k₁) (uncenterIdx M k₂) *
        ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M,
          dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + srcOff)) (uncenterIdx M ℓ₂) *
            centeredRoot (2 * n) ^ (-(k₁ * (2 * ℓ₁ + srcOff))) *
            centeredRoot M ^ (-(k₂ * ℓ₂)) := by
  let F : ℤ → ℤ → ℂ := fun ℓ₁ ℓ₂ ↦
    dft2D A (uncenterIdx (2 * n) (2 * ℓ₁ + srcOff)) (uncenterIdx M ℓ₂)
  have hterm (ν₁ ν₂ ℓ₁ ℓ₂ : ℤ) :
      W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) * F ℓ₁ ℓ₂ *
          centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + dstOff))) * centeredRoot M ^ (-(k₂ * ν₂)) =
        (F ℓ₁ ℓ₂ * centeredRoot (2 * n) ^ (-(k₁ * (2 * ℓ₁ + srcOff))) *
          centeredRoot M ^ (-(k₂ * ℓ₂)) * centeredRoot (2 * n) ^ (k₁ * (srcOff - dstOff))) *
          (W (uncenterIdx n (ν₁ - ℓ₁)) (uncenterIdx M (ν₂ - ℓ₂)) *
            centeredRoot n ^ (-(k₁ * (ν₁ - ℓ₁))) * centeredRoot M ^ (-(k₂ * (ν₂ - ℓ₂)))) := by
    rw [show centeredRoot (2 * n) ^ (-(k₁ * (2 * ν₁ + dstOff))) =
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ℓ₁ + srcOff))) *
          centeredRoot (2 * n) ^ (k₁ * (srcOff - dstOff)) * centeredRoot n ^ (-(k₁ * (ν₁ - ℓ₁)))
        by rw [← centeredRoot_two_mul_zpow n, ← zpow_add₀ (centeredRoot_ne_zero (2 * n)),
          ← zpow_add₀ (centeredRoot_ne_zero (2 * n))]; congr 1; ring,
      show centeredRoot M ^ (-(k₂ * ν₂)) =
        centeredRoot M ^ (-(k₂ * ℓ₂)) * centeredRoot M ^ (-(k₂ * (ν₂ - ℓ₂))) by
        rw [← zpow_add₀ (centeredRoot_ne_zero M)]; congr 1; ring]; ring
  simp_rw [Finset.sum_mul]
  trans ∑ p ∈ centeredIdx n ×ˢ centeredIdx M, ∑ q ∈ centeredIdx n ×ˢ centeredIdx M,
      W (uncenterIdx n (p.1 - q.1)) (uncenterIdx M (p.2 - q.2)) * F q.1 q.2 *
        centeredRoot (2 * n) ^ (-(k₁ * (2 * p.1 + dstOff))) * centeredRoot M ^ (-(k₂ * p.2))
  · simp only [Finset.sum_product, F]
  · rw [Finset.sum_comm]; simp only [Finset.sum_product]
    trans ∑ ℓ₁ ∈ centeredIdx n, ∑ ℓ₂ ∈ centeredIdx M, (F ℓ₁ ℓ₂ *
        centeredRoot (2 * n) ^ (-(k₁ * (2 * ℓ₁ + srcOff))) * centeredRoot M ^ (-(k₂ * ℓ₂)) *
        centeredRoot (2 * n) ^ (k₁ * (srcOff - dstOff))) *
        periodicWeightIDFT W (uncenterIdx n k₁) (uncenterIdx M k₂)
    · refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
      rw [periodicWeightIDFT_apply_eq W k₁ k₂ ℓ₁ ℓ₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν₂ _ ↦ hterm ν₁ ν₂ ℓ₁ ℓ₂
    · simp_rw [← Finset.sum_mul, F]; ring

/-- Linear interpolation scheme on odd acquired rows:
periodic local interpolation gives
`(1 / 2) * (1 + Wcheck * ω_N^{k₁}) * (a_{k₁, k₂} - a_{k₁ - n, k₂})`. -/
theorem thm_linear_interpolation {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    idft2D (oddInterpSpectrum A W) (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) =
      (1 / 2 : ℂ) * (1 + periodicWeightIDFT W (uncenterIdx n k₁) (uncenterIdx M k₂) *
          centeredRoot (2 * n) ^ k₁) *
        (A (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) -
          A (uncenterIdx (2 * n) (k₁ - n)) (uncenterIdx M k₂)) := by
  rw [idft2D_two_mul_clean_split]; simp_rw [oddInterpSpectrum_odd, oddInterpSpectrum_even]
  have hp := periodic_conv_sum_eval A W k₁ k₂ 1 0
  simp only [add_zero, sub_zero, mul_one] at hp
  rw [hp, mul_add, mul_left_comm _ (centeredRoot (2 * n) ^ k₁ * _),
    ← oddRow_sub_identity A k₁ k₂]; ring

/-- Even-row remark counterpart: periodic local interpolation from even acquired rows yields
`(1 / 2) * (1 + ω_N^{-k₁} * Wcheck) * (a_{k₁, k₂} + a_{k₁ - n, k₂})`. -/
theorem remark_even_row_interpolation {n M : ℕ} [NeZero n] [NeZero M]
    (A : Matrix (Fin (2 * n)) (Fin M) ℂ) (W : Matrix (Fin n) (Fin M) ℂ) (k₁ k₂ : ℤ) :
    idft2D (evenInterpSpectrum A W) (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) =
      (1 / 2 : ℂ) * (1 + centeredRoot (2 * n) ^ (-k₁) *
          periodicWeightIDFT W (uncenterIdx n k₁) (uncenterIdx M k₂)) *
        (A (uncenterIdx (2 * n) k₁) (uncenterIdx M k₂) +
          A (uncenterIdx (2 * n) (k₁ - n)) (uncenterIdx M k₂)) := by
  rw [idft2D_two_mul_clean_split]; simp_rw [evenInterpSpectrum_odd, evenInterpSpectrum_even]
  have hp := periodic_conv_sum_eval A W k₁ k₂ 0 1
  simp only [add_zero, zero_sub, mul_neg, mul_one] at hp
  rw [hp, mul_add, mul_left_comm _ (centeredRoot (2 * n) ^ (-k₁) * _),
    ← evenRow_add_identity A k₁ k₂]; ring

end LowPassInterpolation

/-! ### 3. Zero Refilling and One-Dimensional Filtering -/

section ZeroRefillAndFiltering

private lemma sum_norm_sq_centeredDFT_conjTranspose_mulVec {N : ℕ} [NeZero N] (w : Fin N → ℂ) :
    (∑ i : Fin N, ‖((centeredDFT N)ᴴ *ᵥ w) i‖ ^ 2) = ∑ i : Fin N, ‖w i‖ ^ 2 := by
  let W : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun i _ ↦ w i
  have hu : ((centeredDFT N)ᴴ)ᴴ * (centeredDFT N)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact centeredDFT_mul_conjTranspose_self N
  have hn : ‖(centeredDFT N)ᴴ * W‖ ^ 2 = ‖W‖ ^ 2 := by rw [frobenius_norm_unitary_mul _ hu]
  simpa only [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, W, Matrix.of_apply, Complex.normSq_eq_norm_sq] using hn

/-- Zero-refilling matrix identity `zeroRefill S A = F_Nᴴ (P^(S) ⊙ (F_N A))`. -/
theorem zeroRefill_eq_conjTranspose_mul {N M : ℕ} [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    zeroRefill S A =
      (centeredDFT N)ᴴ * (ofRealMatrix (rowMaskMatrix S) ⊙ (centeredDFT N * A)) := by
  rw [zeroRefill_def, idft2D_def, Matrix.mul_assoc,
    rowMaskMatrix_hadamard_dft2D_mul_conjTranspose]

/-- Column representation `(zeroRefill S A).col j = F_Nᴴ (p^(S) ⊙ (F_N A.col j))`. -/
theorem zeroRefill_col {N M : ℕ} [NeZero M] (S : Finset ℤ) (A : Matrix (Fin N) (Fin M) ℂ)
    (j : Fin M) :
    (zeroRefill S A).col j =
      (centeredDFT N)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ) * (centeredDFT N *ᵥ A.col j) i := by
  ext i; rw [Matrix.col_apply, zeroRefill_eq_conjTranspose_mul]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.hadamard_apply,
    ofRealMatrix_apply, rowMaskMatrix_apply, Matrix.col_apply]

private lemma col_diff_conjTranspose_mulVec {N M : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin M) ℂ)
    (j : Fin M) (q : Fin N → ℂ) (i : Fin N) :
    ((centeredDFT N)ᴴ *ᵥ (fun ν₁ ↦ q ν₁ * (centeredDFT N *ᵥ A.col j) ν₁)) i - A i j =
      ((centeredDFT N)ᴴ *ᵥ fun ν₁ ↦ (q ν₁ - 1) * (centeredDFT N *ᵥ A.col j) ν₁) i := by
  have hA : A i j = ((centeredDFT N)ᴴ *ᵥ (centeredDFT N *ᵥ A.col j)) i := by
    rw [Matrix.mulVec_mulVec, centeredDFT_conjTranspose_mul_self N, Matrix.one_mulVec]; rfl
  conv_lhs => rw [hA, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  congr 1; ext ν₁; dsimp; ring

/-- Columnwise squared `ℓ₂` error identity (`\ref{error}`, L474--477). -/
theorem zeroRefill_col_error_sq {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) (j : Fin M) :
    (∑ i : Fin N, ‖zeroRefill S A i j - A i j‖ ^ 2) =
      ∑ ν₁ : Fin N, if centerShift N ν₁ ∈ S then 0 else ‖(centeredDFT N *ᵥ A.col j) ν₁‖ ^ 2 := by
  have hcol (i : Fin N) : zeroRefill S A i j - A i j =
      ((centeredDFT N)ᴴ *ᵥ fun ν₁ ↦
        ((rowMaskVec S ν₁ : ℂ) - 1) * (centeredDFT N *ᵥ A.col j) ν₁) i :=
    col_diff_conjTranspose_mulVec A j _ i ▸
      congrArg (fun v : Fin N → ℂ ↦ v i - A i j) (zeroRefill_col S A j)
  simp_rw [hcol, sum_norm_sq_centeredDFT_conjTranspose_mulVec]
  exact Finset.sum_congr rfl fun ν₁ _ ↦ by rw [rowMaskVec_apply]; split_ifs <;> simp

/-- Global Frobenius squared error of zero refilling (`\ref{error}`). -/
theorem zeroRefill_frobenius_norm_sq {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    ‖zeroRefill S A - A‖ ^ 2 =
      ∑ ν₁ : Fin N, ∑ ν₂ : Fin M, if centerShift N ν₁ ∈ S then 0 else ‖dft2D A ν₁ ν₂‖ ^ 2 := by
  rw [show zeroRefill S A - A = idft2D (ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A - dft2D A) by
    rw [idft2D_sub, ← zeroRefill_def, idft2D_dft2D], frobenius_norm_idft2D,
    Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun ν₁ _ ↦ Finset.sum_congr rfl fun ν₂ _ ↦ ?_
  simp only [Complex.normSq_eq_norm_sq, Matrix.sub_apply, Matrix.hadamard_apply,
    ofRealMatrix_apply, rowMaskMatrix_apply, rowMaskVec_apply]
  split_ifs <;> simp

/-- Optimality of `rowMaskVec S` over all `S`-supported 1D filtering weights `q` (L490--492). -/
theorem rowMaskVec_optimal_col {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) (j : Fin M) {q : Fin N → ℂ}
    (hq : ∀ i : Fin N, centerShift N i ∉ S → q i = 0) :
    (∑ i : Fin N, ‖zeroRefill S A i j - A i j‖ ^ 2) ≤
      ∑ i : Fin N, ‖((centeredDFT N)ᴴ *ᵥ
        (fun ν₁ ↦ q ν₁ * (centeredDFT N *ᵥ A.col j) ν₁)) i - A i j‖ ^ 2 := by
  simp_rw [col_diff_conjTranspose_mulVec, sum_norm_sq_centeredDFT_conjTranspose_mulVec,
    zeroRefill_col_error_sq]
  refine Finset.sum_le_sum fun ν₁ _ ↦ ?_
  split_ifs with hmem <;> [exact sq_nonneg _; simp [hq ν₁ hmem]]

/-- Dirichlet kernel representation of `(centeredDFT N)ᴴ *ᵥ p^(2l+1)` for `2l+1 ≤ N` (L487). -/
theorem centeredDFT_conjTranspose_mulVec_rowMaskVec_centeredIdx {N l : ℕ} [NeZero N]
    (hl : 2 * l + 1 ≤ N) (k : Fin N) :
    ((centeredDFT N)ᴴ *ᵥ fun i ↦ (rowMaskVec (centeredIdx (2 * l + 1)) i : ℂ)) k =
      ((Real.sqrt N : ℂ)⁻¹) *
        dirichletKernel l (2 * Real.pi * (centerShift N k : ℝ) / (N : ℝ)) := by
  rw [Matrix.mulVec, dotProduct, sum_fin_eq_sum_centeredIdx N, dirichletKernel_def,
    Finset.mul_sum]
  have hsub : Finset.Icc (-(l : ℤ)) (l : ℤ) ⊆ centeredIdx N := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [mem_centeredIdx_iff (NeZero.ne N)]; omega
  have hL : centeredIdx (2 * l + 1) = Finset.Icc (-(l : ℤ)) (l : ℤ) := by
    simp only [centeredIdx_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1 <;> omega
  rw [← Finset.sum_subset hsub fun j hj hnot ↦ by
    rw [rowMaskVec_apply, centerShift_uncenterIdx_of_mem hj, hL,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]; simp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjN := hsub hj
  rw [rowMaskVec_apply, centerShift_uncenterIdx_of_mem hjN, hL,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj)), Complex.ofReal_one, mul_one,
    Matrix.conjTranspose_apply, centeredDFT_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, centerShift_uncenterIdx_of_mem hjN]
  congr 2; simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

/-- Ideal impulse window `(√N)⁻¹ F_Nᴴ 1 = δ_{0, k}` for complete Fourier data (L509--510). -/
theorem centeredDFT_conjTranspose_mulVec_ones {N : ℕ} [NeZero N] (k : Fin N) :
    ((Real.sqrt N : ℂ)⁻¹) * ((centeredDFT N)ᴴ *ᵥ fun _ : Fin N ↦ (1 : ℂ)) k =
      if centerShift N k = 0 then 1 else 0 := by
  let u₀ : Fin N := uncenterIdx N 0
  have hcs0 : centerShift N u₀ = 0 := centerShift_uncenterIdx_of_mem <| by
    rw [mem_centeredIdx_iff (NeZero.ne N)]; omega
  have hsq : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  have hones : (fun _ : Fin N ↦ (1 : ℂ)) = centeredDFT N *ᵥ Pi.single u₀ (Real.sqrt N : ℂ) := by
    ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₀
      (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [centeredDFT_apply, hcs0, Pi.single_eq_same]; simp [hsq]
  rw [hones, Matrix.mulVec_mulVec, centeredDFT_conjTranspose_mul_self N, Matrix.one_mulVec]
  have hiff : k = u₀ ↔ centerShift N k = 0 :=
    ⟨fun h ↦ h ▸ hcs0, fun hk ↦ centerShift_injective N (hk.trans hcs0.symm)⟩
  by_cases hk : k = u₀ <;> simp [hk, hcs0, Pi.single_eq_same, hsq, mt hiff.mpr]

/-- Unnormalized centered cyclic convolution `(x ⋆ y)_k = ∑_{r ∈ Λ_N} x_r y_{(k - r) mod N}`. -/
def centeredCyclicConv {N : ℕ} [NeZero N] (x y : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ ∑ r : Fin N, x r * y (uncenterIdx N (centerShift N k - centerShift N r))

/-- Definitional expansion of `centeredCyclicConv`. -/
theorem centeredCyclicConv_def {N : ℕ} [NeZero N] (x y : Fin N → ℂ) :
    centeredCyclicConv x y =
      fun k ↦ ∑ r : Fin N, x r * y (uncenterIdx N (centerShift N k - centerShift N r)) :=
  (rfl)

/-- Entry formula for `centeredCyclicConv`. -/
@[simp]
theorem centeredCyclicConv_apply {N : ℕ} [NeZero N] (x y : Fin N → ℂ) (k : Fin N) :
    centeredCyclicConv x y k =
      ∑ r : Fin N, x r * y (uncenterIdx N (centerShift N k - centerShift N r)) :=
  (rfl)

private lemma centeredDFT_apply_root {N : ℕ} [NeZero N] (i j : Fin N) :
    centeredDFT N i j =
      ((Real.sqrt N : ℂ)⁻¹) * centeredRoot N ^ (centerShift N i * centerShift N j) := by
  rw [centeredDFT_apply, centeredRoot_zpow]; congr 2; push_cast; ring

private lemma centeredDFT_conjTranspose_apply_root {N : ℕ} [NeZero N] (i j : Fin N) :
    (centeredDFT N)ᴴ i j =
      ((Real.sqrt N : ℂ)⁻¹) * centeredRoot N ^ (-(centerShift N i * centerShift N j)) := by
  rw [Matrix.conjTranspose_apply, centeredDFT_apply, star_mul, star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
  congr 1; rw [centeredRoot_zpow]; congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

private lemma centeredDFT_conjTranspose_mulVec_mul {N : ℕ} [NeZero N] (p b : Fin N → ℂ)
    (k : Fin N) :
    ((centeredDFT N)ᴴ *ᵥ fun ν ↦ p ν * b ν) k =
      ((Real.sqrt N : ℂ)⁻¹) *
        centeredCyclicConv ((centeredDFT N)ᴴ *ᵥ p) ((centeredDFT N)ᴴ *ᵥ b) k := by
  have hterm (r ν₁ ν₂ : Fin N) :
      ((Real.sqrt N : ℂ)⁻¹) * ((centeredDFT N)ᴴ r ν₁ * p ν₁ *
        ((centeredDFT N)ᴴ (uncenterIdx N (centerShift N k - centerShift N r)) ν₂ * b ν₂)) =
      ((Real.sqrt N : ℂ)⁻¹) * centeredRoot N ^ (-(centerShift N k * centerShift N ν₂)) *
        (p ν₁ * b ν₂) * ((centeredDFT N)ᴴ ν₁ r * centeredDFT N r ν₂) := by
    have hshift : (centeredDFT N)ᴴ (uncenterIdx N (centerShift N k - centerShift N r)) ν₂ =
        ((Real.sqrt N : ℂ)⁻¹) * (centeredRoot N ^ (-(centerShift N k * centerShift N ν₂)) *
          centeredRoot N ^ (centerShift N r * centerShift N ν₂)) := by
      rw [centeredDFT_conjTranspose_apply_root,
        show -(centerShift N (uncenterIdx N (centerShift N k - centerShift N r)) *
            centerShift N ν₂) =
          (-centerShift N ν₂) * centerShift N (uncenterIdx N (centerShift N k - centerShift N r))
          by ring, centeredRoot_zpow_mul_cs,
        show (-centerShift N ν₂) * (centerShift N k - centerShift N r) =
          -(centerShift N k * centerShift N ν₂) + centerShift N r * centerShift N ν₂ by ring,
        zpow_add₀ (centeredRoot_ne_zero N)]
    have hsym : (centeredDFT N)ᴴ r ν₁ = (centeredDFT N)ᴴ ν₁ r := by
      rw [centeredDFT_conjTranspose_apply_root, centeredDFT_conjTranspose_apply_root]; congr 2; ring
    rw [hshift, hsym, centeredDFT_conjTranspose_apply_root, centeredDFT_apply_root]; ring
  have horth (ν₁ ν₂ : Fin N) :
      (∑ r : Fin N, (centeredDFT N)ᴴ ν₁ r * centeredDFT N r ν₂) = if ν₁ = ν₂ then 1 else 0 := by
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ν₁ ν₂)
      (centeredDFT_conjTranspose_mul_self N)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  rw [centeredCyclicConv_apply, Finset.mul_sum]
  simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ν₁ _ ↦
      Finset.sum_congr rfl fun ν₂ _ ↦ hterm r ν₁ ν₂,
    Finset.sum_comm]
  have hsum :
      (∑ ν₁ : Fin N, ∑ r : Fin N, ∑ ν₂ : Fin N,
        ((Real.sqrt N : ℂ)⁻¹) * centeredRoot N ^ (-(centerShift N k * centerShift N ν₂)) *
          (p ν₁ * b ν₂) * ((centeredDFT N)ᴴ ν₁ r * centeredDFT N r ν₂)) =
      ∑ ν₁ : Fin N, ∑ ν₂ : Fin N,
        ((Real.sqrt N : ℂ)⁻¹) * centeredRoot N ^ (-(centerShift N k * centerShift N ν₂)) *
          (p ν₁ * b ν₂) * (if ν₁ = ν₂ then 1 else 0) :=
    Finset.sum_congr rfl fun ν₁ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν₂ _ ↦ by rw [← Finset.mul_sum, horth]
  rw [hsum, Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  symm; exact Finset.sum_congr rfl fun ν₂ _ ↦ by rw [centeredDFT_conjTranspose_apply_root]

/-- Spatial cyclic convolution identity for zero refilling (`L467–469` repaired):
`zeroRefill S A` column `j` equals `(√N)⁻¹` times the unnormalized cyclic convolution of
`\check{p}^(S) = F_Nᴴ p^(S)` with `A.col j`. -/
theorem zeroRefill_col_cyclicConv {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) (j : Fin M) :
    (zeroRefill S A).col j =
      ((Real.sqrt N : ℂ)⁻¹) •
        centeredCyclicConv ((centeredDFT N)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ)) (A.col j) := by
  ext k; rw [zeroRefill_col, Pi.smul_apply, smul_eq_mul, centeredDFT_conjTranspose_mulVec_mul,
    Matrix.mulVec_mulVec, centeredDFT_conjTranspose_mul_self N, Matrix.one_mulVec]

/-- Truncated inverse DFT column expansion (`L471` repaired with Fourier coefficients `F_N *ᵥ a`
rather than spatial entries `a`): sums over `ν₁ ∈ S ∩ Λ_N`. -/
theorem zeroRefill_col_truncatedIDFT {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) (k : Fin N) (j : Fin M) :
    (zeroRefill S A).col j k =
      ((Real.sqrt N : ℂ)⁻¹) *
        ∑ ν₁ ∈ S ∩ centeredIdx N,
          (centeredDFT N *ᵥ A.col j) (uncenterIdx N ν₁) *
            centeredRoot N ^ (-(centerShift N k * ν₁)) := by
  rw [zeroRefill_col, Matrix.mulVec, dotProduct, sum_fin_eq_sum_centeredIdx N, Finset.mul_sum,
    Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν₁ hν₁ ↦ ?_
  rw [centeredDFT_conjTranspose_apply_root, centerShift_uncenterIdx_of_mem hν₁, rowMaskVec_apply,
    centerShift_uncenterIdx_of_mem hν₁]
  split_ifs with hmem
  · simp; ring
  · simp

/-- Counterexample refuting `L467–469` without the outer `(√N)⁻¹` factor under unnormalized cyclic
convolution (`N = 2, M = 1, S = Λ_2, A = ones`). -/
theorem zeroRefill_unscaled_cyclicConv_counterexample :
    let S := centeredIdx 2
    let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    (zeroRefill S A).col 0 0 = 1 ∧
      centeredCyclicConv ((centeredDFT 2)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ)) (A.col 0) 0 ≠ 1 := by
  intro S A
  have hP (i : Fin 2) : rowMaskVec S i = 1 := by
    rw [rowMaskVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd (centerShift_mem_centeredIdx i) h]
  have hz : (zeroRefill S A).col 0 0 = 1 := by
    rw [zeroRefill_col]; simp only [hP, Complex.ofReal_one, one_mul]
    rw [Matrix.mulVec_mulVec, centeredDFT_conjTranspose_mul_self 2, Matrix.one_mulVec]; rfl
  have hc : centeredCyclicConv ((centeredDFT 2)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ)) (A.col 0) 0 =
      (Real.sqrt 2 : ℂ) := by
    have hconv := congrArg (fun v : Fin 2 → ℂ ↦ v 0) (zeroRefill_col_cyclicConv S A 0)
    rw [hz, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hconv
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    calc centeredCyclicConv ((centeredDFT 2)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ)) (A.col 0) 0
        = (Real.sqrt 2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) *
            centeredCyclicConv ((centeredDFT 2)ᴴ *ᵥ fun i ↦ (rowMaskVec S i : ℂ)) (A.col 0) 0) := by
          field_simp [hsq]
      _ = (Real.sqrt 2 : ℂ) := by rw [← hconv, mul_one]
  refine ⟨hz, hc ▸ fun h ↦ ?_⟩
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample refuting `L471`'s spatial entry `a_{ν₁,k₂}` in place of Fourier coefficient
`\hat{a}_{ν₁,k₂}` (`N = 2, M = 1, S = Λ_2, A = e₀`). -/
theorem zeroRefill_spatial_coeff_counterexample :
    let S := centeredIdx 2
    let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    (zeroRefill S A).col 0 1 = 0 ∧
      ((Real.sqrt 2 : ℂ)⁻¹) * ∑ ν₁ ∈ S ∩ centeredIdx 2,
          A (uncenterIdx 2 ν₁) 0 * centeredRoot 2 ^ (-(centerShift 2 1 * ν₁)) ≠
        (zeroRefill S A).col 0 1 := by
  intro S A
  have hP (i : Fin 2) : rowMaskVec S i = 1 := by
    rw [rowMaskVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd (centerShift_mem_centeredIdx i) h]
  have hz : (zeroRefill S A).col 0 1 = 0 := by
    rw [zeroRefill_col]; simp only [hP, Complex.ofReal_one, one_mul]
    rw [Matrix.mulVec_mulVec, centeredDFT_conjTranspose_mul_self 2, Matrix.one_mulVec]; simp [A]
  have hS : S ∩ centeredIdx 2 = {-1, 0} := by
    ext k; simp only [S, Finset.inter_self, mem_centeredIdx_iff (by norm_num : 2 ≠ 0),
      Finset.mem_insert, Finset.mem_singleton]; omega
  have hcs1 : centerShift 2 1 = 0 := by simp [centerShift_apply]
  have hu1 : uncenterIdx 2 (-1) = 0 := by ext; simp [uncenterIdx_def]
  have hu0 : uncenterIdx 2 0 = 1 := by ext; simp [uncenterIdx_def]
  refine ⟨hz, ?_⟩
  rw [hz, hS, Finset.sum_pair (by norm_num), hcs1, hu1, hu0]
  simp only [zero_mul, neg_zero, zpow_zero, mul_one, A, Matrix.of_apply, ↓reduceIte,
    one_ne_zero, add_zero]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Counterexample refuting `L488`'s omission of `(√N)⁻¹` in `\check{p}^{(\Lambda_L)}`
(`N = 2, l = 0, k = 1`). -/
theorem centeredDFT_conjTranspose_mulVec_rowMaskVec_missing_inv_sqrt_counterexample :
    ((centeredDFT 2)ᴴ *ᵥ fun i ↦ (rowMaskVec (centeredIdx 1) i : ℂ)) 1 ≠
      dirichletKernel 0 (2 * Real.pi * (centerShift 2 1 : ℝ) / (2 : ℝ)) := by
  rw [centeredDFT_conjTranspose_mulVec_rowMaskVec_centeredIdx (l := 0) (by norm_num),
    Nat.cast_ofNat]
  have hcs : centerShift 2 1 = 0 := by simp [centerShift_apply]
  have hD : dirichletKernel 0 (2 * Real.pi * (centerShift 2 1 : ℝ) / (2 : ℝ)) = 1 := by
    rw [dirichletKernel_def, hcs]; simp
  rw [hD, mul_one]; intro h
  have hre := congrArg Complex.re h
  simp only [← Complex.ofReal_inv, Complex.ofReal_re, Complex.one_re] at hre
  have h2 : Real.sqrt 2 = 1 := inv_eq_one.mp hre
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end ZeroRefillAndFiltering

/-! ### 4. Non-Adaptive Reconstruction Bounds -/

section NonAdaptiveApproach

private lemma vec_apply {N M : ℕ} {α : Type*} (A : Matrix (Fin N) (Fin M) α)
    (ij : Fin M × Fin N) : A.vec ij = A ij.2 ij.1 := rfl

/-- Exact cardinality of masked rows on `Fin N` when `S ⊆ centeredIdx N`. -/
theorem card_filter_centerShift_mem {N : ℕ} (S : Finset ℤ) (hS : S ⊆ centeredIdx N) :
    (Finset.univ.filter fun i : Fin N ↦ centerShift N i ∈ S).card = S.card := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa [centeredIdx_def] using hS)
    subst hS0; simp
  · have : NeZero N := ⟨hpos.ne'⟩
    exact Finset.card_bij (fun i _ ↦ centerShift N i) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ centerShift_injective N h) fun k hk ↦ ⟨uncenterIdx N k,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rwa [centerShift_uncenterIdx_of_mem (hS hk)]⟩,
        centerShift_uncenterIdx_of_mem (hS hk)⟩

/-- Non-adaptive Frobenius error identity (`\ref{na}`), correcting the non-acquired count from
`N * M - |Λ|` to `N * M - M * |Λ ∩ Λ_N|`. -/
theorem nonAdaptive_frobenius_norm_sq {N M : ℕ} (S : Finset ℤ)
    (Q : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec
    ‖1 - Q * D‖ ^ 2 =
      (∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin M × Fin N ↦ centerShift N ℓ.2 ∈ S,
        (‖1 - Q ℓ ℓ‖ ^ 2 + ∑ k ∈ Finset.univ.erase ℓ, ‖Q k ℓ‖ ^ 2)) +
      ((N * M - M * (Finset.univ.filter fun i : Fin N ↦ centerShift N i ∈ S).card : ℕ) : ℝ) := by
  intro D; rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  have hcol (ℓ : Fin M × Fin N) : (∑ k : Fin M × Fin N, Complex.normSq ((1 - Q * D) k ℓ)) =
      if centerShift N ℓ.2 ∈ S then
        ‖1 - Q ℓ ℓ‖ ^ 2 + ∑ k ∈ Finset.univ.erase ℓ, ‖Q k ℓ‖ ^ 2 else 1 := by
    have hD (k : Fin M × Fin N) : (Q * D) k ℓ = Q k ℓ * D ℓ ℓ := by simp [D, Matrix.mul_diagonal]
    split_ifs with hmem
    · have hD1 : D ℓ ℓ = 1 := by simp [D, hmem]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]
      exact congrArg₂ (· + ·) (by simp [hD, hD1, Complex.normSq_eq_norm_sq])
        (Finset.sum_congr rfl fun k hk ↦ by
          simp [hD, hD1, (Finset.mem_erase.mp hk).1, Complex.normSq_eq_norm_sq])
    · have hD0 : D ℓ ℓ = 0 := by simp [D, hmem]
      rw [Finset.sum_eq_single ℓ (fun k _ hne ↦ by simp [hD, hD0, hne])
        (fun h ↦ absurd (Finset.mem_univ ℓ) h)]; simp [hD, hD0]
  simp_rw [hcol, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ℓ : Fin M × Fin N ↦ centerShift N ℓ.2 ∈ S)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [(Finset.mem_filter.mp hℓ).2])
    ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun ℓ hℓ ↦ by
      simp [(Finset.mem_filter.mp hℓ).2], Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hprod : (Finset.univ.filter fun ℓ : Fin M × Fin N ↦ centerShift N ℓ.2 ∈ S) =
      (Finset.univ : Finset (Fin M)) ×ˢ
        (Finset.univ.filter fun i : Fin N ↦ centerShift N i ∈ S) := by ext ⟨j, i⟩; simp
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M × Fin N))) (fun ℓ ↦ centerShift N ℓ.2 ∈ S)
  simp [hprod, Finset.card_product, mul_comm M N] at hpart; omega

private lemma diag_mask_idem {N M : ℕ} (S : Finset ℤ) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec
    D * D = D := by
  intro D; dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext ⟨j, i⟩
  simp only [vec_apply, ofRealMatrix_apply, rowMaskMatrix_apply, rowMaskVec_apply]
  split_ifs <;> simp

/-- Non-adaptive optimality in the Frobenius norm (L568). -/
theorem nonAdaptive_optimal_frobenius {N M : ℕ} (S : Finset ℤ)
    (Q : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec
    ‖1 - D * D‖ ≤ ‖1 - Q * D‖ := by
  intro D; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [nonAdaptive_frobenius_norm_sq S D, nonAdaptive_frobenius_norm_sq S Q]
  rw [Finset.sum_eq_zero fun ℓ hℓ ↦ by
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [D, Matrix.diagonal_apply_ne _
        (Finset.mem_erase.mp hk).1], show D ℓ ℓ = 1 by simp [D, (Finset.mem_filter.mp hℓ).2]]
      simp, zero_add]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Concrete `2 × 2` counterexample refuting the `N * M - |Λ|` non-acquired count at L565. -/
theorem nonAdaptive_frobenius_count_counterexample :
    let S : Finset ℤ := {0}
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec
    ‖1 - D * D‖ ^ 2 = ((2 * 2 - 2 * S.card : ℕ) : ℝ) ∧
      ‖1 - D * D‖ ^ 2 ≠ ((2 * 2 - S.card : ℕ) : ℝ) := by
  intro S D; rw [nonAdaptive_frobenius_norm_sq S D, card_filter_centerShift_mem S fun k hk ↦ by
    simp_all [S, centeredIdx_def], Finset.sum_eq_zero fun ℓ hℓ ↦ by
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [D, Matrix.diagonal_apply_ne _
        (Finset.mem_erase.mp hk).1], show D ℓ ℓ = 1 by simp [D, (Finset.mem_filter.mp hℓ).2]]
      simp, zero_add]; norm_num [S]

/-- Non-adaptive optimality in the complex spectral operator norm (L569). -/
theorem nonAdaptive_optimal_spectral {N M : ℕ} (S : Finset ℤ)
    (Q : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    let D : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
      Matrix.diagonal (ofRealMatrix (rowMaskMatrix S)).vec
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N) (1 - D * D)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N) (1 - Q * D)‖ := by
  intro D; let toCLM := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Fin N)
  by_cases hex : ∃ ℓ₀ : Fin M × Fin N, centerShift N ℓ₀.2 ∉ S
  · obtain ⟨ℓ₀, hℓ₀⟩ := hex
    have hle1 : ‖toCLM (1 - D * D)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), diag_mask_idem S,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Matrix.mulVec_diagonal]
      by_cases hmem : centerShift N ℓ.2 ∈ S <;> simp [hmem]
    have hge1 : 1 ≤ ‖toCLM (1 - Q * D)‖ := by
      let e : EuclideanSpace ℂ (Fin M × Fin N) := PiLp.single 2 ℓ₀ 1
      have hDe : D *ᵥ e.ofLp = 0 := by
        ext ℓ; rw [Matrix.mulVec_diagonal]; by_cases h : ℓ = ℓ₀ <;> simp [e, h, hℓ₀]
      have happly : toCLM (1 - Q * D) e = e := by
        ext ℓ; rw [Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec, hDe, Matrix.mulVec_zero, sub_zero]
      have hle := (toCLM (1 - Q * D)).le_opNorm e
      rwa [happly, PiLp.norm_single, norm_one, mul_one] at hle
    exact hle1.trans hge1
  · push Not at hex
    have hD1 : D = 1 := by ext ℓ₁ ℓ₂; by_cases h : ℓ₁ = ℓ₂ <;> simp [D, Matrix.one_apply, h, hex]
    simp [hD1]

end NonAdaptiveApproach

/-! ### 5. Low-Rank Approximation Bounds -/

section LowRankApproximation

private lemma rank_unitary_mul {N M : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (X : Matrix (Fin N) (Fin M) ℂ) : (U * X).rank = X.rank :=
  le_antisymm (Matrix.rank_mul_le_right U X) <|
    calc X.rank = ((Uᴴ * U) * X).rank := by rw [hU, Matrix.one_mul]
      _ = (Uᴴ * (U * X)).rank := by rw [Matrix.mul_assoc]
      _ ≤ (U * X).rank := Matrix.rank_mul_le_right _ _

private lemma rank_mul_unitary {N M : ℕ} (V : Matrix (Fin M) (Fin M) ℂ)
    (hV : V * Vᴴ = 1) (X : Matrix (Fin N) (Fin M) ℂ) : (X * V).rank = X.rank :=
  le_antisymm (Matrix.rank_mul_le_left X V) <|
    calc X.rank = (X * (V * Vᴴ)).rank := by rw [hV, Matrix.mul_one]
      _ = ((X * V) * Vᴴ).rank := by rw [← Matrix.mul_assoc]
      _ ≤ (X * V).rank := Matrix.rank_mul_le_left _ _

/-- Rank invariance of zero refilling: `rank (zeroRefill S A) = rank (P^(S) ⊙ Â)` (L580). -/
theorem rank_zeroRefill_eq {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    (zeroRefill S A).rank = (ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A).rank := by
  rw [zeroRefill_def, idft2D_def, rank_mul_unitary (centeredDFT M)ᴴ (by
      rw [Matrix.conjTranspose_conjTranspose]; exact centeredDFT_conjTranspose_mul_self M),
    rank_unitary_mul (centeredDFT N)ᴴ (by
      rw [Matrix.conjTranspose_conjTranspose]; exact centeredDFT_mul_conjTranspose_self N)]

/-- Rank of `zeroRefill S A` is at most the number of acquired rows `|Λ ∩ Λ_N|`. -/
theorem rank_zeroRefill_le_filter_card {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    (zeroRefill S A).rank ≤ (Finset.univ.filter fun i : Fin N ↦ centerShift N i ∈ S).card := by
  rw [rank_zeroRefill_eq]
  refine Matrix.rank_le_card_of_support_subset _ _ fun i hi ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Function.mem_support, Finset.mem_univ,
    true_and] at hi ⊢
  by_contra hnot; exact hi <| funext fun j ↦ by
    simp [Matrix.row_apply, Matrix.hadamard_apply, ofRealMatrix_apply, rowMaskMatrix_apply,
      rowMaskVec_apply, hnot]

/-- Rank of `zeroRefill S A` is at most `S.card`. -/
theorem rank_zeroRefill_le_card {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ) :
    (zeroRefill S A).rank ≤ S.card := by
  refine (rank_zeroRefill_le_filter_card S A).trans ?_
  rw [← Finset.card_image_of_injective _ (centerShift_injective N)]
  exact Finset.card_le_card fun _ hx ↦
    let ⟨_, hi, h⟩ := Finset.mem_image.mp hx; h ▸ (Finset.mem_filter.mp hi).2

/-- Rank bound `(zeroRefill S A).rank ≤ N / r` when at most `N / r` rows are acquired. -/
theorem rank_zeroRefill_le_div {N M r : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    (A : Matrix (Fin N) (Fin M) ℂ)
    (hcard : (Finset.univ.filter fun i : Fin N ↦ centerShift N i ∈ S).card ≤ N / r) :
    (zeroRefill S A).rank ≤ N / r :=
  (rank_zeroRefill_le_filter_card S A).trans hcard

/-- Any Fourier-consistent reconstruction `B` has `rank B ≥ rank (zeroRefill S A)` (L581). -/
theorem rank_zeroRefill_le_of_fourier_eq {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    {A B : Matrix (Fin N) (Fin M) ℂ}
    (heq : ofRealMatrix (rowMaskMatrix S) ⊙ dft2D B =
      ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A) :
    (zeroRefill S A).rank ≤ B.rank := by
  have hdiag : ofRealMatrix (rowMaskMatrix S) ⊙ dft2D B =
      Matrix.diagonal (fun i : Fin N ↦ (rowMaskVec S i : ℂ)) * dft2D B := by
    ext i j; simp [Matrix.hadamard_apply, ofRealMatrix_apply, rowMaskMatrix_apply]
  rw [rank_zeroRefill_eq, ← heq, hdiag]
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  rw [dft2D_def, rank_mul_unitary (centeredDFT M) (centeredDFT_mul_conjTranspose_self M),
    rank_unitary_mul (centeredDFT N) (centeredDFT_conjTranspose_mul_self N)]

/-- Infeasibility below `(zeroRefill S A).rank`: no matrix `B` of strictly smaller rank can
satisfy the acquired Fourier constraints (L581--582). -/
theorem fourier_ne_of_rank_lt_zeroRefill {N M : ℕ} [NeZero N] [NeZero M] (S : Finset ℤ)
    {A B : Matrix (Fin N) (Fin M) ℂ} (hlt : B.rank < (zeroRefill S A).rank) :
    ofRealMatrix (rowMaskMatrix S) ⊙ dft2D B ≠ ofRealMatrix (rowMaskMatrix S) ⊙ dft2D A :=
  fun h ↦ absurd (rank_zeroRefill_le_of_fourier_eq S h) (not_le_of_gt hlt)

end LowRankApproximation

end Papers.arxiv_2510_18045
