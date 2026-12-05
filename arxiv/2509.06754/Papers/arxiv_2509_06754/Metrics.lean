module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tang, "Image Encryption Scheme Based
   on Hyper-Chaotic Map and Self-Adaptive Diffusion", arXiv:2509.06754,
   https://arxiv.org/abs/2509.06754. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2509_06754.Encryption

import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Cryptanalysis and Statistical Performance Metrics

Formalization of Section 5 of Yiqi Tang, *"Image Encryption Scheme Based on Hyper-Chaotic Map and
Self-Adaptive Diffusion"* (`arXiv:2509.06754`), proved under standard Lean axioms.

## Main results

- `abs_sampleCov_le`, `abs_correlationCoeff_le_one`, `correlationCoeff_symm`,
  `correlationCoeff_self`, `correlationCoeff_affine_left`: Cauchy–Schwarz bound `|CC| ≤ 1`,
  symmetry, self-correlation `1`, and positive affine invariance of the Pearson correlation
  coefficient (`main.tex`, Section 5.3, Eqs. (17)–(20)).
- `npcr_nonneg`, `npcr_le_hundred`, `npcr_eq_zero_iff`, `npcr_eq_hundred_iff`, `npcr_symm`,
  `npcr_triangle`, `npcr_confuse`: range `[0%, 100%]`, identity/metric properties, and confusion
  invariance of the Number of Pixel Change Rate (`main.tex`, Section 5.4, Eqs. (21)–(22)).
- `empiricalPMF`, `imageEntropy`, `imageEntropy_nonneg`, `imageEntropy_gray_le_eight`,
  `imageEntropy_confuse`, `imageEntropy_eq_eight_of_uniform`,
  `imageEntropy_encryptWithKey_constImage`, `imageEntropy_encryptWithKey_chessboard`:
  Shannon information entropy via `Cslib.Probability.PMF.entropy`, proving the theoretical 8-bit
  maximum `8`, exact invariance under confusion, exact attainment of `8` on encrypted constant
  images (`256 ∣ M * N`), and total entropy collapse to `0` on encrypted extreme chessboard images
  (`main.tex`, Sections 5.5 and 6.2.2).
-/

public section

namespace Papers.arxiv_2509_06754

open Cslib.Crypto Cslib.Probability

/-! ### 1. Correlation Coefficient (Section 5.3, Eqs. (17)–(20)) -/

/-- Sample mean `(1 / N) ∑ x_i` of a finite real sequence (`main.tex`, Section 5.3). -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i) / (N : ℝ)

/-- Sample covariance `Cov(x, y) = (1 / N) ∑ (x_i - x̄)(y_i - ȳ)` (`main.tex`, Eq. (18)). -/
noncomputable def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) / (N : ℝ)

/-- Sample standard deviation `Std(x) = √((1 / N) ∑ (x_i - x̄)^2)` (`main.tex`, Eqs. (19)–(20)).
-/
noncomputable def sampleStd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N, (x i - sampleMean x) ^ 2) / (N : ℝ))

/-- Pearson correlation coefficient `CC = Cov(x, y) / (Std(x) * Std(y))` (`main.tex`, Eq. (17)).
-/
noncomputable def correlationCoeff {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / (sampleStd x * sampleStd y)

/-- Sample standard deviation is always nonnegative. -/
theorem sampleStd_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleStd x :=
  Real.sqrt_nonneg _

/-- Sample covariance is symmetric in its two arguments. -/
theorem sampleCov_symm {N : ℕ} (x y : Fin N → ℝ) : sampleCov x y = sampleCov y x := by
  unfold sampleCov
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Self-covariance equals the square of the sample standard deviation. -/
theorem sampleCov_self {N : ℕ} (x : Fin N → ℝ) : sampleCov x x = (sampleStd x) ^ 2 := by
  unfold sampleCov sampleStd
  have hnn : 0 ≤ (∑ i : Fin N, (x i - sampleMean x) ^ 2) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
  rw [Real.sq_sqrt hnn]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- The correlation coefficient is symmetric in `(x, y)`. -/
theorem correlationCoeff_symm {N : ℕ} (x y : Fin N → ℝ) :
    correlationCoeff x y = correlationCoeff y x := by
  unfold correlationCoeff
  rw [sampleCov_symm, mul_comm (sampleStd x)]

/-- A sequence with positive standard deviation has self-correlation equal to `1`. -/
theorem correlationCoeff_self {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleStd x) :
    correlationCoeff x x = 1 := by
  unfold correlationCoeff
  rw [sampleCov_self, sq]
  exact div_self (ne_of_gt (mul_pos hx hx))

/-- Cauchy–Schwarz inequality for sample covariance: `|Cov(x, y)| ≤ Std(x) * Std(y)`. -/
theorem abs_sampleCov_le {N : ℕ} (x y : Fin N → ℝ) :
    |sampleCov x y| ≤ sampleStd x * sampleStd y := by
  by_cases hN : N = 0
  · subst hN
    simp [sampleCov, sampleStd]
  have hcs :
      (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 ≤
        (∑ i : Fin N, (x i - sampleMean x) ^ 2) * (∑ i : Fin N, (y i - sampleMean y) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i - sampleMean x)
      (fun i ↦ y i - sampleMean y)
  have hdiv : (sampleCov x y) ^ 2 ≤ (sampleStd x * sampleStd y) ^ 2 := by
    rw [mul_pow, ← sampleCov_self, ← sampleCov_self]
    unfold sampleCov
    rw [div_pow, div_mul_div_comm, ← sq]
    simp_rw [← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have hstd_nn : 0 ≤ sampleStd x * sampleStd y :=
    mul_nonneg (sampleStd_nonneg x) (sampleStd_nonneg y)
  have hsq : |sampleCov x y| ^ 2 ≤ (sampleStd x * sampleStd y) ^ 2 := by
    simpa [sq_abs] using hdiv
  nlinarith [abs_nonneg (sampleCov x y)]

/-- Cauchy–Schwarz bound for the correlation coefficient (`main.tex`, Section 5.3):
`|CC(x, y)| ≤ 1` for all finite real sequences `x, y`. -/
theorem abs_correlationCoeff_le_one {N : ℕ} (x y : Fin N → ℝ) :
    |correlationCoeff x y| ≤ 1 := by
  unfold correlationCoeff
  by_cases h0 : sampleStd x * sampleStd y = 0
  · rw [h0, div_zero, abs_zero]
    norm_num
  have hpos : 0 < sampleStd x * sampleStd y :=
    lt_of_le_of_ne (mul_nonneg (sampleStd_nonneg x) (sampleStd_nonneg y)) (Ne.symm h0)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_sampleCov_le x y

/-- Sample mean is affine-equivariant for positive `N`. -/
theorem sampleMean_affine {N : ℕ} (hN : 0 < N) (a b : ℝ) (x : Fin N → ℝ) :
    sampleMean (fun i ↦ a * x i + b) = a * sampleMean x + b := by
  unfold sampleMean
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]

/-- Positive affine rescaling preserves the Pearson correlation coefficient. -/
theorem correlationCoeff_affine_left {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (x y : Fin N → ℝ) :
    correlationCoeff (fun i ↦ a * x i + b) y = correlationCoeff x y := by
  have hdiff : ∀ i : Fin N, (a * x i + b) - sampleMean (fun j ↦ a * x j + b) =
      a * (x i - sampleMean x) := by
    intro i
    rw [sampleMean_affine hN a b x]
    ring
  have hcov : sampleCov (fun i ↦ a * x i + b) y = a * sampleCov x y := by
    unfold sampleCov
    simp_rw [hdiff, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hstd : sampleStd (fun i ↦ a * x i + b) = a * sampleStd x := by
    unfold sampleStd
    simp_rw [hdiff, mul_pow]
    rw [← Finset.mul_sum, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  unfold correlationCoeff
  rw [hcov, hstd, mul_assoc, mul_div_mul_left _ _ (ne_of_gt ha)]

/-- A constant sequence has zero sample standard deviation for `N > 0`. -/
theorem sampleStd_const {N : ℕ} (hN : 0 < N) (c : ℝ) : sampleStd (fun _ : Fin N ↦ c) = 0 := by
  have hmean : sampleMean (fun _ : Fin N ↦ c) = c := by
    have h := sampleMean_affine hN 0 c (fun _ ↦ 0)
    simpa using h
  unfold sampleStd
  simp [hmean]

/-! ### 2. Number of Pixel Change Rate (Section 5.4, Eqs. (21)–(22)) -/

/-- Pixel difference indicator `D(i)` (`0` when equal, `1` when distinct; `main.tex`, Eq. (22)). -/
def pixelDiff {α : Type*} [DecidableEq α] (a b : α) : ℕ :=
  if a = b then 0 else 1

/-- Fractional Number of Pixel Change Rate in `[0, 1]` (Table 1 normalization). -/
noncomputable def npcrRate {M N L : ℕ} (img₁ img₂ : Image M N L) : ℝ :=
  (∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ)) / ((M * N : ℕ) : ℝ)

/-- Percentage Number of Pixel Change Rate in `[0%, 100%]` (`main.tex`, Eq. (21)). -/
noncomputable def npcr {M N L : ℕ} (img₁ img₂ : Image M N L) : ℝ :=
  npcrRate img₁ img₂ * 100

/-- Fractional NPCR is always nonnegative. -/
theorem npcrRate_nonneg {M N L : ℕ} (img₁ img₂ : Image M N L) :
    0 ≤ npcrRate img₁ img₂ := by
  unfold npcrRate
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Fractional NPCR is bounded above by `1`. -/
theorem npcrRate_le_one {M N L : ℕ} (img₁ img₂ : Image M N L) :
    npcrRate img₁ img₂ ≤ 1 := by
  unfold npcrRate
  by_cases h0 : M * N = 0
  · simp [h0]
  have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  rw [div_le_one hpos]
  calc ∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ)
      ≤ ∑ _p : Fin M × Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        unfold pixelDiff
        split_ifs <;> norm_num
    _ = ((M * N : ℕ) : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin]

/-- Percentage NPCR lies in `[0, 100]` (`main.tex`, Section 5.4). -/
theorem npcr_mem_Icc {M N L : ℕ} (img₁ img₂ : Image M N L) :
    npcr img₁ img₂ ∈ Set.Icc (0 : ℝ) 100 := by
  unfold npcr
  exact ⟨mul_nonneg (npcrRate_nonneg img₁ img₂) (by norm_num),
    by linarith [npcrRate_le_one img₁ img₂]⟩

/-- For nonempty images (`0 < M * N`), `NPCR = 0` if and only if the two images are identical. -/
theorem npcr_eq_zero_iff {M N L : ℕ} (hMN : 0 < M * N) (img₁ img₂ : Image M N L) :
    npcr img₁ img₂ = 0 ↔ img₁ = img₂ := by
  have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := Nat.cast_pos.mpr hMN
  unfold npcr npcrRate
  constructor
  · intro h
    have hdiv : (∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ)) /
        ((M * N : ℕ) : ℝ) = 0 := by linarith
    have hsum : ∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ) = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right (ne_of_gt hpos)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ Nat.cast_nonneg
      (α := ℝ) (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2))).mp hsum
    funext i j
    have hij := hall (i, j) (Finset.mem_univ _)
    unfold pixelDiff at hij
    split_ifs at hij with heq
    · exact heq
    · norm_num at hij
  · rintro rfl
    simp [pixelDiff]

/-- For nonempty images (`0 < M * N`), `NPCR = 100` if and only if every pixel changed. -/
theorem npcr_eq_hundred_iff {M N L : ℕ} (hMN : 0 < M * N) (img₁ img₂ : Image M N L) :
    npcr img₁ img₂ = 100 ↔ ∀ i j, img₁ i j ≠ img₂ i j := by
  have hpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := Nat.cast_pos.mpr hMN
  unfold npcr npcrRate
  constructor
  · intro h i j
    have hdiv : (∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ)) /
        ((M * N : ℕ) : ℝ) = 1 := by linarith
    have hsum : ∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ) =
        ((M * N : ℕ) : ℝ) := (div_eq_one_iff_eq (ne_of_gt hpos)).mp hdiv
    by_contra heq
    have hlt : (∑ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ)) <
        ∑ _p : Fin M × Fin N, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(i, j), Finset.mem_univ _, ?_⟩
      · unfold pixelDiff; split_ifs <;> norm_num
      · unfold pixelDiff; simp [heq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul] at hlt
    rw [Nat.cast_mul] at hsum
    linarith
  · intro hne
    have h1 : ∀ p : Fin M × Fin N, (pixelDiff (img₁ p.1 p.2) (img₂ p.1 p.2) : ℝ) = 1 := by
      intro p
      unfold pixelDiff
      simp [hne p.1 p.2]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, div_self (ne_of_gt hpos), one_mul]

/-- NPCR is symmetric in the two compared images. -/
theorem npcr_symm {M N L : ℕ} (img₁ img₂ : Image M N L) :
    npcr img₁ img₂ = npcr img₂ img₁ := by
  unfold npcr npcrRate
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold pixelDiff
  by_cases h : img₁ p.1 p.2 = img₂ p.1 p.2
  · simp [h]
  · simp [h, Ne.symm h]

/-- NPCR satisfies the triangle inequality (scaled normalized Hamming metric). -/
theorem npcr_triangle {M N L : ℕ} (img₁ img₂ img₃ : Image M N L) :
    npcr img₁ img₃ ≤ npcr img₁ img₂ + npcr img₂ img₃ := by
  unfold npcr npcrRate
  rw [← add_mul, ← add_div, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg _))
    (by norm_num)
  unfold pixelDiff
  by_cases h13 : img₁ p.1 p.2 = img₃ p.1 p.2
  · simp only [h13, ↓reduceIte, Nat.cast_zero]
    positivity
  · simp only [h13, ↓reduceIte, Nat.cast_one]
    by_cases h12 : img₁ p.1 p.2 = img₂ p.1 p.2
    · have h23 : img₂ p.1 p.2 ≠ img₃ p.1 p.2 := fun h ↦ h13 (h12.trans h)
      simp [h12, h23]
    · simp only [h12, ↓reduceIte, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) (if img₂ p.1 p.2 = img₃ p.1 p.2 then 0 else 1)]

/-- Applying the same confusion permutation to both images preserves their NPCR. -/
theorem npcr_confuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img₁ img₂ : Image M N L) :
    npcr (confuse seq img₁) (confuse seq img₂) = npcr img₁ img₂ := by
  unfold npcr npcrRate
  congr 2
  refine Fintype.sum_equiv (confusionPerm seq) _ _ fun p ↦ ?_
  rw [confuse_apply, confuse_apply]

/-! ### 3. Information Entropy via `Cslib.Probability.PMF.entropy` (Section 5.5) -/

/-- Empirical grayscale probability mass function of a nonempty `M × N` image, constructed as the
pushforward of `Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)`. -/
noncomputable def empiricalPMF {M N L : ℕ} [NeZero M] [NeZero N] (img : Image M N L) :
    PMF (Fin L) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin M × Fin N)).map fun p ↦ img p.1 p.2

/-- Shannon information entropy (in bits) of an image's empirical grayscale distribution
(`Cslib.Probability.PMF.entropy`; `main.tex`, Section 5.5). -/
noncomputable def imageEntropy {M N L : ℕ} [NeZero M] [NeZero N] (img : Image M N L) : ℝ :=
  Cslib.Probability.PMF.entropy (empiricalPMF img)

/-- Pointwise mass of `empiricalPMF` equals the normalized grayscale histogram. -/
theorem empiricalPMF_apply {M N L : ℕ} [NeZero M] [NeZero N] (img : Image M N L) (g : Fin L) :
    empiricalPMF img g = (imageHistogram img g : ENNReal) / ((M * N : ℕ) : ENNReal) := by
  unfold empiricalPMF
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply]
  have hcard1 : Nat.card {p : Fin M × Fin N // img p.1 p.2 = g} = imageHistogram img g := by
    rw [imageHistogram_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard2 : Fintype.card (Fin M × Fin N) = M * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard1, hcard2]

/-- The empirical PMF of a constant image is the point mass `PMF.pure c`. -/
theorem empiricalPMF_constImage {M N L : ℕ} [NeZero M] [NeZero N] (c : Fin L) :
    empiricalPMF (constImage M N c) = PMF.pure c := by
  unfold empiricalPMF
  have hfn : (fun p : Fin M × Fin N ↦ constImage M N c p.1 p.2) = Function.const _ c :=
    funext fun p ↦ constImage_apply M N c p.1 p.2
  rw [hfn, PMF.map_const]

/-- Confusion preserves the empirical grayscale PMF identically (`main.tex`, Section 4.4). -/
theorem empiricalPMF_confuse {M N L : ℕ} [NeZero M] [NeZero N] (seq : Fin (M * N) → ℝ)
    (img : Image M N L) :
    empiricalPMF (confuse seq img) = empiricalPMF img := by
  unfold empiricalPMF
  have hfn : (fun p : Fin M × Fin N ↦ confuse seq img p.1 p.2) =
      (fun q : Fin M × Fin N ↦ img q.1 q.2) ∘ confusionPerm seq := by
    funext p
    exact confuse_apply seq img p.1 p.2
  rw [hfn, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- If every grayscale level occurs exactly `(M * N) / L` times (`L ∣ M * N`), then the empirical
grayscale distribution is the exact uniform distribution `PMF.uniformOfFintype (Fin L)`. -/
theorem empiricalPMF_eq_uniform_of_histogram {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    (img : Image M N L) (hdvd : L ∣ M * N)
    (hunif : ∀ g : Fin L, imageHistogram img g = (M * N) / L) :
    empiricalPMF img = Cslib.Probability.PMF.uniformOfFintype (Fin L) := by
  ext g
  rw [empiricalPMF_apply, hunif g, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fin]
  have hq_pos : 0 < (M * N) / L := by
    have hMN : 0 < M * N := Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
    have hmul := Nat.mul_div_cancel' hdvd
    by_contra h0
    have hq0 : (M * N) / L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hmul
    omega
  have hMN_eq : ((M * N : ℕ) : ENNReal) = (L : ENNReal) * (((M * N) / L : ℕ) : ENNReal) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hq_ne0 : (((M * N) / L : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
  have hq_top : (((M * N) / L : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hMN_eq, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne L)))
    (Or.inl (ENNReal.natCast_ne_top L)), mul_assoc, ENNReal.inv_mul_cancel hq_ne0 hq_top, mul_one]

/-- Image information entropy is always nonnegative. -/
theorem imageEntropy_nonneg {M N L : ℕ} [NeZero M] [NeZero N] (img : Image M N L) :
    0 ≤ imageEntropy img :=
  Cslib.Probability.PMF.entropy_nonneg (empiricalPMF img)

/-- Image information entropy is bounded above by `log₂ L`. -/
theorem imageEntropy_le_logb {M N L : ℕ} [NeZero M] [NeZero N] (img : Image M N L) :
    imageEntropy img ≤ Real.logb 2 (L : ℝ) := by
  unfold imageEntropy
  simpa [Fintype.card_fin] using Cslib.Probability.PMF.entropy_le_log_card (empiricalPMF img)

/-- Theoretical maximum entropy of 8-bit grayscale images (`main.tex`, Section 5.5):
every 8-bit grayscale image has Shannon information entropy at most `8`. -/
theorem imageEntropy_gray_le_eight {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N) :
    imageEntropy img ≤ 8 := by
  have h := imageEntropy_le_logb img
  have hlog : Real.logb 2 ((2 ^ 8 : ℕ) : ℝ) = 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rwa [hlog] at h

/-- A constant image has zero information entropy. -/
theorem imageEntropy_constImage {M N L : ℕ} [NeZero M] [NeZero N] (c : Fin L) :
    imageEntropy (constImage M N c) = 0 := by
  unfold imageEntropy
  rw [empiricalPMF_constImage, Cslib.Probability.PMF.entropy_pure]

/-- Confusion leaves Shannon information entropy completely invariant (`main.tex`, Section 4.4). -/
theorem imageEntropy_confuse {M N L : ℕ} [NeZero M] [NeZero N] (seq : Fin (M * N) → ℝ)
    (img : Image M N L) :
    imageEntropy (confuse seq img) = imageEntropy img := by
  unfold imageEntropy
  rw [empiricalPMF_confuse]

/-- An 8-bit grayscale image with uniform histogram attains the exact theoretical maximum
information entropy `8` (`main.tex`, Section 5.5). -/
theorem imageEntropy_eq_eight_of_uniform {M N : ℕ} [NeZero M] [NeZero N] (img : GrayImage M N)
    (hdvd : 2 ^ 8 ∣ M * N) (hunif : ∀ g : Byte, imageHistogram img g = (M * N) / 2 ^ 8) :
    imageEntropy img = 8 := by
  unfold imageEntropy
  rw [empiricalPMF_eq_uniform_of_histogram img hdvd hunif,
    Cslib.Probability.PMF.entropy_uniform, Fintype.card_fin]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- End-to-end maximum-entropy theorem (`main.tex`, Sections 3, 4, and 5.5):
whenever `256 ∣ M * N` (such as `16 × 16`, `256 × 256`, or `512 × 512`), encrypting any constant
8-bit grayscale image under any 256-bit key achieves the exact theoretical maximum Shannon entropy
`8`. -/
theorem imageEntropy_encryptWithKey_constImage {M N : ℕ} [NeZero M] [NeZero N]
    (leftFirst : Bool) (k : FixedBytes 32) (c : Byte) (hdvd : 2 ^ 8 ∣ M * N) :
    imageEntropy (encryptWithKey leftFirst k (constImage M N c)) = 8 :=
  imageEntropy_eq_eight_of_uniform _ hdvd
    (encryptWithKey_constImage_uniform_of_dvd leftFirst k c hdvd)

/-- End-to-end chessboard entropy-collapse theorem (`main.tex`, Section 6.2.2):
encrypting the extreme `(0, L - 1)` chessboard image (`L ≥ 2`) under any 256-bit key collapses
the Shannon information entropy to `0`. -/
theorem imageEntropy_encryptWithKey_chessboard {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    (hL : 2 ≤ L) (leftFirst : Bool) (k : FixedBytes 32) :
    imageEntropy (encryptWithKey leftFirst k (chessboardImage M N L)) = 0 := by
  rw [encryptWithKey_chessboardImage hL leftFirst k, imageEntropy_constImage]

end Papers.arxiv_2509_06754

end
