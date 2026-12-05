module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Krishan Malhotra, Manisha Chhillar,
   Lalit Kumar Vashisht, "Discrete frames of non-uniform shifts in frequency domain",
   arXiv:2508.00389, https://arxiv.org/abs/2508.00389. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.NonuniformSpectralPair
public import PaperLib.Analysis.InnerProductSpace.BesselSynthesis
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Basic Definitions, Signal Spaces, and Nonuniform Shift Systems (`arXiv:2508.00389v1`)

Foundational carriers, nonuniform shift operators, and frame predicates from Section 1 and the
opening of Section 2 of Hari Krishan Malhotra, Manisha Chhillar, and Lalit Kumar Vashisht,
*Discrete frames of non-uniform shifts in frequency domain* (`arXiv:2508.00389v1`):

- **Gabardo–Nashed spectral pair $(\Omega, \Lambda)$**: two-interval domain
  `omegaSet N = [0, 1/2) ∪ [N/2, (N+1)/2)` and nonuniform spectrum
  `lambdaSet N r = {0, r/N} + 2ℤ` (`Lambda N r`), with spectral-pair and `HilbertBasis`
  theorems (`isSpectralPair_exp12`, `omegaLambdaHilbertBasis`).
- **Discrete and continuous matrix-valued Hilbert spaces**: Frobenius matrix space `Mat n`,
  sequence space `l2Matrix N r n` ($\ell^2(\Lambda, \mathcal{M}_n)$), scalar coefficient space
  `l2Coeff N r p` ($\ell^2(\Lambda, \mathbb{N}_p, \mathbb{C})$), and frequency-domain space
  `L2Matrix N n` ($L^2(\Omega, \mathcal{M}_n)$).
- **Displacement operator $\mathcal{D}_{2N\lambda}$ and matrix-valued DFNS**: unitary shift
  `shiftOp`, shift family `shiftSystem`, frame and Bessel predicates `IsMatrixDFNS` and
  `IsMatrixBessel`, and the synthesis, analysis, and frame operators `synthesisOp`,
  `analysisOp`, `frameOp`.

## Main declarations

- `Papers.arxiv_2508_00389.omegaSet`, `Papers.arxiv_2508_00389.lambdaSet`,
  `Papers.arxiv_2508_00389.Lambda`, `Papers.arxiv_2508_00389.isSpectralPair_exp12`,
  `Papers.arxiv_2508_00389.omegaLambdaHilbertBasis`
- `Papers.arxiv_2508_00389.Mat`, `Papers.arxiv_2508_00389.l2Matrix`,
  `Papers.arxiv_2508_00389.l2Coeff`, `Papers.arxiv_2508_00389.L2Matrix`
- `Papers.arxiv_2508_00389.shiftOp`, `Papers.arxiv_2508_00389.shiftSystem`,
  `Papers.arxiv_2508_00389.IsMatrixDFNS`, `Papers.arxiv_2508_00389.IsMatrixBessel`,
  `Papers.arxiv_2508_00389.synthesisOp`, `Papers.arxiv_2508_00389.analysisOp`,
  `Papers.arxiv_2508_00389.frameOp`

## Source correspondence

- `lalitkv-2.tex` L76–77 (Spectral pair definition): `MeasureTheory.IsSpectralPair`
- `lalitkv-2.tex` L78–79 (`\label{exp12}`, Example 1.2): `isSpectralPair_exp12`,
  `omegaLambdaHilbertBasis`
- `lalitkv-2.tex` L90–117 ($\mathcal{M}_n$, $\ell^2(\Lambda, \mathcal{M}_n)$,
  $\ell^2(\Lambda, \mathbb{N}_p, \mathbb{C})$): `Mat`, `l2Matrix`, `l2Coeff`
- `lalitkv-2.tex` L118–140 (Displacement operator $\mathcal{D}_{2N\lambda}$ and
  $L^2(\Omega, \mathcal{M}_n)$): `shiftOp`, `shiftSystem`, `L2Matrix`
- `lalitkv-2.tex` L180–196: `IsMatrixDFNS`,
  `IsMatrixBessel`, `synthesisOp`, `analysisOp`, `frameOp`

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Examples 2.13 and 3.2).
-/

public noncomputable section

namespace Papers.arxiv_2508_00389

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Frobenius lp

/-! ### 1. Spectral Domain $\Omega$, Nonuniform Spectrum $\Lambda$, and Example 1.2 -/

/-- The Gabardo–Nashed two-interval frequency domain
`Ω = [0, 1/2) ∪ [N/2, (N + 1)/2) ⊆ ℝ`. -/
def omegaSet (N : ℕ) : Set ℝ :=
  MeasureTheory.nonuniformDomainSet N

theorem omegaSet_def (N : ℕ) :
    omegaSet N = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2) :=
  MeasureTheory.nonuniformDomainSet_def N

@[simp]
theorem measurableSet_omegaSet (N : ℕ) : MeasurableSet (omegaSet N) :=
  MeasureTheory.measurableSet_nonuniformDomainSet N

theorem volume_omegaSet {N : ℕ} (hN : 0 < N) : volume (omegaSet N) = 1 :=
  MeasureTheory.volume_nonuniformDomainSet hN

theorem volume_omegaSet_ne_top (N : ℕ) : volume (omegaSet N) ≠ ⊤ :=
  MeasureTheory.volume_nonuniformDomainSet_ne_top N

/-- Finite-measure `Fact` instance for `volume (omegaSet N)`. -/
instance instFactVolumeOmegaSetLtTop (N : ℕ) : Fact (volume (omegaSet N) < ⊤) :=
  ⟨(volume_omegaSet_ne_top N).lt_top⟩

/-- The nonuniform translation spectrum `Λ = {0, r / N} + 2ℤ ⊆ ℝ`. -/
def lambdaSet (N : ℕ) (r : ℤ) : Set ℝ :=
  MeasureTheory.nonuniformSpectrumSet N r

theorem lambdaSet_def (N : ℕ) (r : ℤ) :
    lambdaSet N r = Set.range (MeasureTheory.nonuniformFreq N r) :=
  MeasureTheory.nonuniformSpectrumSet_def N r

/-- Canonical subtype carrier for the discrete nonuniform frequency index set `Λ`. -/
abbrev Lambda (N : ℕ) (r : ℤ) : Type :=
  ↥(MeasureTheory.nonuniformSpectrumSet N r)

/-- Even-integer coset element `2l ∈ Λ` (`l ∈ ℤ`). -/
def lambdaEven (N : ℕ) (r l : ℤ) : Lambda N r :=
  ⟨2 * (l : ℝ), ⟨(l, 0), by simp [MeasureTheory.nonuniformFreq_def]⟩⟩

@[simp]
theorem coe_lambdaEven (N : ℕ) (r l : ℤ) : (lambdaEven N r l : ℝ) = 2 * (l : ℝ) := by rfl

/-- Shifted coset element `r / N + 2l ∈ Λ` (`l ∈ ℤ`). -/
def lambdaCoset (N : ℕ) (r l : ℤ) : Lambda N r :=
  ⟨(r : ℝ) / (N : ℝ) + 2 * (l : ℝ), ⟨(l, 1), by simp [MeasureTheory.nonuniformFreq_def]⟩⟩

@[simp]
theorem coe_lambdaCoset (N : ℕ) (r l : ℤ) :
    (lambdaCoset N r l : ℝ) = (r : ℝ) / (N : ℝ) + 2 * (l : ℝ) := by rfl

/-- Bijection `(ℤ × Fin 2) ≃ Lambda N r` for `0 < N` and odd `r`, decomposing `Λ` into its
disjoint cosets `2ℤ` and `r / N + 2ℤ`. -/
def lambdaEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) : (ℤ × Fin 2) ≃ Lambda N r :=
  Equiv.ofInjective (MeasureTheory.nonuniformFreq N r)
    (MeasureTheory.nonuniformFreq_injective hN hr)

@[simp]
theorem coe_lambdaEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (k : ℤ × Fin 2) :
    (lambdaEquiv hN hr k : ℝ) = MeasureTheory.nonuniformFreq N r k := by rfl

@[simp]
theorem coe_lambdaEquiv_symm {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (μ : Lambda N r) :
    MeasureTheory.nonuniformFreq N r ((lambdaEquiv hN hr).symm μ) = (μ : ℝ) :=
  congrArg Subtype.val ((lambdaEquiv hN hr).apply_symm_apply μ)

@[simp]
theorem lambdaEquiv_zero {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (l : ℤ) :
    lambdaEquiv hN hr (l, 0) = lambdaEven N r l := by
  ext; change MeasureTheory.nonuniformFreq N r (l, 0) = 2 * (l : ℝ)
  simp [MeasureTheory.nonuniformFreq_def]

@[simp]
theorem lambdaEquiv_one {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) (l : ℤ) :
    lambdaEquiv hN hr (l, 1) = lambdaCoset N r l := by
  ext; change MeasureTheory.nonuniformFreq N r (l, 1) = (r : ℝ) / (N : ℝ) + 2 * (l : ℝ)
  simp [MeasureTheory.nonuniformFreq_def]

/-- Decomposition of a summable series over `Lambda N r` into sums over `2ℤ` and `r/N + 2ℤ`. -/
theorem tsum_lambda_eq_add {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    {φ : Lambda N r → ℝ} (hsum : Summable φ) :
    (∑' μ : Lambda N r, φ μ) =
      (∑' l : ℤ, φ (lambdaEven N r l)) + (∑' l : ℤ, φ (lambdaCoset N r l)) := by
  have hhs : HasSum (fun k : ℤ × Fin 2 ↦ φ (lambdaEquiv hN hr k)) (∑' μ : Lambda N r, φ μ) :=
    (lambdaEquiv hN hr).hasSum_iff.mpr hsum.hasSum
  have hpair : Summable (fun k : ℤ × Fin 2 ↦ φ (lambdaEquiv hN hr k)) := hhs.summable
  have h0 : Summable (fun l : ℤ ↦ φ (lambdaEven N r l)) := by
    have hinj : Function.Injective (fun l : ℤ ↦ (l, (0 : Fin 2))) :=
      fun _ _ h ↦ congrArg Prod.fst h
    exact (hpair.comp_injective hinj).congr fun l ↦ by simp
  have h1 : Summable (fun l : ℤ ↦ φ (lambdaCoset N r l)) := by
    have hinj : Function.Injective (fun l : ℤ ↦ (l, (1 : Fin 2))) :=
      fun _ _ h ↦ congrArg Prod.fst h
    exact (hpair.comp_injective hinj).congr fun l ↦ by simp
  rw [← hhs.tsum_eq,
    hpair.tsum_prod' (fun l ↦ hpair.comp_injective (Prod.mk_right_injective l))]
  have hrow :
      (fun l : ℤ ↦ ∑' b : Fin 2, φ (lambdaEquiv hN hr (l, b))) =
        fun l : ℤ ↦ φ (lambdaEven N r l) + φ (lambdaCoset N r l) := by
    ext l
    rw [tsum_fintype, Fin.sum_univ_two, lambdaEquiv_zero, lambdaEquiv_one]
  rw [hrow, h0.tsum_add h1]

/-- For every positive integer `N` and odd integer `r`, `(Ω, Λ)` with
`Ω = [0, 1/2) ∪ [N/2, (N + 1)/2)` and `Λ = {0, r / N} + 2ℤ` is a Gabardo–Nashed spectral pair. -/
theorem isSpectralPair_exp12 {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    MeasureTheory.IsSpectralPair
      (volume.restrict (MeasureTheory.nonuniformDomain N))
      (MeasureTheory.nonuniformSpectrum N r) :=
  MeasureTheory.isSpectralPair_nonuniformDomain hN hr

/-- Orthonormal `HilbertBasis` `{e^{2πi λ x}}_{λ ∈ Λ}` of `L^2(Ω)` indexed directly by
`Lambda N r`. -/
def omegaLambdaHilbertBasis {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    HilbertBasis (Lambda N r) ℂ (Lp ℂ 2 (volume.restrict (omegaSet N))) :=
  HilbertBasis.mk
    (v := fun μ : Lambda N r ↦
      MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ))
    (by
      dsimp only [omegaSet, volume_omegaSet_ne_top]
      have hcomp :
          (fun μ : Lambda N r ↦
            MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
              (MeasureTheory.volume_nonuniformDomainSet_ne_top N) (μ : ℝ)) =
          (fun k : ℤ × Fin 2 ↦
            MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
              (MeasureTheory.volume_nonuniformDomainSet_ne_top N)
              (MeasureTheory.nonuniformFreq N r k)) ∘ (lambdaEquiv hN hr).symm := by
        ext1 μ; simp
      rw [hcomp]
      exact (MeasureTheory.orthonormal_expFreqLp_nonuniformDomainSet hN hr).comp
        (lambdaEquiv hN hr).symm (lambdaEquiv hN hr).symm.injective)
    (by
      dsimp only [omegaSet, volume_omegaSet_ne_top]
      have hcomp :
          (fun μ : Lambda N r ↦
            MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
              (MeasureTheory.volume_nonuniformDomainSet_ne_top N) (μ : ℝ)) =
          (fun k : ℤ × Fin 2 ↦
            MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
              (MeasureTheory.volume_nonuniformDomainSet_ne_top N)
              (MeasureTheory.nonuniformFreq N r k)) ∘ (lambdaEquiv hN hr).symm := by
        ext1 μ; simp
      rw [hcomp, (lambdaEquiv hN hr).symm.surjective.range_comp]
      exact MeasureTheory.dense_expFreqLp_nonuniformDomainSet hN hr)

@[simp]
theorem omegaLambdaHilbertBasis_apply {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r)
    (μ : Lambda N r) :
    omegaLambdaHilbertBasis hN hr μ =
      MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ) := by
  rw [omegaLambdaHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk _ _) μ

/-- Orthonormality of the dilated exponential system `{e^{4πi N λ x}}_{λ ∈ Λ}` in `L^2(Ω)`
indexed by `Lambda N r`. -/
theorem orthonormal_dilatedExp_omegaSet {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) :
    Orthonormal ℂ (fun μ : Lambda N r ↦
      MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N)
        (2 * (N : ℝ) * (μ : ℝ))) := by
  dsimp only [omegaSet, volume_omegaSet_ne_top]
  have hcomp :
      (fun μ : Lambda N r ↦
        MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
          (MeasureTheory.volume_nonuniformDomainSet_ne_top N)
          (2 * (N : ℝ) * (μ : ℝ))) =
      (fun k : ℤ × Fin 2 ↦
        MeasureTheory.expFreqLp (MeasureTheory.nonuniformDomainSet N)
          (MeasureTheory.volume_nonuniformDomainSet_ne_top N)
          (2 * (N : ℝ) * MeasureTheory.nonuniformFreq N r k)) ∘ (lambdaEquiv hN hr).symm := by
    ext1 μ; simp
  rw [hcomp]
  exact (MeasureTheory.orthonormal_expFreqLp_dilated_nonuniformDomainSet hN hr).comp
    (lambdaEquiv hN hr).symm (lambdaEquiv hN hr).symm.injective

/-! ### 2. Closure of $\Lambda$ under Shifts by $2N\Lambda$ -/

private lemma mem_lambdaSet_add_two_mul_int {N : ℕ} {r : ℤ} {x : ℝ}
    (hx : x ∈ MeasureTheory.nonuniformSpectrumSet N r) (m : ℤ) :
    x + 2 * (m : ℝ) ∈ MeasureTheory.nonuniformSpectrumSet N r := by
  rcases hx with ⟨⟨l, b⟩, rfl⟩
  refine ⟨(l + m, b), ?_⟩
  simp only [MeasureTheory.nonuniformFreq_def]
  split_ifs <;> push_cast <;> ring

private lemma exists_two_mul_int_of_mem_lambda {N : ℕ} {r : ℤ} (μ : Lambda N r) :
    ∃ m : ℤ, 2 * (N : ℝ) * (μ : ℝ) = 2 * (m : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨0, by simp⟩
  · rcases μ.2 with ⟨⟨l, b⟩, hμ⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    simp only [MeasureTheory.nonuniformFreq_def] at hμ
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte] at hμ
      exact ⟨2 * (N : ℤ) * l, by rw [← hμ]; push_cast; ring⟩
    · simp only [hb, ↓reduceIte] at hμ
      refine ⟨r + 2 * (N : ℤ) * l, ?_⟩
      rw [← hμ, mul_add, mul_assoc (2 : ℝ) (N : ℝ) ((r : ℝ) / N), mul_div_cancel₀ _ hN]
      push_cast; ring

/-- Shifted frequency `λ' - 2Nλ ∈ Λ` for `λ', λ ∈ Λ`. -/
def lambdaShiftSub {N : ℕ} {r : ℤ} (μ ν : Lambda N r) : Lambda N r :=
  ⟨(μ : ℝ) - 2 * (N : ℝ) * (ν : ℝ), by
    obtain ⟨m, hm⟩ := exists_two_mul_int_of_mem_lambda ν
    rw [hm, show (μ : ℝ) - 2 * (m : ℝ) = (μ : ℝ) + 2 * ((-m : ℤ) : ℝ) by push_cast; ring]
    exact mem_lambdaSet_add_two_mul_int μ.2 (-m)⟩

@[simp]
theorem coe_lambdaShiftSub {N : ℕ} {r : ℤ} (μ ν : Lambda N r) :
    (lambdaShiftSub μ ν : ℝ) = (μ : ℝ) - 2 * (N : ℝ) * (ν : ℝ) := by rfl

/-- Forward-shifted frequency `λ' + 2Nλ ∈ Λ` for `λ', λ ∈ Λ`. -/
def lambdaShiftAdd {N : ℕ} {r : ℤ} (μ ν : Lambda N r) : Lambda N r :=
  ⟨(μ : ℝ) + 2 * (N : ℝ) * (ν : ℝ), by
    obtain ⟨m, hm⟩ := exists_two_mul_int_of_mem_lambda ν
    rw [hm]
    exact mem_lambdaSet_add_two_mul_int μ.2 m⟩

@[simp]
theorem coe_lambdaShiftAdd {N : ℕ} {r : ℤ} (μ ν : Lambda N r) :
    (lambdaShiftAdd μ ν : ℝ) = (μ : ℝ) + 2 * (N : ℝ) * (ν : ℝ) := by rfl

/-- Permutation `λ' ↦ λ' - 2Nλ` of `Λ`. -/
def lambdaShiftPerm {N : ℕ} {r : ℤ} (ν : Lambda N r) : Equiv.Perm (Lambda N r) where
  toFun μ := lambdaShiftSub μ ν
  invFun μ := lambdaShiftAdd μ ν
  left_inv μ := by ext; simp
  right_inv μ := by ext; simp

@[simp]
theorem lambdaShiftPerm_apply {N : ℕ} {r : ℤ} (ν μ : Lambda N r) :
    lambdaShiftPerm ν μ = lambdaShiftSub μ ν := by rfl

@[simp]
theorem lambdaShiftPerm_symm_apply {N : ℕ} {r : ℤ} (ν μ : Lambda N r) :
    (lambdaShiftPerm ν).symm μ = lambdaShiftAdd μ ν := by rfl

/-! ### 3. Matrix-Valued Signal Spaces and Displacement Operator $\mathcal{D}_{2N\lambda}$ -/

/-- Complex `n × n` matrices $\mathcal{M}_n = M_n(\mathbb{C})$ equipped with the Frobenius inner
product and norm (`Matrix.Norms.Frobenius`). -/
abbrev Mat (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℂ

/-- Squared Frobenius norm expansion `‖A‖^2 = ∑ m, ∑ k, ‖A m k‖^2`. -/
theorem norm_mat_sq {n : ℕ} (A : Mat n) :
    ‖A‖ ^ 2 = ∑ m : Fin n, ∑ k : Fin n, ‖A m k‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

/-- Discrete matrix-valued sequence space $\ell^2(\Lambda, \mathcal{M}_n)$. -/
abbrev l2Matrix (N : ℕ) (r : ℤ) (n : ℕ) : Type :=
  lp (fun _ : Lambda N r ↦ Mat n) 2

/-- Scalar coefficient space $\ell^2(\Lambda, \mathbb{N}_p, \mathbb{C})$. -/
abbrev l2Coeff (N : ℕ) (r : ℤ) (p : ℕ) : Type :=
  lp (fun _ : Lambda N r × Fin p ↦ ℂ) 2

/-- Continuous matrix-valued frequency space $L^2(\Omega, \mathcal{M}_n)$. -/
abbrev L2Matrix (N : ℕ) (n : ℕ) : Type :=
  Lp (Mat n) 2 (volume.restrict (omegaSet N))

/-- Squared norm expansion on `l2Matrix N r n`. -/
theorem norm_l2Matrix_sq {N : ℕ} {r : ℤ} {n : ℕ} (f : l2Matrix N r n) :
    ‖f‖ ^ 2 = ∑' μ : Lambda N r, ‖f μ‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
  rw [h2] at h
  simpa [Real.rpow_two] using h

/-- Squared norm expansion on `l2Coeff N r p`. -/
theorem norm_l2Coeff_sq {N : ℕ} {r : ℤ} {p : ℕ} (c : l2Coeff N r p) :
    ‖c‖ ^ 2 = ∑' idx : Lambda N r × Fin p, ‖c idx‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at h
  simpa [Real.rpow_two] using h

/-- Squared norm expansion on `L2Matrix N n`. -/
theorem norm_L2Matrix_sq {N n : ℕ} (F : L2Matrix N n) :
    ‖F‖ ^ 2 = ∫ x in omegaSet N, ‖(F : ℝ → Mat n) x‖ ^ 2 := by
  have h1 : (⟪F, F⟫_ℂ).re = ‖F‖ ^ 2 := by
    simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) F).symm
  rw [← h1, L2.inner_def]
  have hre := Complex.reCLM.integral_comp_comm (L2.integrable_inner F F)
  change (Complex.reCLM (∫ a in omegaSet N, ⟪(F : ℝ → Mat n) a, (F : ℝ → Mat n) a⟫_ℂ)) = _
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((F : ℝ → Mat n) x)).symm

/-- Single-frequency matrix sequence supported at `μ ∈ Λ` with matrix value `A`. -/
def l2MatrixSingle {N : ℕ} {r : ℤ} {n : ℕ} (μ : Lambda N r) (A : Mat n) : l2Matrix N r n :=
  by classical exact lp.single 2 μ A

@[simp]
theorem l2MatrixSingle_apply_self {N : ℕ} {r : ℤ} {n : ℕ} (μ : Lambda N r) (A : Mat n) :
    l2MatrixSingle μ A μ = A := by
  classical
  change (lp.single 2 μ A : Lambda N r → Mat n) μ = A
  simp

theorem l2MatrixSingle_apply_of_ne {N : ℕ} {r : ℤ} {n : ℕ} {μ ν : Lambda N r}
    (hne : ν ≠ μ) (A : Mat n) :
    l2MatrixSingle μ A ν = 0 := by
  classical
  change (lp.single 2 μ A : Lambda N r → Mat n) ν = 0
  exact Pi.single_eq_of_ne (M := fun _ : Lambda N r ↦ Mat n) hne A

@[simp]
theorem norm_l2MatrixSingle {N : ℕ} {r : ℤ} {n : ℕ} (μ : Lambda N r) (A : Mat n) :
    ‖l2MatrixSingle μ A‖ = ‖A‖ := by
  classical
  change ‖(lp.single 2 μ A : l2Matrix N r n)‖ = ‖A‖
  simp

@[simp]
theorem inner_l2MatrixSingle_left {N : ℕ} {r : ℤ} {n : ℕ} (μ : Lambda N r) (A : Mat n)
    (f : l2Matrix N r n) :
    ⟪l2MatrixSingle μ A, f⟫_ℂ = ⟪A, f μ⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_single μ]
  · simp [l2MatrixSingle]
  · intro ν hne
    change ⟪l2MatrixSingle μ A ν, f ν⟫_ℂ = 0
    rw [l2MatrixSingle_apply_of_ne hne, inner_zero_left]

/-- Canonical `HasSum` expansion of `f ∈ ℓ²(Λ, M_n)` in `l2MatrixSingle` atoms. -/
theorem hasSum_l2MatrixSingle {N : ℕ} {r : ℤ} {n : ℕ} (f : l2Matrix N r n) :
    HasSum (fun μ : Lambda N r ↦ l2MatrixSingle μ (f μ)) f := by
  classical
  simpa only [l2MatrixSingle] using lp.hasSum_single ENNReal.ofNat_ne_top f

/-- Unitary displacement (shift) operator $\mathcal{D}_{2N\lambda} : \ell^2(\Lambda, \mathcal{M}_n)
\to \ell^2(\Lambda, \mathcal{M}_n)$ sending `f` to `λ' ↦ f(λ' - 2Nλ)`. -/
def shiftOp (N : ℕ) (r : ℤ) {n : ℕ} (ν : Lambda N r) :
    l2Matrix N r n ≃ₗᵢ[ℂ] l2Matrix N r n where
  toFun f :=
    ⟨fun μ ↦ f (lambdaShiftPerm ν μ), by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      rw [h2]
      have hf : Summable (fun μ : Lambda N r ↦ ‖f μ‖ ^ (2 : ℝ)) := by
        simpa [h2] using f.2.summable (by norm_num)
      exact (lambdaShiftPerm ν).summable_iff.mpr hf⟩
  map_add' _ _ := by ext _ _ _; rfl
  map_smul' _ _ := by ext _ _ _; rfl
  invFun f :=
    ⟨fun μ ↦ f ((lambdaShiftPerm ν).symm μ), by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      rw [h2]
      have hf : Summable (fun μ : Lambda N r ↦ ‖f μ‖ ^ (2 : ℝ)) := by
        simpa [h2] using f.2.summable (by norm_num)
      exact (lambdaShiftPerm ν).symm.summable_iff.mpr hf⟩
  left_inv f := by
    ext μ m k
    change f (lambdaShiftPerm ν ((lambdaShiftPerm ν).symm μ)) m k = f μ m k
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    ext μ m k
    change f ((lambdaShiftPerm ν).symm (lambdaShiftPerm ν μ)) m k = f μ m k
    rw [Equiv.symm_apply_apply]
  norm_map' f := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_l2Matrix_sq, norm_l2Matrix_sq]
    exact (lambdaShiftPerm ν).tsum_eq (fun μ ↦ ‖f μ‖ ^ 2)

@[simp]
theorem shiftOp_apply {N : ℕ} {r : ℤ} {n : ℕ} (ν : Lambda N r) (f : l2Matrix N r n)
    (μ : Lambda N r) :
    shiftOp N r ν f μ = f (lambdaShiftSub μ ν) := by rfl

@[simp]
theorem shiftOp_l2MatrixSingle {N : ℕ} {r : ℤ} {n : ℕ} (ν μ : Lambda N r) (A : Mat n) :
    shiftOp N r ν (l2MatrixSingle μ A) = l2MatrixSingle (lambdaShiftAdd μ ν) A := by
  ext ξ m k
  by_cases h : ξ = lambdaShiftAdd μ ν
  · subst h
    have hcancel : lambdaShiftSub (lambdaShiftAdd μ ν) ν = μ := by ext; simp
    rw [shiftOp_apply, hcancel, l2MatrixSingle_apply_self, l2MatrixSingle_apply_self]
  · have hsub : lambdaShiftSub ξ ν ≠ μ := fun heq ↦
      h (by rw [← heq]; ext; simp)
    rw [shiftOp_apply, l2MatrixSingle_apply_of_ne hsub, l2MatrixSingle_apply_of_ne h]

/-! ### 4. Matrix-Valued DFNS, Bessel Sequences, and Frame Operators -/

/-- Discrete matrix-valued nonuniform displacement system
$\{\mathcal{D}_{2N\lambda}\mathbf{f}_j\}_{\lambda \in \Lambda, j \in \mathbb{N}_p}$. -/
def shiftSystem {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n) :
    Lambda N r × Fin p → l2Matrix N r n :=
  fun idx ↦ shiftOp N r idx.1 (f idx.2)

@[simp]
theorem shiftSystem_apply {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n)
    (idx : Lambda N r × Fin p) :
    shiftSystem f idx = shiftOp N r idx.1 (f idx.2) := by rfl

/-- Predicate stating that $\{\mathcal{D}_{2N\lambda}\mathbf{f}_j\}_{\lambda \in \Lambda, j \in
\mathrm{Fin}\,p}$ is a matrix-valued discrete frame of nonuniform shifts (matrix-valued DFNS) for
$\ell^2(\Lambda, \mathcal{M}_n)$ with lower frame bound `a₀` and upper frame bound `b₀`. -/
def IsMatrixDFNS {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n) (a₀ b₀ : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame ℂ (shiftSystem f) a₀ b₀

theorem isMatrixDFNS_def {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n) (a₀ b₀ : ℝ) :
    IsMatrixDFNS f a₀ b₀ = InnerProductSpace.IsHilbertFrame ℂ (shiftSystem f) a₀ b₀ := by rfl

@[simp, grind =]
theorem isMatrixDFNS_iff {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {a₀ b₀ : ℝ} :
    IsMatrixDFNS f a₀ b₀ ↔
      0 < a₀ ∧ a₀ ≤ b₀ ∧ ∀ g : l2Matrix N r n,
        Summable (fun idx : Lambda N r × Fin p ↦ ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) ∧
        a₀ * ‖g‖ ^ 2 ≤
          (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) ∧
        (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) ≤
          b₀ * ‖g‖ ^ 2 := by
  rw [isMatrixDFNS_def, InnerProductSpace.isHilbertFrame_iff]
  simp only [shiftSystem_apply]

/-- Matrix-valued discrete Bessel sequence of nonuniform shifts with positive Bessel bound `b₀`. -/
def IsMatrixBessel {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n) (b₀ : ℝ) : Prop :=
  0 < b₀ ∧ InnerProductSpace.IsBesselFamily ℂ (shiftSystem f) b₀

theorem isMatrixBessel_def {N : ℕ} {r : ℤ} {n p : ℕ} (f : Fin p → l2Matrix N r n) (b₀ : ℝ) :
    IsMatrixBessel f b₀ = (0 < b₀ ∧ InnerProductSpace.IsBesselFamily ℂ (shiftSystem f) b₀) := by rfl

@[simp, grind =]
theorem isMatrixBessel_iff {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ} :
    IsMatrixBessel f b₀ ↔
      0 < b₀ ∧ ∀ g : l2Matrix N r n,
        Summable (fun idx : Lambda N r × Fin p ↦ ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) ∧
        (∑' idx : Lambda N r × Fin p, ‖⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ‖ ^ 2) ≤
          b₀ * ‖g‖ ^ 2 := by
  rw [isMatrixBessel_def, InnerProductSpace.isBesselFamily_iff]
  simp only [shiftSystem_apply]
  exact ⟨fun ⟨hb, _, h⟩ ↦ ⟨hb, h⟩, fun ⟨hb, h⟩ ↦ ⟨hb, hb.le, h⟩⟩

/-- Every matrix-valued DFNS with bounds `(a₀, b₀)` is a matrix-valued Bessel sequence with bound
`b₀`. -/
theorem IsMatrixDFNS.isMatrixBessel {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n}
    {a₀ b₀ : ℝ} (hf : IsMatrixDFNS f a₀ b₀) : IsMatrixBessel f b₀ := by
  rw [isMatrixDFNS_def] at hf
  have hiff := InnerProductSpace.isHilbertFrame_iff.mp hf
  exact ⟨hiff.1.trans_le hiff.2.1, hf.isBesselFamily⟩

private lemma inner_l2Matrix_smul_right {N : ℕ} {r : ℤ} {n : ℕ}
    (y u : l2Matrix N r n) (z : ℂ) :
    ⟪y, z • u⟫_ℂ = z * ⟪y, u⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun μ ↦ ?_
  change ⟪y μ, z • u μ⟫_ℂ = z * ⟪y μ, u μ⟫_ℂ
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Synthesis (pre-frame) operator $\mathcal{T} : \ell^2(\Lambda, \mathbb{N}_p, \mathbb{C}) \to
\ell^2(\Lambda, \mathcal{M}_n)$ associated with a matrix-valued Bessel sequence. -/
def synthesisOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) :=
  hb.2.synthesisCLM

/-- Unconditional series representation of `synthesisOp`. -/
theorem hasSum_synthesisOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) (c : l2Coeff N r p) :
    HasSum (fun idx : Lambda N r × Fin p ↦ c idx • shiftOp N r idx.1 (f idx.2))
      (synthesisOp hb c) := by
  refine (hb.2.hasSum_synthesisCLM c).congr_fun fun idx ↦ ?_
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_smul_right, shiftSystem_apply, inner_l2Matrix_smul_right]

/-- Analysis operator $\mathcal{T}^* : \ell^2(\Lambda, \mathcal{M}_n) \to
\ell^2(\Lambda, \mathbb{N}_p, \mathbb{C})$ associated with a matrix-valued Bessel sequence. -/
def analysisOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) :=
  hb.2.analysisCLM

@[simp]
theorem analysisOp_apply {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) (g : l2Matrix N r n) (idx : Lambda N r × Fin p) :
    (analysisOp hb g : Lambda N r × Fin p → ℂ) idx = ⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ := by
  rw [analysisOp, hb.2.analysisCLM_apply, shiftSystem_apply]

/-- Hilbert-adjoint identity `(synthesisOp hb).adjoint = analysisOp hb`. -/
@[simp]
theorem adjoint_synthesisOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) :
    (synthesisOp hb).adjoint = analysisOp hb := by
  rw [synthesisOp, analysisOp, hb.2.adjoint_synthesisCLM]

/-- Frame operator $\mathcal{S} = \mathcal{T}\mathcal{T}^* : \ell^2(\Lambda, \mathcal{M}_n) \to
\ell^2(\Lambda, \mathcal{M}_n)$ associated with a matrix-valued Bessel sequence. -/
def frameOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) :=
  hb.2.frameCLM

/-- Pointwise factorization `frameOp hb g = synthesisOp hb (analysisOp hb g)`. -/
@[simp]
theorem frameOp_apply {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) (g : l2Matrix N r n) :
    frameOp hb g = synthesisOp hb (analysisOp hb g) :=
  hb.2.frameCLM_apply g

/-- Unconditional series representation of `frameOp`. -/
theorem hasSum_frameOp {N : ℕ} {r : ℤ} {n p : ℕ} {f : Fin p → l2Matrix N r n} {b₀ : ℝ}
    (hb : IsMatrixBessel f b₀) (g : l2Matrix N r n) :
    HasSum (fun idx : Lambda N r × Fin p ↦
      ⟪shiftOp N r idx.1 (f idx.2), g⟫_ℂ • shiftOp N r idx.1 (f idx.2))
      (frameOp hb g) := by
  rw [frameOp_apply, synthesisOp, analysisOp]
  refine (hb.2.hasSum_synthesisCLM (hb.2.analysisCLM g)).congr_fun fun idx ↦ ?_
  rw [hb.2.analysisCLM_apply, shiftSystem_apply]
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_smul_right, inner_l2Matrix_smul_right]

end Papers.arxiv_2508_00389
