module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.OptimalityDefs
public import PaperLib.Analysis.InnerProductSpace.LinearlyConnectedFrame

/-!
# Single-Erasure Spectrally Optimal `K`-Duals and Linearly Connected Decompositions

Fixed-frame `1`-erasure spectral optimality for `K`-frames on finite-dimensional Hilbert spaces,
Example 4.9 on `EuclideanSpace ℝ (Fin 3)` (non-uniqueness and failure of pair optimality),
iterative uniformization for linearly connected `K`-frames, `K`-redundancy distributions over
`K`-invariant linearly connected decompositions, and canonical `K`-dual spectral optimality
criteria (`arXiv:2508.01964v1`, Section 4.2 Part 1, ll. 652–946).

## Main declarations

* Example 4.9 (ll. 666–760): `ex48K`, `ex48Frame`, `ex48DualFamily`, `ex48AltDual`,
  `isParseval_ex48Frame`, `canonicalKDual_ex48Frame`, `isDual_ex48Frame_iff`,
  `opNormErrorOne_ex48_canonical`, `isOpNormOptimalDualOne_ex48_canonical`,
  `ex48AltDual_ne_canonical_and_isOpNormOptimalDualOne`, `spectralError_one_ex48_canonical`,
  `spectrallyOptimalDual_one_ex48_canonical`, `spectrallyOptimalDual_one_ex48AltDual`,
  `trace_ex48K_div_four`, `not_exists_optimalPair_ex48Frame`.
* Lemma 4.11 & Theorem 4.10 (ll. 771–840): `traceAvgIndices`,
  `exists_isDual_card_eq_trace_div_card_gt`, `exists_isDual_card_inner_flip_gt_of_nonneg`,
  `exists_spectrallyOptimalDual_one_of_isLinearlyConnected`,
  `exists_spectrallyOptimalDual_one_of_isParseval_isLinearlyConnected`.
* `K`-redundancy distribution, Lemma 4.12 & Theorem 4.13 (ll. 809–883): `restrictSubspaceCLM`,
  `restrictSubspaceCLM_nonneg`, `redundancyDist`, `isFrame_of_linearlyConnectedDecomp`,
  `isFrame_restrictSubspaceCLM_part`, `exists_isDual_part_eq_redundancyDist`,
  `exists_isDual_inner_eq_redundancyDist`, `minDualSpectralError_one_eq_sup_redundancyDist`.
* Theorems 4.14–4.15 & Proposition 4.17 (ll. 895–945):
  `spectrallyOptimalDual_one_canonicalKDual_of_disjoint`,
  `uncountable_spectrallyOptimalDual_one_of_disjoint`,
  `not_spectrallyOptimalDual_one_canonicalKDual_of_sum_smul_eq_zero`.

## Source correspondence

`arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`): Example 4.9 (ll. 666–760), Theorem 4.10 (`theorem4point3`, ll. 771–773),
`\delta_i^K` (ll. 809–813), Lemma 4.11 (`lemma4point9`, ll. 818–820), Lemma 4.12 (`lemma4point10`,
ll. 842–845), Theorem 4.13 (ll. 869–871), Theorem 4.14 (`prop3point4`, ll. 899–902), Theorem 4.15
(`thm3point4`, ll. 918–920), and Proposition 4.17 (ll. 933–935).

## Formalization notes

None in the mathematical claims formalized here; in Proposition 4.17 (l. 934), `\Lambda_1` denotes
`J_1` (`canonicalSpectralMaxIndices`), matching l. 939. See `Papers/arxiv_2508_01964/README.md`
(`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Trace and Single-Erasure Helpers -/

section TraceHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

private lemma trace_eq_ofReal_re_and_nonneg {K : E →L[𝕜] E} (hK : 0 ≤ K) :
    LinearMap.trace 𝕜 E K.toLinearMap =
        (RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) : 𝕜) ∧
      0 ≤ RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) := by
  let hpos : K.toLinearMap.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  let b := stdOrthonormalBasis 𝕜 E
  have hterm : ∀ k, ⟪b k, K (b k)⟫_𝕜 = (RCLike.re ⟪K (b k), b k⟫_𝕜 : 𝕜) := fun k ↦ by
    have him := congrArg RCLike.im ((hpos.isSymmetric (b k) (b k)).trans (inner_conj_symm _ _).symm)
    simp only [ContinuousLinearMap.coe_coe, RCLike.conj_im] at him
    change ⟪b k, (K : E →ₗ[𝕜] E) (b k)⟫_𝕜 = _
    rw [← hpos.isSymmetric (b k) (b k)]
    exact RCLike.ext (by simp) (by simp; linarith)
  have htr : LinearMap.trace 𝕜 E K.toLinearMap = ((∑ k, RCLike.re ⟪K (b k), b k⟫_𝕜 : ℝ) : 𝕜) := by
    rw [LinearMap.trace_eq_sum_inner K.toLinearMap b, RCLike.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hre : RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) = ∑ k, RCLike.re ⟪K (b k), b k⟫_𝕜 := by
    rw [htr, RCLike.ofReal_re]
  exact ⟨by rw [← hre] at htr; exact htr, hre ▸ Finset.sum_nonneg fun k _ ↦ hpos.2 (b k)⟩

private lemma re_trace_div_card_le_spectralError_one [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E}
    {F G : ι → E} (hG : KFrame.IsDual 𝕜 K F G) :
    RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) ≤
      spectralError 𝕜 1 F G := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap)
      ≤ ‖∑ i : ι, ⟪G i, F i⟫_𝕜‖ := by rw [hG.sum_inner_eq_trace]; exact RCLike.re_le_norm _
    _ ≤ ∑ i : ι, ‖⟪G i, F i⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, spectralError 𝕜 1 F G := Finset.sum_le_sum fun i _ ↦ le_spectralError_one F G i
    _ = spectralError 𝕜 1 F G * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end TraceHelpers

/-! ### Four-Element `(4,
  3)` Parseval `K`-Frame Example: Non-Uniqueness and Failure of Pair Optimality -/

section Example48

private def diagTwoFinThree (a b : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (WithLp.toLp 2 ![1, 0, 0]) +
    b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (WithLp.toLp 2 ![0, 1, 0])

private lemma diagTwoFinThree_coords (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagTwoFinThree a b x 0 = a * x 0 ∧ diagTwoFinThree a b x 1 = b * x 1 ∧
      diagTwoFinThree a b x 2 = 0 := by simp [diagTwoFinThree]

private lemma diagTwoFinThree_comp (a b c d : ℝ) :
    (diagTwoFinThree a b).toLinearMap ∘ₗ (diagTwoFinThree c d).toLinearMap =
      (diagTwoFinThree (a * c) (b * d)).toLinearMap :=
  LinearMap.ext fun x ↦ by ext j; fin_cases j <;> simp [diagTwoFinThree, mul_assoc]

private lemma isSymmetric_diagTwoFinThree (a b : ℝ) :
    (diagTwoFinThree a b).toLinearMap.IsSymmetric := fun x y ↦ by
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  obtain ⟨hx0, hx1, hx2⟩ := diagTwoFinThree_coords a b x
  obtain ⟨hy0, hy1, hy2⟩ := diagTwoFinThree_coords a b y
  rw [hx0, hx1, hx2, hy0, hy1, hy2]; ring

/-- Positive semidefinite diagonal operator `diag(2, 1, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def ex48K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := diagTwoFinThree 2 1

/-- Four-element Parseval `ex48K`-frame `{[1, 0, 0], [1, 0, 0], [√2, 0, 0], [0, 1, 0]}`. -/
def ex48Frame : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
  | 3 => WithLp.toLp 2 ![0, 1, 0]

/-- Six-parameter affine family of all `ex48K`-duals of `ex48Frame`. -/
def ex48DualFamily (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1 / 2 + α₁, α₂, α₃]
  | 1 => WithLp.toLp 2 ![1 / 2 + β₁, β₂, β₃]
  | 2 => WithLp.toLp 2 ![(1 - α₁ - β₁) / Real.sqrt 2,
      -(α₂ + β₂) / Real.sqrt 2, -(α₃ + β₃) / Real.sqrt 2]
  | 3 => WithLp.toLp 2 ![0, 1, 0]

/-- Non-canonical optimal `ex48K`-dual of `ex48Frame` at parameters `α₁ = β₁ = 1 / 20`. -/
def ex48AltDual : Fin 4 → EuclideanSpace ℝ (Fin 3) := ex48DualFamily (1 / 20) 0 0 (1 / 20) 0 0

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma ex48K_nonneg : 0 ≤ ex48K := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨isSymmetric_diagTwoFinThree 2 1, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  obtain ⟨hx0, hx1, hx2⟩ := diagTwoFinThree_coords 2 1 x
  change 0 ≤ x 0 * ex48K x 0 + x 1 * ex48K x 1 + x 2 * ex48K x 2
  rw [show ex48K = diagTwoFinThree 2 1 from rfl, hx0, hx1, hx2]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `ex48Frame` is a Parseval `ex48K`-frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isParseval_ex48Frame : KFrame.IsParseval ℝ ex48K ex48Frame := by
  have hadj : ex48K.adjoint = ex48K :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_diagTwoFinThree 2 1)).adjoint_eq
  intro x; rw [hadj, norm_sq_finThree, Fin.sum_univ_four]
  obtain ⟨hx0, hx1, hx2⟩ := diagTwoFinThree_coords 2 1 x
  have hi : ⟪ex48Frame 0, x⟫_ℝ = x 0 ∧ ⟪ex48Frame 1, x⟫_ℝ = x 0 ∧
      ⟪ex48Frame 2, x⟫_ℝ = Real.sqrt 2 * x 0 ∧ ⟪ex48Frame 3, x⟫_ℝ = x 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ex48Frame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        mul_comm]
  change _ = (diagTwoFinThree 2 1 x 0) ^ 2 + (diagTwoFinThree 2 1 x 1) ^ 2 +
    (diagTwoFinThree 2 1 x 2) ^ 2
  rw [hx0, hx1, hx2, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Formula for the canonical `ex48K`-dual of `ex48Frame`. -/
theorem canonicalKDual_ex48Frame :
    canonicalKDual ℝ ex48K ex48Frame = ex48DualFamily 0 0 0 0 0 0 := by
  let hcl := Submodule.isClosed_of_finiteDimensional ex48K.range
  have hmp : ex48K.moorePenrose hcl = diagTwoFinThree (1 / 2) 1 := by
    symm
    refine (ex48K.eq_moorePenrose_iff_isMoorePenroseInverse hcl _).mp ?_
    change (diagTwoFinThree 2 1).toLinearMap.IsMoorePenroseInverse _
    have h1 := diagTwoFinThree_comp 2 1 (1 / 2) 1
    have h2 := diagTwoFinThree_comp (1 / 2) 1 2 1
    norm_num at h1 h2
    exact ⟨by rw [← LinearMap.comp_assoc, h1, diagTwoFinThree_comp]; norm_num,
      by rw [← LinearMap.comp_assoc, h2, diagTwoFinThree_comp]; norm_num,
      by rw [h1]; exact isSymmetric_diagTwoFinThree 1 1,
      by rw [h2]; exact isSymmetric_diagTwoFinThree 1 1⟩
  funext i; rw [canonicalKDual_apply, hmp]; ext j
  fin_cases i <;> fin_cases j <;> simp [diagTwoFinThree, ex48Frame, ex48DualFamily]
  field_simp; exact Real.sq_sqrt (by norm_num)

/-- Characterization of all `ex48K`-duals of `ex48Frame`. -/
theorem isDual_ex48Frame_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    KFrame.IsDual ℝ ex48K ex48Frame G ↔
      ∃ α₁ α₂ α₃ β₁ β₂ β₃ : ℝ, G = ex48DualFamily α₁ α₂ α₃ β₁ β₂ β₃ := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨fun hG ↦ ⟨G 0 0 - 1 / 2, G 0 1, G 0 2, G 1 0 - 1 / 2, G 1 1, G 1 2, ?_⟩, ?_⟩
  · have heq : ∀ k : Fin 3,
        (G 0 k + G 1 k + Real.sqrt 2 * G 2 k = if k = 0 then 2 else 0) ∧
          G 3 k = if k = 1 then 1 else 0 := fun k ↦ by
      let ek : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
      have hk := hG ek
      have hin : ∀ i : Fin 4, ⟪G i, ek⟫_ℝ = G i k := fun i ↦ by
        simp [ek, EuclideanSpace.inner_single_right]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hk
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hk
      rw [Fin.sum_univ_four] at h0 h1
      simp only [hin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ex48Frame, ex48K,
        diagTwoFinThree, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ek] at h0 h1
      fin_cases k <;> simp at h0 h1 ⊢ <;> constructor <;> linarith
    funext i; ext k
    fin_cases i
    · fin_cases k <;> simp [ex48DualFamily]
    · fin_cases k <;> simp [ex48DualFamily]
    · fin_cases k
      · have h0 := (heq 0).1
        rw [ite_eq_left rfl] at h0
        change G 2 0 = (1 - (G 0 0 - 1 / 2) - (G 1 0 - 1 / 2)) / Real.sqrt 2
        rw [eq_div_iff hs2]; linarith
      · have h0 := (heq 1).1
        rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0)] at h0
        change G 2 1 = -(G 0 1 + G 1 1) / Real.sqrt 2
        rw [eq_div_iff hs2]; linarith
      · have h0 := (heq 2).1
        rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0)] at h0
        change G 2 2 = -(G 0 2 + G 1 2) / Real.sqrt 2
        rw [eq_div_iff hs2]; linarith
    · fin_cases k
      · simpa [ex48DualFamily] using (heq 0).2
      · simpa [ex48DualFamily] using (heq 1).2
      · simpa [ex48DualFamily] using (heq 2).2
  · rintro ⟨α₁, α₂, α₃, β₁, β₂, β₃, rfl⟩ x
    have hs : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2
    ext j; rw [Fin.sum_univ_four]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      ex48DualFamily, ex48Frame, ex48K, diagTwoFinThree, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    fin_cases j <;> simp [div_eq_mul_inv]
    linear_combination (1 - α₁ - β₁) * x 0 * hs - (α₂ + β₂) * x 1 * hs - (α₃ + β₃) * x 2 * hs

private lemma ex48DualFamily_inner (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ) :
    ⟪ex48DualFamily α₁ α₂ α₃ β₁ β₂ β₃ 0, ex48Frame 0⟫_ℝ = 1 / 2 + α₁ ∧
    ⟪ex48DualFamily α₁ α₂ α₃ β₁ β₂ β₃ 1, ex48Frame 1⟫_ℝ = 1 / 2 + β₁ ∧
    ⟪ex48DualFamily α₁ α₂ α₃ β₁ β₂ β₃ 2, ex48Frame 2⟫_ℝ = 1 - α₁ - β₁ ∧
    ⟪ex48DualFamily α₁ α₂ α₃ β₁ β₂ β₃ 3, ex48Frame 3⟫_ℝ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [EuclideanSpace.inner_eq_star_dotProduct]
  · simp [ex48DualFamily, ex48Frame, dotProduct, Fin.sum_univ_three]
  · simp [ex48DualFamily, ex48Frame, dotProduct, Fin.sum_univ_three]
  · rw [star_trivial, dotProduct, Fin.sum_univ_three]
    change Real.sqrt 2 * ((1 - α₁ - β₁) / Real.sqrt 2) +
        0 * (-(α₂ + β₂) / Real.sqrt 2) + 0 * (-(α₃ + β₃) / Real.sqrt 2) = 1 - α₁ - β₁
    rw [zero_mul, zero_mul, add_zero, add_zero]
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  · simp [ex48DualFamily, ex48Frame, dotProduct, Fin.sum_univ_three]

private lemma inner_ex48Dual_three {G : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hG : KFrame.IsDual ℝ ex48K ex48Frame G) : ⟪G 3, ex48Frame 3⟫_ℝ = 1 := by
  obtain ⟨α₁, α₂, α₃, β₁, β₂, β₃, rfl⟩ := isDual_ex48Frame_iff.mp hG
  exact (ex48DualFamily_inner α₁ α₂ α₃ β₁ β₂ β₃).2.2.2

private lemma opNorm_prod_ex48DualFamily_zero (α₁ β₁ : ℝ) :
    ‖ex48Frame 0‖ * ‖ex48DualFamily α₁ 0 0 β₁ 0 0 0‖ = |1 / 2 + α₁| ∧
    ‖ex48Frame 1‖ * ‖ex48DualFamily α₁ 0 0 β₁ 0 0 1‖ = |1 / 2 + β₁| ∧
    ‖ex48Frame 2‖ * ‖ex48DualFamily α₁ 0 0 β₁ 0 0 2‖ = |1 - α₁ - β₁| ∧
    ‖ex48Frame 3‖ * ‖ex48DualFamily α₁ 0 0 β₁ 0 0 3‖ = 1 := by
  have hnorm : ∀ a b c : ℝ, ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_finThree]; simp
  simp only [ex48Frame, ex48DualFamily, hnorm]
  refine ⟨by norm_num [Real.sqrt_sq_eq_abs], by norm_num [Real.sqrt_sq_eq_abs], ?_, by norm_num⟩
  have h : ((1 - α₁ - β₁) / Real.sqrt 2) ^ 2 + (-((0 : ℝ) + 0) / Real.sqrt 2) ^ 2 +
      (-((0 : ℝ) + 0) / Real.sqrt 2) ^ 2 = ((1 - α₁ - β₁) / Real.sqrt 2) ^ 2 := by ring
  rw [show (Real.sqrt 2) ^ 2 + (0 : ℝ) ^ 2 + 0 ^ 2 = 2 by norm_num, h, Real.sqrt_sq_eq_abs,
    abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
    mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The `1`-erasure operator-norm error of `ex48Frame` with its canonical `ex48K`-dual
equals `1`. -/
theorem opNormErrorOne_ex48_canonical :
    opNormErrorOne ℝ ex48Frame (canonicalKDual ℝ ex48K ex48Frame) = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := opNorm_prod_ex48DualFamily_zero 0 0
  rw [canonicalKDual_ex48Frame]
  refine le_antisymm (opNormErrorOne_le_iff.mpr fun i ↦ ?_) (h3 ▸ le_opNormErrorOne ℝ ex48Frame _ 3)
  fin_cases i <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;> norm_num

/-- The canonical `ex48K`-dual is `1`-erasure operator-norm optimal for `ex48Frame`. -/
theorem isOpNormOptimalDualOne_ex48_canonical :
    IsOpNormOptimalDualOne ℝ ex48K ex48Frame (canonicalKDual ℝ ex48K ex48Frame) := by
  rw [isOpNormOptimalDualOne_iff_le]
  refine ⟨isDual_canonicalKDual isParseval_ex48Frame, fun G hG ↦ ?_⟩
  rw [opNormErrorOne_ex48_canonical]
  calc (1 : ℝ) = ‖⟪G 3, ex48Frame 3⟫_ℝ‖ := by rw [inner_ex48Dual_three hG, norm_one]
    _ ≤ ‖G 3‖ * ‖ex48Frame 3‖ := norm_inner_le_norm _ _
    _ = ‖ex48Frame 3‖ * ‖G 3‖ := mul_comm _ _
    _ ≤ opNormErrorOne ℝ ex48Frame G := le_opNormErrorOne ℝ ex48Frame G 3

/-- `ex48AltDual` is distinct from the canonical `ex48K`-dual and is also `1`-erasure
operator-norm optimal for `ex48Frame`. -/
theorem ex48AltDual_ne_canonical_and_isOpNormOptimalDualOne :
    ex48AltDual ≠ canonicalKDual ℝ ex48K ex48Frame ∧
      IsOpNormOptimalDualOne ℝ ex48K ex48Frame ex48AltDual := by
  have hdual : KFrame.IsDual ℝ ex48K ex48Frame ex48AltDual :=
    isDual_ex48Frame_iff.mpr ⟨1 / 20, 0, 0, 1 / 20, 0, 0, rfl⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [canonicalKDual_ex48Frame] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (congrFun heq 0)
    simp [ex48AltDual, ex48DualFamily] at h0
  · obtain ⟨h0, h1, h2, h3⟩ := opNorm_prod_ex48DualFamily_zero (1 / 20) (1 / 20)
    have hop : opNormErrorOne ℝ ex48Frame ex48AltDual ≤ 1 := by
      rw [show ex48AltDual = ex48DualFamily (1 / 20) 0 0 (1 / 20) 0 0 from rfl,
        opNormErrorOne_le_iff]; intro i
      fin_cases i <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;> norm_num
    rw [isOpNormOptimalDualOne_iff_le]
    refine ⟨hdual, fun G hG ↦ hop.trans ?_⟩
    rw [← opNormErrorOne_ex48_canonical]
    exact (isOpNormOptimalDualOne_iff_le.mp isOpNormOptimalDualOne_ex48_canonical).2 G hG

/-- The `1`-erasure spectral error of `ex48Frame` with its canonical `ex48K`-dual equals `1`. -/
theorem spectralError_one_ex48_canonical :
    spectralError ℝ 1 ex48Frame (canonicalKDual ℝ ex48K ex48Frame) = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := ex48DualFamily_inner 0 0 0 0 0 0
  rw [canonicalKDual_ex48Frame]
  refine le_antisymm (spectralError_one_le_iff.mpr fun i ↦ ?_) ?_
  · fin_cases i <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;> norm_num
  · calc (1 : ℝ) = ‖⟪ex48DualFamily 0 0 0 0 0 0 3, ex48Frame 3⟫_ℝ‖ := by rw [h3, norm_one]
      _ ≤ spectralError ℝ 1 ex48Frame (ex48DualFamily 0 0 0 0 0 0) :=
          le_spectralError_one ex48Frame _ 3

/-- The canonical `ex48K`-dual is `1`-erasure spectrally optimal for `ex48Frame`. -/
theorem spectrallyOptimalDual_one_ex48_canonical :
    SpectrallyOptimalDual ℝ ex48K ex48Frame 1 (canonicalKDual ℝ ex48K ex48Frame) := by
  rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
  refine ⟨isDual_canonicalKDual isParseval_ex48Frame, fun G hG ↦ ?_⟩
  rw [spectrallyOptimalDual_zero_iff] at hG; rw [spectralError_one_ex48_canonical]
  calc (1 : ℝ) = ‖⟪G 3, ex48Frame 3⟫_ℝ‖ := by rw [inner_ex48Dual_three hG, norm_one]
    _ ≤ spectralError ℝ 1 ex48Frame G := le_spectralError_one ex48Frame G 3

/-- `ex48AltDual` is also `1`-erasure spectrally optimal for `ex48Frame`. -/
theorem spectrallyOptimalDual_one_ex48AltDual :
    SpectrallyOptimalDual ℝ ex48K ex48Frame 1 ex48AltDual := by
  have hdual : KFrame.IsDual ℝ ex48K ex48Frame ex48AltDual :=
    isDual_ex48Frame_iff.mpr ⟨1 / 20, 0, 0, 1 / 20, 0, 0, rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := ex48DualFamily_inner (1 / 20) 0 0 (1 / 20) 0 0
  have hle : spectralError ℝ 1 ex48Frame ex48AltDual ≤ 1 := by
    rw [show ex48AltDual = ex48DualFamily (1 / 20) 0 0 (1 / 20) 0 0 from rfl,
      spectralError_one_le_iff]; intro i
    fin_cases i <;> dsimp <;> [rw [h0]; rw [h1]; rw [h2]; rw [h3]] <;> norm_num
  rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
  refine ⟨hdual, fun G hG ↦ hle.trans ?_⟩
  rw [← spectralError_one_ex48_canonical]
  exact (spectrallyOptimalDual_succ_iff_le.mp spectrallyOptimalDual_one_ex48_canonical).2 G hG

/-- Normalized trace identity `tr(ex48K) / 4 = 3 / 4`. -/
theorem trace_ex48K_div_four :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ex48K.toLinearMap / 4 = 3 / 4 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ex48K.toLinearMap = 3 := by
    rw [LinearMap.trace_eq_sum_inner ex48K.toLinearMap b, Fin.sum_univ_three]
    simp [b, ex48K, diagTwoFinThree, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]; norm_num
  rw [htr]

/-- `ex48Frame` admits no `1`-erasure operator-norm or spectrally optimal `ex48K`-dual pair. -/
theorem not_exists_optimalPair_ex48Frame :
    ¬ ∃ G : Fin 4 → EuclideanSpace ℝ (Fin 3),
        IsOpNormOptimalPairOne ℝ ex48K ex48Frame G ∨
          SpectrallyOptimalPair ℝ (Fin 4) ex48K 1 ex48Frame G := by
  have hcard : finrank ℝ ex48K.range ≤ Fintype.card (Fin 4) :=
    (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin]; decide)
  obtain ⟨F₀, hpair₀, _, _, hnorm₀⟩ :=
    KFrame.exists_uniform_isDualPair_self (ι := Fin 4) ex48K_nonneg hcard
  have htr : RCLike.re (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ex48K.toLinearMap) /
      (Fintype.card (Fin 4) : ℝ) = 3 / 4 := by
    simpa [Fintype.card_fin] using trace_ex48K_div_four
  have hop₀ : opNormErrorOne ℝ F₀ F₀ ≤ 3 / 4 :=
    opNormErrorOne_le_iff.mpr fun i ↦ by rw [← sq, hnorm₀ i, htr]
  have hsp₀ : spectralError ℝ 1 F₀ F₀ ≤ 3 / 4 :=
    spectralError_one_le_iff.mpr fun i ↦ by
      rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), hnorm₀ i, htr]
  rintro ⟨G, hopt | hopt⟩
  · have h1 := (isOpNormOptimalDualOne_iff_le.mp isOpNormOptimalDualOne_ex48_canonical).2 G
      (isOpNormOptimalPairOne_iff.mp hopt).1.1
    have h2 := (isOpNormOptimalPairOne_iff_le.mp hopt).2 F₀ F₀ hpair₀
    rw [opNormErrorOne_ex48_canonical] at h1; linarith
  · have hdualG := (spectrallyOptimalPair_zero_iff.mp (spectrallyOptimalPair_succ_iff.mp hopt).1).1
    have h1 := (spectrallyOptimalDual_succ_iff_le.mp spectrallyOptimalDual_one_ex48_canonical).2 G
      (spectrallyOptimalDual_zero_iff.mpr hdualG)
    have h2 := (spectrallyOptimalPair_succ_iff_le.mp hopt).2 F₀ F₀
      (spectrallyOptimalPair_zero_iff.mpr hpair₀)
    rw [spectralError_one_ex48_canonical] at h1; linarith

end Example48

/-! ### Linearly Connected `K`-Frames and Single-Erasure Spectral Uniformization -/

section TraceAvgIndicesDef

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- Finset of indices `i` where `⟪G i, F i⟫_𝕜` equals
`LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)`. -/
def traceAvgIndices (K : E →L[𝕜] E) (F G : ι → E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦
    ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)

@[simp, grind =]
theorem mem_traceAvgIndices_iff {K : E →L[𝕜] E} {F G : ι → E} {i : ι} :
    i ∈ traceAvgIndices 𝕜 K F G ↔
      ⟪G i, F i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜) := by
  simp [traceAvgIndices]

end TraceAvgIndicesDef

section LinearlyConnectedUniformization

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι]

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
/-- Uniformization step along a linearly connected pair `(i₁, i₂)` outside `traceAvgIndices`:
produces a `K`-dual `G'` preserving existing trace-average indices and bringing `i₂` into
`traceAvgIndices`. -/
theorem exists_isDual_card_eq_trace_div_card_gt {K : E →L[𝕜] E} {F G : ι → E}
    (hG : KFrame.IsDual 𝕜 K F G) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (hi₁ : i₁ ∉ traceAvgIndices 𝕜 K F G) (hi₂ : i₂ ∉ traceAvgIndices 𝕜 K F G)
    (hconn : FiniteFrame.IsLinearlyConnectedPair 𝕜 F i₁ i₂) :
    ∃ G' : ι → E, KFrame.IsDual 𝕜 K F G' ∧
      traceAvgIndices 𝕜 K F G ⊆ traceAvgIndices 𝕜 K F G' ∧
      i₂ ∈ traceAvgIndices 𝕜 K F G' ∧
      (traceAvgIndices 𝕜 K F G).card < (traceAvgIndices 𝕜 K F G').card := by
  obtain ⟨S, c, coeff, hi₁S, hi₂S, hc, _, hli, hFi₁⟩ := hconn
  have hnot_span : F i₂ ∉ Submodule.span 𝕜 (F '' (S : Set ι)) := fun hmem ↦ by
    have hrange : F '' (S : Set ι) = Set.range (fun r : ↥S ↦ F r.1) := by ext; simp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp (hrange ▸ hmem)
    let g : ↥(insert i₂ S) → 𝕜 := fun r ↦ if hr : r.1 ∈ S then a ⟨r.1, hr⟩ else -1
    have hg0 : ∑ r : ↥(insert i₂ S), g r • F r.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (insert i₂ S)
        (fun l ↦ (if hl : l ∈ S then a ⟨l, hl⟩ else -1) • F l), Finset.sum_insert hi₂S,
        dite_eq_right hi₂S, neg_one_smul]
      have hS : ∑ l ∈ S, (if hl : l ∈ S then a ⟨l, hl⟩ else -1) • F l = ∑ r : ↥S, a r • F r.1 := by
        rw [← Finset.sum_attach S (fun l ↦ (if hl : l ∈ S then a ⟨l, hl⟩ else -1) • F l),
          Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [dite_eq_left r.2]
      rw [hS, ha, neg_add_cancel]
    have hi₂0 := Fintype.linearIndependent_iff.mp hli g hg0 ⟨i₂, Finset.mem_insert_self i₂ S⟩
    simp [g, hi₂S] at hi₂0
  let τ : 𝕜 := LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)
  obtain ⟨v, hv0, hvi₂⟩ :=
    FiniteFrame.exists_inner_eq_zero_and_inner_eq hnot_span (c⁻¹ * (τ - ⟪G i₂, F i₂⟫_𝕜))
  let U : ι → E := fun i ↦ if i = i₁ then -v else if i = i₂ then star c • v
    else if i ∈ S then star (coeff i) • v else 0
  let G' : ι → E := fun i ↦ G i + U i
  have hG'dual : KFrame.IsDual 𝕜 K F G' := by
    rw [KFrame.isDual_iff_sub_inner_smul_eq_zero hG]; intro x; simp_rw [G', add_sub_cancel_left]
    let T : Finset ι := insert i₁ (insert i₂ S)
    have hsupp : ∑ i : ι, ⟪U i, x⟫_𝕜 • F i = ∑ i ∈ T, ⟪U i, x⟫_𝕜 • F i :=
      (Finset.sum_subset (Finset.subset_univ T) fun i _ hiT ↦ by
        simp only [T, Finset.mem_insert, not_or] at hiT
        simp [U, hiT.1, hiT.2.1, hiT.2.2]).symm
    rw [hsupp, Finset.sum_insert (by simp [hne, hi₁S]), Finset.sum_insert hi₂S]
    have hUS : ∑ l ∈ S, ⟪U l, x⟫_𝕜 • F l = ⟪v, x⟫_𝕜 • ∑ l ∈ S, coeff l • F l := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl₁ : l ≠ i₁ := fun h ↦ hi₁S (h ▸ hl)
      have hl₂ : l ≠ i₂ := fun h ↦ hi₂S (h ▸ hl)
      simp only [U, hl₁, hl₂, hl, ↓reduceIte, inner_smul_left, starRingEnd_apply, star_star,
        mul_smul]
      exact smul_comm _ _ _
    simp only [U, ↓reduceIte, hne.symm, inner_neg_left, neg_smul, inner_smul_left,
      starRingEnd_apply, star_star]
    rw [mul_comm c ⟪v, x⟫_𝕜, mul_smul, hUS, ← smul_add, ← hFi₁, neg_add_cancel]
  have hi₂_mem : i₂ ∈ traceAvgIndices 𝕜 K F G' := by
    rw [mem_traceAvgIndices_iff]
    simp [G', U, hne.symm, inner_add_left, inner_smul_left, hvi₂, mul_inv_cancel_left₀ hc, τ]
  have hsub : traceAvgIndices 𝕜 K F G ⊆ traceAvgIndices 𝕜 K F G' := fun i hi ↦ by
    have hne₁ : i ≠ i₁ := fun h ↦ hi₁ (h ▸ hi)
    have hne₂ : i ≠ i₂ := fun h ↦ hi₂ (h ▸ hi)
    rw [mem_traceAvgIndices_iff] at hi ⊢
    by_cases hiS : i ∈ S <;>
      simp [G', U, hne₁, hne₂, hiS, inner_add_left, inner_smul_left, hi, hv0]
  exact ⟨G', hG'dual, hsub, hi₂_mem,
    Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hi₂ (heq ▸ hi₂_mem)⟩)⟩

omit [CompleteSpace E] in
/-- Uniformization step along a linearly connected pair `(i₁, i₂)` for positive semidefinite `K`,
increasing the cardinality of indices where `⟪F i, G i⟫_𝕜 = tr(K) / N`. -/
theorem exists_isDual_card_inner_flip_gt_of_nonneg {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F G : ι → E} (hG : KFrame.IsDual 𝕜 K F G) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (hi₁ : ⟪F i₁, G i₁⟫_𝕜 ≠ LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜))
    (hi₂ : ⟪F i₂, G i₂⟫_𝕜 ≠ LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜))
    (hconn : FiniteFrame.IsLinearlyConnectedPair 𝕜 F i₁ i₂) :
    ∃ G' : ι → E, KFrame.IsDual 𝕜 K F G' ∧
      Set.ncard {i : ι | ⟪F i, G i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)} <
        Set.ncard
          {i : ι | ⟪F i, G' i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)} := by
  have htr_real := (trace_eq_ofReal_re_and_nonneg hK).1
  have hflip : ∀ (H : ι → E) (i : ι),
      (⟪F i, H i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)) ↔
        i ∈ traceAvgIndices 𝕜 K F H := fun H i ↦ by
    rw [mem_traceAvgIndices_iff]
    have hconj : star (LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)) =
        LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜) := by
      rw [htr_real, star_div₀]
      simp only [RCLike.star_def, RCLike.conj_ofReal, map_natCast]
    exact ⟨fun h ↦ by rw [← inner_conj_symm, h]; exact hconj,
      fun h ↦ by rw [← inner_conj_symm, h]; exact hconj⟩
  obtain ⟨G', hG', _, _, hlt⟩ := exists_isDual_card_eq_trace_div_card_gt hG hne
    (fun h ↦ hi₁ ((hflip G i₁).mpr h)) (fun h ↦ hi₂ ((hflip G i₂).mpr h)) hconn
  refine ⟨G', hG', ?_⟩
  have heqG : {i : ι | ⟪F i, G i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)} =
      (traceAvgIndices 𝕜 K F G : Set ι) := by ext i; simp [hflip G i]
  have heqG' : {i : ι | ⟪F i, G' i⟫_𝕜 = LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)} =
      (traceAvgIndices 𝕜 K F G' : Set ι) := by ext i; simp [hflip G' i]
  rw [heqG, heqG', Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hlt

private lemma exists_isOneUniformDual_of_isLinearlyConnected [Nonempty ι] {K : E →L[𝕜] E}
    {F : ι → E} (hF : KFrame.IsFrame 𝕜 K F) (hconn : FiniteFrame.IsLinearlyConnected 𝕜 F) :
    ∃ G : ι → E, IsOneUniformDual 𝕜 K F G := by
  obtain ⟨G₀, hG₀⟩ := hF.exists_isDual
  suffices ∀ k : ℕ, ∀ G : ι → E, KFrame.IsDual 𝕜 K F G →
      Fintype.card ι - (traceAvgIndices 𝕜 K F G).card = k →
      ∃ G' : ι → E, IsOneUniformDual 𝕜 K F G' from this _ G₀ hG₀ rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG hk
    let Sc : Finset ι := Finset.univ \ traceAvgIndices 𝕜 K F G
    have hSc_card : Sc.card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hk]
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨G, isOneUniformDual_iff.mpr ⟨hG,
        LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜), fun i ↦ ?_⟩⟩
      by_contra hni
      have hmem : i ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
        fun hi ↦ hni (mem_traceAvgIndices_iff.mp hi)⟩
      exact absurd (Finset.card_eq_zero.mp hSc_card ▸ hmem) (Finset.notMem_empty i)
    · rcases eq_or_ne k 1 with rfl | hk1
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hSc_card
        let τ : 𝕜 := LinearMap.trace 𝕜 E K.toLinearMap / (Fintype.card ι : 𝕜)
        have hN : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hsum_τ : ∑ _i : ι, τ = LinearMap.trace 𝕜 E K.toLinearMap := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
        have hsum_G := hG.sum_inner_eq_trace
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum_τ hsum_G
        have herase : ∑ i ∈ Finset.univ.erase j, ⟪G i, F i⟫_𝕜 =
            ∑ _i ∈ Finset.univ.erase j, τ := Finset.sum_congr rfl fun i hi ↦ by
          have hne_ij : i ≠ j := Finset.ne_of_mem_erase hi
          have hnotSc : i ∉ Sc := fun hm ↦ hne_ij (Finset.mem_singleton.mp (hj ▸ hm))
          exact mem_traceAvgIndices_iff.mp (by
            by_contra hni; exact hnotSc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩))
        rw [herase] at hsum_G
        have hjSc : j ∈ Sc := hj ▸ Finset.mem_singleton_self j
        exact False.elim ((Finset.mem_sdiff.mp hjSc).2
          (mem_traceAvgIndices_iff.mpr (add_right_cancel (hsum_G.trans hsum_τ.symm))))
      · obtain ⟨i₁, hi₁Sc, i₂, hi₂Sc, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Sc.card)
        obtain ⟨G₁, hG₁, _, _, hlt⟩ := exists_isDual_card_eq_trace_div_card_gt hG hne
          (Finset.mem_sdiff.mp hi₁Sc).2 (Finset.mem_sdiff.mp hi₂Sc).2 (hconn i₁ i₂)
        have hle_univ := (traceAvgIndices 𝕜 K F G₁).card_le_univ
        exact ih _ (by omega) G₁ hG₁ rfl

/-- For `0 ≤ K` and any linearly connected `K`-frame `F` on a nonempty finite index set,
`minDualSpectralError 𝕜 K F 1` equals `re (tr K) / N` and is attained by a `1`-uniform `K`-dual. -/
theorem exists_spectrallyOptimalDual_one_of_isLinearlyConnected [Nonempty ι] {K : E →L[𝕜] E}
    (hK : 0 ≤ K) {F : ι → E} (hF : KFrame.IsFrame 𝕜 K F)
    (hconn : FiniteFrame.IsLinearlyConnected 𝕜 F) :
    minDualSpectralError 𝕜 K F 1 =
        RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) ∧
      ∃ G : ι → E, SpectrallyOptimalDual 𝕜 K F 1 G ∧ IsOneUniformDual 𝕜 K F G := by
  obtain ⟨G, hG_unif⟩ := exists_isOneUniformDual_of_isLinearlyConnected hF hconn
  obtain ⟨htr_eq, htr_nonneg⟩ := trace_eq_ofReal_re_and_nonneg hK
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  have hc_nonneg : 0 ≤ c := div_nonneg htr_nonneg (Nat.cast_nonneg _)
  have hspG : spectralError 𝕜 1 F G = c := by
    rw [spectralError_one_eq_sup']
    have hconst : ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ = c := fun i ↦ by
      rw [hG_unif.inner_eq_trace_div_card i, htr_eq]
      rw [show ((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) : 𝕜) / (Fintype.card ι : 𝕜)) =
        (c : 𝕜) by simp [c], RCLike.norm_ofReal, abs_of_nonneg hc_nonneg]
    simp_rw [hconst, Finset.sup'_const]
  have hoptG : SpectrallyOptimalDual 𝕜 K F 1 G := by
    rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
    exact ⟨(isOneUniformDual_iff.mp hG_unif).1, fun G' hG' ↦ hspG ▸
      re_trace_div_card_le_spectralError_one (spectrallyOptimalDual_zero_iff.mp hG')⟩
  exact ⟨(spectrallyOptimalDual_succ_iff.mp hoptG).2.symm.trans hspG, G, hoptG, hG_unif⟩

/-- Parseval `K`-frame specialization: for `0 ≤ K` and any linearly connected Parseval
`K`-frame `F`, `minDualSpectralError 𝕜 K F 1` equals `re (tr K) / N` and is attained by a
`1`-uniform `K`-dual. -/
theorem exists_spectrallyOptimalDual_one_of_isParseval_isLinearlyConnected [Nonempty ι]
    {K : E →L[𝕜] E} (hK : 0 ≤ K) {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hconn : FiniteFrame.IsLinearlyConnected 𝕜 F) :
    minDualSpectralError 𝕜 K F 1 =
        RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) ∧
      ∃ G : ι → E, SpectrallyOptimalDual 𝕜 K F 1 G ∧ IsOneUniformDual 𝕜 K F G :=
  exists_spectrallyOptimalDual_one_of_isLinearlyConnected hK hF.isFrame hconn

end LinearlyConnectedUniformization

/-! ### `K`-Redundancy Distribution Over Linearly Connected Decompositions -/

section RestrictSubspace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Restriction of `K : E →L[𝕜] E` to a `K`-invariant submodule `W`. -/
def restrictSubspaceCLM (K : E →L[𝕜] E) (W : Submodule 𝕜 E) (hW : ∀ x ∈ W, K x ∈ W) :
    W →L[𝕜] W :=
  (K ∘L W.subtypeL).codRestrict W fun x ↦ hW x.1 x.2

theorem restrictSubspaceCLM_def (K : E →L[𝕜] E) (W : Submodule 𝕜 E) (hW : ∀ x ∈ W, K x ∈ W) :
    restrictSubspaceCLM K W hW = (K ∘L W.subtypeL).codRestrict W fun x ↦ hW x.1 x.2 := by rfl

@[simp, grind =]
theorem coe_restrictSubspaceCLM_apply (K : E →L[𝕜] E) (W : Submodule 𝕜 E)
    (hW : ∀ x ∈ W, K x ∈ W) (x : W) :
    (restrictSubspaceCLM K W hW x : E) = K x.1 := by rfl

/-- Restricting a positive operator `0 ≤ K` to a `K`-invariant submodule preserves positivity. -/
theorem restrictSubspaceCLM_nonneg {K : E →L[𝕜] E}
    (hK : 0 ≤ K) (W : Submodule 𝕜 E) (hW : ∀ x ∈ W, K x ∈ W) :
    0 ≤ restrictSubspaceCLM K W hW := by
  have hpos : K.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(K : E →ₗ[𝕜] E) x.1, y.1⟫_𝕜 = ⟪x.1, (K : E →ₗ[𝕜] E) y.1⟫_𝕜
    exact hpos.isSymmetric x.1 y.1
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]; exact hpos.2 x.1

end RestrictSubspace

section RedundancyDistribution

variable {𝕜 κ E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

variable (𝕜) in
/-- `K`-redundancy distribution `re (tr (K|_{W_j})) / |Λ_j|` over a `K`-invariant linearly
connected decomposition `D`. -/
def redundancyDist (K : E →L[𝕜] E) {F : ι → E} (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) (j : κ) : ℝ :=
  RCLike.re (LinearMap.trace 𝕜 (D.subspace j)
    (restrictSubspaceCLM K (D.subspace j) (hinv j)).toLinearMap) / ((D.part j).card : ℝ)

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
variable (𝕜) in
theorem redundancyDist_def (K : E →L[𝕜] E) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) (j : κ) :
    redundancyDist 𝕜 K D hinv j =
      RCLike.re (LinearMap.trace 𝕜 (D.subspace j)
        (restrictSubspaceCLM K (D.subspace j) (hinv j)).toLinearMap) / ((D.part j).card : ℝ) := by
  rfl

omit [CompleteSpace E] [FiniteDimensional 𝕜 E] in
@[simp, grind =]
theorem redundancyDist_apply (K : E →L[𝕜] E) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) (j : κ) :
    redundancyDist 𝕜 K D hinv j =
      RCLike.re (LinearMap.trace 𝕜 (D.subspace j)
        (restrictSubspaceCLM K (D.subspace j) (hinv j)).toLinearMap) / ((D.part j).card : ℝ) := by
  rfl

omit [FiniteDimensional 𝕜 E] in
/-- Any family admitting a `LinearlyConnectedDecomp` of `E` spans `E`, hence is a `K`-frame. -/
theorem isFrame_of_linearlyConnectedDecomp (K : E →L[𝕜] E) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F) :
    KFrame.IsFrame 𝕜 K F := by
  rw [KFrame.isFrame_iff_range_le_span]
  refine le_top.trans ?_
  rw [← D.isInternal.submodule_iSup_eq_top, iSup_le_iff]
  exact fun j ↦ Submodule.span_mono (Set.image_subset_range F _)

omit [CompleteSpace E] in
/-- On each component `D.part j`, the restricted family of `F` is linearly connected and forms a
frame for the restricted operator `restrictSubspaceCLM K (D.subspace j) (hinv j)`. -/
theorem isFrame_restrictSubspaceCLM_part (K : E →L[𝕜] E) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) (j : κ) :
    FiniteFrame.IsLinearlyConnected 𝕜
        (fun i : ↥(D.part j) ↦ (⟨F i.1, D.mem_subspace_of_mem_part i.2⟩ : D.subspace j)) ∧
      KFrame.IsFrame 𝕜 (restrictSubspaceCLM K (D.subspace j) (hinv j))
        (fun i : ↥(D.part j) ↦ (⟨F i.1, D.mem_subspace_of_mem_part i.2⟩ : D.subspace j)) := by
  let Fj : ↥(D.part j) → D.subspace j := fun i ↦ ⟨F i.1, D.mem_subspace_of_mem_part i.2⟩
  refine ⟨(FiniteFrame.isLinearlyConnected_map_injective_iff
    (D.subspace j).injective_subtype).mp (D.isLinearlyConnected_part j), ?_⟩
  rw [KFrame.isFrame_iff_range_le_span]
  refine le_top.trans fun y _ ↦ ?_
  have hmem : ∀ x ∈ D.subspace j, ∃ z ∈ Submodule.span 𝕜 (Set.range Fj), (z : E) = x := by
    intro x hx; rw [D.subspace_def] at hx
    refine Submodule.span_induction
      (fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := hw
        exact ⟨Fj ⟨i, hi⟩, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩, rfl⟩)
      ⟨0, Submodule.zero_mem _, rfl⟩
      (fun _ _ _ _ ⟨z₁, hz₁, he₁⟩ ⟨z₂, hz₂, he₂⟩ ↦
        ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by simp [he₁, he₂]⟩)
      (fun c _ _ ⟨z, hz, he⟩ ↦ ⟨c • z, Submodule.smul_mem _ c hz, by simp [he]⟩) hx
  obtain ⟨z, hz, hze⟩ := hmem y.1 y.2
  exact Subtype.ext hze ▸ hz

omit [CompleteSpace E] in
/-- Componentwise uniform dual existence: on each `D.subspace j`, the restricted family admits a
dual whose diagonal inner products equal `redundancyDist 𝕜 K D hinv j` (note that `D` already
implies `KFrame.IsFrame 𝕜 K F` via `isFrame_of_linearlyConnectedDecomp`). -/
theorem exists_isDual_part_eq_redundancyDist {K : E →L[𝕜] E} (hK : 0 ≤ K) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) (j : κ) :
    ∃ Gj : ↥(D.part j) → D.subspace j,
      KFrame.IsDual 𝕜 (restrictSubspaceCLM K (D.subspace j) (hinv j))
        (fun i : ↥(D.part j) ↦ ⟨F i.1, D.mem_subspace_of_mem_part i.2⟩) Gj ∧
      ∀ i : ↥(D.part j),
        ⟪Gj i, (⟨F i.1, D.mem_subspace_of_mem_part i.2⟩ : D.subspace j)⟫_𝕜 =
          (redundancyDist 𝕜 K D hinv j : 𝕜) := by
  have : Nonempty ↥(D.part j) := (D.part_nonempty j).to_subtype
  obtain ⟨hconn_j, hframe_j⟩ := isFrame_restrictSubspaceCLM_part K D hinv j
  have hKj := restrictSubspaceCLM_nonneg hK (D.subspace j) (hinv j)
  obtain ⟨_, Gj, _, hGj_unif⟩ :=
    exists_spectrallyOptimalDual_one_of_isLinearlyConnected hKj hframe_j hconn_j
  refine ⟨Gj, (isOneUniformDual_iff.mp hGj_unif).1, fun i ↦ ?_⟩
  rw [hGj_unif.inner_eq_trace_div_card i, (trace_eq_ofReal_re_and_nonneg hKj).1, Fintype.card_coe,
    redundancyDist_apply]
  simp

/-- Global dual construction: for `0 ≤ K` and any `K`-invariant linearly connected decomposition `D`
of `F`, there exists a `K`-dual `G'` whose diagonal inner product on part `j` equals
`redundancyDist 𝕜 K D hinv j`. -/
theorem exists_isDual_inner_eq_redundancyDist {K : E →L[𝕜] E} (hK : 0 ≤ K) {F : ι → E}
    (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) :
    ∃ G' : ι → E, KFrame.IsDual 𝕜 K F G' ∧
      ∀ j : κ, ∀ i ∈ D.part j, ⟪G' i, F i⟫_𝕜 = (redundancyDist 𝕜 K D hinv j : 𝕜) := by
  choose Gj hGj_dual hGj_inner using exists_isDual_part_eq_redundancyDist hK D hinv
  let G' : ι → E := fun i ↦
    (D.componentCLM (D.indexOf i)).adjoint (Gj (D.indexOf i) ⟨i, D.mem_part_indexOf i⟩)
  have hG'_on : ∀ (j : κ) (i : ι) (hi : i ∈ D.part j),
      G' i = (D.componentCLM j).adjoint (Gj j ⟨i, hi⟩) := fun j i hi ↦ by
    have hidx : D.indexOf i = j := D.indexOf_eq_iff.mpr hi
    subst hidx; rfl
  refine ⟨G', fun x ↦ ?_, fun j i hi ↦ ?_⟩
  · rw [D.sum_eq_sum_part_coe]
    have hpart : ∀ j : κ, (∑ i : ↥(D.part j), ⟪G' i.1, x⟫_𝕜 • F i.1) =
        K (D.componentCLM j x : E) := fun j ↦ by
      have h1 := congrArg (fun v : D.subspace j ↦ (v : E)) (hGj_dual j (D.componentCLM j x))
      rw [Submodule.coe_sum, coe_restrictSubspaceCLM_apply] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG'_on j i.1 i.2, ContinuousLinearMap.adjoint_inner_left]; rfl
    simp_rw [hpart, ← map_sum K, D.sum_coe_componentCLM x]
  · rw [hG'_on j i hi, ContinuousLinearMap.adjoint_inner_left,
      D.componentCLM_apply_mem (D.mem_subspace_of_mem_part hi)]
    exact hGj_inner j ⟨i, hi⟩

/-- Minimax characterization: for `0 ≤ K` and a `K`-invariant linearly connected decomposition `D`
of `F`, `minDualSpectralError 𝕜 K F 1` equals the maximum of `redundancyDist 𝕜 K D hinv j`. -/
theorem minDualSpectralError_one_eq_sup_redundancyDist [Nonempty κ] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F : ι → E} (D : FiniteFrame.LinearlyConnectedDecomp 𝕜 κ F)
    (hinv : ∀ j : κ, ∀ x ∈ D.subspace j, K x ∈ D.subspace j) :
    minDualSpectralError 𝕜 K F 1 =
      Finset.univ.sup' Finset.univ_nonempty (redundancyDist 𝕜 K D hinv) := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›; obtain ⟨i₀, _⟩ := D.part_nonempty j₀
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨G', hG'_dual, hG'_inner⟩ := exists_isDual_inner_eq_redundancyDist hK D hinv
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (redundancyDist 𝕜 K D hinv)
  have hδ_nonneg : ∀ j : κ, 0 ≤ redundancyDist 𝕜 K D hinv j := fun j ↦
    div_nonneg (trace_eq_ofReal_re_and_nonneg
      (restrictSubspaceCLM_nonneg hK (D.subspace j) (hinv j))).2 (Nat.cast_nonneg _)
  have hspG' : spectralError 𝕜 1 F G' ≤ M := spectralError_one_le_iff.mpr fun i ↦ by
    rw [hG'_inner (D.indexOf i) i (D.mem_part_indexOf i), RCLike.norm_ofReal,
      abs_of_nonneg (hδ_nonneg _)]
    exact Finset.le_sup' (redundancyDist 𝕜 K D hinv) (Finset.mem_univ _)
  have hlow : ∀ G : ι → E, KFrame.IsDual 𝕜 K F G → M ≤ spectralError 𝕜 1 F G := fun G hG ↦ by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have : Nonempty ↥(D.part j) := (D.part_nonempty j).to_subtype
    let Fj : ↥(D.part j) → D.subspace j := fun i ↦ ⟨F i.1, D.mem_subspace_of_mem_part i.2⟩
    let Gj : ↥(D.part j) → D.subspace j := fun i ↦ (D.subspace j).subtypeL.adjoint (G i.1)
    have hGj : KFrame.IsDual 𝕜 (restrictSubspaceCLM K (D.subspace j) (hinv j)) Fj Gj := fun h ↦ by
      have htot := congrArg (D.componentCLM j) (hG h.1)
      rw [D.sum_eq_sum_part_coe, map_sum, D.componentCLM_apply_mem (hinv j h.1 h.2)] at htot
      have htot' : (∑ k : κ, D.componentCLM j (∑ i : ↥(D.part k), ⟪G i.1, h.1⟫_𝕜 • F i.1)) =
          restrictSubspaceCLM K (D.subspace j) (hinv j) h := htot
      rw [← htot', Finset.sum_eq_single j]
      · rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, D.componentCLM_apply_mem (D.mem_subspace_of_mem_part i.2)]
        have hadj : ⟪Gj i, h⟫_𝕜 = ⟪G i.1, h.1⟫_𝕜 :=
          ContinuousLinearMap.adjoint_inner_left (D.subspace j).subtypeL h (G i.1)
        rw [hadj]
      · intro k _ hkj; rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, D.componentCLM_coe_of_ne hkj.symm ⟨F i.1, D.mem_subspace_of_mem_part i.2⟩,
          smul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    calc redundancyDist 𝕜 K D hinv j
        = RCLike.re (LinearMap.trace 𝕜 (D.subspace j)
            (restrictSubspaceCLM K (D.subspace j) (hinv j)).toLinearMap) /
            (Fintype.card ↥(D.part j) : ℝ) := by rw [Fintype.card_coe, redundancyDist_apply]
      _ ≤ spectralError 𝕜 1 Fj Gj := re_trace_div_card_le_spectralError_one hGj
      _ ≤ spectralError 𝕜 1 F G := spectralError_one_le_iff.mpr fun i ↦ by
          have hin : ⟪Gj i, Fj i⟫_𝕜 = ⟪G i.1, F i.1⟫_𝕜 :=
            ContinuousLinearMap.adjoint_inner_left (D.subspace j).subtypeL (Fj i) (G i.1)
          rw [hin]; exact le_spectralError_one F G i.1
  have hspG'_eq : spectralError 𝕜 1 F G' = M := le_antisymm hspG' (hlow G' hG'_dual)
  have hoptG' : SpectrallyOptimalDual 𝕜 K F 1 G' := by
    rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
    exact ⟨hG'_dual, fun G hG ↦ hspG'_eq ▸ hlow G (spectrallyOptimalDual_zero_iff.mp hG)⟩
  rw [← (spectrallyOptimalDual_succ_iff.mp hoptG').2, hspG'_eq]

end RedundancyDistribution

/-! ### Canonical `K`-Dual Spectral Optimality Criteria -/

section CanonicalSpectralCriteria

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]

private lemma mem_canonicalSpectralSubIndices_iff_not_mem {K : E →L[𝕜] E} {F : ι → E} {i : ι} :
    i ∈ canonicalSpectralSubIndices 𝕜 K F ↔ i ∉ canonicalSpectralMaxIndices 𝕜 K F := by
  rw [mem_canonicalSpectralSubIndices_iff, mem_canonicalSpectralMaxIndices_iff]
  have hle : ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ ≤ canonicalSpectralMax 𝕜 K F := by
    rw [canonicalSpectralMax_def]; exact le_spectralError_one F (canonicalKDual 𝕜 K F) i
  exact ⟨ne_of_lt, lt_of_le_of_ne hle⟩

private lemma exists_pos_forall_subIndices_lt (K : E →L[𝕜] E) (F W : ι → E) :
    ∃ α > 0, ∀ t : ℝ, |t| ≤ α → ∀ i ∈ canonicalSpectralSubIndices 𝕜 K F,
      ‖⟪canonicalKDual 𝕜 K F i + (t : 𝕜) • W i, F i⟫_𝕜‖ < canonicalSpectralMax 𝕜 K F := by
  let J₂ := canonicalSpectralSubIndices 𝕜 K F
  by_cases hJ₂ : J₂.Nonempty
  · let δ : ℝ := J₂.inf' hJ₂ fun i ↦
      canonicalSpectralMax 𝕜 K F - ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hJ₂).mpr fun _ hi ↦
      sub_pos.mpr (mem_canonicalSpectralSubIndices_iff.mp hi)
    let B : ℝ := max 1 (∑ i : ι, ‖⟪W i, F i⟫_𝕜‖)
    have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨δ / (2 * B), div_pos hδ_pos (by positivity), fun t ht i hi ↦ ?_⟩
    have hδ_i : δ ≤ canonicalSpectralMax 𝕜 K F - ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ :=
      Finset.inf'_le _ hi
    have hW_i : ‖⟪W i, F i⟫_𝕜‖ ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg ⟪W j, F j⟫_𝕜) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    calc ‖⟪canonicalKDual 𝕜 K F i + (t : 𝕜) • W i, F i⟫_𝕜‖
        = ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 + (t : 𝕜) * ⟪W i, F i⟫_𝕜‖ := by
            rw [inner_add_left, inner_smul_left, RCLike.conj_ofReal]
      _ ≤ ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ + ‖(t : 𝕜) * ⟪W i, F i⟫_𝕜‖ := norm_add_le _ _
      _ = ‖⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜‖ + |t| * ‖⟪W i, F i⟫_𝕜‖ := by
            rw [norm_mul, RCLike.norm_ofReal]
      _ ≤ (canonicalSpectralMax 𝕜 K F - δ) + (δ / (2 * B)) * B := by
            have : 0 ≤ δ / (2 * B) := by positivity
            gcongr; linarith
      _ = canonicalSpectralMax 𝕜 K F - δ / 2 := by field_simp [hB_pos.ne']; ring
      _ < canonicalSpectralMax 𝕜 K F := by linarith
  · exact ⟨1, zero_lt_one, fun _ _ i hi ↦ (hJ₂ ⟨i, hi⟩).elim⟩

/-- If `0 ≤ K`, `F` is a Parseval `K`-frame, and `canonicalSpectralMaxSubspace 𝕜 K F` is disjoint
from `canonicalSpectralSubSubspace 𝕜 K F`, then `canonicalKDual 𝕜 K F` is `1`-erasure spectrally
optimal. -/
theorem spectrallyOptimalDual_one_canonicalKDual_of_disjoint {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalSpectralMaxSubspace 𝕜 K F) (canonicalSpectralSubSubspace 𝕜 K F)) :
    SpectrallyOptimalDual 𝕜 K F 1 (canonicalKDual 𝕜 K F) := by
  classical
  rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
  refine ⟨isDual_canonicalKDual hF, fun G hG ↦ ?_⟩
  rw [spectrallyOptimalDual_zero_iff] at hG
  by_cases hne_ι : Nonempty ι
  · let J₁ := canonicalSpectralMaxIndices 𝕜 K F
    let J₂ := canonicalSpectralSubIndices 𝕜 K F
    let U : ι → E := fun i ↦ G i - canonicalKDual 𝕜 K F i
    have hU := (KFrame.isDual_iff_sub_inner_smul_eq_zero (isDual_canonicalKDual hF)).mp hG
    have hUJ₁ : ∀ x : E, ∑ i ∈ J₁, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
      have hpart : J₁ ∪ J₂ = Finset.univ := by
        ext i; rw [Finset.mem_union, show i ∈ J₂ ↔ i ∉ J₁ from
          mem_canonicalSpectralSubIndices_iff_not_mem]
        exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ em _⟩
      have hdJ : Disjoint J₁ J₂ := Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
        (mem_canonicalSpectralSubIndices_iff_not_mem.mp hi₂) hi₁
      have htot := hU x; rw [← hpart, Finset.sum_union hdJ] at htot
      have hmem₁ : (∑ i ∈ J₁, ⟪U i, x⟫_𝕜 • F i) ∈ canonicalSpectralMaxSubspace 𝕜 K F := by
        rw [canonicalSpectralMaxSubspace_def]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      have hmem₂ : (∑ i ∈ J₁, ⟪U i, x⟫_𝕜 • F i) ∈ canonicalSpectralSubSubspace 𝕜 K F := by
        rw [eq_neg_of_add_eq_zero_left htot, canonicalSpectralSubSubspace_def]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      exact (Submodule.mem_bot 𝕜).mp (hdisj.le_bot (Submodule.mem_inf.mpr ⟨hmem₁, hmem₂⟩))
    have hreU : ∑ i ∈ J₁, RCLike.re ⟪U i, F i⟫_𝕜 = 0 := by
      have htr := KFrame.sum_inner_apply_eq_zero_of_sum_inner_smul_eq_zero hUJ₁ (1 : E →L[𝕜] E)
      simpa only [map_sum, map_zero, one_apply_eq_self] using congrArg RCLike.re htr
    have hex : ∃ j ∈ J₁, 0 ≤ RCLike.re ⟪U j, F j⟫_𝕜 := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_neg hall (canonicalSpectralMaxIndices_nonempty K F)]
    obtain ⟨j, hj, hrej⟩ := hex
    have hre_can : RCLike.re ⟪canonicalKDual 𝕜 K F j, F j⟫_𝕜 = canonicalSpectralMax 𝕜 K F := by
      rw [← norm_inner_canonicalKDual_eq_re hK F j, mem_canonicalSpectralMaxIndices_iff.mp hj]
    have hGj : G j = canonicalKDual 𝕜 K F j + U j := (add_sub_cancel _ _).symm
    rw [← canonicalSpectralMax_def]
    calc canonicalSpectralMax 𝕜 K F
        ≤ canonicalSpectralMax 𝕜 K F + RCLike.re ⟪U j, F j⟫_𝕜 := le_add_of_nonneg_right hrej
      _ = RCLike.re ⟪G j, F j⟫_𝕜 := by rw [hGj, inner_add_left, map_add, hre_can]
      _ ≤ ‖⟪G j, F j⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ spectralError 𝕜 1 F G := le_spectralError_one F G j
  · have hemp : ∀ H : ι → E, spectralError 𝕜 1 F H = 0 := fun H ↦ by
      have hs : {r : ℝ | ∃ Λ : Finset ι, Λ.card = 1 ∧
          r = gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F H Λ)} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro Λ hcard; obtain ⟨i, _⟩ := Finset.card_eq_one.mp hcard; exact (hne_ι ⟨i⟩).elim
      rw [spectralError_def, hs, Real.sSup_empty]
    rw [hemp, hemp]

private lemma injective_div_one_add_abs : Function.Injective (fun s : ℝ ↦ s / (1 + |s|)) := by
  intro s₁ s₂ h; dsimp at h
  have hp₁ : 0 < 1 + |s₁| := by positivity
  have hp₂ : 0 < 1 + |s₂| := by positivity
  have habs : |s₁| / (1 + |s₁|) = |s₂| / (1 + |s₂|) := by
    simpa only [abs_div, abs_of_pos hp₁, abs_of_pos hp₂] using congrArg abs h
  have heq_abs : |s₁| = |s₂| := by linarith [(div_eq_div_iff hp₁.ne' hp₂.ne').mp habs]
  rw [← heq_abs] at h
  exact (div_left_inj₀ hp₁.ne').mp h

/-- If `0 ≤ K`, `F` is a Parseval `K`-frame, `canonicalSpectralMaxSubspace 𝕜 K F` and
`canonicalSpectralSubSubspace 𝕜 K F` are disjoint, `{F i}_{i ∈ canonicalSpectralMaxIndices 𝕜 K F}`
is linearly independent, and `finrank 𝕜 E < Fintype.card ι`, then `canonicalKDual 𝕜 K F` is
`1`-erasure spectrally optimal and the set of `1`-erasure spectrally optimal `K`-duals of `F` is
uncountable. -/
theorem uncountable_spectrallyOptimalDual_one_of_disjoint {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hdisj : Disjoint (canonicalSpectralMaxSubspace 𝕜 K F) (canonicalSpectralSubSubspace 𝕜 K F))
    (hlin : LinearIndependent 𝕜 (fun i : canonicalSpectralMaxIndices 𝕜 K F ↦ F i.1))
    (hcard : finrank 𝕜 E < Fintype.card ι) :
    SpectrallyOptimalDual 𝕜 K F 1 (canonicalKDual 𝕜 K F) ∧
      ¬ Set.Countable {G : ι → E | SpectrallyOptimalDual 𝕜 K F 1 G} := by
  classical
  have hopt_can := spectrallyOptimalDual_one_canonicalKDual_of_disjoint hK hF hdisj
  refine ⟨hopt_can, fun hcount ↦ ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp ((Nat.zero_le (finrank 𝕜 E)).trans_lt hcard)
  let J₁ := canonicalSpectralMaxIndices 𝕜 K F
  let J₂ := canonicalSpectralSubIndices 𝕜 K F
  obtain ⟨i₀, hi₀⟩ := canonicalSpectralMaxIndices_nonempty K F
  have hFi₀ : F i₀ ≠ 0 := hlin.ne_zero ⟨i₀, hi₀⟩
  have hfinW₁ : finrank 𝕜 (canonicalSpectralMaxSubspace 𝕜 K F) = J₁.card := by
    have hrng : F '' (J₁ : Set ι) = Set.range (fun i : ↥J₁ ↦ F i.1) := by ext; simp
    rw [canonicalSpectralMaxSubspace_def, hrng, finrank_span_eq_card hlin, Fintype.card_coe]
  have hfinW₂_lt : finrank 𝕜 (canonicalSpectralSubSubspace 𝕜 K F) < J₂.card := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (canonicalSpectralMaxSubspace 𝕜 K F) (canonicalSpectralSubSubspace 𝕜 K F)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfinW₁] at hgrass
    have hsup_le := Submodule.finrank_le
      (canonicalSpectralMaxSubspace 𝕜 K F ⊔ canonicalSpectralSubSubspace 𝕜 K F)
    have hJ₂_eq : J₂ = Finset.univ \ J₁ := by
      ext i; rw [Finset.mem_sdiff, and_iff_right (Finset.mem_univ i)]
      exact mem_canonicalSpectralSubIndices_iff_not_mem
    have hcards : J₁.card + J₂.card = Fintype.card ι := by
      rw [hJ₂_eq, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
        Finset.card_univ]
    omega
  have hdep_J₂ : ¬ LinearIndependent 𝕜 (fun j : ↥J₂ ↦ F j.1) := fun hli₂ ↦ by
    have hrng₂ : F '' (J₂ : Set ι) = Set.range (fun j : ↥J₂ ↦ F j.1) := by ext; simp
    have hfin₂ : finrank 𝕜 (canonicalSpectralSubSubspace 𝕜 K F) = J₂.card := by
      rw [canonicalSpectralSubSubspace_def, hrng₂, finrank_span_eq_card hli₂, Fintype.card_coe]
    omega
  rw [Fintype.linearIndependent_iff] at hdep_J₂; push Not at hdep_J₂
  obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hdep_J₂
  let U : ι → E := fun i ↦ if hi : i ∈ J₂ then star (c ⟨i, hi⟩) • F i₀ else 0
  have hUj₀ : U j₀.1 ≠ 0 := by
    simp only [U, j₀.2, ↓reduceDIte]; exact smul_ne_zero (star_ne_zero.mpr hcj₀) hFi₀
  have hU_zero_sum : ∀ x : E, ∑ i : ι, ⟪U i, x⟫_𝕜 • F i = 0 := fun x ↦ by
    have hsupp : ∑ i : ι, ⟪U i, x⟫_𝕜 • F i = ∑ i ∈ J₂, ⟪U i, x⟫_𝕜 • F i :=
      (Finset.sum_subset (Finset.subset_univ J₂) fun i _ hi ↦ by simp [U, hi]).symm
    rw [hsupp, ← Finset.sum_attach J₂ (fun i ↦ ⟪U i, x⟫_𝕜 • F i), ← Finset.univ_eq_attach]
    have hterm : ∑ j : ↥J₂, ⟪U j.1, x⟫_𝕜 • F j.1 = ⟪F i₀, x⟫_𝕜 • ∑ j : ↥J₂, c j • F j.1 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [U, j.2, ↓reduceDIte, inner_smul_left, starRingEnd_apply, star_star, mul_smul]
      exact smul_comm _ _ _
    rw [hterm, hc_sum, smul_zero]
  obtain ⟨α, hα_pos, hα_sub⟩ := exists_pos_forall_subIndices_lt K F U
  let Gt : ℝ → (ι → E) := fun s i ↦ canonicalKDual 𝕜 K F i + ((α * (s / (1 + |s|)) : ℝ) : 𝕜) • U i
  have hGt_inj : Function.Injective Gt := fun s₁ s₂ heq ↦ by
    have hsmul := add_left_cancel (congrFun heq j₀.1)
    have hsub : (((α * (s₁ / (1 + |s₁|)) - α * (s₂ / (1 + |s₂|)) : ℝ) : 𝕜)) • U j₀.1 = 0 := by
      rw [RCLike.ofReal_sub, sub_smul, hsmul, sub_self]
    have hsc : α * (s₁ / (1 + |s₁|)) = α * (s₂ / (1 + |s₂|)) :=
      sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hUj₀))
    exact injective_div_one_add_abs (mul_left_cancel₀ hα_pos.ne' hsc)
  have hGt_mem : ∀ s : ℝ, SpectrallyOptimalDual 𝕜 K F 1 (Gt s) := fun s ↦ by
    let t : ℝ := α * (s / (1 + |s|))
    have ht_le : |t| ≤ α := by
      rw [abs_mul, abs_of_pos hα_pos, abs_div, abs_of_pos (by positivity : 0 < 1 + |s|)]
      exact mul_le_of_le_one_right hα_pos.le
        ((div_le_one (by positivity : 0 < 1 + |s|)).mpr (by linarith [abs_nonneg s]))
    have hdual_t : KFrame.IsDual 𝕜 K F (Gt s) := by
      rw [KFrame.isDual_iff_sub_inner_smul_eq_zero (isDual_canonicalKDual hF)]; intro x
      simp_rw [Gt, add_sub_cancel_left]
      have hsm : (∑ i : ι, ⟪(t : 𝕜) • U i, x⟫_𝕜 • F i) = (t : 𝕜) • ∑ i : ι, ⟪U i, x⟫_𝕜 • F i := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [inner_smul_left, RCLike.conj_ofReal, mul_smul]
      rw [hsm, hU_zero_sum x, smul_zero]
    have hsp_le : spectralError 𝕜 1 F (Gt s) ≤ canonicalSpectralMax 𝕜 K F := by
      rw [spectralError_one_le_iff]; intro i
      by_cases hi₁ : i ∈ J₁
      · have hi₂ : i ∉ J₂ := fun h ↦ (mem_canonicalSpectralSubIndices_iff_not_mem.mp h) hi₁
        have hUi : U i = 0 := by simp [U, hi₂]
        change ‖⟪canonicalKDual 𝕜 K F i + (t : 𝕜) • U i, F i⟫_𝕜‖ ≤ canonicalSpectralMax 𝕜 K F
        rw [hUi, smul_zero, add_zero, mem_canonicalSpectralMaxIndices_iff.mp hi₁]
      · exact (hα_sub t ht_le i (mem_canonicalSpectralSubIndices_iff_not_mem.mpr hi₁)).le
    rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
    refine ⟨hdual_t, fun G hG ↦ hsp_le.trans ?_⟩
    rw [canonicalSpectralMax_def]
    exact (spectrallyOptimalDual_succ_iff_le.mp hopt_can).2 G hG
  exact Set.not_countable_univ ((hcount.preimage hGt_inj).mono fun s _ ↦ hGt_mem s)

/-- Necessary condition for canonical `K`-dual spectral optimality: if `0 ≤ K`, `F` is a
Parseval `K`-frame on a nonempty index set `ι`,
`{F i}_{i ∈ canonicalSpectralMaxIndices 𝕜 K F}` is linearly independent, and
`∑ i, d i • F i = 0` with `d i ≠ 0` on `canonicalSpectralMaxIndices 𝕜 K F`, then
`canonicalKDual 𝕜 K F` is not `1`-erasure spectrally optimal. -/
theorem not_spectrallyOptimalDual_one_canonicalKDual_of_sum_smul_eq_zero [Nonempty ι]
    {K : E →L[𝕜] E} (hK : 0 ≤ K) {F : ι → E} (hF : KFrame.IsParseval 𝕜 K F)
    (hlin : LinearIndependent 𝕜 (fun i : canonicalSpectralMaxIndices 𝕜 K F ↦ F i.1))
    (hdep : ∃ d : ι → 𝕜, (∀ i ∈ canonicalSpectralMaxIndices 𝕜 K F, d i ≠ 0) ∧
      ∑ i : ι, d i • F i = 0) :
    ¬ SpectrallyOptimalDual 𝕜 K F 1 (canonicalKDual 𝕜 K F) := by
  classical
  obtain ⟨d, hd_ne, hd_sum⟩ := hdep
  let J₁ := canonicalSpectralMaxIndices 𝕜 K F
  let M := canonicalSpectralMax 𝕜 K F
  obtain ⟨i₀, hi₀⟩ := canonicalSpectralMaxIndices_nonempty K F
  have hM_pos : 0 < M := by
    have hre : RCLike.re ⟪canonicalKDual 𝕜 K F i₀, F i₀⟫_𝕜 = M := by
      rw [← norm_inner_canonicalKDual_eq_re hK F i₀, mem_canonicalSpectralMaxIndices_iff.mp hi₀]
    exact hre ▸ re_inner_canonicalKDual_pos_of_ne_zero hK hF (hlin.ne_zero ⟨i₀, hi₀⟩)
  obtain ⟨h, _, hh⟩ := hlin.exists_inner_right_eq fun i : ↥J₁ ↦ -(d i.1)⁻¹
  let V : ι → E := fun i ↦ star (d i) • h
  have hV_biorth : ∀ x : E, ∑ i : ι, ⟪F i, x⟫_𝕜 • V i = 0 := fun x ↦ by
    have hpull : (∑ i : ι, ⟪F i, x⟫_𝕜 • V i) = (∑ i : ι, ⟪d i • F i, x⟫_𝕜) • h := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [V]; rw [smul_smul, inner_smul_left, starRingEnd_apply, mul_comm]
    rw [hpull, ← sum_inner, hd_sum, inner_zero_left, zero_smul]
  obtain ⟨α, hα_pos, hα_sub⟩ := exists_pos_forall_subIndices_lt K F V
  let t : ℝ := min (M / 2) α
  have ht_pos : 0 < t := lt_min (half_pos hM_pos) hα_pos
  have ht_le_half : t ≤ M / 2 := min_le_left _ _
  have ht_le_α : |t| ≤ α := (abs_of_pos ht_pos).trans_le (min_le_right _ _)
  let Gt : ι → E := fun i ↦ canonicalKDual 𝕜 K F i + (t : 𝕜) • V i
  have hGt_dual : KFrame.IsDual 𝕜 K F Gt := by
    rw [isDual_iff_exists_biorthogonal_add_canonicalKDual hF]
    refine ⟨fun i ↦ (t : 𝕜) • V i, fun x ↦ ?_, fun _ ↦ rfl⟩
    have hsm : (∑ i : ι, ⟪F i, x⟫_𝕜 • ((t : 𝕜) • V i)) = (t : 𝕜) • ∑ i : ι, ⟪F i, x⟫_𝕜 • V i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    rw [hsm, hV_biorth x, smul_zero]
  have hGt_lt : spectralError 𝕜 1 F Gt < M := by
    rw [spectralError_one_eq_sup', Finset.sup'_lt_iff]; intro i _
    by_cases hi₁ : i ∈ J₁
    · have hcan_i : ⟪canonicalKDual 𝕜 K F i, F i⟫_𝕜 = (M : 𝕜) := by
        rw [inner_canonicalKDual_eq_ofReal_re hK F i, ← norm_inner_canonicalKDual_eq_re hK F i,
          mem_canonicalSpectralMaxIndices_iff.mp hi₁]
      have hVi : ⟪V i, F i⟫_𝕜 = -1 := by
        dsimp [V]; rw [inner_smul_left, starRingEnd_self_apply, hh ⟨i, hi₁⟩, mul_neg,
          mul_inv_cancel₀ (hd_ne i hi₁)]
      change ‖⟪canonicalKDual 𝕜 K F i + (t : 𝕜) • V i, F i⟫_𝕜‖ < M
      rw [inner_add_left, inner_smul_left, RCLike.conj_ofReal, hcan_i, hVi, mul_neg, mul_one,
        ← sub_eq_add_neg, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
        abs_of_nonneg (by linarith : 0 ≤ M - t)]
      linarith
    · exact hα_sub t ht_le_α i (mem_canonicalSpectralSubIndices_iff_not_mem.mpr hi₁)
  intro hopt
  have hle := (spectrallyOptimalDual_succ_iff_le.mp hopt).2 Gt
    (spectrallyOptimalDual_zero_iff.mpr hGt_dual)
  rw [← canonicalSpectralMax_def] at hle
  exact hGt_lt.not_ge hle

end CanonicalSpectralCriteria

end Papers.arxiv_2508_01964

end
