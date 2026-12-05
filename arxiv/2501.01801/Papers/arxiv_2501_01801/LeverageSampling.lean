module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.MatrixChernoff
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Leverage Score Sampling and Uniform Row-Subsampling Bounds

This module formalizes:
1. Arbitrary-rank orthonormal column-space bases and exact identification of row leverage scores
   with squared row norms of any orthonormal basis of the column space (yielding `∑ i, τ_i(A) ≤ d`
   for arbitrary-rank matrices `A : Matrix (Fin n) (Fin d) ℝ`).
2. **Theorem `thm:leverage-score-sampling` (`main.tex:535-541`)**: independent Bernoulli leverage
   score sampling (`leverage_score_sampling` and `leverage_score_sampling_with_size`) via the
   Matrix Chernoff and scalar cardinality Chernoff bounds in `MatrixChernoff.lean`.
3. The uniform row-subsampling generalized leverage score expectation bound of Cohen–Lee–Musco–
   Musco–Peng–Sidford (2015) (`clmmps_uniform_subset_leverage_expect`), used by the coarse
   leverage-score subroutine in `FastLeverageScores.lean` and `LazyJohnEllipsoid.lean`.

## Main results

* `Papers.arxiv_2501_01801.bernoulliSampleMeasure`: product Bernoulli probability measure on
  `Fin n → Bool`.
* `Papers.arxiv_2501_01801.exists_orthonormal_colSpace_basis`: orthonormal column-space basis
  for arbitrary-rank `A : Matrix (Fin n) (Fin d) ℝ` with `‖U i‖² = leverageScore A i`.
* `Papers.arxiv_2501_01801.sum_leverageScore_le`: `∑ i, leverageScore A i ≤ d` for any `A`.
* `Papers.arxiv_2501_01801.leverage_score_sampling`: **Theorem `thm:leverage-score-sampling`**.
* `Papers.arxiv_2501_01801.leverage_score_sampling_with_size`: simultaneous spectral
  approximation and sampled row-count upper bound.
* `Papers.arxiv_2501_01801.clmmps_uniform_subset_leverage_expect`: uniform row-subsampling
  expected generalized leverage score sum `≤ d / p`.
-/

public section

namespace Papers.arxiv_2501_01801

open MeasureTheory
open scoped Matrix

/-! ### Section 1: Product Bernoulli measure on `Fin n → Bool` -/

/-- Discrete product Bernoulli probability measure on `Fin n → Bool` with coordinate success
probabilities `p : Fin n → ℝ`. -/
noncomputable def bernoulliSampleMeasure {n : ℕ} (p : Fin n → ℝ) : Measure (Fin n → Bool) :=
  Measure.sum fun ω : Fin n → Bool ↦ ENNReal.ofReal (bernoulliWeight p ω) • Measure.dirac ω

theorem bernoulliSampleMeasure_apply {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (s : Set (Fin n → Bool)) :
    bernoulliSampleMeasure p s =
      ENNReal.ofReal
        (∑ ω : Fin n → Bool, by classical exact if ω ∈ s then bernoulliWeight p ω else 0) := by
  classical
  have hms : MeasurableSet s := MeasurableSet.of_discrete
  rw [bernoulliSampleMeasure, Measure.sum_apply _ hms, tsum_fintype]
  have hterm : ∀ ω : Fin n → Bool,
      (ENNReal.ofReal (bernoulliWeight p ω) • Measure.dirac ω) s =
        ENNReal.ofReal (if ω ∈ s then bernoulliWeight p ω else 0) := by
    intro ω
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hms]
    by_cases hω : ω ∈ s
    · simp [hω]
    · simp [hω]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro ω _
  split_ifs
  · exact bernoulliWeight_nonneg hp0 hp1 ω
  · exact le_refl 0

theorem bernoulliSampleMeasure_apply_toReal {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (s : Set (Fin n → Bool)) :
    (bernoulliSampleMeasure p s).toReal =
      ∑ ω : Fin n → Bool, by classical exact if ω ∈ s then bernoulliWeight p ω else 0 := by
  classical
  rw [bernoulliSampleMeasure_apply hp0 hp1 s, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact bernoulliWeight_nonneg hp0 hp1 ω
  · exact le_refl 0

theorem isProbabilityMeasure_bernoulliSampleMeasure {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (bernoulliSampleMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliSampleMeasure_apply hp0 hp1 Set.univ]
  simp [sum_bernoulliWeight]

/-! ### Section 2: Arbitrary-rank orthonormal column-space basis and leverage scores -/

private theorem vec_norm_sq_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := by
  simp [dotProduct, sq]

private theorem cauchy_schwarz_dotProduct {r : ℕ} (u y : Fin r → ℝ) :
    (u ⬝ᵥ y) ^ 2 ≤ (u ⬝ᵥ u) * (y ⬝ᵥ y) := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hy_pos : 0 < y ⬝ᵥ y := by
      have hne : ∃ j : Fin r, y j ≠ 0 := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      rcases hne with ⟨j0, hj0⟩
      rw [← vec_norm_sq_eq_dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (y j))
        ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
    set t : ℝ := (u ⬝ᵥ y) / (y ⬝ᵥ y)
    have hnn : 0 ≤ (u - t • y) ⬝ᵥ (u - t • y) := by
      rw [← vec_norm_sq_eq_dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : (u - t • y) ⬝ᵥ (u - t • y) =
        u ⬝ᵥ u - 2 * t * (u ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm y u]
      ring
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn hy_pos.le
    have hsimp : (u ⬝ᵥ u - 2 * t * (u ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y)) * (y ⬝ᵥ y) =
        (u ⬝ᵥ u) * (y ⬝ᵥ y) - (u ⬝ᵥ y) ^ 2 := by
      dsimp only [t]; field_simp [hy_pos.ne']; ring
    linarith [hmul, hsimp]

/-- Every real matrix `A : Matrix (Fin n) (Fin d) ℝ` (of arbitrary rank `r ≤ d`) admits an
`n × r` column-orthonormal basis `U` of its column space whose squared row norms equal the exact
leverage scores `leverageScore A i`. -/
theorem exists_orthonormal_colSpace_basis {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∃ (r : ℕ) (_hr : r ≤ d) (U : Matrix (Fin n) (Fin r) ℝ),
      Uᵀ * U = 1 ∧
      (∑ i : Fin n, Matrix.vecMulVec (U i) (U i) = 1) ∧
      (∀ x : Fin d → ℝ, ∃ y : Fin r → ℝ, A *ᵥ x = U *ᵥ y) ∧
      (∀ y : Fin r → ℝ, ∃ x : Fin d → ℝ, U *ᵥ y = A *ᵥ x) ∧
      (∀ i : Fin n, U i ⬝ᵥ U i = leverageScore A i) := by
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range T
  let r : ℕ := Module.finrank ℝ W
  have hr : r ≤ d := by
    have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.finrank_range_le T
    simpa [finrank_euclideanSpace_fin] using h1
  let b : OrthonormalBasis (Fin r) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivOfCardEq (by simp [r]))
  let U : Matrix (Fin n) (Fin r) ℝ := fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hUTU : Uᵀ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply]
    have hinner : ∑ i : Fin n, Uᵀ j i * U i k =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j : EuclideanSpace ℝ (Fin n))
          (b k : EuclideanSpace ℝ (Fin n)) := by
      simp only [U, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]
    have hsub : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (b j : EuclideanSpace ℝ (Fin n))
        (b k : EuclideanSpace ℝ (Fin n)) = @inner ℝ W _ (b j) (b k) := rfl
    rw [hsub, orthonormal_iff_ite.mp b.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hsum_vv : ∑ i : Fin n, Matrix.vecMulVec (U i) (U i) = 1 := by
    rw [← hUTU]
    ext j k
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hA_to_U : ∀ x : Fin d → ℝ, ∃ y : Fin r → ℝ, A *ᵥ x = U *ᵥ y := by
    intro x
    let w : W := ⟨T (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, rfl⟩⟩
    refine ⟨fun j ↦ @inner ℝ W _ (b j) w, ?_⟩
    have hw : (w : EuclideanSpace ℝ (Fin n)) =
        ∑ j : Fin r, (@inner ℝ W _ (b j) w) • (b j : EuclideanSpace ℝ (Fin n)) := by
      have h1 := b.sum_repr' w
      have h2 := congrArg Subtype.val h1
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h2.symm
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hw
    have hlhs : (w : EuclideanSpace ℝ (Fin n)).ofLp i = (A *ᵥ x) i := rfl
    rw [hlhs] at hi
    rw [hi]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, U]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hU_to_A : ∀ y : Fin r → ℝ, ∃ x : Fin d → ℝ, U *ᵥ y = A *ᵥ x := by
    intro y
    let w : W := ∑ j : Fin r, y j • b j
    rcases w.2 with ⟨v, hv⟩
    refine ⟨v.ofLp, ?_⟩
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hv
    have hrhs : (T v).ofLp i = (A *ᵥ v.ofLp) i := rfl
    rw [hrhs] at hi
    rw [hi]
    have hval : (w : EuclideanSpace ℝ (Fin n)) =
        ∑ j : Fin r, y j • (b j : EuclideanSpace ℝ (Fin n)) := by
      simp only [w, Submodule.coe_sum, SetLike.val_smul]
    rw [hval]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, U]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hU_norm : ∀ y : Fin r → ℝ, (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
    intro y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
      Matrix.one_mulVec, dotProduct_comm]
  have htau : ∀ i : Fin n, U i ⬝ᵥ U i = leverageScore A i := by
    intro i
    rw [leverageScore_eq_sSup A i]
    set S : Set ℝ :=
      {t : ℝ | ∃ x : Fin d → ℝ, A *ᵥ x ≠ 0 ∧
        t = (A *ᵥ x) i ^ 2 / ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))}
    have hupper : ∀ t ∈ S, t ≤ U i ⬝ᵥ U i := by
      rintro t ⟨x, hAx, rfl⟩
      rcases hA_to_U x with ⟨y, hy⟩
      have hden_eq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ y := by
        rw [hy, hU_norm y]
      have hnum_eq : (A *ᵥ x) i = U i ⬝ᵥ y := by
        rw [hy]; rfl
      have hy_pos : 0 < y ⬝ᵥ y := by
        have hne : y ≠ 0 := by
          intro hy0; subst hy0; rw [Matrix.mulVec_zero] at hy; exact hAx hy
        have hex : ∃ j : Fin r, y j ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨j0, hj0⟩
        rw [← vec_norm_sq_eq_dotProduct]
        exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
      rw [hden_eq, hnum_eq, div_le_iff₀ hy_pos]
      exact cauchy_schwarz_dotProduct (U i) y
    by_cases hUi : U i = 0
    · have hS_le0 : ∀ t ∈ S, t ≤ 0 := fun t ht ↦ by
        have := hupper t ht; simpa [hUi] using this
      have hS_ge0 : ∀ t ∈ S, 0 ≤ t := by
        rintro t ⟨x, _, rfl⟩
        refine div_nonneg (sq_nonneg _) ?_
        rw [← vec_norm_sq_eq_dotProduct]
        exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hsup0 : sSup S = 0 := by
        by_cases hne : S.Nonempty
        · exact le_antisymm (csSup_le hne hS_le0)
            (le_csSup_of_le ⟨0, hS_le0⟩ hne.some_mem (hS_ge0 _ hne.some_mem))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      simp [hUi, hsup0]
    · have hUi_pos : 0 < U i ⬝ᵥ U i := by
        have hex : ∃ j : Fin r, U i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hUi (funext hall)
        rcases hex with ⟨j0, hj0⟩
        rw [← vec_norm_sq_eq_dotProduct]
        exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
      rcases hU_to_A (U i) with ⟨x0, hx0⟩
      have hAx0_ne : A *ᵥ x0 ≠ 0 := by
        intro h0
        have h1 : (U *ᵥ U i) ⬝ᵥ (U *ᵥ U i) = 0 := by rw [hx0, h0, dotProduct_zero]
        rw [hU_norm (U i)] at h1
        linarith
      have hmem : U i ⬝ᵥ U i ∈ S := by
        refine ⟨x0, hAx0_ne, ?_⟩
        have hnum : (A *ᵥ x0) i = U i ⬝ᵥ U i := by
          rw [← hx0]; rfl
        have hden : (A *ᵥ x0) ⬝ᵥ (A *ᵥ x0) = U i ⬝ᵥ U i := by
          rw [← hx0, hU_norm (U i)]
        rw [hnum, hden, sq, mul_div_cancel_right₀ _ hUi_pos.ne']
      exact (le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)).symm
  exact ⟨r, hr, U, hUTU, hsum_vv, hA_to_U, hU_to_A, htau⟩

/-- For any real matrix `A : Matrix (Fin n) (Fin d) ℝ` (of arbitrary rank), the sum of all row
leverage scores is at most `d`. -/
theorem sum_leverageScore_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∑ i : Fin n, leverageScore A i ≤ (d : ℝ) := by
  rcases exists_orthonormal_colSpace_basis A with ⟨r, hr, U, hUTU, _, _, _, htau⟩
  have hsum : ∑ i : Fin n, leverageScore A i = (r : ℝ) := by
    simp_rw [← htau]
    have htr : (Uᵀ * U).trace = ∑ i : Fin n, U i ⬝ᵥ U i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
      rw [Finset.sum_comm]
    rw [← htr, hUTU]
    simp [Matrix.trace]
  rw [hsum]
  exact_mod_cast hr

/-! ### Section 3: Theorem `thm:leverage-score-sampling` (`main.tex:535-541`) -/

/-- Oversampling threshold `α = ε² / (3 log(2 d / δ))` for `thm:leverage-score-sampling`. -/
noncomputable def leverageSampleAlpha (d : ℕ) (ε δ : ℝ) : ℝ :=
  ε ^ 2 / (3 * Real.log (2 * (d : ℝ) / δ))

theorem leverageSampleAlpha_eq (d : ℕ) (ε δ : ℝ) :
    leverageSampleAlpha d ε δ = ε ^ 2 / (3 * Real.log (2 * (d : ℝ) / δ)) := by rfl

/-- Per-row Bernoulli sampling probability `p_i = min(1, τ'_i / α)`. -/
noncomputable def leverageSampleProb {n : ℕ} (τ' : Fin n → ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  min 1 (τ' i / α)

theorem leverageSampleProb_eq {n : ℕ} (τ' : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    leverageSampleProb τ' α i = min 1 (τ' i / α) := by rfl

/-- Random diagonal rescaling matrix `S(ω)` with `S_{i,i} = 1 / √(p_i)` when `ω i = true` and `0`
otherwise (`thm:leverage-score-sampling`, `main.tex:537`). -/
noncomputable def leverageSampleDiag {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if ω i then (if p i = 0 then 0 else (Real.sqrt (p i))⁻¹) else 0

theorem leverageSampleDiag_eq {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) :
    leverageSampleDiag p ω =
      Matrix.diagonal fun i ↦ if ω i then (if p i = 0 then 0 else (Real.sqrt (p i))⁻¹) else 0 := by
  rfl

private theorem leverageSampleDiag_quad_eq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (ω : Fin n → Bool) :
    (leverageSampleDiag p ω * A)ᵀ * (leverageSampleDiag p ω * A) =
      ∑ i : Fin n,
        if ω i then (if p i = 0 then 0 else (p i)⁻¹ • Matrix.vecMulVec (A i) (A i)) else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, leverageSampleDiag, Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases hω : ω i = true
  · simp only [hω, ↓reduceIte]
    by_cases hp : p i = 0
    · simp [hp]
    · simp only [hp, ↓reduceIte, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hsq : (Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹ = (p i)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (hp0 i)]
      calc (Real.sqrt (p i))⁻¹ * A i a * ((Real.sqrt (p i))⁻¹ * A i b)
          = ((Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹) * (A i a * A i b) := by ring
        _ = (p i)⁻¹ * (A i a * A i b) := by rw [hsq]
  · simp [hω]

/-- Core leverage-score sampling guarantee for any oversampling parameter `α > 0`. -/
theorem leverage_score_sampling_core {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {τ' : Fin n → ℝ} (hτ' : ∀ i, leverageScore A i ≤ τ' i)
    {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let p : Fin n → ℝ := leverageSampleProb τ' α
    let S : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ := leverageSampleDiag p
    IsProbabilityMeasure (bernoulliSampleMeasure p) ∧
    1 - 2 * (d : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) ≤
      (bernoulliSampleMeasure p {ω |
        (∀ x : Fin d → ℝ,
          IsApproxScalar ε (((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x)) ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ∧
        IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A)}).toReal := by
  intro p S
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by
    dsimp only [p, leverageSampleProb]
    exact le_min zero_le_one (div_nonneg (le_trans (leverageScore_nonneg A i) (hτ' i)) hα.le)
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ min_le_left 1 _
  refine ⟨isProbabilityMeasure_bernoulliSampleMeasure hp0 hp1, ?_⟩
  rcases exists_orthonormal_colSpace_basis A with ⟨r, hr, U, hUTU, hsum_vv, hA_to_U, _, htau⟩
  have hzero : ∀ i, p i = 0 → U i = 0 := by
    intro i hpi
    have hτle : τ' i / α ≤ 0 := by
      dsimp only [p, leverageSampleProb] at hpi
      have : min 1 (τ' i / α) = 0 := hpi
      by_cases h1 : 1 ≤ τ' i / α
      · rw [min_eq_left h1] at this; norm_num at this
      · rw [min_eq_right (le_of_not_ge h1)] at this; linarith
    have hτ_nonpos : τ' i ≤ 0 := by
      have := (div_le_iff₀ hα).mp hτle
      linarith
    have hτ0 : leverageScore A i ≤ 0 := le_trans (hτ' i) hτ_nonpos
    have hU0 : U i ⬝ᵥ U i = 0 := le_antisymm (by rw [htau i]; exact hτ0) (by
      rw [← vec_norm_sq_eq_dotProduct]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    ext j
    rw [← vec_norm_sq_eq_dotProduct] at hU0
    have hle := Finset.single_le_sum (f := fun k ↦ U i k ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (U i j)])
  have hbound : ∀ i, p i ≠ 0 → p i ≠ 1 → (U i ⬝ᵥ U i) / p i ≤ α := by
    intro i hp_ne0 hp_ne1
    have hlt1 : τ' i / α < 1 := by
      by_contra hge
      push Not at hge
      apply hp_ne1
      exact min_eq_left hge
    have hpeq : p i = τ' i / α := min_eq_right hlt1.le
    have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hp_ne0)
    have hτi_pos : 0 < τ' i := by
      rw [hpeq] at hpi_pos
      exact (div_pos_iff_of_pos_right hα).mp hpi_pos
    rw [htau i, hpeq, div_div_eq_mul_div, div_le_iff₀ hτi_pos]
    nlinarith [hτ' i]
  have hmc := matrix_chernoff_rank1_bernoulli hp0 hp1 hα hzero hbound hsum_vv hε0 hε1
  rw [bernoulliSampleMeasure_apply_toReal hp0 hp1]
  have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
  have hprob_le : 1 - 2 * (d : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) ≤
      1 - 2 * (r : ℝ) * Real.exp (-ε ^ 2 / (3 * α)) := by
    have : 0 ≤ Real.exp (-ε ^ 2 / (3 * α)) := (Real.exp_pos _).le
    nlinarith
  refine le_trans hprob_le (le_trans hmc ?_)
  classical
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hUgood :
      IsApproxLoewner ε
        (∑ i : Fin n, if ω i then
          (if p i = 0 then 0 else (p i)⁻¹ • Matrix.vecMulVec (U i) (U i)) else 0) 1
  · have hAgood :
        (∀ x : Fin d → ℝ,
          IsApproxScalar ε (((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x)) ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ∧
        IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A) := by
      rw [isApproxLoewner_iff] at hUgood
      have hquad : ∀ x : Fin d → ℝ,
          IsApproxScalar ε (((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x)) ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        intro x
        rcases hA_to_U x with ⟨y, hy⟩
        have hSAx : ((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x) =
            y ⬝ᵥ ((∑ i : Fin n, if ω i then
              (if p i = 0 then 0 else (p i)⁻¹ • Matrix.vecMulVec (U i) (U i)) else 0) *ᵥ y) := by
          have h1 : ((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x) =
              ((S ω * U) *ᵥ y) ⬝ᵥ ((S ω * U) *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy]
          rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
            leverageSampleDiag_quad_eq U p hp0 ω, dotProduct_comm]
        have hAx : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ y := by
          rw [hy, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
            Matrix.one_mulVec, dotProduct_comm]
        rw [hSAx, hAx, isApproxScalar_iff]
        have hlo := (Matrix.le_iff.mp hUgood.1).dotProduct_mulVec_nonneg y
        have hhi := (Matrix.le_iff.mp hUgood.2).dotProduct_mulVec_nonneg y
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      refine ⟨hquad, ?_⟩
      rw [isApproxLoewner_iff]
      have hsymm1 : ((S ω * A)ᵀ * (S ω * A)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have hsymm2 : (Aᵀ * A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      constructor
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hsymm1.sub (hsymm2.smul (IsSelfAdjoint.all (1 - ε))), fun x ↦ ?_⟩
        have hq := (isApproxScalar_iff.mp (hquad x)).1
        have hl1 : x ⬝ᵥ (((S ω * A)ᵀ * (S ω * A)) *ᵥ x) =
            ((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        have hl2 : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hl1, hl2]
        linarith
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(hsymm2.smul (IsSelfAdjoint.all (1 + ε))).sub hsymm1, fun x ↦ ?_⟩
        have hq := (isApproxScalar_iff.mp (hquad x)).2
        have hl1 : x ⬝ᵥ (((S ω * A)ᵀ * (S ω * A)) *ᵥ x) =
            ((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        have hl2 : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hl1, hl2]
        linarith
    simp only [hUgood, ↓reduceIte, Set.mem_ofPred_eq]
    rw [ite_eq_left hAgood]
  · simp only [hUgood, ↓reduceIte]
    split_ifs
    · exact bernoulliWeight_nonneg hp0 hp1 ω
    · exact le_refl 0

/-- **Theorem `thm:leverage-score-sampling` (`main.tex:535-541`)**:
Let `A : Matrix (Fin n) (Fin d) ℝ` (`1 ≤ d`), `τ' i ≥ leverageScore A i`, `ε ∈ (0, 1)`,
`δ ∈ (0, 1)`, `α = ε² / (3 log(2 d / δ))`, and `p i = min(1, τ' i / α)`. For the independent
Bernoulli diagonal rescaling matrix `S(ω)` with `S_{i,i} = 1 / √(p_i)` with probability `p_i` and
`0` otherwise, with probability at least `1 - δ`, simultaneously for all `x : Fin d → ℝ`,
`‖S A x‖₂² = (1 ± ε) ‖A x‖₂²` (equivalently
`IsApproxLoewner ε ((S A)ᵀ * (S A)) (Aᵀ * A)`). -/
theorem leverage_score_sampling {n d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin n) (Fin d) ℝ)
    {τ' : Fin n → ℝ} (hτ' : ∀ i, leverageScore A i ≤ τ' i)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let α : ℝ := leverageSampleAlpha d ε δ
    let p : Fin n → ℝ := leverageSampleProb τ' α
    let S : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ := leverageSampleDiag p
    0 < α ∧
    IsProbabilityMeasure (bernoulliSampleMeasure p) ∧
    1 - δ ≤
      (bernoulliSampleMeasure p {ω |
        (∀ x : Fin d → ℝ,
          IsApproxScalar ε (((S ω * A) *ᵥ x) ⬝ᵥ ((S ω * A) *ᵥ x)) ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ∧
        IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A)}).toReal := by
  intro α p S
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have harg : 1 < 2 * (d : ℝ) / δ := by
    rw [one_lt_div hδ0]; linarith
  have hlog : 0 < Real.log (2 * (d : ℝ) / δ) := Real.log_pos harg
  have hα : 0 < α := div_pos (sq_pos_of_pos hε0) (by positivity)
  have hcore := leverage_score_sampling_core hτ' hα hε0 hε1
  refine ⟨hα, hcore.1, le_trans ?_ hcore.2⟩
  have hexp_eq : -ε ^ 2 / (3 * α) = -Real.log (2 * (d : ℝ) / δ) := by
    dsimp only [α, leverageSampleAlpha]
    field_simp [hε0.ne', hlog.ne']
  rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity)]
  have hsimp : 2 * (d : ℝ) * (2 * (d : ℝ) / δ)⁻¹ = δ := by
    field_simp [hδ0.ne', show (d : ℝ) ≠ 0 by linarith]
  rw [hsimp]

/-- Leverage score sampling with simultaneous high-probability upper bound on the number of
sampled rows: with `α = ε² / (3 log(4 d / δ))`, both `(1 ± ε)` spectral approximation and
`#{i | ω i = true} ≤ 2 (∑ i, τ' i) / α + log(2 / δ)` hold with probability at least `1 - δ`. -/
theorem leverage_score_sampling_with_size {n d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin n) (Fin d) ℝ)
    {τ' : Fin n → ℝ} (hτ' : ∀ i, leverageScore A i ≤ τ' i)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let α : ℝ := leverageSampleAlpha d ε (δ / 2)
    let p : Fin n → ℝ := leverageSampleProb τ' α
    let S : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ := leverageSampleDiag p
    0 < α ∧
    IsProbabilityMeasure (bernoulliSampleMeasure p) ∧
    1 - δ ≤
      (bernoulliSampleMeasure p {ω |
        IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A) ∧
        ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ) ≤
          2 * (∑ i : Fin n, τ' i) / α + Real.log (2 / δ)}).toReal := by
  classical
  intro α p S
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_lt1 : δ / 2 < 1 := by linarith
  have hspec := leverage_score_sampling hd A hτ' hε0 hε1 hδ2_pos hδ2_lt1
  have hα : 0 < α := hspec.1
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦
    le_min zero_le_one (div_nonneg (le_trans (leverageScore_nonneg A i) (hτ' i)) hα.le)
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ min_le_left 1 _
  set T : ℝ := 2 * (∑ i : Fin n, τ' i) / α + Real.log (2 / δ)
  have hsum_p_le : ∑ i : Fin n, p i ≤ (∑ i : Fin n, τ' i) / α := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ min_le_right 1 (τ' i / α)
  have hcard_tail :
      ∑ ω : Fin n → Bool,
        (if T ≤ (Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card
          then bernoulliWeight p ω else 0) ≤ δ / 2 := by
    refine le_trans (bernoulli_card_tail hp0 hp1 T) ?_
    have hexp_le : 2 * (∑ i : Fin n, p i) - T ≤ -Real.log (2 / δ) := by
      dsimp only [T]
      have hmul : 2 * (∑ i : Fin n, τ' i) / α = 2 * ((∑ i : Fin n, τ' i) / α) := by ring
      linarith
    refine le_trans (Real.exp_le_exp.mpr hexp_le) ?_
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0.ne']
    norm_num
  refine ⟨hα, hspec.2.1, ?_⟩
  rw [bernoulliSampleMeasure_apply_toReal hp0 hp1]
  have hspec_sum : 1 - δ / 2 ≤
      ∑ ω : Fin n → Bool,
        if IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A)
        then bernoulliWeight p ω else 0 := by
    have h1 := hspec.2.2
    rw [bernoulliSampleMeasure_apply_toReal hp0 hp1] at h1
    refine le_trans h1 (Finset.sum_le_sum fun ω _ ↦ ?_)
    split_ifs with h1 h2
    · exact le_refl _
    · exact absurd h1.2 h2
    · exact bernoulliWeight_nonneg hp0 hp1 ω
    · exact le_refl 0
  have hunion :
      (∑ ω : Fin n → Bool,
        if IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A)
        then bernoulliWeight p ω else 0) ≤
      (∑ ω : Fin n → Bool,
        if ω ∈ {ω | IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A) ∧
          ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ) ≤ T}
        then bernoulliWeight p ω else 0) +
      (∑ ω : Fin n → Bool,
        if T ≤ (Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card
        then bernoulliWeight p ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nn := bernoulliWeight_nonneg hp0 hp1 ω
    by_cases hlo : IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A)
    · by_cases hsz : ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ) ≤ T
      · simp only [hlo, ↓reduceIte, Set.mem_ofPred_eq, hsz, and_self]
        have : 0 ≤ if T ≤ ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ)
            then bernoulliWeight p ω else 0 := by split_ifs <;> linarith
        linarith
      · have hgt : T ≤ ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ) :=
          le_of_not_ge hsz
        simp only [hlo, hsz, hgt, ↓reduceIte, Set.mem_ofPred_eq, and_false, zero_add, le_refl]
    · simp only [hlo, ↓reduceIte, Set.mem_ofPred_eq, false_and, zero_add]
      split_ifs <;> linarith
  have hbound : 1 - δ ≤
      ∑ ω : Fin n → Bool,
        if ω ∈ {ω | IsApproxLoewner ε ((S ω * A)ᵀ * (S ω * A)) (Aᵀ * A) ∧
          ((Finset.univ.filter (fun i : Fin n ↦ ω i = true)).card : ℝ) ≤ T}
        then bernoulliWeight p ω else 0 := by
    linarith [hspec_sum, hcard_tail, hunion]
  refine le_trans hbound (le_of_eq ?_)
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl

/-! ### Section 4: Uniform subsampling generalized leverage score expectation (CLMMPS 2015) -/

/-- Row-masked matrix keeping only rows `i` with `ω i = true` and zeroing out the rest. -/
def maskRows {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ω : Fin n → Bool) :
    Matrix (Fin n) (Fin d) ℝ :=
  fun i ↦ if ω i then A i else 0

theorem maskRows_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ω : Fin n → Bool) (i : Fin n) :
    maskRows A ω i = if ω i then A i else 0 := by rfl

/-- Adding rows to a matrix can only decrease the leverage score of any retained row. -/
theorem leverageScore_le_maskRows_update {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (ω : Fin n → Bool) (i : Fin n) :
    leverageScore A i ≤ leverageScore (maskRows A (Function.update ω i true)) i := by
  set B : Matrix (Fin n) (Fin d) ℝ := maskRows A (Function.update ω i true)
  rw [leverageScore_eq_sSup A i, leverageScore_eq_sSup B i]
  set SA : Set ℝ :=
    {r : ℝ | ∃ x : Fin d → ℝ, A *ᵥ x ≠ 0 ∧ r = (A *ᵥ x) i ^ 2 / ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))}
  set SB : Set ℝ :=
    {r : ℝ | ∃ x : Fin d → ℝ, B *ᵥ x ≠ 0 ∧ r = (B *ᵥ x) i ^ 2 / ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))}
  have hBi : B i = A i := by simp [B, maskRows]
  have hSB_bdd : BddAbove SB := by
    refine ⟨1, ?_⟩
    rintro t ⟨x, hBx, rfl⟩
    have hden_pos : 0 < (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      have hex : ∃ j : Fin n, (B *ᵥ x) j ≠ 0 := by
        by_contra hall; push Not at hall; exact hBx (funext hall)
      rcases hex with ⟨j0, hj0⟩
      rw [← vec_norm_sq_eq_dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
        ⟨j0, Finset.mem_univ j0, sq_pos_of_ne_zero hj0⟩
    rw [div_le_one hden_pos, ← vec_norm_sq_eq_dotProduct]
    exact Finset.single_le_sum (f := fun j ↦ (B *ᵥ x) j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  by_cases hneA : SA.Nonempty
  · apply csSup_le hneA
    rintro t ⟨x, hAx, rfl⟩
    by_cases hAi : (A *ᵥ x) i = 0
    · rw [hAi, zero_pow (by norm_num : 2 ≠ 0), zero_div]
      rw [← leverageScore_eq_sSup B i]
      exact leverageScore_nonneg B i
    · have hBxi : (B *ᵥ x) i = (A *ᵥ x) i := by simp [Matrix.mulVec, hBi]
      have hBx : B *ᵥ x ≠ 0 := fun h0 ↦ hAi (by rw [← hBxi, h0]; rfl)
      have hdenB_pos : 0 < (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
        rw [← vec_norm_sq_eq_dotProduct]
        exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨i, Finset.mem_univ i, by rw [hBxi]; exact sq_pos_of_ne_zero hAi⟩
      have hden_le : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
        rw [← vec_norm_sq_eq_dotProduct, ← vec_norm_sq_eq_dotProduct]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Matrix.mulVec, B, maskRows]
        split_ifs
        · exact le_refl _
        · simp [sq_nonneg]
      have hle_t : (A *ᵥ x) i ^ 2 / ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤
          (B *ᵥ x) i ^ 2 / ((B *ᵥ x) ⬝ᵥ (B *ᵥ x)) := by
        rw [hBxi]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hdenB_pos hden_le
      exact le_trans hle_t (le_csSup hSB_bdd ⟨x, hBx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hneA, Real.sSup_empty]
    rw [← leverageScore_eq_sSup B i]
    exact leverageScore_nonneg B i

private theorem leverageScore_maskRows_false {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (ω : Fin n → Bool) {i : Fin n} (hω : ω i = false) :
    leverageScore (maskRows A ω) i = 0 := by
  rw [leverageScore_eq_sSup]
  have hrow : maskRows A ω i = 0 := by simp [maskRows, hω]
  set S : Set ℝ :=
    {r : ℝ | ∃ x : Fin d → ℝ, maskRows A ω *ᵥ x ≠ 0 ∧
      r = (maskRows A ω *ᵥ x) i ^ 2 / ((maskRows A ω *ᵥ x) ⬝ᵥ (maskRows A ω *ᵥ x))}
  have hzero : ∀ t ∈ S, t = 0 := by
    rintro t ⟨x, _, rfl⟩
    simp [Matrix.mulVec, hrow]
  by_cases hne : S.Nonempty
  · exact le_antisymm (csSup_le hne fun t ht ↦ (hzero t ht).le)
      (le_csSup_of_le ⟨0, fun t ht ↦ (hzero t ht).le⟩ hne.some_mem (hzero _ hne.some_mem).ge)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private theorem bernoulliExpect_coord_indep {n : ℕ} (q : ℝ) (i : Fin n)
    (g : (Fin n → Bool) → ℝ) (hind : ∀ ω, g (Function.update ω i true) = g ω) :
    bernoulliExpect (fun _ : Fin n ↦ q) (fun ω ↦ if ω i then g ω else 0) =
      q * bernoulliExpect (fun _ : Fin n ↦ q) g := by
  rw [bernoulliExpect_eq, bernoulliExpect_eq]
  let split : (Fin n → Bool) ≃ Bool × ({j : Fin n // j ≠ i} → Bool) :=
    { toFun := fun ω ↦ (ω i, fun j ↦ ω j.1)
      invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ω ↦ by
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨b, f⟩ ↦ by
        ext
        · simp
        · rename_i j; simp [j.2] }
  rw [← Equiv.sum_comp split.symm, ← Equiv.sum_comp split.symm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  have hw_factor : ∀ (b : Bool) (f : {j : Fin n // j ≠ i} → Bool),
      bernoulliWeight (fun _ : Fin n ↦ q) (split.symm (b, f)) =
        (if b then q else 1 - q) *
          ∏ j ∈ Finset.univ.erase i,
            if split.symm (b, f) j then q else 1 - q := by
    intro b f
    rw [bernoulliWeight_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : split.symm (b, f) i = b := by simp [split]
    rw [hi]
  have hw_other : ∀ (f : {j : Fin n // j ≠ i} → Bool),
      ∏ j ∈ Finset.univ.erase i, (if split.symm (true, f) j then q else 1 - q) =
        ∏ j ∈ Finset.univ.erase i, (if split.symm (false, f) j then q else 1 - q) := by
    intro f
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [split, hji]
  have hg_eq : ∀ (f : {j : Fin n // j ≠ i} → Bool),
      g (split.symm (false, f)) = g (split.symm (true, f)) := by
    intro f
    have hupd : Function.update (split.symm (false, f)) i true = split.symm (true, f) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [split]
      · simp [Function.update, split, hji]
    rw [← hind (split.symm (false, f)), hupd]
  have hL :
      (∑ f : {j : Fin n // j ≠ i} → Bool,
        bernoulliWeight (fun _ : Fin n ↦ q) (split.symm (true, f)) *
          if split.symm (true, f) i then g (split.symm (true, f)) else 0) +
      (∑ f : {j : Fin n // j ≠ i} → Bool,
        bernoulliWeight (fun _ : Fin n ↦ q) (split.symm (false, f)) *
          if split.symm (false, f) i then g (split.symm (false, f)) else 0) =
      q * ∑ f : {j : Fin n // j ≠ i} → Bool,
        (∏ j ∈ Finset.univ.erase i, if split.symm (true, f) j then q else 1 - q) *
          g (split.symm (true, f)) := by
    have h1 : ∀ f, split.symm (true, f) i = true := fun f ↦ by simp [split]
    have h2 : ∀ f, split.symm (false, f) i = false := fun f ↦ by simp [split]
    simp_rw [h1, h2]
    simp only [↓reduceIte, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hw_factor true]
    simp only [↓reduceIte, mul_assoc]
    rw [← Finset.mul_sum]
  have hR :
      (∑ f : {j : Fin n // j ≠ i} → Bool,
        bernoulliWeight (fun _ : Fin n ↦ q) (split.symm (true, f)) * g (split.symm (true, f))) +
      (∑ f : {j : Fin n // j ≠ i} → Bool,
        bernoulliWeight (fun _ : Fin n ↦ q) (split.symm (false, f)) * g (split.symm (false, f))) =
      ∑ f : {j : Fin n // j ≠ i} → Bool,
        (∏ j ∈ Finset.univ.erase i, if split.symm (true, f) j then q else 1 - q) *
          g (split.symm (true, f)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hw_factor true, hw_factor false, ← hw_other f, hg_eq f]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hL, hR]

/-- **CLMMPS (2015) Lemma 4**: under uniform independent `q`-subsampling of the rows of any
`A : Matrix (Fin n) (Fin d) ℝ` (`0 < q ≤ 1`), the expected sum of generalized leverage scores
`leverageScore (maskRows A (Function.update ω i true)) i` is at most `d / q`. -/
theorem clmmps_uniform_subset_leverage_expect {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    bernoulliExpect (fun _ : Fin n ↦ q)
      (fun ω ↦ ∑ i : Fin n, leverageScore (maskRows A (Function.update ω i true)) i) ≤
      (d : ℝ) / q := by
  have hswap :
      q * bernoulliExpect (fun _ : Fin n ↦ q)
        (fun ω ↦ ∑ i : Fin n, leverageScore (maskRows A (Function.update ω i true)) i) =
      bernoulliExpect (fun _ : Fin n ↦ q)
        (fun ω ↦ ∑ i : Fin n, leverageScore (maskRows A ω) i) := by
    have hL : bernoulliExpect (fun _ : Fin n ↦ q)
        (fun ω ↦ ∑ i : Fin n, leverageScore (maskRows A (Function.update ω i true)) i) =
        ∑ i : Fin n, bernoulliExpect (fun _ : Fin n ↦ q)
          (fun ω ↦ leverageScore (maskRows A (Function.update ω i true)) i) := by
      simp_rw [bernoulliExpect_eq, Finset.mul_sum]
      exact Finset.sum_comm
    have hR : bernoulliExpect (fun _ : Fin n ↦ q)
        (fun ω ↦ ∑ i : Fin n, leverageScore (maskRows A ω) i) =
        ∑ i : Fin n, bernoulliExpect (fun _ : Fin n ↦ q)
          (fun ω ↦ if ω i then leverageScore (maskRows A (Function.update ω i true)) i else 0) := by
      simp_rw [bernoulliExpect_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 1
      by_cases hω : ω i = true
      · have hupd : Function.update ω i true = ω := by
          ext j; by_cases hji : j = i
          · subst hji; simp [hω]
          · simp [Function.update, hji]
        simp [hω, hupd]
      · have hf : ω i = false := Bool.eq_false_iff.mpr hω
        simp [hf, leverageScore_maskRows_false A ω hf]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (bernoulliExpect_coord_indep q i
      (fun ω ↦ leverageScore (maskRows A (Function.update ω i true)) i) ?_).symm
    intro ω
    simp [Function.update_idem]
  rw [le_div_iff₀' hq0, hswap, bernoulliExpect_eq]
  calc ∑ ω : Fin n → Bool,
        bernoulliWeight (fun _ : Fin n ↦ q) ω * ∑ i : Fin n, leverageScore (maskRows A ω) i
      ≤ ∑ ω : Fin n → Bool, bernoulliWeight (fun _ : Fin n ↦ q) ω * (d : ℝ) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (sum_leverageScore_le (maskRows A ω))
          (bernoulliWeight_nonneg (fun _ ↦ hq0.le) (fun _ ↦ hq1) ω)
    _ = (∑ ω : Fin n → Bool, bernoulliWeight (fun _ : Fin n ↦ q) ω) * (d : ℝ) := by
        rw [Finset.sum_mul]
    _ = (d : ℝ) := by rw [sum_bernoulliWeight, one_mul]

end Papers.arxiv_2501_01801

end
