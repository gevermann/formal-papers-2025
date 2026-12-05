/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.ErrataRankZeroBase
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Fixed-Moment Algebraic, Covariance, and Score-Law Lemmas (`arXiv:2507.01167v1`)

Develops the linear decomposition, HAC covariance bounds, mean Jacobian, stacked score-Gaussian
law, and `L²` / measurability lemmas for `fixedPolyMoment` on `GaussSeqSpace := ℕ → Fin 4 → ℝ`
under `gaussSeqMeasure m` (valid uniformly across all mean-Jacobian regimes `m : ℝ`).

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697).

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section FixedPolyMoments

/-- Entrywise absolute value bound `|M i j| ≤ ‖M‖` for L2-operator norm on matrices. -/
theorem abs_entry_le_l2_opNorm_rz {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single j 1)
  have hev : (M *ᵥ ej.ofLp) i = M i j := by
    simp [ej, Matrix.mulVec, dotProduct]
  have h1 : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    simpa [hev, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)) i
  have h2 : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have h3 : ‖ej‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ej]
  exact h1.trans (h2.trans_eq (by rw [h3, mul_one]))

/-- Second-moment matrix of coordinates under `stdGaussian` on
`EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))` equals the identity matrix. -/
theorem integral_mul_coord_stdGaussian_fixed
    (idx₁ idx₂ : Fin 2 ⊕ (Fin 1 × Fin 2)) :
    ∫ z : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2)), z idx₁ * z idx₂ ∂
      stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))) =
      (1 : Matrix (Fin 2 ⊕ (Fin 1 × Fin 2)) (Fin 2 ⊕ (Fin 1 × Fin 2)) ℝ) idx₁ idx₂ := by
  let e : (Fin 2 ⊕ (Fin 1 × Fin 2)) → Fin 4 := fun idx ↦ match idx with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (0, 0) => 2
    | Sum.inr (0, 1) => 3
  have he_eq : ∀ x idx, gaussToStacked x idx = x (e idx) := fun x idx ↦ by
    rcases idx with i | ⟨j, i⟩ <;> [fin_cases i; (rw [Subsingleton.elim j 0]; fin_cases i)] <;> rfl
  have he_inj : Function.Injective e := fun a b hab ↦ by
    rcases a with i₁ | ⟨j₁, i₁⟩ <;> rcases b with i₂ | ⟨j₂, i₂⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [e]
    · rw [Subsingleton.elim j₂ 0] at hab ⊢; fin_cases i₁ <;> fin_cases i₂ <;> simp [e] at hab
    · rw [Subsingleton.elim j₁ 0] at hab ⊢; fin_cases i₁ <;> fin_cases i₂ <;> simp [e] at hab
    · rw [Subsingleton.elim j₁ 0, Subsingleton.elim j₂ 0] at hab ⊢
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [e]
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2)) ↦ z idx₁ * z idx₂) :=
    ((EuclideanSpace.proj idx₁).continuous.mul (EuclideanSpace.proj idx₂).continuous).measurable
  rw [← hasLaw_gaussToStacked.map_eq,
    integral_map hasLaw_gaussToStacked.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he_eq]
  change ∫ x : Fin 4 → ℝ, x (e idx₁) * x (e idx₂) ∂gaussStepMeasure 0 = _
  rw [integral_mul_coord_gaussStep0 (e idx₁) (e idx₂), Matrix.one_apply]
  congr 1; exact propext he_inj.eq_iff

/-- Linear coefficient matrix `L(γ)` for `fixedPolyMoment`:
`fixedPolyMoment x β γ = L(γ) *ᵥ (x - gaussMean m) + w(m, β, γ)`. -/
@[expose] def fixedPolyMat (γ : Fin 1 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, γ 0, 0], ![0, 1, 0, γ 0]]

theorem fixedPolyMat_def (γ : Fin 1 → ℝ) :
    fixedPolyMat γ = Matrix.of ![![1, 0, γ 0, 0], ![0, 1, 0, γ 0]] := rfl

/-- Offset vector `w(m, β, γ) = ![-β 0 + m * γ 0 + (γ 0)^2, 0]` for `fixedPolyMoment`. -/
@[expose] def fixedPolyOffset (m : ℝ) (β γ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![-β 0 + m * γ 0 + (γ 0) ^ 2, 0]

theorem fixedPolyOffset_def (m : ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyOffset m β γ = ![-β 0 + m * γ 0 + (γ 0) ^ 2, 0] := rfl

@[simp]
theorem fixedPolyOffset_zero (m : ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyOffset m β γ 0 = -β 0 + m * γ 0 + (γ 0) ^ 2 := rfl

@[simp]
theorem fixedPolyOffset_one (m : ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyOffset m β γ 1 = 0 := rfl

theorem fixedPolyMoment_eq_linear (m : ℝ) (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMoment x β γ =
      fixedPolyMat γ *ᵥ (fun i ↦ x i - gaussMean m i) + fixedPolyOffset m β γ := by
  ext i; fin_cases i
  · simp [fixedPolyMat, fixedPolyOffset, dotProduct, Fin.sum_univ_four, gaussMean_def]; ring
  · simp [fixedPolyMat, fixedPolyOffset, dotProduct, Fin.sum_univ_four, gaussMean_def]

theorem empiricalMoment_fixedPoly_eq (m : ℝ) {n : ℕ} (hn : 1 ≤ n) (β γ : Fin 1 → ℝ)
    (ω : GaussSeqSpace) :
    empiricalMoment (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω =
      fixedPolyMat γ *ᵥ zBar m n ω + fixedPolyOffset m β γ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : (Finset.Icc 1 n).card = n := by simp
  ext i
  simp only [empiricalMoment_apply, Pi.add_apply, Matrix.mulVec, dotProduct, zBar_def]
  have hterm : ∀ t : ℕ, fixedPolyMoment (ω t) β γ i =
      (∑ j : Fin 4, fixedPolyMat γ i j * (ω t j - gaussMean m j)) + fixedPolyOffset m β γ i :=
    fun t ↦ congrFun (fixedPolyMoment_eq_linear m (ω t) β γ) i
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne']
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem hacLongRunVar_fixedPoly_eq (m : ℝ) {n : ℕ} (hn : 1 ≤ n) (β γ : Fin 1 → ℝ)
    (ω : GaussSeqSpace) (i j : Fin 2) :
    hacLongRunVar truncatedKernel
        (fun _ ↦ 1) (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω i j =
      (fixedPolyMat γ * sampleSecondMom m n ω * (fixedPolyMat γ)ᵀ) i j +
        (fixedPolyMat γ *ᵥ zBar m n ω) i * fixedPolyOffset m β γ j +
        fixedPolyOffset m β γ i * (fixedPolyMat γ *ᵥ zBar m n ω) j +
        fixedPolyOffset m β γ i * fixedPolyOffset m β γ j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [hacLongRunVar_apply]
  simp_rw [mul_assoc, sum_truncatedKernel_diag_rz]
  have hlin : ∀ t, fixedPolyMoment (ω t) β γ =
      fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k) + fixedPolyOffset m β γ :=
    fun t ↦ fixedPolyMoment_eq_linear m (ω t) β γ
  have hmat : (fixedPolyMat γ * sampleSecondMom m n ω * (fixedPolyMat γ)ᵀ) i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) i *
          (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleSecondMom_def, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have hz_eq : ∀ r : Fin 2, (fixedPolyMat γ *ᵥ zBar m n ω) r =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, zBar_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp : ∀ t ∈ Finset.Icc 1 n, fixedPolyMoment (ω t) β γ i * fixedPolyMoment (ω t) β γ j =
      (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) i *
        (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) j +
      (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) i * fixedPolyOffset m β γ j +
      fixedPolyOffset m β γ i * (fixedPolyMat γ *ᵥ (fun k ↦ ω t k - gaussMean m k)) j +
      fixedPolyOffset m β γ i * fixedPolyOffset m β γ j := fun t _ ↦ by
    rw [hlin t]; simp only [Pi.add_apply]; ring
  rw [Finset.sum_congr rfl hexp]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    hcard, nsmul_eq_mul]
  rw [mul_add, mul_add, mul_add, hmat, hz_eq i, hz_eq j]
  field_simp [hn_pos.ne']

private lemma quadForm_hacLongRunVar_fixedPoly_eq (m : ℝ) (n : ℕ) (β γ : Fin 1 → ℝ)
    (ω : GaussSeqSpace) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (((fixedPolyMat γ)ᵀ *ᵥ v) ⬝ᵥ (fun k ↦ ω t k - gaussMean m k) +
          v ⬝ᵥ fixedPolyOffset m β γ) ^ 2 := by
  have hquad_sum : v ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
        (∑ i : Fin 2, v i * fixedPolyMoment (ω t) β γ i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hacLongRunVar_apply]
    simp_rw [mul_assoc, sum_truncatedKernel_diag_rz]
    simp only [sq, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_sum]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ congrArg (· ^ 2) ?_)
  have hlin := fun i ↦ congrFun (fixedPolyMoment_eq_linear m (ω t) β γ) i
  simp_rw [hlin, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_dot_sq_eq_quadForm_sampleSecondMom (m : ℝ) (n : ℕ) (ω : GaussSeqSpace)
    (u : Fin 4 → ℝ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (u ⬝ᵥ fun k ↦ ω t k - gaussMean m k) ^ 2 =
      u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, sampleSecondMom_def, Matrix.of_apply, sq,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring

theorem hacLongRunVar_fixedPoly_posSemidef (n : ℕ) (β γ : Fin 1 → ℝ)
    (ω : GaussSeqSpace) :
    (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω).PosSemidef := by
  have hherm : (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω).IsHermitian :=
    hacLongRunVar_isHermitian_of_even truncatedKernel_isStandardHACKernel.2.2.1 _ _ _ _ _ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [star_trivial, quadForm_hacLongRunVar_fixedPoly_eq 0]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniform lower quadratic bound `1 / 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Ω̂ *ᵥ v)` valid for ALL `m`, `β`,
and `γ` on `{‖sampleSecondMom m n ω - 1‖ ≤ 1 / 4 ∧ ‖zBar m n ω‖ ≤ 1 / 4}`. -/
theorem hacLongRunVar_fixedPoly_quadForm_ge (m : ℝ) {n : ℕ} (hn : 1 ≤ n) (β γ : Fin 1 → ℝ)
    {ω : GaussSeqSpace} (hM : ‖sampleSecondMom m n ω - 1‖ ≤ 1 / 4)
    (hz : ‖zBar m n ω‖ ≤ 1 / 4) (v : Fin 2 → ℝ) :
    1 / 2 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1)
        (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω *ᵥ v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : (Finset.Icc 1 n).card = n := by simp
  let u : Fin 4 → ℝ := (fixedPolyMat γ)ᵀ *ᵥ v
  let b : ℝ := v ⬝ᵥ fixedPolyOffset m β γ
  let a : ℕ → ℝ := fun t ↦ u ⬝ᵥ (fun k ↦ ω t k - gaussMean m k)
  let aBar : ℝ := u ⬝ᵥ zBar m n ω
  have ha_sum : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, a t = aBar := by
    simp only [a, aBar, dotProduct, zBar_def]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hquad_exp : v ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω *ᵥ v) =
      (u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) - aBar ^ 2) + (aBar + b) ^ 2 := by
    have h1 := quadForm_hacLongRunVar_fixedPoly_eq m n β γ ω v
    have h2 := sum_dot_sq_eq_quadForm_sampleSecondMom m n ω u
    have h3 : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 =
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t) ^ 2 - aBar ^ 2) + (aBar + b) ^ 2 := by
      have hexp : ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 =
          (∑ t ∈ Finset.Icc 1 n, (a t) ^ 2) + 2 * b * ∑ t ∈ Finset.Icc 1 n, a t +
            (n : ℝ) * b ^ 2 := by
        simp_rw [show ∀ t, (a t + b) ^ 2 = (a t) ^ 2 + 2 * b * a t + b ^ 2 from fun _ ↦ by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hexp, mul_add, mul_add, show (n : ℝ)⁻¹ * (2 * b * ∑ t ∈ Finset.Icc 1 n, a t) =
          2 * b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, a t) by ring, ha_sum,
        inv_mul_cancel_left₀ hn_pos.ne']
      ring
    change _ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 at h1
    change (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t) ^ 2 = u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) at h2
    rw [h1, h3, h2]
  have hM_low : (3 / 4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) := by
    let Δ := sampleSecondMom m n ω - 1
    let uLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm u
    let ΔuLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm (Δ *ᵥ u)
    have hinner : u ⬝ᵥ (Δ *ᵥ u) = ⟪uLp, ΔuLp⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [uLp, ΔuLp, dotProduct, mul_comm]
    have hnorm_sq : ‖uLp‖ * ‖uLp‖ = u ⬝ᵥ u := by
      calc ‖uLp‖ * ‖uLp‖ = ‖uLp‖ ^ 2 := (pow_two _).symm
        _ = ∑ k, ‖uLp k‖ ^ 2 := EuclideanSpace.norm_sq_eq uLp
        _ = u ⬝ᵥ u := by simp [uLp, dotProduct, Real.norm_eq_abs, sq]
    have hΔ_bound : |u ⬝ᵥ (Δ *ᵥ u)| ≤ 1 / 4 * (u ⬝ᵥ u) := by
      calc |u ⬝ᵥ (Δ *ᵥ u)| = |⟪uLp, ΔuLp⟫_ℝ| := by rw [hinner]
        _ ≤ ‖uLp‖ * ‖ΔuLp‖ := abs_real_inner_le_norm uLp ΔuLp
        _ ≤ ‖uLp‖ * (‖Δ‖ * ‖uLp‖) :=
            mul_le_mul_of_nonneg_left (Δ.l2_opNorm_mulVec uLp) (norm_nonneg _)
        _ = ‖Δ‖ * (u ⬝ᵥ u) := by rw [← hnorm_sq]; ring
        _ ≤ 1 / 4 * (u ⬝ᵥ u) :=
            mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hsplit : u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) = u ⬝ᵥ u + u ⬝ᵥ (Δ *ᵥ u) := by
      calc u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) = u ⬝ᵥ ((1 + Δ) *ᵥ u) := by simp [Δ]
        _ = u ⬝ᵥ (1 *ᵥ u + Δ *ᵥ u) := by rw [Matrix.add_mulVec]
        _ = u ⬝ᵥ u + u ⬝ᵥ (Δ *ᵥ u) := by rw [Matrix.one_mulVec, dotProduct_add]
    linarith [(abs_le.mp hΔ_bound).1]
  have haBar_sq : aBar ^ 2 ≤ (1 / 4 : ℝ) * (u ⬝ᵥ u) := by
    let uLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm u
    let zLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm (zBar m n ω)
    have hinner : aBar = ⟪zLp, uLp⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [aBar, uLp, zLp, dotProduct]
    have hu_sq : ‖uLp‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [uLp, dotProduct, Real.norm_eq_abs, sq]
    have hz_sq : ‖zLp‖ ^ 2 ≤ 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin 4, ‖zLp k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := fun k ↦ by
        have hk : |zBar m n ω k| ≤ 1 / 4 :=
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (zBar m n ω) k :
            |zBar m n ω k| ≤ ‖zBar m n ω‖).trans hz
        simpa [zLp, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk 2
      calc ∑ k : Fin 4, ‖zLp k‖ ^ 2 ≤ ∑ _k : Fin 4, (1 / 4 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = 1 / 4 := by simp; norm_num
    have hcs : aBar ^ 2 ≤ ‖zLp‖ ^ 2 * ‖uLp‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm zLp uLp
      rw [← hinner] at h1
      calc aBar ^ 2 = |aBar| ^ 2 := (sq_abs aBar).symm
        _ ≤ (‖zLp‖ * ‖uLp‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖zLp‖ ^ 2 * ‖uLp‖ ^ 2 := by ring
    rw [hu_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hz_sq
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
  have hu_ge : v ⬝ᵥ v ≤ u ⬝ᵥ u := by
    have hu_eq : u ⬝ᵥ u = (1 + (γ 0) ^ 2) * (v ⬝ᵥ v) := by
      simp [u, dotProduct, Matrix.mulVec, fixedPolyMat,
        Fin.sum_univ_four, Fin.sum_univ_two]; ring
    rw [hu_eq]
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith [sq_nonneg (γ 0)]
  nlinarith [sq_nonneg (aBar + b)]

theorem hacLongRunVar_fixedPoly_posDef (m : ℝ) {n : ℕ} (hn : 1 ≤ n) (β γ : Fin 1 → ℝ)
    {ω : GaussSeqSpace} (hM : ‖sampleSecondMom m n ω - 1‖ ≤ 1 / 4)
    (hz : ‖zBar m n ω‖ ≤ 1 / 4) :
    (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω).PosDef := by
  have hherm : (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω).IsHermitian :=
    hacLongRunVar_isHermitian_of_even truncatedKernel_isStandardHACKernel.2.2.1 _ _ _ _ _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  have hv_pos : 0 < v ⬝ᵥ v := Matrix.dotProduct_self_star_pos_iff.mpr hv
  simpa only [star_trivial] using
    lt_of_lt_of_le (by positivity) (hacLongRunVar_fixedPoly_quadForm_ge m hn β γ hM hz v)

/-- Uniform lower quadratic bound on `hacLongRunVar` for `|γ 0| ≤ 1` and `‖M₂ - 1‖ ≤ 1 / 4`. -/
theorem hacLongRunVar_fixedPoly_quadForm_le (m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {β γ : Fin 1 → ℝ} {ω : GaussSeqSpace} (hM : ‖sampleSecondMom m n ω - 1‖ ≤ 1 / 4)
    (hγ : |γ 0| ≤ 1) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω *ᵥ v) ≤
      (5 + 2 * (fixedPolyOffset m β γ 0) ^ 2) * (v ⬝ᵥ v) := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u : Fin 4 → ℝ := (fixedPolyMat γ)ᵀ *ᵥ v
  let b : ℝ := v ⬝ᵥ fixedPolyOffset m β γ
  let a : ℕ → ℝ := fun t ↦ u ⬝ᵥ (fun k ↦ ω t k - gaussMean m k)
  have h1 := quadForm_hacLongRunVar_fixedPoly_eq m n β γ ω v
  have h2 := sum_dot_sq_eq_quadForm_sampleSecondMom m n ω u
  have hM_up : u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) ≤ (5 / 4 : ℝ) * (u ⬝ᵥ u) := by
    let Δ := sampleSecondMom m n ω - 1
    let uLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm u
    let ΔuLp : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm (Δ *ᵥ u)
    have hinner : u ⬝ᵥ (Δ *ᵥ u) = ⟪uLp, ΔuLp⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [uLp, ΔuLp, dotProduct, mul_comm]
    have hnorm_sq : ‖uLp‖ * ‖uLp‖ = u ⬝ᵥ u := by
      calc ‖uLp‖ * ‖uLp‖ = ‖uLp‖ ^ 2 := (pow_two _).symm
        _ = ∑ k, ‖uLp k‖ ^ 2 := EuclideanSpace.norm_sq_eq uLp
        _ = u ⬝ᵥ u := by simp [uLp, dotProduct, Real.norm_eq_abs, sq]
    have hΔ_bound : u ⬝ᵥ (Δ *ᵥ u) ≤ 1 / 4 * (u ⬝ᵥ u) := by
      calc u ⬝ᵥ (Δ *ᵥ u) ≤ |⟪uLp, ΔuLp⟫_ℝ| := hinner ▸ le_abs_self _
        _ ≤ ‖uLp‖ * ‖ΔuLp‖ := abs_real_inner_le_norm uLp ΔuLp
        _ ≤ ‖uLp‖ * (‖Δ‖ * ‖uLp‖) :=
            mul_le_mul_of_nonneg_left (Δ.l2_opNorm_mulVec uLp) (norm_nonneg _)
        _ = ‖Δ‖ * (u ⬝ᵥ u) := by rw [← hnorm_sq]; ring
        _ ≤ 1 / 4 * (u ⬝ᵥ u) :=
            mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hsplit : u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) = u ⬝ᵥ u + u ⬝ᵥ (Δ *ᵥ u) := by
      calc u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) = u ⬝ᵥ ((1 + Δ) *ᵥ u) := by simp [Δ]
        _ = u ⬝ᵥ (1 *ᵥ u + Δ *ᵥ u) := by rw [Matrix.add_mulVec]
        _ = u ⬝ᵥ u + u ⬝ᵥ (Δ *ᵥ u) := by rw [Matrix.one_mulVec, dotProduct_add]
    linarith
  have hu_le : u ⬝ᵥ u ≤ 2 * (v ⬝ᵥ v) := by
    have hu_eq : u ⬝ᵥ u = (1 + (γ 0) ^ 2) * (v ⬝ᵥ v) := by
      simp [u, dotProduct, Matrix.mulVec, fixedPolyMat,
        Fin.sum_univ_four, Fin.sum_univ_two]; ring
    have hγ2 : (γ 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (γ 0)]
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [hu_eq]; nlinarith
  have hb_sq : b ^ 2 ≤ (fixedPolyOffset m β γ 0) ^ 2 * (v ⬝ᵥ v) := by
    have hb_eq : b = v 0 * fixedPolyOffset m β γ 0 := by
      simp [b, fixedPolyOffset]
    have hv0 : (v 0) ^ 2 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, Fin.sum_univ_two, sq]; linarith [sq_nonneg (v 1)]
    rw [hb_eq, mul_pow]
    exact (mul_le_mul_of_nonneg_right hv0 (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hsum_le : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 ≤
      2 * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t) ^ 2) + 2 * b ^ 2 := by
    have hpt : ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 n, (2 * (a t) ^ 2 + 2 * b ^ 2) :=
      Finset.sum_le_sum fun t _ ↦ by nlinarith [sq_nonneg (a t - b)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul] at hpt
    have hmul := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, ← mul_assoc (n : ℝ)⁻¹, show (n : ℝ)⁻¹ * ((n : ℝ) * (2 * b ^ 2)) =
        2 * b ^ 2 by field_simp [hn_pos.ne']] at hmul
    linarith
  change _ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t + b) ^ 2 at h1
  change (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (a t) ^ 2 = u ⬝ᵥ (sampleSecondMom m n ω *ᵥ u) at h2
  rw [h1]; linarith [hsum_le, h2, hM_up, hu_le, hb_sq]

/-- Explicit operator-norm bound on `hacLongRunVar - 1` for `fixedPolyMoment`. -/
theorem hacLongRunVar_fixedPoly_sub_one_norm_le {m : ℝ} (hm : |m| ≤ 2) {n : ℕ} (hn : 1 ≤ n)
    (β : Fin 1 → ℝ) {γ : Fin 1 → ℝ} (hγ : |γ 0| ≤ 1)
    (ω : GaussSeqSpace) :
    ‖hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω - 1‖ ≤
      2 * (γ 0) ^ 2 + 8 * ‖sampleSecondMom m n ω - 1‖ +
        8 * ‖zBar m n ω‖ * (|β 0| + 3 * |γ 0|) + 2 * (|β 0| + 3 * |γ 0|) ^ 2 := by
  let L := fixedPolyMat γ
  let w := fixedPolyOffset m β γ
  let z := zBar m n ω
  let Δ := sampleSecondMom m n ω - 1
  have hL_norm : ‖L‖ ≤ 2 * Real.sqrt 2 := by
    have hrect := rect_opNorm_le_of_entry_le_rz (A := L) zero_le_one fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [L, fixedPolyMat, Real.norm_eq_abs, hγ]
    have h4 : Real.sqrt (Fintype.card (Fin 4)) = 2 := by
      simp [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [h4, Fintype.card_fin, Nat.cast_two] at hrect
    linarith
  have hLΔL : ‖L * Δ * Lᵀ‖ ≤ 8 * ‖Δ‖ := by
    have hLT : ‖Lᵀ‖ = ‖L‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose L
    have hL2 : ‖L‖ ^ 2 ≤ 8 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg L) hL_norm 2
      rw [mul_pow, Real.sq_sqrt zero_le_two] at h1
      linarith
    calc ‖L * Δ * Lᵀ‖ ≤ ‖L * Δ‖ * ‖Lᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖Δ‖) * ‖Lᵀ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖L‖ ^ 2 * ‖Δ‖ := by rw [hLT]; ring
      _ ≤ 8 * ‖Δ‖ := mul_le_mul_of_nonneg_right hL2 (norm_nonneg _)
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    ((L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
      (L *ᵥ z) i * w j + w i * (L *ᵥ z) j + w i * w j
  have hsplit : hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β' γ' ω' ↦ fixedPolyMoment (ω' t) β' γ') n β γ ω - 1 = L * Δ * Lᵀ + Rmat := by
    ext i j
    have hM : sampleSecondMom m n ω = 1 + Δ := by simp [Δ]
    rw [Matrix.sub_apply, hacLongRunVar_fixedPoly_eq m hn β γ ω i j, hM, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Rmat, Matrix.of_apply, L, w, z]
    ring
  have hLz : ∀ i : Fin 2, |(L *ᵥ z) i| ≤ 2 * ‖z‖ := fun i ↦ by
    have hk : ∀ k : Fin 4, |z k| ≤ ‖z‖ := fun k ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm z k
    fin_cases i
    · have h0 : (L *ᵥ z) 0 = z 0 + γ 0 * z 2 := by
        simp [L, fixedPolyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change |(L *ᵥ z) 0| ≤ 2 * ‖z‖
      rw [h0]
      calc |z 0 + γ 0 * z 2| ≤ |z 0| + |γ 0| * |z 2| := by
            have := abs_add_le (z 0) (γ 0 * z 2); rwa [abs_mul] at this
        _ ≤ ‖z‖ + 1 * ‖z‖ :=
            add_le_add (hk _) (mul_le_mul hγ (hk _) (abs_nonneg _) zero_le_one)
        _ = 2 * ‖z‖ := by ring
    · have h1 : (L *ᵥ z) 1 = z 1 + γ 0 * z 3 := by
        simp [L, fixedPolyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change |(L *ᵥ z) 1| ≤ 2 * ‖z‖
      rw [h1]
      calc |z 1 + γ 0 * z 3| ≤ |z 1| + |γ 0| * |z 3| := by
            have := abs_add_le (z 1) (γ 0 * z 3); rwa [abs_mul] at this
        _ ≤ ‖z‖ + 1 * ‖z‖ :=
            add_le_add (hk _) (mul_le_mul hγ (hk _) (abs_nonneg _) zero_le_one)
        _ = 2 * ‖z‖ := by ring
  have hw_le : ∀ i : Fin 2, |w i| ≤ |β 0| + 3 * |γ 0| := fun i ↦ by
    fin_cases i
    · have hmg : |m * γ 0| ≤ 2 * |γ 0| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
      have hg2 : |(γ 0) ^ 2| ≤ |γ 0| := by
        rw [abs_pow]; nlinarith [abs_nonneg (γ 0)]
      dsimp [w, fixedPolyOffset]
      calc |-β 0 + m * γ 0 + (γ 0) ^ 2| ≤ |-β 0 + m * γ 0| + |(γ 0) ^ 2| := abs_add_le _ _
        _ ≤ (|-β 0| + |m * γ 0|) + |γ 0| := add_le_add (abs_add_le _ _) hg2
        _ = |β 0| + |m * γ 0| + |γ 0| := by rw [abs_neg]
        _ ≤ |β 0| + 3 * |γ 0| := by linarith
    · change |w 1| ≤ |β 0| + 3 * |γ 0|
      dsimp [w, fixedPolyOffset]
      rw [abs_zero]; positivity
  have hLL_le : ∀ i j : Fin 2, |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ (γ 0) ^ 2 :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j
      · have h00 : (L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (γ 0) ^ 2 := by
          rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
          simp [L, fixedPolyMat]
          ring
        change |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ≤ (γ 0) ^ 2
        rw [h00, abs_sq]
      · have h01 : (L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
          rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
          simp_rw [Matrix.transpose_apply]
          simp [L, fixedPolyMat]
        change |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1| ≤ (γ 0) ^ 2
        rw [h01, abs_zero]; positivity
      · have h10 : (L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
          rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
          simp_rw [Matrix.transpose_apply]
          simp [L, fixedPolyMat]
        change |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0| ≤ (γ 0) ^ 2
        rw [h10, abs_zero]; positivity
      · have h11 : (L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (γ 0) ^ 2 := by
          rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
          simp [L, fixedPolyMat]
          ring
        change |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1| ≤ (γ 0) ^ 2
        rw [h11, abs_sq]
  have hR_bound : ‖Rmat‖ ≤ 2 * (γ 0) ^ 2 + 8 * ‖z‖ * (|β 0| + 3 * |γ 0|) +
      2 * (|β 0| + 3 * |γ 0|) ^ 2 := by
    let B : ℝ := (γ 0) ^ 2 + 4 * ‖z‖ * (|β 0| + 3 * |γ 0|) + (|β 0| + 3 * |γ 0|) ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hrect := rect_opNorm_le_of_entry_le_rz (A := Rmat) hB_nn fun i j ↦ by
      dsimp only [Rmat]; rw [Matrix.of_apply, Real.norm_eq_abs]
      have h1 : |((L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
            (L *ᵥ z) i * w j + w i * (L *ᵥ z) j + w i * w j| ≤
          |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j| +
            |(L *ᵥ z) i| * |w j| + |w i| * |(L *ᵥ z) j| + |w i| * |w j| := by
        calc _ ≤ |((L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
              (L *ᵥ z) i * w j + w i * (L *ᵥ z) j| + |w i * w j| := abs_add_le _ _
          _ ≤ (|((L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j) + (L *ᵥ z) i * w j| +
              |w i * (L *ᵥ z) j|) + |w i * w j| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j| + |(L *ᵥ z) i * w j|) +
              |w i * (L *ᵥ z) j|) + |w i * w j| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ = |(L * Lᵀ - 1 : Matrix (Fin 2) (Fin 2) ℝ) i j| +
              |(L *ᵥ z) i| * |w j| + |w i| * |(L *ᵥ z) j| + |w i| * |w j| := by
              simp only [abs_mul]
      have h2 : |(L *ᵥ z) i| * |w j| ≤ (2 * ‖z‖) * (|β 0| + 3 * |γ 0|) :=
        mul_le_mul (hLz i) (hw_le j) (abs_nonneg _) (by positivity)
      have h3 : |w i| * |(L *ᵥ z) j| ≤ (|β 0| + 3 * |γ 0|) * (2 * ‖z‖) :=
        mul_le_mul (hw_le i) (hLz j) (abs_nonneg _) (by positivity)
      have h4 : |w i| * |w j| ≤ (|β 0| + 3 * |γ 0|) ^ 2 := by
        rw [sq]; exact mul_le_mul (hw_le i) (hw_le j) (abs_nonneg _) (by positivity)
      linarith [hLL_le i j]
    have hsqrt2 : Real.sqrt (Fintype.card (Fin 2)) * B * Real.sqrt (Fintype.card (Fin 2)) =
        2 * B := by
      simp only [Fintype.card_fin, Nat.cast_two]
      rw [mul_right_comm, Real.mul_self_sqrt zero_le_two]
    exact (hrect.trans_eq hsqrt2).trans_eq (by dsimp [B]; ring)
  rw [hsplit]
  calc ‖L * Δ * Lᵀ + Rmat‖ ≤ ‖L * Δ * Lᵀ‖ + ‖Rmat‖ := norm_add_le _ _
    _ ≤ 8 * ‖Δ‖ + (2 * (γ 0) ^ 2 + 8 * ‖z‖ * (|β 0| + 3 * |γ 0|) +
          2 * (|β 0| + 3 * |γ 0|) ^ 2) := add_le_add hLΔL hR_bound
    _ = _ := by ring

theorem piGamma_fixedPoly_eq (m : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    piGamma (gaussSeqMeasure m) (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ)
      (fun _ ↦ 0) (fun _ ↦ 0) n = meanJacMatrix m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : (Finset.Icc 1 n).card = n := by simp
  ext i j
  rw [Subsingleton.elim j 0, piGamma_def, Matrix.of_apply]
  fin_cases i
  · change (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
      (∫ ω : GaussSeqSpace, fixedPolyMomentJac (ω t) 0 0 0 0 ∂gaussSeqMeasure m) =
      meanJacMatrix m 0 0
    have hterm : ∀ t : ℕ,
        (∫ ω : GaussSeqSpace, fixedPolyMomentJac (ω t) 0 0 0 0 ∂gaussSeqMeasure m) = m :=
      fun t ↦ by
        rw [show (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0 0 0) = fun ω ↦ ω t 2 by
          ext ω; simp [fixedPolyMomentJac_zero]]
        simpa [gaussMean_def] using integral_eval_gaussSeq m t 2
    simp_rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    rfl
  · change (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n,
      (∫ ω : GaussSeqSpace, fixedPolyMomentJac (ω t) 0 0 1 0 ∂gaussSeqMeasure m) =
      meanJacMatrix m 1 0
    have hterm : ∀ t : ℕ,
        (∫ ω : GaussSeqSpace, fixedPolyMomentJac (ω t) 0 0 1 0 ∂gaussSeqMeasure m) = 0 :=
      fun t ↦ by
        simp only [fixedPolyMomentJac_one]
        simpa [gaussMean_def] using integral_eval_gaussSeq m t 3
    simp_rw [hterm, Finset.sum_const_zero, mul_zero]
    rfl

theorem hasLaw_stackedScoreSum_fixedPoly (m_seq : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (stackedScoreSum (fun k ↦ gaussSeqMeasure (m_seq k))
        (fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ)
        (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ) (fun _ ↦ 0) (fun _ ↦ 0) n)
      (stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))))
      (gaussSeqMeasure (m_seq n)) := by
  let scale : GaussSeqSpace → Fin 4 → ℝ :=
    fun ω i ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i
  have hpi : piGamma (gaussSeqMeasure (m_seq n))
      (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ) 0 0 n = meanJacMatrix (m_seq n) :=
    piGamma_fixedPoly_eq (m_seq n) hn
  have hcomp : stackedScoreSum (fun k ↦ gaussSeqMeasure (m_seq k))
      (fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ)
      (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ) (fun _ ↦ 0) (fun _ ↦ 0) n =
      (gaussToStacked ∘ scale) ∘ centerGaussSeq (m_seq n) := by
    ext ω idx
    rcases idx with i | ⟨j, i⟩
    · fin_cases i
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, fixedPolyMoment (ω t) 0 0 0 =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, (ω t 0 - gaussMean (m_seq n) 0)
        simp [fixedPolyMoment_zero]
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, fixedPolyMoment (ω t) 0 0 1 =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, (ω t 1 - gaussMean (m_seq n) 1)
        simp [fixedPolyMoment_one]
    · rw [Subsingleton.elim j 0]
      fin_cases i
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n,
            (fixedPolyMomentJac (ω t) 0 0 0 0 -
              piGamma (gaussSeqMeasure (m_seq n)) (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ)
                0 0 n 0 0) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, (ω t 2 - gaussMean (m_seq n) 2)
        rw [hpi]
        simp [fixedPolyMomentJac_zero, meanJacMatrix_def]
      · change (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n,
            (fixedPolyMomentJac (ω t) 0 0 1 0 -
              piGamma (gaussSeqMeasure (m_seq n)) (fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ)
                0 0 n 1 0) =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, (ω t 3 - gaussMean (m_seq n) 3)
        rw [hpi]
        simp [fixedPolyMomentJac_one, meanJacMatrix_def]
  have h1 : HasLaw (gaussToStacked ∘ scale)
      (stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2)))) (gaussSeqMeasure 0) :=
    hasLaw_gaussToStacked.comp (hasLaw_scaledSum_stdSeq hn)
  rw [hcomp]
  exact h1.comp (measurePreserving_centerGaussSeq (m_seq n)).hasLaw

theorem fixedPoly_measurable_and_memLp (m : ℝ) (n t : ℕ) :
    ((∀ γ : Fin 1 → ℝ, Measurable (fun ω : GaussSeqSpace ↦ fixedPolyMoment (ω t) 0 γ)) ∧
      Measurable (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0)) ∧
    ((∀ i : Fin 2, MemLp (fun ω : GaussSeqSpace ↦
        pseudoResidual (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
          (fun _ ↦ 0) (fun _ ↦ 0) n t ω i) 2 (gaussSeqMeasure m)) ∧
      ∀ i j, MemLp (fun ω : GaussSeqSpace ↦
        jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
          (fun _ ↦ 0) (fun _ ↦ 0) n t ω i j) 2 (gaussSeqMeasure m)) := by
  have hm_coord : ∀ k : Fin 4, Measurable (fun ω : GaussSeqSpace ↦ ω t k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_pi_apply t)
  refine ⟨⟨fun γ ↦ measurable_pi_iff.mpr fun i ↦ ?_,
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_⟩,
    ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · fin_cases i
    · exact (((hm_coord 0).sub measurable_const).add
        (measurable_const.mul (hm_coord 2))).add measurable_const
    · exact (hm_coord 1).add (measurable_const.mul (hm_coord 3))
  · rw [Subsingleton.elim j 0]
    fin_cases i
    · change Measurable (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0 0 0)
      rw [show (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0 0 0) = fun ω ↦ ω t 2 by
        ext ω; simp]
      exact hm_coord 2
    · change Measurable (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0 1 0)
      rw [show (fun ω : GaussSeqSpace ↦ fixedPolyMomentJac (ω t) 0 0 1 0) = fun ω ↦ ω t 3 by
        ext ω; simp]
      exact hm_coord 3
  · have hfun : (fun ω : GaussSeqSpace ↦
        pseudoResidual (fun _ s β γ ω' ↦ fixedPolyMoment (ω' s) β γ)
          (fun _ ↦ 0) (fun _ ↦ 0) n t ω i) =
        fun ω ↦ ω t (Fin.castLE (by decide) i) - gaussMean m (Fin.castLE (by decide) i) := by
      ext ω; fin_cases i <;> simp [pseudoResidual_def, fixedPolyMoment_def]
    rw [hfun]
    exact memLp_centered_eval_gaussSeq m t _ 2
  · rw [Subsingleton.elim j 0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hpi0 : piGamma (gaussSeqMeasure m)
          (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ) (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 := by
        ext a b; simp [piGamma_def]
      fin_cases i
      · change MemLp (fun ω : GaussSeqSpace ↦
            jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
              (fun _ ↦ 0) (fun _ ↦ 0) 0 t ω 0 0) 2 (gaussSeqMeasure m)
        rw [show (fun ω : GaussSeqSpace ↦
              jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
                (fun _ ↦ 0) (fun _ ↦ 0) 0 t ω 0 0) = fun ω ↦ (ω t 2 - gaussMean m 2) + m by
          ext ω; simp [jacResidual_def, hpi0, fixedPolyMomentJac_zero]]
        exact (memLp_centered_eval_gaussSeq m t 2 2).add (memLp_const m)
      · change MemLp (fun ω : GaussSeqSpace ↦
            jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
              (fun _ ↦ 0) (fun _ ↦ 0) 0 t ω 1 0) 2 (gaussSeqMeasure m)
        rw [show (fun ω : GaussSeqSpace ↦
              jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
                (fun _ ↦ 0) (fun _ ↦ 0) 0 t ω 1 0) = fun ω ↦ ω t 3 - gaussMean m 3 by
          ext ω; simp [jacResidual_def, hpi0, fixedPolyMomentJac_one]]
        exact memLp_centered_eval_gaussSeq m t 3 2
    · fin_cases i
      · change MemLp (fun ω : GaussSeqSpace ↦
            jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
              (fun _ ↦ 0) (fun _ ↦ 0) n t ω 0 0) 2 (gaussSeqMeasure m)
        rw [show (fun ω : GaussSeqSpace ↦
              jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
                (fun _ ↦ 0) (fun _ ↦ 0) n t ω 0 0) = fun ω ↦ ω t 2 - gaussMean m 2 by
          ext ω
          simp [jacResidual_def, piGamma_fixedPoly_eq m hn, fixedPolyMomentJac_zero,
            meanJacMatrix_def]]
        exact memLp_centered_eval_gaussSeq m t 2 2
      · change MemLp (fun ω : GaussSeqSpace ↦
            jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
              (fun _ ↦ 0) (fun _ ↦ 0) n t ω 1 0) 2 (gaussSeqMeasure m)
        rw [show (fun ω : GaussSeqSpace ↦
              jacResidual (gaussSeqMeasure m) (fun _ s β γ ω' ↦ fixedPolyMomentJac (ω' s) β γ)
                (fun _ ↦ 0) (fun _ ↦ 0) n t ω 1 0) = fun ω ↦ ω t 3 - gaussMean m 3 by
          ext ω
          simp [jacResidual_def, piGamma_fixedPoly_eq m hn, fixedPolyMomentJac_one,
            meanJacMatrix_def]]
        exact memLp_centered_eval_gaussSeq m t 3 2

end FixedPolyMoments

end Papers.arxiv_2507_01167
