module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.SubspacePartition

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Blaschke-Type Conditions for Operator Diagonals and Operator Pinchings

Formalization of the Blaschke-condition theorem on diagonals and strict-contraction operator
pinchings of bounded operators on separable complex Hilbert spaces from Vladimir Müller and Yuri
Tomilov, *On regularity of compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), stated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».blaschke_diagonal`,
  `Papers.«arxiv-2512.15467».blaschke_diagonal_tsum`: Blaschke-condition diagonal realization on a
  separable complex Hilbert space.
- `Papers.«arxiv-2512.15467».blaschke_operator_pinching`,
  `Papers.«arxiv-2512.15467».blaschke_operator_pinching_tsum`: Blaschke-condition pinching into
  unitarily equivalent strict contractions on nontrivial separable complex Hilbert spaces.
- `Papers.«arxiv-2512.15467».blaschke_diagonal_quadCycleL2_witness`,
  `Papers.«arxiv-2512.15467».blaschke_operator_pinching_quadCycleL2_witness`: intended-domain
  non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` via `ContinuousLinearMap.quadCycleL2`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 1 (`\label{blash_th}`, item (i), `lines 242–251`): `blaschke_diagonal`,
    `blaschke_diagonal_tsum`.
  - Section 1 (`\label{blash_th}`, item (ii), `lines 252–265`): `blaschke_operator_pinching`,
    `blaschke_operator_pinching_tsum`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

/-! ### Scalar Blaschke Diagonal Realization -/

section BlaschkeDiagonal

private lemma compl_essentialNumericalRange_nonempty {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) :
    A.essentialNumericalRangeᶜ.Nonempty := by
  refine ⟨((‖A‖ + 1 : ℝ) : ℂ), fun hmem ↦ ?_⟩
  have hle := A.norm_le_opNorm_of_mem_essentialNumericalRange hmem
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
  linarith

private lemma infDist_essentialNumericalRange_compl_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {z : ℂ}
    (hz : z ∈ interior A.essentialNumericalRange) :
    0 < Metric.infDist z A.essentialNumericalRangeᶜ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine hr_pos.trans_le ((Metric.le_infDist (compl_essentialNumericalRange_nonempty A)).mpr ?_)
  intro w hw; by_contra hlt
  exact hw (interior_subset (hball (by rw [Metric.mem_ball, dist_comm]; exact not_le.mp hlt)))

private lemma blaschke_diagonal_step {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hAnorm : ‖A‖ ≤ 1)
    {d_val : ℂ} (hd_val : d_val ∈ interior A.essentialNumericalRange)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 8)
    (hα_dist : 4 * α ≤ Metric.infDist d_val A.essentialNumericalRangeᶜ)
    (Hk : Submodule ℂ H) [FiniteDimensional ℂ Hk] (y_target : H) :
    ∃ vk : H, ‖vk‖ = 1 ∧ vk ∈ Hkᗮ ∧ ⟪vk, A vk⟫_ℂ = d_val ∧
      (have : Hk.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Hk
       ∃ z ∈ Hk ⊔ (ℂ ∙ vk),
         ‖y_target - z‖ ^ 2 ≤ Real.exp (-α) * ‖y_target - Hk.starProjection y_target‖ ^ 2) := by
  have : Hk.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Hk
  let wk : H := y_target - Hk.starProjection y_target
  have hwk_orth : wk ∈ Hkᗮ := Submodule.sub_starProjection_mem_orthogonal y_target
  by_cases hwk0 : wk = 0
  · have : FiniteDimensional ℂ (H ⧸ Hkᗮ) := finiteDimensional_quotient_orthogonal Hk
    obtain ⟨vk, hvk_orth, hvk1, hvk_quad⟩ := codim_b_unit_vector A hd_val Hk.isClosed_orthogonal
    refine ⟨vk, hvk1, hvk_orth, hvk_quad, Hk.starProjection y_target,
      Submodule.mem_sup_left (Hk.starProjection_apply_mem y_target), ?_⟩
    change ‖wk‖ ^ 2 ≤ Real.exp (-α) * ‖wk‖ ^ 2; simp [hwk0]
  · have hwk_ne : ‖wk‖ ≠ 0 := norm_ne_zero_iff.mpr hwk0
    set yhat : H := ((‖wk‖ : ℂ)⁻¹) • wk with hyhat_def
    have hyhat_orth : yhat ∈ Hkᗮ := Hkᗮ.smul_mem _ hwk_orth
    have hyhat1 : ‖yhat‖ = 1 := by
      rw [hyhat_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hwk_ne]
    have hwk_eq : wk = (‖wk‖ : ℂ) • yhat := by
      simp [hyhat_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwk_ne)]
    have h1mα_pos : 0 < 1 - α := by linarith
    have h1mα_c_ne : (1 - (α : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr h1mα_pos.ne'
    let d_tilde : ℂ := (d_val - (α : ℂ) * ⟪yhat, A yhat⟫_ℂ) / (1 - (α : ℂ))
    have hd_tilde_int : d_tilde ∈ interior A.essentialNumericalRange := by
      have hd_norm : ‖d_val‖ ≤ 1 :=
        (A.norm_le_opNorm_of_mem_essentialNumericalRange (interior_subset hd_val)).trans hAnorm
      have hy_quad : ‖⟪yhat, A yhat⟫_ℂ‖ ≤ 1 :=
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm yhat) (norm_nonneg _))).trans
          (by rw [hyhat1, one_mul, mul_one]; exact hAnorm)
      have hdiff_eq : d_tilde - d_val =
          (α : ℂ) * (d_val - ⟪yhat, A yhat⟫_ℂ) / (1 - (α : ℂ)) := by
        dsimp only [d_tilde]; field_simp [h1mα_c_ne]; ring
      have hdiff_lt : dist d_tilde d_val < Metric.infDist d_val A.essentialNumericalRangeᶜ := by
        rw [dist_eq_norm, hdiff_eq, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hα_pos.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg h1mα_pos.le]
        have hnum_le : ‖d_val - ⟪yhat, A yhat⟫_ℂ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
        have hquot_le : α * ‖d_val - ⟪yhat, A yhat⟫_ℂ‖ / (1 - α) ≤ 16 / 7 * α := by
          rw [div_le_iff₀ h1mα_pos]; nlinarith
        linarith
      exact interior_maximal Metric.ball_infDist_compl_subset Metric.isOpen_ball
        (Metric.mem_ball.mpr hdiff_lt)
    let G : Submodule ℂ H :=
      Submodule.span ℂ ({yhat, A yhat, ContinuousLinearMap.adjoint A yhat} : Set H)
    have : FiniteDimensional ℂ G := FiniteDimensional.span_of_finite ℂ (by simp)
    let Fk : Submodule ℂ H := Hk ⊔ G
    have : FiniteDimensional ℂ Fk := Submodule.finiteDimensional_sup Hk G
    have : FiniteDimensional ℂ (H ⧸ Fkᗮ) := finiteDimensional_quotient_orthogonal Fk
    obtain ⟨uk, huk_orth, huk1, huk_quad⟩ :=
      codim_b_unit_vector A hd_tilde_int Fk.isClosed_orthogonal
    have huk_G : uk ∈ Gᗮ := Submodule.orthogonal_le le_sup_right huk_orth
    have huy : ⟪uk, yhat⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huk_G yhat (Submodule.subset_span (by simp)), map_zero]
    have huAy : ⟪uk, A yhat⟫_ℂ = 0 := by
      rw [← inner_conj_symm, huk_G (A yhat) (Submodule.subset_span (by simp)), map_zero]
    have hyAu : ⟪yhat, A uk⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact huk_G (ContinuousLinearMap.adjoint A yhat) (Submodule.subset_span (by simp))
    let vk : H := ((Real.sqrt (1 - α) : ℝ) : ℂ) • uk + ((Real.sqrt α : ℝ) : ℂ) • yhat
    have hvk_orth : vk ∈ Hkᗮ := Hkᗮ.add_mem
      (Hkᗮ.smul_mem _ (Submodule.orthogonal_le le_sup_left huk_orth)) (Hkᗮ.smul_mem _ hyhat_orth)
    have hvk1 : ‖vk‖ = 1 := by
      have horth_t : ⟪((Real.sqrt (1 - α) : ℝ) : ℂ) • uk, ((Real.sqrt α : ℝ) : ℂ) • yhat⟫_ℂ = 0 :=
        by rw [inner_smul_left, inner_smul_right, huy, mul_zero, mul_zero]
      have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_t
      have hn1 : ‖((Real.sqrt (1 - α) : ℝ) : ℂ) • uk‖ ^ 2 = 1 - α := by
        rw [norm_smul _ uk, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), huk1,
          mul_one, Real.sq_sqrt h1mα_pos.le]
      have hn2 : ‖((Real.sqrt α : ℝ) : ℂ) • yhat‖ ^ 2 = α := by
        rw [norm_smul _ yhat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hyhat1,
          mul_one, Real.sq_sqrt hα_pos.le]
      nlinarith [norm_nonneg vk]
    have hvk_quad : ⟪vk, A vk⟫_ℂ = d_val := by
      simp only [vk, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, huAy, hyAu, mul_zero, add_zero, zero_add, huk_quad]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt h1mα_pos.le, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le, Complex.ofReal_sub,
        Complex.ofReal_one]
      dsimp only [d_tilde]; field_simp [h1mα_c_ne]; ring
    refine ⟨vk, hvk1, hvk_orth, hvk_quad, Hk.starProjection y_target + ⟪vk, wk⟫_ℂ • vk,
      Submodule.add_mem_sup (Hk.starProjection_apply_mem y_target)
        (Submodule.mem_span_singleton.mpr ⟨⟪vk, wk⟫_ℂ, rfl⟩), ?_⟩
    rw [show y_target - (Hk.starProjection y_target + ⟪vk, wk⟫_ℂ • vk) = wk - ⟪vk, wk⟫_ℂ • vk by
      dsimp only [wk]; abel, norm_sub_unit_proj_sq_eq hvk1 wk]
    have hinner_vw : ⟪vk, wk⟫_ℂ = ((Real.sqrt α : ℝ) : ℂ) * (‖wk‖ : ℂ) := by
      conv_lhs => rw [hwk_eq]
      simp only [vk, inner_smul_right, inner_add_left, inner_smul_left, Complex.conj_ofReal, huy,
        mul_zero, zero_add, inner_self_eq_norm_sq_to_K, hyhat1]
      push_cast; ring
    have hnorm_vw : ‖⟪vk, wk⟫_ℂ‖ ^ 2 = α * ‖wk‖ ^ 2 := by
      rw [hinner_vw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg wk), mul_pow, Real.sq_sqrt hα_pos.le]
    rw [hnorm_vw, show ‖wk‖ ^ 2 - α * ‖wk‖ ^ 2 = (1 - α) * ‖wk‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg α) (sq_nonneg ‖wk‖)

private lemma blaschke_diagonal_of_norm_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (hAnorm : ‖A‖ ≤ 1) (d : ℕ → ℂ)
    (hd : ∀ n, d n ∈ interior A.essentialNumericalRange)
    (hdiv : ¬ Summable (fun n ↦ Metric.infDist (d n) A.essentialNumericalRangeᶜ)) :
    ∃ b : HilbertBasis ℕ ℂ H, ∀ n, ⟪b n, A (b n)⟫_ℂ = d n := by
  classical
  let θ : ℕ → ℝ := fun n ↦ min (1 / 2) (Metric.infDist (d n) A.essentialNumericalRangeᶜ)
  have hθ_pos : ∀ n, 0 < θ n := fun n ↦
    lt_min (by norm_num) (infDist_essentialNumericalRange_compl_pos A (hd n))
  obtain ⟨assigned, hassigned⟩ := exists_nat_partition_not_summable (fun n ↦ (hθ_pos n).le)
    (not_summable_min_half_of_not_summable hdiv)
  let α : ℕ → ℝ := fun k ↦ θ k / 4
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by dsimp only [α]; linarith [hθ_pos k]
  have hα_le : ∀ k, α k ≤ 1 / 8 := fun k ↦ by
    dsimp only [α]
    linarith [min_le_left (1 / 2) (Metric.infDist (d k) A.essentialNumericalRangeᶜ)]
  have hα_dist : ∀ k, 4 * α k ≤ Metric.infDist (d k) A.essentialNumericalRangeᶜ := fun k ↦ by
    dsimp only [α]
    linarith [min_le_right (1 / 2) (Metric.infDist (d k) A.essentialNumericalRangeᶜ)]
  obtain ⟨y, hy_dense⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨v, hv_orth, hv_spec⟩ := exists_orthonormal_seq_of_fin_step
    (P := fun k prev vk ↦
      let Hk : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
      have : FiniteDimensional ℂ Hk := FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
      have : Hk.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Hk
      ⟪vk, A vk⟫_ℂ = d k ∧
        ∃ z ∈ Hk ⊔ (ℂ ∙ vk),
          ‖y (assigned k) - z‖ ^ 2 ≤
            Real.exp (-α k) * ‖y (assigned k) - Hk.starProjection (y (assigned k))‖ ^ 2)
    fun k prev ↦ by
      let Hk : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
      have : FiniteDimensional ℂ Hk := FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
      obtain ⟨vk, hvk1, hvk_orth, hvk_quad, hz⟩ := blaschke_diagonal_step A hAnorm (hd k)
        (hα_pos k) (hα_le k) (hα_dist k) Hk (y (assigned k))
      exact ⟨vk, hvk1, fun i ↦ hvk_orth (prev i) (Submodule.subset_span ⟨i, rfl⟩), hvk_quad, hz⟩
  let K : ℕ → Submodule ℂ H := fun k ↦ Submodule.span ℂ (Set.range (fun i : Fin k ↦ v i))
  have hK_cl : ∀ k : ℕ, IsClosed (K k : Set H) := fun k ↦ by
    have : FiniteDimensional ℂ (K k) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.isClosed_of_finiteDimensional _
  let K_inf : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hK_le_inf : ∀ k : ℕ, K k ≤ K_inf := fun k ↦
    (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)).trans
      (Submodule.le_topologicalClosure _)
  have hK_succ : ∀ k : ℕ, K k ⊔ (ℂ ∙ v k) ≤ K (k + 1) := fun k ↦
    sup_le (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨Fin.last k, rfl⟩)))
  have hy_mem : ∀ m : ℕ, y m ∈ K_inf := fun m ↦ by
    let β : ℕ → ℝ := fun k ↦ if assigned k = m then α k else 0
    have hβ0 : ∀ k, 0 ≤ β k := fun k ↦ by
      dsimp only [β]; split_ifs <;> [exact (hα_pos k).le; exact le_rfl]
    have hβ_div : ¬ Summable β := fun hsum ↦ hassigned m <| by
      have heq : (fun k ↦ if assigned k = m then θ k else 0) = fun k ↦ 4 * β k := by
        ext k; dsimp only [β, α]; split_ifs <;> ring
      exact heq ▸ hsum.mul_left 4
    refine mem_closed_of_not_summable_step_decay K hK_cl
      (Submodule.isClosed_topologicalClosure _) hK_le_inf hβ0 hβ_div (y m) fun k ↦ ?_
    have : CompleteSpace (K k) := (hK_cl k).completeSpace_coe
    have : (K k).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace (K k)
    by_cases hkm : assigned k = m
    · obtain ⟨z, hz, hbd⟩ := (hv_spec k).2
      rw [hkm] at hbd
      exact ⟨z, hK_succ k hz, by simpa [β, hkm] using hbd⟩
    · exact ⟨(K k).starProjection (y m),
        hK_succ k (Submodule.mem_sup_left ((K k).starProjection_apply_mem (y m))),
        by simp [β, hkm]⟩
  have htop : ⊤ ≤ K_inf := fun x _ ↦
    (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr hy_mem) (hy_dense x)
  exact ⟨HilbertBasis.mk hv_orth htop, fun n ↦ by rw [HilbertBasis.coe_mk]; exact (hv_spec n).1⟩

/-- **Blaschke-condition diagonal theorem**: if `H` is a separable complex Hilbert space,
`A : H →L[ℂ] H`, and `d : ℕ → ℂ` satisfies `∀ n, d n ∈ interior A.essentialNumericalRange` and
`¬ Summable (fun n ↦ Metric.infDist (d n) A.essentialNumericalRangeᶜ)`, then there exists a
Hilbert basis `b : HilbertBasis ℕ ℂ H` such that `⟪b n, A (b n)⟫_ℂ = d n` for every `n : ℕ`. -/
theorem blaschke_diagonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (d : ℕ → ℂ)
    (hd : ∀ n, d n ∈ interior A.essentialNumericalRange)
    (hdiv : ¬ Summable (fun n ↦ Metric.infDist (d n) A.essentialNumericalRangeᶜ)) :
    ∃ b : HilbertBasis ℕ ℂ H, ∀ n, ⟪b n, A (b n)⟫_ℂ = d n := by
  let C : ℝ := max 1 ‖A‖
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖A‖)
  have hC_ne : C ≠ 0 := hC_pos.ne'
  have hC_inv_pos : 0 < C⁻¹ := inv_pos.mpr hC_pos
  let c : ℂ := ((C⁻¹ : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hC_ne)
  let A' : H →L[ℂ] H := c • A
  let d' : ℕ → ℂ := fun n ↦ c * d n
  have hA'_norm : ‖A'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC_inv_pos.le]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖A‖) hC_inv_pos.le).trans_eq
      (inv_mul_cancel₀ hC_ne)
  have hd'_int : ∀ n, d' n ∈ interior A'.essentialNumericalRange := fun n ↦ by
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (d n) (hd n)
    refine mem_interior.mpr ⟨Metric.ball (d' n) (C⁻¹ * r), fun z hz ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos hC_inv_pos hr_pos)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hCz : (C : ℂ) * z ∈ A.essentialNumericalRange := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_eq_norm, show (C : ℂ) * z - d n = (C : ℂ) * (z - d' n) by
        dsimp only [d', c]; push_cast; field_simp [hC_ne],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
      exact (mul_lt_mul_of_pos_left hz hC_pos).trans_eq (by field_simp [hC_ne])
    rw [ContinuousLinearMap.essentialNumericalRange_smul]
    exact ⟨(C : ℂ) * z, hCz, by dsimp only [c]; push_cast; field_simp [hC_ne]⟩
  have hdiv' : ¬ Summable (fun n ↦ Metric.infDist (d' n) A'.essentialNumericalRangeᶜ) :=
    fun hsum' ↦ hdiv <| by
      have hle : ∀ n, C⁻¹ * Metric.infDist (d n) A.essentialNumericalRangeᶜ ≤
          Metric.infDist (d' n) A'.essentialNumericalRangeᶜ := fun n ↦
        (Metric.le_infDist (compl_essentialNumericalRange_nonempty A')).mpr fun w hw ↦ by
          have hCw : (C : ℂ) * w ∈ A.essentialNumericalRangeᶜ := fun hmem ↦ hw <| by
            rw [ContinuousLinearMap.essentialNumericalRange_smul]
            exact ⟨(C : ℂ) * w, hmem, by dsimp only [c]; push_cast; field_simp [hC_ne]⟩
          have hdist_le := Metric.infDist_le_dist_of_mem (x := d n) hCw
          rw [dist_eq_norm, show d n - (C : ℂ) * w = (C : ℂ) * (d' n - w) by
            dsimp only [d', c]; push_cast; field_simp [hC_ne],
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hC_pos.le,
            ← dist_eq_norm] at hdist_le
          exact (mul_le_mul_of_nonneg_left hdist_le hC_inv_pos.le).trans_eq
            (inv_mul_cancel_left₀ hC_ne _)
      have hscaled := Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg hC_inv_pos.le Metric.infDist_nonneg) hle hsum'
      simpa [mul_inv_cancel_left₀ hC_ne] using hscaled.mul_left C
  obtain ⟨b, hb⟩ := blaschke_diagonal_of_norm_le_one A' hA'_norm d' hd'_int hdiv'
  refine ⟨b, fun n ↦ mul_left_cancel₀ hc_ne ?_⟩
  simpa only [A', d', FunLike.coe_smul, Pi.smul_apply, inner_smul_right] using hb n

/-- `ENNReal.tsum` formulation of `blaschke_diagonal`: if `∀ n, d n ∈ interior W_e(A)` and
`∑' n, ENNReal.ofReal (Metric.infDist (d n) A.essentialNumericalRangeᶜ) = ⊤`, then `d` is a
diagonal of `A`. -/
theorem blaschke_diagonal_tsum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (d : ℕ → ℂ)
    (hd : ∀ n, d n ∈ interior A.essentialNumericalRange)
    (hdiv : ∑' n, ENNReal.ofReal (Metric.infDist (d n) A.essentialNumericalRangeᶜ) = ⊤) :
    ∃ b : HilbertBasis ℕ ℂ H, ∀ n, ⟪b n, A (b n)⟫_ℂ = d n :=
  blaschke_diagonal A d hd fun hsum ↦ ENNReal.ofReal_ne_top <| by
    rwa [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Metric.infDist_nonneg) hsum]

end BlaschkeDiagonal

/-! ### Operator Blaschke Pinching Realization -/

section BlaschkePinching

private lemma blaschke_pinching_step {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nontrivial X]
    (A : H →L[ℂ] H) {C : ℝ} (hC1 : 1 ≤ C) (hAC : ‖A‖ ≤ C)
    {Nk : Submodule ℂ H} (hNk : IsClosed (Nk : Set H))
    (hball : Metric.ball (0 : ℂ) 1 ⊆
      (have : CompleteSpace Nk := hNk.completeSpace_coe
       (A.compression Nk.subtypeL).essentialNumericalRange))
    (Hk : Submodule ℂ H) (hHk : IsClosed (Hk : Set H)) (S_avoid : Set H) (hS_fin : S_avoid.Finite)
    (y_target : H) (Dk : X →L[ℂ] X) (hDk : ‖Dk‖ < 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ (1 - ‖Dk‖) / (2 * (C + 1))) :
    ∃ Vk : X →L[ℂ] H, Isometry Vk ∧ A.compression Vk = Dk ∧
      (∀ x : X, Vk x ∈ Nk ⊔ (ℂ ∙ (have : CompleteSpace Hk := hHk.completeSpace_coe
          have : Hk.HasOrthogonalProjection := .ofCompleteSpace Hk
          y_target - Hk.starProjection y_target))) ∧
      ((∀ u ∈ Nk, (∀ s ∈ S_avoid, ⟪s, u⟫_ℂ = 0) → u ∈ Hkᗮ) → ∀ x : X, Vk x ∈ Hkᗮ) ∧
      (have : CompleteSpace Hk := hHk.completeSpace_coe
       have : Hk.HasOrthogonalProjection := .ofCompleteSpace Hk
       ∃ z ∈ Hk ⊔ LinearMap.range (Vk : X →ₗ[ℂ] H),
         ‖y_target - z‖ ^ 2 ≤ Real.exp (-α) * ‖y_target - Hk.starProjection y_target‖ ^ 2) := by
  have : CompleteSpace Hk := hHk.completeSpace_coe
  have : Hk.HasOrthogonalProjection := .ofCompleteSpace Hk
  let wk : H := y_target - Hk.starProjection y_target
  have hwk_orth : wk ∈ Hkᗮ := Submodule.sub_starProjection_mem_orthogonal y_target
  by_cases hwk0 : wk = 0
  · obtain ⟨Vk, hVk_iso, hVk_Nk, hVk_S, hVk_comp⟩ :=
      exists_isometry_compression_in_subspace_orth_finite A hNk hball S_avoid hS_fin Dk hDk
    refine ⟨Vk, hVk_iso, hVk_comp, fun x ↦ Submodule.mem_sup_left (hVk_Nk x),
      fun himp x ↦ himp (Vk x) (hVk_Nk x) (hVk_S x), Hk.starProjection y_target,
      Submodule.mem_sup_left (Hk.starProjection_apply_mem y_target), ?_⟩
    change ‖wk‖ ^ 2 ≤ Real.exp (-α) * ‖wk‖ ^ 2; simp [hwk0]
  · have hwk_ne : ‖wk‖ ≠ 0 := norm_ne_zero_iff.mpr hwk0
    set yhat : H := ((‖wk‖ : ℂ)⁻¹) • wk with hyhat_def
    have hyhat_orth : yhat ∈ Hkᗮ := Hkᗮ.smul_mem _ hwk_orth
    have hyhat1 : ‖yhat‖ = 1 := by
      rw [hyhat_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hwk_ne]
    have hwk_eq : wk = (‖wk‖ : ℂ) • yhat := by
      simp [hyhat_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwk_ne)]
    obtain ⟨v_nz, hv_nz⟩ := exists_ne (0 : X)
    set x₀ : X := ((‖v_nz‖ : ℂ)⁻¹) • v_nz with hx₀_def
    have hx₀1 : ‖x₀‖ = 1 := by
      rw [hx₀_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_nz)]
    have hα_quarter : α ≤ 1 / 4 := hα_le.trans
      ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith [norm_nonneg Dk]))
    have h1mα_pos : 0 < 1 - α := by linarith
    let s : ℝ := Real.sqrt (1 - α)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mα_pos
    let sinv : ℝ := s⁻¹
    have hsinv_ge_one : 1 ≤ sinv :=
      (one_le_inv₀ hs_pos).mpr (Real.sqrt_le_one.mpr (by linarith))
    let P₀ : X →L[ℂ] X := ContinuousLinearMap.rankOneProj x₀
    let S_op : X →L[ℂ] X := (1 - P₀) + (s : ℂ) • P₀
    let Sinv_op : X →L[ℂ] X := (1 - P₀) + (sinv : ℂ) • P₀
    have hadj_S : ContinuousLinearMap.adjoint S_op = S_op := by
      ext y; refine ext_inner_left ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [S_op, P₀, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.rankOneProj_apply, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_conj_symm]
      ring
    have hS_Sinv : S_op ∘L Sinv_op = 1 := by
      rw [scaleOp_comp_mul hx₀1, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne']; ext; simp
    have hSinv_S : Sinv_op ∘L S_op = 1 := by
      rw [scaleOp_comp_mul hx₀1, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne']; ext; simp
    let Dtilde : X →L[ℂ] X :=
      Sinv_op ∘L (Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀) ∘L Sinv_op
    have hDtilde_lt : ‖Dtilde‖ < 1 := by
      have hSinv_norm : ‖Sinv_op‖ ≤ sinv :=
        opNorm_one_sub_add_smul_rankOneProj_le hx₀1 hsinv_ge_one
      have hy_quad : ‖⟪yhat, A yhat⟫_ℂ‖ ≤ C :=
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm yhat) (norm_nonneg _))).trans
          (by rw [hyhat1, one_mul, mul_one]; exact hAC)
      have hmid_le : ‖Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀‖ ≤ ‖Dk‖ + α * C := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, mul_assoc]
        nlinarith [mul_le_mul hy_quad (norm_rankOneProj_le_one hx₀1) (norm_nonneg P₀)
          (zero_le_one.trans hC1)]
      have hDt_le : ‖Dtilde‖ ≤ (‖Dk‖ + α * C) / (1 - α) := by
        calc ‖Dtilde‖ ≤ ‖Sinv_op‖ * ‖(Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀) ∘L Sinv_op‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ sinv * (‖Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀‖ * ‖Sinv_op‖) :=
              mul_le_mul hSinv_norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
                (zero_le_one.trans hsinv_ge_one)
          _ ≤ sinv * ((‖Dk‖ + α * C) * sinv) := by gcongr
          _ = (‖Dk‖ + α * C) / (1 - α) := by
              rw [show sinv * ((‖Dk‖ + α * C) * sinv) = sinv ^ 2 * (‖Dk‖ + α * C) by ring]
              dsimp only [sinv, s]; rw [inv_pow, Real.sq_sqrt h1mα_pos.le, inv_mul_eq_div]
      refine hDt_le.trans_lt ((div_lt_one h1mα_pos).mpr ?_)
      have hmul := mul_le_mul_of_nonneg_right hα_le (show 0 ≤ C + 1 by linarith)
      have hsimp : (1 - ‖Dk‖) / (2 * (C + 1)) * (C + 1) = (1 - ‖Dk‖) / 2 := by
        field_simp [show C + 1 ≠ 0 by linarith]
      linarith
    let S_ext : Set H := S_avoid ∪ {yhat, A yhat, ContinuousLinearMap.adjoint A yhat}
    obtain ⟨Uk, hUk_iso, hUk_Nk, hUk_orth, hUk_comp⟩ :=
      exists_isometry_compression_in_subspace_orth_finite A hNk hball S_ext
        (hS_fin.union (by simp)) Dtilde hDtilde_lt
    let R₀ : X →L[ℂ] H := ContinuousLinearMap.smulRight (innerSL ℂ x₀) yhat
    have hR₀_apply : ∀ z : X, R₀ z = ⟪x₀, z⟫_ℂ • yhat := fun _ ↦ rfl
    let Vk : X →L[ℂ] H := Uk ∘L S_op + ((Real.sqrt α : ℝ) : ℂ) • R₀
    have hUk_yhat : ∀ z : X, ⟪Uk z, yhat⟫_ℂ = 0 := fun z ↦ by
      rw [← inner_conj_symm, hUk_orth z yhat (Or.inr (by simp)), map_zero]
    have hUk_Ayhat : ∀ z : X, ⟪Uk z, A yhat⟫_ℂ = 0 := fun z ↦ by
      rw [← inner_conj_symm, hUk_orth z (A yhat) (Or.inr (by simp)), map_zero]
    have hyhat_AUk : ∀ z : X, ⟪yhat, A (Uk z)⟫_ℂ = 0 := fun z ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hUk_orth z (ContinuousLinearMap.adjoint A yhat) (Or.inr (by simp))
    have hVk_iso : Isometry Vk := (AddMonoidHomClass.isometry_iff_norm Vk).mpr fun x ↦ by
      have horth_t : ⟪Uk (S_op x), ((Real.sqrt α : ℝ) : ℂ) • R₀ x⟫_ℂ = 0 := by
        rw [hR₀_apply, inner_smul_right, inner_smul_right, hUk_yhat (S_op x), mul_zero, mul_zero]
      have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_t
      have hUk_n : ‖Uk (S_op x)‖ ^ 2 = ‖(1 - P₀) x‖ ^ 2 + (1 - α) * ‖P₀ x‖ ^ 2 := by
        rw [(AddMonoidHomClass.isometry_iff_norm Uk).mp hUk_iso (S_op x),
          norm_one_sub_add_smul_rankOneProj_sq hx₀1 s x]
        dsimp only [s]; rw [Real.sq_sqrt h1mα_pos.le]
      have hR_sq : ‖((Real.sqrt α : ℝ) : ℂ) • R₀ x‖ ^ 2 = α * ‖P₀ x‖ ^ 2 := by
        have hP0x : P₀ x = ⟪x₀, x⟫_ℂ • x₀ := ContinuousLinearMap.rankOneProj_apply x₀ x
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hα_pos.le, hR₀_apply, hP0x,
          norm_smul (⟪x₀, x⟫_ℂ) yhat, norm_smul (⟪x₀, x⟫_ℂ) x₀, hyhat1, hx₀1]
      have hVk_def : Vk x = Uk (S_op x) + ((Real.sqrt α : ℝ) : ℂ) • R₀ x := rfl
      have h1 := norm_split_rankOneProj_sq hx₀1 x
      have htot : ‖Vk x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hVk_def]; nlinarith
      nlinarith [norm_nonneg (Vk x), norm_nonneg x]
    have hVk_comp : A.compression Vk = Dk := by
      ext z; refine ext_inner_left ℂ fun x ↦ ?_
      rw [A.inner_compression_apply Vk x z]
      have hc1 : ⟪Uk (S_op x), A (R₀ z)⟫_ℂ = 0 := by
        rw [hR₀_apply, map_smul, inner_smul_right, hUk_Ayhat (S_op x), mul_zero]
      have hc2 : ⟪R₀ x, A (Uk (S_op z))⟫_ℂ = 0 := by
        rw [hR₀_apply, inner_smul_left, hyhat_AUk (S_op z), mul_zero]
      have ht1 : ⟪Uk (S_op x), A (Uk (S_op z))⟫_ℂ =
          ⟪x, (Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀) z⟫_ℂ := by
        rw [← A.inner_compression_apply Uk (S_op x) (S_op z), hUk_comp,
          ← ContinuousLinearMap.adjoint_inner_right S_op x _, hadj_S]
        have hcongr : S_op ∘L Dtilde ∘L S_op = Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀ := by
          dsimp only [Dtilde]
          calc S_op ∘L (Sinv_op ∘L (Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀) ∘L Sinv_op) ∘L S_op
              = (S_op ∘L Sinv_op) ∘L (Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀) ∘L
                  (Sinv_op ∘L S_op) := by simp only [ContinuousLinearMap.comp_assoc]
            _ = Dk - ((α : ℂ) * ⟪yhat, A yhat⟫_ℂ) • P₀ := by rw [hS_Sinv, hSinv_S]; ext; simp
        exact congrArg (⟪x, ·⟫_ℂ) (congrArg (fun T : X →L[ℂ] X ↦ T z) hcongr)
      have ht2 : ⟪R₀ x, A (R₀ z)⟫_ℂ = ⟪yhat, A yhat⟫_ℂ * ⟪x, P₀ z⟫_ℂ := by
        have hP0z : P₀ z = ⟪x₀, z⟫_ℂ • x₀ := ContinuousLinearMap.rankOneProj_apply x₀ z
        rw [hR₀_apply, hR₀_apply, hP0z, map_smul, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_conj_symm]; ring
      change ⟪Uk (S_op x) + ((Real.sqrt α : ℝ) : ℂ) • R₀ x,
        A (Uk (S_op z) + ((Real.sqrt α : ℝ) : ℂ) • R₀ z)⟫_ℂ = ⟪x, Dk z⟫_ℂ
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hc1, hc2, mul_zero, add_zero, zero_add]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le, ht1, ht2,
        FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, inner_sub_right,
        inner_smul_right]; ring
    have hVk_amb : ∀ x : X, Vk x ∈ Nk ⊔ (ℂ ∙ wk) := fun x ↦ by
      refine Submodule.add_mem_sup (hUk_Nk (S_op x)) ?_
      change ((Real.sqrt α : ℝ) : ℂ) • (⟪x₀, x⟫_ℂ • yhat) ∈ ℂ ∙ wk
      rw [hyhat_def, smul_smul, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have hVk_orth : (∀ u ∈ Nk, (∀ s' ∈ S_avoid, ⟪s', u⟫_ℂ = 0) → u ∈ Hkᗮ) →
        ∀ x : X, Vk x ∈ Hkᗮ := fun himp x ↦
      Hkᗮ.add_mem (himp (Uk (S_op x)) (hUk_Nk (S_op x)) fun s' hs' ↦
        hUk_orth (S_op x) s' (Or.inl hs'))
        (by change ((Real.sqrt α : ℝ) : ℂ) • (⟪x₀, x⟫_ℂ • yhat) ∈ Hkᗮ
            exact Hkᗮ.smul_mem _ (Hkᗮ.smul_mem _ hyhat_orth))
    have hVk_x0 : Vk x₀ = (s : ℂ) • Uk x₀ + ((Real.sqrt α : ℝ) : ℂ) • yhat := by
      have hSx0 : S_op x₀ = (s : ℂ) • x₀ := by simp [S_op, P₀, rankOneProj_apply_self hx₀1]
      have hRx0 : R₀ x₀ = yhat := by rw [hR₀_apply, inner_self_eq_norm_sq_to_K, hx₀1]; simp
      change Uk (S_op x₀) + ((Real.sqrt α : ℝ) : ℂ) • R₀ x₀ = _; rw [hSx0, map_smul, hRx0]
    have hVk_x0_norm : ‖Vk x₀‖ = 1 := by
      rw [(AddMonoidHomClass.isometry_iff_norm Vk).mp hVk_iso x₀, hx₀1]
    refine ⟨Vk, hVk_iso, hVk_comp, hVk_amb, hVk_orth,
      Hk.starProjection y_target + ⟪Vk x₀, wk⟫_ℂ • Vk x₀,
      Submodule.add_mem_sup (Hk.starProjection_apply_mem y_target) ⟨⟪Vk x₀, wk⟫_ℂ • x₀, by simp⟩,
      ?_⟩
    rw [show y_target - (Hk.starProjection y_target + ⟪Vk x₀, wk⟫_ℂ • Vk x₀) =
      wk - ⟪Vk x₀, wk⟫_ℂ • Vk x₀ by dsimp only [wk]; abel,
      norm_sub_unit_proj_sq_eq hVk_x0_norm wk]
    have hinner_vw : ⟪Vk x₀, wk⟫_ℂ = ((Real.sqrt α : ℝ) : ℂ) * (‖wk‖ : ℂ) := by
      conv_lhs => rw [hVk_x0, hwk_eq]
      rw [inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal, hUk_yhat x₀, mul_zero, zero_add,
        inner_self_eq_norm_sq_to_K, hyhat1]; push_cast; ring
    have hnorm_vw : ‖⟪Vk x₀, wk⟫_ℂ‖ ^ 2 = α * ‖wk‖ ^ 2 := by
      rw [hinner_vw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg wk), mul_pow, Real.sq_sqrt hα_pos.le]
    rw [hnorm_vw, show ‖wk‖ ^ 2 - α * ‖wk‖ ^ 2 = (1 - α) * ‖wk‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg α) (sq_nonneg ‖wk‖)

/-- **Blaschke-condition operator pinching theorem**: if `H` is a separable complex Hilbert space,
`A : H →L[ℂ] H` satisfies `Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange`, and `D : ∀ n,
H_seq n →L[ℂ] H_seq n` is a sequence of strict contractions (`∀ n, ‖D n‖ < 1`) on nontrivial
separable complex Hilbert spaces satisfying `¬ Summable (fun n ↦ 1 - ‖D n‖)`, then there exist
pairwise orthogonal closed subspaces `M : ℕ → Submodule ℂ H` with dense Hilbert direct sum
`(⨆ n, M n).topologicalClosure = ⊤` such that `A.compression (M n).subtypeL` is unitarily
equivalent to `D n` for every `n : ℕ`. -/
theorem blaschke_operator_pinching {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (H_seq : ℕ → Type*)
    [∀ n, NormedAddCommGroup (H_seq n)] [∀ n, InnerProductSpace ℂ (H_seq n)]
    [∀ n, CompleteSpace (H_seq n)] [∀ n, TopologicalSpace.SeparableSpace (H_seq n)]
    [∀ n, Nontrivial (H_seq n)]
    (D : ∀ n, H_seq n →L[ℂ] H_seq n) (hD : ∀ n, ‖D n‖ < 1)
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖D n‖)) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ n, IsClosed (M n : Set H)),
      Pairwise (fun m n ↦ M m ⟂ M n) ∧
      (⨆ n, M n).topologicalClosure = ⊤ ∧
      ∀ n,
        have : CompleteSpace (M n) := (hM n).completeSpace_coe
        ContinuousLinearMap.IsUnitarilyEquiv (A.compression (M n).subtypeL) (D n) := by
  classical
  obtain ⟨N, hN, hN_ortho, hN_we⟩ := exists_orthogonal_subspaces_essentialNumericalRange_const A
  have hballN : ∀ k, Metric.ball (0 : ℂ) 1 ⊆
      (have : CompleteSpace (N k) := (hN k).completeSpace_coe
       (A.compression (N k).subtypeL).essentialNumericalRange) := fun k ↦ by
    have : CompleteSpace (N k) := (hN k).completeSpace_coe; rwa [hN_we k]
  let θ : ℕ → ℝ := fun n ↦ 1 - ‖D n‖
  have hθ_pos : ∀ n, 0 < θ n := fun n ↦ sub_pos.mpr (hD n)
  obtain ⟨assigned, hassigned⟩ := exists_nat_partition_not_summable (fun n ↦ (hθ_pos n).le) hdiv
  let C : ℝ := max 1 ‖A‖
  let α : ℕ → ℝ := fun k ↦ θ k / (2 * (C + 1))
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos (hθ_pos k) (by linarith [le_max_left 1 ‖A‖])
  obtain ⟨y, hy_dense⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨V, hV_spec⟩ := exists_dep_seq_of_fin_step (X := fun n ↦ H_seq n →L[ℂ] H)
    (P := fun k prev Vk ↦
      let Hk : Submodule ℂ H :=
        (⨆ j : Fin k, LinearMap.range (prev j : H_seq j →ₗ[ℂ] H)).topologicalClosure
      have hHk : IsClosed (Hk : Set H) := Submodule.isClosed_topologicalClosure _
      Isometry Vk ∧ A.compression Vk = D k ∧
      (∀ x : H_seq k, Vk x ∈ N k ⊔ (ℂ ∙ (have : CompleteSpace Hk := hHk.completeSpace_coe
          have : Hk.HasOrthogonalProjection := .ofCompleteSpace Hk
          y (assigned k) - Hk.starProjection (y (assigned k))))) ∧
      ((∀ u ∈ N k, (∀ s ∈ Set.range (fun j : Fin k ↦ y (assigned j)), ⟪s, u⟫_ℂ = 0) →
          u ∈ Hkᗮ) → ∀ x : H_seq k, Vk x ∈ Hkᗮ) ∧
      (have : CompleteSpace Hk := hHk.completeSpace_coe
       have : Hk.HasOrthogonalProjection := .ofCompleteSpace Hk
       ∃ z ∈ Hk ⊔ LinearMap.range (Vk : H_seq k →ₗ[ℂ] H),
         ‖y (assigned k) - z‖ ^ 2 ≤
           Real.exp (-α k) * ‖y (assigned k) - Hk.starProjection (y (assigned k))‖ ^ 2))
    fun k prev ↦ blaschke_pinching_step A (le_max_left 1 ‖A‖) (le_max_right 1 ‖A‖) (hN k)
      (hballN k) (⨆ j : Fin k, LinearMap.range (prev j : H_seq j →ₗ[ℂ] H)).topologicalClosure
      (Submodule.isClosed_topologicalClosure _) (Set.range (fun j : Fin k ↦ y (assigned j)))
      (Set.finite_range _) (y (assigned k)) (D k) (hD k) (hα_pos k) le_rfl
  let K : ℕ → Submodule ℂ H := fun k ↦
    (⨆ j : Fin k, LinearMap.range (V j : H_seq j →ₗ[ℂ] H)).topologicalClosure
  have hK_cl : ∀ k, IsClosed (K k : Set H) := fun _ ↦ Submodule.isClosed_topologicalClosure _
  let ambient : ℕ → Submodule ℂ H := fun k ↦
    (⨆ j : Fin k, N j ⊔ (ℂ ∙ y (assigned j))).topologicalClosure
  have hamb_succ : ∀ k, ambient k ≤ ambient (k + 1) := fun k ↦
    Submodule.topologicalClosure_mono <| iSup_le fun j : Fin k ↦
      le_iSup (fun i : Fin (k + 1) ↦ N i ⊔ (ℂ ∙ y (assigned i))) j.castSucc
  have hK_le_amb : ∀ k : ℕ, K k ≤ ambient k := by
    intro k; induction k with
    | zero => simp [K, ambient]
    | succ k ih =>
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      refine Fin.lastCases (motive := fun i : Fin (k + 1) ↦
        LinearMap.range (V i : H_seq i →ₗ[ℂ] H) ≤ ambient (k + 1)) ?_ (fun j ↦ ?_) i
      · rintro _ ⟨x, rfl⟩
        have hNk_le : N k ≤ ambient (k + 1) := le_trans (le_sup_left.trans
          (le_iSup (fun r : Fin (k + 1) ↦ N r ⊔ (ℂ ∙ y (assigned r))) (Fin.last k)))
          (Submodule.le_topologicalClosure _)
        have hw_mem : (have : CompleteSpace (K k) := (hK_cl k).completeSpace_coe
            have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
            y (assigned k) - (K k).starProjection (y (assigned k))) ∈ ambient (k + 1) := by
          have : CompleteSpace (K k) := (hK_cl k).completeSpace_coe
          have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
          exact (ambient (k + 1)).sub_mem (Submodule.le_topologicalClosure _ <|
            Submodule.mem_iSup_of_mem (Fin.last k)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
            (hamb_succ k (ih ((K k).starProjection_apply_mem _)))
        exact (sup_le hNk_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)))
          ((hV_spec k).2.2.1 x)
      · exact le_trans (le_iSup (fun r : Fin k ↦ LinearMap.range (V r : H_seq r →ₗ[ℂ] H)) j)
          ((Submodule.le_topologicalClosure _).trans (ih.trans (hamb_succ k)))
  have hVk_orth_K : ∀ (k : ℕ) (x : H_seq k), V k x ∈ (K k)ᗮ := fun k x ↦ by
    refine (hV_spec k).2.2.2.1 (fun u huNk hus ↦ ?_) x
    have hamb_orth : ambient k ≤ (ℂ ∙ u)ᗮ :=
      Submodule.topologicalClosure_minimal _ (iSup_le fun j : Fin k ↦ sup_le
        (fun w hw ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          ((hN_ortho j.isLt.ne').inner_eq huNk hw))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            (inner_eq_zero_symm.mp (hus (y (assigned j)) ⟨j, rfl⟩))))))
        (Submodule.isClosed_orthogonal _)
    exact fun w hw ↦ inner_eq_zero_symm.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hamb_orth (hK_le_amb k hw)))
  let M : ℕ → Submodule ℂ H := fun n ↦ LinearMap.range (V n : H_seq n →ₗ[ℂ] H)
  have hM : ∀ n, IsClosed (M n : Set H) := fun n ↦
    ContinuousLinearMap.isClosed_range_of_isometry (hV_spec n).1
  have hM_ortho : Pairwise (fun m n ↦ M m ⟂ M n) := fun m n hmn ↦ by
    change M m ⟂ M n; rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨xm, rfl⟩ _ ⟨xn, rfl⟩
    change ⟪V m xm, V n xn⟫_ℂ = 0; rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hVk_orth_K n xn (V m xm) (Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (⟨m, hlt⟩ : Fin n) ⟨xm, rfl⟩))
    · rw [← inner_conj_symm, hVk_orth_K m xm (V n xn) (Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (⟨n, hgt⟩ : Fin m) ⟨xn, rfl⟩)), map_zero]
  let K_inf : Submodule ℂ H := (⨆ n, M n).topologicalClosure
  have hK_le_inf : ∀ k, K k ≤ K_inf := fun k ↦
    Submodule.topologicalClosure_mono (iSup_le fun j : Fin k ↦ le_iSup M j)
  have hK_sup_le : ∀ k, K k ⊔ M k ≤ K (k + 1) := fun k ↦
    sup_le (Submodule.topologicalClosure_mono (iSup_le fun j : Fin k ↦
      le_iSup (fun i : Fin (k + 1) ↦ M i) j.castSucc))
      (le_trans (le_iSup (fun i : Fin (k + 1) ↦ M i) (Fin.last k))
        (Submodule.le_topologicalClosure _))
  have hy_mem : ∀ m : ℕ, y m ∈ K_inf := fun m ↦ by
    let β : ℕ → ℝ := fun k ↦ if assigned k = m then α k else 0
    have hβ0 : ∀ k, 0 ≤ β k := fun k ↦ by
      dsimp only [β]; split_ifs <;> [exact (hα_pos k).le; exact le_rfl]
    have hβ_div : ¬ Summable β := fun hsum ↦ hassigned m <| by
      have heq : (fun k ↦ if assigned k = m then θ k else 0) = fun k ↦ 2 * (C + 1) * β k := by
        ext k; dsimp only [β, α]; split_ifs
        · field_simp [show C + 1 ≠ 0 by linarith [le_max_left 1 ‖A‖]]
        · ring
      exact heq ▸ hsum.mul_left (2 * (C + 1))
    refine mem_closed_of_not_summable_step_decay K hK_cl
      (Submodule.isClosed_topologicalClosure _) hK_le_inf hβ0 hβ_div (y m) fun k ↦ ?_
    have : CompleteSpace (K k) := (hK_cl k).completeSpace_coe
    have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
    by_cases hkm : assigned k = m
    · obtain ⟨z, hz, hbd⟩ := (hV_spec k).2.2.2.2; rw [hkm] at hbd
      exact ⟨z, hK_sup_le k hz, by simpa [β, hkm] using hbd⟩
    · exact ⟨(K k).starProjection (y m),
        hK_sup_le k (Submodule.mem_sup_left ((K k).starProjection_apply_mem (y m))),
        by simp [β, hkm]⟩
  have htop : K_inf = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr hy_mem) (hy_dense x)
  refine ⟨M, hM, hM_ortho, htop, fun n ↦ ?_⟩
  have : CompleteSpace (M n) := (hM n).completeSpace_coe
  let U : H_seq n ≃ₗᵢ[ℂ] M n :=
    { LinearEquiv.ofInjective (V n : H_seq n →ₗ[ℂ] H) (hV_spec n).1.injective with
      norm_map' := fun x ↦ (AddMonoidHomClass.isometry_iff_norm (V n)).mp (hV_spec n).1 x }
  rw [ContinuousLinearMap.isUnitarilyEquiv_iff_compression]
  refine ⟨U, ?_⟩
  rw [← ContinuousLinearMap.compression_comp]
  have hcomp : (M n).subtypeL ∘L (U : H_seq n →L[ℂ] M n) = V n := by ext x; rfl
  rw [hcomp, (hV_spec n).2.1]

/-- `ENNReal.tsum` formulation of `blaschke_operator_pinching`: if `Metric.ball 0 1 ⊆ W_e(A)`,
`∀ n, ‖D n‖ < 1`, and `∑' n, ENNReal.ofReal (1 - ‖D n‖) = ⊤`, then `A` admits a Hilbert direct-sum
pinching unitarily equivalent to `(D n)`. -/
theorem blaschke_operator_pinching_tsum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (H_seq : ℕ → Type*)
    [∀ n, NormedAddCommGroup (H_seq n)] [∀ n, InnerProductSpace ℂ (H_seq n)]
    [∀ n, CompleteSpace (H_seq n)] [∀ n, TopologicalSpace.SeparableSpace (H_seq n)]
    [∀ n, Nontrivial (H_seq n)]
    (D : ∀ n, H_seq n →L[ℂ] H_seq n) (hD : ∀ n, ‖D n‖ < 1)
    (hdiv : ∑' n, ENNReal.ofReal (1 - ‖D n‖) = ⊤) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ n, IsClosed (M n : Set H)),
      Pairwise (fun m n ↦ M m ⟂ M n) ∧
      (⨆ n, M n).topologicalClosure = ⊤ ∧
      ∀ n,
        have : CompleteSpace (M n) := (hM n).completeSpace_coe
        ContinuousLinearMap.IsUnitarilyEquiv (A.compression (M n).subtypeL) (D n) :=
  blaschke_operator_pinching A hball H_seq D hD fun hsum ↦ ENNReal.ofReal_ne_top <| by
    rwa [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (sub_pos.mpr (hD n)).le) hsum]

end BlaschkePinching

/-! ### Intended-Domain Non-Vacuity Witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private lemma not_summable_inv_add_const (k : ℕ) :
    ¬ Summable (fun n : ℕ ↦ 1 / (n + k : ℝ)) := fun hsum ↦
  Real.not_summable_natCast_inv ((summable_nat_add_iff k).mp
    (hsum.congr fun n ↦ by push_cast; rw [one_div]))

local instance instSeparableSpace_l2_nat :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)

/-- Intended-domain non-vacuity witness for `blaschke_diagonal` on `lp (fun _ : ℕ ↦ ℂ) 2` for
`A = ContinuousLinearMap.quadCycleL2` and `d n = ((1 / 2 - 1 / (n + 4 : ℝ) : ℝ) : ℂ)`. -/
theorem blaschke_diagonal_quadCycleL2_witness :
    let d : ℕ → ℂ := fun n ↦ ((1 / 2 - 1 / (n + 4 : ℝ) : ℝ) : ℂ)
    (∀ n, d n ∈ interior ContinuousLinearMap.quadCycleL2.essentialNumericalRange) ∧
    ¬ Summable (fun n ↦
      Metric.infDist (d n) ContinuousLinearMap.quadCycleL2.essentialNumericalRangeᶜ) ∧
    ∃ b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ n, ⟪b n, ContinuousLinearMap.quadCycleL2 (b n)⟫_ℂ = d n := by
  intro d
  have hd_norm : ∀ n : ℕ, ‖d n‖ = 1 / 2 - 1 / (n + 4 : ℝ) := fun n ↦ by
    have hle : 1 / (n + 4 : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hd_int : ∀ n, d n ∈ interior ContinuousLinearMap.quadCycleL2.essentialNumericalRange :=
    fun n ↦ interior_maximal ball_half_subset_quadCycleL2_essentialNumericalRange
      Metric.isOpen_ball (by rw [Metric.mem_ball, dist_zero_right, hd_norm n]
                             linarith [show 0 < 1 / (n + 4 : ℝ) by positivity])
  have hd_div : ¬ Summable (fun n ↦
      Metric.infDist (d n) ContinuousLinearMap.quadCycleL2.essentialNumericalRangeᶜ) :=
    fun hsum ↦ not_summable_inv_add_const 4 <|
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ (Metric.le_infDist
        (compl_essentialNumericalRange_nonempty ContinuousLinearMap.quadCycleL2)).mpr
        fun w hw ↦ by
          by_contra hlt; push Not at hlt
          refine hw (ball_half_subset_quadCycleL2_essentialNumericalRange ?_)
          have htri : ‖w‖ ≤ ‖d n‖ + dist (d n) w := by
            simpa [dist_eq_norm, norm_sub_rev] using norm_add_le (d n) (w - d n)
          rw [Metric.mem_ball, dist_zero_right]; rw [hd_norm n] at htri; linarith) hsum
  exact ⟨hd_int, hd_div, blaschke_diagonal ContinuousLinearMap.quadCycleL2 d hd_int hd_div⟩

/-- Intended-domain non-vacuity witness for `blaschke_operator_pinching` on
`lp (fun _ : ℕ ↦ ℂ) 2` into `2 × 2` contractions `((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) • 1`. -/
theorem blaschke_operator_pinching_quadCycleL2_witness :
    let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      (2 : ℂ) • ContinuousLinearMap.quadCycleL2
    let D : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) • 1
    Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange ∧ (∀ n, ‖D n‖ < 1) ∧
    ¬ Summable (fun n ↦ 1 - ‖D n‖) ∧
    ∃ (M : ℕ → Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (hM : ∀ n, IsClosed (M n : Set (lp (fun _ : ℕ ↦ ℂ) 2))),
      Pairwise (fun m n ↦ M m ⟂ M n) ∧ (⨆ n, M n).topologicalClosure = ⊤ ∧
      ∀ n, have : CompleteSpace (M n) := (hM n).completeSpace_coe
        ContinuousLinearMap.IsUnitarilyEquiv (A.compression (M n).subtypeL) (D n) := by
  intro A D
  have hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [ContinuousLinearMap.essentialNumericalRange_smul]
    refine ⟨z / 2, ball_half_subset_quadCycleL2_essentialNumericalRange ?_, by ring⟩
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_ofNat]; linarith
  have hnormD : ∀ n : ℕ, ‖D n‖ = 1 - 1 / (n + 2 : ℝ) := fun n ↦ by
    have hle : 1 / (n + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hD_lt : ∀ n : ℕ, ‖D n‖ < 1 := fun n ↦ by
    rw [hnormD n]; linarith [show 0 < 1 / (n + 2 : ℝ) by positivity]
  have hdiv : ¬ Summable (fun n ↦ 1 - ‖D n‖) := fun hsum ↦
    not_summable_inv_add_const 2 (hsum.congr fun n ↦ by rw [hnormD n]; ring)
  exact ⟨hball, hD_lt, hdiv,
    blaschke_operator_pinching A hball (fun _ ↦ EuclideanSpace ℂ (Fin 2)) D hD_lt hdiv⟩

end Witnesses

end Papers.arxiv_2512_15467
