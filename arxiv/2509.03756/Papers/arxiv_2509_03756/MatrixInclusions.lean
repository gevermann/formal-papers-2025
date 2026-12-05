module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Sengonul, "Tauberian Properties of
   Riesz Means for Sequences of Uncertain Variables", arXiv:2509.03756,
   https://arxiv.org/abs/2509.03756. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03756/README.md.
-/

public import Papers.arxiv_2509_03756.BasicLemmas

/-!
# Matrix Inclusions and Convergence Mode Comparisons for Uncertain Sequences

This module proves the positive inclusions and repaired matrix/Riesz comparisons from Sections 2
and 4 of `arXiv:2509.03756` (*Tauberian Properties of Riesz Means for Sequences of Uncertain
Variables*, Mehmet Şengönül):

1. **Section 2 (`e ⊆ m`, `m ⊆ d`)**: `convMean_imp_convMeasure` and `convMeasure_imp_convDist`.
2. **Theorem 4.2**: `convAS_imp_rieszConvAS` (`f ⊆ f_R`) and strictness
   `exists_rieszConvAS_not_convAS` (`f_R ⊈ f`).
3. **Theorem 4.3 (Section 4, lines 538–570)**: `rieszConvMean_imp_rieszConvMeasure`
   (`e_R ⊆ m_R`) and Orlicz extension `rieszConvOrliczMean_imp_rieszConvOrliczMeasure`
   (`e_R^φ ⊆ m_R^φ`).
4. **Proposition 4.1 & Table 1 (`f ⊆ f_A`, repaired `e ⊆ e_A`, `e ⊆ e_R`, bounded `m ⊆ m_A`,
   bounded `m ⊆ m_R`, `m_R ⊆ d_R`, `m_R ∩ f_R ≠ ∅`, and `d ⊈ d_R`)**: `convAS_imp_matrixConvAS`,
   `convMean_imp_matrixConvMean_of_submodular`, `convMean_imp_rieszConvMean_of_submodular`,
   `convMeasure_imp_matrixConvMeasure_of_bounded`, `convMeasure_imp_rieszConvMeasure_of_bounded`,
   `rieszConvMeasure_imp_rieszConvDist`, `exists_mem_rieszConvMeasure_inter_rieszConvAS`, and
   `counterexample_convDist_not_rieszConvDist`.

## Source correspondence

- `Riesz_uncertain_variables.tex` (Section 2, line 103;
  Section 4, lines 498–580 and 690–701)

## Formalization Notes

- Unbounded `m ⊆ m_A` and `m ⊆ m_R` fail in general (`ErrataCounterexamples.lean`) and are
  established here under uniform boundedness on submodular uncertainty spaces.
- The unqualified vertical inclusion `d ⊆ d_R` in line 537 and Table 1 fails even
  for bounded variables on finite probability spaces (`counterexample_convDist_not_rieszConvDist`),
  whereas `m_R ⊆ d_R` holds unconditionally (`rieszConvMeasure_imp_rieszConvDist`).
-/

public section

open Filter Set MeasureTheory PaperLib
open scoped Topology

namespace Papers.arxiv_2509_03756

/-! ### Theorem 4.2: `f ⊆ f_R` and Strictness `f_R ⊈ f` -/

section Theorem42

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Theorem 4.2 (`\label{teo121}`, forward direction)**: If `(ξ_n)` converges almost surely
to `ξ` and `p` is a Riesz weight sequence, then `(ξ_n)` is Riesz-type almost surely convergent
to `ξ` (`f ⊆ f_R`). -/
theorem convAS_imp_rieszConvAS {M : Set Γ → ℝ} {p : ℕ → ℝ} (hp : IsRieszWeights p)
    {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} (hconv : ConvAS M ξs ξ) :
    RieszConvAS M p ξs ξ := by
  obtain ⟨Λ, hΛ_meas, hΛ_one, hΛ_lim⟩ := hconv
  refine ⟨Λ, hΛ_meas, hΛ_one, fun γ hγ ↦ ?_⟩
  exact Filter.Tendsto.rieszMean (hΛ_lim γ hγ) (fun k ↦ (hp.1 k).le) hp.2

/-- **Theorem 4.2 (`\label{teo121}`, strict inclusion `f_R ⊈ f`)**: On `Unit` with the Dirac
uncertainty measure and unit Riesz weights `p_k = 1`, the alternating sequence
`ξ_n(()) = if Even n then 0 else 1` belongs to `f_R` with limit `1/2`, yet does not converge
almost surely to any limit `η`. -/
theorem exists_rieszConvAS_not_convAS :
    ∃ (M : Set Unit → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Unit → ℝ) (ξ : Unit → ℝ),
      IsUncertaintyMeasure M ∧ IsRieszWeights p ∧ (∀ n, Measurable (ξs n)) ∧ Measurable ξ ∧
        RieszConvAS M p ξs ξ ∧ ∀ η : Unit → ℝ, ¬ ConvAS M ξs η := by
  let M : Set Unit → ℝ := fun A ↦ A.indicator (fun _ ↦ (1 : ℝ)) ()
  let p : ℕ → ℝ := fun _ ↦ 1
  let ξs : ℕ → Unit → ℝ := fun n _ ↦ if Even n then 0 else 1
  let ξ : Unit → ℝ := fun _ ↦ 1 / 2
  have hM : IsUncertaintyMeasure M := isUncertaintyMeasure_dirac ()
  have hp : IsRieszWeights p :=
    ⟨fun _ ↦ zero_lt_one, by simpa [p] using tendsto_natCast_atTop_atTop⟩
  have h_sum_two : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), ξs k () = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
      simp only [ξs, even_two_mul, hodd, ↓reduceIte]
      push_cast
      ring
  have h_riesz_conv : Tendsto (fun n ↦ rieszTransform p ξs n ()) atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨2 * N + 2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP : rieszPartialSum p n = (n : ℝ) := by simp [rieszPartialSum_def, p]
    rw [rieszTransform_eq_inv_mul_sum, hP]
    have h_bound : |(n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, p k * ξs k ()) - 1 / 2| ≤ 1 / (n : ℝ) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm_eq : m + m = 2 * m := by omega
        rw [hm_eq]
        simp only [p, one_mul, h_sum_two]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h_eq : ((2 * m : ℕ) : ℝ)⁻¹ * (m : ℝ) - 1 / 2 = 0 := by
          push_cast
          field_simp [hm_pos.ne']
          ring
        rw [h_eq, abs_zero]
        exact (one_div_pos.mpr h2m_pos).le
      · rw [Finset.sum_range_succ]
        simp only [p, one_mul, h_sum_two, ξs, even_two_mul, ↓reduceIte, add_zero]
        have h_eq : ((2 * m + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) - 1 / 2 =
            -(1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) := by
          push_cast
          field_simp
          ring
        rw [h_eq, abs_neg, abs_of_pos (by positivity)]
        have h2pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
        nlinarith [one_div_mul_cancel h2pos.ne',
          one_div_mul_cancel (by positivity : 2 * ((2 * m + 1 : ℕ) : ℝ) ≠ 0)]
    refine h_bound.trans_lt ?_
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
    nlinarith
  refine ⟨M, p, ξs, ξ, hM, hp, fun _ ↦ measurable_const, measurable_const,
    ⟨univ, MeasurableSet.univ, hM.measure_univ, fun _ _ ↦ h_riesz_conv⟩, ?_⟩
  intro η ⟨Λ, _, hΛ_one, hΛ_lim⟩
  have h_mem : () ∈ Λ := by
    by_contra h_not
    have h_eq_empty : Λ = ∅ := by
      ext u; cases u; exact ⟨fun hu ↦ False.elim (h_not hu), False.elim⟩
    rw [h_eq_empty, hM.measure_empty] at hΛ_one
    norm_num at hΛ_one
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hΛ_lim () h_mem)) (1 / 4) (by norm_num)
  have h1 := hK (2 * K) (by omega)
  have h2 := hK (2 * K + 1) (by omega)
  have hodd_k : ¬ Even (2 * K + 1) := by intro ⟨k, hk⟩; omega
  simp only [ξs, even_two_mul, hodd_k, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg] at h1 h2
  linarith [abs_nonneg (η ()), neg_abs_le (η ()), le_abs_self (η ()),
    neg_abs_le (1 - η ()), le_abs_self (1 - η ())]

end Theorem42

/-! ### Section 2 (`e ⊆ m`), Theorem 4.3 (`e_R ⊆ m_R`), and Matrix/Riesz Inclusions -/

section Theorem43AndProp41

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Section 2 (`e ⊆ m`)**: Convergence in mean implies convergence in measure. -/
theorem convMean_imp_convMeasure {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : ∀ n, IntegrableOn (fun r : ℝ ↦ M {γ | r ≤ |ξs n γ - ξ γ|}) (Ioi 0))
    (hmean : ConvMean M ξs ξ) :
    ConvMeasure M ξs ξ := by
  intro ε hε
  have h_bound : ∀ n, M {γ | ε ≤ |ξs n γ - ξ γ|} ≤
      expectedValue M (fun γ ↦ |ξs n γ - ξ γ|) / ε := fun n ↦
    markov_ineq hM ((hξs n).sub hξ) (hInt n) hε
  have h_div_tendsto :
      Tendsto (fun n ↦ expectedValue M (fun γ ↦ |ξs n γ - ξ γ|) / ε) atTop (𝓝 0) := by
    simpa [zero_div] using hmean.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_div_tendsto
    (fun n ↦ hM.nonneg (measurableSet_le measurable_const ((hξs n).sub hξ).norm)) h_bound

/-- **Theorem 4.3 (Section 4, lines 538–570)**: Riesz convergence in mean implies Riesz
convergence in measure (`e_R ⊆ m_R`). -/
theorem rieszConvMean_imp_rieszConvMeasure {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {p : ℕ → ℝ} {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : ∀ n, IntegrableOn (fun r : ℝ ↦ M {γ | r ≤ |rieszTransform p ξs n γ - ξ γ|}) (Ioi 0))
    (hmean : RieszConvMean M p ξs ξ) :
    RieszConvMeasure M p ξs ξ :=
  convMean_imp_convMeasure hM (measurable_rieszTransform p hξs) hξ hInt hmean

/-- **Proposition 4.1 (almost sure part, `f ⊆ f_A`)**: For any regular Toeplitz matrix `A`
(`Filter.IsRegularMatrix A`), almost sure convergence implies `A`-type almost sure convergence. -/
theorem convAS_imp_matrixConvAS {M : Set Γ → ℝ} {A : ℕ → ℕ → ℝ}
    [hA : Filter.IsRegularMatrix A] {ξs : ℕ → Γ → ℝ} {ξ : Γ → ℝ}
    (hconv : ConvAS M ξs ξ) :
    MatrixConvAS M A ξs ξ := by
  obtain ⟨Λ, hΛ_meas, hΛ_one, hΛ_lim⟩ := hconv
  exact ⟨Λ, hΛ_meas, hΛ_one, fun γ hγ ↦ hA.tendsto_toeplitzTransform (hΛ_lim γ hγ)⟩

/-- **Proposition 4.1 & Line 537 (repaired `e ⊆ e_A` under nonnegative regular weights and
submodular uncertainty measures)**: If `A` is a nonnegative regular Toeplitz matrix and `M` is a
submodular uncertainty measure (`IsSubmodularCapacity M`) on bounded measurable deviations, then
convergence in mean implies `A`-type convergence in mean (`e ⊆ e_A`). -/
theorem convMean_imp_matrixConvMean_of_submodular {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (hSub : IsSubmodularCapacity M) {A : ℕ → ℕ → ℝ} [hA : Filter.IsRegularMatrix A]
    (hA_nonneg : ∀ n k, 0 ≤ A n k) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hBdd : ∀ k, ∃ B : ℝ, ∀ γ : Γ, |ξs k γ - ξ γ| ≤ B)
    (hBddξ : ∃ B : ℝ, ∀ γ : Γ, |ξ γ| ≤ B)
    (hmean : ConvMean M ξs ξ) :
    MatrixConvMean M A ξs ξ := by
  have h_diff_meas : ∀ k, Measurable (fun γ ↦ |ξs k γ - ξ γ|) := fun k ↦ ((hξs k).sub hξ).norm
  have h_diff_bdd : ∀ k, ∃ B : ℝ, ∀ γ : Γ, |(|ξs k γ - ξ γ|)| ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ := hBdd k
    exact ⟨B, fun γ ↦ by simpa only [abs_abs] using hB γ⟩
  obtain ⟨Bξ, hBξ⟩ := hBddξ
  have hξ_abs_bdd : ∃ B : ℝ, ∀ γ : Γ, |(|ξ γ|)| ≤ B :=
    ⟨Bξ, fun γ ↦ by simpa only [abs_abs] using hBξ γ⟩
  have h_sum_choquet_le : ∀ m : ℕ, ∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) →
      ∀ (f : ℕ → Γ → ℝ), (∀ k, Measurable (f k)) →
        (∀ k, ∃ B : ℝ, ∀ γ : Γ, |f k γ| ≤ B) →
        choquetIntegral M (fun γ ↦ ∑ k ∈ Finset.range m, w k * f k γ) ≤
          ∑ k ∈ Finset.range m, w k * choquetIntegral M (f k) ∧
        ∃ B : ℝ, ∀ γ : Γ, |∑ k ∈ Finset.range m, w k * f k γ| ≤ B := by
    intro m w hw f hf hf_bdd
    induction m with
    | zero =>
      refine ⟨?_, 0, fun _ ↦ by simp⟩
      have h0 : (fun γ : Γ ↦ ∑ k ∈ Finset.range 0, w k * f k γ) = (0 : Γ → ℝ) := by ext; simp
      rw [h0, choquetIntegral_zero hM.isMonotoneCapacity]
      simp
    | succ m ih =>
      obtain ⟨ih_le, B₁, hB₁⟩ := ih
      obtain ⟨B₂, hB₂⟩ := hf_bdd m
      have h_fsum_meas : Measurable (fun γ ↦ ∑ k ∈ Finset.range m, w k * f k γ) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hf k)
      have h_term_meas : Measurable (fun γ ↦ w m * f m γ) := measurable_const.mul (hf m)
      have h_term_bdd : ∃ B : ℝ, ∀ γ : Γ, |w m * f m γ| ≤ B := by
        refine ⟨w m * B₂, fun γ ↦ ?_⟩
        rw [abs_mul, abs_of_nonneg (hw m)]
        exact mul_le_mul_of_nonneg_left (hB₂ γ) (hw m)
      have h_sub := choquetIntegral_add_le hSub h_fsum_meas h_term_meas ⟨B₁, hB₁⟩ h_term_bdd
      have h_smul := choquetIntegral_smul_of_nonneg hM.isMonotoneCapacity (hf m) (hf_bdd m) (hw m)
      have h_eq_fn : (fun γ : Γ ↦ ∑ k ∈ Finset.range (m + 1), w k * f k γ) =
          fun γ ↦ (∑ k ∈ Finset.range m, w k * f k γ) + w m * f m γ := by
        ext γ; exact Finset.sum_range_succ _ _
      rw [h_eq_fn, Finset.sum_range_succ]
      refine ⟨h_sub.trans (add_le_add ih_le h_smul.le), B₁ + w m * B₂, fun γ ↦ ?_⟩
      rw [Finset.sum_range_succ]
      refine (abs_add_le _ _).trans (add_le_add (hB₁ γ) ?_)
      rw [abs_mul, abs_of_nonneg (hw m)]
      exact mul_le_mul_of_nonneg_left (hB₂ γ) (hw m)
  have h_bound : ∀ n : ℕ,
      expectedValue M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) ≤
        (∑ k ∈ Finset.range n, A n k * expectedValue M (fun γ ↦ |ξs k γ - ξ γ|)) +
          |(∑ k ∈ Finset.range n, A n k) - 1| * expectedValue M (fun γ ↦ |ξ γ|) := by
    intro n
    let g₁ : Γ → ℝ := fun γ ↦ ∑ k ∈ Finset.range n, A n k * |ξs k γ - ξ γ|
    let g₂ : Γ → ℝ := fun γ ↦ |(∑ k ∈ Finset.range n, A n k) - 1| * |ξ γ|
    have hg₁_meas : Measurable g₁ :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (h_diff_meas k)
    have hg₂_meas : Measurable g₂ := measurable_const.mul hξ.norm
    have h_step₁ := h_sum_choquet_le n (A n) (hA_nonneg n) (fun k γ ↦ |ξs k γ - ξ γ|)
      h_diff_meas h_diff_bdd
    obtain ⟨B₁, hB₁⟩ := h_step₁.2
    have hg₂_bdd : ∃ B : ℝ, ∀ γ : Γ, |g₂ γ| ≤ B := by
      refine ⟨|(∑ k ∈ Finset.range n, A n k) - 1| * Bξ, fun γ ↦ ?_⟩
      dsimp only [g₂]
      rw [abs_mul, abs_of_nonneg (abs_nonneg _), abs_abs]
      exact mul_le_mul_of_nonneg_left (hBξ γ) (abs_nonneg _)
    have h_lhs_meas :
        Measurable (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) := by
      have h_eq_abs : (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) =
          fun γ ↦ |(∑ k ∈ Finset.range n, A n k * ξs k γ) - ξ γ| := by
        ext γ; simp [Filter.toeplitzTransform_def]
      rw [h_eq_abs]
      exact ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hξs k)).sub hξ).norm
    have h_ptwise : ∀ γ : Γ,
        |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ| ≤ g₁ γ + g₂ γ := by
      intro γ
      have h_id : Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ =
          (∑ k ∈ Finset.range n, A n k * (ξs k γ - ξ γ)) +
            ((∑ k ∈ Finset.range n, A n k) - 1) * ξ γ := by
        simp only [Filter.toeplitzTransform_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
        ring
      rw [h_id]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hA_nonneg n k)]
    have h_lhs_bdd :
        ∃ B : ℝ, ∀ γ : Γ, |(|Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|)| ≤ B := by
      refine ⟨B₁ + |(∑ k ∈ Finset.range n, A n k) - 1| * Bξ, fun γ ↦ ?_⟩
      rw [abs_abs]
      have hg1_le : g₁ γ ≤ B₁ := (abs_le.mp (hB₁ γ)).2
      have hg2_le : g₂ γ ≤ |(∑ k ∈ Finset.range n, A n k) - 1| * Bξ :=
        mul_le_mul_of_nonneg_left (hBξ γ) (abs_nonneg _)
      exact (h_ptwise γ).trans (add_le_add hg1_le hg2_le)
    have h_rhs_bdd : ∃ B : ℝ, ∀ γ : Γ, |g₁ γ + g₂ γ| ≤ B :=
      ⟨B₁ + |(∑ k ∈ Finset.range n, A n k) - 1| * Bξ, fun γ ↦
        (abs_add_le _ _).trans (add_le_add (hB₁ γ) (by
          dsimp only [g₂]
          rw [abs_mul, abs_of_nonneg (abs_nonneg _), abs_abs]
          exact mul_le_mul_of_nonneg_left (hBξ γ) (abs_nonneg _)))⟩
    have h_mono := choquetIntegral_mono hM.isMonotoneCapacity h_lhs_meas (hg₁_meas.add hg₂_meas)
      h_lhs_bdd h_rhs_bdd h_ptwise
    have h_add := choquetIntegral_add_le hSub hg₁_meas hg₂_meas ⟨B₁, hB₁⟩ hg₂_bdd
    have h_smul2 := choquetIntegral_smul_of_nonneg hM.isMonotoneCapacity hξ.norm hξ_abs_bdd
      (abs_nonneg ((∑ k ∈ Finset.range n, A n k) - 1))
    have hg₁_eq : choquetIntegral M g₁ =
        choquetIntegral M (fun γ ↦ ∑ k ∈ Finset.range n, A n k * |ξs k γ - ξ γ|) := rfl
    have hg₂_eq : choquetIntegral M g₂ =
        choquetIntegral M (fun x ↦ |(∑ k ∈ Finset.range n, A n k) - 1| * ‖ξ x‖) := rfl
    have h_ev1 : (∑ k ∈ Finset.range n, A n k * expectedValue M (fun γ ↦ |ξs k γ - ξ γ|)) =
        ∑ k ∈ Finset.range n, A n k * choquetIntegral M (fun γ ↦ |ξs k γ - ξ γ|) := rfl
    have h_ev2 : expectedValue M (fun γ ↦ |ξ γ|) = choquetIntegral M (fun a ↦ ‖ξ a‖) := rfl
    rw [expectedValue_def, h_ev1, h_ev2]
    calc choquetIntegral M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|)
        ≤ choquetIntegral M (g₁ + g₂) := h_mono
      _ ≤ choquetIntegral M g₁ + choquetIntegral M g₂ := h_add
      _ ≤ (∑ k ∈ Finset.range n, A n k * choquetIntegral M (fun γ ↦ |ξs k γ - ξ γ|)) +
            |(∑ k ∈ Finset.range n, A n k) - 1| * choquetIntegral M (fun a ↦ ‖ξ a‖) := by
          rw [hg₁_eq, hg₂_eq, h_smul2]
          exact add_le_add h_step₁.1 le_rfl
  have h_t1 : Tendsto
      (fun n ↦ Filter.toeplitzTransform A (fun k ↦ expectedValue M (fun γ ↦ |ξs k γ - ξ γ|)) n)
      atTop (𝓝 0) :=
    hA.tendsto_toeplitzTransform hmean
  have h_t2 : Tendsto
      (fun n ↦ |(∑ k ∈ Finset.range n, A n k) - 1| * expectedValue M (fun γ ↦ |ξ γ|))
      atTop (𝓝 0) := by
    have h_row0 : Tendsto (fun n ↦ |(∑ k ∈ Finset.range n, A n k) - 1|) atTop (𝓝 0) := by
      have h_sub : Tendsto (fun n ↦ (∑ k ∈ Finset.range n, A n k) - (1 : ℝ)) atTop (𝓝 0) := by
        simpa [sub_self] using hA.tendsto_row_sum_one.sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [abs_zero] using h_sub.abs
    simpa [zero_mul] using h_row0.mul_const (expectedValue M (fun γ ↦ |ξ γ|))
  have h_sum_t : Tendsto (fun n ↦
      (∑ k ∈ Finset.range n, A n k * expectedValue M (fun γ ↦ |ξs k γ - ξ γ|)) +
        |(∑ k ∈ Finset.range n, A n k) - 1| * expectedValue M (fun γ ↦ |ξ γ|))
      atTop (𝓝 0) := by
    have h_eq : (fun n ↦ Filter.toeplitzTransform A
        (fun k ↦ expectedValue M (fun γ ↦ |ξs k γ - ξ γ|)) n) =
        fun n ↦ ∑ k ∈ Finset.range n, A n k * expectedValue M (fun γ ↦ |ξs k γ - ξ γ|) := by
      ext n; simp [Filter.toeplitzTransform_def]
    rw [h_eq] at h_t1
    simpa [zero_add] using h_t1.add h_t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum_t (fun n ↦ ?_) h_bound
  have h_eq : (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) =
      fun γ ↦ |(∑ k ∈ Finset.range n, A n k * ξs k γ) - ξ γ| := by
    ext γ; simp [Filter.toeplitzTransform_def]
  refine choquetIntegral_nonneg hM.isMonotoneCapacity ?_ (fun _ ↦ abs_nonneg _)
  rw [h_eq]
  exact ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hξs k)).sub hξ).norm

/-- **Section 4, line 537 (`e ⊆ e_R` under submodular uncertainty measures)**: On a submodular
uncertainty space with bounded deviations, convergence in mean implies Riesz-type convergence in
mean. -/
theorem convMean_imp_rieszConvMean_of_submodular {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (hSub : IsSubmodularCapacity M) {p : ℕ → ℝ} (hp : IsRieszWeights p)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hBdd : ∀ k, ∃ B : ℝ, ∀ γ : Γ, |ξs k γ - ξ γ| ≤ B)
    (hBddξ : ∃ B : ℝ, ∀ γ : Γ, |ξ γ| ≤ B)
    (hmean : ConvMean M ξs ξ) :
    RieszConvMean M p ξs ξ := by
  have : Filter.IsRegularMatrix (Filter.rieszKernel p) :=
    Filter.isRegularMatrix_rieszKernel (fun k ↦ (hp.1 k).le) hp.2
  have h_nn : ∀ n k, 0 ≤ Filter.rieszKernel p n k := fun n k ↦ by
    rw [Filter.rieszKernel_def]
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ (hp.1 j).le)) (hp.1 k).le
  have h_mat := convMean_imp_matrixConvMean_of_submodular hM hSub h_nn hξs hξ hBdd hBddξ hmean
  rw [rieszConvMean_iff, convMean_iff]
  rw [matrixConvMean_iff] at h_mat
  simpa only [rieszTransform_def, Filter.rieszMean_eq_toeplitzTransform] using h_mat

/-- **Proposition 4.1 & Line 537 (repaired `m ⊆ m_A` for bounded sequences)**: If `A` is a
nonnegative regular Toeplitz matrix, `M` is a submodular uncertainty measure, and `(ξ_k - ξ)` is
uniformly bounded, then convergence in measure implies `A`-type convergence in measure (`m ⊆ m_A`).
(Without uniform boundedness, `m ⊆ m_A` fails; see `counterexample_convMeasure_not_cesaro`.) -/
theorem convMeasure_imp_matrixConvMeasure_of_bounded {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (hSub : IsSubmodularCapacity M) {A : ℕ → ℕ → ℝ} [hA : Filter.IsRegularMatrix A]
    (hA_nonneg : ∀ n k, 0 ≤ A n k) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ) {K : ℝ} (hK : 0 ≤ K)
    (hBdd : ∀ k : ℕ, ∀ γ : Γ, |ξs k γ - ξ γ| ≤ K)
    (hBddξ : ∃ B : ℝ, ∀ γ : Γ, |ξ γ| ≤ B)
    (hconv : ConvMeasure M ξs ξ) :
    MatrixConvMeasure M A ξs ξ := by
  have hmean : ConvMean M ξs ξ := by
    rw [convMean_iff, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h_meas_bound : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |ξs n γ - ξ γ|) ≤
          ε / 2 + K * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} := by
      intro n
      have h_meas_diff : Measurable (fun γ ↦ |ξs n γ - ξ γ|) := ((hξs n).sub hξ).norm
      have h_nonneg : ∀ γ, 0 ≤ |ξs n γ - ξ γ| := fun _ ↦ abs_nonneg _
      rw [expectedValue_def, choquetIntegral_eq_integral_of_nonneg h_nonneg]
      have h_anti : Antitone (fun t : ℝ ↦ M {γ | t ≤ |ξs n γ - ξ γ|}) := fun s t hst ↦
        hM.mono (measurableSet_le measurable_const h_meas_diff)
          (measurableSet_le measurable_const h_meas_diff) fun γ hγ ↦ hst.trans hγ
      have h_split : (∫ t in Ioi (0 : ℝ), M {γ | t ≤ |ξs n γ - ξ γ|}) =
          (∫ t in Ioc 0 (ε / 2), M {γ | t ≤ |ξs n γ - ξ γ|}) +
            ∫ t in Ioc (ε / 2) (max (ε / 2) K), M {γ | t ≤ |ξs n γ - ξ γ|} := by
        let f : ℝ → ℝ := fun t ↦ M {γ | t ≤ |ξs n γ - ξ γ|}
        have h_hi : ∀ t : ℝ, max (ε / 2) K < t → f t = 0 := by
          intro t ht
          have h_empty : {γ : Γ | t ≤ |ξs n γ - ξ γ|} = ∅ := by
            ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact lt_of_le_of_lt ((hBdd n γ).trans (le_max_right _ _)) ht
          dsimp only [f]
          rw [h_empty, hM.measure_empty]
        have h_eq_Ioc : (∫ t in Ioi (0 : ℝ), f t) = ∫ t in (0 : ℝ)..(max (ε / 2) K), f t := by
          rw [intervalIntegral.integral_of_le (le_max_of_le_left hε2.le)]
          rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet Ioc_subset_Ioi_self]
          refine Eventually.of_forall fun t ht ↦ h_hi t ?_
          simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
          exact ht.2 ht.1
        rw [h_eq_Ioc, ← intervalIntegral.integral_add_adjacent_intervals
          (h_anti.intervalIntegrable (a := 0) (b := ε / 2))
          (h_anti.intervalIntegrable (a := ε / 2) (b := max (ε / 2) K)),
          intervalIntegral.integral_of_le hε2.le,
          intervalIntegral.integral_of_le (le_max_left _ _)]
      rw [h_split]
      have h1 : (∫ t in Ioc 0 (ε / 2), M {γ | t ≤ |ξs n γ - ξ γ|}) ≤ ε / 2 := by
        have h_const : ∫ _ in Ioc 0 (ε / 2), (1 : ℝ) = ε / 2 := by simp [hε2.le]
        have h_int1 : IntegrableOn (fun t : ℝ ↦ M {γ | t ≤ |ξs n γ - ξ γ|}) (Ioc 0 (ε / 2)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hε2.le).mp
            (h_anti.intervalIntegrable (a := 0) (b := ε / 2))
        have h_le : (∫ t in Ioc 0 (ε / 2), M {γ | t ≤ |ξs n γ - ξ γ|}) ≤
            ∫ _ in Ioc 0 (ε / 2), (1 : ℝ) :=
          setIntegral_mono_on h_int1 (integrableOn_const (by simp)) measurableSet_Ioc
            fun t _ ↦ hM.le_one (measurableSet_le measurable_const h_meas_diff)
        linarith
      have h2 : (∫ t in Ioc (ε / 2) (max (ε / 2) K), M {γ | t ≤ |ξs n γ - ξ γ|}) ≤
          K * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} := by
        by_cases hK_le : K ≤ ε / 2
        · have h_max : max (ε / 2) K = ε / 2 := max_eq_left hK_le
          rw [h_max]
          simp [mul_nonneg hK (hM.nonneg (measurableSet_le measurable_const h_meas_diff))]
        · push Not at hK_le
          have h_max : max (ε / 2) K = K := max_eq_right hK_le.le
          rw [h_max]
          have h_int2 : IntegrableOn (fun t : ℝ ↦ M {γ | t ≤ |ξs n γ - ξ γ|}) (Ioc (ε / 2) K) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hK_le.le).mp
              (h_anti.intervalIntegrable (a := ε / 2) (b := K))
          have h_le : (∫ t in Ioc (ε / 2) K, M {γ | t ≤ |ξs n γ - ξ γ|}) ≤
              ∫ _ in Ioc (ε / 2) K, M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} :=
            setIntegral_mono_on h_int2 (integrableOn_const (by simp)) measurableSet_Ioc
              fun t ht ↦ hM.mono (measurableSet_le measurable_const h_meas_diff)
                (measurableSet_le measurable_const h_meas_diff) fun γ hγ ↦ ht.1.le.trans hγ
          have h_const : ∫ _ in Ioc (ε / 2) K, M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} =
              (K - ε / 2) * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} := by
            simp [hK_le.le]
          have h_nn : 0 ≤ M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} :=
            hM.nonneg (measurableSet_le measurable_const h_meas_diff)
          nlinarith
      linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hconv (ε / 2) hε2))
      (ε / (4 * (K + 1))) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h_m := hN n hn
    have h_meas_set : MeasurableSet {γ | ε / 2 ≤ |ξs n γ - ξ γ|} :=
      measurableSet_le measurable_const ((hξs n).sub hξ).norm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg h_meas_set)] at h_m
    have h_exp_nn : 0 ≤ expectedValue M (fun γ ↦ |ξs n γ - ξ γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity ((hξs n).sub hξ).norm (fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h_exp_nn]
    have h_prod : K * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} < ε / 2 := by
      have hK1 : 0 < K + 1 := by positivity
      calc K * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|}
          ≤ (K + 1) * M {γ | ε / 2 ≤ |ξs n γ - ξ γ|} :=
            mul_le_mul_of_nonneg_right (by linarith) (hM.nonneg h_meas_set)
        _ < (K + 1) * (ε / (4 * (K + 1))) := mul_lt_mul_of_pos_left h_m hK1
        _ = ε / 4 := by field_simp [hK1.ne']
        _ < ε / 2 := by linarith
    linarith [h_meas_bound n]
  have h_mat_mean : MatrixConvMean M A ξs ξ :=
    convMean_imp_matrixConvMean_of_submodular hM hSub hA_nonneg hξs hξ
      (fun k ↦ ⟨K, hBdd k⟩) hBddξ hmean
  intro ε hε
  have h_meas_n : ∀ n : ℕ,
      Measurable (fun γ ↦ Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ) := fun n ↦ by
    have h_eq : (fun γ ↦ Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ) =
        fun γ ↦ (∑ k ∈ Finset.range n, A n k * ξs k γ) - ξ γ := by
      ext γ; simp [Filter.toeplitzTransform_def]
    rw [h_eq]
    exact (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hξs k)).sub hξ
  have h_int_n : ∀ n : ℕ,
      IntegrableOn (fun r : ℝ ↦
        M {γ | r ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) (Ioi 0) := by
    intro n
    obtain ⟨Bξ, hBξ⟩ := hBddξ
    let M_n : ℝ :=
      max 0 ((∑ k ∈ Finset.range n, A n k) * K + |(∑ k ∈ Finset.range n, A n k) - 1| * Bξ)
    have hMn_nn : 0 ≤ M_n := le_max_left _ _
    have h_bdd_n : ∀ γ : Γ,
        |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ| ≤ M_n := by
      intro γ
      have h_id : Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ =
          (∑ k ∈ Finset.range n, A n k * (ξs k γ - ξ γ)) +
            ((∑ k ∈ Finset.range n, A n k) - 1) * ξ γ := by
        simp only [Filter.toeplitzTransform_def, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
        ring
      rw [h_id]
      have h1 : |∑ k ∈ Finset.range n, A n k * (ξs k γ - ξ γ)| ≤
          (∑ k ∈ Finset.range n, A n k) * K := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hA_nonneg n k)]
          exact mul_le_mul_of_nonneg_left (hBdd k γ) (hA_nonneg n k)
      have h2 : |((∑ k ∈ Finset.range n, A n k) - 1) * ξ γ| ≤
          |(∑ k ∈ Finset.range n, A n k) - 1| * Bξ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hBξ γ) (abs_nonneg _)
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)
    have h_anti : Antitone
        (fun r : ℝ ↦ M {γ | r ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}) :=
      fun s t hst ↦
        hM.mono (measurableSet_le measurable_const (h_meas_n n).norm)
          (measurableSet_le measurable_const (h_meas_n n).norm) fun γ hγ ↦ hst.trans hγ
    let f_int : ℝ → ℝ :=
      fun r ↦ M {γ | r ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|}
    have h_int_Ioc : IntegrableOn f_int (Ioc 0 M_n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hMn_nn).mp
        (h_anti.intervalIntegrable (a := 0) (b := M_n))
    have h_eq_Ioc : EqOn ((Ioc 0 M_n).indicator f_int) f_int (Ioi 0) := by
      intro r hr
      by_cases hrM : r ≤ M_n
      · exact indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp hr, hrM⟩) f_int
      · push Not at hrM
        have h_empty :
            {γ : Γ | r ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|} = ∅ := by
          ext γ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (h_bdd_n γ) hrM
        have h_zero : f_int r = 0 := by
          dsimp only [f_int]
          rw [h_empty, hM.measure_empty]
        rw [indicator_of_notMem (fun hmem ↦ not_le_of_gt hrM (mem_Ioc.mp hmem).2), h_zero]
    have h_ind : IntegrableOn ((Ioc 0 M_n).indicator f_int) (Ioi 0) :=
      (h_int_Ioc.integrable_indicator measurableSet_Ioc).integrableOn
    exact h_ind.congr_fun h_eq_Ioc measurableSet_Ioi
  have h_bound : ∀ n, M {γ | ε ≤ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|} ≤
      expectedValue M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) / ε :=
    fun n ↦ markov_ineq hM (h_meas_n n) (h_int_n n) hε
  have h_div_tendsto :
      Tendsto
        (fun n ↦ expectedValue M (fun γ ↦ |Filter.toeplitzTransform A (fun k ↦ ξs k γ) n - ξ γ|) /
          ε)
        atTop (𝓝 0) := by
    simpa [zero_div] using h_mat_mean.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_div_tendsto
    (fun n ↦ hM.nonneg (measurableSet_le measurable_const (h_meas_n n).norm)) h_bound

/-- **Section 4, line 537 (repaired `m ⊆ m_R` for bounded sequences)**: On a submodular uncertainty
space, uniformly bounded sequences that converge in measure also Riesz-converge in measure. -/
theorem convMeasure_imp_rieszConvMeasure_of_bounded {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (hSub : IsSubmodularCapacity M) {p : ℕ → ℝ} (hp : IsRieszWeights p)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    {K : ℝ} (hK : 0 ≤ K) (hBdd : ∀ k : ℕ, ∀ γ : Γ, |ξs k γ - ξ γ| ≤ K)
    (hBddξ : ∃ B : ℝ, ∀ γ : Γ, |ξ γ| ≤ B) (hconv : ConvMeasure M ξs ξ) :
    RieszConvMeasure M p ξs ξ := by
  have : Filter.IsRegularMatrix (Filter.rieszKernel p) :=
    Filter.isRegularMatrix_rieszKernel (fun k ↦ (hp.1 k).le) hp.2
  have h_nn : ∀ n k, 0 ≤ Filter.rieszKernel p n k := fun n k ↦ by
    rw [Filter.rieszKernel_def]
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ (hp.1 j).le)) (hp.1 k).le
  have h_mat := convMeasure_imp_matrixConvMeasure_of_bounded hM hSub h_nn hξs hξ hK hBdd hBddξ hconv
  rw [rieszConvMeasure_iff, convMeasure_iff]
  rw [matrixConvMeasure_iff] at h_mat
  simpa only [rieszTransform_def, Filter.rieszMean_eq_toeplitzTransform] using h_mat

/-- **Orlicz extension of Theorem 4.3 (`e_R^φ ⊆ m_R^φ`)**: Riesz convergence in Orlicz mean
implies Riesz convergence in Orlicz measure via Lemma 3.1 (`orlicz_markov_ineq`). -/
theorem rieszConvOrliczMean_imp_rieszConvOrliczMeasure {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun) {ξs : ℕ → Γ → ℝ}
    (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : ∀ n, IntegrableOn
      (fun r : ℝ ↦ M {γ | r ≤ φ |rieszTransform p ξs n γ - ξ γ|}) (Ioi 0))
    (hmean : RieszConvOrliczMean M p φ ξs ξ) :
    RieszConvOrliczMeasure M p φ ξs ξ := by
  intro ε hε
  have hφ_cont : Continuous (fun x : ℝ ↦ φ |x|) :=
    φ.continuousOn.comp_continuous continuous_abs (fun _ ↦ abs_nonneg _)
  have hY_meas : ∀ n : ℕ, Measurable (fun γ ↦ φ |rieszTransform p ξs n γ - ξ γ|) := fun n ↦
    hφ_cont.measurable.comp ((measurable_rieszTransform p hξs n).sub hξ)
  have h_bound : ∀ n : ℕ,
      M {γ | ε ≤ φ |rieszTransform p ξs n γ - ξ γ|} ≤
        expectedValue M (fun γ ↦ φ |rieszTransform p ξs n γ - ξ γ|) / ε := by
    intro n
    have h_markov := hM.mul_measure_le_choquetIntegral (hY_meas n)
      (fun _ ↦ φ.nonneg (abs_nonneg _)) (hInt n) hε
    exact (le_div_iff₀' hε).mpr h_markov
  have h_div_tendsto :
      Tendsto
        (fun n ↦ expectedValue M (fun γ ↦ φ |rieszTransform p ξs n γ - ξ γ|) / ε)
        atTop (𝓝 0) := by
    simpa [zero_div] using hmean.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_div_tendsto
    (fun n ↦ hM.nonneg (measurableSet_le measurable_const (hY_meas n))) h_bound

/-- **Table 1, row 1 (`m ⊆ d`)**: Convergence in measure implies convergence in distribution at
every continuity point of the limit's uncertainty distribution. -/
theorem convMeasure_imp_convDist {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hconv : ConvMeasure M ξs ξ) :
    ConvDist M ξs ξ := by
  intro x hcont
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) hε2
  have h_sub_le : ∀ n : ℕ,
      uncertaintyDist M (ξs n) x ≤
        uncertaintyDist M ξ (x + δ / 2) + M {γ | δ / 2 ≤ |ξs n γ - ξ γ|} := by
    intro n
    have hm_lhs : MeasurableSet {γ | ξs n γ ≤ x} := measurableSet_le (hξs n) measurable_const
    have hm1 : MeasurableSet {γ | ξ γ ≤ x + δ / 2} := measurableSet_le hξ measurable_const
    have hm2 : MeasurableSet {γ | δ / 2 ≤ |ξs n γ - ξ γ|} :=
      measurableSet_le measurable_const ((hξs n).sub hξ).norm
    have h_sub : {γ | ξs n γ ≤ x} ⊆
        {γ | ξ γ ≤ x + δ / 2} ∪ {γ | δ / 2 ≤ |ξs n γ - ξ γ|} := by
      intro γ hγ
      simp only [mem_ofPred_eq, mem_union] at hγ ⊢
      by_contra h_not
      push Not at h_not
      have h1 : x + δ / 2 < ξ γ := h_not.1
      have h2 : |ξs n γ - ξ γ| < δ / 2 := h_not.2
      linarith [(abs_lt.mp h2).1]
    exact (hM.mono hm_lhs (hm1.union hm2) h_sub).trans (hM.measure_union_le hm1 hm2)
  have h_sub_ge : ∀ n : ℕ,
      uncertaintyDist M ξ (x - δ / 2) ≤
        uncertaintyDist M (ξs n) x + M {γ | δ / 2 ≤ |ξs n γ - ξ γ|} := by
    intro n
    have hm_lhs : MeasurableSet {γ | ξ γ ≤ x - δ / 2} := measurableSet_le hξ measurable_const
    have hm1 : MeasurableSet {γ | ξs n γ ≤ x} := measurableSet_le (hξs n) measurable_const
    have hm2 : MeasurableSet {γ | δ / 2 ≤ |ξs n γ - ξ γ|} :=
      measurableSet_le measurable_const ((hξs n).sub hξ).norm
    have h_sub : {γ | ξ γ ≤ x - δ / 2} ⊆
        {γ | ξs n γ ≤ x} ∪ {γ | δ / 2 ≤ |ξs n γ - ξ γ|} := by
      intro γ hγ
      simp only [mem_ofPred_eq, mem_union] at hγ ⊢
      by_contra h_not
      push Not at h_not
      have h1 : x < ξs n γ := h_not.1
      have h2 : |ξs n γ - ξ γ| < δ / 2 := h_not.2
      linarith [(abs_lt.mp h2).2]
    exact (hM.mono hm_lhs (hm1.union hm2) h_sub).trans (hM.measure_union_le hm1 hm2)
  have h_hi := hδ (x := x + δ / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have h_lo := hδ (x := x - δ / 2) (by
    rw [Real.dist_eq]
    have h_eq : x - δ / 2 - x = -(δ / 2) := by ring
    rw [h_eq, abs_neg, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hconv (δ / 2) (half_pos hδ_pos))) (ε / 2) hε2
  refine ⟨N, fun n hn ↦ ?_⟩
  have hm := hN n hn
  have hm_meas : MeasurableSet {γ | δ / 2 ≤ |ξs n γ - ξ γ|} :=
    measurableSet_le measurable_const ((hξs n).sub hξ).norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hm_meas)] at hm
  rw [Real.dist_eq, abs_lt]
  have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ h_hi)).2
  have h2 := (abs_lt.mp (Real.dist_eq _ _ ▸ h_lo)).1
  have hb1 := h_sub_le n
  have hb2 := h_sub_ge n
  constructor <;> linarith

/-- **Table 1, row 3 (`m_R ⊆ d_R` under Riesz convergence in measure)**: Whenever the Riesz
means converge in measure to `ξ` (for instance under `convMeasure_imp_rieszConvMeasure_of_bounded`),
they also converge in distribution (`ConvDist`) at every continuity point of `uncertaintyDist M ξ`.
-/
theorem rieszConvMeasure_imp_rieszConvDist {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hconv : RieszConvMeasure M p ξs ξ) :
    ConvDist M (rieszTransform p ξs) ξ :=
  convMeasure_imp_convDist hM (measurable_rieszTransform p hξs) hξ hconv

/-- **Table 1 (`\label{tt1}`, bottom row `m_R ∩ f_R ≠ ∅`)**: On every uncertainty space `(Γ, L, M)`
and for every Riesz weight sequence `p`, the zero sequence belongs to `m_R ∩ f_R` with limit `0`. -/
theorem exists_mem_rieszConvMeasure_inter_rieszConvAS {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) :
    ∃ (ξs : ℕ → Γ → ℝ) (ξ : Γ → ℝ),
      (∀ k, Measurable (ξs k)) ∧ Measurable ξ ∧
        RieszConvMeasure M p ξs ξ ∧ RieszConvAS M p ξs ξ := by
  refine ⟨0, 0, fun _ ↦ measurable_const, measurable_const, fun ε hε ↦ ?_,
    ⟨univ, MeasurableSet.univ, hM.measure_univ, fun _ _ ↦ ?_⟩⟩
  · have h_empty : ∀ n : ℕ, {γ : Γ | ε ≤ |rieszTransform p 0 n γ - (0 : Γ → ℝ) γ|} = ∅ := by
      intro n; ext γ; simp [rieszTransform_def, Filter.rieszMean_def, not_le.mpr hε]
    simp only [h_empty, hM.measure_empty, tendsto_const_nhds]
  · simp [rieszTransform_def, Filter.rieszMean_def]

end Theorem43AndProp41

section DistributionCounterexample

/-- **Counterexample to `d ⊆ d_R` (Section 4, line 537 and Table 1 `\label{tt1}`, line 697)**:
On `Bool` with the fair Bernoulli uncertainty measure `M {true} = M {false} = 1/2` and unit
Cesàro weights `p_k = 1`, the Rademacher sequence `ξ_k(true) = (-1)^k`, `ξ_k(false) = (-1)^{k+1}`
has constant uncertainty distribution matching `ξ(true) = 1, ξ(false) = -1` (hence `(ξ_k) ∈ d`),
yet its even Cesàro means vanish identically (`ν_{2m} ≡ 0`), so `(ξ_k)` fails to Riesz-converge to
`ξ` both in distribution (`¬ ConvDist M (rieszTransform p ξs) ξ`) and in `1`-distance
(`¬ RieszConvDistP M p 1 ξs ξ`). -/
theorem counterexample_convDist_not_rieszConvDist :
    ∃ (M : Set Bool → ℝ) (p : ℕ → ℝ) (ξs : ℕ → Bool → ℝ) (ξ : Bool → ℝ),
      IsUncertaintyMeasure M ∧ IsRieszWeights p ∧ (∀ k, Measurable (ξs k)) ∧ Measurable ξ ∧
        ConvDist M ξs ξ ∧ ¬ ConvDist M (rieszTransform p ξs) ξ ∧ ¬ RieszConvDistP M p 1 ξs ξ := by
  classical
  let M : Set Bool → ℝ := fun A ↦
    (if true ∈ A then (1 / 2 : ℝ) else 0) + (if false ∈ A then (1 / 2 : ℝ) else 0)
  let p : ℕ → ℝ := fun _ ↦ 1
  let ξs : ℕ → Bool → ℝ := fun k b ↦
    match b with
    | true => if Even k then 1 else -1
    | false => if Even k then -1 else 1
  let ξ : Bool → ℝ := fun b ↦
    match b with
    | true => 1
    | false => -1
  have hM : IsUncertaintyMeasure M := by
    rw [isUncertaintyMeasure_iff]
    refine ⟨by simp [M]; norm_num, fun A _ ↦ ?_, fun A B _ _ hAB ↦ ?_, fun A _ hsum ↦ ?_⟩
    · by_cases h1 : true ∈ A <;> by_cases h2 : false ∈ A <;> simp [M, h1, h2] <;> norm_num
    · by_cases h1 : true ∈ A <;> by_cases h2 : false ∈ A
      · simp [M, h1, h2, hAB h1, hAB h2]
      · simp only [M, h1, h2, ↓reduceIte, add_zero, hAB h1]
        split_ifs <;> norm_num
      · simp only [M, h1, h2, ↓reduceIte, zero_add, hAB h2]
        split_ifs <;> norm_num
      · simp only [M, h1, h2, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
    · have h_nonneg : ∀ n, 0 ≤ M (A n) := fun n ↦ by
        dsimp only [M]; split_ifs <;> norm_num
      by_cases h1 : true ∈ ⋃ n, A n <;> by_cases h2 : false ∈ ⋃ n, A n
      · obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp h1
        obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp h2
        have hM1 : 1 / 2 ≤ M (A n₁) := by
          dsimp only [M]; simp only [hn₁, ↓reduceIte]; split_ifs <;> norm_num
        have hM2 : 1 / 2 ≤ M (A n₂) := by
          dsimp only [M]; simp only [hn₂, ↓reduceIte]; split_ifs <;> norm_num
        have h_lhs : M (⋃ n, A n) = 1 := by simp [M, h1, h2]; norm_num
        rw [h_lhs]
        by_cases heq : n₁ = n₂
        · subst heq
          have hM1_eq : M (A n₁) = 1 := by simp [M, hn₁, hn₂]; norm_num
          linarith [hsum.le_tsum n₁ (fun n _ ↦ h_nonneg n)]
        · have h_pair := hsum.sum_le_tsum ({n₁, n₂} : Finset ℕ) (fun n _ ↦ h_nonneg n)
          rw [Finset.sum_pair heq] at h_pair
          linarith
      · obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp h1
        have h_lhs : M (⋃ n, A n) = 1 / 2 := by simp [M, h1, h2]
        have hM1 : 1 / 2 ≤ M (A n₁) := by
          dsimp only [M]; simp only [hn₁, ↓reduceIte]; split_ifs <;> norm_num
        linarith [hsum.le_tsum n₁ (fun n _ ↦ h_nonneg n)]
      · obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp h2
        have h_lhs : M (⋃ n, A n) = 1 / 2 := by simp [M, h1, h2]
        have hM2 : 1 / 2 ≤ M (A n₂) := by
          dsimp only [M]; simp only [hn₂, ↓reduceIte]; split_ifs <;> norm_num
        linarith [hsum.le_tsum n₂ (fun n _ ↦ h_nonneg n)]
      · have h_lhs : M (⋃ n, A n) = 0 := by simp [M, h1, h2]
        rw [h_lhs]
        exact tsum_nonneg h_nonneg
  have hp : IsRieszWeights p :=
    ⟨fun _ ↦ zero_lt_one, by simpa [p] using tendsto_natCast_atTop_atTop⟩
  have h_dist_eq : ∀ (k : ℕ) (x : ℝ),
      uncertaintyDist M (ξs k) x = uncertaintyDist M ξ x := by
    intro k x
    simp only [uncertaintyDist_def, M]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have heven : Even (m + m) := ⟨m, rfl⟩
      simp only [ξs, ξ, heven, ↓reduceIte, mem_ofPred_eq]
    · have hodd : ¬ Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
      simp only [ξs, ξ, hodd, ↓reduceIte, mem_ofPred_eq]
      by_cases hx1 : (1 : ℝ) ≤ x <;> by_cases hxm1 : (-1 : ℝ) ≤ x <;>
        simp [hx1, hxm1, add_comm]
  have h_conv_dist : ConvDist M ξs ξ := by
    intro x _
    simp_rw [h_dist_eq]
    exact tendsto_const_nhds
  have h_even_sum : ∀ (m : ℕ) (b : Bool), ∑ k ∈ Finset.range (2 * m), ξs k b = 0 := by
    intro m b
    induction m with
    | zero => simp
    | succ m ih =>
      have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      have hodd : ¬ Even (2 * m + 1) := by intro ⟨r, hr⟩; omega
      rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      cases b <;> simp [ξs, hodd]
  have h_even_riesz : ∀ (m : ℕ) (b : Bool), rieszTransform p ξs (2 * m) b = 0 := by
    intro m b
    rw [rieszTransform_eq_inv_mul_sum]
    simp [p, h_even_sum m b]
  refine ⟨M, p, ξs, ξ, hM, hp, fun _ ↦ Measurable.of_discrete, Measurable.of_discrete,
    h_conv_dist, ?_, ?_⟩
  · intro h_riesz_dist
    have h_cont0 : ContinuousAt (uncertaintyDist M ξ) 0 := by
      have h_ev : ∀ᶠ y in 𝓝 (0 : ℝ), uncertaintyDist M ξ y = 1 / 2 := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with y hy
        have h1 : ¬ ((1 : ℝ) ≤ y) := not_le.mpr hy.2
        have h2 : (-1 : ℝ) ≤ y := hy.1.le
        simp [uncertaintyDist_def, M, ξ, h1, h2]
      exact continuousAt_const.congr (EventuallyEq.symm h_ev)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h_riesz_dist 0 h_cont0)) (1 / 4) (by norm_num)
    have h1 := hN (2 * N) (by omega)
    have h_lhs : uncertaintyDist M (rieszTransform p ξs (2 * N)) 0 = 1 := by
      simp [uncertaintyDist_def, M, h_even_riesz]
      norm_num
    have h_rhs : uncertaintyDist M ξ 0 = 1 / 2 := by
      simp [uncertaintyDist_def, M, ξ]
    rw [h_lhs, h_rhs, Real.dist_eq] at h1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)] at h1
    linarith
  · intro h_dist_p
    rw [rieszConvDistP_iff, Metric.tendsto_atTop] at h_dist_p
    obtain ⟨N, hN⟩ := h_dist_p (1 / 2) (by norm_num)
    have h1 := hN (2 * (N + 1)) (by omega)
    have h_fn : (fun b : Bool ↦ |rieszTransform p ξs (2 * (N + 1)) b - ξ b| ^ (1 : ℝ)) =
        fun _ : Bool ↦ (1 : ℝ) := by
      ext b
      cases b <;> simp [h_even_riesz, ξ]
    have h_exp : expectedValue M
        (fun b : Bool ↦ |rieszTransform p ξs (2 * (N + 1)) b - ξ b| ^ (1 : ℝ)) = 1 := by
      rw [h_fn, expectedValue_def, choquetIntegral_const hM.isMonotoneCapacity 1, hM.measure_univ,
        mul_one]
    rw [h_exp, div_self one_ne_zero, Real.rpow_one, Real.dist_eq, sub_zero,
      abs_of_pos zero_lt_one] at h1
    linarith

end DistributionCounterexample

end Papers.arxiv_2509_03756
