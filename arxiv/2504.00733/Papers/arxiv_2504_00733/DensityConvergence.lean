module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Density Criterion for Convergence in Distribution

Formalization of the general weak-convergence density criterion (Lemma 2.1) from Section 2 of
`arXiv:2504.00733`, proved under standard Lean axioms:

1. **Convergence in distribution under $L^1$-vanishing perturbations**: if $X_n \xrightarrow{d} Z$
   and $\int |Y_n - X_n|\,dP_n \to 0$, then $Y_n \xrightarrow{d} Z$
   (`tendstoInDistribution_of_tendsto_integral_abs_sub`).
2. **Density criterion for convergence in distribution (Lemma 2.1)**: if $J_n, J$ are $L^1$-bounded
   maps on a seminormed space $F$ with uniform Lipschitz-in-$L^1$ estimates and
   $J_n(h) \xrightarrow{d} J(h)$ for all $h$ in a dense subset $D \subseteq F$, then
   $J_n(f) \xrightarrow{d} J(f)$ for all $f \in F$, and moreover $J_n(f_n) \xrightarrow{d} J(f)$
   whenever $f_n \to f$ in $F$
   (`tendstoInDistribution_of_dense_of_bound`, `tendstoInDistribution_seq_of_dense_of_bound`).

## Main declarations

* `Papers.arxiv_2504_00733.tendstoInDistribution_of_tendsto_integral_abs_sub`,
  `Papers.arxiv_2504_00733.tendstoInDistribution_of_dense_of_bound`,
  `Papers.arxiv_2504_00733.tendstoInDistribution_seq_of_dense_of_bound`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Lemma 2.1 (, lines 185–234):
    `tendstoInDistribution_of_tendsto_integral_abs_sub`,
    `tendstoInDistribution_of_dense_of_bound`,
    `tendstoInDistribution_seq_of_dense_of_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

/-! ### Density Criterion for Convergence in Distribution (Lemma 2.1) -/

section DensityConvergence

private lemma abs_integral_comp_sub_le_of_lipschitz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {g : ℝ → ℝ} {M : ℝ} (hg_bdd : ∀ x y, dist (g x) (g y) ≤ M)
    {L : ℝ≥0} (hg_lip : LipschitzWith L g) :
    |∫ ω, g (Y ω) ∂P - ∫ ω, g (X ω) ∂P| ≤ (L : ℝ) * ∫ ω, |Y ω - X ω| ∂P := by
  have hg_cont : Continuous g := hg_lip.continuous
  have hgY : Integrable (fun ω ↦ g (Y ω)) P := by
    refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (|g 0| + M) (.of_forall fun ω ↦ ?_)
    have h1 : |g (Y ω)| - |g 0| ≤ |g (Y ω) - g 0| := abs_sub_abs_le_abs_sub _ _
    have h2 : |g (Y ω) - g 0| ≤ M := by simpa [Real.dist_eq] using hg_bdd (Y ω) 0
    rw [Real.norm_eq_abs]; linarith
  have hgX : Integrable (fun ω ↦ g (X ω)) P := by
    refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (|g 0| + M) (.of_forall fun ω ↦ ?_)
    have h1 : |g (X ω)| - |g 0| ≤ |g (X ω) - g 0| := abs_sub_abs_le_abs_sub _ _
    have h2 : |g (X ω) - g 0| ≤ M := by simpa [Real.dist_eq] using hg_bdd (X ω) 0
    rw [Real.norm_eq_abs]; linarith
  have hdiff : Integrable (fun ω ↦ (L : ℝ) * |Y ω - X ω|) P :=
    (hY.sub hX).abs.const_mul (L : ℝ)
  rw [← integral_sub hgY hgX]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hgY.sub hgX).abs hdiff fun ω ↦ ?_
  simpa [Real.dist_eq, NNReal.smul_def, smul_eq_mul] using hg_lip.dist_le_mul (Y ω) (X ω)

/-- If $X_n \xrightarrow{d} Z$ and $\int |Y_n - X_n|\,dP_n \to 0$, then $Y_n \xrightarrow{d} Z$. -/
theorem tendstoInDistribution_of_tendsto_integral_abs_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P')
    (hX_int : ∀ n, Integrable (X n) (P n))
    (hY_int : ∀ n, Integrable (Y n) (P n))
    (h_sub : Tendsto (fun n ↦ ∫ ω, |Y n ω - X n ω| ∂(P n)) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P P' := by
  have hY_meas : ∀ n, AEMeasurable (Y n) (P n) := fun n ↦ (hY_int n).aemeasurable
  have hX_meas : ∀ n, AEMeasurable (X n) (P n) := fun n ↦ (hX_int n).aemeasurable
  have hZ_meas : AEMeasurable Z P' := hXZ.aemeasurable_limit
  refine ⟨hY_meas, hZ_meas, ?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).mpr
  rintro g ⟨M, hg_bdd⟩ ⟨L, hg_lip⟩
  have hg_cont : Continuous g := hg_lip.continuous
  have hX_lip := (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).mp hXZ.tendsto
    g ⟨M, hg_bdd⟩ ⟨L, hg_lip⟩
  have h_map (n : ℕ) : ∫ x, g x ∂((P n).map (Y n)) = ∫ ω, g (Y n ω) ∂(P n) :=
    integral_map (hY_meas n) (by fun_prop)
  have h_mapX (n : ℕ) : ∫ x, g x ∂((P n).map (X n)) = ∫ ω, g (X n ω) ∂(P n) :=
    integral_map (hX_meas n) (by fun_prop)
  have h_mapZ : ∫ x, g x ∂(P'.map Z) = ∫ ω, g (Z ω) ∂P' := integral_map hZ_meas (by fun_prop)
  change Tendsto (fun n ↦ ∫ x, g x ∂((P n).map (Y n))) atTop (𝓝 (∫ x, g x ∂(P'.map Z)))
  simp_rw [h_map, h_mapZ]
  change Tendsto (fun n ↦ ∫ x, g x ∂((P n).map (X n))) atTop
    (𝓝 (∫ x, g x ∂(P'.map Z))) at hX_lip
  simp_rw [h_mapX, h_mapZ] at hX_lip
  rw [Metric.tendsto_nhds] at hX_lip ⊢
  intro ε hε
  have h1 : ∀ᶠ n in atTop, (L : ℝ) * ∫ ω, |Y n ω - X n ω| ∂(P n) < ε / 2 := by
    have hlim : Tendsto (fun n ↦ (L : ℝ) * ∫ ω, |Y n ω - X n ω| ∂(P n)) atTop (𝓝 0) := by
      simpa using h_sub.const_mul (L : ℝ)
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
  filter_upwards [h1, hX_lip (ε / 2) (half_pos hε)] with n hn1 hn2
  rw [Real.dist_eq] at hn2 ⊢
  have htri := abs_sub_le (∫ ω, g (Y n ω) ∂(P n)) (∫ ω, g (X n ω) ∂(P n)) (∫ ω, g (Z ω) ∂P')
  have hlip_bd := abs_integral_comp_sub_le_of_lipschitz (hX_int n) (hY_int n) hg_bdd hg_lip
  linarith

/-- **Lemma 2.1 (first part, density extension of convergence in distribution)**: let $F$ be a
seminormed space, $D \subseteq F$ dense, and $J_n, J$ families of $L^1$-random variables indexed by
$F$ satisfying $\int |J_n(f) - J_n(h)|\,dP_n \le C \|f - h\|$ and
$\int |J(f) - J(h)|\,dP' \le C \|f - h\|$. If $J_n(h) \xrightarrow{d} J(h)$ for all $h \in D$,
then $J_n(f) \xrightarrow{d} J(f)$ for every $f \in F$. -/
theorem tendstoInDistribution_of_dense_of_bound
    {F : Type*} [SeminormedAddCommGroup F] {D : Set F} (hD : Dense D)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : ℝ} {Jn : (n : ℕ) → F → Ω n → ℝ} {J : F → Ω' → ℝ}
    (hJn_int : ∀ n f, Integrable (Jn n f) (P n))
    (hJ_int : ∀ f, Integrable (J f) P')
    (hJn_bound : ∀ n f h, ∫ ω, |Jn n f ω - Jn n h ω| ∂(P n) ≤ C * ‖f - h‖)
    (hJ_bound : ∀ f h, ∫ ω, |J f ω - J h ω| ∂P' ≤ C * ‖f - h‖)
    (h_dense : ∀ h ∈ D, TendstoInDistribution (fun n ↦ Jn n h) atTop (J h) P P')
    (f : F) :
    TendstoInDistribution (fun n ↦ Jn n f) atTop (J f) P P' := by
  refine ⟨fun n ↦ (hJn_int n f).aemeasurable, (hJ_int f).aemeasurable, ?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).mpr
  rintro g ⟨M, hg_bdd⟩ ⟨L, hg_lip⟩
  have hg_cont : Continuous g := hg_lip.continuous
  have h_map_n (n : ℕ) (u : F) :
      ∫ x, g x ∂((P n).map (Jn n u)) = ∫ ω, g (Jn n u ω) ∂(P n) :=
    integral_map (hJn_int n u).aemeasurable (by fun_prop)
  have h_map_lim (u : F) : ∫ x, g x ∂(P'.map (J u)) = ∫ ω, g (J u ω) ∂P' :=
    integral_map (hJ_int u).aemeasurable (by fun_prop)
  change Tendsto (fun n ↦ ∫ x, g x ∂((P n).map (Jn n f))) atTop (𝓝 (∫ x, g x ∂(P'.map (J f))))
  simp_rw [h_map_n, h_map_lim]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := max C 1 * ((L : ℝ) + 1)
  have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) (by positivity)
  obtain ⟨h, hhD, hfh⟩ := Metric.mem_closure_iff.mp (hD f) (ε / (3 * K)) (by positivity)
  rw [dist_eq_norm] at hfh
  have h_conv_h := (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := ℝ)).mp
    (h_dense h hhD).tendsto g ⟨M, hg_bdd⟩ ⟨L, hg_lip⟩
  change Tendsto (fun n ↦ ∫ x, g x ∂((P n).map (Jn n h))) atTop
    (𝓝 (∫ x, g x ∂(P'.map (J h)))) at h_conv_h
  simp_rw [h_map_n, h_map_lim] at h_conv_h
  filter_upwards [Metric.tendsto_nhds.mp h_conv_h (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hLC_le : (L : ℝ) * C ≤ ((L : ℝ) + 1) * max C 1 := by
    by_cases hC0 : 0 ≤ C
    · exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_max_left C 1) hC0 (by positivity)
    · push Not at hC0
      exact (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg hC0.le).trans (by positivity)
  have h_step_n {U V : Ω n → ℝ} (hU : Integrable U (P n)) (hV : Integrable V (P n))
      (hUV : ∫ ω, |U ω - V ω| ∂(P n) ≤ C * ‖f - h‖) :
      |∫ ω, g (U ω) ∂(P n) - ∫ ω, g (V ω) ∂(P n)| < ε / 3 := by
    calc |∫ ω, g (U ω) ∂(P n) - ∫ ω, g (V ω) ∂(P n)|
        ≤ (L : ℝ) * ∫ ω, |U ω - V ω| ∂(P n) :=
          abs_integral_comp_sub_le_of_lipschitz hV hU hg_bdd hg_lip
      _ ≤ (L : ℝ) * (C * ‖f - h‖) := mul_le_mul_of_nonneg_left hUV L.coe_nonneg
      _ ≤ K * ‖f - h‖ := by
          have hK_eq : K = ((L : ℝ) + 1) * max C 1 := mul_comm _ _
          rw [← mul_assoc, hK_eq]; exact mul_le_mul_of_nonneg_right hLC_le (norm_nonneg _)
      _ < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left hfh hK_pos
      _ = ε / 3 := by field_simp
  have h_step_lim {U V : Ω' → ℝ} (hU : Integrable U P') (hV : Integrable V P')
      (hUV : ∫ ω, |U ω - V ω| ∂P' ≤ C * ‖f - h‖) :
      |∫ ω, g (U ω) ∂P' - ∫ ω, g (V ω) ∂P'| < ε / 3 := by
    calc |∫ ω, g (U ω) ∂P' - ∫ ω, g (V ω) ∂P'|
        ≤ (L : ℝ) * ∫ ω, |U ω - V ω| ∂P' :=
          abs_integral_comp_sub_le_of_lipschitz hV hU hg_bdd hg_lip
      _ ≤ (L : ℝ) * (C * ‖f - h‖) := mul_le_mul_of_nonneg_left hUV L.coe_nonneg
      _ ≤ K * ‖f - h‖ := by
          have hK_eq : K = ((L : ℝ) + 1) * max C 1 := mul_comm _ _
          rw [← mul_assoc, hK_eq]; exact mul_le_mul_of_nonneg_right hLC_le (norm_nonneg _)
      _ < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left hfh hK_pos
      _ = ε / 3 := by field_simp
  have h1 := h_step_n (hJn_int n f) (hJn_int n h) (hJn_bound n f h)
  have h3 := h_step_lim (hJ_int f) (hJ_int h) (hJ_bound f h)
  rw [abs_sub_comm] at h3
  have ht1 := abs_sub_le (∫ ω, g (Jn n f ω) ∂(P n)) (∫ ω, g (Jn n h ω) ∂(P n))
    (∫ ω, g (J f ω) ∂P')
  have ht2 := abs_sub_le (∫ ω, g (Jn n h ω) ∂(P n)) (∫ ω, g (J h ω) ∂P')
    (∫ ω, g (J f ω) ∂P')
  linarith

/-- **Lemma 2.1 (second part, sequence extension of convergence in distribution)**: under the
assumptions of `tendstoInDistribution_of_dense_of_bound`, if $f_n \to f$ in $F$ and
$\int |J_n(f_n) - J_n(f)|\,dP_n \le C \|f_n - f\|$, then $J_n(f_n) \xrightarrow{d} J(f)$. -/
theorem tendstoInDistribution_seq_of_dense_of_bound
    {F : Type*} [SeminormedAddCommGroup F] {D : Set F} (hD : Dense D)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : ℝ} {Jn : (n : ℕ) → F → Ω n → ℝ} {J : F → Ω' → ℝ}
    (hJn_int : ∀ n f, Integrable (Jn n f) (P n))
    (hJ_int : ∀ f, Integrable (J f) P')
    (hJn_bound : ∀ n f h, ∫ ω, |Jn n f ω - Jn n h ω| ∂(P n) ≤ C * ‖f - h‖)
    (hJ_bound : ∀ f h, ∫ ω, |J f ω - J h ω| ∂P' ≤ C * ‖f - h‖)
    (h_dense : ∀ h ∈ D, TendstoInDistribution (fun n ↦ Jn n h) atTop (J h) P P')
    {fn : ℕ → F} {f : F} (hfn : Tendsto fn atTop (𝓝 f)) :
    TendstoInDistribution (fun n ↦ Jn n (fn n)) atTop (J f) P P' := by
  have hf := tendstoInDistribution_of_dense_of_bound hD hJn_int hJ_int hJn_bound hJ_bound h_dense f
  refine tendstoInDistribution_of_tendsto_integral_abs_sub hf (fun n ↦ hJn_int n f)
    (fun n ↦ hJn_int n (fn n)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n ↦ max C 0 * ‖fn n - f‖) ?_
    (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ (hJn_bound n (fn n) f).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
  have hnorm : Tendsto (fun n ↦ ‖fn n - f‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (sub_self f ▸ hfn.sub tendsto_const_nhds)
  simpa using hnorm.const_mul (max C 0)

end DensityConvergence

end Papers.arxiv_2504_00733
