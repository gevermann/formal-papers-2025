module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012, https://arxiv.org/abs/2512.10012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10012.AppendixResults
public import Papers.arxiv_2512_10012.ChernoffOptimization
public import Papers.arxiv_2512_10012.CumulantBounds
public import Papers.arxiv_2512_10012.Definitions

/-!
# Main Theorems: Banach-Space Fuk–Nagaev Inequalities (arXiv:2512.10012)

Main theorems and corollaries of Mollenhauer–Fiedler (2025), *"Fuk–Nagaev inequality in smooth
Banach spaces: Optimum bounds for distributions of heavy-tailed martingales"* (`arXiv:2512.10012`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Core quantile assembly (`fukNagaev_core_quantile_bound`)**: combines the submartingale
   quantile maximal inequality (`submartingale_quantile_max_le_integratedQuantile`), subadditivity
   and variational representation of `integratedQuantileFun` (`integratedQuantile_add_le`,
   `integratedQuantile_eq_variational`, `integratedQuantile_le_entropicQuantile`), the linear-`D`
   drift cumulant generating function bound (`log_half_integral_exp_norm_le_cgf_drift`), and the
   linear-`D` inverse-Legendre Chernoff optimization (`quantile_bound_of_cgf_bound_linear`).
2. **Fuk–Nagaev confidence bounds (Theorem 2.2)**:
   * `fukNagaev_normalized_confidence_bound_sqrt_D` and `fukNagaev_normalized_confidence_bound`:
     unconditional confidence bounds for normalized (`C_q = 1`) martingales in any `(2, D)`-smooth
     Banach space via uncentered clamped truncations and drift control.
   * `fukNagaev_confidence_bound_sqrt_D` and `fukNagaev_confidence_bound`: unconditional confidence
     bounds for arbitrary `0 ≤ σ`, `0 ≤ Cq` with linear-in-`D` polynomial constant
     `fnLinConst q D`.
   * `fukNagaev_confidence_bound_of_three_lt`: exact Theorem 2.2 for `3 < q` with constant
     `fnConst q D`.
   * `fukNagaev_hilbert_confidence_bound`: exact Theorem 2.2 in real Hilbert spaces (`D = 1`) for
     all `2 < q` with constant `fnConst q 1`.
3. **Fuk–Nagaev tail bounds (Corollary 2.3)**:
   * `fukNagaev_tail_bound`: unconditional tail bound for all `2 < q`, `0 < σ`, `0 ≤ Cq`, `0 < t`
     with `fnLinConst q D`.
   * `fukNagaev_tail_bound_of_three_lt`: exact Corollary 2.3 for `3 < q` with `fnConst q D`.
   * `fukNagaev_hilbert_tail_bound`: exact Corollary 2.3 in real Hilbert spaces (`D = 1`) for
     all `2 < q` with `fnConst q 1`.
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal

/-! ### Private quantile, drift-CGF, and zero-variation helpers -/

private lemma measureReal_le_of_quantileFun_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u b : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hq : quantileFun μ u X ≤ b) :
    1 - u ≤ μ.real {ω | X ω ≤ b} := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hcdf := Measure.le_cdf_upperQuantile (μ.map X) (by linarith [hu.1] : 1 - u < 1)
  rw [Measure.cdf_map μ X hX _, ← quantileFun_apply] at hcdf
  exact hcdf.trans (measureReal_mono fun _ hω ↦ le_trans hω hq)

private lemma integratedQuantileFun_le_inv_mul_integral_of_nonneg {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) {Y : Ω → ℝ} (hY : Integrable Y μ) (hY_nn : 0 ≤ᵐ[μ] Y) :
    integratedQuantileFun μ u Y ≤ u⁻¹ * ∫ ω, Y ω ∂μ := by
  rw [integratedQuantile_eq_variational hu hY]
  have hbdd : BddBelow (Set.range fun t : ℝ ↦ t + (∫ ω, max (Y ω - t) 0 ∂μ) / u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_or_gt 0 t with ht | ht
    · exact add_nonneg ht (div_nonneg (integral_nonneg fun _ ↦ le_max_right _ _) hu.1.le)
    · have hint_ge : -t ≤ ∫ ω, max (Y ω - t) 0 ∂μ := by
        have h1 := integral_mono_ae (integrable_const (-t))
          ((hY.sub (integrable_const t)).sup (integrable_zero Ω ℝ μ))
          (hY_nn.mono fun ω hω ↦ le_trans (by linarith [show (0 : ℝ) ≤ Y ω from hω])
            (le_max_left (Y ω - t) 0))
        rwa [integral_const, probReal_univ, one_smul] at h1
      have hdiv_ge : -t ≤ (∫ ω, max (Y ω - t) 0 ∂μ) / u :=
        ((le_div_iff₀ hu.1).mpr (by nlinarith [hu.2])).trans
          (div_le_div_of_nonneg_right hint_ge hu.1.le)
      linarith
  have hle := csInf_le hbdd ⟨(0 : ℝ), rfl⟩
  dsimp only at hle
  refine hle.trans_eq ?_
  rw [zero_add, div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (hY_nn.mono fun ω hω ↦ by dsimp only; rw [sub_zero]; exact max_eq_left hω)

private lemma adapted_norm_bdd_of_inc_bdd {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] {Mtilde : ℕ → Ω → E} {L : ℝ} {n : ℕ}
    (hMt_zero : Mtilde 0 = 0)
    (hξ_bdd : ∀ k < n, ∀ᵐ ω ∂μ, ‖Mtilde (k + 1) ω - Mtilde k ω‖ ≤ L) :
    ∀ k ≤ n, ∀ᵐ ω ∂μ, ‖Mtilde k ω‖ ≤ (k : ℝ) * L := by
  intro k
  induction k with
  | zero => intro _; filter_upwards with ω; simp [hMt_zero]
  | succ k ih =>
    intro hkn
    filter_upwards [ih (Nat.le_of_succ_le hkn), hξ_bdd k (Nat.lt_of_succ_le hkn)] with ω h1 h2
    have hsplit : Mtilde (k + 1) ω = Mtilde k ω + (Mtilde (k + 1) ω - Mtilde k ω) := by abel
    rw [hsplit]
    calc ‖Mtilde k ω + (Mtilde (k + 1) ω - Mtilde k ω)‖
        ≤ ‖Mtilde k ω‖ + ‖Mtilde (k + 1) ω - Mtilde k ω‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * L + L := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring

private lemma integratedQuantile_norm_le_invLegendre_drift {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {ℱ : Filtration ℕ m0} {Mtilde : ℕ → Ω → E} {q L σ c u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hL : 0 < L) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hMt_adapt : StronglyAdapted ℱ Mtilde) (hMt_zero : Mtilde 0 = 0)
    (hξ_bdd : ∀ k < n, ∀ᵐ ω ∂μ, ‖Mtilde (k + 1) ω - Mtilde k ω‖ ≤ L)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1)
    (hdrift : (fun ω ↦ ∑ k ∈ Finset.range n,
      ‖μ[fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω' | ℱ k] ω‖) ≤ᵐ[μ] fun _ ↦ c) :
    integratedQuantileFun μ u (fun ω ↦ ‖Mtilde n ω‖) ≤
      invLegendre (fun t ↦ t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t))
        (Real.log (2 / u)) := by
  have hMt_bdd := adapted_norm_bdd_of_inc_bdd hMt_zero hξ_bdd
  have hMt_norm_int : Integrable (fun ω ↦ ‖Mtilde n ω‖) μ :=
    Integrable.mono' (integrable_const ((n : ℝ) * L))
      (((hMt_adapt n).mono (ℱ.le n)).norm.aestronglyMeasurable)
      (by
        filter_upwards [hMt_bdd n le_rfl] with ω hω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hω)
  have hexp_int : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ Real.exp (t * ‖Mtilde n ω‖)) μ :=
    fun t ht ↦ by
      refine Integrable.mono' (integrable_const (Real.exp (t * ((n : ℝ) * L)))) ?_ ?_
      · exact Real.continuous_exp.comp_aestronglyMeasurable
          (((hMt_adapt n).mono (ℱ.le n)).norm.aestronglyMeasurable.const_mul t)
      · filter_upwards [hMt_bdd n le_rfl] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht.le)
  rw [invLegendre_apply]
  refine le_csInf
    ⟨(1 : ℝ)⁻¹ * (1 * c + D * (fnEll0 σ 1 + fnEll1 σ q 1 + fnEll2 q L 1) + Real.log (2 / u)),
      ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hent_le : (integratedQuantileFun μ u (fun ω ↦ ‖Mtilde n ω‖) : EReal) ≤
      ((t⁻¹ * Real.log ((∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ) / u) : ℝ) : EReal) := by
    refine (integratedQuantile_le_entropicQuantile hu hMt_norm_int).trans ?_
    rw [entropicQuantileFun_def]
    exact (iInf_le _ ⟨t, ht_pos⟩).trans_eq (by simp only [hexp_int t ht_pos, ↓reduceIte])
  rw [EReal.coe_le_coe_iff] at hent_le
  refine hent_le.trans ?_
  have hint_pos : 0 < ∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ := by
    have h1_le : ∫ _ : Ω, (1 : ℝ) ∂μ ≤ ∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ :=
      integral_mono (integrable_const 1) (hexp_int t ht_pos) fun ω ↦
        Real.one_le_exp (mul_nonneg ht_pos.le (norm_nonneg _))
    rw [integral_const, probReal_univ, one_smul] at h1_le
    linarith
  let ξ : ℕ → Ω → E := fun k ω ↦ if k = 0 then 0 else Mtilde k ω - Mtilde (k - 1) ω
  have hMt_step : ∀ i, Mtilde (i + 1) = Mtilde i + ξ (i + 1) := fun i ↦ by
    ext ω; dsimp only [ξ]; simp
  have hξ_eq : ∀ i ω', ξ (i + 1) ω' = Mtilde (i + 1) ω' - Mtilde i ω' := fun i ω' ↦ by
    dsimp only [ξ]; simp
  have hξ2_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (2 : ℝ)) μ := fun i hi ↦ by
    refine Integrable.mono' (integrable_const (L ^ (2 : ℝ)))
      ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (((hMt_adapt (i + 1)).mono (ℱ.le (i + 1))).sub
          ((hMt_adapt i).mono (ℱ.le i))).norm.aestronglyMeasurable) ?_
    filter_upwards [hξ_bdd i hi] with ω hω
    dsimp only [ξ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω (by norm_num)
  have hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ := fun i hi ↦ by
    refine Integrable.mono' (integrable_const (L ^ q))
      ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
        (((hMt_adapt (i + 1)).mono (ℱ.le (i + 1))).sub
          ((hMt_adapt i).mono (ℱ.le i))).norm.aestronglyMeasurable) ?_
    filter_upwards [hξ_bdd i hi] with ω hω
    dsimp only [ξ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω (by linarith)
  have hcgf := log_half_integral_exp_norm_le_cgf_drift (D := D) hq hσ hL ht_pos
    hMt_adapt hMt_zero hMt_step hξ_bdd hξ2_int hξq_int
    (hsum2.mono fun ω hω ↦ by simpa only [Finset.sum_apply, hξ_eq, Real.rpow_two] using hω)
    (hsumq.mono fun ω hω ↦ by simpa only [Finset.sum_apply, hξ_eq] using hω)
    (hdrift.mono fun ω hω ↦ by
      simpa only [show ∀ i, ξ (i + 1) = fun ω' ↦ Mtilde (i + 1) ω' - Mtilde i ω' from
        fun i ↦ funext (hξ_eq i)] using hω)
  have h2u_pos : 0 < 2 / u := div_pos two_pos hu.1
  have hlog_eq : Real.log ((∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ) / u) =
      Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ) + Real.log (2 / u) := by
    have heq : (∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ) / u =
        ((1 / 2) * ∫ ω, Real.exp (t * ‖Mtilde n ω‖) ∂μ) * (2 / u) := by
      field_simp [hu.1.ne']
    rw [heq, Real.log_mul (mul_ne_zero (by norm_num) hint_pos.ne') h2u_pos.ne']
  rw [hlog_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hcgf _) (inv_nonneg.mpr ht_pos.le)

private lemma martingale_eq_sum_increments {Ω E : Type*} {M : ℕ → Ω → E} [AddCommGroup E]
    (hM0 : M 0 = 0) (n : ℕ) (ω : Ω) :
    M n ω = ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) := by
  induction n with
  | zero => simp [hM0]
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; abel

private lemma ae_forall_lt_of_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (P : ℕ → Ω → Prop) (h : ∀ k < n, ∀ᵐ ω ∂μ, P k ω) :
    ∀ᵐ ω ∂μ, ∀ k < n, P k ω :=
  ae_all_iff.mpr fun k ↦ by
    by_cases hk : k < n
    · exact (h k hk).mono fun ω hω _ ↦ hω
    · exact Eventually.of_forall fun _ hlt ↦ absurd hlt hk

private lemma integrable_sum_range {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < n, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < n, Integrable (f k) μ) :
    ∫ ω, (∑ k ∈ Finset.range n, f k ω) ∂μ = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range k f fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      (hf k (Nat.lt_succ_self k)), ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]

private lemma martingaleRunningMax_ae_zero_of_sum_condExp_rpow_le_zero {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E} {q : ℝ} {n : ℕ} (hq : 0 < q) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 0) :
    martingaleRunningMax M n =ᵐ[μ] 0 := by
  have hint_sum_le : ∑ k ∈ Finset.range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ q ∂μ ≤ 0 := by
    have hce_sum : ∑ k ∈ Finset.range n, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ q ∂μ =
        ∫ ω, (∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ω) ∂μ := by
      rw [integral_sum_range n _ fun _ _ ↦ integrable_condExp]
      exact Finset.sum_congr rfl fun k _ ↦ (integral_condExp (ℱ.le k)).symm
    rw [hce_sum]
    refine (integral_mono_ae (integrable_sum_range n _ fun _ _ ↦ integrable_condExp)
      (integrable_const (0 : ℝ)) ?_).trans_eq (integral_zero Ω ℝ)
    filter_upwards [hsumq] with ω hω
    simpa only [Finset.sum_apply] using hω
  have hinc_zero : ∀ k < n, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω = 0 := fun k hk ↦ by
    have hnn : ∀ j ∈ Finset.range n, 0 ≤ ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ q ∂μ := fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
    have hle0 : ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ q ∂μ ≤ 0 :=
      (Finset.single_le_sum hnn (Finset.mem_range.mpr hk)).trans hint_sum_le
    have heq0 : ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ q ∂μ = 0 :=
      le_antisymm hle0 (hnn k (Finset.mem_range.mpr hk))
    have hae0 : (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
        (hξ_int k hk)).mp heq0
    filter_upwards [hae0] with ω hω
    have hnorm0 : ‖M (k + 1) ω - M k ω‖ = 0 :=
      (Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp hω
    exact norm_eq_zero.mp hnorm0
  filter_upwards [ae_forall_lt_of_ae n _ hinc_zero] with ω hω
  have hM_zero_le : ∀ i ≤ n, M i ω = 0 := fun i hi ↦ by
    rw [martingale_eq_sum_increments hM_zero i ω]
    exact Finset.sum_eq_zero fun k hk ↦ hω k ((Finset.mem_range.mp hk).trans_le hi)
  rw [Pi.zero_apply]
  refine le_antisymm ?_ (martingaleRunningMax_nonneg M n ω)
  rw [martingaleRunningMax_def]
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    rw [hM_zero_le i (Finset.mem_Icc.mp hi).2, norm_zero]
  · exact le_rfl

private lemma sqrt_le_self_of_one_le {D : ℝ} (hD : 1 ≤ D) : Real.sqrt D ≤ D := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hsq : Real.sqrt D ^ 2 ≤ D ^ 2 := by rw [Real.sq_sqrt hD0]; nlinarith
  nlinarith [Real.sqrt_nonneg D]

/-! ### Core quantile assembly -/

/-- **Core quantile assembly**: given a martingale `M` and an adapted approximating process
`Mtilde` (`Mtilde 0 = 0`) with uniform increment bound `L = (2 / u) ^ (1 / q)`, cumulative
conditional variance `≤ᵐ σ^2`, cumulative conditional `q`-th moment `≤ᵐ 1`, predictable drift sum
`≤ᵐ c = 1 / (2 * q * L ^ (q - 1))`, and `L^1` approximation error `∫ ‖M n - Mtilde n‖ ≤ c`, the
upper-tail quantile of `martingaleRunningMax M n` at level `u` is bounded by
`√D * σ * √(2 * log(2 / u)) + fnLinConst q D * (2 / u) ^ (1 / q)`. -/
theorem fukNagaev_core_quantile_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M Mtilde : ℕ → Ω → E} {q σ u : ℝ} {n : ℕ} (hq : 2 < q) (hσ : 0 ≤ σ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ)
    (hMt_adapt : StronglyAdapted ℱ Mtilde) (hMt_zero : Mtilde 0 = 0)
    (hξ_bdd : ∀ k < n, ∀ᵐ ω ∂μ, ‖Mtilde (k + 1) ω - Mtilde k ω‖ ≤ (2 / u) ^ (1 / q))
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1)
    (hdrift : (fun ω ↦ ∑ k ∈ Finset.range n,
      ‖μ[fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω' | ℱ k] ω‖) ≤ᵐ[μ]
        fun _ ↦ 1 / (2 * q * ((2 / u) ^ (1 / q)) ^ (q - 1)))
    (herr : ∫ ω, ‖M n ω - Mtilde n ω‖ ∂μ ≤
      1 / (2 * q * ((2 / u) ^ (1 / q)) ^ (q - 1))) :
    quantileFun μ u (martingaleRunningMax M n) ≤
      Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * (2 / u) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have h2u_pos : 0 < 2 / u := div_pos two_pos hu.1
  let L : ℝ := (2 / u) ^ (1 / q)
  have hL : 0 < L := Real.rpow_pos_of_pos h2u_pos _
  have hstep1 : quantileFun μ u (martingaleRunningMax M n) ≤
      integratedQuantileFun μ u (fun ω ↦ ‖M n ω‖) :=
    submartingale_quantile_max_le_integratedQuantile hM_mart.norm
      (fun _ _ ↦ norm_nonneg _) n hu
  have hMt_int : Integrable (Mtilde n) μ :=
    Integrable.mono' (integrable_const ((n : ℝ) * L))
      ((hMt_adapt n).mono (ℱ.le n)).aestronglyMeasurable
      (adapted_norm_bdd_of_inc_bdd hMt_zero hξ_bdd n le_rfl)
  have hdiff_int : Integrable (fun ω ↦ ‖M n ω - Mtilde n ω‖) μ :=
    ((hM_mart.integrable n).sub hMt_int).norm
  have hMt_norm_int : Integrable (fun ω ↦ ‖Mtilde n ω‖) μ := hMt_int.norm
  have hstep2 : integratedQuantileFun μ u (fun ω ↦ ‖M n ω‖) ≤
      integratedQuantileFun μ u (fun ω ↦ ‖M n ω - Mtilde n ω‖) +
        integratedQuantileFun μ u (fun ω ↦ ‖Mtilde n ω‖) :=
    (integratedQuantile_mono_ae hu (hM_mart.integrable n).norm (hdiff_int.add hMt_norm_int)
      (ae_of_all _ fun ω ↦ by
        simpa only [Pi.add_apply, sub_add_cancel] using
          norm_add_le (M n ω - Mtilde n ω) (Mtilde n ω))).trans
      (integratedQuantile_add_le hu hdiff_int hMt_norm_int)
  have herr_iq : integratedQuantileFun μ u (fun ω ↦ ‖M n ω - Mtilde n ω‖) ≤
      1 / (4 * q) * L := by
    refine (integratedQuantileFun_le_inv_mul_integral_of_nonneg hu hdiff_int
      (ae_of_all _ fun _ ↦ norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hu.1.le)).trans_eq ?_
    have hL_pow : L ^ (q - 1) * L = 2 / u := by
      calc L ^ (q - 1) * L = L ^ (q - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (q - 1 + 1) := (Real.rpow_add hL _ _).symm
        _ = ((2 / u) ^ (1 / q)) ^ q := by rw [sub_add_cancel]
        _ = (2 / u) ^ (1 / q * q) := (Real.rpow_mul h2u_pos.le _ _).symm
        _ = 2 / u := by rw [one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hLp_pos : 0 < L ^ (q - 1) := Real.rpow_pos_of_pos hL _
    calc u⁻¹ * (1 / (2 * q * L ^ (q - 1)))
        = (u⁻¹ * L) / (2 * q * (L ^ (q - 1) * L)) := by
            field_simp [hu.1.ne', hq0.ne', hLp_pos.ne', hL.ne']
      _ = (u⁻¹ * L) / (2 * q * (2 / u)) := by rw [hL_pow]
      _ = 1 / (4 * q) * L := by field_simp [hu.1.ne', hq0.ne']; ring
  have hmt_iq := integratedQuantile_norm_le_invLegendre_drift (D := D) hq hσ hL hu
    hMt_adapt hMt_zero hξ_bdd hsum2 hsumq hdrift
  have hopt := quantile_bound_of_cgf_bound_linear hq (IsTwoSmoothWith.one_le_const E D) hσ hu
  dsimp only at hopt
  dsimp only [L] at herr_iq hmt_iq
  linarith

/-! ### Theorem 2.2: Fuk–Nagaev confidence bounds -/

/-- **Normalized Fuk–Nagaev confidence bound with `√D` variance factor**: for any martingale `M`
(`M 0 = 0`) in a `(2, D)`-smooth Banach space with `2 < q`, `0 ≤ σ`, `u ∈ (0, 1)`, cumulative
conditional variance `≤ σ^2`, and cumulative conditional `q`-th moment `≤ 1`,
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le \sqrt{D} \sigma \sqrt{2\log(2/u)} +
  c^{\mathrm{lin}}_{q,D} (2/u)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_normalized_confidence_bound_sqrt_D {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * (2 / u) ^ (1 / q)} := by
  have hq0 : 0 < q := by linarith
  have h2u_pos : 0 < 2 / u := div_pos two_pos hu.1
  let L : ℝ := (2 / u) ^ (1 / q)
  have hL : 0 < L := Real.rpow_pos_of_pos h2u_pos _
  let ξ : ℕ → Ω → E := fun k ω ↦ M (k + 1) ω - M k ω
  let ξtilde : ℕ → Ω → E := fun k ω ↦ if k < n then clampedTrunc L (ξ k ω) else 0
  let Mtilde : ℕ → Ω → E := fun k ω ↦ ∑ i ∈ Finset.range k, ξtilde i ω
  have hξ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦
    (hM_mart.stronglyAdapted (k + 1)).sub
      ((hM_mart.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k)))
  have hξ_zero : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    have h1 := condExp_sub (hM_mart.integrable (k + 1)) (hM_mart.integrable k) (ℱ k)
    have h2 := hM_mart.condExp_ae_eq (Nat.le_succ k)
    have h3 := hM_mart.condExp_ae_eq (le_rfl : k ≤ k)
    filter_upwards [h1, h2, h3] with ω ha hb hc
    rw [Pi.sub_apply] at ha
    rw [Nat.succ_eq_add_one] at hb
    change μ[M (k + 1) - M k | ℱ k] ω = 0
    rw [ha, hb, hc, sub_self]
  have hξt_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξtilde k) := fun k ↦ by
    dsimp only [ξtilde]
    split_ifs with hk
    · exact stronglyMeasurable_clampedTrunc_comp hL.le (hξ_sm k)
    · exact stronglyMeasurable_const
  have hMt_adapt : StronglyAdapted ℱ Mtilde := fun k ↦ by
    induction k with
    | zero => simp [Mtilde, stronglyMeasurable_const]
    | succ k ih =>
      have hstep : Mtilde (k + 1) = Mtilde k + ξtilde k := by
        ext ω; simp [Mtilde, Finset.sum_range_succ]
      rw [hstep]
      exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hξt_sm k)
  have hMt_zero : Mtilde 0 = 0 := by ext ω; simp [Mtilde]
  have hMt_step : ∀ k < n, ∀ ω, Mtilde (k + 1) ω - Mtilde k ω = clampedTrunc L (ξ k ω) :=
    fun k hk ω ↦ by simp [Mtilde, ξtilde, hk, Finset.sum_range_succ]
  have hξ_bdd : ∀ k < n, ∀ᵐ ω ∂μ, ‖Mtilde (k + 1) ω - Mtilde k ω‖ ≤ L := fun k hk ↦
    ae_of_all _ fun ω ↦ by rw [hMt_step k hk ω]; exact norm_clampedTrunc_le hL.le _
  have hsum2_t : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
    have hterm : ∀ k < n,
        μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ]
          μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] := fun k hk ↦ by
      have hsm : StronglyMeasurable (ξ k) := (hξ_sm k).mono (ℱ.le (k + 1))
      have h2_int : Integrable (fun ω' ↦ ‖ξ k ω'‖ ^ 2) μ := by
        refine ((integrable_const (1 : ℝ)).add (hξ_int k hk)).mono'
          (hsm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply, ξ]
        rcases le_or_gt ‖M (k + 1) ω - M k ω‖ 1 with h1 | h1
        · have : ‖M (k + 1) ω - M k ω‖ ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg (M (k + 1) ω - M k ω)]
          linarith [Real.rpow_nonneg (norm_nonneg (M (k + 1) ω - M k ω)) q]
        · have hle : ‖M (k + 1) ω - M k ω‖ ^ (2 : ℝ) ≤ ‖M (k + 1) ω - M k ω‖ ^ q :=
            Real.rpow_le_rpow_of_exponent_le h1.le hq.le
          rw [Real.rpow_two] at hle
          linarith
      have ht2_int : Integrable (fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ 2) μ := by
        simp_rw [hMt_step k hk]
        exact h2_int.mono'
          ((stronglyMeasurable_clampedTrunc_comp hL.le hsm).norm.pow 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTrunc_le_norm hL.le _) 2)
      refine condExp_mono ht2_int h2_int (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [hMt_step k hk ω]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTrunc_le_norm hL.le _) 2
    filter_upwards [ae_forall_lt_of_ae n _ hterm, hsum2] with ω hω hωσ
    simp only [Finset.sum_apply] at hωσ ⊢
    exact (Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)).trans hωσ
  have hsumq_t : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1 := by
    have hterm : ∀ k < n,
        μ[fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ q | ℱ k] ≤ᵐ[μ]
          μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] := fun k hk ↦ by
      have hsm : StronglyMeasurable (ξ k) := (hξ_sm k).mono (ℱ.le (k + 1))
      have htq_int : Integrable (fun ω' ↦ ‖Mtilde (k + 1) ω' - Mtilde k ω'‖ ^ q) μ := by
        simp_rw [hMt_step k hk]
        exact (hξ_int k hk).mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).comp_stronglyMeasurable
            (stronglyMeasurable_clampedTrunc_comp hL.le hsm)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
            exact Real.rpow_le_rpow (norm_nonneg _) (norm_clampedTrunc_le_norm hL.le _) hq0.le)
      refine condExp_mono htq_int (hξ_int k hk) (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [hMt_step k hk ω]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_clampedTrunc_le_norm hL.le _) hq0.le
    filter_upwards [ae_forall_lt_of_ae n _ hterm, hsumq] with ω hω hωC
    simp only [Finset.sum_apply] at hωC ⊢
    exact (Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)).trans hωC
  have hdrift : (fun ω ↦ ∑ k ∈ Finset.range n,
      ‖μ[fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω' | ℱ k] ω‖) ≤ᵐ[μ]
        fun _ ↦ 1 / (2 * q * L ^ (q - 1)) := by
    have hterm : ∀ k < n, ∀ᵐ ω ∂μ,
        ‖μ[fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω' | ℱ k] ω‖ ≤
          μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω / (2 * q * L ^ (q - 1)) := fun k hk ↦ by
      have heq : (fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω') =
          fun ω' ↦ clampedTrunc L (ξ k ω') := funext (hMt_step k hk)
      rw [heq]
      exact norm_condExp_clampedTrunc_ae_le (ℱ := ℱ) hq.le hL k
        ((hξ_sm k).mono (ℱ.le (k + 1))) (hξ_int k hk) (hξ_zero k)
    filter_upwards [ae_forall_lt_of_ae n _ hterm, hsumq] with ω hω hωC
    simp only [Finset.sum_apply] at hωC
    calc ∑ k ∈ Finset.range n, ‖μ[fun ω' ↦ Mtilde (k + 1) ω' - Mtilde k ω' | ℱ k] ω‖
        ≤ ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω / (2 * q * L ^ (q - 1)) :=
          Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω) / (2 * q * L ^ (q - 1)) := by
          rw [Finset.sum_div]
      _ ≤ 1 / (2 * q * L ^ (q - 1)) := div_le_div_of_nonneg_right hωC (by positivity)
  have hMt_int : Integrable (Mtilde n) μ :=
    Integrable.mono' (integrable_const ((n : ℝ) * L))
      ((hMt_adapt n).mono (ℱ.le n)).aestronglyMeasurable
      (adapted_norm_bdd_of_inc_bdd hMt_zero hξ_bdd n le_rfl)
  have herr : ∫ ω, ‖M n ω - Mtilde n ω‖ ∂μ ≤ 1 / (2 * q * L ^ (q - 1)) := by
    have hpt : ∀ ω, ‖M n ω - Mtilde n ω‖ ≤
        ∑ k ∈ Finset.range n, (2 * q * L ^ (q - 1))⁻¹ * ‖ξ k ω‖ ^ q := fun ω ↦ by
      rw [martingale_eq_sum_increments hM_zero n ω]
      dsimp only [Mtilde]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hkn : k < n := Finset.mem_range.mp hk
      dsimp only [ξtilde]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]
      exact (norm_sub_clampedTrunc_le_rpow_div hL hq.le (ξ k ω)).trans_eq (div_eq_inv_mul _ _)
    have hrhs_int : Integrable
        (fun ω ↦ ∑ k ∈ Finset.range n, (2 * q * L ^ (q - 1))⁻¹ * ‖ξ k ω‖ ^ q) μ :=
      integrable_sum_range n _ fun k hk ↦ (hξ_int k hk).const_mul _
    refine (integral_mono ((hM_mart.integrable n).sub hMt_int).norm hrhs_int hpt).trans ?_
    rw [integral_sum_range n (f := fun k ω ↦ (2 * q * L ^ (q - 1))⁻¹ * ‖ξ k ω‖ ^ q)
      (fun k hk ↦ (hξ_int k hk).const_mul _)]
    have hce_eq : ∀ k ∈ Finset.range n,
        ∫ ω, (2 * q * L ^ (q - 1))⁻¹ * ‖ξ k ω‖ ^ q ∂μ =
          (2 * q * L ^ (q - 1))⁻¹ * ∫ ω, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω ∂μ := fun k _ ↦ by
      rw [integral_const_mul, integral_condExp (ℱ.le k)]
    rw [Finset.sum_congr rfl hce_eq, ← Finset.mul_sum,
      ← integral_sum_range n _ fun _ _ ↦ integrable_condExp]
    have hint_le : ∫ ω, (∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω) ∂μ ≤ 1 := by
      refine (integral_mono_ae (integrable_sum_range n _ fun _ _ ↦ integrable_condExp)
        (integrable_const 1) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      filter_upwards [hsumq] with ω hω
      simpa only [Finset.sum_apply] using hω
    calc (2 * q * L ^ (q - 1))⁻¹ * ∫ ω, ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω ∂μ
        ≤ (2 * q * L ^ (q - 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 / (2 * q * L ^ (q - 1)) := by rw [mul_one, one_div]
  have hmax_meas : AEMeasurable (martingaleRunningMax M n) μ :=
    (measurable_martingaleRunningMax hM_mart.stronglyAdapted n).aemeasurable
  exact measureReal_le_of_quantileFun_le hu hmax_meas
    (fukNagaev_core_quantile_bound (D := D) hq hσ hu hM_mart
      hMt_adapt hMt_zero hξ_bdd hsum2_t hsumq_t hdrift herr)

/-- **Normalized Fuk–Nagaev confidence bound**: for any martingale `M` (`M 0 = 0`) in a
`(2, D)`-smooth Banach space with `2 < q`, `0 ≤ σ`, `u ∈ (0, 1)`, cumulative conditional variance
`≤ σ^2`, and cumulative conditional `q`-th moment `≤ 1`,
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le D \sigma \sqrt{2\log(2/u)} +
  c^{\mathrm{lin}}_{q,D} (2/u)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_normalized_confidence_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * (2 / u) ^ (1 / q)} := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  refine (fukNagaev_normalized_confidence_bound_sqrt_D (D := D) hq hσ hu
    hM_mart hM_zero hξ_int hsum2 hsumq).trans (measureReal_mono fun ω hω ↦ ?_)
  change martingaleRunningMax M n ω ≤ _ at hω ⊢
  have hmul : Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) := by
    have hs : Real.sqrt D * σ ≤ D * σ := mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le hD) hσ
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  linarith

/-- **Banach-space Fuk–Nagaev confidence bound with `√D` variance factor** (general `0 ≤ σ`,
`0 ≤ Cq`):
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le \sqrt{D} \sigma \sqrt{2\log(2/u)} +
  c^{\mathrm{lin}}_{q,D} C_q \left(\frac{2}{u}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_confidence_bound_sqrt_D {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ Cq u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hCq : 0 ≤ Cq) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * Cq * (2 / u) ^ (1 / q)} := by
  have hq0 : 0 < q := by linarith
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  rcases hCq.eq_or_lt with rfl | hCq_pos
  · rw [Real.zero_rpow hq0.ne'] at hsumq
    have hae0 := martingaleRunningMax_ae_zero_of_sum_condExp_rpow_le_zero hq0 hM_zero hξ_int hsumq
    have hrhs_nn : 0 ≤ Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * 0 * (2 / u) ^ (1 / q) := by
      have h1 : 0 ≤ Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) := by positivity
      linarith [show fnLinConst q D * 0 * (2 / u) ^ (1 / q) = 0 by ring]
    have hset : {ω | martingaleRunningMax M n ω ≤
        Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) +
          fnLinConst q D * 0 * (2 / u) ^ (1 / q)} =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [hae0] with ω hω
      simp only [Set.mem_univ, iff_true]
      exact (show martingaleRunningMax M n ω = 0 from hω).trans_le hrhs_nn
    rw [measureReal_congr hset, probReal_univ]
    linarith [hu.1]
  · let M' : ℕ → Ω → E := Cq⁻¹ • M
    have hM'_mart : Martingale M' ℱ μ := hM_mart.smul Cq⁻¹
    have hM'_zero : M' 0 = 0 := by ext ω; simp [M', hM_zero]
    have hnorm_inc' : ∀ k ω, ‖M' (k + 1) ω - M' k ω‖ = Cq⁻¹ * ‖M (k + 1) ω - M k ω‖ :=
      fun k ω ↦ by
        simp only [M', Pi.smul_apply, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hCq_pos.le)]
    have hξ'_int : ∀ k < n, Integrable (fun ω ↦ ‖M' (k + 1) ω - M' k ω‖ ^ q) μ := fun k hk ↦ by
      simp_rw [hnorm_inc', Real.mul_rpow (inv_nonneg.mpr hCq_pos.le) (norm_nonneg _)]
      exact (hξ_int k hk).const_mul _
    have hsum2' : ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ (σ / Cq) ^ 2 := by
      have hterm : ∀ k < n,
          μ[fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
            fun ω ↦ (Cq⁻¹) ^ 2 * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω := fun k _ ↦ by
        simp_rw [hnorm_inc', mul_pow]; exact condExp_smul ((Cq⁻¹) ^ 2) _ (ℱ k)
      filter_upwards [ae_forall_lt_of_ae n _ hterm, hsum2] with ω hω hωσ
      simp only [Finset.sum_apply] at hωσ ⊢
      rw [Finset.sum_congr rfl fun k hk ↦ hω k (Finset.mem_range.mp hk), ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hωσ (sq_nonneg _)).trans_eq (by field_simp [hCq_pos.ne'])
    have hsumq' : ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1 := by
      have hterm : ∀ k < n,
          μ[fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ ^ q | ℱ k] =ᵐ[μ]
            fun ω ↦ (Cq⁻¹) ^ q * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ω := fun k _ ↦ by
        simp_rw [hnorm_inc', Real.mul_rpow (inv_nonneg.mpr hCq_pos.le) (norm_nonneg _)]
        exact condExp_smul ((Cq⁻¹) ^ q) _ (ℱ k)
      filter_upwards [ae_forall_lt_of_ae n _ hterm, hsumq] with ω hω hωC
      simp only [Finset.sum_apply] at hωC ⊢
      rw [Finset.sum_congr rfl fun k hk ↦ hω k (Finset.mem_range.mp hk), ← Finset.mul_sum]
      calc (Cq⁻¹) ^ q * ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ω
          ≤ (Cq⁻¹) ^ q * Cq ^ q :=
            mul_le_mul_of_nonneg_left hωC (Real.rpow_nonneg (by positivity) _)
        _ = (Cq⁻¹ * Cq) ^ q := (Real.mul_rpow (by positivity) hCq_pos.le).symm
        _ = 1 := by rw [inv_mul_cancel₀ hCq_pos.ne', Real.one_rpow]
    have hres := fukNagaev_normalized_confidence_bound_sqrt_D (D := D)
      hq (div_nonneg hσ hCq_pos.le) hu hM'_mart hM'_zero hξ'_int hsum2' hsumq'
    refine hres.trans (measureReal_mono fun ω hω ↦ ?_)
    change martingaleRunningMax M' n ω ≤ _ at hω
    change martingaleRunningMax M n ω ≤ _
    have hscale : martingaleRunningMax M' n ω = Cq⁻¹ * martingaleRunningMax M n ω :=
      martingaleRunningMax_smul M (inv_nonneg.mpr hCq_pos.le) n ω
    rw [hscale] at hω
    have hmul := mul_le_mul_of_nonneg_left hω hCq_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hCq_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by field_simp [hCq_pos.ne'])

/-- **Unconditional Banach-space Fuk–Nagaev confidence bound** (Theorem 2.2,
all `2 < q`, `0 ≤ σ`, `0 ≤ Cq`):
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le D \sigma \sqrt{2\log(2/u)} +
  c^{\mathrm{lin}}_{q,D} C_q \left(\frac{2}{u}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_confidence_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ Cq u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hCq : 0 ≤ Cq) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnLinConst q D * Cq * (2 / u) ^ (1 / q)} := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  refine (fukNagaev_confidence_bound_sqrt_D (D := D) hq hσ hCq hu
    hM_mart hM_zero hξ_int hsum2 hsumq).trans (measureReal_mono fun ω hω ↦ ?_)
  change martingaleRunningMax M n ω ≤ _ at hω ⊢
  have hmul : Real.sqrt D * σ * Real.sqrt (2 * Real.log (2 / u)) ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) := by
    have hs : Real.sqrt D * σ ≤ D * σ := mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le hD) hσ
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  linarith

/-- **Exact Theorem 2.2 for `3 < q`**: recovers verbatim the constant
`fnConst q D` from Eq. (2.3) in any `(2, D)`-smooth Banach space:
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le D \sigma \sqrt{2\log(2/u)} +
  c_{q,D} C_q \left(\frac{2}{u}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_confidence_bound_of_three_lt {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ Cq u : ℝ} {n : ℕ}
    (hq : 3 < q) (hσ : 0 ≤ σ) (hCq : 0 ≤ Cq) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      D * σ * Real.sqrt (2 * Real.log (2 / u)) +
        fnConst q D * Cq * (2 / u) ^ (1 / q)} := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  have h2u_nn : 0 ≤ (2 / u) ^ (1 / q) := Real.rpow_nonneg (div_pos two_pos hu.1).le _
  have hcle : fnLinConst q D ≤ fnConst q D := fnLinConst_le_fnConst_of_three_lt hq hD
  refine (fukNagaev_confidence_bound (D := D) (by linarith) hσ hCq hu
    hM_mart hM_zero hξ_int hsum2 hsumq).trans (measureReal_mono fun ω hω ↦ ?_)
  change martingaleRunningMax M n ω ≤ _ at hω ⊢
  have hmul : fnLinConst q D * Cq * (2 / u) ^ (1 / q) ≤ fnConst q D * Cq * (2 / u) ^ (1 / q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hCq) h2u_nn
  linarith

/-- **Exact Hilbert-space Theorem 2.2 (`D = 1`)** for all `2 < q`, `0 ≤ σ`, `0 ≤ Cq`:
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| \le \sigma \sqrt{2\log(2/u)} +
  c_{q,1} C_q \left(\frac{2}{u}\right)^{1/q}\right] \ge 1 - u.$$ -/
theorem fukNagaev_hilbert_confidence_bound {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} {q σ Cq u : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 ≤ σ) (hCq : 0 ≤ Cq) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    1 - u ≤ μ.real {ω | martingaleRunningMax M n ω ≤
      σ * Real.sqrt (2 * Real.log (2 / u)) + fnConst q 1 * Cq * (2 / u) ^ (1 / q)} := by
  let _ : IsTwoSmoothWith H 1 := InnerProductSpace.toIsTwoSmoothWith
  have h := fukNagaev_confidence_bound (D := 1) hq hσ hCq hu hM_mart hM_zero hξ_int hsum2 hsumq
  simpa only [one_mul, fnLinConst_one] using h

/-! ### Corollary 2.3: Tail bound version -/

private lemma tail_bound_of_confidence_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : Measurable X)
    {q σ_eff C_eff t : ℝ} (hq : 2 < q) (hσ : 0 < σ_eff) (hC : 0 < C_eff) (ht : 0 < t)
    (hconf : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      1 - u ≤ μ.real {ω | X ω ≤
        σ_eff * Real.sqrt (2 * Real.log (2 / u)) + C_eff * (2 / u) ^ (1 / q)}) :
    μ.real {ω | t < X ω} ≤
      2 * (2 * C_eff / t) ^ q + 2 * Real.exp (-t ^ 2 / (8 * σ_eff ^ 2)) := by
  have hq0 : 0 < q := by linarith
  let u₁ : ℝ := 2 * (2 * C_eff / t) ^ q
  let u₂ : ℝ := 2 * Real.exp (-t ^ 2 / (8 * σ_eff ^ 2))
  let u : ℝ := u₁ + u₂
  have hu₁ : 0 < u₁ := by dsimp only [u₁]; positivity
  have hu₂ : 0 < u₂ := by dsimp only [u₂]; positivity
  have hu_pos : 0 < u := add_pos hu₁ hu₂
  by_cases hu1 : 1 ≤ u
  · exact le_trans
      ((ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one) hu1
  · push Not at hu1
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos, hu1⟩
    have h2u_pos : 0 < 2 / u := div_pos two_pos hu_pos
    have hpoly : C_eff * (2 / u) ^ (1 / q) < t / 2 := by
      have h1 : 2 * (2 * C_eff / t) ^ q < u := by dsimp only [u, u₁]; linarith
      have h2 : (2 * C_eff / t) ^ q < u / 2 := by linarith
      have h3 : ((2 * C_eff / t) ^ q) ^ (1 / q) < (u / 2) ^ (1 / q) :=
        Real.rpow_lt_rpow (by positivity) h2 (by positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h3
      have h4 : (u / 2) ^ (1 / q) = ((2 / u) ^ (1 / q))⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [h4] at h3
      have h5 := mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos h2u_pos (1 / q))
      rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos h2u_pos (1 / q)).ne'] at h5
      have h6 := mul_lt_mul_of_pos_right h5 (show 0 < t / 2 by positivity)
      refine lt_of_eq_of_lt ?_ (h6.trans_eq (one_mul _))
      field_simp [ht.ne']
    have hgauss : σ_eff * Real.sqrt (2 * Real.log (2 / u)) < t / 2 := by
      have h1 : 2 * Real.exp (-t ^ 2 / (8 * σ_eff ^ 2)) < u := by dsimp only [u, u₂]; linarith
      have h2 : Real.exp (-t ^ 2 / (8 * σ_eff ^ 2)) < u / 2 := by linarith
      have h3 := Real.log_lt_log (Real.exp_pos _) h2
      rw [Real.log_exp, neg_div, show u / 2 = (2 / u)⁻¹ by rw [inv_div], Real.log_inv] at h3
      have h4 : 2 * Real.log (2 / u) < (t / (2 * σ_eff)) ^ 2 := by
        have h4a : Real.log (2 / u) < t ^ 2 / (8 * σ_eff ^ 2) := by linarith
        calc 2 * Real.log (2 / u) < 2 * (t ^ 2 / (8 * σ_eff ^ 2)) := by linarith
          _ = (t / (2 * σ_eff)) ^ 2 := by field_simp [hσ.ne']; ring
      have h2u_ge1 : 1 ≤ 2 / u := (one_le_div hu_pos).mpr (by linarith)
      have hlog_nn : 0 ≤ 2 * Real.log (2 / u) := mul_nonneg zero_le_two (Real.log_nonneg h2u_ge1)
      have h5 : Real.sqrt (2 * Real.log (2 / u)) < Real.sqrt ((t / (2 * σ_eff)) ^ 2) :=
        Real.sqrt_lt_sqrt hlog_nn h4
      rw [Real.sqrt_sq (by positivity)] at h5
      have h6 := mul_lt_mul_of_pos_left h5 hσ
      refine h6.trans_eq ?_
      field_simp [hσ.ne']
    let b : ℝ := σ_eff * Real.sqrt (2 * Real.log (2 / u)) + C_eff * (2 / u) ^ (1 / q)
    have hb_lt : b < t := by dsimp only [b]; linarith
    have hsub : {ω | t < X ω} ⊆ {ω | b < X ω} := fun _ hω ↦ hb_lt.trans hω
    have hcompl : {ω | b < X ω} = {ω | X ω ≤ b}ᶜ := by ext ω; simp [not_le]
    have hmeas_le : MeasurableSet {ω | X ω ≤ b} := hXm measurableSet_Iic
    have hcompl_eq : μ.real {ω | X ω ≤ b}ᶜ = 1 - μ.real {ω | X ω ≤ b} := by
      have hsum := measureReal_add_measureReal_compl (μ := μ) hmeas_le
      rw [probReal_univ] at hsum
      linarith
    calc μ.real {ω | t < X ω} ≤ μ.real {ω | b < X ω} := measureReal_mono hsub
      _ = 1 - μ.real {ω | X ω ≤ b} := by rw [hcompl, hcompl_eq]
      _ ≤ 1 - (1 - u) := sub_le_sub_left (hconf u hu_ioo) 1
      _ = u := by ring

/-- **Unconditional Banach-space Fuk–Nagaev tail bound** (Corollary 2.3, all `2 < q`, `0 < σ`,
`0 ≤ Cq`, `0 < t`):
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| > t\right] \le
  2\left(\frac{2 c^{\mathrm{lin}}_{q,D} C_q}{t}\right)^q +
  2\exp\!\left(-\frac{t^2}{8 D^2 \sigma^2}\right).$$ -/
theorem fukNagaev_tail_bound {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ Cq t : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 < σ) (hCq : 0 ≤ Cq) (ht : 0 < t)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    μ.real {ω | t < martingaleRunningMax M n ω} ≤
      2 * (2 * (fnLinConst q D * Cq) / t) ^ q +
        2 * Real.exp (-t ^ 2 / (8 * D ^ 2 * σ ^ 2)) := by
  have hq0 : 0 < q := by linarith
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hc_pos : 0 < fnLinConst q D := fnLinConst_pos hq0 hD0
  rcases hCq.eq_or_lt with rfl | hCq_pos
  · rw [Real.zero_rpow hq0.ne'] at hsumq
    have hae0 := martingaleRunningMax_ae_zero_of_sum_condExp_rpow_le_zero hq0 hM_zero hξ_int hsumq
    have hset : {ω | t < martingaleRunningMax M n ω} =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hae0] with ω hω
      simp only [Set.mem_empty_iff_false, iff_false, not_lt]
      exact (show martingaleRunningMax M n ω = 0 from hω).trans_le ht.le
    rw [measureReal_congr hset, measureReal_empty]
    have hterm1 : 0 ≤ 2 * (2 * (fnLinConst q D * 0) / t) ^ q :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)
    linarith [Real.exp_pos (-t ^ 2 / (8 * D ^ 2 * σ ^ 2))]
  · have hXm : Measurable (martingaleRunningMax M n) :=
      measurable_martingaleRunningMax hM_mart.stronglyAdapted n
    have htb := tail_bound_of_confidence_bound hXm hq (mul_pos (zero_lt_one.trans_le hD) hσ)
      (mul_pos hc_pos hCq_pos) ht fun u hu ↦ by
        simpa only [mul_assoc] using
          fukNagaev_confidence_bound (D := D) hq hσ.le hCq_pos.le hu
            hM_mart hM_zero hξ_int hsum2 hsumq
    refine htb.trans_eq ?_
    congr 3
    ring

/-- **Exact Corollary 2.3 for `3 < q`**: recovers verbatim the
constant `fnConst q D` from Eq. (2.3) in any `(2, D)`-smooth Banach space:
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| > t\right] \le
  2\left(\frac{2 c_{q,D} C_q}{t}\right)^q +
  2\exp\!\left(-\frac{t^2}{8 D^2 \sigma^2}\right).$$ -/
theorem fukNagaev_tail_bound_of_three_lt {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {q σ Cq t : ℝ} {n : ℕ}
    (hq : 3 < q) (hσ : 0 < σ) (hCq : 0 ≤ Cq) (ht : 0 < t)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    μ.real {ω | t < martingaleRunningMax M n ω} ≤
      2 * (2 * (fnConst q D * Cq) / t) ^ q +
        2 * Real.exp (-t ^ 2 / (8 * D ^ 2 * σ ^ 2)) := by
  have hD : 1 ≤ D := IsTwoSmoothWith.one_le_const E D
  have hq0 : 0 < q := by linarith
  have hcle : fnLinConst q D ≤ fnConst q D := fnLinConst_le_fnConst_of_three_lt hq hD
  refine (fukNagaev_tail_bound (D := D) (by linarith) hσ hCq ht
    hM_mart hM_zero hξ_int hsum2 hsumq).trans ?_
  have hbase : 2 * (fnLinConst q D * Cq) / t ≤ 2 * (fnConst q D * Cq) / t :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcle hCq) zero_le_two) ht.le
  have hrpow : (2 * (fnLinConst q D * Cq) / t) ^ q ≤ (2 * (fnConst q D * Cq) / t) ^ q :=
    Real.rpow_le_rpow
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg (fnLinConst_pos hq0 (by linarith)).le hCq))
        ht.le) hbase hq0.le
  linarith

/-- **Exact Hilbert-space Corollary 2.3 (`D = 1`)** for all `2 < q`, `0 < σ`, `0 ≤ Cq`, `0 < t`:
$$\mathbb{P}\!\left[\max_{1 \le i \le n} \|M_i\| > t\right] \le
  2\left(\frac{2 c_{q,1} C_q}{t}\right)^q +
  2\exp\!\left(-\frac{t^2}{8 \sigma^2}\right).$$ -/
theorem fukNagaev_hilbert_tail_bound {Ω H : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H} {q σ Cq t : ℝ} {n : ℕ}
    (hq : 2 < q) (hσ : 0 < σ) (hCq : 0 ≤ Cq) (ht : 0 < t)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ q) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hsumq : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ Cq ^ q) :
    μ.real {ω | t < martingaleRunningMax M n ω} ≤
      2 * (2 * (fnConst q 1 * Cq) / t) ^ q +
        2 * Real.exp (-t ^ 2 / (8 * σ ^ 2)) := by
  let _ : IsTwoSmoothWith H 1 := InnerProductSpace.toIsTwoSmoothWith
  have h := fukNagaev_tail_bound (D := 1) hq hσ hCq ht hM_mart hM_zero hξ_int hsum2 hsumq
  simpa only [one_pow, mul_one, fnLinConst_one] using h

end Papers.arxiv_2512_10012
