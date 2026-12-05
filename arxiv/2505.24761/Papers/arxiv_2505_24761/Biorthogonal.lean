module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24761.ClarksonErdosSchwartz

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Converse Series Theorem, Biorthogonal System, and Strong Markushevich Basis

Proves the converse uniform-series membership theorem (`Lemma \ref{converse}`), constructs the
unique biorthogonal family `r_Λ = {r_n}` in `overline{M_Λ}` with sharp Luxemburg--Korevaar norm
bound (`Lemma \ref{Bio}`), establishes all four parts of `Theorem \ref{biorthogonalsystem}`
(analytic series representation with biorthogonal coefficients, projection series for arbitrary
`L²(0, 1)` functions, Markushevich basis property, and strong Markushevich / hereditary
completeness), and records explicit counterexamples clarifying the slit-disk openness/analyticity
endpoint at `0`.

## Main declarations

* `mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico`,
  `mem_muntzSpanClosure_of_tendstoUniformlyOn_Ico`: `Lemma \ref{converse}` (subset and full forms).
* `muntzDual`, `isBiorthogonal_muntzDual`, `existsUnique_biorthogonal_muntzSpanVec`,
  `norm_muntzDual_le`: `Lemma \ref{Bio}` (explicit Hilbert-projection biorthogonal system,
  uniqueness, and norm bound `‖r_n‖ ≤ m_ε (1 + ε)^Λ_n`).
* `biorthogonalsystem_I`, `biorthogonalsystem_I_nat`, `biorthogonalsystem_II`,
  `isCompleteFamily_muntzDual`, `biorthogonalsystem_III`, `biorthogonalsystem_IV_mixedSpan`,
  `biorthogonalsystem_IV`: `Theorem \ref{biorthogonalsystem}` parts (I)–(IV).
* `not_isOpen_paperSlitDisk`, `isMuntzExpCondition_halfShiftSq`,
  `not_differentiableAt_zero_half_cpow`, `not_analyticAt_zero_half_cpow`: slit-disk endpoint
  counterexamples.

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - `Lemma \ref{converse}` (L322-370): `mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico`,
    `mem_muntzSpanClosure_of_tendstoUniformlyOn_Ico`.
  - `Lemma \ref{Bio}` & Eq. `\ref{rnkbound}` (L374-433): `muntzDual`, `isBiorthogonal_muntzDual`,
    `existsUnique_biorthogonal_muntzSpanVec`, `norm_muntzDual_le`.
  - `Theorem \ref{biorthogonalsystem}` (I)–(IV) & Eq. `\ref{representationf}` (L113-138,
    L441-575): `biorthogonalsystem_I`, `biorthogonalsystem_II`, `biorthogonalsystem_III`,
    `biorthogonalsystem_IV`, `biorthogonalsystem_IV_mixedSpan`.

## Formalization Notes

See `README.md#formalization-notes` on `paperSlitDisk` vs `openSlitDisk` at `0`.
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_24761

local instance instCompleteSpace_muntzSpanClosure {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k} :
    CompleteSpace ↥(muntzSpanClosure Λ hΛ) :=
  (isClosed_muntzSpanClosure Λ hΛ).completeSpace_coe

/-! ### 1. Converse Series Membership (`Lemma \ref{converse}`) -/

section ConverseLemma

private lemma coeFn_finset_sum_muntzUnitLp (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k)
    (F : Finset ℕ) (d : ℕ → ℂ) :
    ((∑ n ∈ F, d n • muntzUnitLp (Λ n) (hΛ n) : Lp ℂ 2 unitOpenMeasure) : ℝ → ℂ) =ᵐ[
      unitOpenMeasure] fun t : ℝ ↦ ∑ n ∈ F, d n * (t : ℂ) ^ (Λ n : ℂ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 unitOpenMeasure] with t ht
      rw [ht]; rfl
  | @insert n F hn ih =>
      rw [Finset.sum_insert hn]
      filter_upwards [Lp.coeFn_add (d n • muntzUnitLp (Λ n) (hΛ n))
          (∑ m ∈ F, d m • muntzUnitLp (Λ m) (hΛ m)),
        Lp.coeFn_smul (d n) (muntzUnitLp (Λ n) (hΛ n)),
        coeFn_muntzUnitLp_ae (Λ n) (hΛ n), ih, ae_restrict_mem measurableSet_Ioo]
        with t hadd hsmul hm hih ht_mem
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hm,
        muntzPowerFun_eq_cpow_of_nonneg (Λ n) ht_mem.1.le, hih, Finset.sum_insert hn]

/-- **Converse series membership (`Lemma \ref{converse}`, subset form)**: if `f ∈ L²(0, 1)` agrees
a.e. on `(0, 1)` with a function `g : ℝ → ℂ` represented by `∑_{n ∈ S} c_n t^{λ_n}` converging
uniformly on compact subsets of `[0, 1)`, then `f` lies in `muntzSubSpanClosure Λ _ S`. -/
theorem mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico {Λ : ℕ → ℝ} (hΛ : ∀ k : ℕ, 0 ≤ Λ k)
    {S : Set ℕ} {f : Lp ℂ 2 unitOpenMeasure} {c : ℕ → ℂ} (hcS : ∀ n ∉ S, c n = 0)
    {g : ℝ → ℂ}
    (hunif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ (Λ n : ℂ)) g atTop K)
    (hfg : (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] g) :
    f ∈ muntzSubSpanClosure Λ (fun k ↦ by linarith [hΛ k]) S := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ k]
  by_cases hf0 : f = 0
  · rw [hf0]; exact Submodule.zero_mem _
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let P : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ (Λ n : ℂ)
  have hP_cont : ∀ N : ℕ, ContinuousOn (P N) (Set.Ici (0 : ℝ)) := fun N ↦ by
    have hcont_term : ∀ n : ℕ,
        ContinuousOn (fun t : ℝ ↦ c n * ((t ^ Λ n : ℝ) : ℂ)) (Set.Ici (0 : ℝ)) := fun n ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_rpow_const (hΛ n)))).continuousOn
    have hsum_cont : ∀ M : ℕ, ContinuousOn
        (fun t : ℝ ↦ ∑ n ∈ Finset.range M, c n * ((t ^ Λ n : ℝ) : ℂ)) (Set.Ici (0 : ℝ)) := by
      intro M
      induction M with
      | zero => simp [continuousOn_const]
      | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hcont_term M)
    refine (hsum_cont N).congr fun t ht ↦ ?_
    dsimp only [P]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_cpow ht]
  have hg_cont_Icc : ∀ r : ℝ, 0 ≤ r → r < 1 → ContinuousOn g (Set.Icc 0 r) := fun r hr0 hr1 ↦ by
    have hsub_Ico : Set.Icc (0 : ℝ) r ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr1⟩
    have hcont_N : ∀ N : ℕ, ContinuousOn (P N) (Set.Icc (0 : ℝ) r) := fun N ↦
      (hP_cont N).mono fun x hx ↦ hx.1
    exact (hunif (Set.Icc 0 r) isCompact_Icc hsub_Ico).continuousOn
      (Filter.Frequently.of_forall hcont_N)
  have hg_contAt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt g t := fun t ht ↦ by
    let r : ℝ := (t + 1) / 2
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith [ht.1]
    have hr1 : r < 1 := by dsimp only [r]; linarith [ht.2]
    have hmem : Set.Icc (0 : ℝ) r ∈ 𝓝 t :=
      Icc_mem_nhds ht.1 (by dsimp only [r]; linarith [ht.2])
    exact (hg_cont_Icc r hr0 hr1).continuousAt hmem
  let ρ : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by
    dsimp only [ρ]
    have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hρ_lt : ∀ k : ℕ, ρ k < 1 := fun k ↦ by
    dsimp only [ρ]
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hρ_tend : Tendsto ρ atTop (𝓝 1) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + (2 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [ρ, one_div] using tendsto_const_nhds.sub hinv
  let gk_fun : ℕ → ℝ → ℂ := fun k t ↦ g (ρ k * t)
  have hgk_cont : ∀ k : ℕ, ContinuousOn (gk_fun k) (Set.Icc (0 : ℝ) 1) := fun k ↦ by
    have hmap : Set.MapsTo (fun t : ℝ ↦ ρ k * t) (Set.Icc 0 1) (Set.Icc 0 (ρ k)) := fun t ht ↦
      ⟨mul_nonneg (hρ_pos k).le ht.1, mul_le_of_le_one_right (hρ_pos k).le ht.2⟩
    exact (hg_cont_Icc (ρ k) (hρ_pos k).le (hρ_lt k)).comp
      (continuous_const.mul continuous_id).continuousOn hmap
  have hgk_mem : ∀ k : ℕ, MemLp (gk_fun k) 2 unitOpenMeasure := fun k ↦ by
    have hae : AEStronglyMeasurable (gk_fun k) unitOpenMeasure :=
      ((hgk_cont k).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hae]
    exact (((hgk_cont k).norm.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let gk : ℕ → Lp ℂ 2 unitOpenMeasure := fun k ↦ (hgk_mem k).toLp (gk_fun k)
  have hgk_in_span : ∀ k : ℕ, gk k ∈ muntzSubSpanClosure Λ hΛpos S := fun k ↦ by
    rw [muntzSubSpanClosure_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff]
    intro ε hε
    have hK_sub : Set.Icc (0 : ℝ) (ρ k) ⊆ Set.Ico (0 : ℝ) 1 := fun u hu ↦
      ⟨hu.1, hu.2.trans_lt (hρ_lt k)⟩
    have hunif_k := hunif (Set.Icc 0 (ρ k)) isCompact_Icc hK_sub
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hunif_k (ε / 2) (half_pos hε)).exists_forall_of_atTop
    let v : Lp ℂ 2 unitOpenMeasure :=
      ∑ n ∈ Finset.range N, (c n * ((ρ k ^ Λ n : ℝ) : ℂ)) • muntzUnitLp (Λ n) (hΛpos n)
    have hv_mem : v ∈ Submodule.span ℂ ((fun n : ℕ ↦ muntzUnitLp (Λ n) (hΛpos n)) '' S) := by
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      by_cases hnS : n ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hnS, rfl⟩)
      · rw [hcS n hnS, zero_mul, zero_smul]
        exact Submodule.zero_mem _
    refine ⟨v, hv_mem, ?_⟩
    have hv_ae : (v : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ P N (ρ k * t) := by
      filter_upwards [coeFn_finset_sum_muntzUnitLp Λ hΛpos (Finset.range N)
        (fun n ↦ c n * ((ρ k ^ Λ n : ℝ) : ℂ)), ae_restrict_mem measurableSet_Ioo]
        with t ht ht_mem
      rw [ht]
      dsimp only [P]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc, Complex.ofReal_cpow (hρ_pos k).le, ← Complex.mul_cpow_ofReal_nonneg
        (hρ_pos k).le ht_mem.1.le, Complex.ofReal_mul]
    have hsq_le : ‖gk k - v‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have hsq_eq : ‖gk k - v‖ ^ 2 = ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, ‖gk k t - v t‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (gk k - v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (gk k) v] with t ht
        rw [ht, Pi.sub_apply]
      have hae_le : (fun t : ℝ ↦ ‖gk k t - v t‖ ^ 2) ≤ᵐ[unitOpenMeasure]
          fun _ : ℝ ↦ (ε / 2) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (gk k) v, (hgk_mem k).coeFn_toLp, hv_ae,
          ae_restrict_mem measurableSet_Ioo] with t _ hgk_t hv_t ht_mem
        rw [hgk_t, hv_t]
        have hu_mem : ρ k * t ∈ Set.Icc (0 : ℝ) (ρ k) :=
          ⟨mul_nonneg (hρ_pos k).le ht_mem.1.le, mul_le_of_le_one_right (hρ_pos k).le ht_mem.2.le⟩
        have hd := hN N le_rfl (ρ k * t) hu_mem
        rw [Complex.dist_eq] at hd
        dsimp only [gk_fun, P]
        exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      have hsub_int : IntegrableOn (fun t : ℝ ↦ ‖gk k t - v t‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
        (memLp_two_iff_integrable_sq_norm
          ((Lp.memLp (gk k)).sub (Lp.memLp v)).aestronglyMeasurable).mp
          ((Lp.memLp (gk k)).sub (Lp.memLp v))
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (ε / 2) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hmono := integral_mono_ae hsub_int hconst_int hae_le
      have hconst_eval : ∫ _t : ℝ in Set.Ioo (0 : ℝ) 1, (ε / 2) ^ 2 = (ε / 2) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]
      rw [hsq_eq]
      exact hmono.trans_eq hconst_eval
    rw [dist_eq_norm]
    have hle : ‖gk k - v‖ ≤ ε / 2 := by nlinarith [norm_nonneg (gk k - v)]
    linarith
  have hgk_norm_sq : ∀ k : ℕ, ‖gk k‖ ^ 2 ≤ (ρ k)⁻¹ * ‖f‖ ^ 2 := fun k ↦ by
    have hgk_eq : ‖gk k‖ ^ 2 = ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, ‖gk_fun k t‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (gk k)]
      refine integral_congr_ae ?_
      filter_upwards [(hgk_mem k).coeFn_toLp] with t ht
      rw [ht]
    have himg : (fun t : ℝ ↦ ρ k * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (ρ k) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨mul_pos (hρ_pos k) ht0, by nlinarith [hρ_pos k]⟩
      · rintro ⟨hu0, huρ⟩
        refine ⟨u / ρ k, ⟨div_pos hu0 (hρ_pos k), (div_lt_one (hρ_pos k)).mpr huρ⟩, ?_⟩
        exact mul_div_cancel₀ u (hρ_pos k).ne'
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ ρ k * x) (ρ k) (Set.Ioo (0 : ℝ) 1) t := fun t _ ↦ by
      simpa using ((hasDerivAt_id t).const_mul (ρ k)).hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ ↦ ρ k * x) (Set.Ioo (0 : ℝ) 1) :=
      (mul_right_injective₀ (hρ_pos k).ne').injOn
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun u : ℝ ↦ ‖g u‖ ^ 2)
    rw [himg] at hch
    have hsm : (∫ t : ℝ in Set.Ioo (0 : ℝ) 1, |ρ k| • ‖g (ρ k * t)‖ ^ 2) =
        ρ k * ‖gk k‖ ^ 2 := by
      rw [hgk_eq, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [gk_fun]
      rw [smul_eq_mul, abs_of_pos (hρ_pos k)]
    have hsub_int : ∫ u : ℝ in Set.Ioo (0 : ℝ) (ρ k), ‖g u‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hae_sub : (fun u : ℝ ↦ ‖g u‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (ρ k))]
          fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2 := by
        have h1 := ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo_right (hρ_lt k).le) hfg.symm
        filter_upwards [h1] with u hu
        rw [hu]
      have hf_int : IntegrableOn (fun u : ℝ ↦ ‖(f : ℝ → ℂ) u‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
      calc ∫ u : ℝ in Set.Ioo (0 : ℝ) (ρ k), ‖g u‖ ^ 2
          = ∫ u : ℝ in Set.Ioo (0 : ℝ) (ρ k), ‖(f : ℝ → ℂ) u‖ ^ 2 := integral_congr_ae hae_sub
        _ ≤ ∫ u : ℝ in Set.Ioo (0 : ℝ) 1, ‖(f : ℝ → ℂ) u‖ ^ 2 :=
            setIntegral_mono_set hf_int (.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Set.Ioo_subset_Ioo_right (hρ_lt k).le))
        _ = ‖f‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq f
    have hmul_le : ρ k * ‖gk k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      calc ρ k * ‖gk k‖ ^ 2 = ∫ u : ℝ in Set.Ioo (0 : ℝ) (ρ k), ‖g u‖ ^ 2 :=
            (hch.trans hsm).symm
        _ ≤ ‖f‖ ^ 2 := hsub_int
    calc ‖gk k‖ ^ 2 = (ρ k)⁻¹ * (ρ k * ‖gk k‖ ^ 2) := by field_simp [(hρ_pos k).ne']
      _ ≤ (ρ k)⁻¹ * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr (hρ_pos k)).le
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_ae : (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  let gk_piece : ℕ → ℝ → ℂ := fun k t ↦ if t ∈ Set.Ioo (0 : ℝ) 1 then gk_fun k t else 0
  have hgk_fun_meas : ∀ k : ℕ, Measurable (gk_piece k) := fun k ↦
    ContinuousOn.measurable_piecewise ((hgk_cont k).mono Set.Ioo_subset_Icc_self)
      continuous_const.continuousOn measurableSet_Ioo
  let h : ℕ → ℝ → ℝ := fun k t ↦
    2 * ‖gk_piece k t‖ ^ 2 + 2 * ‖f₀ t‖ ^ 2 - ‖gk_piece k t - f₀ t‖ ^ 2
  have hh_meas : ∀ k : ℕ, Measurable (h k) := fun k ↦
    ((Measurable.pow_const (hgk_fun_meas k).norm 2).const_mul 2).add
      ((Measurable.pow_const hf₀_meas.norm 2).const_mul 2) |>.sub
      (Measurable.pow_const ((hgk_fun_meas k).sub hf₀_meas).norm 2)
  have hh_nonneg : ∀ k t, 0 ≤ h k t := fun k t ↦ by
    dsimp only [h]
    set a := ‖gk_piece k t‖
    set b := ‖f₀ t‖
    have htri : ‖gk_piece k t - f₀ t‖ ≤ a + b := (norm_sub_le _ _).trans le_rfl
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (a - b)]
  have hh_int : ∀ k : ℕ, Integrable (h k) unitOpenMeasure := fun k ↦ by
    have h1_ae : (fun t : ℝ ↦ 2 * ‖gk_piece k t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ 2 * ‖(gk k : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [(hgk_mem k).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
        with t ht ht_mem
      dsimp only [gk_piece]
      rw [ite_eq_left_iff.mpr (fun hm ↦ (hm ht_mem).elim), ht]
    have h2_ae : (fun t : ℝ ↦ 2 * ‖f₀ t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [hf₀_ae] with t ht
      rw [ht]
    have h3_ae : (fun t : ℝ ↦ ‖gk_piece k t - f₀ t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ ‖(gk k - f : Lp ℂ 2 unitOpenMeasure) t‖ ^ 2 := by
      filter_upwards [(hgk_mem k).coeFn_toLp, hf₀_ae, Lp.coeFn_sub (gk k) f,
        ae_restrict_mem measurableSet_Ioo] with t hgt hft hsub ht_mem
      dsimp only [gk_piece]
      rw [ite_eq_left_iff.mpr (fun hm ↦ (hm ht_mem).elim), ← hgt, ← hft, hsub, Pi.sub_apply]
    have hi1 : Integrable (fun t : ℝ ↦ 2 * ‖gk_piece k t‖ ^ 2) unitOpenMeasure :=
      (((memLp_two_iff_integrable_sq_norm (Lp.memLp (gk k)).aestronglyMeasurable).mp
        (Lp.memLp (gk k))).const_mul 2).congr h1_ae.symm
    have hi2 : Integrable (fun t : ℝ ↦ 2 * ‖f₀ t‖ ^ 2) unitOpenMeasure :=
      (((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
        (Lp.memLp f)).const_mul 2).congr h2_ae.symm
    have hi3 : Integrable (fun t : ℝ ↦ ‖gk_piece k t - f₀ t‖ ^ 2) unitOpenMeasure :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (gk k - f)).aestronglyMeasurable).mp
        (Lp.memLp (gk k - f))).congr h3_ae.symm
    exact (hi1.add hi2).sub hi3
  have hh_eq : ∀ k : ℕ, ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, h k t =
      2 * ‖gk k‖ ^ 2 + 2 * ‖f‖ ^ 2 - ‖gk k - f‖ ^ 2 := fun k ↦ by
    have h1_ae : (fun t : ℝ ↦ 2 * ‖gk_piece k t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ 2 * ‖(gk k : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [(hgk_mem k).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
        with t ht ht_mem
      dsimp only [gk_piece]; rw [ite_eq_left_iff.mpr (fun hm ↦ (hm ht_mem).elim), ht]
    have h2_ae : (fun t : ℝ ↦ 2 * ‖f₀ t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [hf₀_ae] with t ht; rw [ht]
    have h3_ae : (fun t : ℝ ↦ ‖gk_piece k t - f₀ t‖ ^ 2) =ᵐ[unitOpenMeasure]
        fun t : ℝ ↦ ‖(gk k - f : Lp ℂ 2 unitOpenMeasure) t‖ ^ 2 := by
      filter_upwards [(hgk_mem k).coeFn_toLp, hf₀_ae, Lp.coeFn_sub (gk k) f,
        ae_restrict_mem measurableSet_Ioo] with t hgt hft hsub ht_mem
      dsimp only [gk_piece]
      rw [ite_eq_left_iff.mpr (fun hm ↦ (hm ht_mem).elim), ← hgt, ← hft, hsub, Pi.sub_apply]
    have hi1 : Integrable (fun t : ℝ ↦ 2 * ‖gk_piece k t‖ ^ 2) unitOpenMeasure :=
      (((memLp_two_iff_integrable_sq_norm (Lp.memLp (gk k)).aestronglyMeasurable).mp
        (Lp.memLp (gk k))).const_mul 2).congr h1_ae.symm
    have hi2 : Integrable (fun t : ℝ ↦ 2 * ‖f₀ t‖ ^ 2) unitOpenMeasure :=
      (((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
        (Lp.memLp f)).const_mul 2).congr h2_ae.symm
    have hi12 : Integrable (fun t : ℝ ↦ 2 * ‖gk_piece k t‖ ^ 2 + 2 * ‖f₀ t‖ ^ 2)
        unitOpenMeasure := hi1.add hi2
    have hi3 : Integrable (fun t : ℝ ↦ ‖gk_piece k t - f₀ t‖ ^ 2) unitOpenMeasure :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp (gk k - f)).aestronglyMeasurable).mp
        (Lp.memLp (gk k - f))).congr h3_ae.symm
    have he1 : ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, 2 * ‖gk_piece k t‖ ^ 2 = 2 * ‖gk k‖ ^ 2 := by
      rw [integral_congr_ae h1_ae, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
    have he2 : ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, 2 * ‖f₀ t‖ ^ 2 = 2 * ‖f‖ ^ 2 := by
      rw [integral_congr_ae h2_ae, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
    have he3 : ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, ‖gk_piece k t - f₀ t‖ ^ 2 = ‖gk k - f‖ ^ 2 := by
      rw [integral_congr_ae h3_ae, Lp.integral_norm_sq_eq_norm_sq]
    change ∫ t : ℝ in Set.Ioo (0 : ℝ) 1,
        ((fun t ↦ 2 * ‖gk_piece k t‖ ^ 2 + 2 * ‖f₀ t‖ ^ 2) t -
          (fun t ↦ ‖gk_piece k t - f₀ t‖ ^ 2) t) = _
    rw [integral_sub hi12 hi3]
    change (∫ t : ℝ in Set.Ioo (0 : ℝ) 1,
        ((fun t ↦ 2 * ‖gk_piece k t‖ ^ 2) t + (fun t ↦ 2 * ‖f₀ t‖ ^ 2) t)) - _ = _
    rw [integral_add hi1 hi2, he1, he2, he3]
  have hfatou := MeasureTheory.lintegral_liminf_le (μ := unitOpenMeasure) (u := atTop)
    (f := fun k t ↦ ENNReal.ofReal (h k t)) (fun k ↦ (hh_meas k).ennreal_ofReal)
  have hlhs_ae : (fun t : ℝ ↦ liminf (fun k : ℕ ↦ ENNReal.ofReal (h k t)) atTop) =ᵐ[
      unitOpenMeasure] fun t : ℝ ↦ ENNReal.ofReal (4 * ‖(f : ℝ → ℂ) t‖ ^ 2) := by
    filter_upwards [hf₀_ae, hfg, ae_restrict_mem measurableSet_Ioo] with t ht0 htg ht_mem
    have hfg_eq : g t = f₀ t := htg.symm.trans ht0
    have htend_gk : Tendsto (fun k : ℕ ↦ gk_piece k t) atTop (𝓝 (f₀ t)) := by
      have htend_g : Tendsto (fun k : ℕ ↦ g (ρ k * t)) atTop (𝓝 (g t)) :=
        (hg_contAt t ht_mem).tendsto.comp (by simpa using hρ_tend.mul_const t)
      rw [hfg_eq] at htend_g
      refine htend_g.congr fun k ↦ ?_
      dsimp only [gk_piece, gk_fun]
      rw [ite_eq_left_iff.mpr (fun hm ↦ (hm ht_mem).elim)]
    have htend_h : Tendsto (fun k : ℕ ↦ h k t) atTop (𝓝 (4 * ‖f₀ t‖ ^ 2)) := by
      have hlim_eq : 2 * ‖f₀ t‖ ^ 2 + 2 * ‖f₀ t‖ ^ 2 - ‖f₀ t - f₀ t‖ ^ 2 = 4 * ‖f₀ t‖ ^ 2 := by
        rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]; ring
      rw [← hlim_eq]
      exact (((htend_gk.norm.pow 2).const_mul 2).add tendsto_const_nhds).sub
        ((htend_gk.sub tendsto_const_nhds).norm.pow 2)
    have htend_ofReal := (ENNReal.continuous_ofReal.tendsto (4 * ‖f₀ t‖ ^ 2)).comp htend_h
    change Tendsto (fun k : ℕ ↦ ENNReal.ofReal (h k t)) atTop
      (𝓝 (ENNReal.ofReal (4 * ‖f₀ t‖ ^ 2))) at htend_ofReal
    rw [htend_ofReal.liminf_eq, ht0]
  have hlhs_eval : ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1,
      liminf (fun k : ℕ ↦ ENNReal.ofReal (h k t)) atTop = ENNReal.ofReal (4 * ‖f‖ ^ 2) := by
    rw [lintegral_congr_ae hlhs_ae]
    have hf4_int : Integrable (fun t : ℝ ↦ 4 * ‖(f : ℝ → ℂ) t‖ ^ 2) unitOpenMeasure :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
        (Lp.memLp f)).const_mul 4
    rw [← ofReal_integral_eq_lintegral_ofReal hf4_int (.of_forall fun _ ↦ by positivity),
      integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]
  rw [← SetLike.mem_coe, ← (isClosed_muntzSubSpanClosure Λ hΛpos S).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  by_contra h_no
  push Not at h_no
  have hε_sq : ∀ k : ℕ, ε ^ 2 ≤ ‖gk k - f‖ ^ 2 := fun k ↦
    pow_le_pow_left₀ hε.le
      (by simpa [dist_eq_norm, norm_sub_rev] using h_no (gk k) (hgk_in_span k)) 2
  have hinv_tend : Tendsto (fun k : ℕ ↦ 2 * ((ρ k)⁻¹ * ‖f‖ ^ 2) + 2 * ‖f‖ ^ 2) atTop
      (𝓝 (4 * ‖f‖ ^ 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (ρ k)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hρ_tend.inv₀ one_ne_zero
    rw [inv_one] at h1
    have h2 := ((h1.mul_const (‖f‖ ^ 2)).const_mul 2).add_const (2 * ‖f‖ ^ 2)
    rw [one_mul, show 2 * ‖f‖ ^ 2 + 2 * ‖f‖ ^ 2 = 4 * ‖f‖ ^ 2 by ring] at h2
    exact h2
  have hev_upper : ∀ᶠ k : ℕ in atTop,
      ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h k t) ≤
        ENNReal.ofReal (4 * ‖f‖ ^ 2 - ε ^ 2 / 2) := by
    have hev_r := hinv_tend.eventually
      (Iic_mem_nhds (show 4 * ‖f‖ ^ 2 < 4 * ‖f‖ ^ 2 + ε ^ 2 / 2 by linarith [sq_pos_of_pos hε]))
    refine hev_r.mono fun k hk ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hh_int k) (.of_forall (hh_nonneg k)), hh_eq k]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * ‖gk k‖ ^ 2 + 2 * ‖f‖ ^ 2 ≤ 2 * ((ρ k)⁻¹ * ‖f‖ ^ 2) + 2 * ‖f‖ ^ 2 := by
      gcongr; exact hgk_norm_sq k
    linarith [hε_sq k]
  have hlim_le : liminf (fun k : ℕ ↦ ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h k t))
      atTop ≤ ENNReal.ofReal (4 * ‖f‖ ^ 2 - ε ^ 2 / 2) := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨k, hbk, hkC⟩ := (hb.and hev_upper).exists
    exact hbk.trans hkC
  have hcontra : ENNReal.ofReal (4 * ‖f‖ ^ 2) ≤ ENNReal.ofReal (4 * ‖f‖ ^ 2 - ε ^ 2 / 2) := by
    calc ENNReal.ofReal (4 * ‖f‖ ^ 2)
        = ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1,
            liminf (fun k : ℕ ↦ ENNReal.ofReal (h k t)) atTop := hlhs_eval.symm
      _ ≤ liminf (fun k : ℕ ↦ ∫⁻ t : ℝ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h k t))
            atTop := hfatou
      _ ≤ ENNReal.ofReal (4 * ‖f‖ ^ 2 - ε ^ 2 / 2) := hlim_le
  have hlt : ENNReal.ofReal (4 * ‖f‖ ^ 2 - ε ^ 2 / 2) < ENNReal.ofReal (4 * ‖f‖ ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [sq_pos_of_pos hε])
  exact hlt.not_ge hcontra

/-- **Converse series membership (`Lemma \ref{converse}`)**: if `Λ` satisfies `IsMuntzExpCondition`
and `f ∈ L²(0, 1)` agrees a.e. on `(0, 1)` with `g(t) = ∑' n, c_n t^{λ_n}` converging uniformly
on compact subsets of `[0, 1)`, then `f ∈ muntzSpanClosure Λ _`. -/
theorem mem_muntzSpanClosure_of_tendstoUniformlyOn_Ico {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) {f : Lp ℂ 2 unitOpenMeasure} {c : ℕ → ℂ}
    {g : ℝ → ℂ}
    (hunif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ (Λ n : ℂ)) g atTop K)
    (hfg : (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] g) :
    f ∈ muntzSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) := by
  rw [muntzSpanClosure_def]
  exact mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico (fun k ↦ (hΛ.pos k).le)
    (fun _ hn ↦ (hn (Set.mem_univ _)).elim) hunif hfg

end ConverseLemma

/-! ### 2. Canonical Biorthogonal System (`Lemma \ref{Bio}`) -/

section BiorthogonalSystem

private def muntzSubspaceExcept (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (n : ℕ) :
    Submodule ℂ ↥(muntzSpanClosure Λ hΛ) :=
  (Submodule.span ℂ (muntzSpanVec Λ hΛ '' {k : ℕ | k ≠ n})).topologicalClosure

private lemma coe_muntzSubspaceExcept_mem {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k} {n : ℕ}
    {v : ↥(muntzSpanClosure Λ hΛ)} (hv : v ∈ muntzSubspaceExcept Λ hΛ n) :
    (v : Lp ℂ 2 unitOpenMeasure) ∈ muntzSubSpanClosure Λ hΛ {k : ℕ | k ≠ n} := by
  have hcl : IsClosed {x : ↥(muntzSpanClosure Λ hΛ) |
      (x : Lp ℂ 2 unitOpenMeasure) ∈ muntzSubSpanClosure Λ hΛ {k : ℕ | k ≠ n}} :=
    (isClosed_muntzSubSpanClosure Λ hΛ {k : ℕ | k ≠ n}).preimage continuous_subtype_val
  have hsub : (Submodule.span ℂ (muntzSpanVec Λ hΛ '' {k : ℕ | k ≠ n}) :
      Set ↥(muntzSpanClosure Λ hΛ)) ⊆ {x |
        (x : Lp ℂ 2 unitOpenMeasure) ∈ muntzSubSpanClosure Λ hΛ {k : ℕ | k ≠ n}} := by
    intro x hx
    change (x : Lp ℂ 2 unitOpenMeasure) ∈ muntzSubSpanClosure Λ hΛ {k : ℕ | k ≠ n}
    induction hx using Submodule.span_induction with
    | mem u hu =>
        rcases hu with ⟨k, hk, rfl⟩
        rw [coe_muntzSpanVec]
        exact muntzUnitLp_mem_muntzSubSpanClosure Λ hΛ hk
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  exact closure_minimal hsub hcl hv

private lemma mem_muntzSubspaceExcept_of_mem_subSpan {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k}
    {S : Set ℕ} {n : ℕ} (hnS : n ∉ S) {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSubSpanClosure Λ hΛ S) :
    (⟨f, muntzSpanClosure_def Λ hΛ ▸ muntzSubSpanClosure_mono (Set.subset_univ S) hf⟩ :
        ↥(muntzSpanClosure Λ hΛ)) ∈
      muntzSubspaceExcept Λ hΛ n := by
  let V := muntzSubspaceExcept Λ hΛ n
  let W : Submodule ℂ (Lp ℂ 2 unitOpenMeasure) := {
    carrier := {x : Lp ℂ 2 unitOpenMeasure |
      ∃ hx : x ∈ muntzSpanClosure Λ hΛ, (⟨x, hx⟩ : ↥(muntzSpanClosure Λ hΛ)) ∈ V}
    zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem V⟩
    add_mem' := fun ⟨hx, hxV⟩ ⟨hy, hyV⟩ ↦
      ⟨Submodule.add_mem _ hx hy, Submodule.add_mem V hxV hyV⟩
    smul_mem' := fun c _ ⟨hx, hxV⟩ ↦
      ⟨Submodule.smul_mem _ c hx, Submodule.smul_mem V c hxV⟩ }
  have hcl : IsClosed (W : Set (Lp ℂ 2 unitOpenMeasure)) := by
    let ι := (muntzSpanClosure Λ hΛ).subtypeL
    have heq : (W : Set (Lp ℂ 2 unitOpenMeasure)) = ι '' (V : Set ↥(muntzSpanClosure Λ hΛ)) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_image, ι]
      constructor
      · rintro ⟨hx, hxV⟩
        exact ⟨⟨x, hx⟩, hxV, rfl⟩
      · rintro ⟨y, hyV, rfl⟩
        exact ⟨y.2, hyV⟩
    rw [heq]
    have hisom : Isometry ι := (muntzSpanClosure Λ hΛ).subtypeₗᵢ.isometry
    have hclosed_V : IsClosed (V : Set ↥(muntzSpanClosure Λ hΛ)) :=
      Submodule.isClosed_topologicalClosure _
    exact hisom.isClosedEmbedding.isClosed_iff_image_isClosed.mp hclosed_V
  have hsub : (Submodule.span ℂ ((fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k)) '' S) :
      Set (Lp ℂ 2 unitOpenMeasure)) ⊆ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hkS, rfl⟩
    refine ⟨muntzUnitLp_mem_muntzSpanClosure Λ hΛ k, ?_⟩
    have hkn : k ≠ n := fun h ↦ hnS (h ▸ hkS)
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨k, hkn, Subtype.ext (coe_muntzSpanVec Λ hΛ k)⟩)
  have hfW : f ∈ W := by
    rw [muntzSubSpanClosure_def] at hf
    exact closure_minimal hsub hcl hf
  exact hfW.2

/-- The canonical biorthogonal dual family `r_Λ = {r_n}` in `muntzSpanClosure`, defined via
Hilbert-space projection onto `overline{span}{e_k : k ≠ n}` (`Lemma \ref{Bio}`). -/
def muntzDual (Λ : ℕ → ℝ) (hΛ : ∀ k : ℕ, -1 / 2 < Λ k) (n : ℕ) :
    ↥(muntzSpanClosure Λ hΛ) :=
  have : CompleteSpace ↥(muntzSpanClosure Λ hΛ) :=
    (isClosed_muntzSpanClosure Λ hΛ).completeSpace_coe
  let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛ) :=
    (Submodule.span ℂ (muntzSpanVec Λ hΛ '' {k : ℕ | k ≠ n})).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : ↥(muntzSpanClosure Λ hΛ) := muntzSpanVec Λ hΛ n - V.starProjection (muntzSpanVec Λ hΛ n)
  (((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w

/-- Definitional unfolding of `muntzDual`. -/
theorem muntzDual_def (Λ : ℕ → ℝ) (hΛ : ∀ k : ℕ, -1 / 2 < Λ k) (n : ℕ) :
    muntzDual Λ hΛ n =
      have : CompleteSpace ↥(muntzSpanClosure Λ hΛ) :=
        (isClosed_muntzSpanClosure Λ hΛ).completeSpace_coe
      let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛ) :=
        (Submodule.span ℂ (muntzSpanVec Λ hΛ '' {k : ℕ | k ≠ n})).topologicalClosure
      have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      let w : ↥(muntzSpanClosure Λ hΛ) :=
        muntzSpanVec Λ hΛ n - V.starProjection (muntzSpanVec Λ hΛ n)
      (((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w := by rfl

private lemma muntzDual_remainder_ne_zero {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (n : ℕ) :
    have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
    let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛpos) := muntzSubspaceExcept Λ hΛpos n
    have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    muntzSpanVec Λ hΛpos n -
      (muntzSubspaceExcept Λ hΛpos n).starProjection (muntzSpanVec Λ hΛpos n) ≠ 0 := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛpos) := muntzSubspaceExcept Λ hΛpos n
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨m, hm, hdist⟩ :=
    luxemburgKorevaar_muntz_dist_ge hΛ (ε := 1 / 2) (by norm_num) (by norm_num)
  have hmem := coe_muntzSubspaceExcept_mem (V.starProjection_apply_mem (muntzSpanVec Λ hΛpos n))
  have hlow := hdist n _ hmem
  rw [← coe_muntzSpanVec Λ hΛpos n] at hlow
  have hpos_low : 0 < m * (1 - 1 / 2 : ℝ) ^ Λ n :=
    mul_pos hm (Real.rpow_pos_of_pos (by norm_num) _)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos_low hlow)

/-- Left biorthogonality: `⟪muntzDual Λ _ n, muntzSpanVec Λ _ k⟫_ℂ = 1` if `k = n` and `0`
otherwise (`Lemma \ref{Bio}`). -/
theorem muntzDual_inner_muntzSpanVec {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (n k : ℕ) :
    ⟪muntzDual Λ (fun j ↦ by linarith [hΛ.pos j]) n,
      muntzSpanVec Λ (fun j ↦ by linarith [hΛ.pos j]) k⟫_ℂ =
      @ite ℂ (k = n) (Classical.propDecidable _) 1 0 := by
  classical
  have hΛpos : ∀ j : ℕ, -1 / 2 < Λ j := fun j ↦ by linarith [hΛ.pos j]
  let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛpos) := muntzSubspaceExcept Λ hΛpos n
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Φ : ↥(muntzSpanClosure Λ hΛpos) := V.starProjection (muntzSpanVec Λ hΛpos n)
  let w : ↥(muntzSpanClosure Λ hΛpos) := muntzSpanVec Λ hΛpos n - Φ
  have hw_orth : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (muntzSpanVec Λ hΛpos n)
  have hw_ne : w ≠ 0 := muntzDual_remainder_ne_zero hΛ n
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [muntzDual_def]
  dsimp only
  rw [inner_smul_left]
  have hconj : starRingEnd ℂ (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) = (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
    simp [Complex.conj_ofReal]
  change starRingEnd ℂ (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) * ⟪w, muntzSpanVec Λ hΛpos k⟫_ℂ = _
  rw [hconj]
  by_cases hkn : k = n
  · subst hkn
    have hΦ_orth : ⟪w, Φ⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal V w).mp hw_orth Φ (V.starProjection_apply_mem _))
    have hwe : ⟪w, muntzSpanVec Λ hΛpos k⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hdecomp : muntzSpanVec Λ hΛpos k = w + Φ := by dsimp only [w, Φ]; abel
      rw [hdecomp, inner_add_right, hΦ_orth, add_zero, inner_self_eq_norm_sq_to_K]
      simp
    have hsq_ne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hnorm_pos.ne')
    rw [hwe, inv_mul_cancel₀ hsq_ne]
    simp
  · have hek_mem : muntzSpanVec Λ hΛpos k ∈ V :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, by simpa using hkn, rfl⟩)
    have hwek : ⟪w, muntzSpanVec Λ hΛpos k⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V w).mp hw_orth _ hek_mem)
    simp [hkn, hwek]

/-- The Muntz power family `muntzSpanVec Λ` and `muntzDual Λ` form a biorthogonal pair in
`muntzSpanClosure` (`Lemma \ref{Bio}`). -/
theorem isBiorthogonal_muntzDual {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsBiorthogonal ℂ
      (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k]))
      (muntzDual Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  classical
  rw [InnerProductSpace.isBiorthogonal_iff_ite]
  intro k n
  rw [← inner_conj_symm, muntzDual_inner_muntzSpanVec hΛ n k]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

/-- `muntzDual Λ` agrees with the canonical unique biorthogonal dual from `IsExactFamily`. -/
theorem muntzDual_eq_biorthogonalDual {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) =
      (isExactFamily_muntzSpanVec hΛ).biorthogonalDual := by
  exact (isExactFamily_muntzSpanVec hΛ).eq_biorthogonalDual_of_isBiorthogonal
    (isBiorthogonal_muntzDual hΛ)

/-- **Uniqueness of the biorthogonal family (`Lemma \ref{Bio}`)**: `muntzDual Λ` is the unique
family in `muntzSpanClosure Λ` biorthogonal to `muntzSpanVec Λ`. -/
theorem existsUnique_biorthogonal_muntzSpanVec {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    ∃! r : ℕ → ↥(muntzSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k])),
      InnerProductSpace.IsBiorthogonal ℂ (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k])) r := by
  exact (isExactFamily_muntzSpanVec hΛ).existsUnique_isBiorthogonal

/-- Every `muntzDual Λ _ n` is nonzero in `muntzSpanClosure` (and in `L²(0, 1)`). -/
theorem muntzDual_ne_zero {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) (n : ℕ) :
    muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n ≠ 0 := by
  intro h0
  have h1 := (isBiorthogonal_muntzDual hΛ).inner_self n
  simp [h0] at h1

/-- If `n ∉ S`, then `muntzDual Λ _ n` is orthogonal in `L²(0, 1)` to every element of
`muntzSubSpanClosure Λ _ S`. -/
theorem muntzDual_inner_eq_zero_of_notMem {Λ : ℕ → ℝ}
    (hΛ : MeasureTheory.IsMuntzExpCondition Λ) {S : Set ℕ} {n : ℕ} (hnS : n ∉ S)
    {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSubSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) S) :
    ⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ = 0 := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛpos) := muntzSubspaceExcept Λ hΛpos n
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : ↥(muntzSpanClosure Λ hΛpos) :=
    muntzSpanVec Λ hΛpos n - V.starProjection (muntzSpanVec Λ hΛpos n)
  have hw_orth : w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (muntzSpanVec Λ hΛpos n)
  let f' : ↥(muntzSpanClosure Λ hΛpos) :=
    ⟨f, muntzSpanClosure_def Λ hΛpos ▸ muntzSubSpanClosure_mono (Set.subset_univ S) hf⟩
  have hfV : f' ∈ V := mem_muntzSubspaceExcept_of_mem_subSpan hnS hf
  have hwf : ⟪w, f'⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V w).mp hw_orth f' hfV)
  have hdual_sub : ⟪muntzDual Λ hΛpos n, f'⟫_ℂ = 0 := by
    rw [muntzDual_def]
    dsimp only
    rw [inner_smul_left]
    change starRingEnd ℂ (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) * ⟪w, f'⟫_ℂ = 0
    rw [hwf, mul_zero]
  exact hdual_sub

/-- **Sharp biorthogonal norm bound (`Lemma \ref{Bio}`, Eq. `\ref{rnkbound}`)**: for every
`ε > 0`, there exists `m > 0` independent of `n` such that `‖r_n‖ ≤ m * (1 + ε) ^ Λ n`. -/
theorem norm_muntzDual_le {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ n : ℕ,
      ‖muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n‖ ≤ m * (1 + ε) ^ Λ n := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let ε' : ℝ := ε / (1 + ε)
  have hε'0 : 0 < ε' := div_pos hε (by linarith)
  have hε'1 : ε' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨m₀, hm₀, hdist⟩ := luxemburgKorevaar_muntz_dist_ge hΛ hε'0 hε'1
  refine ⟨m₀⁻¹, inv_pos.mpr hm₀, fun n ↦ ?_⟩
  let V : Submodule ℂ ↥(muntzSpanClosure Λ hΛpos) := muntzSubspaceExcept Λ hΛpos n
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let w : ↥(muntzSpanClosure Λ hΛpos) :=
    muntzSpanVec Λ hΛpos n - V.starProjection (muntzSpanVec Λ hΛpos n)
  have hw_ne : w ≠ 0 := muntzDual_remainder_ne_zero hΛ n
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hlow : m₀ * (1 - ε') ^ Λ n ≤ ‖w‖ := by
    have hmem := coe_muntzSubspaceExcept_mem (V.starProjection_apply_mem (muntzSpanVec Λ hΛpos n))
    have hdist_n := hdist n _ hmem
    rwa [← coe_muntzSpanVec Λ hΛpos n] at hdist_n
  have hnorm_dual : ‖muntzDual Λ hΛpos n‖ = ‖w‖⁻¹ := by
    rw [muntzDual_def]
    dsimp only
    change ‖(((‖w‖ ^ 2 : ℝ) : ℂ))⁻¹ • w‖ = ‖w‖⁻¹
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg (sq_nonneg _), sq, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', mul_one]
  rw [hnorm_dual]
  have h1ε'_eq : 1 - ε' = (1 + ε)⁻¹ := by dsimp only [ε']; field_simp; ring
  have hm_pos : 0 < m₀ * (1 - ε') ^ Λ n :=
    mul_pos hm₀ (Real.rpow_pos_of_pos (by linarith) _)
  calc ‖w‖⁻¹ ≤ (m₀ * (1 - ε') ^ Λ n)⁻¹ := inv_anti₀ hm_pos hlow
    _ = m₀⁻¹ * ((1 - ε') ^ Λ n)⁻¹ := by rw [mul_inv_rev, mul_comm]
    _ = m₀⁻¹ * (1 + ε) ^ Λ n := by
        rw [h1ε'_eq, Real.inv_rpow (by linarith : (0 : ℝ) ≤ 1 + ε) (Λ n), inv_inv]

end BiorthogonalSystem

/-! ### 3. Main Theorem on the Biorthogonal System (`Theorem \ref{biorthogonalsystem}`) -/

section MainBiorthogonalTheorem

/-- Coefficient growth estimate `‖⟪r_n, f⟫_ℂ‖ ≤ M * (1 + ε) ^ Λ n` for any `f ∈ L²(0, 1)`. -/
theorem norm_inner_muntzDual_le {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (f : Lp ℂ 2 unitOpenMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ n : ℕ,
      ‖⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ‖ ≤
        M * (1 + ε) ^ Λ n := by
  obtain ⟨m, hm, hbd⟩ := norm_muntzDual_le hΛ hε
  refine ⟨max (‖f‖ * m) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  have hcs := @norm_inner_le_norm ℂ (Lp ℂ 2 unitOpenMeasure) _ _ _
    (muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure) f
  have hnorm_eq :
      ‖(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure)‖ =
        ‖muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n‖ := rfl
  rw [hnorm_eq] at hcs
  have hmul : ‖muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n‖ * ‖f‖ ≤
      max (‖f‖ * m) 1 * (1 + ε) ^ Λ n := by
    calc ‖muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n‖ * ‖f‖
        ≤ (m * (1 + ε) ^ Λ n) * ‖f‖ := mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)
      _ = (‖f‖ * m) * (1 + ε) ^ Λ n := by ring
      _ ≤ max (‖f‖ * m) 1 * (1 + ε) ^ Λ n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  exact hcs.trans hmul

/-- **Theorem `\ref{biorthogonalsystem}` (I)**: every `f ∈ muntzSpanClosure Λ _` admits an
analytic extension `F` on `openSlitDisk` represented on `paperSlitDisk` as
`F(z) = ∑' n, ⟪r_n, f⟫_ℂ * z ^ Λ_n` (recall paper `⟨f, r_n⟩ = ⟪r_n, f⟫_ℂ`), converging uniformly
on compact subsets of `paperSlitDisk` and agreeing with `f` a.e. on `(0, 1)`. -/
theorem biorthogonalsystem_I {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k])) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F openSlitDisk ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDisk →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N,
            ⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ *
              z ^ (Λ n : ℂ))
          F atTop K) ∧
      (∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦
        ⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ *
          z ^ (Λ n : ℂ)) (F z)) ∧
      (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  obtain ⟨c, F, -, hana, hunif, hsum, hae⟩ := clarksonErdosSchwartz hΛ hf
  have hc_eq : ∀ n : ℕ, ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ = c n := fun n ↦ by
    let f_n : Lp ℂ 2 unitOpenMeasure := f - c n • muntzUnitLp (Λ n) (hΛpos n)
    let c' : ℕ → ℂ := fun k ↦ if k = n then 0 else c k
    let g' : ℝ → ℂ := fun t ↦ F (t : ℂ) - c n * (t : ℂ) ^ (Λ n : ℂ)
    have hunif_Ico : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ (Λ k : ℂ))
          g' atTop K := by
      intro K hK hK_sub
      have hKc_comp : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
      have hKc_sub : Complex.ofReal '' K ⊆ paperSlitDisk := by
        rintro _ ⟨t, ht, rfl⟩
        exact ofReal_mem_paperSlitDisk (hK_sub ht)
      have hunif_K := Metric.tendstoUniformlyOn_iff.mp (hunif _ hKc_comp hKc_sub)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (hunif_K ε hε).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨max N₀ (n + 1), fun N hN t htK ↦ ?_⟩
      have hN₀_le : N₀ ≤ N := (le_max_left _ _).trans hN
      have hn_lt : n < N := (le_max_right _ _).trans hN
      have hsum_split : (∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ (Λ k : ℂ)) =
          (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k : ℂ)) - c n * (t : ℂ) ^ (Λ n : ℂ) := by
        have heq_sub : ∑ k ∈ Finset.range N,
            (if k = n then -c n * (t : ℂ) ^ (Λ n : ℂ) else (0 : ℂ)) =
            -(c n * (t : ℂ) ^ (Λ n : ℂ)) := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr hn_lt]
        calc ∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ (Λ k : ℂ)
            = ∑ k ∈ Finset.range N, (c k * (t : ℂ) ^ (Λ k : ℂ) +
                if k = n then -c n * (t : ℂ) ^ (Λ n : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [c']
              split_ifs with hkn
              · subst hkn; ring
              · ring
          _ = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k : ℂ)) +
                ∑ k ∈ Finset.range N, (if k = n then -c n * (t : ℂ) ^ (Λ n : ℂ) else 0) :=
              Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k : ℂ)) -
                c n * (t : ℂ) ^ (Λ n : ℂ) := by rw [heq_sub, sub_eq_add_neg]
      rw [hsum_split]
      dsimp only [g']
      have hd := hN₀ N hN₀_le (t : ℂ) ⟨t, htK, rfl⟩
      simpa [Complex.dist_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hd
    have hf_n_ae : (f_n : ℝ → ℂ) =ᵐ[unitOpenMeasure] g' := by
      filter_upwards [Lp.coeFn_sub f (c n • muntzUnitLp (Λ n) (hΛpos n)),
        Lp.coeFn_smul (c n) (muntzUnitLp (Λ n) (hΛpos n)),
        coeFn_muntzUnitLp_ae (Λ n) (hΛpos n), hae, ae_restrict_mem measurableSet_Ioo]
        with t hsub hsmul hm hft ht_mem
      dsimp only [g']
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hm,
        muntzPowerFun_eq_cpow_of_nonneg (Λ n) ht_mem.1.le, hft]
    have hf_n_mem : f_n ∈ muntzSubSpanClosure Λ hΛpos {k : ℕ | k ≠ n} :=
      mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico (fun k ↦ (hΛ.pos k).le)
        (fun k hk ↦ by dsimp only [c']; simp at hk; simp [hk]) hunif_Ico hf_n_ae
    have horth : ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f_n⟫_ℂ = 0 :=
      muntzDual_inner_eq_zero_of_notMem hΛ (by simp) hf_n_mem
    have hf_split : f = c n • muntzUnitLp (Λ n) (hΛpos n) + f_n := by dsimp only [f_n]; abel
    have hself : ⟪muntzDual Λ hΛpos n, muntzSpanVec Λ hΛpos n⟫_ℂ = 1 := by
      simpa using muntzDual_inner_muntzSpanVec hΛ n n
    calc ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ
        = ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            c n • muntzUnitLp (Λ n) (hΛpos n) + f_n⟫_ℂ := by rw [← hf_split]
      _ = c n * ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), muntzUnitLp (Λ n) (hΛpos n)⟫_ℂ +
            ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f_n⟫_ℂ := by
          rw [inner_add_right, inner_smul_right]
      _ = c n * 1 + 0 := by rw [← coe_muntzSpanVec Λ hΛpos n, show
            ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
              (muntzSpanVec Λ hΛpos n : Lp ℂ 2 unitOpenMeasure)⟫_ℂ =
            ⟪muntzDual Λ hΛpos n, muntzSpanVec Λ hΛpos n⟫_ℂ from rfl, hself, horth]
      _ = c n := by ring
  refine ⟨F, hana, ?_, ?_, hae⟩
  · intro K hK hK_sub
    simpa [hc_eq] using hunif K hK hK_sub
  · intro z hz
    simpa [hc_eq] using hsum z hz

/-- **Theorem `\ref{biorthogonalsystem}` (I), positive-integer exponent form**: when
`Λ : ℕ → ℕ` satisfies `IsNatLKCondition Λ`, every `f ∈ muntzSpanClosure` extends to an
analytic function `F` on the open unit disk `Metric.ball 0 1` represented everywhere on
`Metric.ball 0 1` by `∑' n, ⟪r_n, f⟫_ℂ * z ^ Λ_n`. -/
theorem biorthogonalsystem_I_nat {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k])) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N,
            ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k])
              n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ * z ^ (Λ n))
          F atTop K) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
        ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k])
          n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ * z ^ (Λ n)) (F z)) ∧
      (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  have hΛR := hΛ.isMuntzExpCondition
  have hΛpos : ∀ k : ℕ, -1 / 2 < (Λ k : ℝ) := fun k ↦ by linarith [hΛR.pos k]
  obtain ⟨c, F, -, hana, hunif, hhasSum, hae⟩ := clarksonErdosSchwartz_nat hΛ hf
  have hc_eq : ∀ n : ℕ,
      ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ = c n := fun n ↦ by
    let f_n : Lp ℂ 2 unitOpenMeasure := f - c n • muntzUnitLp (Λ n : ℝ) (hΛpos n)
    let c' : ℕ → ℂ := fun k ↦ if k = n then 0 else c k
    let g' : ℝ → ℂ := fun t ↦ F (t : ℂ) - c n * (t : ℂ) ^ (Λ n)
    have hunif_Ico : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun t : ℝ ↦ ∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ ((Λ k : ℝ) : ℂ))
          g' atTop K := by
      intro K hK hK_sub
      have hKc_comp : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
      have hKc_sub : Complex.ofReal '' K ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨t, ht, rfl⟩
        have ht_mem := hK_sub ht
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_mem.1]
        exact ht_mem.2
      have hunif_K := Metric.tendstoUniformlyOn_iff.mp (hunif _ hKc_comp hKc_sub)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (hunif_K ε hε).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨max N₀ (n + 1), fun N hN t htK ↦ ?_⟩
      have hN₀_le : N₀ ≤ N := (le_max_left _ _).trans hN
      have hn_lt : n < N := (le_max_right _ _).trans hN
      have hsum_split : (∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ ((Λ k : ℝ) : ℂ)) =
          (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k)) - c n * (t : ℂ) ^ (Λ n) := by
        have heq_sub : ∑ k ∈ Finset.range N,
            (if k = n then -c n * (t : ℂ) ^ (Λ n) else (0 : ℂ)) =
            -(c n * (t : ℂ) ^ (Λ n)) := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr hn_lt]
        calc ∑ k ∈ Finset.range N, c' k * (t : ℂ) ^ ((Λ k : ℝ) : ℂ)
            = ∑ k ∈ Finset.range N, (c k * (t : ℂ) ^ (Λ k) +
                if k = n then -c n * (t : ℂ) ^ (Λ n) else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [c']
              rw [Complex.ofReal_natCast, Complex.cpow_natCast]
              split_ifs with hkn
              · subst hkn; ring
              · ring
          _ = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k)) +
                ∑ k ∈ Finset.range N, (if k = n then -c n * (t : ℂ) ^ (Λ n) else 0) :=
              Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.range N, c k * (t : ℂ) ^ (Λ k)) - c n * (t : ℂ) ^ (Λ n) := by
              rw [heq_sub, sub_eq_add_neg]
      rw [hsum_split]
      dsimp only [g']
      have hd := hN₀ N hN₀_le (t : ℂ) ⟨t, htK, rfl⟩
      simpa [Complex.dist_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hd
    have hf_n_ae : (f_n : ℝ → ℂ) =ᵐ[unitOpenMeasure] g' := by
      filter_upwards [Lp.coeFn_sub f (c n • muntzUnitLp (Λ n : ℝ) (hΛpos n)),
        Lp.coeFn_smul (c n) (muntzUnitLp (Λ n : ℝ) (hΛpos n)),
        coeFn_muntzUnitLp_ae (Λ n : ℝ) (hΛpos n), hae, ae_restrict_mem measurableSet_Ioo]
        with t hsub hsmul hm hft ht_mem
      dsimp only [g']
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hm,
        muntzPowerFun_eq_cpow_of_nonneg (Λ n : ℝ) ht_mem.1.le, Complex.ofReal_natCast,
        Complex.cpow_natCast, hft]
    have hf_n_mem : f_n ∈ muntzSubSpanClosure (fun k ↦ (Λ k : ℝ)) hΛpos {k : ℕ | k ≠ n} :=
      mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico (fun k ↦ (hΛR.pos k).le)
        (fun k hk ↦ by dsimp only [c']; simp at hk; simp [hk]) hunif_Ico hf_n_ae
    have horth : ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure), f_n⟫_ℂ = 0 :=
      muntzDual_inner_eq_zero_of_notMem hΛR (by simp) hf_n_mem
    have hf_split : f = c n • muntzUnitLp (Λ n : ℝ) (hΛpos n) + f_n := by dsimp only [f_n]; abel
    have hself : ⟪muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n,
        muntzSpanVec (fun k ↦ (Λ k : ℝ)) hΛpos n⟫_ℂ = 1 := by
      simpa using muntzDual_inner_muntzSpanVec hΛR n n
    calc ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ
        = ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure),
            c n • muntzUnitLp (Λ n : ℝ) (hΛpos n) + f_n⟫_ℂ := by rw [← hf_split]
      _ = c n * ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure),
              muntzUnitLp (Λ n : ℝ) (hΛpos n)⟫_ℂ +
            ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure), f_n⟫_ℂ := by
          rw [inner_add_right, inner_smul_right]
      _ = c n * 1 + 0 := by rw [← coe_muntzSpanVec (fun k ↦ (Λ k : ℝ)) hΛpos n, show
            ⟪(muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure),
              (muntzSpanVec (fun k ↦ (Λ k : ℝ)) hΛpos n : Lp ℂ 2 unitOpenMeasure)⟫_ℂ =
            ⟪muntzDual (fun k ↦ (Λ k : ℝ)) hΛpos n,
              muntzSpanVec (fun k ↦ (Λ k : ℝ)) hΛpos n⟫_ℂ from rfl, hself, horth]
      _ = c n := by ring
  refine ⟨F, hana, ?_, ?_, hae⟩
  · intro K hK hK_sub
    simpa [hc_eq] using hunif K hK hK_sub
  · intro z hz
    simpa [hc_eq] using hhasSum z hz

/-- **Theorem `\ref{biorthogonalsystem}` (II)**: for every `f ∈ L²(0, 1)`, the series
`f^*(z) = ∑' n, ⟪r_n, f⟫_ℂ * z ^ Λ_n` converges uniformly on compact subsets of `paperSlitDisk`,
defines an analytic function on `openSlitDisk`, and agrees a.e. on `(0, 1)` with the orthogonal
projection of `f` onto `muntzSpanClosure Λ _`. -/
theorem biorthogonalsystem_II {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    (f : Lp ℂ 2 unitOpenMeasure) :
    ∃ (g : Lp ℂ 2 unitOpenMeasure) (F : ℂ → ℂ),
      g ∈ muntzSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) ∧
      AnalyticOnNhd ℂ F openSlitDisk ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDisk →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N,
            ⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ *
              z ^ (Λ n : ℂ))
          F atTop K) ∧
      (∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦
        ⟪(muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ *
          z ^ (Λ n : ℂ)) (F z)) ∧
      (g : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let V := muntzSpanClosure Λ hΛpos
  have : CompleteSpace V := (isClosed_muntzSpanClosure Λ hΛpos).completeSpace_coe
  let g : Lp ℂ 2 unitOpenMeasure := V.starProjection f
  have hg_mem : g ∈ V := V.starProjection_apply_mem f
  have hsub_orth : f - g ∈ Vᗮ := V.sub_starProjection_mem_orthogonal f
  have hc_eq : ∀ n : ℕ,
      ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), g⟫_ℂ =
        ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f⟫_ℂ := fun n ↦ by
    have h0 : ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure), f - g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal V (f - g)).mp hsub_orth _ (muntzDual Λ hΛpos n).2
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨F, hana, hunif, hsum, hae⟩ := biorthogonalsystem_I hΛ hg_mem
  refine ⟨g, F, hg_mem, hana, ?_, ?_, hae⟩
  · intro K hK hK_sub
    simpa [hc_eq] using hunif K hK hK_sub
  · intro z hz
    simpa [hc_eq] using hsum z hz

/-- The biorthogonal family `muntzDual Λ` is complete in `muntzSpanClosure Λ`. -/
theorem isCompleteFamily_muntzDual {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsCompleteFamily ℂ
      (muntzDual Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero]
  intro x hx
  obtain ⟨F, -, _, hsum, hae⟩ := biorthogonalsystem_I hΛ x.2
  have hF0 : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → F (t : ℂ) = 0 := fun t ht ↦ by
    have hs := hsum (t : ℂ) (ofReal_mem_paperSlitDisk ⟨ht.1.le, ht.2⟩)
    have hzero : HasSum (fun n : ℕ ↦
        ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
          (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ * (t : ℂ) ^ (Λ n : ℂ)) 0 := by
      have hterm : ∀ n : ℕ,
          ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ * (t : ℂ) ^ (Λ n : ℂ) = 0 := fun n ↦ by
        change ⟪muntzDual Λ hΛpos n, x⟫_ℂ * _ = 0
        rw [hx n, zero_mul]
      simp [hterm]
    exact hs.unique hzero
  have hx_ae : ((x : Lp ℂ 2 unitOpenMeasure) : ℝ → ℂ) =ᵐ[unitOpenMeasure] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    exact ht.trans (hF0 t ht_mem)
  exact Subtype.ext (Lp.ext (hx_ae.trans (Lp.coeFn_zero ℂ 2 unitOpenMeasure).symm))

/-- **Theorem `\ref{biorthogonalsystem}` (III)**: under `IsMuntzExpCondition`, `muntzSpanVec Λ`
is a Markushevich basis for `muntzSpanClosure Λ`. -/
theorem biorthogonalsystem_III {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsMarkushevichBasis ℂ
      (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  rw [(isExactFamily_muntzSpanVec hΛ).isMarkushevichBasis_iff_isCompleteFamily_biorthogonalDual,
    ← muntzDual_eq_biorthogonalDual hΛ]
  exact isCompleteFamily_muntzDual hΛ

/-- **Theorem `\ref{biorthogonalsystem}` (IV)**: under `IsMuntzExpCondition`, `muntzSpanVec Λ`
is a strong Markushevich basis (hereditarily complete) in `muntzSpanClosure Λ`. -/
theorem biorthogonalsystem_IV {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ) :
    InnerProductSpace.IsHereditarilyComplete ℂ
      (muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k])) := by
  classical
  have hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  rw [(isExactFamily_muntzSpanVec hΛ).isHereditarilyComplete_iff_forall_inner_eq_zero]
  intro N₁ x hx₁ hx₂
  rw [← muntzDual_eq_biorthogonalDual hΛ] at hx₂
  obtain ⟨F, -, hunif, _, hae⟩ := biorthogonalsystem_I hΛ x.2
  have hunif_Ico : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N,
          (if n ∈ N₁ then ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
              (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ else 0) * (t : ℂ) ^ (Λ n : ℂ))
        (fun t : ℝ ↦ F (t : ℂ)) atTop K := by
    intro K hK hK_sub
    have hKc_comp : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
    have hKc_sub : Complex.ofReal '' K ⊆ paperSlitDisk := by
      rintro _ ⟨t, ht, rfl⟩
      exact ofReal_mem_paperSlitDisk (hK_sub ht)
    have hunif_K := Metric.tendstoUniformlyOn_iff.mp (hunif _ hKc_comp hKc_sub)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hunif_K ε hε] with N hN t htK
    have hsum_eq :
        (∑ n ∈ Finset.range N,
          (if n ∈ N₁ then ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
              (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ else 0) * (t : ℂ) ^ (Λ n : ℂ)) =
          ∑ n ∈ Finset.range N, ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ * (t : ℂ) ^ (Λ n : ℂ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hn
      · rfl
      · have h0 : ⟪(muntzDual Λ hΛpos n : Lp ℂ 2 unitOpenMeasure),
            (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0 := hx₂ n hn
        rw [h0, zero_mul]
    rw [hsum_eq]
    exact hN (t : ℂ) ⟨t, htK, rfl⟩
  have hx_sub : (x : Lp ℂ 2 unitOpenMeasure) ∈ muntzSubSpanClosure Λ hΛpos N₁ :=
    mem_muntzSubSpanClosure_of_tendstoUniformlyOn_Ico (fun k ↦ (hΛ.pos k).le)
      (fun n hn ↦ by simp [hn]) hunif_Ico hae
  have hx_orth : ∀ y ∈ muntzSubSpanClosure Λ hΛpos N₁,
      ⟪y, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0 := by
    intro y hy
    have hcl : IsClosed {z : Lp ℂ 2 unitOpenMeasure |
        ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (Submodule.span ℂ ((fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛpos k)) '' N₁) :
        Set (Lp ℂ 2 unitOpenMeasure)) ⊆
        {z : Lp ℂ 2 unitOpenMeasure | ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0} := by
      intro z hz
      change ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0
      induction hz using Submodule.span_induction with
      | mem u hu =>
          rcases hu with ⟨n, hn, rfl⟩
          dsimp only
          rw [← coe_muntzSpanVec Λ hΛpos n]
          exact hx₁ n hn
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    rw [muntzSubSpanClosure_def] at hy
    exact closure_minimal hsub hcl hy
  exact Subtype.ext (inner_self_eq_zero.mp (hx_orth _ hx_sub))

/-- **Theorem `\ref{biorthogonalsystem}` (IV), mixed-span form**: for every disjoint partition
`ℕ = N₁ ∪ N₂`, the mixed family `(muntzSpanVec Λ '' N₁) ∪ (muntzDual Λ '' N₂)` has dense
span in `muntzSpanClosure Λ`. -/
theorem biorthogonalsystem_IV_mixedSpan {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {N₁ N₂ : Set ℕ} (hd : Disjoint N₁ N₂) (hu : N₁ ∪ N₂ = Set.univ) :
    (Submodule.span ℂ ((muntzSpanVec Λ (fun k ↦ by linarith [hΛ.pos k]) '' N₁) ∪
      (muntzDual Λ (fun k ↦ by linarith [hΛ.pos k]) '' N₂))).topologicalClosure = ⊤ := by
  have hstrong := (isExactFamily_muntzSpanVec hΛ).isHereditarilyComplete_iff.mp
    (biorthogonalsystem_IV hΛ) N₁ N₂ hd hu
  simpa [← muntzDual_eq_biorthogonalDual hΛ] using hstrong

end MainBiorthogonalTheorem

/-! ### 4. Slit-Disk Endpoint Erratum Counterexamples -/

section SlitDiskErrata

/-- The set `paperSlitDisk = 𝔻 \ (-1, 0)` written in the paper is not open in `ℂ` because `0` lies
in `paperSlitDisk` while every neighborhood of `0` meets `(-1, 0)`. -/
theorem not_isOpen_paperSlitDisk : ¬ IsOpen paperSlitDisk := by
  intro hopen
  have h0 : (0 : ℂ) ∈ paperSlitDisk := ofReal_mem_paperSlitDisk ⟨le_rfl, zero_lt_one⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let δ : ℝ := -(min r 1 / 2)
  have hδ_ball : (δ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by dsimp only [δ]; linarith [lt_min hr one_pos])]
    have hmin : min r 1 ≤ r := min_le_left r 1
    dsimp only [δ]
    linarith [lt_min hr one_pos]
  have hδ_mem := hball hδ_ball
  rw [mem_paperSlitDiskOfRadius_iff] at hδ_mem
  apply hδ_mem.2
  refine ⟨Complex.ofReal_im δ, ?_, ?_⟩
  · have hmin : min r 1 ≤ 1 := min_le_right r 1
    rw [Complex.ofReal_re]
    dsimp only [δ]; linarith [lt_min hr one_pos]
  · rw [Complex.ofReal_re]
    dsimp only [δ]; linarith [lt_min hr one_pos]

/-- Explicit Muntz exponent sequence `n ↦ (n + 1)^2 - 1/2` (`λ_0 = 1/2`). -/
def halfShiftSqSeq (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 - 1 / 2

/-- Evaluation lemma for `halfShiftSqSeq`. -/
@[simp, grind =]
theorem halfShiftSqSeq_apply (n : ℕ) : halfShiftSqSeq n = ((n : ℝ) + 1) ^ 2 - 1 / 2 := by rfl

/-- `halfShiftSqSeq` satisfies `IsMuntzExpCondition` with `halfShiftSqSeq 0 = 1 / 2`. -/
theorem isMuntzExpCondition_halfShiftSq :
    MeasureTheory.IsMuntzExpCondition halfShiftSqSeq := by
  refine ⟨fun n ↦ ?_, ⟨1, zero_lt_one, fun n ↦ ?_⟩, ?_⟩
  · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    rw [halfShiftSqSeq_apply]; linarith
  · rw [halfShiftSqSeq_apply, halfShiftSqSeq_apply, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have hp : Summable (fun n : ℕ ↦ ((sqExponentSeq n : ℝ))⁻¹) :=
      isNatLKCondition_sqExponentSeq.summable_inv
    refine (hp.mul_left (2 : ℝ)).of_nonneg_of_le (fun n ↦ inv_nonneg.mpr ?_) (fun n ↦ ?_)
    · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      rw [halfShiftSqSeq_apply]; linarith
    · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hhalf : ((n : ℝ) + 1) ^ 2 / 2 ≤ ((n : ℝ) + 1) ^ 2 - 1 / 2 := by linarith
      have hle := inv_anti₀ (by positivity) hhalf
      have hrw : 2 * ((sqExponentSeq n : ℝ))⁻¹ = (((n : ℝ) + 1) ^ 2 / 2)⁻¹ := by
        rw [sqExponentSeq_apply, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [halfShiftSqSeq_apply, hrw]
      exact hle

/-- The basis element `z ↦ z ^ (halfShiftSqSeq 0 : ℂ) = z ^ (1/2 : ℂ)` is not complex
differentiable at `0`. -/
theorem not_differentiableAt_zero_half_cpow :
    ¬ DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (halfShiftSqSeq 0 : ℂ)) 0 := by
  intro hdiff
  have hlam0 : halfShiftSqSeq 0 = 1 / 2 := by norm_num [halfShiftSqSeq_apply]
  have hbig := hdiff.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  have hC0 : (0 : ℂ) ^ (halfShiftSqSeq 0 : ℂ) = 0 :=
    Complex.zero_cpow (by rw [hlam0]; norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  let t : ℝ := min (δ / 2) ((2 * (max C 0 + 1))⁻¹ ^ 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
  have ht_lt : dist (t : ℂ) (0 : ℂ) < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_bd := hball ht_lt
  rw [hC0, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.ofReal_re, hlam0] at ht_bd
  have hsqrt : t ^ (1 / 2 : ℝ) = √t := Real.sqrt_eq_rpow t |>.symm
  rw [hsqrt] at ht_bd
  have hC_le : C * t ≤ (max C 0 + 1) * t :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (by linarith)) ht_pos.le
  have h1 : √t ≤ (max C 0 + 1) * t := ht_bd.trans hC_le
  have hM_pos : 0 < max C 0 + 1 := by positivity
  have ht_le_sq : t ≤ ((2 * (max C 0 + 1))⁻¹) ^ 2 := min_le_right _ _
  have hsqrt_le : √t ≤ (2 * (max C 0 + 1))⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * (max C 0 + 1))⁻¹)]
    exact Real.sqrt_le_sqrt ht_le_sq
  have hmul_pos : 0 < √t := Real.sqrt_pos.mpr ht_pos
  have h2 : √t * ((max C 0 + 1) * √t) = (max C 0 + 1) * t := by
    rw [mul_left_comm, Real.mul_self_sqrt ht_pos.le]
  rw [← h2] at h1
  have hdiv : 1 ≤ (max C 0 + 1) * √t := by
    nlinarith [mul_pos hmul_pos hM_pos]
  have hhalf : (max C 0 + 1) * √t ≤ 1 / 2 := by
    calc (max C 0 + 1) * √t ≤ (max C 0 + 1) * (2 * (max C 0 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
      _ = 1 / 2 := by field_simp
  linarith

/-- Consequently, `z ↦ z ^ (halfShiftSqSeq 0 : ℂ)` fails to be analytic at `0 ∈ paperSlitDisk`. -/
theorem not_analyticAt_zero_half_cpow :
    ¬ AnalyticAt ℂ (fun z : ℂ ↦ z ^ (halfShiftSqSeq 0 : ℂ)) 0 :=
  fun h ↦ not_differentiableAt_zero_half_cpow h.differentiableAt

end SlitDiskErrata

end Papers.arxiv_2505_24761
