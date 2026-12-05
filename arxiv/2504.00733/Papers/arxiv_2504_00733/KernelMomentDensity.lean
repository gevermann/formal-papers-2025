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

public import Papers.arxiv_2504_00733.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Density Extension of Kernel Moment Bounds (Lemma 3.2)

Formalization of Lemma 3.2 (, lines 449–490) of Xavier
Bardina and Salim Boukfal, *Weak convergence of stochastic integrals* (`arXiv:2504.00733`):
extending uniform $L^m(P)$ moment estimates for stochastic integral approximations from dense
subspaces and simple functions to sequences $\{g_n\}_{n \in \mathbb{N}} \subset L^{2q}([0, T])$.

## Main declarations

* `Papers.arxiv_2504_00733.integral_kernel_moment_le_of_dense`:
  Extension of uniform $L^m(P)$ moment estimates from a dense subset $D \subset L^{2q}([0, T])$.
* `Papers.arxiv_2504_00733.integral_kernel_moment_le_of_simpleFunc`:
  Extension of uniform $L^m(P)$ moment estimates from simple functions to $L^{2q}([0, T])$.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3.2, Lemma 3.2 (, lines 449–490):
    `integral_kernel_moment_le_of_dense`, `integral_kernel_moment_le_of_simpleFunc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

section DensityExtension

variable {d : ℕ}

private lemma abs_pow_sub_pow_le {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * (max |a| |b|) ^ (m - 1) * |a - b| := by
  rw [← geom_sum₂_mul a b m, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  let M : ℝ := max |a| |b|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  calc |∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)|
      ≤ ∑ i ∈ Finset.range m, |a ^ i * b ^ (m - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, M ^ (m - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        rw [abs_mul, abs_pow, abs_pow]
        calc |a| ^ i * |b| ^ (m - 1 - i)
            ≤ M ^ i * M ^ (m - 1 - i) := mul_le_mul
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) i)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
              (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM_nn _)
          _ = M ^ (i + (m - 1 - i)) := (pow_add M i (m - 1 - i)).symm
          _ = M ^ (m - 1) := by congr 1; omega
    _ = (m : ℝ) * M ^ (m - 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma integrableOn_mul_kernel {Ω : Type*} [MeasurableSpace Ω]
    {T : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (boxMeasure T))
    {θ : (Fin d → ℝ) → Ω → ℝ} (hθ_meas : Measurable (Function.uncurry θ))
    {B : ℝ} (hB : ∀ u ∈ paramBox T, ∀ ω : Ω, |θ u ω| ≤ B) (ω : Ω) :
    IntegrableOn (fun u ↦ f u * θ u ω) (paramBox T) volume ∧
      |∫ u in paramBox T, f u * θ u ω| ≤ B * ∫ u in paramBox T, |f u| := by
  have hθω_meas : Measurable (fun u ↦ θ u ω) :=
    hθ_meas.comp (measurable_id.prodMk measurable_const)
  have hB' : ∀ᵐ u ∂boxMeasure T, ‖θ u ω‖ ≤ B := by
    rw [boxMeasure_def, ae_restrict_iff' (measurableSet_paramBox T)]
    exact Filter.Eventually.of_forall fun u hu ↦ by rw [Real.norm_eq_abs]; exact hB u hu ω
  have hint : IntegrableOn (fun u ↦ f u * θ u ω) (paramBox T) volume := by
    change Integrable (fun u ↦ f u * θ u ω) (boxMeasure T)
    simpa [mul_comm] using hf.bdd_mul hθω_meas.aestronglyMeasurable hB'
  refine ⟨hint, ?_⟩
  calc |∫ u in paramBox T, f u * θ u ω|
      ≤ ∫ u in paramBox T, |f u * θ u ω| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ f u * θ u ω)
    _ ≤ ∫ u in paramBox T, B * |f u| :=
        setIntegral_mono_on hint.norm (hf.norm.const_mul B) (measurableSet_paramBox T) fun u hu ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB u hu ω) (abs_nonneg _)
    _ = B * ∫ u in paramBox T, |f u| := integral_const_mul B _

private lemma stronglyMeasurable_integral_mul_kernel {Ω : Type*} [MeasurableSpace Ω]
    {T : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (boxMeasure T))
    {θ : (Fin d → ℝ) → Ω → ℝ} (hθ_meas : Measurable (Function.uncurry θ)) :
    StronglyMeasurable (fun ω ↦ ∫ u in paramBox T, f u * θ u ω) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hsm_prod : StronglyMeasurable (fun p : Ω × (Fin d → ℝ) ↦ f₀ p.2 * θ p.2 p.1) :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
      (hθ_meas.comp MeasurableEquiv.prodComm.measurable).stronglyMeasurable
  have heq : (fun ω ↦ ∫ u in paramBox T, f u * θ u ω) =
      fun ω ↦ ∫ u, f₀ u * θ u ω ∂(boxMeasure T) := by
    ext ω
    change ∫ u, f u * θ u ω ∂(boxMeasure T) = ∫ u, f₀ u * θ u ω ∂(boxMeasure T)
    refine integral_congr_ae ?_
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with u hu
    rw [hu]
  rw [heq]
  exact StronglyMeasurable.integral_prod_right' (hf := hsm_prod)

private lemma eLpNorm_ofReal_mul_q_eq_integral {T : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal (2 * q)) (boxMeasure T)) :
    (eLpNorm f (ENNReal.ofReal (2 * q)) (boxMeasure T)).toReal ^ (2 * q) =
      ∫ u in paramBox T, |f u| ^ (2 * q) := by
  have h2q_pos : 0 < 2 * q := by linarith
  have hp0 : ENNReal.ofReal (2 * q) ≠ 0 := (ENNReal.ofReal_pos.mpr h2q_pos).ne'
  have hptop : ENNReal.ofReal (2 * q) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (2 * q)).toReal = 2 * q := ENNReal.toReal_ofReal h2q_pos.le
  have hint : Integrable (fun u ↦ |f u| ^ (2 * q)) (boxMeasure T) := by
    have h := hf.integrable_norm_rpow hp0 hptop
    rw [hp_toReal] at h
    simpa [Real.norm_eq_abs] using h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable,
    ← boxMeasure_def,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hint.aestronglyMeasurable]
  simp only [hp_toReal]
  rw [← ENNReal.toReal_rpow,
    ← Real.rpow_mul (ENNReal.toReal_nonneg : 0 ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 * q) ∂boxMeasure T).toReal)
      (1 / (2 * q)) (2 * q), one_div_mul_cancel h2q_pos.ne', Real.rpow_one]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2q_pos.le]

/-- **Lemma 3.2** of `arXiv:2504.00733`, dense
subspace version: if the uniform $L^m(P)$ moment bound holds on a dense subset $D$ of
$L^{2q}([0, T])$, then it holds for any sequence $\{g_n\}_{n \in \mathbb{N}} \subset L^{2q}([0, T])$
with the same constant $C$. -/
theorem integral_kernel_moment_le_of_dense {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Fin d → ℝ} {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    {C : ℝ}
    {θ : ℕ → (Fin d → ℝ) → Ω → ℝ}
    (hθ_meas : ∀ n : ℕ, Measurable (Function.uncurry (θ n)))
    (hθ_bdd : ∀ n : ℕ, ∃ B : ℝ, ∀ u ∈ paramBox T, ∀ ω : Ω, |θ n u ω| ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = ENNReal.ofReal (2 * q))
    {D : Set (Lp ℝ p (boxMeasure T))} (hD : Dense D)
    (hbound_D : ∀ n : ℕ, ∀ φ ∈ D,
      ∫ ω, (∫ u in paramBox T, φ u * θ n u ω) ^ m ∂P ≤
        C * (∫ u in paramBox T, |φ u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)))
    {gn : ℕ → (Fin d → ℝ) → ℝ}
    (hgn : ∀ n : ℕ, MemLp (gn n) (ENNReal.ofReal (2 * q)) (boxMeasure T)) :
    ∀ n : ℕ,
      ∫ ω, |∫ u in paramBox T, gn n u * θ n u ω| ^ m ∂P ≤
        C * (∫ u in paramBox T, |gn n u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)) := by
  intro n
  have h2q_pos : 0 < 2 * q := by linarith
  have hp_ge_one : 1 ≤ p := Fact.out
  have hp_toReal : p.toReal = 2 * q := by rw [hp, ENNReal.toReal_ofReal h2q_pos.le]
  have hgn_p : MemLp (gn n) p (boxMeasure T) := hp ▸ hgn n
  obtain ⟨B₀, hB₀⟩ := hθ_bdd n
  let B : ℝ := max B₀ 1
  have hB : ∀ u ∈ paramBox T, ∀ ω : Ω, |θ n u ω| ≤ B := fun u hu ω ↦
    (hB₀ u hu ω).trans (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let gLp : Lp ℝ p (boxMeasure T) := hgn_p.toLp (gn n)
  obtain ⟨φ, hφD, hφ_lim⟩ := mem_closure_iff_seq_limit.mp (hD gLp)
  have hφ_edist : Tendsto (fun k : ℕ ↦ eLpNorm (⇑(φ k) - gn n) p (boxMeasure T)) atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun k : ℕ ↦ edist (φ k) gLp) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ by
        have hmin_ne : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ENNReal.toReal (min ε 1))
          (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hmin_ne)
        refine ⟨N, fun k hk ↦ ?_⟩
        have hlt := hN k hk
        rw [dist_edist] at hlt
        have heq := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
          hmin_ne)).mpr hlt
        rw [ENNReal.ofReal_toReal hmin_ne, ENNReal.ofReal_toReal (edist_ne_top _ _)] at heq
        exact le_trans heq.le (min_le_left _ _)
    refine hdist0.congr fun k ↦ ?_
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hgn_p.coeFn_toLp] with u hu
    change (φ k : (Fin d → ℝ) → ℝ) u - (gLp : (Fin d → ℝ) → ℝ) u =
      (φ k : (Fin d → ℝ) → ℝ) u - gn n u
    rw [hu]
  have hL1_lim : Tendsto (fun k : ℕ ↦ ∫ u in paramBox T, |φ k u - gn n u|) atTop (𝓝 0) := by
    let V : ℝ≥0∞ := boxMeasure T Set.univ ^ (1 - 1 / p.toReal)
    have hV_ne_top : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
      rw [hp_toReal]; have : 1 / (2 * q) ≤ 1 := by rw [div_le_one h2q_pos]; linarith
      linarith) (measure_ne_top _ _)
    have hbound_k : ∀ k : ℕ, ENNReal.ofReal (∫ u in paramBox T, |φ k u - gn n u|) ≤
        eLpNorm (⇑(φ k) - gn n) p (boxMeasure T) * V := by
      intro k
      have hf_diff : MemLp (⇑(φ k) - gn n) p (boxMeasure T) := (Lp.memLp (φ k)).sub hgn_p
      have hint1 : Integrable (fun u ↦ |φ k u - gn n u|) (boxMeasure T) :=
        (memLp_one_iff_integrable.mp (hf_diff.mono_exponent hp_ge_one)).norm
      have heLp1 : (∫⁻ u, ENNReal.ofReal |φ k u - gn n u| ∂boxMeasure T) =
          eLpNorm (⇑(φ k) - gn n) 1 (boxMeasure T) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf_diff.aestronglyMeasurable]
        exact lintegral_congr fun u ↦ by simp [Real.eNorm_eq_ofReal_abs]
      rw [← boxMeasure_def,
        ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun _ ↦ abs_nonneg _), heLp1]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge_one hf_diff.aestronglyMeasurable
      simpa only [ENNReal.toReal_one, one_div_one] using hle
    have h0_mul : Tendsto (fun k : ℕ ↦ eLpNorm (⇑(φ k) - gn n) p (boxMeasure T) * V)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hφ_edist (Or.inr hV_ne_top)
    have hofReal_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (∫ u in paramBox T, |φ k u - gn n u|))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_mul
        (fun _ ↦ bot_le) hbound_k
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hofReal_lim
    refine hcomp.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)
  have hrhs_lim :
      Tendsto (fun k : ℕ ↦ C * (∫ u in paramBox T, |φ k u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)))
        atTop (𝓝 (C * (∫ u in paramBox T, |gn n u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)))) := by
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖φ k‖) atTop (𝓝 ‖gLp‖) :=
      (continuous_norm.tendsto gLp).comp hφ_lim
    have hnorm_eq : ∀ f : Lp ℝ p (boxMeasure T),
        ‖f‖ ^ (2 * q) = ∫ u in paramBox T, |f u| ^ (2 * q) := fun f ↦ by
      have he : eLpNorm (⇑f) p (boxMeasure T) =
          eLpNorm (⇑f) (ENNReal.ofReal (2 * q)) (boxMeasure T) := by
        simp only [hp]
      rw [Lp.norm_def, he, eLpNorm_ofReal_mul_q_eq_integral hq (hp ▸ Lp.memLp f)]
    have hgLp_int :
        ∫ u in paramBox T, |gLp u| ^ (2 * q) = ∫ u in paramBox T, |gn n u| ^ (2 * q) := by
      change ∫ u, |gLp u| ^ (2 * q) ∂(boxMeasure T) = ∫ u, |gn n u| ^ (2 * q) ∂(boxMeasure T)
      refine integral_congr_ae ?_
      filter_upwards [hgn_p.coeFn_toLp] with u hu
      dsimp only [gLp]
      rw [hu]
    have hint_lim : Tendsto (fun k : ℕ ↦ ∫ u in paramBox T, |φ k u| ^ (2 * q))
        atTop (𝓝 (∫ u in paramBox T, |gn n u| ^ (2 * q))) := by
      rw [← hgLp_int, ← hnorm_eq gLp]
      simpa [hnorm_eq] using hnorm_lim.rpow_const (Or.inr h2q_pos.le)
    exact tendsto_const_nhds.mul (hint_lim.rpow_const (Or.inr (by positivity)))
  let I (f : (Fin d → ℝ) → ℝ) (ω : Ω) : ℝ := ∫ u in paramBox T, f u * θ n u ω
  have hgn_L1 : Integrable (gn n) (boxMeasure T) :=
    memLp_one_iff_integrable.mp (hgn_p.mono_exponent hp_ge_one)
  have hI_gn_bdd : ∀ ω : Ω, |I (gn n) ω| ≤ B * ∫ u in paramBox T, |gn n u| := fun ω ↦
    (integrableOn_mul_kernel hgn_L1 (hθ_meas n) hB ω).2
  have hI_gn_int : Integrable (fun ω ↦ (I (gn n) ω) ^ m) P :=
    Integrable.of_bound
      ((stronglyMeasurable_integral_mul_kernel hgn_L1 (hθ_meas n)).pow m).aestronglyMeasurable
      ((B * ∫ u in paramBox T, |gn n u|) ^ m) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hI_gn_bdd ω) m)
  have hlhs_lim : Tendsto (fun k : ℕ ↦ ∫ ω, (I (⇑(φ k)) ω) ^ m ∂P)
      atTop (𝓝 (∫ ω, (I (gn n) ω) ^ m ∂P)) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1_lim 1 zero_lt_one
    let sup_init : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ ∫ u in paramBox T, |φ k u|)
    let M' : ℝ := max (max ((∫ u in paramBox T, |gn n u|) + 1) sup_init)
      (∫ u in paramBox T, |gn n u|)
    have hM' : ∀ k : ℕ, ∫ u in paramBox T, |φ k u| ≤ M' := fun k ↦ by
      refine le_trans ?_ (le_max_left _ _)
      by_cases hk : k < N + 1
      · exact le_trans (Finset.le_sup' (s := Finset.range (N + 1))
          (f := fun k ↦ ∫ u in paramBox T, |φ k u|) (Finset.mem_range.mpr hk)) (le_max_right _ _)
      · have hdist := hN k (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
        have htri : ∫ u in paramBox T, |φ k u| ≤
            (∫ u in paramBox T, |φ k u - gn n u|) + ∫ u in paramBox T, |gn n u| := by
          have hint_φk : Integrable (fun u ↦ |φ k u|) (boxMeasure T) :=
            (memLp_one_iff_integrable.mp ((Lp.memLp (φ k)).mono_exponent hp_ge_one)).norm
          have hint_sub : Integrable (fun u ↦ |φ k u - gn n u|) (boxMeasure T) :=
            (memLp_one_iff_integrable.mp
              (((Lp.memLp (φ k)).sub hgn_p).mono_exponent hp_ge_one)).norm
          have hgn_abs : Integrable (fun u ↦ |gn n u|) (boxMeasure T) := by
            simpa [Real.norm_eq_abs] using hgn_L1.norm
          change ∫ u, |φ k u| ∂(boxMeasure T) ≤
            (∫ u, |φ k u - gn n u| ∂(boxMeasure T)) + ∫ u, |gn n u| ∂(boxMeasure T)
          rw [← integral_add hint_sub hgn_abs]
          exact integral_mono_ae hint_φk (hint_sub.add hgn_abs)
            (.of_forall fun u ↦ by
              simpa [sub_add_cancel] using abs_add_le (φ k u - gn n u) (gn n u))
        linarith [le_max_left ((∫ u in paramBox T, |gn n u|) + 1) sup_init]
    have hM'_nn : 0 ≤ M' := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) (le_max_right _ _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hL1_lim.const_mul ((m : ℝ) * (B * M') ^ (m - 1) * B))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hφk_L1 : Integrable (⇑(φ k)) (boxMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp (φ k)).mono_exponent hp_ge_one)
    have hI_φk_int : Integrable (fun ω ↦ (I (⇑(φ k)) ω) ^ m) P :=
      Integrable.of_bound
        ((stronglyMeasurable_integral_mul_kernel hφk_L1 (hθ_meas n)).pow m).aestronglyMeasurable
        ((B * ∫ u in paramBox T, |φ k u|) ^ m) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (integrableOn_mul_kernel hφk_L1 (hθ_meas n) hB ω).2 m)
    rw [← integral_sub hI_φk_int hI_gn_int]
    calc ‖∫ ω, ((I (⇑(φ k)) ω) ^ m - (I (gn n) ω) ^ m) ∂P‖
        ≤ ∫ ω, ‖(I (⇑(φ k)) ω) ^ m - (I (gn n) ω) ^ m‖ ∂P :=
          norm_integral_le_integral_norm (fun ω ↦ (I (⇑(φ k)) ω) ^ m - (I (gn n) ω) ^ m)
      _ ≤ ∫ _ω, (((m : ℝ) * (B * M') ^ (m - 1) * B) * ∫ u in paramBox T, |φ k u - gn n u|) ∂P := by
          refine integral_mono (hI_φk_int.sub hI_gn_int).norm (integrable_const _) fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          have hsub_eq : I (⇑(φ k)) ω - I (gn n) ω = I (⇑(φ k) - gn n) ω := by
            dsimp only [I]
            rw [← integral_sub (integrableOn_mul_kernel hφk_L1 (hθ_meas n) hB ω).1
              (integrableOn_mul_kernel hgn_L1 (hθ_meas n) hB ω).1]
            exact setIntegral_congr_fun (measurableSet_paramBox T) fun u _ ↦ by
              simp [Pi.sub_apply, sub_mul]
          have hdiff_le :
              |I (⇑(φ k)) ω - I (gn n) ω| ≤ B * ∫ u in paramBox T, |φ k u - gn n u| := by
            rw [hsub_eq]; exact (integrableOn_mul_kernel (hφk_L1.sub hgn_L1) (hθ_meas n) hB ω).2
          have hmax_le : max |I (⇑(φ k)) ω| |I (gn n) ω| ≤ B * M' :=
            max_le ((integrableOn_mul_kernel hφk_L1 (hθ_meas n) hB ω).2.trans
                (mul_le_mul_of_nonneg_left (hM' k) hB_pos.le))
              ((hI_gn_bdd ω).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB_pos.le))
          calc |(I (⇑(φ k)) ω) ^ m - (I (gn n) ω) ^ m|
              ≤ (m : ℝ) * (max |I (⇑(φ k)) ω| |I (gn n) ω|) ^ (m - 1) *
                  |I (⇑(φ k)) ω - I (gn n) ω| := abs_pow_sub_pow_le (by omega)
            _ ≤ (m : ℝ) * (B * M') ^ (m - 1) * (B * ∫ u in paramBox T, |φ k u - gn n u|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax_le _)
                  (Nat.cast_nonneg m)) hdiff_le (abs_nonneg _) (by positivity)
            _ = ((m : ℝ) * (B * M') ^ (m - 1) * B) * ∫ u in paramBox T, |φ k u - gn n u| := by ring
      _ = ((m : ℝ) * (B * M') ^ (m - 1) * B) * ∫ u in paramBox T, |φ k u - gn n u| := by
          rw [integral_const, probReal_univ, one_smul]
  simp_rw [hm.pow_abs]
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.Eventually.of_forall fun k ↦ hbound_D n (φ k) (hφD k))

/-- **Lemma 3.2** of `arXiv:2504.00733`: if the
uniform $L^m(P)$ moment bound holds for all simple functions $g : \mathrm{SimpleFunc}\,
(\mathrm{Fin}\, d \to \mathbb{R})\, \mathbb{R}$, then it holds for any sequence
$\{g_n\}_{n \in \mathbb{N}} \subset L^{2q}([0, T])$ with the same constant $C$. -/
theorem integral_kernel_moment_le_of_simpleFunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Fin d → ℝ} {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    {C : ℝ}
    {θ : ℕ → (Fin d → ℝ) → Ω → ℝ}
    (hθ_meas : ∀ n : ℕ, Measurable (Function.uncurry (θ n)))
    (hθ_bdd : ∀ n : ℕ, ∃ B : ℝ, ∀ u ∈ paramBox T, ∀ ω : Ω, |θ n u ω| ≤ B)
    (hbound_sf : ∀ n : ℕ, ∀ g : SimpleFunc (Fin d → ℝ) ℝ,
      ∫ ω, (∫ u in paramBox T, g u * θ n u ω) ^ m ∂P ≤
        C * (∫ u in paramBox T, |g u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)))
    {gn : ℕ → (Fin d → ℝ) → ℝ}
    (hgn : ∀ n : ℕ, MemLp (gn n) (ENNReal.ofReal (2 * q)) (boxMeasure T)) :
    ∀ n : ℕ,
      ∫ ω, |∫ u in paramBox T, gn n u * θ n u ω| ^ m ∂P ≤
        C * (∫ u in paramBox T, |gn n u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)) := by
  let p : ℝ≥0∞ := ENNReal.ofReal (2 * q)
  have : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  refine integral_kernel_moment_le_of_dense hq hm hm2 hθ_meas hθ_bdd rfl
    (Lp.simpleFunc.denseRange (p := p) ENNReal.ofReal_ne_top) (fun n φ hφ ↦ ?_) hgn
  obtain ⟨ψ, rfl⟩ := hφ
  let g : SimpleFunc (Fin d → ℝ) ℝ := Lp.simpleFunc.toSimpleFunc ψ
  have hae : ⇑(ψ : Lp ℝ p (boxMeasure T)) =ᵐ[boxMeasure T] ⇑g :=
    (Lp.simpleFunc.toSimpleFunc_eq_toFun ψ).symm
  have hae' : ∀ᵐ u ∂(volume.restrict (paramBox T)),
      (ψ : Lp ℝ p (boxMeasure T)) u = g u := by
    rw [← boxMeasure_def]; exact hae
  rw [ae_restrict_iff' (measurableSet_paramBox T)] at hae'
  have h1 : (fun ω ↦ (∫ u in paramBox T, (ψ : Lp ℝ p (boxMeasure T)) u * θ n u ω) ^ m) =
      fun ω ↦ (∫ u in paramBox T, g u * θ n u ω) ^ m := by
    ext ω; congr 1
    refine setIntegral_congr_ae (measurableSet_paramBox T) ?_
    filter_upwards [hae'] with u hu hu_mem; rw [hu hu_mem]
  have h2 : ∫ u in paramBox T, |(ψ : Lp ℝ p (boxMeasure T)) u| ^ (2 * q) =
      ∫ u in paramBox T, |g u| ^ (2 * q) := by
    refine setIntegral_congr_ae (measurableSet_paramBox T) ?_
    filter_upwards [hae'] with u hu hu_mem; rw [hu hu_mem]
  rw [h1, h2]
  exact hbound_sf n g

end DensityExtension

end Papers.arxiv_2504_00733
