module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20519.Defs
public import Papers.arxiv_2511_20519.HighDimCLT

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth-Rate Remark and Missing-Epsilon Erratum Witness

Formalizes the polynomial growth-rate remark (`k_n = d_n / 2 + γ d_n^β + τ_n`, `β ∈ (0, 1)`) from
Section 1 of `arXiv:2511.20519` and the exactness counterexample for the missing `ε^{4/(k-1)}`
factor in `main.tex:597`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.remark_eventually_isAdmissible`,
  `Papers.arxiv_2511_20519.remark_asymp`,
  `Papers.arxiv_2511_20519.remark_clt_subcritical_beta`,
  `Papers.arxiv_2511_20519.remark_clt_critical_beta_lt`,
 * `Papers.arxiv_2511_20519.remark_clt_critical_beta_gt`,
  `Papers.arxiv_2511_20519.remark_clt_supercritical_beta`:
  growth-rate remark (`main.tex:189-200`).
* `Papers.arxiv_2511_20519.erratum_line597_missing_epsilon_factor`: counterexample at
  `d = 5, k = 4, ε = 2` for the missing `ε^{4/(k-1)}` factor in `main.tex:597`.

## Source correspondence

* `main.tex`: Section 1 (Remark, `L189–200`) and Section 4.1
  (`L597`).

## Formalization Notes

* `main.tex:597` (and `L600`) omits `ε^{4/(k_n - 1)}` from `(x_n (p_n + q_n)/p_n)^2`, refuted at
  `d = 5, k = 4, ε = 2` by `Papers.arxiv_2511_20519.erratum_line597_missing_epsilon_factor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Private `EReal` and elementary sequence helpers -/

private lemma coe_lt_liminf_of_eventually_lt'' {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ᶠ n in Filter.atTop, b < u n) :
    (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop := by
  have hle : (b : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (f := Filter.atTop) (by isBoundedDefault)
      (hu.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hab) hle

private lemma limsup_lt_coe_of_eventually_lt'' {u : ℕ → ℝ} {a b : ℝ} (hba : b < a)
    (hu : ∀ᶠ n in Filter.atTop, u n < b) :
    Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop < (a : EReal) := by
  have hle : Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop ≤ (b : EReal) :=
    Filter.limsup_le_of_le (f := Filter.atTop) (by isBoundedDefault)
      (hu.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hba)

private lemma tendsto_rpow_zero_nhds_one'' {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ c ^ f n) Filter.atTop (𝓝 1) := by
  simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow hf (Or.inl hc.ne')

private lemma tendsto_bounded_div_rpow {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun n ↦ τ n / (d n : ℝ) ^ p) Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hτ
  have hbd : Filter.Tendsto (fun n ↦ max C 0 / (d n : ℝ) ^ p) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop.comp hd))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbd (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hd.eventually_ge_atTop 1] with n hn
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hd_pos p)]
  exact div_le_div_of_nonneg_right ((hC n).trans (le_max_left _ _)) (Real.rpow_nonneg hd_pos.le p)

/-! ### Growth-Rate Remark (`main.tex:189-200`) -/

/-- Remark (`main.tex:189-190`): if `γ > 0`, `β ∈ (0, 1)`, `τ` is bounded, `d_n → ∞`, and
`k_n = d_n / 2 + γ d_n^β + τ_n`, then `(d_n, k_n)` is eventually admissible and
`k_n / d_n → 1/2`. -/
theorem remark_eventually_isAdmissible {γ β : ℝ} (hγ : 0 < γ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ β + τ n) :
    (∀ᶠ n in Filter.atTop, IsAdmissible (d n) (k n)) ∧
      Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)) := by
  have hd_real : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hβ_sub : Filter.Tendsto (fun n ↦ (d n : ℝ) ^ (β - 1)) Filter.atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ.2)).comp hd_real).congr
      (fun n ↦ by dsimp only [Function.comp_def]; rw [neg_sub])
  have hτ_div : Filter.Tendsto (fun n ↦ τ n / (d n : ℝ)) Filter.atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_bounded_div_rpow hτ hd one_pos
  have hk_div : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)) := by
    have hsum : Filter.Tendsto (fun n ↦ 1 / 2 + γ * (d n : ℝ) ^ (β - 1) + τ n / (d n : ℝ))
        Filter.atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hβ_sub.const_mul γ)).add hτ_div
    refine hsum.congr' ?_
    filter_upwards [hd.eventually_ge_atTop 1] with n hn
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by positivity
    have hpow : (d n : ℝ) ^ β / (d n : ℝ) = (d n : ℝ) ^ (β - 1) := by
      nth_rw 2 [← Real.rpow_one (d n : ℝ)]
      rw [← Real.rpow_sub hd_pos]
    have hd2 : (d n : ℝ) / 2 / (d n : ℝ) = 1 / 2 := by field_simp [hd_pos.ne']
    rw [hk n, add_div, add_div, hd2, mul_div_assoc, hpow]
  refine ⟨?_, hk_div⟩
  obtain ⟨C, hC⟩ := hτ
  have hgt_r : ∀ᶠ n in Filter.atTop, 2 * C + 3 ≤ 2 * γ * (d n : ℝ) ^ β :=
    (((tendsto_rpow_atTop hβ.1).comp hd_real).const_mul_atTop
      (by positivity : 0 < 2 * γ)).eventually_ge_atTop (2 * C + 3)
  filter_upwards [hd.eventually_ge_atTop 4,
    hk_div.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hgt_r] with n hd4 hk1 hrg
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by positivity
  have hk_lt : k n < d n := Nat.cast_lt.mp ((div_lt_one hd_pos).mp hk1)
  have h2k_real : (d n : ℝ) + 1 < 2 * (k n : ℝ) := by linarith [hk n, (abs_le.mp (hC n)).1]
  exact (isAdmissible_iff_lt (d n) (k n)).mpr ⟨hk_lt, Nat.cast_lt.mp (by exact_mod_cast h2k_real)⟩

/-- Remark (`main.tex:192`): under `k_n = d_n / 2 + γ d_n^β + τ_n` with `γ > 0`, `β ∈ (0, 1)`,
and bounded `τ`, `d_n^{-1} r_n^{d_n / k_n} / (4 γ^2 d_n^{2β - 1}) → 1`. -/
theorem remark_asymp {γ β : ℝ} (hγ : 0 < γ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ β + τ n) :
    Filter.Tendsto (fun n ↦
      ((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ))) /
        (4 * γ ^ 2 * (d n : ℝ) ^ (2 * β - 1))) Filter.atTop (𝓝 1) := by
  obtain ⟨hadm_ev, hk_div⟩ := remark_eventually_isAdmissible hγ hβ hτ hd hk
  have hd_real : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have he_lim := tendsto_d_div_k_two hk_div
  have hτ_rpow : Filter.Tendsto (fun n ↦ (2 * τ n - 1) / (2 * γ * (d n : ℝ) ^ β))
      Filter.atTop (𝓝 0) := by
    have h2 : Filter.Tendsto (fun n ↦ 1 / (2 * γ * (d n : ℝ) ^ β)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_rpow_atTop hβ.1).comp hd_real).const_mul_atTop (by positivity))
    have hcomb := ((tendsto_bounded_div_rpow hτ hd hβ.1).const_mul (1 / γ)).sub h2
    rw [mul_zero, sub_zero] at hcomb
    exact hcomb.congr (fun n ↦ by ring)
  have hbase_lim : Filter.Tendsto
      (fun n ↦ (1 + (2 * τ n - 1) / (2 * γ * (d n : ℝ) ^ β)) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hτ_rpow
    rw [add_zero] at h1
    simpa [Real.one_rpow] using h1.rpow he_lim (Or.inl one_ne_zero)
  have h2g_lim := tendsto_rpow_zero_nhds_one'' (by positivity : 0 < 2 * γ)
    (by simpa using he_lim.sub_const (2 : ℝ))
  have hlog_div : Filter.Tendsto (fun n ↦ Real.log (d n : ℝ) / (d n : ℝ) ^ (1 - β))
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hβ.2)).tendsto_div_nhds_zero.comp hd_real
  have hcoeff_lim : Filter.Tendsto
      (fun n ↦ (-2 * γ - 2 * (τ n / (d n : ℝ) ^ β)) / ((k n : ℝ) / (d n : ℝ)))
      Filter.atTop (𝓝 (-4 * γ)) := by
    have hnum := (tendsto_const_nhds (x := -2 * γ)).sub
      ((tendsto_bounded_div_rpow hτ hd hβ.1).const_mul 2)
    rw [mul_zero, sub_zero] at hnum
    convert hnum.div hk_div (by norm_num : (1 / 2 : ℝ) ≠ 0) using 2; ring
  have hexp_arg : Filter.Tendsto
      (fun n ↦ β * (((d n : ℝ) / (k n : ℝ) - 2) * Real.log (d n : ℝ))) Filter.atTop (𝓝 0) := by
    have h0 := (hcoeff_lim.mul hlog_div).const_mul β
    rw [mul_zero, mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hadm_ev] with n hn
    have hd_pos := hn.d_pos_real; have hk_pos := hn.k_pos_real
    have hdp_pos : (0 : ℝ) < (d n : ℝ) ^ β := Real.rpow_pos_of_pos hd_pos β
    have hdp1_pos : (0 : ℝ) < (d n : ℝ) ^ (1 - β) := Real.rpow_pos_of_pos hd_pos (1 - β)
    have hmul_pow : (d n : ℝ) ^ β * (d n : ℝ) ^ (1 - β) = (d n : ℝ) := by
      rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
    have hdk2 : (d n : ℝ) / (k n : ℝ) - 2 = (-2 * γ * (d n : ℝ) ^ β - 2 * τ n) / (k n : ℝ) := by
      have hkn := hk n; field_simp [hk_pos.ne']; linarith
    rw [hdk2]; congr 1
    calc (-2 * γ - 2 * (τ n / (d n : ℝ) ^ β)) / ((k n : ℝ) / (d n : ℝ)) *
          (Real.log (d n : ℝ) / (d n : ℝ) ^ (1 - β))
        = ((-2 * γ * (d n : ℝ) ^ β - 2 * τ n) * (d n : ℝ) /
            ((k n : ℝ) * ((d n : ℝ) ^ β * (d n : ℝ) ^ (1 - β)))) * Real.log (d n : ℝ) := by
          field_simp [hdp_pos.ne', hdp1_pos.ne', hd_pos.ne', hk_pos.ne']
      _ = ((-2 * γ * (d n : ℝ) ^ β - 2 * τ n) / (k n : ℝ)) * Real.log (d n : ℝ) := by
          rw [hmul_pow]; field_simp [hd_pos.ne', hk_pos.ne']
  have hd_rpow_lim : Filter.Tendsto
      (fun n ↦ (d n : ℝ) ^ (β * ((d n : ℝ) / (k n : ℝ) - 2))) Filter.atTop (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at h1
    refine h1.congr' (hadm_ev.mono fun n hn ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.rpow_def_of_pos hn.d_pos_real]
    exact congrArg Real.exp (by ring)
  have hprod := (hbase_lim.mul h2g_lim).mul hd_rpow_lim
  simp only [one_mul] at hprod
  refine hprod.congr' (hadm_ev.mono fun n hn ↦ ?_)
  have hd_pos := hn.d_pos_real
  have hdp_pos : (0 : ℝ) < (d n : ℝ) ^ β := Real.rpow_pos_of_pos hd_pos β
  have hr_eq : ((2 * k n - d n - 1 : ℕ) : ℝ) = 2 * γ * (d n : ℝ) ^ β + (2 * τ n - 1) := by
    rw [hn.r_cast_eq]; linarith [hk n]
  have h1p : 1 + (2 * τ n - 1) / (2 * γ * (d n : ℝ) ^ β) =
      ((2 * k n - d n - 1 : ℕ) : ℝ) / (2 * γ * (d n : ℝ) ^ β) := by
    rw [hr_eq]; field_simp [hγ.ne', hdp_pos.ne']
  set e : ℝ := (d n : ℝ) / (k n : ℝ)
  have he1 : ((2 * k n - d n - 1 : ℕ) : ℝ) ^ e =
      (1 + (2 * τ n - 1) / (2 * γ * (d n : ℝ) ^ β)) ^ e * (2 * γ * (d n : ℝ) ^ β) ^ e := by
    rw [h1p, Real.div_rpow hn.r_pos_real.le (by positivity),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
  have he2 : (2 * γ * (d n : ℝ) ^ β) ^ e =
      (2 * γ) ^ 2 * ((d n : ℝ) ^ β) ^ 2 * ((2 * γ) ^ (e - 2) * (d n : ℝ) ^ (β * (e - 2))) := by
    have hA : (2 * γ) ^ e = (2 * γ) ^ (2 : ℝ) * (2 * γ) ^ (e - 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hB : ((d n : ℝ) ^ β) ^ e = ((d n : ℝ) ^ β) ^ (2 : ℝ) * (d n : ℝ) ^ (β * (e - 2)) := by
      rw [← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
      congr 1; ring
    rw [Real.mul_rpow (by positivity) hdp_pos.le, hA, hB,
      ← Real.rpow_natCast (2 * γ) 2, ← Real.rpow_natCast ((d n : ℝ) ^ β) 2]
    push_cast; ring
  have hden : (d n : ℝ) * (4 * γ ^ 2 * (d n : ℝ) ^ (2 * β - 1)) =
      (2 * γ) ^ 2 * ((d n : ℝ) ^ β) ^ 2 := by
    have hd_pow : (d n : ℝ) * (d n : ℝ) ^ (2 * β - 1) = ((d n : ℝ) ^ β) ^ 2 := by
      rw [mul_comm (d n : ℝ), ← Real.rpow_add_one hd_pos.ne' (2 * β - 1),
        ← Real.rpow_natCast ((d n : ℝ) ^ β) 2, ← Real.rpow_mul hd_pos.le]
      congr 1; push_cast; ring
    calc (d n : ℝ) * (4 * γ ^ 2 * (d n : ℝ) ^ (2 * β - 1))
        = (2 * γ) ^ 2 * ((d n : ℝ) * (d n : ℝ) ^ (2 * β - 1)) := by ring
      _ = (2 * γ) ^ 2 * ((d n : ℝ) ^ β) ^ 2 := by rw [hd_pow]
  dsimp only [e] at he1 he2 ⊢
  rw [he1, he2, inv_mul_eq_div, div_div, hden]
  have hden_ne : (2 * γ) ^ 2 * ((d n : ℝ) ^ β) ^ 2 ≠ 0 := by positivity
  field_simp [hden_ne]

private lemma remark_clt_gaussian_of_eventually_lt {d k : ℕ → ℕ}
    (hadm_ev : ∀ᶠ n in Filter.atTop, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk_div : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    {b : ℝ} (hb_lt : b < Real.exp 1 * Real.pi)
    (hb_ev : ∀ᶠ n in Filter.atTop,
      (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) < b) :
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hadm_ev
  have hadm_shift : ∀ n, IsAdmissible (d (n + N)) (k (n + N)) := fun n ↦
    hN (n + N) (Nat.le_add_left N n)
  have hshift := tendsto_add_atTop_nat N
  have hlimsup : Filter.limsup (fun n ↦
      (((d (n + N) : ℝ)⁻¹ * ((2 * k (n + N) - d (n + N) - 1 : ℕ) : ℝ) ^
        ((d (n + N) : ℝ) / (k (n + N) : ℝ)) : ℝ) : EReal)) Filter.atTop <
      ((Real.exp 1 * Real.pi : ℝ) : EReal) :=
    limsup_lt_coe_of_eventually_lt'' hb_lt (hshift.eventually hb_ev)
  exact ⟨N, hadm_shift, thm_CLT_gaussian hadm_shift (hd.comp hshift) (hk_div.comp hshift) hlimsup⟩

private lemma remark_clt_zero_of_eventually_gt {d k : ℕ → ℕ}
    (hadm_ev : ∀ᶠ n in Filter.atTop, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk_div : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    {b : ℝ} (hb_gt : Real.exp 1 * Real.pi < b)
    (hb_ev : ∀ᶠ n in Filter.atTop,
      b < (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ))) :
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hadm_ev
  have hadm_shift : ∀ n, IsAdmissible (d (n + N)) (k (n + N)) := fun n ↦
    hN (n + N) (Nat.le_add_left N n)
  have hshift := tendsto_add_atTop_nat N
  have hliminf : ((Real.exp 1 * Real.pi : ℝ) : EReal) < Filter.liminf (fun n ↦
      (((d (n + N) : ℝ)⁻¹ * ((2 * k (n + N) - d (n + N) - 1 : ℕ) : ℝ) ^
        ((d (n + N) : ℝ) / (k (n + N) : ℝ)) : ℝ) : EReal)) Filter.atTop :=
    coe_lt_liminf_of_eventually_lt'' hb_gt (hshift.eventually hb_ev)
  exact ⟨N, hadm_shift,
    thm_CLT_zero hadm_shift (hd.comp hshift) (Or.inl ⟨hk_div.comp hshift, hliminf⟩)⟩

/-- Subcritical growth-rate remark (`β ∈ (0, 1/2)`): `d_n^{-1} r_n^{d_n/k_n} → 0` and the
shifted tail `Z^*_{d_{n+N}, k_{n+N}}` converges in law to `𝒩(0, 1)`. -/
theorem remark_clt_subcritical_beta {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ β + τ n) :
    Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 0) ∧
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure)) := by
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ0, hβ1.trans (by norm_num)⟩
  obtain ⟨hadm_ev, hk_div⟩ := remark_eventually_isAdmissible hγ hβ hτ hd hk
  have hd_pow :
      Filter.Tendsto (fun n ↦ 4 * γ ^ 2 * (d n : ℝ) ^ (2 * β - 1)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n ↦ (d n : ℝ) ^ (2 * β - 1)) Filter.atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * β)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)).congr
          (fun n ↦ by dsimp only [Function.comp_def]; rw [neg_sub])
    simpa [mul_zero] using h1.const_mul (4 * γ ^ 2)
  have hlim : Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hprod := (remark_asymp hγ hβ hτ hd hk).mul hd_pow
    rw [one_mul] at hprod
    refine hprod.congr' (hadm_ev.mono fun n hn ↦ ?_)
    have := hn.d_pos_real; exact div_mul_cancel₀ _ (by positivity)
  have h1_lt_epi : (1 : ℝ) < Real.exp 1 * Real.pi := by
    have := Real.exp_one_gt_d9; have := Real.two_le_pi; nlinarith
  exact ⟨hlim, remark_clt_gaussian_of_eventually_lt hadm_ev hd hk_div h1_lt_epi
    (hlim.eventually (gt_mem_nhds zero_lt_one))⟩

private lemma remark_tendsto_critical_beta {γ : ℝ} (hγ : 0 < γ)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ (1 / 2 : ℝ) + τ n) :
    Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 ((2 * γ) ^ 2)) := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hadm_ev, _⟩ := remark_eventually_isAdmissible hγ hβ hτ hd hk
  have hprod := (remark_asymp hγ hβ hτ hd hk).const_mul ((2 * γ) ^ 2)
  rw [mul_one] at hprod
  refine hprod.congr' (hadm_ev.mono fun n hn ↦ ?_)
  have := hn.d_pos_real
  have hpow : 4 * γ ^ 2 * (d n : ℝ) ^ (2 * (1 / 2 : ℝ) - 1) = (2 * γ) ^ 2 := by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]; ring
  rw [mul_comm ((2 * γ) ^ 2), ← hpow]; exact div_mul_cancel₀ _ (by positivity)

/-- Critical growth-rate remark (`β = 1/2`, `γ < √(e π) / 2`): `d_n^{-1} r_n^{d_n/k_n} → (2γ)^2`
and the shifted tail `Z^*_{d_{n+N}, k_{n+N}}` converges in law to `𝒩(0, 1)`. -/
theorem remark_clt_critical_beta_lt {γ : ℝ} (hγ : 0 < γ)
    (hγlt : γ < Real.sqrt (Real.exp 1 * Real.pi) / 2)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ (1 / 2 : ℝ) + τ n) :
    Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 ((2 * γ) ^ 2)) ∧
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure)) := by
  obtain ⟨hadm_ev, hk_div⟩ := remark_eventually_isAdmissible hγ (by norm_num) hτ hd hk
  have hlim := remark_tendsto_critical_beta hγ hτ hd hk
  have h2g_lt : (2 * γ) ^ 2 < Real.exp 1 * Real.pi := by
    calc (2 * γ) ^ 2 < (Real.sqrt (Real.exp 1 * Real.pi)) ^ 2 :=
          sq_lt_sq' (by linarith) (by linarith)
      _ = Real.exp 1 * Real.pi := Real.sq_sqrt (by positivity)
  set b : ℝ := ((2 * γ) ^ 2 + Real.exp 1 * Real.pi) / 2
  have hb_lt : b < Real.exp 1 * Real.pi := by dsimp [b]; linarith
  have hlim_lt : (2 * γ) ^ 2 < b := by dsimp [b]; linarith
  exact ⟨hlim, remark_clt_gaussian_of_eventually_lt hadm_ev hd hk_div (b := b)
    hb_lt (hlim.eventually (gt_mem_nhds hlim_lt))⟩

/-- Critical growth-rate remark (`β = 1/2`, `γ > √(e π) / 2`): `d_n^{-1} r_n^{d_n/k_n} → (2γ)^2`
and the shifted tail `Z^*_{d_{n+N}, k_{n+N}}` converges in law to `δ_0`. -/
theorem remark_clt_critical_beta_gt {γ : ℝ} (hγgt : Real.sqrt (Real.exp 1 * Real.pi) / 2 < γ)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ (1 / 2 : ℝ) + τ n) :
    Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 ((2 * γ) ^ 2)) ∧
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  have hγ : 0 < γ := lt_of_le_of_lt (by positivity) hγgt
  obtain ⟨hadm_ev, hk_div⟩ := remark_eventually_isAdmissible hγ (by norm_num) hτ hd hk
  have hlim := remark_tendsto_critical_beta hγ hτ hd hk
  have h2g_gt : Real.exp 1 * Real.pi < (2 * γ) ^ 2 := by
    calc Real.exp 1 * Real.pi = (Real.sqrt (Real.exp 1 * Real.pi)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ < (2 * γ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.exp 1 * Real.pi)])
          (by linarith)
  set b : ℝ := (Real.exp 1 * Real.pi + (2 * γ) ^ 2) / 2
  have hb_gt : Real.exp 1 * Real.pi < b := by dsimp [b]; linarith
  have hb_lt : b < (2 * γ) ^ 2 := by dsimp [b]; linarith
  exact ⟨hlim, remark_clt_zero_of_eventually_gt hadm_ev hd hk_div (b := b)
    hb_gt (hlim.eventually (lt_mem_nhds hb_lt))⟩

/-- Supercritical growth-rate remark (`β ∈ (1/2, 1)`): `d_n^{-1} r_n^{d_n/k_n} → ∞` in both `ℝ`
and `EReal`, and the shifted tail `Z^*_{d_{n+N}, k_{n+N}}` converges in law to `δ_0`. -/
theorem remark_clt_supercritical_beta {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 1 / 2 < β) (hβ1 : β < 1)
    {τ : ℕ → ℝ} (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    {d k : ℕ → ℕ} (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : ∀ n, (k n : ℝ) = (d n : ℝ) / 2 + γ * (d n : ℝ) ^ β + τ n) :
    Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n ↦
      (((d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)) : ℝ) : EReal))
      Filter.atTop (𝓝 ⊤) ∧
    ∃ (N : ℕ) (hadm : ∀ n, IsAdmissible (d (n + N)) (k (n + N))),
      Filter.Tendsto (fun n ↦ (zStarLaw (d (n + N)) (k (n + N)) (hadm n)).toProbabilityMeasure)
        Filter.atTop (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hβ1⟩
  obtain ⟨hadm_ev, hk_div⟩ := remark_eventually_isAdmissible hγ hβ hτ hd hk
  have hd_pow : Filter.Tendsto (fun n ↦ 4 * γ ^ 2 * (d n : ℝ) ^ (2 * β - 1))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 2 * β - 1)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)).const_mul_atTop (by positivity)
  have htop : Filter.Tendsto
      (fun n ↦ (d n : ℝ)⁻¹ * ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))
      Filter.atTop Filter.atTop := by
    have hprod := (remark_asymp hγ hβ hτ hd hk).pos_mul_atTop zero_lt_one hd_pow
    refine hprod.congr' (hadm_ev.mono fun n hn ↦ ?_)
    have := hn.d_pos_real; exact div_mul_cancel₀ _ (by positivity)
  exact ⟨htop, EReal.tendsto_coe_nhds_top_iff.mpr htop,
    remark_clt_zero_of_eventually_gt hadm_ev hd hk_div (lt_add_one (Real.exp 1 * Real.pi))
      (htop.eventually_gt_atTop (Real.exp 1 * Real.pi + 1))⟩

/-! ### Erratum witness (`main.tex:597`) -/

/-- Exactness counterexample for `main.tex:597`: at `d = 5, k = 4, ε = 2`,
`(x * (p + q) / p)^2` carries the nontrivial extra factor `ε^{4/(k - 1)} = 2^{4/3} ≠ 1`
omitted from the displayed equality `(x_n (p_n + q_n) / p_n)^2 = σ^{4/(k-1)} ((k-1)/r)^2`. -/
theorem erratum_line597_missing_epsilon_factor :
    let d : ℕ := 5
    let k : ℕ := 4
    let ε : ℝ := 2
    let r : ℝ := ((2 * k - d - 1 : ℕ) : ℝ)
    let p : ℝ := r / 2
    let q : ℝ := ((d : ℝ) - (k : ℝ)) / 2
    let x : ℝ := (sigma d k * ε) ^ ((2 : ℝ) / ((k : ℝ) - 1))
    IsAdmissible d k ∧ (0 : ℝ) < ε ∧
      (x * (p + q) / p) ^ 2 ≠
        sigma d k ^ ((4 : ℝ) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / r) ^ 2 := by
  dsimp only
  refine ⟨isAdmissible_five_four, by norm_num, ?_⟩
  push_cast
  have hsig : 0 < sigma 5 4 := sigma_five_four_pos
  have hpq : (((2 : ℝ) / 2 + ((5 : ℝ) - (4 : ℝ)) / 2) / ((2 : ℝ) / 2)) =
      (((4 : ℝ) - 1) / 2) := by norm_num
  have hx2 : ((sigma 5 4 * 2) ^ ((2 : ℝ) / ((4 : ℝ) - 1))) ^ 2 =
      (2 : ℝ) ^ ((4 : ℝ) / 3) * sigma 5 4 ^ ((4 : ℝ) / ((4 : ℝ) - 1)) := by
    rw [show (4 : ℝ) - 1 = 3 by norm_num, Real.mul_rpow hsig.le (by norm_num : (0 : ℝ) ≤ 2),
      mul_pow, ← Real.rpow_natCast (sigma 5 4 ^ _) 2, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
      ← Real.rpow_mul hsig.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rw [show (2 : ℝ) / 3 * 2 = 4 / 3 by ring, mul_comm (sigma 5 4 ^ ((4 : ℝ) / 3))]
  have hlhs : ((sigma 5 4 * 2) ^ ((2 : ℝ) / ((4 : ℝ) - 1)) *
      ((2 : ℝ) / 2 + ((5 : ℝ) - (4 : ℝ)) / 2) / ((2 : ℝ) / 2)) ^ 2 =
      (2 : ℝ) ^ ((4 : ℝ) / 3) *
        (sigma 5 4 ^ ((4 : ℝ) / ((4 : ℝ) - 1)) * (((4 : ℝ) - 1) / 2) ^ 2) := by
    rw [mul_div_assoc ((sigma 5 4 * 2) ^ _), hpq, mul_pow, hx2]; ring
  rw [hlhs]; intro heq
  have hpos : 0 < sigma 5 4 ^ ((4 : ℝ) / ((4 : ℝ) - 1)) * (((4 : ℝ) - 1) / 2) ^ 2 := by
    positivity
  have hpow1 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 1 := mul_right_cancel₀ hpos.ne' (by simpa using heq)
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2511_20519
