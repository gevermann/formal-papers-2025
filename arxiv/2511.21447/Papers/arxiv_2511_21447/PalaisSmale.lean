module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NehariBranches
public import Papers.arxiv_2511_21447.NehariManifold
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.PalaisSmaleBounds
public import Papers.arxiv_2511_21447.SobolevFramework

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Ekeland Variational Principle and Minimizing Palais–Smale Sequences (Lemma 2.5)

This module proves Lemma 2.5 of Kazemipoor and Ebrahimi
(`arXiv:2511.21447v1`): applying Ekeland's variational principle to the complete metric spaces
$M^+_{\lambda,\mu} \cup \{0\}$ and $M^-_{\lambda,\mu}$ produces minimizing Palais–Smale
sequences $\{(u_n^\pm, v_n^\pm)\} \subset M^\pm_{\lambda,\mu}$ satisfying
$J_{\lambda,\mu}(u_n^\pm, v_n^\pm) \to \alpha^\pm_{\lambda,\mu}$ and
$J'_{\lambda,\mu}(u_n^\pm, v_n^\pm) \to 0$ in $W'$.

## Main declarations

* `Papers.arxiv_2511_21447.exists_ps_seq_nehariPlus`
* `Papers.arxiv_2511_21447.exists_ps_seq_nehariMinus`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 2 (Lemma 2.5
  `\label{maintheorem}`): `Papers.arxiv_2511_21447.exists_ps_seq_nehariPlus`,
  `Papers.arxiv_2511_21447.exists_ps_seq_nehariMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section EkelandPalaisSmale

variable {N : ℕ} [NeZero N]

private noncomputable local instance instNormedAddCommGroupW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedSpaceW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedAddCommGroupSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (SystemSobolevSpace m Ω p) := inferInstance

private noncomputable local instance instNormedSpaceSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (SystemSobolevSpace m Ω p) := inferInstance

private lemma isClosed_nehariPlus_union_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|) :
    IsClosed (nehariPlus m Ω f g h p q r s lam mu ∪ {0}) := by
  let Fplus : Set (SystemSobolevSpace m Ω p) :=
    {w | nehariPsi f g h p q r s lam mu w = 0 ∧
      0 ≤ nehariDerivSelf f g h p q r s lam mu w}
  have hψ_cont :=
    (contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hd_cont :=
    continuous_nehariDerivSelf (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hF_closed : IsClosed Fplus :=
    (isClosed_eq hψ_cont continuous_const).inter (isClosed_le continuous_const hd_cont)
  have h_eq : Fplus = nehariPlus m Ω f g h p q r s lam mu ∪ {0} := by
    ext w
    rw [mem_union, mem_nehariPlus_iff, mem_nehariManifold_iff, mem_singleton_iff]
    change (nehariPsi f g h p q r s lam mu w = 0 ∧
        0 ≤ nehariDerivSelf f g h p q r s lam mu w) ↔ _
    constructor
    · rintro ⟨hψ, hd⟩
      by_cases hw0 : w = 0
      · exact Or.inr hw0
      · refine Or.inl ⟨⟨hw0, hψ⟩, lt_of_le_of_ne hd fun h0 ↦ ?_⟩
        have hnd := hnondeg w (mem_nehariManifold_iff.mpr ⟨hw0, hψ⟩)
        have hgp := pGradNormPow_pos_of_ne_zero hΩ hp hw0
        rw [← h0, abs_zero] at hnd
        linarith [mul_pos heta hgp]
    · rintro (⟨⟨_, hψ⟩, hd⟩ | rfl)
      · exact ⟨hψ, hd.le⟩
      · constructor
        · have hself := fderiv_energyJ_self (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
            lam mu (0 : SystemSobolevSpace m Ω p)
          rw [← hself]; simp
        · have hself := fderiv_nehariPsi_self (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
            lam mu (0 : SystemSobolevSpace m Ω p)
          rw [← hself]; simp
  rwa [← h_eq]

private lemma lower_bound_pGradNormPow_on_nehariMinus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (_hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    ∃ g_min > 0, ∀ w ∈ nehariMinus m Ω f g h p q r s lam mu,
      g_min ≤ pGradNormPow p w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhrs_q : 0 < r + s - q := by linarith only [hqp, hprs]
  have hhrs_p : 0 < r + s - p := sub_pos.mpr hprs
  obtain ⟨_, Mh, hMh_nn, hMh⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hSrs_pos : 0 < bestSobolevConst m Ω p (r + s) :=
    bestSobolevConst_pos hne hΩ hp (by linarith only [hp, hprs] : 1 < r + s) hsub_rs
  set C_low : ℝ := (p - q) / ((r + s - q) * (Mh + 1) *
    (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))
  have hC_low_pos : 0 < C_low := by
    have : 0 < p - q := sub_pos.mpr hqp
    positivity
  refine ⟨C_low ^ (p / (r + s - p)), Real.rpow_pos_of_pos hC_low_pos _, fun w hw ↦ ?_⟩
  obtain ⟨hw_man, hd⟩ := mem_nehariMinus_iff.mp hw
  have hw_ne : w ≠ 0 := (mem_nehariManifold_iff.mp hw_man).1
  have hn_pos : 0 < pGradNorm p w := pGradNorm_pos_of_ne_zero hΩ hp hw_ne
  have hpow_p : pGradNormPow p w = (pGradNorm p w) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p w), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  rw [nehariDerivSelf_eq_sub_coupled hw_man, hpow_p] at hd
  have hcoup_le : coupledPowerTerm h p r s w ≤
      (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p w) ^ (r + s) :=
    coupledPowerTerm_le_bestSobolevConst hne hΩ hh hp hr hs hprs hsub_rs hMh w
  have h1 : (p - q) * (pGradNorm p w) ^ p ≤
      (r + s - q) * ((Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p w) ^ (r + s)) := by
    have hc_mul := mul_le_mul_of_nonneg_left hcoup_le hhrs_q.le
    linarith only [hd, hc_mul]
  have hsplit : (pGradNorm p w) ^ (r + s) =
      (pGradNorm p w) ^ p * (pGradNorm p w) ^ (r + s - p) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hsplit] at h1
  have hden_pos : 0 < (r + s - q) * (Mh + 1) *
      (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) := by positivity
  have hlow_clow : C_low ≤ (pGradNorm p w) ^ (r + s - p) := by
    dsimp only [C_low]
    rw [div_le_iff₀ hden_pos]
    have hp_pow_pos : 0 < (pGradNorm p w) ^ p := Real.rpow_pos_of_pos hn_pos p
    have h2 : (p - q) * (pGradNorm p w) ^ p ≤
        ((pGradNorm p w) ^ (r + s - p) *
          ((r + s - q) * (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))) *
          (pGradNorm p w) ^ p := by linarith only [h1]
    exact le_of_mul_le_mul_right h2 hp_pow_pos
  have hrpow := Real.rpow_le_rpow hC_low_pos.le hlow_clow (div_pos hp0 hhrs_p).le
  rwa [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ p hhrs_p.ne', ← hpow_p] at hrpow

private lemma isClosed_nehariMinus_of_nondeg
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|) :
    IsClosed (nehariMinus m Ω f g h p q r s lam mu) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨g_min, hg_min_pos, hg_min⟩ :=
    lower_bound_pGradNormPow_on_nehariMinus (m := m) hne hΩ hh hp hq hqp hr hs hprs hsub_rs
      lam mu
  have hψ_cont :=
    (contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hd_cont :=
    continuous_nehariDerivSelf (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hp_grad_cont : Continuous (pGradNormPow (m := m) (Ω := Ω) p) := by
    have h1L : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) w.1.1‖ ^ p) :=
      ((W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).norm.rpow_const fun _ ↦ Or.inr hp0.le
    have h2L : Continuous (fun w : SystemSobolevSpace m Ω p ↦
        ‖W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) w.2.1‖ ^ p) :=
      ((W1p.gradientL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).norm.rpow_const fun _ ↦ Or.inr hp0.le
    have h1 : Continuous (fun w : SystemSobolevSpace m Ω p ↦ ‖W1p.gradient w.1.1‖ ^ p) := by
      simpa only [W1p.gradientL_apply] using h1L
    have h2 : Continuous (fun w : SystemSobolevSpace m Ω p ↦ ‖W1p.gradient w.2.1‖ ^ p) := by
      simpa only [W1p.gradientL_apply] using h2L
    exact (h1.add h2).congr fun w ↦ (pGradNormPow_def p w).symm
  have h_eq : nehariMinus m Ω f g h p q r s lam mu =
      {w | nehariPsi f g h p q r s lam mu w = 0 ∧
        nehariDerivSelf f g h p q r s lam mu w ≤ 0 ∧
        g_min ≤ pGradNormPow p w} := by
    ext w
    rw [mem_nehariMinus_iff, mem_nehariManifold_iff]
    change (w ≠ 0 ∧ nehariPsi f g h p q r s lam mu w = 0) ∧
        nehariDerivSelf f g h p q r s lam mu w < 0 ↔
      nehariPsi f g h p q r s lam mu w = 0 ∧
        nehariDerivSelf f g h p q r s lam mu w ≤ 0 ∧
        g_min ≤ pGradNormPow p w
    constructor
    · rintro ⟨⟨hw0, hψ⟩, hd⟩
      refine ⟨hψ, hd.le, hg_min w ?_⟩
      exact mem_nehariMinus_iff.mpr ⟨mem_nehariManifold_iff.mpr ⟨hw0, hψ⟩, hd⟩
    · rintro ⟨hψ, hd, hgp⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        rw [pGradNormPow_zero hp] at hgp
        linarith only [hg_min_pos, hgp]
      refine ⟨⟨hw0, hψ⟩, lt_of_le_of_ne hd fun h0 ↦ ?_⟩
      have hnd := hnondeg w (mem_nehariManifold_iff.mpr ⟨hw0, hψ⟩)
      rw [h0, abs_zero] at hnd
      linarith only [mul_pos heta hg_min_pos, mul_le_mul_of_nonneg_left hgp heta.le, hnd]
  rw [h_eq]
  exact (isClosed_eq hψ_cont continuous_const).inter
    ((isClosed_le hd_cont continuous_const).inter (isClosed_le continuous_const hp_grad_cont))

private lemma lower_bound_pGradNormPow_on_nehariPlus_sublevel
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s))
    (lam mu : ℝ) {c_neg : ℝ} (hc_neg : 0 < c_neg) :
    ∃ g_min > 0, ∀ w ∈ nehariManifold m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu w ≤ -c_neg → g_min ≤ pGradNormPow p w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  obtain ⟨Mf, Mg, hMf_nn, hMg_nn, hJ_low⟩ :=
    energyJ_ge_of_mem_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu
  have hsub_q := IsSubcriticalExponent.mono (by linarith only [hqp, hprs] : q ≤ r + s) hsub_rs
  have hSq_pos : 0 < bestSobolevConst m Ω p q := bestSobolevConst_pos hne hΩ hp hq hsub_q
  obtain ⟨c₂, hc₂_eq⟩ : ∃ c₂ : ℝ, c₂ = (bestSobolevConst m Ω p q) ^ (-q / p) *
      ((r + s - q) / (q * (r + s))) * (|lam| * Mf + |mu| * Mg) + 1 := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := by
    have h1 : 0 < r + s - q := by linarith only [hqp, hprs]
    have h2 : 0 ≤ (bestSobolevConst m Ω p q) ^ (-q / p) := Real.rpow_nonneg hSq_pos.le _
    have h3 : 0 ≤ |lam| * Mf + |mu| * Mg :=
      add_nonneg (mul_nonneg (abs_nonneg _) hMf_nn) (mul_nonneg (abs_nonneg _) hMg_nn)
    have h4 : 0 ≤ (bestSobolevConst m Ω p q) ^ (-q / p) * ((r + s - q) / (q * (r + s))) *
        (|lam| * Mf + |mu| * Mg) := by positivity
    rw [hc₂_eq]
    linarith only [h4]
  refine ⟨(c_neg / c₂) ^ (p / q), Real.rpow_pos_of_pos (div_pos hc_neg hc₂_pos) _,
    fun w hw hJw ↦ ?_⟩
  have hlow := hJ_low w hw
  have h1 : 0 ≤ (r + s - p) / (p * (r + s)) * pGradNormPow p w := by
    have : 0 < r + s - p := sub_pos.mpr hprs
    exact mul_nonneg (by positivity) (pGradNormPow_nonneg p w)
  have h2 : (bestSobolevConst m Ω p q) ^ (-q / p) * ((r + s - q) / (q * (r + s))) *
      (|lam| * Mf + |mu| * Mg) * (pGradNormPow p w) ^ (q / p) ≤
      c₂ * (pGradNormPow p w) ^ (q / p) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pGradNormPow_nonneg p w) _)
    rw [hc₂_eq]; linarith only
  have h3 : c_neg ≤ c₂ * (pGradNormPow p w) ^ (q / p) := by linarith only [hlow, h1, h2, hJw]
  rw [mul_comm c₂ _, ← div_le_iff₀ hc₂_pos] at h3
  have h4 := Real.rpow_le_rpow (div_nonneg hc_neg.le hc₂_pos.le) h3 (div_pos hp0 hq0).le
  rwa [← Real.rpow_mul (pGradNormPow_nonneg p w),
    div_mul_div_cancel₀ hp0.ne', div_self hq0.ne', Real.rpow_one] at h4

private lemma norm_fderiv_energyJ_le_of_local_ekeland
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta g_min Mψ Bnorm eps : ℝ}
    (heta : 0 < eta) (hg_min : 0 < g_min) (hMψ_pos : 0 < Mψ) (_hBnorm : 0 ≤ Bnorm)
    (heps : 0 ≤ eps) {uv_n : SystemSobolevSpace m Ω p}
    (huv_ne : uv_n ≠ 0) (hψ0 : nehariPsi f g h p q r s lam mu uv_n = 0)
    (hnorm : ‖uv_n‖ ≤ Bnorm)
    (hMψ : ‖fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n‖ ≤ Mψ)
    (ha_lo : eta * g_min ≤ |nehariDerivSelf f g h p q r s lam mu uv_n|)
    (happrox_min : ∃ δ₀ > 0, ∀ z : SystemSobolevSpace m Ω p,
      z ≠ 0 → nehariPsi f g h p q r s lam mu z = 0 → ‖z - uv_n‖ < δ₀ →
      energyJ f g h p q r s lam mu uv_n - eps * ‖z - uv_n‖ ≤
        energyJ f g h p q r s lam mu z) :
    ‖fderiv ℝ (energyJ f g h p q r s lam mu) uv_n‖ ≤
      eps * (Mψ * Bnorm / (eta * g_min) + 1) := by
  have hψ_cont :=
    (contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hJ_diff :=
    (hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv_n).differentiableAt
  have hψ_diff :=
    (hasFDerivAt_nehariPsi hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv_n).differentiableAt
  have hJ0 : fderiv ℝ (energyJ f g h p q r s lam mu) uv_n uv_n = 0 := by
    rw [fderiv_energyJ_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv_n]
    exact hψ0
  have hψ_self_eq : fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n uv_n =
      nehariDerivSelf f g h p q r s lam mu uv_n :=
    fderiv_nehariPsi_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv_n
  have ha_lo' : eta * g_min ≤ |fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n uv_n| := by
    rwa [hψ_self_eq]
  have ha_ne : fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n uv_n ≠ 0 :=
    abs_pos.mp ((mul_pos heta hg_min).trans_le ha_lo')
  have hbound := norm_fderiv_le_of_nehari_approx_min huv_ne hJ_diff hψ_diff
    hψ_cont hJ0 hψ0 ha_ne heps happrox_min
  have hnum : ‖fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n‖ * ‖uv_n‖ ≤ Mψ * Bnorm :=
    mul_le_mul hMψ hnorm (norm_nonneg _) hMψ_pos.le
  have hdiv : ‖fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n‖ * ‖uv_n‖ /
      |fderiv ℝ (nehariPsi f g h p q r s lam mu) uv_n uv_n| ≤ Mψ * Bnorm / (eta * g_min) :=
    div_le_div₀ (by positivity) hnum (mul_pos heta hg_min) ha_lo'
  exact hbound.trans (mul_le_mul_of_nonneg_left (by linarith only [hdiv]) heps)

private lemma ekeland_seq_nehariPlus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_plus : (nehariPlus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ (uv : ℕ → SystemSobolevSpace m Ω p) (N₀ : ℕ),
      (∀ n, uv n ∈ nehariPlus m Ω f g h p q r s lam mu) ∧
      (∀ n, energyJ f g h p q r s lam mu (uv n) <
        alphaPlus m Ω f g h p q r s lam mu + (1 / (((n + N₀ : ℕ) : ℝ) + 1)) ^ 2) ∧
      (∀ n, energyJ f g h p q r s lam mu (uv n) <
        alphaPlus m Ω f g h p q r s lam mu / 2) ∧
      (∀ (n : ℕ) (z : SystemSobolevSpace m Ω p),
        z ∈ nehariPlus m Ω f g h p q r s lam mu →
        energyJ f g h p q r s lam mu (uv n) -
          (1 / (((n + N₀ : ℕ) : ℝ) + 1)) * ‖z - uv n‖ ≤
          energyJ f g h p q r s lam mu z) := by
  let Fplus : Set (SystemSobolevSpace m Ω p) :=
    nehariPlus m Ω f g h p q r s lam mu ∪ {0}
  have hJ_cont :=
    (contDiff_one_energyJ (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hF_closed : IsClosed Fplus :=
    isClosed_nehariPlus_union_zero hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg
  have : CompleteSpace Fplus := hF_closed.completeSpace_coe
  have hα_neg : alphaPlus m Ω f g h p q r s lam mu < 0 :=
    alphaPlus_lt_zero hne hΩ hf hg hp hq hqp hprs hsub_rs hne_plus
  have hbdd_plus :
      BddBelow (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariPlus_iff.mp h).1)
  have hbdd_F : BddBelow (range fun x : Fplus ↦ energyJ f g h p q r s lam mu x.1) := by
    rcases hbdd_plus with ⟨B, hB⟩
    refine ⟨min B 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    rcases x.2 with hx_plus | hx0
    · exact (min_le_left B 0).trans (hB ⟨x.1, hx_plus, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx0
      dsimp only
      rw [hx0, energyJ_zero_eq f g h hp hq hr hs]
      exact min_le_right B 0
  have happrox : ∀ n : ℕ, ∃ w ∈ nehariPlus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu w <
        alphaPlus m Ω f g h p q r s lam mu + (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hε : 0 < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
    rw [alphaPlus_def]
    rcases exists_lt_of_csInf_lt (hne_plus.image _) (lt_add_of_pos_right _ hε) with
      ⟨_, ⟨w, hw_mem, rfl⟩, hw_lt⟩
    exact ⟨w, hw_mem, hw_lt⟩
  choose w_seq hw_mem hw_lt using happrox
  have hekeland : ∀ n : ℕ, ∃ y : Fplus,
      energyJ f g h p q r s lam mu y.1 +
        (1 / ((n : ℝ) + 1)) * dist y ⟨w_seq n, Or.inl (hw_mem n)⟩ ≤
          energyJ f g h p q r s lam mu (w_seq n) ∧
      ∀ z : Fplus, z ≠ y →
        energyJ f g h p q r s lam mu y.1 <
          energyJ f g h p q r s lam mu z.1 + (1 / ((n : ℝ) + 1)) * dist z y :=
    fun n ↦ (hJ_cont.comp continuous_subtype_val).lowerSemicontinuous
      |>.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd_F
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) ⟨w_seq n, Or.inl (hw_mem n)⟩
  choose y_seq hy_le hy_min using hekeland
  rcases exists_nat_gt (1 / Real.sqrt (-alphaPlus m Ω f g h p q r s lam mu / 2)) with ⟨N₀, hN₀⟩
  let uv : ℕ → SystemSobolevSpace m Ω p := fun n ↦ (y_seq (n + N₀)).1
  have hy_in_F : ∀ n, uv n ∈ Fplus := fun n ↦ (y_seq (n + N₀)).2
  have hJy_half : ∀ n : ℕ, energyJ f g h p q r s lam mu (uv n) <
      alphaPlus m Ω f g h p q r s lam mu / 2 := by
    intro n
    have hk : 0 < ((n + N₀ : ℕ) : ℝ) + 1 := by positivity
    have hpos_half : 0 < -alphaPlus m Ω f g h p q r s lam mu / 2 := half_pos (neg_pos.mpr hα_neg)
    have hrt_pos : 0 < Real.sqrt (-alphaPlus m Ω f g h p q r s lam mu / 2) :=
      Real.sqrt_pos.mpr hpos_half
    have hgt : 1 / Real.sqrt (-alphaPlus m Ω f g h p q r s lam mu / 2) <
        ((n + N₀ : ℕ) : ℝ) + 1 := by
      have hle_n : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) + 1 := by
        push_cast; linarith only [show (0 : ℝ) ≤ n by positivity]
      exact hN₀.trans_le hle_n
    have h1 : 1 / (((n + N₀ : ℕ) : ℝ) + 1) <
        Real.sqrt (-alphaPlus m Ω f g h p q r s lam mu / 2) := by
      rw [div_lt_iff₀ hk, mul_comm, ← div_lt_iff₀ hrt_pos]; exact hgt
    have hsq_lt : (1 / (((n + N₀ : ℕ) : ℝ) + 1)) ^ 2 <
        -alphaPlus m Ω f g h p q r s lam mu / 2 := by
      calc (1 / (((n + N₀ : ℕ) : ℝ) + 1)) ^ 2
          < (Real.sqrt (-alphaPlus m Ω f g h p q r s lam mu / 2)) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hrt_pos]; exact h1)
        _ = -alphaPlus m Ω f g h p q r s lam mu / 2 := Real.sq_sqrt hpos_half.le
    have hdist_nn : 0 ≤ (1 / (((n + N₀ : ℕ) : ℝ) + 1)) * dist (y_seq (n + N₀))
        ⟨w_seq (n + N₀), Or.inl (hw_mem (n + N₀))⟩ :=
      mul_nonneg (by positivity) dist_nonneg
    have hyle := hy_le (n + N₀)
    have hwlt := hw_lt (n + N₀)
    dsimp only [uv]
    push_cast at hyle hwlt hdist_nn hsq_lt ⊢
    linarith only [hyle, hwlt, hdist_nn, hsq_lt]
  have h_in_plus : ∀ n : ℕ, uv n ∈ nehariPlus m Ω f g h p q r s lam mu := by
    intro n
    rcases hy_in_F n with hp_mem | h0_mem
    · exact hp_mem
    · exfalso
      have hlt := hJy_half n
      rw [Set.mem_singleton_iff.mp h0_mem, energyJ_zero_eq f g h hp hq hr hs] at hlt
      linarith only [hlt, hα_neg]
  refine ⟨uv, N₀, h_in_plus, fun n ↦ ?_, hJy_half, fun n z hz_plus ↦ ?_⟩
  · have hdist_nn : 0 ≤ (1 / (((n + N₀ : ℕ) : ℝ) + 1)) * dist (y_seq (n + N₀))
        ⟨w_seq (n + N₀), Or.inl (hw_mem (n + N₀))⟩ :=
      mul_nonneg (by positivity) dist_nonneg
    have hyle := hy_le (n + N₀)
    have hwlt := hw_lt (n + N₀)
    dsimp only [uv]
    push_cast at hyle hwlt hdist_nn ⊢
    linarith only [hyle, hwlt, hdist_nn]
  · have hzF : z ∈ Fplus := Or.inl hz_plus
    by_cases hzy : (⟨z, hzF⟩ : Fplus) = y_seq (n + N₀)
    · have hzeq : z = uv n := congrArg Subtype.val hzy
      simp [hzeq]
    · have hmin := (hy_min (n + N₀) ⟨z, hzF⟩ hzy).le
      have hdist_eq : dist (⟨z, hzF⟩ : Fplus) (y_seq (n + N₀)) = ‖z - uv n‖ :=
        dist_eq_norm z (y_seq (n + N₀)).1
      rw [hdist_eq] at hmin
      dsimp only [uv]
      push_cast at hmin ⊢
      linarith only [hmin]

/-- **Lemma 2.5 (i).** When `M^0_{λ,μ} = ∅`, `M^+_{λ,μ} ≠ ∅`, and
`η * ‖uv‖^p ≤ |⟨ψ'_{λ,μ}(uv), uv⟩|` on `M_{λ,μ}`, Ekeland's variational principle yields a
minimizing Palais–Smale sequence `{(u_n^+, v_n^+)} ⊂ M^+_{λ,μ}` with
`J_{λ,μ}(u_n^+, v_n^+) → α^+_{λ,μ}` and `J'_{λ,μ}(u_n^+, v_n^+) → 0` in `W'`. -/
theorem exists_ps_seq_nehariPlus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_plus : (nehariPlus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ uv : ℕ → SystemSobolevSpace m Ω p,
      (∀ n, uv n ∈ nehariPlus m Ω f g h p q r s lam mu) ∧
      Tendsto (fun n ↦ energyJ f g h p q r s lam mu (uv n)) atTop
        (𝓝 (alphaPlus m Ω f g h p q r s lam mu)) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ (energyJ f g h p q r s lam mu) (uv n)‖) atTop (𝓝 0) := by
  rcases ekeland_seq_nehariPlus hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg
    hne_plus with ⟨uv, N₀, h_in_plus, h_lt_alpha, hJy_half, h_ekeland⟩
  have hd_cont :=
    continuous_nehariDerivSelf (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hα_neg : alphaPlus m Ω f g h p q r s lam mu < 0 :=
    alphaPlus_lt_zero hne hΩ hf hg hp hq hqp hprs hsub_rs hne_plus
  have hbdd_plus :
      BddBelow (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariPlus_iff.mp h).1)
  rcases energyJ_coercive_on_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu 1
    with ⟨Bgrad, hBgrad_pos, hBgrad⟩
  have hgrad_hi : ∀ n, pGradNorm p (uv n) ≤ Bgrad := by
    intro n
    by_contra! hgt
    have h1 := hBgrad (uv n) (mem_nehariPlus_iff.mp (h_in_plus n)).1 hgt.le
    linarith only [h1, hJy_half n, hα_neg]
  rcases norm_le_of_pGradNorm_le (m := m) hΩ hp with ⟨Cnorm, hCnorm_pos, hCnorm⟩
  have hnorm_hi : ∀ n, ‖uv n‖ ≤ Cnorm * Bgrad := fun n ↦
    (hCnorm (uv n)).trans (mul_le_mul_of_nonneg_left (hgrad_hi n) hCnorm_pos.le)
  rcases exists_bound_norm_fderiv_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      lam mu (Cnorm * Bgrad) with ⟨Mψ, hMψ_pos, hMψ⟩
  rcases lower_bound_pGradNormPow_on_nehariPlus_sublevel (m := m) hne hΩ hf hg hp hq hqp hprs
      hsub_rs lam mu (half_pos (neg_pos.mpr hα_neg)) with ⟨g_min, hg_min_pos, hg_min⟩
  have hgrad_pow_lo : ∀ n, g_min ≤ pGradNormPow p (uv n) := fun n ↦
    hg_min (uv n) (mem_nehariPlus_iff.mp (h_in_plus n)).1 (by linarith only [hJy_half n])
  let Kconst : ℝ := Mψ * (Cnorm * Bgrad) / (eta * g_min) + 1
  refine ⟨uv, h_in_plus, ?_, ?_⟩
  · have hlim1 : Tendsto (fun n : ℕ ↦ (1 / (((n + N₀ : ℕ) : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rw [zero_pow (by norm_num : 2 ≠ 0)] at h0
      simpa only [Function.comp_def] using h0.comp (tendsto_add_atTop_nat N₀)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim1)
    have hge : alphaPlus m Ω f g h p q r s lam mu ≤ energyJ f g h p q r s lam mu (uv n) := by
      rw [alphaPlus_def]
      exact csInf_le hbdd_plus ⟨uv n, h_in_plus n, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith only [h_lt_alpha n]
  · have hlim2 : Tendsto (fun n : ℕ ↦ (1 / (((n + N₀ : ℕ) : ℝ) + 1)) * Kconst) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * Kconst) atTop
          (𝓝 ((0 : ℝ) * Kconst)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const Kconst
      rw [zero_mul] at h0
      simpa only [Function.comp_def] using h0.comp (tendsto_add_atTop_nat N₀)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim2
    have hplus_mem := mem_nehariPlus_iff.mp (h_in_plus n)
    have hman_mem := mem_nehariManifold_iff.mp hplus_mem.1
    have ha_lo : eta * g_min ≤ |nehariDerivSelf f g h p q r s lam mu (uv n)| :=
      (mul_le_mul_of_nonneg_left (hgrad_pow_lo n) heta.le).trans (hnondeg (uv n) hplus_mem.1)
    rcases Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := uv n))
        (nehariDerivSelf f g h p q r s lam mu (uv n) / 2) (half_pos hplus_mem.2) with
      ⟨δ, hδ_pos, hδ⟩
    have happrox_min : ∃ δ₀ > 0, ∀ z : SystemSobolevSpace m Ω p,
        z ≠ 0 → nehariPsi f g h p q r s lam mu z = 0 → ‖z - uv n‖ < δ₀ →
        energyJ f g h p q r s lam mu (uv n) -
          (1 / (((n + N₀ : ℕ) : ℝ) + 1)) * ‖z - uv n‖ ≤
          energyJ f g h p q r s lam mu z := by
      refine ⟨δ, hδ_pos, fun z hz0 hψz hdist ↦ ?_⟩
      have hd_z : 0 < nehariDerivSelf f g h p q r s lam mu z := by
        have h1 := Real.dist_eq (nehariDerivSelf f g h p q r s lam mu z)
          (nehariDerivSelf f g h p q r s lam mu (uv n)) ▸ hδ (by simpa [dist_eq_norm] using hdist)
        linarith only [(abs_lt.mp h1).1, hplus_mem.2]
      exact h_ekeland n z (mem_nehariPlus_iff.mpr ⟨mem_nehariManifold_iff.mpr ⟨hz0, hψz⟩, hd_z⟩)
    exact norm_fderiv_energyJ_le_of_local_ekeland hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta
      hg_min_pos hMψ_pos (mul_nonneg hCnorm_pos.le hBgrad_pos.le) (by positivity) hman_mem.1
      hman_mem.2 (hnorm_hi n) (hMψ (uv n) (hnorm_hi n)) ha_lo happrox_min

private lemma ekeland_seq_nehariMinus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_minus : (nehariMinus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ uv : ℕ → SystemSobolevSpace m Ω p,
      (∀ n, uv n ∈ nehariMinus m Ω f g h p q r s lam mu) ∧
      (∀ n, energyJ f g h p q r s lam mu (uv n) <
        alphaMinus m Ω f g h p q r s lam mu + (1 / ((n : ℝ) + 1)) ^ 2) ∧
      (∀ (n : ℕ) (z : SystemSobolevSpace m Ω p),
        z ∈ nehariMinus m Ω f g h p q r s lam mu →
        energyJ f g h p q r s lam mu (uv n) - (1 / ((n : ℝ) + 1)) * ‖z - uv n‖ ≤
          energyJ f g h p q r s lam mu z) := by
  have hJ_cont :=
    (contDiff_one_energyJ (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  have hMminus_closed : IsClosed (nehariMinus m Ω f g h p q r s lam mu) :=
    isClosed_nehariMinus_of_nondeg hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg
  have : CompleteSpace (nehariMinus m Ω f g h p q r s lam mu) :=
    hMminus_closed.completeSpace_coe
  have hbdd_minus :
      BddBelow (energyJ f g h p q r s lam mu '' nehariMinus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariMinus_iff.mp h).1)
  have hbdd_range : BddBelow (range fun x : nehariMinus m Ω f g h p q r s lam mu ↦
      energyJ f g h p q r s lam mu x.1) := by
    rcases hbdd_minus with ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB ⟨x.1, x.2, rfl⟩⟩
  have happrox : ∀ n : ℕ, ∃ w ∈ nehariMinus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu w <
        alphaMinus m Ω f g h p q r s lam mu + (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hε : 0 < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
    rw [alphaMinus_def]
    rcases exists_lt_of_csInf_lt (hne_minus.image _) (lt_add_of_pos_right _ hε) with
      ⟨_, ⟨w, hw_mem, rfl⟩, hw_lt⟩
    exact ⟨w, hw_mem, hw_lt⟩
  choose w_seq hw_mem hw_lt using happrox
  have hekeland : ∀ n : ℕ, ∃ y : nehariMinus m Ω f g h p q r s lam mu,
      energyJ f g h p q r s lam mu y.1 +
        (1 / ((n : ℝ) + 1)) * dist y ⟨w_seq n, hw_mem n⟩ ≤
          energyJ f g h p q r s lam mu (w_seq n) ∧
      ∀ z : nehariMinus m Ω f g h p q r s lam mu, z ≠ y →
        energyJ f g h p q r s lam mu y.1 <
          energyJ f g h p q r s lam mu z.1 + (1 / ((n : ℝ) + 1)) * dist z y :=
    fun n ↦ (hJ_cont.comp continuous_subtype_val).lowerSemicontinuous
      |>.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd_range
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) ⟨w_seq n, hw_mem n⟩
  choose y_seq hy_le hy_min using hekeland
  let uv : ℕ → SystemSobolevSpace m Ω p := fun n ↦ (y_seq n).1
  refine ⟨uv, fun n ↦ (y_seq n).2, fun n ↦ ?_, fun n z hzM ↦ ?_⟩
  · have hdist_nn : 0 ≤ (1 / ((n : ℝ) + 1)) * dist (y_seq n) ⟨w_seq n, hw_mem n⟩ :=
      mul_nonneg (by positivity) dist_nonneg
    dsimp only [uv]
    linarith only [hy_le n, hw_lt n, hdist_nn]
  · by_cases hzy : (⟨z, hzM⟩ : nehariMinus m Ω f g h p q r s lam mu) = y_seq n
    · have hzeq : z = uv n := congrArg Subtype.val hzy
      simp [hzeq]
    · have hmin := (hy_min n ⟨z, hzM⟩ hzy).le
      have hdist_eq : dist (⟨z, hzM⟩ : nehariMinus m Ω f g h p q r s lam mu) (y_seq n) =
          ‖z - uv n‖ :=
        dist_eq_norm z (y_seq n).1
      rw [hdist_eq] at hmin
      dsimp only [uv]
      linarith only [hmin]

/-- **Lemma 2.5 (ii).** When `M^0_{λ,μ} = ∅`, `M^-_{λ,μ} ≠ ∅`, and
`η * ‖uv‖^p ≤ |⟨ψ'_{λ,μ}(uv), uv⟩|` on `M_{λ,μ}`, Ekeland's variational principle yields a
minimizing Palais–Smale sequence `{(u_n^-, v_n^-)} ⊂ M^-_{λ,μ}` with
`J_{λ,μ}(u_n^-, v_n^-) → α^-_{λ,μ}` and `J'_{λ,μ}(u_n^-, v_n^-) → 0` in `W'`. -/
theorem exists_ps_seq_nehariMinus
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu eta : ℝ} (heta : 0 < eta)
    (hnondeg : ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv|)
    (hne_minus : (nehariMinus m Ω f g h p q r s lam mu).Nonempty) :
    ∃ uv : ℕ → SystemSobolevSpace m Ω p,
      (∀ n, uv n ∈ nehariMinus m Ω f g h p q r s lam mu) ∧
      Tendsto (fun n ↦ energyJ f g h p q r s lam mu (uv n)) atTop
        (𝓝 (alphaMinus m Ω f g h p q r s lam mu)) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ (energyJ f g h p q r s lam mu) (uv n)‖) atTop (𝓝 0) := by
  rcases ekeland_seq_nehariMinus hne hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta hnondeg
    hne_minus with ⟨uv, hy_in, h_lt_alpha, h_ekeland⟩
  rcases lower_bound_pGradNormPow_on_nehariMinus (m := m) hne hΩ hh hp hq hqp hr hs hprs hsub_rs
      lam mu with ⟨g_min, hg_min_pos, hg_min⟩
  have hd_cont :=
    continuous_nehariDerivSelf (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hbdd_minus :
      BddBelow (energyJ f g h p q r s lam mu '' nehariMinus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariMinus_iff.mp h).1)
  rcases energyJ_coercive_on_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu
      (|alphaMinus m Ω f g h p q r s lam mu| + 2) with ⟨Bgrad, hBgrad_pos, hBgrad⟩
  have hgrad_hi : ∀ n, pGradNorm p (uv n) ≤ Bgrad := by
    intro n
    by_contra! hgt
    have h1 := hBgrad (uv n) (mem_nehariMinus_iff.mp (hy_in n)).1 hgt.le
    have h3 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one (by positivity) |>.mpr (by linarith only [show (0 : ℝ) ≤ n by positivity])
      nlinarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    linarith only [h1, h_lt_alpha n, h3, le_abs_self (alphaMinus m Ω f g h p q r s lam mu)]
  rcases norm_le_of_pGradNorm_le (m := m) hΩ hp with ⟨Cnorm, hCnorm_pos, hCnorm⟩
  have hnorm_hi : ∀ n, ‖uv n‖ ≤ Cnorm * Bgrad := fun n ↦
    (hCnorm (uv n)).trans (mul_le_mul_of_nonneg_left (hgrad_hi n) hCnorm_pos.le)
  rcases exists_bound_norm_fderiv_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs
      lam mu (Cnorm * Bgrad) with ⟨Mψ, hMψ_pos, hMψ⟩
  have hgrad_pow_lo : ∀ n, g_min ≤ pGradNormPow p (uv n) := fun n ↦ hg_min (uv n) (hy_in n)
  let Kconst : ℝ := Mψ * (Cnorm * Bgrad) / (eta * g_min) + 1
  refine ⟨uv, hy_in, ?_, ?_⟩
  · have hlim1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rwa [zero_pow (by norm_num : 2 ≠ 0)] at h0
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim1)
    have hge : alphaMinus m Ω f g h p q r s lam mu ≤ energyJ f g h p q r s lam mu (uv n) := by
      rw [alphaMinus_def]
      exact csInf_le hbdd_minus ⟨uv n, hy_in n, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith only [h_lt_alpha n]
  · have hlim2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * Kconst) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * Kconst) atTop
          (𝓝 ((0 : ℝ) * Kconst)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const Kconst
      rwa [zero_mul] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim2
    have hy_mem := mem_nehariMinus_iff.mp (hy_in n)
    have hy_man := mem_nehariManifold_iff.mp hy_mem.1
    have ha_lo : eta * g_min ≤ |nehariDerivSelf f g h p q r s lam mu (uv n)| :=
      (mul_le_mul_of_nonneg_left (hgrad_pow_lo n) heta.le).trans (hnondeg (uv n) hy_mem.1)
    rcases Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := uv n))
        (-nehariDerivSelf f g h p q r s lam mu (uv n) / 2) (half_pos (neg_pos.mpr hy_mem.2)) with
      ⟨δ, hδ_pos, hδ⟩
    have happrox_min : ∃ δ₀ > 0, ∀ z : SystemSobolevSpace m Ω p,
        z ≠ 0 → nehariPsi f g h p q r s lam mu z = 0 → ‖z - uv n‖ < δ₀ →
        energyJ f g h p q r s lam mu (uv n) -
          (1 / ((n : ℝ) + 1)) * ‖z - uv n‖ ≤
          energyJ f g h p q r s lam mu z := by
      refine ⟨δ, hδ_pos, fun z hz0 hψz hdist ↦ ?_⟩
      have hd_z : nehariDerivSelf f g h p q r s lam mu z < 0 := by
        have h1 := Real.dist_eq (nehariDerivSelf f g h p q r s lam mu z)
          (nehariDerivSelf f g h p q r s lam mu (uv n)) ▸ hδ (by simpa [dist_eq_norm] using hdist)
        linarith only [(abs_lt.mp h1).2, hy_mem.2]
      exact h_ekeland n z (mem_nehariMinus_iff.mpr ⟨mem_nehariManifold_iff.mpr ⟨hz0, hψz⟩, hd_z⟩)
    exact norm_fderiv_energyJ_le_of_local_ekeland hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs heta
      hg_min_pos hMψ_pos (mul_nonneg hCnorm_pos.le hBgrad_pos.le) (by positivity) hy_man.1
      hy_man.2 (hnorm_hi n) (hMψ (uv n) (hnorm_hi n)) ha_lo happrox_min

end EkelandPalaisSmale

end Papers.arxiv_2511_21447
