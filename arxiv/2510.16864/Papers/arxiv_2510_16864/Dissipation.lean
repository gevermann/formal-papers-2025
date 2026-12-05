/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_16864.Regularity

/-!
# Regularized Lyapunov Geometry and Omega-Limit Properties

Formalization of `Lemma \ref{reg}` and `Remark \ref{r}` (Section 4) of Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.regEnergy_properties`:
  `Lemma \ref{reg}` (i)–(vi) relating `ω(u)`, `ω(v)`, `ω(u, v)`, `regEnergy g`, dissipation bounds,
  gradient bounds, and critical points.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.regEnergy_compact_omegaLimitSet`:
  `Lemma \ref{reg}` (vii)–(viii) establishing nonemptiness, compactness, and vanishing distance of
  `(u(t), v(t))` to `ω(u, v)` when `x` is bounded.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.tendsto_regEnergy_subseq`:
  `Remark \ref{r}` showing `regEnergy g (u(t_k), v(t_k)) → regEnergy g (xBar, xBar)` along
  convergent subsequences `x(t_k) → xBar`.

## Source correspondence

* `correctednewsys.tex`, Section 4:
  - `Lemma \ref{reg}` (lines 512–582): `IsStrongGlobalSolution.regEnergy_properties`,
    `IsStrongGlobalSolution.regEnergy_compact_omegaLimitSet`.
  - `Remark \ref{r}` (lines 585–587): `IsStrongGlobalSolution.tendsto_regEnergy_subseq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section RegularizedEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Properties of the regularized energy along `(u(t), v(t))` (`Lemma \ref{reg}` (i)–(vi))**:
under the hypotheses of `Theorem \ref{abstr}`, for any `ValidBeta L lam gamma beta` and
`t₁ = lyapunovStartTime t₀ beta`:
1. `ω(u) = ω(x)` and `ω(v) = ω(x)`;
2. `deriv (regEnergy g ∘ trajUV) t ≤ A(t) ‖x''(t)‖² + B(t) ‖x'(t)‖² ≤ 0` for all `t ≥ t₁`;
3. `lim_{t → +∞} regEnergy g (trajUV t) = lim_{t → +∞} g(x(t))` exists and is finite;
4. `ω(trajUV) = {(xBar, xBar) | xBar ∈ ω(x)}` and `regEnergy g` takes that constant limit on
   `ω(trajUV)`;
5. `‖∇(regEnergy g)(u(t), v(t))‖ ≤ q(t) ‖x''(t)‖ + p(t) ‖x'(t)‖` for all `t ≥ t₁`;
6. `ω(trajUV) ⊆ criticalPoints (regEnergy g)`. -/
theorem IsStrongGlobalSolution.regEnergy_properties
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    let t₁ := lyapunovStartTime t₀ beta
    let u := trajU beta x
    let v := trajV lam gamma beta x
    let uv := trajUV lam gamma beta x
    ODE.omegaLimitSet u = ODE.omegaLimitSet x ∧
      ODE.omegaLimitSet v = ODE.omegaLimitSet x ∧
      IsLocallyAbsContOn t₁ (fun t ↦ regEnergy g (uv t)) ∧
      (∀ t ≥ t₁,
        deriv (fun s ↦ regEnergy g (uv s)) t ≤
          dissipCoeffA L lam beta t * ‖deriv (deriv x) t‖ ^ 2 +
            dissipCoeffB L lam gamma beta t * ‖deriv x t‖ ^ 2 ∧
        dissipCoeffA L lam beta t * ‖deriv (deriv x) t‖ ^ 2 +
          dissipCoeffB L lam gamma beta t * ‖deriv x t‖ ^ 2 ≤ 0) ∧
      (∃ c_inf : ℝ,
        Tendsto (fun t ↦ regEnergy g (uv t)) atTop (𝓝 c_inf) ∧
          Tendsto (fun t ↦ g (x t)) atTop (𝓝 c_inf) ∧
          ∀ z ∈ ODE.omegaLimitSet uv, regEnergy g z = c_inf) ∧
      ODE.omegaLimitSet uv = {z : WithLp 2 (H × H) | z.fst = z.snd ∧ z.fst ∈ ODE.omegaLimitSet x} ∧
      (∀ t ≥ t₁,
        ‖gradient (regEnergy g) (uv t)‖ ≤
          gradBoundQ lam t * ‖deriv (deriv x) t‖ +
            gradBoundP L lam gamma beta t * ‖deriv x t‖) ∧
      ODE.omegaLimitSet uv ⊆ criticalPoints (regEnergy g) := by
  intro t₁ u v uv
  obtain ⟨ht₀₁, h1_lt_t₁, hw_pos, hA_le, hcA_pos, hB_le, hcB_pos⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  obtain ⟨_, _, ⟨c_inf, hgx_lim⟩, hddx_0, hdx_div_t_zero, homega_crit⟩ :=
    hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  obtain ⟨hu_diff_zero, hv_diff_zero⟩ :=
    tendsto_trajUV_diff_zero hw_pos (zero_lt_one.trans h1_lt_t₁) x hdx_div_t_zero
  have homega_u : ODE.omegaLimitSet u = ODE.omegaLimitSet x :=
    omegaLimitSet_add_eq_of_tendsto_zero hu_diff_zero
  have homega_v : ODE.omegaLimitSet v = ODE.omegaLimitSet x :=
    omegaLimitSet_add_eq_of_tendsto_zero hv_diff_zero
  let E : ℝ → ℝ := fun s ↦
    g (trajU beta x s) +
      (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) * ‖deriv x s‖ ^ 2
  have hH_eq_E : EqOn (fun s ↦ regEnergy g (uv s)) E (Ici t₁) := fun s hs ↦
    regEnergy_trajUV_eq x (hw_pos s hs).le
  have hH_ac : IsLocallyAbsContOn t₁ (fun t ↦ regEnergy g (uv t)) := fun a b ha hab ↦
    ((ac_lyapunovEnergy hg ht₀ hx) a b (ht₀₁.le.trans ha) hab).congr fun s hs ↦
      (hH_eq_E (ha.trans (uIcc_of_le hab ▸ hs).1)).symm
  have hH_deriv : ∀ t ≥ t₁,
      deriv (fun s ↦ regEnergy g (uv s)) t ≤
        dissipCoeffA L lam beta t * ‖deriv (deriv x) t‖ ^ 2 +
          dissipCoeffB L lam gamma beta t * ‖deriv x t‖ ^ 2 ∧
      dissipCoeffA L lam beta t * ‖deriv (deriv x) t‖ ^ 2 +
        dissipCoeffB L lam gamma beta t * ‖deriv x t‖ ^ 2 ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (h1_lt_t₁.le.trans ht)
    have hE_d : deriv (fun s ↦ regEnergy g (uv s)) t = deriv E t := by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · have hw_cont : ContinuousAt
            (fun s : ℝ ↦ (beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) t₁ :=
          ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).sub
            (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 ht_pos.ne')))
        have hev_pos : ∀ᶠ s in 𝓝 t₁, 0 < (beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4 :=
          hw_cont.eventually (Ioi_mem_nhds (hw_pos t₁ le_rfl))
        exact Filter.EventuallyEq.deriv_eq (hev_pos.mono fun s hs ↦ regEnergy_trajUV_eq x hs.le)
      · exact Filter.EventuallyEq.deriv_eq <|
          Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs ↦ hH_eq_E (mem_Ioi.1 hs).le
    rw [hE_d]
    refine ⟨lyapunovEnergy_deriv_le hg ht₀ hbeta.1 hx (ht₀₁.trans_le ht), ?_⟩
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      ((hA_le t ht).trans (neg_nonpos.2 (div_nonneg hcA_pos.le (by positivity))))
      (sq_nonneg ‖deriv (deriv x) t‖)
    have h3 := mul_nonpos_of_nonpos_of_nonneg
      ((hB_le t ht).trans (neg_nonpos.2 (div_nonneg hcB_pos.le ht_pos.le)))
      (sq_nonneg ‖deriv x t‖)
    linarith
  have hH_lim : Tendsto (fun t ↦ regEnergy g (uv t)) atTop (𝓝 c_inf) := by
    have hgu_diff_zero : Tendsto (fun s ↦ g (trajU beta x s) - g (x s)) atTop (𝓝 0) := by
      have hgrad_x_zero : Tendsto (fun t ↦ grad (x t)) atTop (𝓝 0) := by
        have hsum := (hddx_0.const_smul (-lam)).add (hdx_div_t_zero.const_smul (-gamma))
        rw [smul_zero, smul_zero, add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop t₀] with t ht
        have heq := hx.eq_on_Ici hg ht₀ t ht
        rw [gradient_eq_of_hasLipschitzGrad hg] at heq
        rw [smul_smul, smul_smul, show -lam * (1 / t ^ 2) = -(lam / t ^ 2) by ring,
          show -gamma * (1 / t) = -(gamma / t) by ring, neg_smul, neg_smul]
        apply eq_of_sub_eq_zero
        calc -((lam / t ^ 2) • deriv (deriv x) t) + -((gamma / t) • deriv x t) - grad (x t)
            = -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + grad (x t)) := by
                abel
          _ = 0 := by rw [heq, neg_zero]
      have hnorm_bt : Tendsto (fun s ↦ ‖(beta / s) • deriv x s‖) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ‖(0 : H)‖ := by simp
        rw [h0]
        exact (continuous_norm.tendsto (0 : H)).comp hu_diff_zero
      have hnorm_grad : Tendsto (fun s ↦ ‖grad (x s)‖) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ‖(0 : H)‖ := by simp
        rw [h0]
        exact (continuous_norm.tendsto (0 : H)).comp hgrad_x_zero
      have hrhs_zero : Tendsto
          (fun s ↦ ‖grad (x s)‖ * ‖(beta / s) • deriv x s‖ +
            (L / 2) * ‖(beta / s) • deriv x s‖ ^ 2) atTop (𝓝 0) := by
        have h1 := hnorm_grad.mul hnorm_bt
        have h2 := (tendsto_const_nhds (x := L / 2)).mul (hnorm_bt.pow 2)
        simpa using h1.add h2
      refine squeeze_zero_norm (fun s ↦ ?_) hrhs_zero
      rw [Real.norm_eq_abs]
      have hsand := hg.abs_sub_sub_inner_le (x s) (trajU beta x s)
      rw [show trajU beta x s - x s = (beta / s) • deriv x s by
        rw [trajU_def, add_sub_cancel_right]] at hsand
      have hcs := abs_real_inner_le_norm (grad (x s)) ((beta / s) • deriv x s)
      have habs_tri : |g (trajU beta x s) - g (x s)| ≤
          |g (trajU beta x s) - g (x s) - ⟪grad (x s), (beta / s) • deriv x s⟫| +
            |⟪grad (x s), (beta / s) • deriv x s⟫| := by
        simpa [sub_add_cancel] using abs_add_le
          (g (trajU beta x s) - g (x s) - ⟪grad (x s), (beta / s) • deriv x s⟫)
          ⟪grad (x s), (beta / s) • deriv x s⟫
      linarith
    have hgu_lim : Tendsto (fun s ↦ g (u s)) atTop (𝓝 c_inf) := by
      simpa using hgx_lim.add hgu_diff_zero
    have huv_diff : Tendsto (fun s ↦ u s - v s) atTop (𝓝 0) := by
      have hsub := hu_diff_zero.sub hv_diff_zero
      rw [sub_zero] at hsub
      exact hsub.congr fun s ↦ by dsimp [u, v]; rw [trajU_def, trajV_def]; abel
    have hpen_zero : Tendsto (fun s ↦ (1 / 2 : ℝ) * ‖u s - v s‖ ^ 2) atTop (𝓝 0) := by
      have hn : Tendsto (fun s ↦ ‖u s - v s‖ ^ 2) atTop (𝓝 0) := by
        have hc : Continuous fun a : H ↦ ‖a‖ ^ 2 := continuous_norm.pow 2
        have h0 : (0 : ℝ) = ‖(0 : H)‖ ^ 2 := by simp
        rw [h0]
        exact (hc.tendsto (0 : H)).comp huv_diff
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hn
    simpa [regEnergy_apply, uv, trajUV_def] using hgu_lim.add hpen_zero
  have homega_uv : ODE.omegaLimitSet uv =
      {z : WithLp 2 (H × H) | z.fst = z.snd ∧ z.fst ∈ ODE.omegaLimitSet x} := by
    ext z
    rw [ODE.mem_omegaLimitSet_iff_exists_seq, mem_ofPred_eq]
    constructor
    · rintro ⟨t_seq, ht_seq, hz_seq⟩
      have hfst_lim : Tendsto (u ∘ t_seq) atTop (𝓝 z.fst) :=
        (((WithLp.fstL 2 ℝ H H).continuous.tendsto z).comp hz_seq).congr
          fun k ↦ trajUV_fst lam gamma beta x (t_seq k)
      have hsnd_lim : Tendsto (v ∘ t_seq) atTop (𝓝 z.snd) :=
        (((WithLp.sndL 2 ℝ H H).continuous.tendsto z).comp hz_seq).congr
          fun k ↦ trajUV_snd lam gamma beta x (t_seq k)
      have hx_lim1 : Tendsto (x ∘ t_seq) atTop (𝓝 z.fst) := by
        have h := hfst_lim.sub (hu_diff_zero.comp ht_seq)
        rw [sub_zero] at h
        exact h.congr fun k ↦ by simp [Function.comp_apply, u, trajU_def]
      have hx_lim2 : Tendsto (x ∘ t_seq) atTop (𝓝 z.snd) := by
        have h := hsnd_lim.sub (hv_diff_zero.comp ht_seq)
        rw [sub_zero] at h
        exact h.congr fun k ↦ by simp [Function.comp_apply, v, trajV_def]
      exact ⟨tendsto_nhds_unique hx_lim1 hx_lim2,
        ODE.mem_omegaLimitSet_iff_exists_seq.2 ⟨t_seq, ht_seq, hx_lim1⟩⟩
    · rintro ⟨heq, hx_mem⟩
      obtain ⟨t_seq, ht_seq, hx_seq⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.1 hx_mem
      refine ⟨t_seq, ht_seq, ?_⟩
      have hu_seq : Tendsto (u ∘ t_seq) atTop (𝓝 z.fst) := by
        simpa [Function.comp_def, u, trajU_def] using (hu_diff_zero.comp ht_seq).add hx_seq
      have hv_seq : Tendsto (v ∘ t_seq) atTop (𝓝 z.snd) := by
        rw [← heq]
        simpa [Function.comp_def, v, trajV_def] using (hv_diff_zero.comp ht_seq).add hx_seq
      have hprod := ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.tendsto
        (z.fst, z.snd)).comp (hu_seq.prodMk_nhds hv_seq)
      exact hprod.congr fun k ↦ (trajUV_def lam gamma beta x (t_seq k)).symm
  have hH_const : ∀ z ∈ ODE.omegaLimitSet uv, regEnergy g z = c_inf := by
    intro z hz
    obtain ⟨t_seq, ht_seq, hz_seq⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.1 hz
    have h1 : Tendsto (fun k ↦ regEnergy g (uv (t_seq k))) atTop (𝓝 (regEnergy g z)) :=
      ((contDiff_one_regEnergy hg).continuous.tendsto z).comp hz_seq
    have h2 : Tendsto (fun k ↦ regEnergy g (uv (t_seq k))) atTop (𝓝 c_inf) :=
      hH_lim.comp ht_seq
    exact tendsto_nhds_unique h1 h2
  have hgrad_H_le : ∀ t ≥ t₁,
      ‖gradient (regEnergy g) (uv t)‖ ≤
        gradBoundQ lam t * ‖deriv (deriv x) t‖ +
          gradBoundP L lam gamma beta t * ‖deriv x t‖ := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (h1_lt_t₁.le.trans ht)
    have huf : (uv t).fst = u t := trajUV_fst lam gamma beta x t
    have hvs : (uv t).snd = v t := trajUV_snd lam gamma beta x t
    rw [gradient_regEnergy (hg.hasFDerivAt (uv t).fst).differentiableAt, huf, hvs]
    have hnorm_le : ‖(WithLp.toLp 2 (gradient g (u t) + (u t - v t), v t - u t) :
          WithLp 2 (H × H))‖ ≤
        ‖gradient g (u t)‖ + 2 * ‖u t - v t‖ := by
      have hsq : ‖(WithLp.toLp 2 (gradient g (u t) + (u t - v t), v t - u t) :
            WithLp 2 (H × H))‖ ^ 2 ≤ (‖gradient g (u t)‖ + 2 * ‖u t - v t‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖gradient g (u t) + (u t - v t)‖ ^ 2 + ‖v t - u t‖ ^ 2 ≤ _
        have htri := norm_add_le (gradient g (u t)) (u t - v t)
        have htri_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
        rw [norm_sub_rev (v t) (u t)]
        nlinarith [norm_nonneg (gradient g (u t)), norm_nonneg (u t - v t)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hgu_le : ‖gradient g (u t)‖ ≤
        (L * beta / t) * ‖deriv x t‖ + (lam / t ^ 2) * ‖deriv (deriv x) t‖ +
          (gamma / t) * ‖deriv x t‖ := by
      have htri : ‖gradient g (u t)‖ ≤
          ‖gradient g (u t) - gradient g (x t)‖ + ‖gradient g (x t)‖ := by
        simpa using norm_add_le (gradient g (u t) - gradient g (x t)) (gradient g (x t))
      have hlip : ‖gradient g (u t) - gradient g (x t)‖ ≤ (L * beta / t) * ‖deriv x t‖ := by
        rw [gradient_eq_of_hasLipschitzGrad hg, gradient_eq_of_hasLipschitzGrad hg]
        have h1 := hg.lipschitz (u t) (x t)
        have hdiff : u t - x t = (beta / t) • deriv x t := by
          dsimp [u]; rw [trajU_def, add_sub_cancel_right]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (div_pos hbeta.1 ht_pos).le] at h1
        linarith [show L * (beta / t * ‖deriv x t‖) = (L * beta / t) * ‖deriv x t‖ by ring]
      have hgx_eq : gradient g (x t) =
          -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t) := by
        have heq := hx.eq_on_Ici hg ht₀ t (ht₀₁.le.trans ht)
        apply eq_of_sub_eq_zero
        calc gradient g (x t) - -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t)
            = (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) := by
                abel
          _ = 0 := heq
      have hgx_le : ‖gradient g (x t)‖ ≤
          (lam / t ^ 2) * ‖deriv (deriv x) t‖ + (gamma / t) * ‖deriv x t‖ := by
        rw [hgx_eq, norm_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
      linarith
    have huv_norm : ‖u t - v t‖ =
        Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) * ‖deriv x t‖ := by
      have hdiff : u t - v t =
          (-Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4)) • deriv x t := by
        dsimp [u, v]; rw [trajU_def, trajV_def, add_smul, neg_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.sqrt_pos.2 (hw_pos t ht))]
    rw [gradBoundQ_def, gradBoundP_def]
    linarith
  have homega_uv_crit : ODE.omegaLimitSet uv ⊆ criticalPoints (regEnergy g) := by
    intro z hz
    rw [homega_uv, mem_ofPred_eq] at hz
    rw [mem_criticalPoints_regEnergy_iff (fun y ↦ (hg.hasFDerivAt y).differentiableAt)]
    exact ⟨hz.1, homega_crit hz.2⟩
  exact ⟨homega_u, homega_v, hH_ac, hH_deriv, ⟨c_inf, hH_lim, hgx_lim, hH_const⟩,
    homega_uv, hgrad_H_le, homega_uv_crit⟩

/-- **Compactness and distance decay of `ω(u, v)` (`Lemma \ref{reg}` (vii)–(viii))**:
if in addition the trajectory `x` is bounded on `[t₀, ∞)`, then `ODE.omegaLimitSet (trajUV ...)`
is nonempty and compact, and `infDist (trajUV t) (ODE.omegaLimitSet trajUV) → 0` as `t → +∞`. -/
theorem IsStrongGlobalSolution.regEnergy_compact_omegaLimitSet
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    (hbdd_x : Bornology.IsBounded (x '' Ici t₀)) :
    let uv := trajUV lam gamma beta x
    (ODE.omegaLimitSet uv).Nonempty ∧
      IsCompact (ODE.omegaLimitSet uv) ∧
      Tendsto (fun t ↦ Metric.infDist (uv t) (ODE.omegaLimitSet uv)) atTop (𝓝 0) := by
  intro uv
  obtain ⟨_, _, _, _, hdx_div_t_zero, _⟩ := hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  obtain ⟨ht₀₁, h1_lt_t₁, hw_pos, _, _, _, _⟩ :=
    lyapunov_coeff_bounds hg.nonneg ht₀ hlam hgamma hbeta
  set t₁ : ℝ := lyapunovStartTime t₀ beta
  obtain ⟨hu_diff_zero, hv_diff_zero⟩ :=
    tendsto_trajUV_diff_zero hw_pos (zero_lt_one.trans h1_lt_t₁) x hdx_div_t_zero
  obtain ⟨T_u, hT_u⟩ := eventually_atTop.1
    (hu_diff_zero.eventually (Metric.closedBall_mem_nhds 0 one_pos))
  obtain ⟨T_v, hT_v⟩ := eventually_atTop.1
    (hv_diff_zero.eventually (Metric.closedBall_mem_nhds 0 one_pos))
  let T_b : ℝ := max t₁ (max T_u T_v)
  have hT_b_ge : t₀ ≤ T_b := ht₀₁.le.trans (le_max_left _ _)
  obtain ⟨R_x, hR_x⟩ := isBounded_iff_forall_norm_le.1 hbdd_x
  have huv_bdd : Bornology.IsBounded (uv '' Ici T_b) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * (R_x + 1), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hx_le : ‖x t‖ ≤ R_x := hR_x (x t) ⟨t, hT_b_ge.trans ht, rfl⟩
    have hu_d : ‖(beta / t) • deriv x t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hT_u t (((le_max_left T_u T_v).trans (le_max_right t₁ _)).trans ht)
    have hv_d : ‖(Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) + beta / t) •
        deriv x t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hT_v t (((le_max_right T_u T_v).trans (le_max_right t₁ _)).trans ht)
    have hu_le : ‖trajU beta x t‖ ≤ R_x + 1 := by
      rw [trajU_def]
      exact (norm_add_le _ _).trans (by linarith)
    have hv_le : ‖trajV lam gamma beta x t‖ ≤ R_x + 1 := by
      rw [trajV_def]
      exact (norm_add_le _ _).trans (by linarith)
    have hsq : ‖uv t‖ ^ 2 ≤ (2 * (R_x + 1)) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, trajUV_fst, trajUV_snd]
      have h1 :=
        (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (trajU beta x t)])).2 hu_le
      have h2 :=
        (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (trajV lam gamma beta x t)])).2
          hv_le
      nlinarith [sq_nonneg (R_x + 1)]
    exact le_of_sq_le_sq hsq (by linarith [norm_nonneg (trajU beta x t)])
  exact ⟨ODE.nonempty_omegaLimitSet_of_isBounded huv_bdd,
    ODE.isCompact_omegaLimitSet_of_isBounded huv_bdd,
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded huv_bdd⟩

/-- **`Remark \ref{r}`**: for every limit point `xBar ∈ ω(x)` and every sequence `t_k → +∞` with
`x(t_k) → xBar`, `regEnergy g (trajUV t_k) → regEnergy g (xBar, xBar)`. -/
theorem IsStrongGlobalSolution.tendsto_regEnergy_subseq
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    (hbdd_g : BddBelow (range g))
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {xBar : H} {t_seq : ℕ → ℝ} (ht_seq : Tendsto t_seq atTop atTop)
    (hx_seq : Tendsto (x ∘ t_seq) atTop (𝓝 xBar)) :
    Tendsto (fun k ↦ regEnergy g (trajUV lam gamma beta x (t_seq k))) atTop
      (𝓝 (regEnergy g (WithLp.toLp 2 (xBar, xBar)))) := by
  obtain ⟨_, _, _, _, ⟨c_inf, hH_lim, _, hH_const⟩, homega_uv, _, _⟩ :=
    hx.regEnergy_properties hg hbdd_g ht₀ hlam hgamma hbeta
  have hxBar_mem : xBar ∈ ODE.omegaLimitSet x :=
    ODE.mem_omegaLimitSet_iff_exists_seq.2 ⟨t_seq, ht_seq, hx_seq⟩
  have hdiag_mem :
      WithLp.toLp 2 (xBar, xBar) ∈ ODE.omegaLimitSet (trajUV lam gamma beta x) := by
    rw [homega_uv, mem_ofPred_eq]
    exact ⟨rfl, hxBar_mem⟩
  rw [hH_const _ hdiag_mem]
  exact hH_lim.comp ht_seq

end RegularizedEnergy

end Papers.arxiv_2510_16864

end
