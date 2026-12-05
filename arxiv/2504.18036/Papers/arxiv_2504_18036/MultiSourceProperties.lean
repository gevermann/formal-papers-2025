module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Direct sampling method to
   retrieve small objects from two-dimensional limited-aperture scattered field data",
   arXiv:2504.18036 (v1), https://arxiv.org/abs/2504.18036, DOI:
   https://doi.org/10.3390/math13182923. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18036.MultiSource

/-!
# Analytical Properties of the Multi-Source DSM Indicator (Discussions 4.1–4.3)

This module formalizes Section 4.3 (`\label{discussion5}`–`\label{discussion7}`, lines 472–523)
of Won-Kwang Park, *Direct sampling method to retrieve small objects from two-dimensional
limited-aperture scattered field data* (`arXiv:2504.18036v1`), establishing the target peak
property, global origin peak bound for $\Gamma_{\mathrm{exact}}(\mathbf{r})$ via Neumann's
Bessel-squared identity, full-aperture ($\alpha \to 0^+$) and full-blind ($\alpha \to \pi^-$)
limits, and critical thresholds on $\|C\|$.

## Main declarations

* **Target peak and origin artifact bounds**:
  - `multiSourceKernel_self`: $J_0(0)^2 + 2\sum_{p=1}^\infty J_p(0)^2
    \mathrm{sinc}(p(\pi-\alpha)) = 1$.
  - `multiSourceGamma_at_zero`, `norm_multiSourceGamma_at_zero`, `norm_multiSourceGamma_le_at_zero`:
    global origin peak bound $\|\Gamma_{\mathrm{exact}}(\mathbf{r})\| \le
    \|\Gamma_{\mathrm{exact}}(\mathbf{0})\| = \frac{\|C\|\#[\mathcal{J}(m)]}{k}$ via Neumann's
    Bessel-squared identity $\sum_{n \in \mathbb{Z}} J_n(x)^2 = 1$.
* **Bistatic aperture limits**:
  - `tendsto_multiSourceLambda_kernel_nhdsGT_zero`: elimination of disturbance terms as
    $\alpha \to 0^+$.
  - `tendsto_multiSourceLambda_kernel_nhdsLT_pi`: collapse of the multi-source kernel to $1$
    everywhere as $\alpha \to \pi^-$, rendering $\Lambda_{\mathrm{exact}}(\mathbf{r})$
    independent of $\mathbf{r}$.
* **Converted-constant threshold inequalities**:
  - `multiSource_target_dominates_of_norm_C_lt`, `multiSource_origin_dominates_of_norm_C_gt`,
    `multiSourceLambda_add_multiSourceGamma_zero_C`: critical threshold on $\|C\|$ and
    optimality of $C = 0$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2504_18036

/-- **Target peak property** (`\label{discussion5}`, line 473): at $\mathbf{r} = \mathbf{r}'$,
$J_0(0)^2 + 2\sum_{p=1}^\infty J_p(0)^2 \mathrm{sinc}(p(\pi - \alpha)) = 1$. -/
theorem multiSourceKernel_self (k α : ℝ) (r' : EuclideanSpace ℝ (Fin 2)) :
    ((Real.besselJ 0 (k * ‖r' - r'‖) : ℂ) ^ 2) +
      2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r' - r'‖) : ℂ) ^ 2) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) = 1 := by
  simp [Real.besselJ_zero, Nat.cast_add_one_ne_zero]

/-- Value of $\Gamma_{\mathrm{exact}}$ at the origin $\mathbf{r} = \mathbf{0}$:
$\Gamma_{\mathrm{exact}}(\mathbf{0}) = \frac{-i C \#[\mathcal{J}(m)] e^{-i k (P + Q)}}{k}$. -/
theorem multiSourceGamma_at_zero (k P Q : ℝ) (missingCount : ℕ) (C : ℂ) (α : ℝ) :
    multiSourceGamma k P Q missingCount C α 0 =
      -I * C * (missingCount : ℂ) * Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ)) / (k : ℂ) := by
  rw [multiSourceGamma_def]
  simp [Real.besselJ_zero, Nat.cast_add_one_ne_zero]

/-- Modulus of $\Gamma_{\mathrm{exact}}$ at the origin (`\label{discussion7}`, line 514):
$\|\Gamma_{\mathrm{exact}}(\mathbf{0})\| = \frac{\|C\|\#[\mathcal{J}(m)]}{k}$ for $k > 0$. -/
theorem norm_multiSourceGamma_at_zero {k : ℝ} (hk : 0 < k) (P Q : ℝ) (missingCount : ℕ)
    (C : ℂ) (α : ℝ) :
    ‖multiSourceGamma k P Q missingCount C α 0‖ = ‖C‖ * (missingCount : ℝ) / k := by
  have hexp : ‖Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * ((k * (P + Q) : ℝ) : ℂ) = ((-(k * (P + Q)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [multiSourceGamma_at_zero, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_natCast, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]

private lemma sum_Icc_besselJ_sq_eq (x : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Real.besselJ (n : ℝ) x ^ 2 =
      Real.besselJ 0 x ^ 2 + ∑ p ∈ Finset.range K, 2 * Real.besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K + 1 : ℕ) : ℤ)
          (insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((K + 1 : ℕ) : ℤ) ∉
        insert (-((K + 1 : ℕ) : ℤ)) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : (-((K + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hneg : Real.besselJ ((-((K + 1 : ℕ) : ℤ) : ℤ) : ℝ) x ^ 2 =
        Real.besselJ (((K + 1 : ℕ) : ℤ) : ℝ) x ^ 2 := by
      rw [Real.besselJ_neg_int, mul_pow, ← zpow_natCast, ← zpow_mul,
        show ((K + 1 : ℕ) : ℤ) * (2 : ℕ) = 2 * ((K + 1 : ℕ) : ℤ) by ring,
        zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, hneg,
      Finset.sum_range_succ, Int.cast_natCast]
    ring

private lemma hasSum_two_mul_besselJ_succ_sq (x : ℝ) :
    HasSum (fun p : ℕ ↦ 2 * Real.besselJ ((p + 1 : ℕ) : ℝ) x ^ 2) (1 - Real.besselJ 0 x ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun p ↦ by positivity)]
  have h1 : Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Real.besselJ (n : ℝ) x ^ 2)
      atTop (𝓝 1) := by
    refine (Real.hasSum_besselJ_sq x).comp ?_
    change Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop
    rw [Filter.tendsto_atTop_atTop]
    intro t
    refine ⟨t.sup Int.natAbs, fun K hK z hz ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hle : z.natAbs ≤ K := (Finset.le_sup hz).trans hK
    omega
  simp_rw [sum_Icc_besselJ_sq_eq] at h1
  have h2 := h1.sub (tendsto_const_nhds (x := Real.besselJ 0 x ^ 2))
  simpa using h2

/-- Neumann's Bessel-squared majorant bound:
$\left\|J_0(x)^2 + 2\sum_{q=1}^\infty (-1)^q J_q(x)^2 \mathrm{sinc}(q\alpha)\right\| \le 1$
for all $x, \alpha \in \mathbb{R}$. -/
theorem norm_besselJ_sq_add_alternating_sinc_le_one (x α : ℝ) :
    ‖((Real.besselJ 0 x : ℂ) ^ 2) +
        2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
          ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖ ≤ 1 := by
  have hsum_sq := hasSum_two_mul_besselJ_succ_sq x
  have hterm_le : ∀ q : ℕ,
      ‖(-1 : ℂ) ^ (q + 1) * ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖ ≤
        Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 := by
    intro q
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 * |Real.sinc (((q + 1 : ℕ) : ℝ) * α)|
        ≤ Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 * 1 := by
          gcongr
          exact Real.abs_sinc_le_one _
      _ = Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 := mul_one _
  have hsumm_sq : Summable fun q : ℕ ↦ Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 := by
    simpa using hsum_sq.summable.div_const 2
  have htsum_le :
      ‖∑' q : ℕ, (-1 : ℂ) ^ (q + 1) * ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
          (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖ ≤
        ∑' q : ℕ, Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 :=
    (norm_tsum_le_tsum_norm (hsumm_sq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
      (hsumm_sq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le |>.tsum_le_tsum hterm_le hsumm_sq)
  calc ‖((Real.besselJ 0 x : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖
      ≤ ‖((Real.besselJ 0 x : ℂ) ^ 2)‖ +
          ‖2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖ := norm_add_le _ _
    _ = Real.besselJ 0 x ^ 2 +
          2 * ‖∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖ := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_ofNat]
    _ ≤ Real.besselJ 0 x ^ 2 + 2 * ∑' q : ℕ, Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 := by
        gcongr
    _ = Real.besselJ 0 x ^ 2 + ∑' q : ℕ, 2 * Real.besselJ ((q + 1 : ℕ) : ℝ) x ^ 2 := by
        rw [tsum_mul_left]
    _ = Real.besselJ 0 x ^ 2 + (1 - Real.besselJ 0 x ^ 2) := by rw [hsum_sq.tsum_eq]
    _ = 1 := by ring

/-- **Global origin peak of $\Gamma_{\mathrm{exact}}$** (`\label{discussion7}`, line 520):
$\|\Gamma_{\mathrm{exact}}(\mathbf{r})\| \le \|\Gamma_{\mathrm{exact}}(\mathbf{0})\| =
\frac{\|C\|\#[\mathcal{J}(m)]}{k}$ for every $\mathbf{r} \in \mathbb{R}^2$. -/
theorem norm_multiSourceGamma_le_at_zero {k : ℝ} (hk : 0 < k) (P Q : ℝ) (missingCount : ℕ)
    (C : ℂ) (α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖multiSourceGamma k P Q missingCount C α r‖ ≤
      ‖multiSourceGamma k P Q missingCount C α 0‖ := by
  rw [norm_multiSourceGamma_at_zero hk, multiSourceGamma_def]
  have hexp : ‖Complex.exp (-I * ((k * (P + Q) : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * ((k * (P + Q) : ℝ) : ℂ) = ((-(k * (P + Q)) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_natCast, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le]
  calc (‖C‖ * (missingCount : ℝ) / k) *
        ‖((Real.besselJ 0 (k * ‖r‖) : ℂ) ^ 2) +
          2 * ∑' q : ℕ, (-1 : ℂ) ^ (q + 1) *
            ((Real.besselJ ((q + 1 : ℕ) : ℝ) (k * ‖r‖) : ℂ) ^ 2) *
            (Real.sinc (((q + 1 : ℕ) : ℝ) * α) : ℂ)‖
      ≤ (‖C‖ * (missingCount : ℝ) / k) * 1 := by
        gcongr
        exact norm_besselJ_sq_add_alternating_sinc_le_one _ _
    _ = ‖C‖ * (missingCount : ℝ) / k := mul_one _

private lemma tendsto_finset_sum_complex {l : Filter ℝ} (s : Finset ℕ) (f : ℝ → ℕ → ℂ)
    (g : ℕ → ℂ) (hf : ∀ p ∈ s, Tendsto (fun α : ℝ ↦ f α p) l (𝓝 (g p))) :
    Tendsto (fun α : ℝ ↦ ∑ p ∈ s, f α p) l (𝓝 (∑ p ∈ s, g p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private lemma tendsto_tsum_of_dominated {l : Filter ℝ} [NeBot l]
    {f : ℝ → ℕ → ℂ} {g : ℕ → ℂ} {M : ℕ → ℝ} (hM : Summable M)
    (hlim : ∀ p : ℕ, Tendsto (fun α : ℝ ↦ f α p) l (𝓝 (g p)))
    (hdom : ∀ (α : ℝ) (p : ℕ), ‖f α p‖ ≤ M p) :
    Tendsto (fun α : ℝ ↦ ∑' p : ℕ, f α p) l (𝓝 (∑' p : ℕ, g p)) := by
  have hg_norm : ∀ p : ℕ, ‖g p‖ ≤ M p := fun p ↦
    le_of_tendsto (hlim p).norm (Eventually.of_forall fun α ↦ hdom α p)
  have hg_sum : Summable g := Summable.of_norm (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun K : ℕ ↦ ∑' p : ℕ, M (p + K)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun K : ℕ ↦ (∑' p : ℕ, M p) - ∑ p ∈ Finset.range K, M p) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' p : ℕ, M p)).sub hM.hasSum.tendsto_sum_nat
    refine hdiff.congr fun K ↦ ?_
    have hsplit := hM.sum_add_tsum_nat_add K
    linarith
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp htail_lim (ε / 3) (by linarith)).exists
  have hM_nonneg : ∀ p : ℕ, 0 ≤ M p := fun p ↦ (norm_nonneg (f 0 p)).trans (hdom 0 p)
  have htail_lt : ∑' p : ℕ, M (p + K) < ε / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun p ↦ hM_nonneg (p + K))] at hK
    exact hK
  have hfin_lim : Tendsto (fun α : ℝ ↦ ∑ p ∈ Finset.range K, f α p) l
      (𝓝 (∑ p ∈ Finset.range K, g p)) :=
    tendsto_finset_sum_complex _ _ _ fun p _ ↦ hlim p
  filter_upwards [Metric.tendsto_nhds.mp hfin_lim (ε / 3) (by linarith)] with α hα
  have hf_sum : Summable (f α) :=
    Summable.of_norm (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hdom α))
  rw [← hf_sum.sum_add_tsum_nat_add K, ← hg_sum.sum_add_tsum_nat_add K, dist_eq_norm]
  have htail_f : ‖∑' p : ℕ, f α (p + K)‖ ≤ ∑' p : ℕ, M (p + K) :=
    (norm_tsum_le_tsum_norm (hf_sum.norm.comp_injective (add_left_injective K))).trans
      (Summable.tsum_le_tsum (fun p ↦ hdom α (p + K))
        (hf_sum.norm.comp_injective (add_left_injective K))
        (hM.comp_injective (add_left_injective K)))
  have htail_g : ‖∑' p : ℕ, g (p + K)‖ ≤ ∑' p : ℕ, M (p + K) :=
    (norm_tsum_le_tsum_norm (hg_sum.norm.comp_injective (add_left_injective K))).trans
      (Summable.tsum_le_tsum (fun p ↦ hg_norm (p + K))
        (hg_sum.norm.comp_injective (add_left_injective K))
        (hM.comp_injective (add_left_injective K)))
  calc ‖(∑ p ∈ Finset.range K, f α p + ∑' p : ℕ, f α (p + K)) -
          (∑ p ∈ Finset.range K, g p + ∑' p : ℕ, g (p + K))‖
      = ‖(∑ p ∈ Finset.range K, f α p - ∑ p ∈ Finset.range K, g p) +
          ∑' p : ℕ, f α (p + K) - ∑' p : ℕ, g (p + K)‖ := by congr 1; abel
    _ ≤ ‖(∑ p ∈ Finset.range K, f α p - ∑ p ∈ Finset.range K, g p) +
          ∑' p : ℕ, f α (p + K)‖ + ‖∑' p : ℕ, g (p + K)‖ := norm_sub_le _ _
    _ ≤ (‖∑ p ∈ Finset.range K, f α p - ∑ p ∈ Finset.range K, g p‖ +
          ‖∑' p : ℕ, f α (p + K)‖) + ‖∑' p : ℕ, g (p + K)‖ := by
        gcongr
        exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_eq_norm] at hα
        linarith
    _ = ε := by ring

/-- **Full-aperture limit $\alpha \to 0^+$** (`\label{discussion6}`, line 507): for every
$\mathbf{r}, \mathbf{r}'$, the disturbance series in $\Lambda_{\mathrm{exact}}$ vanishes as
$\alpha \to 0^+$. -/
theorem tendsto_multiSourceLambda_kernel_nhdsGT_zero (k : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun α : ℝ ↦ ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
        2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2)) := by
  have hsum : Tendsto
      (fun α : ℝ ↦ ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hzero : (0 : ℂ) = ∑' _ : ℕ, (0 : ℂ) := by simp
    rw [hzero]
    refine tendsto_tsum_of_dominated (summable_abs_besselJ_succ (k * ‖r - r'‖))
      (fun p ↦ ?_) (fun α p ↦ ?_)
    · have hcont : Continuous fun α : ℝ ↦
          ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by
        fun_prop
      have hne : ((p + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
      have heval : ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - 0)) : ℂ) = 0 := by
        rw [sub_zero, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div,
          Complex.ofReal_zero, mul_zero]
      convert (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact heval.symm
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      calc |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖)| ^ 2 *
              |Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α))|
          = |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖)| *
              (|Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖)| *
                |Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α))|) := by ring
        _ ≤ |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖)| * (1 * 1) := by
            gcongr
            · exact Real.abs_besselJ_natCast_le_one (p + 1) _
            · exact Real.abs_sinc_le_one _
        _ = |Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖)| := by ring
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)

/-- **Full-blind collapse $\alpha \to \pi^-$** (`\label{discussion6}`, line 507): as
$\alpha \to \pi^-$, the multi-source kernel converges to $1$ everywhere (by Neumann's identity
$\sum_{n \in \mathbb{Z}} J_n(x)^2 = 1$), rendering $\Lambda_{\mathrm{exact}}(\mathbf{r})$
completely independent of $\mathbf{r}$ so object identification fails. -/
theorem tendsto_multiSourceLambda_kernel_nhdsLT_pi (k : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun α : ℝ ↦ ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) ^ 2) +
        2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) (k * ‖r - r'‖) : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[<] Real.pi) (𝓝 1) := by
  let x : ℝ := k * ‖r - r'‖
  have hsum : Tendsto
      (fun α : ℝ ↦ ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
        (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ))
      (𝓝[<] Real.pi)
      (𝓝 (∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2))) := by
    refine tendsto_tsum_of_dominated (summable_abs_besselJ_succ x)
      (fun p ↦ ?_) (fun α p ↦ ?_)
    · have hcont : Continuous fun α : ℝ ↦
          ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
            (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α)) : ℂ) := by
        fun_prop
      have heval : ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) *
          (Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - Real.pi)) : ℂ) =
          ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) := by
        rw [sub_self, mul_zero, Real.sinc_zero, Complex.ofReal_one, mul_one]
      convert (hcont.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
      exact heval.symm
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      calc |Real.besselJ ((p + 1 : ℕ) : ℝ) x| ^ 2 *
              |Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α))|
          = |Real.besselJ ((p + 1 : ℕ) : ℝ) x| *
              (|Real.besselJ ((p + 1 : ℕ) : ℝ) x| *
                |Real.sinc (((p + 1 : ℕ) : ℝ) * (Real.pi - α))|) := by ring
        _ ≤ |Real.besselJ ((p + 1 : ℕ) : ℝ) x| * (1 * 1) := by
            gcongr
            · exact Real.abs_besselJ_natCast_le_one (p + 1) _
            · exact Real.abs_sinc_le_one _
        _ = |Real.besselJ ((p + 1 : ℕ) : ℝ) x| := by ring
  have hlim :
      ((Real.besselJ 0 x : ℂ) ^ 2) +
        2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) = 1 := by
    have hsum_sq := hasSum_two_mul_besselJ_succ_sq x
    have hcast :
        ((Real.besselJ 0 x : ℂ) ^ 2) +
          2 * ∑' p : ℕ, ((Real.besselJ ((p + 1 : ℕ) : ℝ) x : ℂ) ^ 2) =
        (((Real.besselJ 0 x ^ 2 +
          ∑' p : ℕ, 2 * Real.besselJ ((p + 1 : ℕ) : ℝ) x ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_tsum]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, tsum_mul_left]
    rw [hcast, hsum_sq.tsum_eq]
    norm_num
  rw [← hlim]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)

/-- **Small-$\|C\|$ target-dominance regime** (`\label{discussion7}`, line 517): when
$\|C\| < \frac{k \|\Lambda_{\mathrm{exact}}(\mathbf{r}_s)\|}{\#[\mathcal{J}(m)]}$, the target
signal dominates the origin artifact at $\mathbf{r}_s$. -/
theorem multiSource_target_dominates_of_norm_C_lt {k : ℝ} (hk : 0 < k) (P Q : ℝ)
    (missingCount : ℕ) (hmiss : 0 < missingCount) (C : ℂ) (α : ℝ)
    (r_s : EuclideanSpace ℝ (Fin 2)) (Λ_val : ℂ)
    (hC : ‖C‖ < k * ‖Λ_val‖ / (missingCount : ℝ)) :
    ‖multiSourceGamma k P Q missingCount C α r_s‖ < ‖Λ_val‖ := by
  have hm_pos : (0 : ℝ) < (missingCount : ℝ) := Nat.cast_pos.mpr hmiss
  calc ‖multiSourceGamma k P Q missingCount C α r_s‖
      ≤ ‖multiSourceGamma k P Q missingCount C α 0‖ :=
        norm_multiSourceGamma_le_at_zero hk P Q missingCount C α r_s
    _ = ‖C‖ * (missingCount : ℝ) / k := norm_multiSourceGamma_at_zero hk P Q missingCount C α
    _ < (k * ‖Λ_val‖ / (missingCount : ℝ)) * (missingCount : ℝ) / k := by
        gcongr
    _ = ‖Λ_val‖ := by field_simp [hk.ne', hm_pos.ne']

/-- **Large-$\|C\|$ origin-artifact dominance** (`\label{discussion7}`, line 519): when
$\|C\| > \frac{k \|\Lambda_{\mathrm{exact}}(\mathbf{r}_s)\|}{\#[\mathcal{J}(m)]}$, the origin peak
$\|\Gamma_{\mathrm{exact}}(\mathbf{0})\|$ exceeds $\|\Lambda_{\mathrm{exact}}(\mathbf{r}_s)\|$. -/
theorem multiSource_origin_dominates_of_norm_C_gt {k : ℝ} (hk : 0 < k) (P Q : ℝ)
    (missingCount : ℕ) (hmiss : 0 < missingCount) (C : ℂ) (α : ℝ) (Λ_val : ℂ)
    (hC : k * ‖Λ_val‖ / (missingCount : ℝ) < ‖C‖) :
    ‖Λ_val‖ < ‖multiSourceGamma k P Q missingCount C α 0‖ := by
  have hm_pos : (0 : ℝ) < (missingCount : ℝ) := Nat.cast_pos.mpr hmiss
  rw [norm_multiSourceGamma_at_zero hk]
  have hmul : k * ‖Λ_val‖ < ‖C‖ * (missingCount : ℝ) := (div_lt_iff₀ hm_pos).mp hC
  exact (lt_div_iff₀ hk).mpr (by linarith)

/-- **Optimality of zero conversion $C = 0$** (`\label{discussion7}`, line 522): when $C = 0$,
$\Lambda_{\mathrm{exact}}(\mathbf{r}) + \Gamma_{\mathrm{exact}}(\mathbf{r}) =
\Lambda_{\mathrm{exact}}(\mathbf{r})$. -/
theorem multiSourceLambda_add_multiSourceGamma_zero_C (k P Q : ℝ) (activeCount missingCount : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (O : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    multiSourceLambda k P Q activeCount D O α r +
        multiSourceGamma k P Q missingCount 0 α r =
      multiSourceLambda k P Q activeCount D O α r := by
  simp

end Papers.arxiv_2504_18036
