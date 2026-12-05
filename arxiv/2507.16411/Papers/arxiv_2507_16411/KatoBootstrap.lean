module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.KatoOperator
public import Papers.arxiv_2507_16411.LocalExistence

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Kato Regularity Bootstrap and $C_0$-Mild Solution Recovery

Establishes global mild solution predicates, $C_0 \cap L^p \hookrightarrow L^r$ embeddings and
$L^q$–$L^\infty$ interpolation bounds, the dispersion constant lower bound $1 \le C_n$, and the
finite-step $L^q \to C([0, T], C_0(\mathbf{H}_n))$ regularity bootstrap on the balanced line
$p_2 = \tilde{p}_2(\gamma, p_1)$ for general power-Lipschitz nonlinearities $f, g$
(`arXiv:2507.16411`, Section 3 `\label{sec3}` and Remark 1.1(c)).

## Main declarations

* `Papers.arxiv_2507_16411.IsGlobalGeneralMildSolution`: global generalized mild solution on
  $[0, \infty)$.
* `Papers.arxiv_2507_16411.memLp_of_memLp_of_zeroAtInfty`,
  `Papers.arxiv_2507_16411.eLpNorm_interpolation_of_zeroAtInfty`: $L^p \cap C_0 \hookrightarrow
  L^r$ embedding and quantitative interpolation bound.
* `Papers.arxiv_2507_16411.one_le_katoDispConst`: $1 \le \mathrm{katoDispConst}\,n\,hn$.
* `Papers.arxiv_2507_16411.exists_c0_mildSolution_of_kato_bound`: $L^\infty((0, T), L^q)$
  to $C([0, T], C_0(\mathbf{H}_n))$ bootstrap.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 3 (`\label{sec3}`, lines 518–546) & Remark 1.1(c) (line 228).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 1. Global Predicate, $C_0$–$L^p$ Embeddings, and Dispersion Lower Bound -/

section BootstrapPrelims

variable {n : ℕ}

/-- Global-in-time generalized mild solution $u \in C([0, \infty), C_0(\mathbf{H}_n, \mathbb{R}))$
of problem `\eqref{1}` for general power-Lipschitz nonlinearities $f, g$
(`FK22072025.tex`, Theorem 1.3 `\label{global1}` and Remark 1.1(c)). -/
@[expose] def IsGlobalGeneralMildSolution (hn : 1 ≤ n) {c₁ p₁ c₂ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (u : ℝ → C₀(HeisenbergGroupN n, ℝ)) : Prop :=
  ContinuousOn u (Ici 0) ∧ ∀ T > 0, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u

/-- Embedding $C_0(\mathbf{H}_n, \mathbb{R}) \cap L^p(\mathbf{H}_n) \hookrightarrow
L^r(\mathbf{H}_n)$ for $0 < p \le r < \infty$ (`FK22072025.tex`, line 518). -/
theorem memLp_of_memLp_of_zeroAtInfty (u : C₀(HeisenbergGroupN n, ℝ)) {p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r)
    (hu : MemLp (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal p) volume) :
    MemLp (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume := by
  have hr : 0 < r := hp.trans_le hpr
  let M : ℝ := ‖u‖ + 1; have hM : 0 < M := by dsimp [M]; positivity
  have hdom : Integrable (fun η : HeisenbergGroupN n ↦ M ^ (r - p) * |u η| ^ p) volume := by
    have hnorm := memLp_one_iff_integrable.mp
      (hu.norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hnorm.const_mul (M ^ (r - p))
  have hpt :
      ∀ η : HeisenbergGroupN n, ‖u η‖ₑ ^ r ≤ ENNReal.ofReal (M ^ (r - p) * |u η| ^ p) := by
    intro η
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (abs_nonneg (u η)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne', Real.zero_rpow hp.ne', mul_zero]
    · have hdiv_pos : 0 < |u η| / M := div_pos hpos hM
      have hdiv : |u η| / M ≤ 1 :=
        (div_le_one hM).mpr ((abs_zeroAtInfty_le_norm u η).trans (by dsimp [M]; linarith))
      have hpow := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv hpr
      calc |u η| ^ r = (|u η| / M) ^ r * M ^ r := by
            rw [Real.div_rpow (abs_nonneg _) hM.le,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM r).ne']
        _ ≤ (|u η| / M) ^ p * M ^ r :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hM.le r)
        _ = M ^ r * M ^ (-p) * |u η| ^ p := by
            rw [Real.div_rpow (abs_nonneg _) hM.le, Real.rpow_neg hM.le]; ring
        _ = M ^ (r - p) * |u η| ^ p := by
            rw [← Real.rpow_add hM, show r + -p = r - p by ring]
  have heLp : eLpNorm (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
    have hfin : ∫⁻ η, ENNReal.ofReal (M ^ (r - p) * |u η| ^ p) ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun η ↦
        mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg _) _))).mp
        hdom.hasFiniteIntegral
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lintegral_mono hpt).trans_lt hfin).ne
  exact heLp

/-- Quantitative Hölder interpolation $\|u\|_{L^r} \le \|u\|_{L^p}^{p / r} \|u\|_{C_0}^{1 - p / r}$
for $u \in C_0(\mathbf{H}_n, \mathbb{R}) \cap L^p(\mathbf{H}_n)$ and $0 < p \le r$. -/
theorem eLpNorm_interpolation_of_zeroAtInfty (u : C₀(HeisenbergGroupN n, ℝ)) {p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r)
    (hu : MemLp (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal p) volume) :
    (eLpNorm (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume).toReal ≤
      (eLpNorm (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal p) volume).toReal ^ (p / r) *
        ‖u‖ ^ (1 - p / r) := by
  have hr : 0 < r := hp.trans_le hpr
  have hrp : 0 ≤ r - p := sub_nonneg.mpr hpr
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖u η‖ₑ ^ r ≤ ENNReal.ofReal (‖u‖ ^ (r - p)) * ‖u η‖ₑ ^ p := by
    intro η
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg u) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (abs_nonneg (u η)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne', Real.zero_rpow hp.ne', mul_zero]
    · have hu_le := abs_zeroAtInfty_le_norm u η
      calc |u η| ^ r = |u η| ^ (r - p) * |u η| ^ p := by
            rw [← Real.rpow_add hpos, sub_add_cancel]
        _ ≤ ‖u‖ ^ (r - p) * |u η| ^ p :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hu_le hrp)
              (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_le : ∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ r ∂volume ≤
      ENNReal.ofReal (‖u‖ ^ (r - p)) * ∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ p ∂volume :=
    (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hr_eq : (eLpNorm (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) volume).toReal =
      ((∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ r ∂volume).toReal) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_rpow]
  have hp_eq : (eLpNorm (u : HeisenbergGroupN n → ℝ) (ENNReal.ofReal p) volume).toReal =
      ((∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ p ∂volume).toReal) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_rpow]
  have hfin_p : ∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ p ∂volume < ⊤ := by
    have hlt := hu.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hlt
    by_contra htop
    have h1 := top_le_iff.mp (not_lt.mp htop)
    rw [h1, ENNReal.top_rpow_of_pos (div_pos zero_lt_one hp)] at hlt
    exact (lt_self_iff_false ⊤).mp hlt
  have hreal : (∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ r ∂volume).toReal ≤
      ‖u‖ ^ (r - p) * (∫⁻ η : HeisenbergGroupN n, ‖u η‖ₑ ^ p ∂volume).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_p.ne) hint_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg u) _)] at this
  rw [hr_eq, hp_eq]
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (div_nonneg zero_le_one hr.le)
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg u) _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (norm_nonneg u), ← Real.rpow_mul ENNReal.toReal_nonneg,
    show (r - p) * (1 / r) = 1 - p / r by field_simp [hr.ne'],
    show (1 / p) * (p / r) = 1 / r by field_simp [hp.ne', hr.ne'], mul_comm]

/-- The dispersive $L^q \to L^r$ constant `katoDispConst n hn` is at least $1$. -/
theorem one_le_katoDispConst (n : ℕ) (hn : 1 ≤ n) : 1 ≤ katoDispConst n hn := by
  let B : Set (HeisenbergGroupN n) := closedBall 1 1
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBvol : volume B = unitKoranyiBallVol n := by
    simpa [B] using volume_closedBall_eq (1 : HeisenbergGroupN n) zero_le_one
  have hBpos : 0 < volume B := hBvol ▸ unitKoranyiBallVol_pos n
  have hBfin : volume B < ⊤ := hBvol ▸ unitKoranyiBallVol_lt_top n
  have h2_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨h2_ge⟩
  have hmem : MemLp (B.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal 2) volume :=
    memLp_indicator_const (ENNReal.ofReal 2) hBm.nullMeasurableSet 1 (Or.inr hBfin.ne)
  let φ : Lp ℝ (ENNReal.ofReal 2) (volume : Measure (HeisenbergGroupN n)) :=
    hmem.toLp (B.indicator fun _ ↦ (1 : ℝ))
  have hφ_pos : 0 < ‖φ‖ := by
    by_contra hle
    have h0 : φ = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hφ_zero : (φ : HeisenbergGroupN n → ℝ) =ᵐ[volume] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal 2) volume
    have hae : ∀ᵐ η ∂volume.restrict B, (0 : ℝ) = (1 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hφ_zero, ae_restrict_of_ae hmem.coeFn_toLp,
        ae_restrict_mem hBm] with η h1 h2 h3
      simpa [Pi.zero_apply, h3] using h1.symm.trans h2
    have hB0 : volume B = 0 := by
      rw [ae_iff, show {η : HeisenbergGroupN n | ¬((0 : ℝ) = 1)} = Set.univ from by ext; simp,
        Measure.restrict_apply_univ] at hae
      exact hae
    exact hBpos.ne' hB0
  have hcont : Continuous fun t : ℝ ↦ heisenbergHeatSemigroupLp n hn (ENNReal.ofReal 2) t φ :=
    continuous_heisenbergHeatSemigroupLp hn ENNReal.ofReal_ne_top φ
  have hlim : Tendsto (fun t : ℝ ↦ ‖heisenbergHeatSemigroupLp n hn (ENNReal.ofReal 2) t φ‖)
      (𝓝[>] 0) (𝓝 ‖φ‖) := by
    have h0 : heisenbergHeatSemigroupLp n hn (ENNReal.ofReal 2) 0 φ = φ := by
      rw [heisenbergHeatSemigroupLp_of_nonpos hn (ENNReal.ofReal 2) le_rfl]; rfl
    have hlim0 := (hcont.continuousAt (x := 0)).norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at hlim0
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖heisenbergHeatSemigroupLp n hn (ENNReal.ofReal 2) t φ‖ ≤ katoDispConst n hn * ‖φ‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have heq : heisenbergHeatSemigroupLp n hn (ENNReal.ofReal 2) t φ =
        heisenbergHeatSemigroupToLp hn (by norm_num : (1 : ℝ) ≤ 2) le_rfl t φ := by
      apply Lp.ext
      filter_upwards [coeFn_heisenbergHeatSemigroupLp hn t φ,
        coeFn_heisenbergHeatSemigroupToLp_of_pos hn (by norm_num : (1 : ℝ) ≤ 2) le_rfl ht φ]
        with η h1 h2
      rw [h1, h2]
    rw [heq]
    simpa using norm_heisenbergHeatSemigroupToLp_le hn (by norm_num : (1 : ℝ) ≤ 2) le_rfl ht φ
  have hle := le_of_tendsto hlim hbound
  conv_lhs at hle => rw [← one_mul ‖φ‖]
  exact le_of_mul_le_mul_right hle hφ_pos

end BootstrapPrelims

/-! ### 2. Measurability, $C_0$-Integral Continuity, and Compatibility Lemmas -/

section BootstrapHelpers

variable {n : ℕ}

private instance instSigmaFiniteVolume (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private lemma heisenbergHeatSemigroup_congr_ae_of_pos {t : ℝ} (ht : 0 < t)
    {f g : HeisenbergGroupN n → ℝ} (hfg : f =ᵐ[volume] g) (η : HeisenbergGroupN n) :
    heisenbergHeatSemigroup n t f η = heisenbergHeatSemigroup n t g η := by
  rw [heisenbergHeatSemigroup_of_pos ht f η, heisenbergHeatSemigroup_of_pos ht g η]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with ξ hξ; rw [hξ]

private lemma stronglyMeasurable_c0_semigroup_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ → E → F} {S : ℝ → F →L[ℝ] F} {C a : ℝ}
    (hadd : ∀ r, 0 < r → ∀ x y, T r (x + y) = T r x + T r y)
    (hsub : ∀ r, 0 < r → ∀ x y, T r x - T r y = T r (x - y))
    (hS_cont : ∀ ψ : F, Continuous (fun r : ℝ ↦ S r ψ))
    (hsemi : ∀ (c : E) {r h : ℝ}, 0 < r → 0 < h → T (r + h) c = S r (T h c))
    (hbdd : ∀ r, 0 < r → ∀ x, ‖T r x‖ ≤ C * r ^ (-a) * ‖x‖)
    {M : ℝ → E} (hM : StronglyMeasurable M) :
    StronglyMeasurable (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (M q.2) else 0) := by
  classical
  have hcont_pos : ∀ (c : E) {ε₀ : ℝ}, 0 < ε₀ →
      Continuous (fun z : ℝ ↦ S (max z ε₀ - ε₀ / 2) (T (ε₀ / 2) c)) := fun c ε₀ _ ↦
    (hS_cont (T (ε₀ / 2) c)).comp ((continuous_id.max continuous_const).sub continuous_const)
  have hsm_const : ∀ c : E,
      StronglyMeasurable (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) c else 0) := by
    intro c
    let g : ℕ → ℝ × ℝ → F := fun m q ↦
      let ε₀ : ℝ := 1 / ((m : ℝ) + 1)
      min (1 : ℝ) (max 0 (((m : ℝ) + 1) * (q.1 - q.2))) •
        S (max (q.1 - q.2) ε₀ - ε₀ / 2) (T (ε₀ / 2) c)
    have hg_sm : ∀ m : ℕ, StronglyMeasurable (g m) := fun m ↦
      (((continuous_const.min (continuous_const.max
        (continuous_const.mul (continuous_fst.sub continuous_snd)))).smul
        ((hcont_pos c (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).comp
          (continuous_fst.sub continuous_snd)))).stronglyMeasurable
    refine stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.mpr fun q ↦ ?_)
    by_cases hq : q.2 < q.1
    · simp only [hq, ↓reduceIte]
      have hts : 0 < q.1 - q.2 := sub_pos.mpr hq
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (q.1 - q.2))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hm1 : (1 : ℝ) < ((m : ℝ) + 1) * (q.1 - q.2) := by
        have hlt : 1 / (q.1 - q.2) < (m : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
        exact (div_lt_iff₀ hts).mp hlt
      let ε₀ : ℝ := 1 / ((m : ℝ) + 1)
      have hε₀ : 0 < ε₀ := by positivity
      have hlt_eps : ε₀ < q.1 - q.2 :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr
          (by linarith [mul_comm ((m : ℝ) + 1) (q.1 - q.2)])
      have hmin : min (1 : ℝ) (max 0 (((m : ℝ) + 1) * (q.1 - q.2))) = 1 :=
        min_eq_left (le_max_of_le_right hm1.le)
      have hmax : max (q.1 - q.2) ε₀ = q.1 - q.2 := max_eq_left hlt_eps.le
      dsimp only [g, ε₀] at hmin hmax ⊢
      rw [hmin, hmax, one_smul]
      conv_rhs => rw [show q.1 - q.2 = (q.1 - q.2 - (1 / ((m : ℝ) + 1)) / 2) +
        (1 / ((m : ℝ) + 1)) / 2 by ring]
      exact (hsemi c (by change (1 / ((m : ℝ) + 1)) < q.1 - q.2 at hlt_eps; linarith [hε₀])
        (half_pos hε₀)).symm
    · simp only [hq, ↓reduceIte]
      have heq0 : ∀ m : ℕ, g m q = 0 := fun m ↦ by
        have hm0 : ((m : ℝ) + 1) * (q.1 - q.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_lt.mp hq))
        simp [g, max_eq_left hm0]
      simp_rw [heq0]; exact tendsto_const_nhds
  have happrox : ∀ k : ℕ, StronglyMeasurable
      (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (hM.approx k q.2) else 0) := by
    intro k; induction hM.approx k using SimpleFunc.induction with
    | @const c s₀ hs₀ =>
      have heq : (fun q : ℝ × ℝ ↦
            if q.2 < q.1 then T (q.1 - q.2)
              ((SimpleFunc.piecewise s₀ hs₀ (SimpleFunc.const ℝ c)
                (SimpleFunc.const ℝ 0)) q.2)
            else 0) =
          (Prod.snd ⁻¹' s₀).piecewise (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) c else 0)
            (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) 0 else 0) := by
        funext q; by_cases hq : q.2 ∈ s₀ <;> simp [hq]
      rw [heq]; exact (hsm_const c).piecewise (measurable_snd hs₀) (hsm_const 0)
    | @add f₁ f₂ _ ih₁ ih₂ =>
      have heq : (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) ((f₁ + f₂) q.2) else 0) =
          (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (f₁ q.2) else 0) +
          (fun q : ℝ × ℝ ↦ if q.2 < q.1 then T (q.1 - q.2) (f₂ q.2) else 0) := by
        funext q; simp only [add_apply, Pi.add_apply]
        by_cases hq : q.2 < q.1 <;> simp [hq, hadd]
      rw [heq]; exact ih₁.add ih₂
  refine stronglyMeasurable_of_tendsto atTop happrox (tendsto_pi_nhds.mpr fun q ↦ ?_)
  by_cases hq : q.2 < q.1
  · simp only [hq, ↓reduceIte]; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hts : 0 < q.1 - q.2 := sub_pos.mpr hq
    have hlim := Tendsto.const_mul (C * (q.1 - q.2) ^ (-a))
      (tendsto_iff_norm_sub_tendsto_zero.mp (hM.tendsto_approx q.2))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [hsub _ hts]; exact hbdd _ hts _)
  · simp only [hq, ↓reduceIte]; exact tendsto_const_nhds

private lemma aestronglyMeasurable_heatC0_comp (hn : 1 ≤ n) {p T₁ t : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {g : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (HeisenbergGroupN n))}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo T₁ t))) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ if hs : s < t then
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp (g s)) (sub_pos.mpr hs)
      else 0) (volume.restrict (Ioo T₁ t)) := by
  obtain ⟨C, _, hdisp⟩ := exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le hn
  have hp_enn : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let T : ℝ → Lp ℝ (ENNReal.ofReal p) volume → C₀(HeisenbergGroupN n, ℝ) := fun r φ ↦
    if hr : 0 < r then heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp φ) hr else 0
  have hsm := (stronglyMeasurable_c0_semigroup_sub (T := T)
    (S := heisenbergHeatSemigroupZeroAtInfty n hn) (C := C)
    (a := ((homDimNat n : ℝ) / 2) * (1 / p))
    (fun r hr x y ↦ by
      simp only [T, hr, ↓reduceDIte]; ext η
      rw [add_apply, heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply]
      exact (heisenbergHeatSemigroup_congr_ae_of_pos hr (Lp.coeFn_add x y) η).trans
        (heisenbergHeatSemigroup_add_of_memLp hn hp_enn (Lp.memLp _) (Lp.memLp _) r η))
    (fun r hr x y ↦ by
      simp only [T, hr, ↓reduceDIte]; ext η
      rw [sub_apply, heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply]
      exact (heisenbergHeatSemigroup_sub_of_memLp hn hp_enn
        (Lp.memLp _) (Lp.memLp _) r η).symm.trans
        (heisenbergHeatSemigroup_congr_ae_of_pos hr (Lp.coeFn_sub x y) η).symm)
    (fun ψ ↦ continuous_heisenbergHeatSemigroupZeroAtInfty n hn ψ)
    (fun c {r₀ h₀} hr₀ hh₀ ↦ by
      simp only [T, add_pos hr₀ hh₀, hh₀, ↓reduceDIte]; ext η
      rw [heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupZeroAtInfty_apply]
      have hsub_ae : (heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp c) hh₀ :
          HeisenbergGroupN n → ℝ) =ᵐ[volume] heisenbergHeatSemigroup n h₀ c :=
        Eventually.of_forall fun ζ ↦ heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply _ _ _ _ ζ
      exact (heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn hp_enn
        (Lp.memLp c) hr₀.le hh₀.le η).symm.trans
        (heisenbergHeatSemigroup_congr_ae_of_pos hr₀ hsub_ae.symm η))
    (fun r hr x ↦ by
      simp only [T, hr, ↓reduceDIte]
      simpa [Lp.norm_def, neg_mul] using hdisp hp (Lp.memLp x) hr)
    hg_m.stronglyMeasurable_mk).comp_measurable ((measurable_const (a := t)).prodMk measurable_id)
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_m.ae_eq_mk] with s hs hmk
  dsimp only [Function.comp_apply, id_eq, T]
  simp only [hs.2, sub_pos.mpr hs.2, ↓reduceIte, ↓reduceDIte]
  ext η
  rw [heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
    heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply]
  exact heisenbergHeatSemigroup_congr_ae_of_pos (sub_pos.mpr hs.2)
    (by rw [hmk]) η

private lemma continuousOn_heatC0_integral (hn : 1 ≤ n) {p T₁ T : ℝ}
    (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (ha : ((homDimNat n : ℝ) / 2) * (1 / p) < 1)
    {g : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (HeisenbergGroupN n))}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo T₁ T)))
    {M : ℝ} (hM : 0 ≤ M) (hg_b : ∀ s ∈ Ioo T₁ T, ‖g s‖ ≤ M) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ s in Ioo T₁ t,
        if hs : s < t then
          heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp (g s)) (sub_pos.mpr hs)
        else 0)
      (Icc T₁ T) := by
  obtain ⟨C, _, hdisp⟩ := exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le hn
  let a : ℝ := ((homDimNat n : ℝ) / 2) * (1 / p); have h1a : 0 < 1 - a := sub_pos.mpr ha
  let F : ℝ → ℝ → C₀(HeisenbergGroupN n, ℝ) := fun t s ↦
    if hs : s < t then
      heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp (g s)) (sub_pos.mpr hs) else 0
  have hint_rpow : ∀ t ∈ Icc T₁ T, IntegrableOn (fun s ↦ (t - s) ^ (-a)) (Ioo T₁ t) := by
    intro t ht; rcases ht.1.eq_or_lt with rfl | ht_gt
    · simp
    · let L : ℝ := t - T₁; have hL : 0 < L := sub_pos.mpr ht_gt
      have h0 : IntegrableOn (fun s : ℝ ↦ (L - s) ^ (-a)) (Ioo 0 L) :=
        (integrableOn_Ioo_sub_rpow_mul_rpow (a := a) (b := 0) (t := L) ha zero_lt_one hL).congr_fun
          (fun _ _ ↦ by simp only [neg_zero, Real.rpow_zero, mul_one]) measurableSet_Ioo
      have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr h0).comp_sub_right T₁
      rw [zero_add, show L + T₁ = t by dsimp [L]; ring,
        intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1] at h1
      exact h1.congr_fun (fun s _ ↦ by dsimp [L]; ring_nf) measurableSet_Ioo
  have hmeas_F : ∀ t ∈ Icc T₁ T,
      AEStronglyMeasurable (fun s ↦ F t s) (volume.restrict (Ioo T₁ t)) :=
    fun t ht ↦ aestronglyMeasurable_heatC0_comp hn hp
      (hg_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hdom_F : ∀ {t b₁ b₂ : ℝ}, T₁ ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ t → t ≤ T →
      ∀ᵐ s ∂(volume.restrict (Ioo b₁ b₂)), ‖F t s‖ ≤ (C * M) * (t - s) ^ (-a) :=
    fun {t b₁ b₂} hb₁ _ hb₂t htT ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      have hst : s < t := hs.2.trans_le hb₂t; dsimp [F]; simp only [hst, ↓reduceDIte]
      refine (hdisp hp (Lp.memLp (g s)) (sub_pos.mpr hst)).trans ?_
      rw [← Lp.norm_def]; have hgs := hg_b s ⟨hb₁.trans_lt hs.1, hs.2.trans_le (hb₂t.trans htT)⟩
      dsimp only [a]; rw [neg_mul]
      calc C * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p))) * ‖g s‖
          ≤ C * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p))) * M := by gcongr
        _ = (C * M) * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p))) := by ring
  have hint_F : ∀ {t b₁ b₂ : ℝ}, T₁ ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ t → t ≤ T →
      IntegrableOn (fun s ↦ F t s) (Ioo b₁ b₂) := fun {t b₁ b₂} hb₁ hb₁₂ hb₂t htT ↦
    (((hint_rpow t ⟨hb₁.trans (hb₁₂.trans hb₂t), htT⟩).mono_set
      (Ioo_subset_Ioo hb₁ hb₂t)).const_mul (C * M)).mono'
      ((hmeas_F t ⟨hb₁.trans (hb₁₂.trans hb₂t), htT⟩).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo hb₁ hb₂t) le_rfl))
      (hdom_F hb₁ hb₁₂ hb₂t htT)
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  let K_b : ℝ := C * M + 1; have hKb : 0 < K_b := by dsimp [K_b]; positivity
  let δ_tail : ℝ := min 1 (((ε * (1 - a)) / (8 * K_b)) ^ ((1 - a)⁻¹))
  have hδ_tail : 0 < δ_tail := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have htail_bound : ∀ {t b₁ b₂ : ℝ}, T₁ ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ t → t ≤ T → b₂ - b₁ ≤ δ_tail →
      ‖∫ s in Ioo b₁ b₂, F t s‖ ≤ ε / 8 := by
    intro t b₁ b₂ hb₁ hb₁₂ hb₂t htT hlen
    rcases hb₁₂.eq_or_lt with rfl | hlt
    · simp; linarith
    · have hnorm_le : ‖∫ s in Ioo b₁ b₂, F t s‖ ≤
          (C * M) * ∫ s in Ioo b₁ b₂, (t - s) ^ (-a) := by
        rw [← integral_const_mul]
        exact norm_integral_le_of_norm_le
          (((hint_rpow t ⟨hb₁.trans (hb₁₂.trans hb₂t), htT⟩).mono_set
            (Ioo_subset_Ioo hb₁ hb₂t)).const_mul (C * M))
          (hdom_F hb₁ hb₁₂ hb₂t htT)
      have hint_val : ∫ s in Ioo b₁ b₂, (t - s) ^ (-a) ≤ (b₂ - b₁) ^ (1 - a) / (1 - a) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-a)) t,
          integral_rpow (Or.inl (by linarith : -1 < -a)), show -a + 1 = 1 - a by ring]
        refine div_le_div_of_nonneg_right ?_ h1a.le
        have ha_pos : 0 ≤ a := mul_nonneg (by positivity) (div_nonneg zero_le_one (by linarith))
        have hsub := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hb₂t) (sub_nonneg.mpr hlt.le)
          h1a.le (by linarith : 1 - a ≤ 1)
        rw [show t - b₂ + (b₂ - b₁) = t - b₁ by ring] at hsub
        linarith
      have hpow : (b₂ - b₁) ^ (1 - a) ≤ (ε * (1 - a)) / (8 * K_b) :=
        (Real.rpow_le_rpow (sub_nonneg.mpr hb₁₂) hlen h1a.le).trans
          ((Real.rpow_le_rpow hδ_tail.le (min_le_right _ _) h1a.le).trans_eq
            (Real.rpow_inv_rpow (by positivity) h1a.ne'))
      have : C * M ≤ K_b := by dsimp [K_b]; linarith
      calc ‖∫ s in Ioo b₁ b₂, F t s‖ ≤ (C * M) * ((b₂ - b₁) ^ (1 - a) / (1 - a)) :=
            hnorm_le.trans (mul_le_mul_of_nonneg_left hint_val (by positivity))
        _ ≤ K_b * (((ε * (1 - a)) / (8 * K_b)) / (1 - a)) := by gcongr
        _ = ε / 8 := by field_simp [hKb.ne', h1a.ne']
  let τ_cut : ℝ := max T₁ (t₀ - δ_tail / 4)
  have ht₀_sub_τ : t₀ - τ_cut ≤ δ_tail / 4 := by
    have : t₀ - δ_tail / 4 ≤ τ_cut := le_max_right _ _; linarith
  rcases eq_or_lt_of_le (show T₁ ≤ τ_cut from le_max_left _ _) with hτ_eq | hT₁_lt_τ
  · refine ⟨δ_tail / 4, by positivity, fun t ht hd ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hd
    calc dist (∫ s in Ioo T₁ t, F t s) (∫ s in Ioo T₁ t₀, F t₀ s)
        ≤ ‖∫ s in Ioo T₁ t, F t s‖ + ‖∫ s in Ioo T₁ t₀, F t₀ s‖ := dist_le_norm_add_norm _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add
          (htail_bound le_rfl ht.1 le_rfl ht.2 (by linarith [hτ_eq ▸ ht₀_sub_τ]))
          (htail_bound le_rfl ht₀.1 le_rfl ht₀.2 (by linarith [hτ_eq ▸ ht₀_sub_τ]))
      _ < ε := by linarith
  · have hτ_val : τ_cut = t₀ - δ_tail / 4 :=
      max_eq_right (lt_of_not_ge fun h ↦ hT₁_lt_τ.ne' (max_eq_left h)).le
    have hτ_lt_t₀ : τ_cut < t₀ := by linarith
    let t_base : ℝ := (τ_cut + t₀) / 2
    have hτ_lt_tbase : τ_cut < t_base := by dsimp [t_base]; linarith
    have htbase_lt_t₀ : t_base < t₀ := by dsimp [t_base]; linarith
    have htbase_mem : t_base ∈ Icc T₁ T :=
      ⟨hT₁_lt_τ.le.trans hτ_lt_tbase.le, htbase_lt_t₀.le.trans ht₀.2⟩
    let ψ_base : C₀(HeisenbergGroupN n, ℝ) := ∫ s in Ioo T₁ τ_cut, F t_base s
    obtain ⟨δ₁, hδ₁, hψ_cont⟩ := Metric.continuousAt_iff.mp
      (((continuous_heisenbergHeatSemigroupZeroAtInfty n hn ψ_base).comp
        (continuous_id.sub (continuous_const (y := t_base)))).continuousAt (x := t₀))
        (ε / 2) (half_pos hε)
    let th : ℝ := (t₀ - τ_cut) / 2; have hth : 0 < th := half_pos (sub_pos.mpr hτ_lt_t₀)
    refine ⟨min (min th (δ_tail / 4)) δ₁, lt_min (lt_min hth (by positivity)) hδ₁,
      fun t ht hd ↦ ?_⟩
    rw [Real.dist_eq] at hd
    have hth_d : |t - t₀| < th := lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_left _ _))
    have hδt_d : |t - t₀| < δ_tail / 4 :=
      lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_right _ _))
    have hδ₁_d : |t - t₀| < δ₁ := lt_of_lt_of_le hd (min_le_right _ _)
    rw [abs_lt] at hth_d hδt_d
    have hτ_lt_t : τ_cut < t := by dsimp [th] at hth_d; linarith
    have htbase_lt_t : t_base < t := by dsimp [t_base, th] at hth_d ⊢; linarith
    have hsplit : ∀ r ∈ Icc T₁ T, τ_cut < r →
        (∫ s in Ioo T₁ r, F r s) =
          (∫ s in Ioo T₁ τ_cut, F r s) + ∫ s in Ioo τ_cut r, F r s := by
      intro r hr hτr
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hT₁_lt_τ.le.trans hτr.le),
        ← intervalIntegral.integral_of_le hT₁_lt_τ.le,
        ← intervalIntegral.integral_of_le hτr.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_lt_τ.le).mpr
          (hint_F le_rfl hT₁_lt_τ.le hτr.le hr.2))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτr.le).mpr
          (hint_F hT₁_lt_τ.le hτr.le le_rfl hr.2))).symm
    have hsem_eq : ∀ r ∈ Icc T₁ T, t_base < r → (∫ s in Ioo T₁ τ_cut, F r s) =
        heisenbergHeatSemigroupZeroAtInfty n hn (r - t_base) ψ_base := by
      intro r _ htr
      rw [← (heisenbergHeatSemigroupZeroAtInfty n hn (r - t_base)).integral_comp_comm
        (hint_F le_rfl hT₁_lt_τ.le hτ_lt_tbase.le htbase_mem.2)]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsb : s < t_base := hs.2.trans hτ_lt_tbase
      dsimp [F]; simp only [hsb.trans htr, hsb, ↓reduceDIte]; ext η
      rw [heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply,
        heisenbergHeatSemigroupZeroAtInfty_apply]
      have hsub_ae : (heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp (Lp.memLp (g s))
          (sub_pos.mpr hsb) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
          heisenbergHeatSemigroup n (t_base - s) (g s) :=
        Eventually.of_forall fun ζ ↦
          heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply hn hp (Lp.memLp (g s))
            (sub_pos.mpr hsb) ζ
      rw [heisenbergHeatSemigroup_congr_ae_of_pos (sub_pos.mpr htr) hsub_ae η,
        heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn
          (by simpa using ENNReal.ofReal_le_ofReal hp) (Lp.memLp (g s))
          (sub_nonneg.mpr htr.le) (sub_pos.mpr hsb).le η,
        show r - t_base + (t_base - s) = r - s by ring]
    have hhead_d : dist (∫ s in Ioo T₁ τ_cut, F t s) (∫ s in Ioo T₁ τ_cut, F t₀ s) < ε / 2 := by
      rw [hsem_eq t ht htbase_lt_t, hsem_eq t₀ ht₀ htbase_lt_t₀]
      exact hψ_cont (by rw [Real.dist_eq]; exact hδ₁_d)
    have hhead_n : ‖(∫ s in Ioo T₁ τ_cut, F t s) - ∫ s in Ioo T₁ τ_cut, F t₀ s‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hhead_d
    rw [hsplit t ht hτ_lt_t, hsplit t₀ ht₀ hτ_lt_t₀, dist_eq_norm]
    have htri : ‖((∫ s in Ioo T₁ τ_cut, F t s) + ∫ s in Ioo τ_cut t, F t s) -
          ((∫ s in Ioo T₁ τ_cut, F t₀ s) + ∫ s in Ioo τ_cut t₀, F t₀ s)‖ ≤
        ‖(∫ s in Ioo T₁ τ_cut, F t s) - ∫ s in Ioo T₁ τ_cut, F t₀ s‖ +
          ‖∫ s in Ioo τ_cut t, F t s‖ + ‖∫ s in Ioo τ_cut t₀, F t₀ s‖ := by
      rw [show ∀ a b c d : C₀(HeisenbergGroupN n, ℝ),
          (a + b) - (c + d) = (a - c) + b - d by intros; abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [htri, hhead_n,
      htail_bound hT₁_lt_τ.le hτ_lt_t.le le_rfl ht.2 (by linarith),
      htail_bound hT₁_lt_τ.le hτ_lt_t₀.le le_rfl ht₀.2 (by linarith)]

private lemma lp_setIntegral_clm (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ Γ : Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n)) →L[ℝ] ℝ,
      ∀ φ, Γ φ = ∫ η in A, φ η := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  have h_int : ∀ φ : Lp ℝ (ENNReal.ofReal r) volume,
      IntegrableOn (φ : HeisenbergGroupN n → ℝ) A volume :=
    fun φ ↦ MeasureTheory.MemLp.integrable hp1 ((Lp.memLp φ).restrict A)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ η in A, φ η
      map_add' := fun φ₁ φ₂ ↦
        (setIntegral_congr_ae hA ((Lp.coeFn_add φ₁ φ₂).mono fun _ h _ ↦ h)).trans
          (integral_add (h_int φ₁) (h_int φ₂))
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (setIntegral_congr_ae hA ((Lp.coeFn_smul c φ).mono fun _ h _ ↦ h)).trans
          (by simpa using integral_smul c (φ : HeisenbergGroupN n → ℝ)) }
    ((volume A).toReal ^ (1 - 1 / r)) fun φ ↦ ?_, fun _ ↦ rfl⟩
  rw [Real.norm_eq_abs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := (φ : HeisenbergGroupN n → ℝ))
    (μ := volume.restrict A) hp1 zero_lt_one
  have hexp_nn : 0 ≤ 1 - 1 / r := by linarith [one_div_le_one_div_of_le zero_lt_one hr]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (Lp.eLpNorm_ne_top φ) (eLpNorm_mono_measure _ Measure.restrict_le_self))
    (ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr₀.le]; exact hexp_nn)
      (by simpa using hA_fin.ne))) h1
  have h_lhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal =
      ∫ η in A, ‖φ η‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · exact (integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ).restrict).symm
    · exact (Lp.aestronglyMeasurable φ).restrict
  have h_rhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) (volume.restrict A) *
      (volume.restrict A) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal ≤
      (volume A).toReal ^ (1 - 1 / r) * ‖φ‖ := by
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      ENNReal.toReal_ofReal hr₀.le, ENNReal.toReal_mul, ENNReal.toReal_rpow]
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc |∫ η in A, φ η| ≤ ∫ η in A, ‖φ η‖ :=
        norm_integral_le_integral_norm (fun η ↦ (φ : HeisenbergGroupN n → ℝ) η)
    _ = (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal := h_lhs.symm
    _ ≤ _ := h2.trans h_rhs

/-- Compatibility of set integrals between $C_0(\mathbf{H}_n, \mathbb{R})$ and
$L^r(\mathbf{H}_n)$ paths agreeing a.e. at each time. -/
theorem ae_eq_setIntegral_c0_lp {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    {E : Set ℝ} (hE : MeasurableSet E)
    {a : ℝ → C₀(HeisenbergGroupN n, ℝ)} (ha : IntegrableOn a E)
    {b : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n))}
    (hb : IntegrableOn b E)
    (hab : ∀ s ∈ E, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in E, a s : C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      (∫ s in E, b s : Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n))) := by
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have h_c0_int : ∀ (A : Set (HeisenbergGroupN n)), MeasurableSet A → volume A < ⊤ →
      ∀ ψ : C₀(HeisenbergGroupN n, ℝ), IntegrableOn (ψ : HeisenbergGroupN n → ℝ) A volume := by
    intro A hA hA_fin ψ; have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
    exact (integrableOn_const (hs := hA_fin.ne) (C := ‖ψ‖)).mono'
      ψ.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem hA fun η _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_zeroAtInfty_le_norm ψ η)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A hA hA_fin ↦ h_c0_int A hA hA_fin _)
    (fun A _ hA_fin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      exact MeasureTheory.MemLp.integrable hp1 ((Lp.memLp _).restrict A))
    fun A hA hA_fin ↦ ?_
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  let Λ : C₀(HeisenbergGroupN n, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ η in A, ψ η
      map_add' := fun ψ₁ ψ₂ ↦ integral_add (h_c0_int A hA hA_fin ψ₁) (h_c0_int A hA hA_fin ψ₂)
      map_smul' := fun c ψ ↦ by simpa using integral_smul c (ψ : HeisenbergGroupN n → ℝ) }
    (volume A).toReal fun ψ ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ η in A, ψ η| ≤ ∫ _ in A, ‖ψ‖ :=
            norm_integral_le_of_norm_le (integrableOn_const (hs := hA_fin.ne) (C := ‖ψ‖))
              (ae_restrict_of_forall_mem hA fun η _ ↦ by
                rw [Real.norm_eq_abs]; exact abs_zeroAtInfty_le_norm ψ η)
        _ = (volume A).toReal * ‖ψ‖ := by simp [Measure.real]
  obtain ⟨Γ, hΓ⟩ := lp_setIntegral_clm A hA hA_fin hr
  calc (∫ η in A, ((∫ s in E, a s : C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) η)
      = Λ (∫ s in E, a s) := rfl
    _ = ∫ s in E, Λ (a s) := (Λ.integral_comp_comm ha).symm
    _ = ∫ s in E, Γ (b s) := setIntegral_congr_fun hE fun s hs ↦ by
        rw [hΓ]; dsimp [Λ, LinearMap.mkContinuous_apply]
        exact setIntegral_congr_ae hA ((hab s hs).mono fun _ h _ ↦ h)
    _ = Γ (∫ s in E, b s) := Γ.integral_comp_comm hb
    _ = ∫ η in A, (∫ s in E, b s : Lp ℝ (ENNReal.ofReal r) volume) η := hΓ _

/-- Compatibility of set integrals between $L^{r_1}(\mathbf{H}_n)$ and
$L^{r_2}(\mathbf{H}_n)$ paths agreeing a.e. at each time. -/
theorem ae_eq_setIntegral_lp_lp {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    [Fact (1 ≤ ENNReal.ofReal r₁)] [Fact (1 ≤ ENNReal.ofReal r₂)]
    {E : Set ℝ} (hE : MeasurableSet E)
    {a : ℝ → Lp ℝ (ENNReal.ofReal r₁) (volume : Measure (HeisenbergGroupN n))}
    (ha : IntegrableOn a E)
    {b : ℝ → Lp ℝ (ENNReal.ofReal r₂) (volume : Measure (HeisenbergGroupN n))}
    (hb : IntegrableOn b E)
    (hab : ∀ s ∈ E, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in E, a s : Lp ℝ (ENNReal.ofReal r₁) volume) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      (∫ s in E, b s : Lp ℝ (ENNReal.ofReal r₂) volume) := by
  have hp1 : 1 ≤ ENNReal.ofReal r₁ := by simpa using ENNReal.ofReal_le_ofReal hr₁
  have hp2 : 1 ≤ ENNReal.ofReal r₂ := by simpa using ENNReal.ofReal_le_ofReal hr₂
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hA_fin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      exact MeasureTheory.MemLp.integrable hp1 ((Lp.memLp _).restrict A))
    (fun A _ hA_fin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      exact MeasureTheory.MemLp.integrable hp2 ((Lp.memLp _).restrict A))
    fun A hA hA_fin ↦ ?_
  obtain ⟨Γ₁, hΓ₁⟩ := lp_setIntegral_clm A hA hA_fin hr₁
  obtain ⟨Γ₂, hΓ₂⟩ := lp_setIntegral_clm A hA hA_fin hr₂
  calc (∫ η in A, ((∫ s in E, a s : Lp ℝ (ENNReal.ofReal r₁) volume) :
        HeisenbergGroupN n → ℝ) η)
      = Γ₁ (∫ s in E, a s) := (hΓ₁ _).symm
    _ = ∫ s in E, Γ₁ (a s) := (Γ₁.integral_comp_comm ha).symm
    _ = ∫ s in E, Γ₂ (b s) := setIntegral_congr_fun hE fun s hs ↦ by
        rw [hΓ₁, hΓ₂]; exact setIntegral_congr_ae hA ((hab s hs).mono fun _ h _ ↦ h)
    _ = Γ₂ (∫ s in E, b s) := Γ₂.integral_comp_comm hb
    _ = ∫ η in A, ((∫ s in E, b s : Lp ℝ (ENNReal.ofReal r₂) volume) :
        HeisenbergGroupN n → ℝ) η := hΓ₂ _

/-- Compatibility of interval/set integrals between $C_0$ and $L^r$ paths on $[0, \tau]$. -/
theorem ae_eq_intervalIntegral_c0_lp {r τ : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
    (hτ : 0 ≤ τ)
    {a : ℝ → C₀(HeisenbergGroupN n, ℝ)} (ha : IntervalIntegrable a volume 0 τ)
    {b : ℝ → Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n))}
    (hb : IntegrableOn b (Ioo 0 τ))
    (hab : ∀ s ∈ Ioo 0 τ, (a s : HeisenbergGroupN n → ℝ) =ᵐ[volume] b s) :
    ((∫ s in (0 : ℝ)..τ, a s : C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      (∫ s in Ioo 0 τ, b s : Lp ℝ (ENNReal.ofReal r) (volume : Measure (HeisenbergGroupN n))) := by
  rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]
  exact ae_eq_setIntegral_c0_lp hr measurableSet_Ioo
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ).mp ha) hb hab

private lemma aestronglyMeasurable_lp_duhamel (hn : 1 ≤ n) {p_src r T : ℝ}
    (hp_s : 1 ≤ p_src) (hp_sle : p_src ≤ r)
    [Fact (1 ≤ ENNReal.ofReal p_src)] [Fact (1 ≤ ENNReal.ofReal r)]
    {src : ℝ → Lp ℝ (ENNReal.ofReal p_src) (volume : Measure (HeisenbergGroupN n))}
    (hsrc_m : AEStronglyMeasurable src (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s))
      (volume.restrict (Ioo 0 T)) := by
  classical
  have hF_sm : StronglyMeasurable
      (fun q : ℝ × ℝ ↦ if q.2 ∈ Ioo 0 T then
        (if q.2 < q.1 then
          heisenbergHeatSemigroupToLp hn hp_s hp_sle (q.1 - q.2) (hsrc_m.mk _ q.2)
        else 0) else 0) :=
    StronglyMeasurable.ite (measurable_snd (measurableSet_Ioo (a := (0 : ℝ)) (b := T)))
      (stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn hp_s hp_sle
        hsrc_m.stronglyMeasurable_mk)
      (stronglyMeasurable_const (b := (0 : Lp ℝ (ENNReal.ofReal r) volume)))
  refine (hF_sm.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have hset : Ioo 0 T ∩ Iio t = Ioo 0 t :=
    Subset.antisymm (fun _ h ↦ ⟨h.1.1, h.2⟩) (fun _ h ↦ ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩)
  have hcongr : ∫ s in Ioo 0 t,
      heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (hsrc_m.mk _ s) =
      ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s) :=
    setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp
        ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hsrc_m.ae_eq_mk).mono
          fun _ hmk ↦ by rw [hmk]))
  dsimp only
  rw [← hcongr, ← hset, ← integral_indicator (measurableSet_Ioo.inter measurableSet_Iio)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Set.indicator]
  by_cases hs : s ∈ Ioo 0 T <;> by_cases hst : s < t <;> simp [hs, hst]

private lemma integrableOn_lp_duhamel_of_bound (hn : 1 ≤ n) {p_src r T : ℝ}
    (hp_s : 1 ≤ p_src) (hp_sle : p_src ≤ r)
    [Fact (1 ≤ ENNReal.ofReal p_src)] [Fact (1 ≤ ENNReal.ofReal r)]
    (hb_lt : ((homDimNat n : ℝ) / 2) * (1 / p_src - 1 / r) < 1)
    {src : ℝ → Lp ℝ (ENNReal.ofReal p_src) (volume : Measure (HeisenbergGroupN n))}
    (hsrc_m : AEStronglyMeasurable src (volume.restrict (Ioo 0 T)))
    {B_s : ℝ} (_hB_s : 0 ≤ B_s) (hsrc_b : ∀ s ∈ Ioo 0 T, ‖src s‖ ≤ B_s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (fun s ↦ heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s)) (Ioo 0 t) ∧
    ‖∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s)‖ ≤
      katoDispConst n hn * B_s *
        (T ^ (1 - ((homDimNat n : ℝ) / 2) * (1 / p_src - 1 / r)) /
          (1 - ((homDimNat n : ℝ) / 2) * (1 / p_src - 1 / r))) := by
  let b : ℝ := ((homDimNat n : ℝ) / 2) * (1 / p_src - 1 / r); let D := katoDispConst n hn
  have hD : 0 < D := katoDispConst_pos n hn
  have hdom : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-b) * (D * B_s)) (Ioo 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
    exact integrableOn_Ioc_sub_rpow_const hb_lt ht.1.le
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      ‖heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s)‖ ≤
        (t - s) ^ (-b) * (D * B_s) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      have h1 := norm_heisenbergHeatSemigroupToLp_le hn hp_s hp_sle (sub_pos.mpr hs.2) (src s)
      have h2 := hsrc_b s ⟨hs.1, hs.2.trans ht.2⟩
      have hpow_nn : 0 ≤ (t - s) ^ (-b) := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-b)
      dsimp only [D, b] at hpow_nn ⊢; rw [neg_mul] at h1
      calc ‖heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s)‖
          ≤ katoDispConst n hn * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p_src - 1 / r))) *
              ‖src s‖ := h1
        _ ≤ katoDispConst n hn * (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p_src - 1 / r))) *
              B_s := by gcongr
        _ = (t - s) ^ (-(↑(homDimNat n) / 2 * (1 / p_src - 1 / r))) *
              (katoDispConst n hn * B_s) := by ring
  refine ⟨hdom.mono'
    (aestronglyMeasurable_heisenbergHeatSemigroupToLp_comp hn hp_s hp_sle
      (Ioo_subset_Ioo_right ht.2.le) hsrc_m) hpt, ?_⟩
  calc ‖∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hp_s hp_sle (t - s) (src s)‖
      ≤ ∫ s in Ioo 0 t, (t - s) ^ (-b) * (D * B_s) := norm_integral_le_of_norm_le hdom hpt
    _ = (D * B_s) * (t ^ (1 - b) / (1 - b)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
          intervalIntegral_sub_rpow_const_of_le hb_lt ht.1.le, sub_zero]
    _ ≤ D * B_s * (T ^ (1 - b) / (1 - b)) := by
        have htT : t ^ (1 - b) ≤ T ^ (1 - b) :=
          Real.rpow_le_rpow ht.1.le ht.2.le (sub_pos.mpr hb_lt).le
        gcongr

private lemma eq_of_ae_eq_continuous {f g : HeisenbergGroupN n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hae : f =ᵐ[volume] g) : f = g := by
  ext η; by_contra hne
  obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp (hf.sub hg) η |f η - g η| (abs_sub_pos.mpr hne)
  have hsub : Metric.ball η r ⊆ {ξ | f ξ ≠ g ξ} := fun ξ hξ hfg ↦ by
    have h1 := hball ξ hξ
    simp only [Real.dist_eq, Pi.sub_apply, hfg, sub_self, zero_sub, abs_neg] at h1
    linarith
  have hvol0 : volume (Metric.ball η r) = 0 := measure_mono_null hsub hae
  have hpos : 0 < volume (Metric.ball η r) := by
    have hcb : 0 < volume (Metric.closedBall η (r / 2)) := by
      rw [volume_closedBall_eq η (half_pos hr).le]
      exact ENNReal.mul_pos (unitKoranyiBallVol_pos n).ne'
        (ENNReal.ofReal_pos.mpr (pow_pos (half_pos hr) _)).ne'
    exact hcb.trans_le (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr)))
  exact hpos.ne' hvol0

private lemma lp_cast_boot {p q : ℝ} (hpq : p = q) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] {T M : ℝ}
    {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (HeisenbergGroupN n))}
    (hm : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    (hb : ∀ s ∈ Ioo 0 T, ‖u s‖ ≤ M) :
    ∃ v : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure (HeisenbergGroupN n)),
      AEStronglyMeasurable v (volume.restrict (Ioo 0 T)) ∧
      (∀ s ∈ Ioo 0 T, ‖v s‖ ≤ M) ∧
      ∀ s ∈ Ioo 0 T, (v s : HeisenbergGroupN n → ℝ) =ᵐ[volume] u s := by
  subst hpq; exact ⟨u, hm, hb, fun _ _ ↦ EventuallyEq.rfl⟩

end BootstrapHelpers

/-! ### 3. Regularity Bootstrap $L^\infty((0, T), L^q) \to C([0, T], C_0(\mathbf{H}_n))$ -/

section KatoC0Bootstrap

variable {n : ℕ}

/-- **Regularity bootstrap $L^\infty((0, T), L^q) \to C([0, T], C_0(\mathbf{H}_n))$**:
any measurable $L^q$-bounded mild solution on $(0, T)$ extends to a continuous $C_0(\mathbf{H}_n)$
generalized mild solution on $[0, T]$ (`FK22072025.tex`, lines 523–546). -/
theorem exists_c0_mildSolution_of_kato_bound (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)]
    [Fact (1 ≤ ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁)))]
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ)
      (ENNReal.ofReal (qScaled n γ p₁ (p2Tilde γ p₁))) volume)
    {T Mq : ℝ} (hT : 0 < T) (hMq : 0 ≤ Mq)
    {uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n))}
    (huQ_m : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 T)))
    (huQ_b : ∀ s ∈ Ioo 0 T, ‖uQ s‖ ≤ Mq)
    (huQ_fix : ∀ t ∈ Ioo 0 T,
      uQ t = heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
          (hu₀_qsc.toLp u₀) +
        (∫ s in Ioo 0 t, katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s).toLpQ) :
    ∃ w : ℝ → C₀(HeisenbergGroupN n, ℝ),
      IsGeneralMildSolutionOn hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ T w ∧
      ∀ t ∈ Ioo 0 T, (w t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t := by
  let p₂ := p2Tilde γ p₁; let qsc := qScaled n γ p₁ p₂; let Q : ℝ := homDimNat n
  have hQ_pos : 0 < Q := by dsimp [Q]; exact_mod_cast Nat.succ_pos _
  have hq_pos : 0 < kp.q := (zero_lt_one.trans kp.hqsc_one).trans kp.hqsc_lt_q
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans kp.hp₁_one
  have hp₂_pos : 0 < p₂ := zero_lt_one.trans kp.hp₂_one
  have hp₂_lt : p₂ < p₁ := p2Tilde_lt_self hγ₁ kp.hp₁_one
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hq_one : 1 ≤ kp.q := kp.hqsc_one.le.trans kp.hqsc_lt_q.le
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₁_div⟩
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₂_div⟩
  have hq_base : Q * (p₁ - 1) / (2 * kp.q) < 1 := by
    rw [div_lt_one (by positivity)]; dsimp [Q]
    linarith [(div_lt_iff₀ zero_lt_two).mp kp.hQp₁_lt_q]
  let θ_max : ℝ := (1 - Q * (p₁ - 1) / (2 * kp.q)) / (2 * Q)
  have hθ_max : 0 < θ_max := by dsimp [θ_max]; positivity
  let δ_inv : ℝ := min θ_max (1 / (2 * Q * p₁))
  have hδ_inv : 0 < δ_inv := lt_min hθ_max (by positivity)
  let invR : ℕ → ℝ := fun k ↦ max (1 / kp.q - (k : ℝ) * δ_inv) (min (1 / kp.q) (1 / (2 * Q * p₁)))
  let r : ℕ → ℝ := fun k ↦ (invR k)⁻¹
  have hinvR_bounds : ∀ k : ℕ, 0 < invR k ∧ invR k ≤ 1 / kp.q := fun k ↦
    ⟨lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (le_max_right _ _),
     max_le (sub_le_self _ (by positivity)) (min_le_left _ _)⟩
  have hr_ge_q : ∀ k : ℕ, kp.q ≤ r k := fun k ↦ by
    have hb := hinvR_bounds k
    have h1 : 1 / r k ≤ 1 / kp.q := by simpa [r] using hb.2
    exact (one_div_le_one_div (inv_pos.mpr hb.1) hq_pos).mp (by simpa [r] using h1)
  have hr_mono : ∀ k : ℕ, r k ≤ r (k + 1) := fun k ↦ by
    have hb1 := hinvR_bounds k; have hb2 := hinvR_bounds (k + 1)
    have hle : invR (k + 1) ≤ invR k := max_le
      (le_trans (sub_le_sub_left (by push_cast; linarith [hδ_inv.le]) _) (le_max_left _ _))
      (le_max_right _ _)
    exact (one_div_le_one_div (inv_pos.mpr hb2.1) (inv_pos.mpr hb1.1)).mp
      (by simpa [r] using hle)
  have hstep_disp : ∀ k : ℕ,
      (Q / 2) * (1 / (r k / p₁) - 1 / r (k + 1)) < 1 ∧
      (Q / 2) * (1 / (r k / p₂) - 1 / r (k + 1)) < 1 := by
    intro k; have hrk_pos : 0 < r k := hq_pos.trans_le (hr_ge_q k)
    have hdiff : 1 / r k - 1 / r (k + 1) ≤ θ_max := by
      rw [show 1 / r k - 1 / r (k + 1) = invR k - invR (k + 1) by simp [r]]
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have h1 : 1 / kp.q - (k : ℝ) * δ_inv ≤ invR (k + 1) + δ_inv := by
        have hle : 1 / kp.q - ((k + 1 : ℕ) : ℝ) * δ_inv ≤ invR (k + 1) :=
          le_max_left _ _
        rw [hk_cast] at hle; linarith
      have h2 : min (1 / kp.q) (1 / (2 * Q * p₁)) ≤ invR (k + 1) + δ_inv := by
        have hle : min (1 / kp.q) (1 / (2 * Q * p₁)) ≤ invR (k + 1) :=
          le_max_right _ _
        linarith
      have hmax := max_le h1 h2
      linarith [min_le_left θ_max (1 / (2 * Q * p₁))]
    have h1 : (Q / 2) * (1 / (r k / p₁) - 1 / r (k + 1)) < 1 := by
      have heq : (Q / 2) * (1 / (r k / p₁) - 1 / r (k + 1)) =
          Q * (p₁ - 1) / (2 * r k) + (Q / 2) * (1 / r k - 1 / r (k + 1)) := by
        field_simp [hrk_pos.ne', hp₁_pos.ne']; ring
      have hp₁_sub_nn : 0 ≤ p₁ - 1 := sub_nonneg.mpr kp.hp₁_one.le
      have hq_div : Q * (p₁ - 1) / (2 * r k) ≤ Q * (p₁ - 1) / (2 * kp.q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hr_ge_q k])
      rw [heq]; dsimp only [θ_max] at hdiff
      have hhalf : Q / 2 * (1 / r k - 1 / r (k + 1)) ≤ (1 - Q * (p₁ - 1) / (2 * kp.q)) / 4 := by
        calc Q / 2 * (1 / r k - 1 / r (k + 1))
            ≤ Q / 2 * ((1 - Q * (p₁ - 1) / (2 * kp.q)) / (2 * Q)) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = (1 - Q * (p₁ - 1) / (2 * kp.q)) / 4 := by field_simp [hQ_pos.ne']; ring
      linarith [hq_base]
    have h2 : (Q / 2) * (1 / (r k / p₂) - 1 / r (k + 1)) < 1 := by
      have hlt : 1 / (r k / p₂) - 1 / r (k + 1) < 1 / (r k / p₁) - 1 / r (k + 1) := by
        rw [one_div_div, one_div_div]; gcongr
      exact (mul_lt_mul_of_pos_left hlt (half_pos hQ_pos)).trans h1
    exact ⟨h1, h2⟩
  have hnl_bound : ∀ {r_e M_e : ℝ} (hq_e : p₁ ≤ r_e) (hM_e : 0 ≤ M_e)
      [Fact (1 ≤ ENNReal.ofReal r_e)] [Fact (1 ≤ ENNReal.ofReal (r_e / p₁))]
      {w_e : ℝ → Lp ℝ (ENNReal.ofReal r_e) (volume : Measure (HeisenbergGroupN n))},
      (∀ s ∈ Ioo 0 T, ‖w_e s‖ ≤ M_e) →
      ∀ s ∈ Ioo 0 T,
        ‖katoNonlocalSrcGeneral hf kp.hp₁_one hq_e hf₀ γ w_e s‖ ≤
          c₁ * (T ^ (1 - γ) / (1 - γ)) * M_e ^ p₁ := by
    intro r_e M_e hq_e hM_e _ _ w_e hw_b s hs
    rw [katoNonlocalSrcGeneral_eq hf kp.hp₁_one hq_e hf₀ γ w_e s]
    have hdom_τ : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (c₁ * M_e ^ p₁)) (Ioo 0 s) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
      exact integrableOn_Ioc_sub_rpow_const hγ₁ hs.1.le
    have hpt_τ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 s)),
        ‖((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf kp.hp₁_one hq_e hf₀ (w_e τ)‖ ≤
          (s - τ) ^ (-γ) * (c₁ * M_e ^ p₁) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
        refine mul_le_mul_of_nonneg_left
          ((norm_nemytskiiLpGeneral_le hf kp.hp₁_one hq_e hf₀ _).trans ?_)
          (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg (w_e τ)) (hw_b τ ⟨hτ.1, hτ.2.trans hs.2⟩) hp₁_pos.le)
          hf.1
    calc ‖∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf kp.hp₁_one hq_e hf₀ (w_e τ)‖
        ≤ ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * (c₁ * M_e ^ p₁) :=
          norm_integral_le_of_norm_le hdom_τ hpt_τ
      _ = (c₁ * M_e ^ p₁) * (s ^ (1 - γ) / (1 - γ)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le,
            intervalIntegral_sub_rpow_const_of_le hγ₁ hs.1.le, sub_zero]
      _ ≤ c₁ * (T ^ (1 - γ) / (1 - γ)) * M_e ^ p₁ := by
          have hsT : s ^ (1 - γ) ≤ T ^ (1 - γ) := Real.rpow_le_rpow hs.1.le hs.2.le h1γ.le
          have hc₁ : 0 ≤ c₁ := hf.1
          have hM_nn : 0 ≤ M_e ^ p₁ := Real.rpow_nonneg hM_e _
          calc (c₁ * M_e ^ p₁) * (s ^ (1 - γ) / (1 - γ))
              = c₁ * (s ^ (1 - γ) / (1 - γ)) * M_e ^ p₁ := by ring
            _ ≤ c₁ * (T ^ (1 - γ) / (1 - γ)) * M_e ^ p₁ := by gcongr
  have hnl_q_m := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ
    Ioo_subset_Ioi_self (fun _ hs ↦ Ioo_subset_Ioo_right hs.2.le) measurableSet_Ioo huQ_m
  have hloc_q_m := (continuous_nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le
    hg₀).comp_aestronglyMeasurable huQ_m
  have hq1_int_fn : ∀ t ∈ Ioo 0 T, IntegrableOn
      (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
        (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)) (Ioo 0 t) :=
    fun t ht ↦ (integrableOn_lp_duhamel_of_bound hn kp.hq₁_div kp.hq₁ kp.hbq₁_lt hnl_q_m
      (by have := hf.1; positivity) (hnl_bound _ hMq huQ_b) ht).1
  have hq2_int_fn : ∀ t ∈ Ioo 0 T, IntegrableOn
      (fun s ↦ heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
        (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))) (Ioo 0 t) :=
    fun t ht ↦ (integrableOn_lp_duhamel_of_bound hn kp.hq₂_div kp.hq₂ kp.hbq₂_lt hloc_q_m
      (by have := hg.1; positivity)
      (fun s hs ↦ (norm_nemytskiiLpGeneral_le hg kp.hp₂_one _ hg₀ _).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (huQ_b s hs) hp₂_pos.le) hg.1)) ht).1
  have huQ_split_fn : ∀ t ∈ Ioo 0 T, (uQ t : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      fun η ↦ (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
        (hu₀_qsc.toLp u₀) : HeisenbergGroupN n → ℝ) η +
        ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) η +
        ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) η := by
    intro t ht
    have hR_T : ∀ s ∈ Ioo 0 t, s ^ kp.β * ‖uQ s‖ ≤ T ^ kp.β * Mq := fun s hs ↦ by
      have hsT : s ^ kp.β ≤ T ^ kp.β :=
        Real.rpow_le_rpow hs.1.le (hs.2.trans ht.2).le kp.hβ_pos.le
      exact mul_le_mul hsT (huQ_b s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _)
        (Real.rpow_nonneg hT.le _)
    have hTM_nn : 0 ≤ T ^ kp.β * Mq := mul_nonneg (Real.rpow_nonneg hT.le _) hMq
    obtain ⟨hi_uQ, -, -, -⟩ := katoDuhamelGeneral_integrand_and_bounds hn hf hf₀ hg hg₀ hγ₁ kp
      hTM_nn hTM_nn ht.1
      (huQ_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
      (vQ := (0 : ℝ → Lp ℝ (ENNReal.ofReal kp.q) volume)) aestronglyMeasurable_const hR_T
      (fun _ _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact hTM_nn)
      (fun s hs ↦ by simpa only [Pi.zero_apply, sub_zero] using hR_T s hs)
    rw [huQ_fix t ht, ← KatoFiber.projQ_apply n kp.q qsc,
      ← (KatoFiber.projQ n kp.q qsc).integral_comp_comm hi_uQ]
    have hadd_i :
        (∫ s in Ioo 0 t, (KatoFiber.projQ n kp.q qsc)
          (katoDuhamelIntegrandGeneral hn hf hf₀ hg hg₀ kp uQ t s)) =
        (∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)) +
        (∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))) := by
      simp only [KatoFiber.projQ_apply, katoDuhamelIntegrandGeneral_toLpQ]
      exact integral_add (hq1_int_fn t ht) (hq2_int_fn t ht)
    let I₁ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
      (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s)
    let I₂ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
      (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s))
    rw [hadd_i]
    filter_upwards [Lp.coeFn_add (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
      (hu₀_qsc.toLp u₀)) (I₁ + I₂), Lp.coeFn_add I₁ I₂] with η h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply, add_assoc]
  let D := katoDispConst n hn; have hD : 0 < D := katoDispConst_pos n hn
  have hr_fact : ∀ k : ℕ, Fact (1 ≤ ENNReal.ofReal (r k)) := fun k ↦
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hq_one.trans (hr_ge_q k))⟩
  have hboot : ∀ k : ℕ, ∀ [Fact (1 ≤ ENNReal.ofReal (r k))],
      ∃ (uk : ℝ → Lp ℝ (ENNReal.ofReal (r k)) volume) (Mk : ℝ),
        0 ≤ Mk ∧ AEStronglyMeasurable uk (volume.restrict (Ioo 0 T)) ∧
        (∀ s ∈ Ioo 0 T, ‖uk s‖ ≤ Mk) ∧
        ∀ s ∈ Ioo 0 T, (uk s : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ s := by
    intro k; induction k with
    | zero =>
      intro _
      have hr0 : r 0 = kp.q := by simp [r, invR]
      obtain ⟨v, hv_m, hv_b, hv_ae⟩ := lp_cast_boot hr0.symm huQ_m huQ_b
      exact ⟨v, Mq, hMq, hv_m, hv_b, hv_ae⟩
    | succ k ih =>
      intro _
      have : Fact (1 ≤ ENNReal.ofReal (r k)) := hr_fact k
      obtain ⟨uk, Mk, hMk, huk_m, huk_b, huk_ae⟩ := ih
      have hrk_ge : kp.q ≤ r k := hr_ge_q k; have hrk1_ge : kp.q ≤ r (k + 1) := hr_ge_q (k + 1)
      have hrk_one : 1 ≤ r k := hq_one.trans hrk_ge
      have hrk1_one : 1 ≤ r (k + 1) := hq_one.trans hrk1_ge
      have hrk_p1 : 1 ≤ r k / p₁ := (one_le_div hp₁_pos).mpr (kp.hp₁_le_q.trans hrk_ge)
      have hrk_p2 : 1 ≤ r k / p₂ := (one_le_div hp₂_pos).mpr (kp.hp₂_lt_q.le.trans hrk_ge)
      have hrk_p1_le : r k / p₁ ≤ r (k + 1) :=
        (div_le_self (hq_pos.trans_le hrk_ge).le kp.hp₁_one.le).trans (hr_mono k)
      have hrk_p2_le : r k / p₂ ≤ r (k + 1) :=
        (div_le_self (hq_pos.trans_le hrk_ge).le kp.hp₂_one.le).trans (hr_mono k)
      have : Fact (1 ≤ ENNReal.ofReal (r k / p₁)) :=
        ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hrk_p1⟩
      have : Fact (1 ≤ ENNReal.ofReal (r k / p₂)) :=
        ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hrk_p2⟩
      have hu₀_rk1 : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal (r (k + 1))) volume :=
        memLp_of_memLp_of_zeroAtInfty u₀ (zero_lt_one.trans kp.hqsc_one)
          (kp.hqsc_lt_q.le.trans hrk1_ge) hu₀_qsc
      obtain ⟨hb₁_lt, hb₂_lt⟩ := hstep_disp k
      let C_nl_k : ℝ := c₁ * (T ^ (1 - γ) / (1 - γ)) * Mk ^ p₁
      let C_loc_k : ℝ := c₂ * Mk ^ p₂
      let uk1 : ℝ → Lp ℝ (ENNReal.ofReal (r (k + 1))) volume := fun t ↦
        heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀) +
        (∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p1 hrk_p1_le (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk_ge) hf₀ γ uk s)) +
        (∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p2 hrk_p2_le (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk_ge) hg₀ (uk s)))
      have hnl_m := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one
        (kp.hp₁_le_q.trans hrk_ge) hf₀ γ Ioo_subset_Ioi_self
        (fun _ hs ↦ Ioo_subset_Ioo_right hs.2.le) measurableSet_Ioo huk_m
      have hloc_m := (continuous_nemytskiiLpGeneral hg kp.hp₂_one
        (kp.hp₂_lt_q.le.trans hrk_ge) hg₀).comp_aestronglyMeasurable huk_m
      have h0_m : AEStronglyMeasurable
          (fun t : ℝ ↦ heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀))
          (volume.restrict (Ioo 0 T)) :=
        ((stronglyMeasurable_heisenbergHeatSemigroupToLp_sub_prod hn hrk1_one le_rfl
          (stronglyMeasurable_const (b := hu₀_rk1.toLp u₀))).comp_measurable
          (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by simp [ht.1])
      have h1_int := fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦ integrableOn_lp_duhamel_of_bound hn hrk_p1
        hrk_p1_le hb₁_lt hnl_m (by have := hf.1; positivity) (hnl_bound _ hMk huk_b) ht
      have h2_int := fun (t : ℝ) (ht : t ∈ Ioo 0 T) ↦ integrableOn_lp_duhamel_of_bound hn hrk_p2
        hrk_p2_le hb₂_lt hloc_m (by have := hg.1; positivity)
        (fun s hs ↦ (norm_nemytskiiLpGeneral_le hg kp.hp₂_one _ hg₀ _).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (huk_b s hs) hp₂_pos.le) hg.1)) ht
      let Mk1 : ℝ := D * ‖hu₀_rk1.toLp u₀‖ +
        D * C_nl_k * (T ^ (1 - ((Q / 2) * (1 / (r k / p₁) - 1 / r (k + 1)))) /
          (1 - ((Q / 2) * (1 / (r k / p₁) - 1 / r (k + 1))))) +
        D * C_loc_k * (T ^ (1 - ((Q / 2) * (1 / (r k / p₂) - 1 / r (k + 1)))) /
          (1 - ((Q / 2) * (1 / (r k / p₂) - 1 / r (k + 1)))))
      refine ⟨uk1, Mk1, by
        have := hf.1; have := hg.1; have := sub_pos.mpr hb₁_lt; have := sub_pos.mpr hb₂_lt
        dsimp [Mk1, C_nl_k, C_loc_k, Q]; positivity,
        (h0_m.add (aestronglyMeasurable_lp_duhamel hn hrk_p1 hrk_p1_le hnl_m)).add
          (aestronglyMeasurable_lp_duhamel hn hrk_p2 hrk_p2_le hloc_m),
        fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have h0_b : ‖heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀)‖ ≤
            D * ‖hu₀_rk1.toLp u₀‖ := by
          simpa using norm_heisenbergHeatSemigroupToLp_le hn hrk1_one le_rfl ht.1 (hu₀_rk1.toLp u₀)
        let I₁ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p1 hrk_p1_le (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk_ge) hf₀ γ uk s)
        let I₂ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p2 hrk_p2_le (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk_ge) hg₀ (uk s))
        calc ‖uk1 t‖ ≤ ‖heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀)‖ +
              ‖I₁‖ + ‖I₂‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ Mk1 := by
              have h1 := (h1_int t ht).2; have h2 := (h2_int t ht).2
              dsimp [Mk1, Q, D, I₁, I₂] at h1 h2 ⊢; linarith
      · have hq1_int := hq1_int_fn t ht; have hq2_int := hq2_int_fn t ht
        have huQ_split := huQ_split_fn t ht
        have hae0 : (heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀) :
            HeisenbergGroupN n → ℝ) =ᵐ[volume]
            (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
              (hu₀_qsc.toLp u₀) : HeisenbergGroupN n → ℝ) := by
          filter_upwards [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hrk1_one le_rfl ht.1 _,
            coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hqsc_one.le kp.hqsc_lt_q.le ht.1 _,
            heisenbergHeatSemigroup_congr_ae t (hu₀_rk1.coeFn_toLp),
            heisenbergHeatSemigroup_congr_ae t (hu₀_qsc.coeFn_toLp)] with η h1 h2 h3 h4
          rw [h1, h2, h3, h4]
        have hae_nem : ∀ {p_e : ℝ} {fn : ℝ → ℝ} {c_e : ℝ} (hfn : IsPowerLipschitz c_e p_e fn)
            (hp_e : 1 < p_e) (hfn₀ : fn 0 = 0) (hrk_pe : p_e ≤ r k) (hq_pe : p_e ≤ kp.q)
            (s : ℝ) (hs : s ∈ Ioo 0 T),
            (nemytskiiLpGeneral hfn hp_e hrk_pe hfn₀ (uk s) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
              (nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s) : HeisenbergGroupN n → ℝ) := by
          intro p_e fn c_e hfn hp_e hfn₀ hrk_pe hq_pe s hs
          filter_upwards [coeFn_nemytskiiLpGeneral hfn hp_e hrk_pe hfn₀ (uk s),
            coeFn_nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s), huk_ae s hs] with η h1 h2 h3
          rw [h1, h2, h3]
        have hae1 : ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p1 hrk_p1_le (t - s)
            (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk_ge) hf₀ γ uk s) :
            Lp ℝ (ENNReal.ofReal (r (k + 1))) volume) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
            ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
              (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s) :
              Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) := by
          refine ae_eq_setIntegral_lp_lp hrk1_one hq_one measurableSet_Ioo (h1_int t ht).1 hq1_int
            fun s hs ↦ ?_
          have hsub_s : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
          have hsrc_ae :
              (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk_ge) hf₀ γ uk s :
                HeisenbergGroupN n → ℝ) =ᵐ[volume]
              (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s :
                HeisenbergGroupN n → ℝ) := by
            rw [katoNonlocalSrcGeneral_eq, katoNonlocalSrcGeneral_eq]
            exact ae_eq_setIntegral_lp_lp hrk_p1 kp.hq₁_div measurableSet_Ioo
              (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hMk hs.1.le
                (huk_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
                fun τ hτ ↦ huk_b τ (hsub_s hτ))
              (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hMq hs.1.le
                (huQ_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
                fun τ hτ ↦ huQ_b τ (hsub_s hτ))
              fun τ hτ ↦ by
                filter_upwards [Lp.coeFn_smul ((s - τ) ^ (-γ))
                    (nemytskiiLpGeneral hf kp.hp₁_one _ hf₀ (uk τ)),
                  Lp.coeFn_smul ((s - τ) ^ (-γ))
                    (nemytskiiLpGeneral hf kp.hp₁_one _ hf₀ (uQ τ)),
                  hae_nem hf kp.hp₁_one hf₀ _ kp.hp₁_le_q τ (hsub_s hτ)] with η h1 h2 h3
                rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
          filter_upwards
            [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hrk_p1 hrk_p1_le (sub_pos.mpr hs.2) _,
            coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hq₁ (sub_pos.mpr hs.2) _,
            heisenbergHeatSemigroup_congr_ae (t - s) hsrc_ae] with η h1 h2 h3
          rw [h1, h2, h3]
        have hae2 : ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p2 hrk_p2_le (t - s)
            (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk_ge) hg₀ (uk s)) :
            Lp ℝ (ENNReal.ofReal (r (k + 1))) volume) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
            ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
              (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)) :
              Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) := by
          refine ae_eq_setIntegral_lp_lp hrk1_one hq_one measurableSet_Ioo (h2_int t ht).1 hq2_int
            fun s hs ↦ ?_
          filter_upwards
            [coeFn_heisenbergHeatSemigroupToLp_of_pos hn hrk_p2 hrk_p2_le (sub_pos.mpr hs.2) _,
            coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hq₂ (sub_pos.mpr hs.2) _,
            heisenbergHeatSemigroup_congr_ae (t - s)
              (hae_nem hg kp.hp₂_one hg₀ _ kp.hp₂_lt_q.le s ⟨hs.1, hs.2.trans ht.2⟩)]
            with η h1 h2 h3
          rw [h1, h2, h3]
        let J₀ := heisenbergHeatSemigroupToLp hn hrk1_one le_rfl t (hu₀_rk1.toLp u₀)
        let J₁ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p1 hrk_p1_le (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk_ge) hf₀ γ uk s)
        let J₂ := ∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn hrk_p2 hrk_p2_le (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk_ge) hg₀ (uk s))
        filter_upwards [Lp.coeFn_add (J₀ + J₁) J₂, Lp.coeFn_add J₀ J₁,
          huQ_split, hae0, hae1, hae2] with η hadd1 hadd2 huqs h0 h1 h2
        change ((J₀ + J₁) + J₂ : Lp ℝ (ENNReal.ofReal (r (k + 1))) volume) η = _
        rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, h0, h1, h2]; exact huqs.symm
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((1 / kp.q) / δ_inv)
  have hinv_k₀ : invR k₀ ≤ 1 / (Q * p₁) := by
    have hk_le : 1 / kp.q - (k₀ : ℝ) * δ_inv ≤ 0 := by
      have := (div_lt_iff₀ hδ_inv).mp hk₀; linarith
    refine max_le (by linarith [show (0 : ℝ) ≤ 1 / (Q * p₁) by positivity]) ?_
    refine (min_le_right _ _).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith [mul_pos hQ_pos hp₁_pos])
  have : Fact (1 ≤ ENNReal.ofReal (r k₀)) := hr_fact k₀
  obtain ⟨uk₀, Mk₀, hMk₀, huk₀_m, huk₀_b, huk₀_ae⟩ := hboot k₀
  have hrk₀_ge : kp.q ≤ r k₀ := hr_ge_q k₀
  have hrk₀_gt : Q * p₁ ≤ r k₀ := by
    have hb := (hinvR_bounds k₀).1
    have h1 : 1 / (Q * p₁) ≤ 1 / r k₀ ↔ r k₀ ≤ Q * p₁ := by
      exact one_div_le_one_div (mul_pos hQ_pos hp₁_pos) (hq_pos.trans_le hrk₀_ge)
    exact (one_div_le_one_div (inv_pos.mpr hb) (mul_pos hQ_pos hp₁_pos)).mp
      (by simpa [r] using hinv_k₀)
  have hrk₀_p1 : 1 ≤ r k₀ / p₁ := (one_le_div hp₁_pos).mpr (kp.hp₁_le_q.trans hrk₀_ge)
  have hrk₀_p2 : 1 ≤ r k₀ / p₂ := (one_le_div hp₂_pos).mpr (kp.hp₂_lt_q.le.trans hrk₀_ge)
  have : Fact (1 ≤ ENNReal.ofReal (r k₀ / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hrk₀_p1⟩
  have : Fact (1 ≤ ENNReal.ofReal (r k₀ / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hrk₀_p2⟩
  have hc0_p1 : (Q / 2) * (1 / (r k₀ / p₁)) < 1 := by
    rw [one_div_div]
    have heq : (Q / 2) * (p₁ / r k₀) = (Q * p₁) / (2 * r k₀) := by ring
    rw [heq, div_lt_one (by positivity)]; linarith [mul_pos hQ_pos hp₁_pos]
  have hc0_p2 : (Q / 2) * (1 / (r k₀ / p₂)) < 1 := by
    have hlt : 1 / (r k₀ / p₂) < 1 / (r k₀ / p₁) := by rw [one_div_div, one_div_div]; gcongr
    exact (mul_lt_mul_of_pos_left hlt (half_pos hQ_pos)).trans hc0_p1
  have hnl_m₀ := aestronglyMeasurable_katoNonlocalSrcGeneral hf kp.hp₁_one
    (kp.hp₁_le_q.trans hrk₀_ge) hf₀ γ Ioo_subset_Ioi_self
    (fun _ hs ↦ Ioo_subset_Ioo_right hs.2.le) measurableSet_Ioo huk₀_m
  have hloc_m₀ := (continuous_nemytskiiLpGeneral hg kp.hp₂_one
    (kp.hp₂_lt_q.le.trans hrk₀_ge) hg₀).comp_aestronglyMeasurable huk₀_m
  let w : ℝ → C₀(HeisenbergGroupN n, ℝ) := fun t ↦
    heisenbergHeatSemigroupZeroAtInfty n hn t u₀ +
    (∫ s in Ioo 0 t,
      if hs : s < t then heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hrk₀_p1
        (Lp.memLp (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk₀_ge) hf₀ γ uk₀ s))
        (sub_pos.mpr hs) else 0) +
    (∫ s in Ioo 0 t,
      if hs : s < t then heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hrk₀_p2
        (Lp.memLp (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk₀_ge) hg₀ (uk₀ s)))
        (sub_pos.mpr hs) else 0)
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn u₀).continuousOn.add
      (continuousOn_heatC0_integral hn hrk₀_p1 hc0_p1 hnl_m₀ (by have := hf.1; positivity)
        (hnl_bound _ hMk₀ huk₀_b))).add
      (continuousOn_heatC0_integral hn hrk₀_p2 hc0_p2 hloc_m₀ (by have := hg.1; positivity)
        (fun s hs ↦ (norm_nemytskiiLpGeneral_le hg kp.hp₂_one _ hg₀ _).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (huk₀_b s hs) hp₂_pos.le) hg.1)))
  have hw_ae : ∀ t ∈ Ioo 0 T, (w t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t := by
    intro t ht
    have hq1_int := hq1_int_fn t ht; have hq2_int := hq2_int_fn t ht
    have huQ_split := huQ_split_fn t ht
    have h_c0_int : ∀ {p_s : ℝ} (hp_s : 1 ≤ p_s) [Fact (1 ≤ ENNReal.ofReal p_s)]
        (hc_s : (Q / 2) * (1 / p_s) < 1)
        (src : ℝ → Lp ℝ (ENNReal.ofReal p_s) volume)
        (hsrc_m : AEStronglyMeasurable src (volume.restrict (Ioo 0 T)))
        {B_s : ℝ} (_hB_s : 0 ≤ B_s) (hsrc_b : ∀ s ∈ Ioo 0 T, ‖src s‖ ≤ B_s),
        IntegrableOn (fun s ↦ if hs : s < t then
          heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp_s (Lp.memLp (src s)) (sub_pos.mpr hs)
        else 0) (Ioo 0 t) := by
      intro p_s hp_s _ hc_s src hsrc_m B_s _ hsrc_b
      obtain ⟨C, hC_pos, hdisp⟩ := exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le hn
      let a_s : ℝ := (Q / 2) * (1 / p_s)
      have hdom_s : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a_s) * (C * B_s)) (Ioo 0 t) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
        exact integrableOn_Ioc_sub_rpow_const hc_s ht.1.le
      refine hdom_s.mono'
        (aestronglyMeasurable_heatC0_comp hn hp_s
          (hsrc_m.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      simp only [hs.2, ↓reduceDIte]
      refine (hdisp hp_s (Lp.memLp (src s)) (sub_pos.mpr hs.2)).trans ?_
      rw [← Lp.norm_def]; have hss := hsrc_b s ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [a_s]; rw [neg_mul]
      have hnonneg : 0 ≤ C * (t - s) ^ (-(Q / 2 * (1 / p_s))) :=
        mul_nonneg hC_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      calc C * (t - s) ^ (-(Q / 2 * (1 / p_s))) * ‖src s‖
          ≤ C * (t - s) ^ (-(Q / 2 * (1 / p_s))) * B_s :=
            mul_le_mul_of_nonneg_left hss hnonneg
        _ = (t - s) ^ (-(Q / 2 * (1 / p_s))) * (C * B_s) := by ring
    have hc0_int1 := h_c0_int hrk₀_p1 hc0_p1 _ hnl_m₀ (by have := hf.1; positivity)
      (hnl_bound _ hMk₀ huk₀_b)
    have hc0_int2 := h_c0_int hrk₀_p2 hc0_p2 _ hloc_m₀ (by have := hg.1; positivity)
      (fun s hs ↦ (norm_nemytskiiLpGeneral_le hg kp.hp₂_one _ hg₀ _).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (huk₀_b s hs) hp₂_pos.le) hg.1))
    have hae_nem : ∀ {p_e : ℝ} {fn : ℝ → ℝ} {c_e : ℝ} (hfn : IsPowerLipschitz c_e p_e fn)
        (hp_e : 1 < p_e) (hfn₀ : fn 0 = 0) (hrk_pe : p_e ≤ r k₀) (hq_pe : p_e ≤ kp.q)
        (s : ℝ) (hs : s ∈ Ioo 0 T),
        (nemytskiiLpGeneral hfn hp_e hrk_pe hfn₀ (uk₀ s) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
          (nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s) : HeisenbergGroupN n → ℝ) := by
      intro p_e fn c_e hfn hp_e hfn₀ hrk_pe hq_pe s hs
      filter_upwards [coeFn_nemytskiiLpGeneral hfn hp_e hrk_pe hfn₀ (uk₀ s),
        coeFn_nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s), huk₀_ae s hs] with η h1 h2 h3
      rw [h1, h2, h3]
    have hae0 : (heisenbergHeatSemigroupZeroAtInfty n hn t u₀ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
          (hu₀_qsc.toLp u₀) : HeisenbergGroupN n → ℝ) := by
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hqsc_one.le kp.hqsc_lt_q.le ht.1 _,
        heisenbergHeatSemigroup_congr_ae t hu₀_qsc.coeFn_toLp] with η h1 h2
      rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
    have hae1 : ((∫ s in Ioo 0 t, if hs : s < t then
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hrk₀_p1
          (Lp.memLp (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk₀_ge) hf₀ γ uk₀ s))
          (sub_pos.mpr hs) else 0 : C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₁_div kp.hq₁ (t - s)
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) := by
      refine ae_eq_setIntegral_c0_lp hq_one measurableSet_Ioo hc0_int1 hq1_int fun s hs ↦ ?_
      simp only [hs.2, ↓reduceDIte]
      have hsub_s : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
      have hsrc_ae :
          (katoNonlocalSrcGeneral hf kp.hp₁_one (kp.hp₁_le_q.trans hrk₀_ge) hf₀ γ uk₀ s :
            HeisenbergGroupN n → ℝ) =ᵐ[volume]
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s :
            HeisenbergGroupN n → ℝ) := by
        rw [katoNonlocalSrcGeneral_eq, katoNonlocalSrcGeneral_eq]
        exact ae_eq_setIntegral_lp_lp hrk₀_p1 kp.hq₁_div measurableSet_Ioo
          (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hMk₀ hs.1.le
            (huk₀_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
            fun τ hτ ↦ huk₀_b τ (hsub_s hτ))
          (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hMq hs.1.le
            (huQ_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
            fun τ hτ ↦ huQ_b τ (hsub_s hτ))
          fun τ hτ ↦ by
            filter_upwards [Lp.coeFn_smul ((s - τ) ^ (-γ))
                (nemytskiiLpGeneral hf kp.hp₁_one _ hf₀ (uk₀ τ)),
              Lp.coeFn_smul ((s - τ) ^ (-γ))
                (nemytskiiLpGeneral hf kp.hp₁_one _ hf₀ (uQ τ)),
              hae_nem hf kp.hp₁_one hf₀ _ kp.hp₁_le_q τ (hsub_s hτ)] with η h1 h2 h3
            rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3]
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hq₁ (sub_pos.mpr hs.2) _,
        heisenbergHeatSemigroup_congr_ae (t - s) hsrc_ae] with η h1 h2
      rw [heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply, h1, h2]
    have hae2 : ((∫ s in Ioo 0 t, if hs : s < t then
        heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hrk₀_p2
          (Lp.memLp (nemytskiiLpGeneral hg kp.hp₂_one (kp.hp₂_lt_q.le.trans hrk₀_ge) hg₀
            (uk₀ s))) (sub_pos.mpr hs) else 0 :
          C₀(HeisenbergGroupN n, ℝ)) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        ((∫ s in Ioo 0 t, heisenbergHeatSemigroupToLp hn kp.hq₂_div kp.hq₂ (t - s)
          (nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)) :
          Lp ℝ (ENNReal.ofReal kp.q) volume) : HeisenbergGroupN n → ℝ) := by
      refine ae_eq_setIntegral_c0_lp hq_one measurableSet_Ioo hc0_int2 hq2_int fun s hs ↦ ?_
      simp only [hs.2, ↓reduceDIte]
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hq₂ (sub_pos.mpr hs.2) _,
        heisenbergHeatSemigroup_congr_ae (t - s)
          (hae_nem hg kp.hp₂_one hg₀ _ kp.hp₂_lt_q.le s ⟨hs.1, hs.2.trans ht.2⟩)] with η h1 h2
      rw [heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply, h1, h2]
    filter_upwards [huQ_split, hae0, hae1, hae2] with η huqs h0 h1 h2
    dsimp [w]; rw [add_apply, add_apply, h0, h1, h2]
    exact huqs.symm
  have hduh_ioo : ∀ t ∈ Ioo 0 T,
      duhamelOperator hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ w t = w t := by
    intro t ht
    rw [duhamelOperator_def]; apply ZeroAtInftyContinuousMap.ext; intro η
    refine congrFun (eq_of_ae_eq_continuous (map_continuous _) (map_continuous _) ?_) η
    have hq1_int := hq1_int_fn t ht; have hq2_int := hq2_int_fn t ht
    have huQ_split := huQ_split_fn t ht
    have hd1_int : IntervalIntegrable (fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (memoryTerm hf kp.hp₁_one hf₀ γ w s)) volume 0 t :=
      intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht.1.le ht.2.le
        (continuousOn_memoryTerm hf kp.hp₁_one hf₀ hγ₁ hw_cont)
    have hd2_int : IntervalIntegrable (fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t - s)
        (hg.compZeroAtInfty kp.hp₂_one hg₀ (w s))) volume 0 t :=
      intervalIntegrable_heisenbergHeatSemigroupZeroAtInfty hn ht.1.le ht.2.le
        ((continuous_compZeroAtInfty' hg kp.hp₂_one hg₀).comp_continuousOn hw_cont)
    have hae_w_nem : ∀ {p_e : ℝ} {fn : ℝ → ℝ} {c_e : ℝ} (hfn : IsPowerLipschitz c_e p_e fn)
        (hp_e : 1 < p_e) (hfn₀ : fn 0 = 0) (hq_pe : p_e ≤ kp.q) (s : ℝ) (hs : s ∈ Ioo 0 T),
        ((hfn.compZeroAtInfty hp_e hfn₀ (w s) : C₀(HeisenbergGroupN n, ℝ)) :
          HeisenbergGroupN n → ℝ) =ᵐ[volume]
          (nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s) : HeisenbergGroupN n → ℝ) := by
      intro p_e fn c_e hfn hp_e hfn₀ hq_pe s hs
      filter_upwards [coeFn_nemytskiiLpGeneral hfn hp_e hq_pe hfn₀ (uQ s), hw_ae s hs] with
        η h1 h2
      change fn (w s η) = _; rw [h1, h2]
    have hae_d1 := ae_eq_intervalIntegral_c0_lp hq_one ht.1.le hd1_int hq1_int fun s hs ↦ by
      have hsub_s : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hs.2.trans ht.2).le
      have hmem_int := intervalIntegrable_memory_integrand hf kp.hp₁_one hf₀ hγ₁ hs.1.le
        (hs.2.trans ht.2).le hw_cont
      have hmem_ae : (memoryTerm hf kp.hp₁_one hf₀ γ w s : HeisenbergGroupN n → ℝ) =ᵐ[volume]
          (katoNonlocalSrcGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ γ uQ s :
            HeisenbergGroupN n → ℝ) := by
        rw [memoryTerm_def, katoNonlocalSrcGeneral_eq]
        exact ae_eq_intervalIntegral_c0_lp kp.hq₁_div hs.1.le hmem_int
          (katoNonlocalSrcGeneral_integrable_of_bound hf kp.hp₁_one _ hf₀ hγ₁ hMq hs.1.le
            (huQ_m.mono_measure (Measure.restrict_mono hsub_s le_rfl))
            fun τ hτ ↦ huQ_b τ (hsub_s hτ))
          fun τ hτ ↦ by
            filter_upwards [Lp.coeFn_smul ((s - τ) ^ (-γ))
                (nemytskiiLpGeneral hf kp.hp₁_one kp.hp₁_le_q hf₀ (uQ τ)),
              hae_w_nem hf kp.hp₁_one hf₀ kp.hp₁_le_q τ (hsub_s hτ)] with ξ h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul, ← h2]; rfl
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₁_div kp.hq₁ (sub_pos.mpr hs.2) _,
        heisenbergHeatSemigroup_congr_ae (t - s) hmem_ae] with ξ h1 h2
      rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
    have hae_d2 := ae_eq_intervalIntegral_c0_lp hq_one ht.1.le hd2_int hq2_int fun s hs ↦ by
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hq₂_div kp.hq₂ (sub_pos.mpr hs.2) _,
        heisenbergHeatSemigroup_congr_ae (t - s)
          (hae_w_nem hg kp.hp₂_one hg₀ kp.hp₂_lt_q.le s ⟨hs.1, hs.2.trans ht.2⟩)] with ξ h1 h2
      rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
    have hae0 : (heisenbergHeatSemigroupZeroAtInfty n hn t u₀ : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        (heisenbergHeatSemigroupToLp hn kp.hqsc_one.le kp.hqsc_lt_q.le t
          (hu₀_qsc.toLp u₀) : HeisenbergGroupN n → ℝ) := by
      filter_upwards
        [coeFn_heisenbergHeatSemigroupToLp_of_pos hn kp.hqsc_one.le kp.hqsc_lt_q.le ht.1 _,
        heisenbergHeatSemigroup_congr_ae t hu₀_qsc.coeFn_toLp] with ξ h1 h2
      rw [heisenbergHeatSemigroupZeroAtInfty_apply, h1, h2]
    filter_upwards [hae0, hae_d1, hae_d2, huQ_split, hw_ae t ht] with ξ h0 h1 h2 hq hwae
    change (heisenbergHeatSemigroupZeroAtInfty n hn t u₀ + _ + _ : C₀H n) ξ = w t ξ
    rw [add_apply, add_apply, h0, h1, h2, ← hq, ← hwae]
  refine ⟨w, ⟨hw_cont, fun t ht ↦ ?_⟩, hw_ae⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [w, duhamelOperator_def]
  · rcases ht.2.eq_or_lt with ht_eq | ht_lt
    · have hduh_cont : ContinuousOn
          (duhamelOperator hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ w) (Icc 0 T) :=
        continuousOn_duhamelOperator hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁ u₀ hw_cont
      have hne : (𝓝[Ioo 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      have hev : duhamelOperator hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ w =ᶠ[𝓝[Ioo 0 T] T]
          w := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hduh_ioo s hs
      rw [ht_eq]
      exact (tendsto_nhds_unique
        ((hduh_cont.continuousWithinAt ⟨hT.le, le_rfl⟩).mono_left
          (nhdsWithin_mono T Ioo_subset_Icc_self))
        (((hw_cont.continuousWithinAt ⟨hT.le, le_rfl⟩).mono_left
          (nhdsWithin_mono T Ioo_subset_Icc_self)).congr' hev.symm)).symm
    · exact (hduh_ioo t ⟨ht_pos, ht_lt⟩).symm

end KatoC0Bootstrap

end Papers.arxiv_2507_16411
