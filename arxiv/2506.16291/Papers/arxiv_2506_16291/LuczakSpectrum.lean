module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.ScalingEnvelopes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Łuczak-Type Dimension Estimates and Upper/Lower Fast Lyapunov Spectra

Formalization of Section 4 (`MR_FMWZ.tex`, lines 1303–1985) and Section 3.3 (`α = ∞`,
Theorem A(iii), lines 1197–1215) of Fang–Moreira–Wang–Zhang (`arXiv:2506.16291v1`).

## Main declarations

* `MarkovRenyiMap.upperProdSet`, `MarkovRenyiMap.lowerProdSet`: doubly-exponential product sets
  $\overline{D}(b, c)$ and $\underline{D}(b, c)$.
* `MarkovRenyiMap.luczak_jump_frequently`: Lemma 4.1, proving that every point of
  $\overline{D}(b, c)$ exhibits infinitely many super-power jumps
  $\Pi_{n+1}(x) > \max\{\Pi_n(x)^d, b^{d^{n+1}}\}$ for any $1 < d < c$.
* `MarkovRenyiMap.dimH_lowerProdSet_eq`, `MarkovRenyiMap.dimH_upperProdSet_eq`: Lemma 4.2,
  proving
  $\dim_{\mathrm{H}} \underline{D}(b, c) = \dim_{\mathrm{H}} \overline{D}(b, c) =
  1 / ((\gamma - 1) c + 1)$.
* `MarkovRenyiMap.dimH_coding_ge_doubly_exp_frequently`,
  `MarkovRenyiMap.dimH_coding_ge_doubly_exp_eventually`: unlabelled Łuczak-type corollary for
  doubly-exponential coding digits $a_n(x) \ge b^{c^n}$.
* `MarkovRenyiMap.upperExpProdSet`, `MarkovRenyiMap.dimH_upperExpProdSet`: Lemma 4.4,
  computing $\dim_{\mathrm{H}} \overline{F}(\psi)$ in terms
  of $b_\psi$.
* `MarkovRenyiMap.dimH_upperFastCodingLevelSet`, `MarkovRenyiMap.upperFastLyapunovSpectrum_pos`:
  Section 4.1 computation of $\dim_{\mathrm{H}} \overline{E}_\psi(\alpha)$ and
  $\overline{F}_\psi(\alpha)$ for $0 < \alpha \le \infty$.
* `MarkovRenyiMap.lowerExpProdSet`, `MarkovRenyiMap.dimH_lowerExpProdSet`: Lemma 4.5,
  computing $\dim_{\mathrm{H}} \underline{F}(\psi)$ in terms
  of $B_\psi$.
* `MarkovRenyiMap.dimH_lowerFastCodingLevelSet`, `MarkovRenyiMap.lowerFastLyapunovSpectrum_pos`:
  Section 4.2 computation of $\dim_{\mathrm{H}} \underline{E}_\psi(\alpha)$ and
  $\underline{F}_\psi(\alpha)$ for $0 < \alpha \le \infty$.
* `MarkovRenyiMap.fastCodingLevelSet_top_eq_lowerFastCodingLevelSet_top`,
  `MarkovRenyiMap.dimH_fastCodingLevelSet_top`, `MarkovRenyiMap.fastLyapunovSpectrum_top`:
  Section 3.3 ($\alpha = \infty$, Theorem A(iii)), proving
  $F_\psi(\infty) = \dim_{\mathrm{H}} E_\psi(\infty) = 1 / ((\gamma - 1) B_\psi + 1)$.

## Source correspondence

* Section 4 (`MR_FMWZ.tex`, L1325–1517): `upperProdSet`, `lowerProdSet`, `luczak_jump_frequently`,
  `dimH_lowerProdSet_eq`, `dimH_upperProdSet_eq`, `dimH_coding_ge_doubly_exp_frequently`,
  `dimH_coding_ge_doubly_exp_eventually`.
* Section 4.1 (`MR_FMWZ.tex`, L1524–1840): `upperExpProdSet`, `dimH_upperExpProdSet`,
  `dimH_upperFastCodingLevelSet`, `upperFastLyapunovSpectrum_pos`.
* Section 4.2 (`MR_FMWZ.tex`, L1842–1985): `lowerExpProdSet`, `dimH_lowerExpProdSet`,
  `dimH_lowerFastCodingLevelSet`, `lowerFastLyapunovSpectrum_pos`.
* Section 3.3 (`MR_FMWZ.tex`, L1197–1215): `fastCodingLevelSet_top_eq_lowerFastCodingLevelSet_top`,
  `dimH_fastCodingLevelSet_top`, `fastLyapunovSpectrum_top`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Elementary growth, tail-series, `EReal`, and spectrum limit helpers -/

private lemma quadratic_le_one_add_pow' {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) n
    have hpow : (1 + δ) ^ (n + 1) = (1 + δ) ^ n * (1 + δ) := pow_succ (1 + δ) n
    push_cast; nlinarith

private lemma tendsto_pow_div_nat_atTop' {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ q ^ n / (n : ℝ)) atTop atTop := by
  let δ : ℝ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨Nat.ceil (2 * max M 0 / δ ^ 2) + 2, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad : (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ q ^ n := by
    simpa [δ] using quadratic_le_one_add_pow' hδ.le n
  have hdiv : ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ q ^ n / (n : ℝ) := (le_div_iff₀ hn0).mpr (by linarith)
  have hceil : 2 * max M 0 / δ ^ 2 ≤ (n : ℝ) - 1 := by
    have hcast : (Nat.ceil (2 * max M 0 / δ ^ 2) + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (2 * max M 0 / δ ^ 2)]
  have hM : max M 0 ≤ ((n : ℝ) - 1) / 2 * δ ^ 2 := by
    linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mp hceil]
  exact (le_max_left M 0).trans (hM.trans hdiv)

private lemma half_pow_mul_two_pow (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

private lemma eventually_mul_pow_le_rpow_pow {A R b c₀ d : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hb : 1 < b) (hc₀ : 0 < c₀) (hd : 1 < d) :
    ∀ᶠ n : ℕ in atTop, A * R ^ n ≤ b ^ (c₀ * d ^ (n + 1)) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hc₀b : 0 < c₀ * Real.log b := mul_pos hc₀ (Real.log_pos hb)
  let K : ℝ := (max (Real.log A) 0 + max (Real.log R) 0) / (c₀ * Real.log b)
  have htend : Tendsto (fun n : ℕ ↦ d ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_pow_div_nat_atTop' hd).comp (tendsto_add_atTop_nat 1)
  filter_upwards [htend.eventually (Ici_mem_atTop K)] with n hn
  have hKmul : ((n + 1 : ℕ) : ℝ) * K ≤ d ^ (n + 1) := by
    linarith [(le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mp hn]
  have hlog_le : Real.log (A * R ^ n) ≤ Real.log (b ^ (c₀ * d ^ (n + 1))) := by
    rw [Real.log_mul hA.ne' (pow_pos hR n).ne', Real.log_pow, Real.log_rpow hb_pos]
    have hmul : ((n + 1 : ℕ) : ℝ) * (max (Real.log A) 0 + max (Real.log R) 0) ≤
        c₀ * d ^ (n + 1) * Real.log b := by
      have h1 := mul_le_mul_of_nonneg_right hKmul hc₀b.le
      have hsimp : ((n + 1 : ℕ) : ℝ) * K * (c₀ * Real.log b) =
          ((n + 1 : ℕ) : ℝ) * (max (Real.log A) 0 + max (Real.log R) 0) := by
        dsimp only [K]; field_simp [hc₀.ne', (Real.log_pos hb).ne']
      linarith
    have hA_le := le_max_left (Real.log A) 0
    have hR_le := le_max_left (Real.log R) 0
    have h0A := le_max_right (Real.log A) 0
    have h0R := le_max_right (Real.log R) 0
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [← Real.exp_log (mul_pos hA (pow_pos hR n)), ← Real.exp_log (Real.rpow_pos_of_pos hb_pos _)]
  exact Real.exp_le_exp.mpr hlog_le

private lemma rpow_succ_le_diff_rpow {γ : ℝ} (hγ : 1 < γ) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-γ) ≤
      ((m : ℝ) ^ (1 - γ) - ((m + 1 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hderiv : ∀ x ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - γ)) ((1 - γ) * x ^ (-γ)) x := fun x hx ↦ by
    simpa [sub_sub_cancel_left] using
      Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ (1 - γ)) hlt
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
  rw [(hderiv c (Ioo_subset_Icc_self hc)).deriv, hden, div_one] at hslope
  have hmono : ((m + 1 : ℕ) : ℝ) ^ (-γ) ≤ c ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc.1) hc.2.le (by linarith)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [le_div_iff₀' hγ1, show (m : ℝ) ^ (1 - γ) - ((m + 1 : ℕ) : ℝ) ^ (1 - γ) =
    (γ - 1) * c ^ (-γ) by linarith]
  exact mul_le_mul_of_nonneg_left hmono hγ1.le

private lemma sum_range_rpow_tail_le {γ : ℝ} (hγ : 1 < γ) {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((a + i + 1 : ℕ) : ℝ) ^ (-γ) ≤
      ((a : ℝ) ^ (1 - γ) - ((a + N : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := rpow_succ_le_diff_rpow hγ (m := a + N) (by omega)
    have hcast : ((a + (N + 1) : ℕ) : ℝ) = ((a + N + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    have hsub : ((a : ℝ) ^ (1 - γ) - ((a + N : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) +
        (((a + N : ℕ) : ℝ) ^ (1 - γ) - ((a + N + 1 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) =
        ((a : ℝ) ^ (1 - γ) - ((a + N + 1 : ℕ) : ℝ) ^ (1 - γ)) / (γ - 1) := by
      rw [← add_div]; ring_nf
    linarith

private lemma tsum_pnat_tail_rpow_le {γ T : ℝ} (hγ : 1 < γ) (hT : 1 ≤ T) :
    ∑' j : ℕ+, (if (⟨⌊T⌋₊ + 1, Nat.succ_pos _⟩ : ℕ+) ≤ j then
        ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-γ)) else 0) ≤
      ENNReal.ofReal ((2 ^ (γ - 1) / (γ - 1)) / T ^ (γ - 1)) := by
  set a : ℕ := ⌊T⌋₊
  set k₀ : ℕ+ := ⟨a + 1, Nat.succ_pos a⟩
  have ha1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast hT : ((1 : ℕ) : ℝ) ≤ T)
  have hT_pos : 0 < T := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hstep1 : ∑' j : ℕ+, (if k₀ ≤ j then ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-γ)) else 0) ≤
      ENNReal.ofReal ((a : ℝ) ^ (1 - γ) / (γ - 1)) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let N : ℕ := s.sup (fun j : ℕ+ ↦ (j : ℕ)) + 1
    let φ : ℕ → ℕ+ := fun i ↦ ⟨a + i + 1, Nat.succ_pos _⟩
    have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
      have hv := congrArg PNat.val h
      simp only [φ, PNat.mk_coe] at hv; omega
    have hsub : s.filter (fun j : ℕ+ ↦ k₀ ≤ j) ⊆ (Finset.range N).image φ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hge : a + 1 ≤ (j : ℕ) := hj.2
      have hle : (j : ℕ) ≤ s.sup (fun k : ℕ+ ↦ (k : ℕ)) :=
        Finset.le_sup (f := fun k : ℕ+ ↦ (k : ℕ)) hj.1
      refine Finset.mem_image.mpr ⟨(j : ℕ) - (a + 1), Finset.mem_range.mpr (by omega), ?_⟩
      exact PNat.eq (by simp only [φ, PNat.mk_coe]; omega)
    calc
      ∑ j ∈ s, (if k₀ ≤ j then ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-γ)) else 0)
        = ∑ j ∈ s.filter (fun j : ℕ+ ↦ k₀ ≤ j), ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-γ)) := by
            rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ (Finset.range N).image φ, ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-γ)) :=
            Finset.sum_le_sum_of_subset hsub
      _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (((a + i + 1 : ℕ) : ℝ) ^ (-γ)) := by
            rw [Finset.sum_image (fun x _ y _ h ↦ hφ_inj h)]
            simp only [φ, PNat.mk_coe]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range N, ((a + i + 1 : ℕ) : ℝ) ^ (-γ)) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) _).symm
      _ ≤ ENNReal.ofReal ((a : ℝ) ^ (1 - γ) / (γ - 1)) := by
            refine ENNReal.ofReal_le_ofReal ((sum_range_rpow_tail_le hγ ha1 N).trans ?_)
            have hnn : 0 ≤ ((a + N : ℕ) : ℝ) ^ (1 - γ) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            exact div_le_div_of_nonneg_right (by linarith) hγ1.le
  refine hstep1.trans (ENNReal.ofReal_le_ofReal ?_)
  have ha_ge : T / 2 ≤ (a : ℝ) := by
    have hlt : T < (a : ℝ) + 1 := Nat.lt_floor_add_one T
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hrpow_le : (a : ℝ) ^ (1 - γ) ≤ 2 ^ (γ - 1) / T ^ (γ - 1) := by
    calc
      (a : ℝ) ^ (1 - γ) ≤ (T / 2) ^ (1 - γ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hT_pos) ha_ge (by linarith)
      _ = ((T / 2) ^ (γ - 1))⁻¹ := by
        rw [show (1 : ℝ) - γ = -(γ - 1) by ring, Real.rpow_neg (half_pos hT_pos).le]
      _ = 2 ^ (γ - 1) / T ^ (γ - 1) := by
        rw [Real.div_rpow hT_pos.le (by norm_num : (0 : ℝ) ≤ 2), inv_div]
  calc
    (a : ℝ) ^ (1 - γ) / (γ - 1)
      ≤ (2 ^ (γ - 1) / T ^ (γ - 1)) / (γ - 1) := div_le_div_of_nonneg_right hrpow_le hγ1.le
    _ = (2 ^ (γ - 1) / (γ - 1)) / T ^ (γ - 1) := by rw [div_right_comm]

private lemma ereal_eq_top_of_forall_coe_le {L : EReal} (h : ∀ R : ℝ, (R : EReal) ≤ L) :
    L = ⊤ := by
  cases L with
  | top => rfl
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => exact absurd (h (r + 1)) (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)))

private lemma ereal_le_coe_of_forall_add {L : EReal} {a : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → L ≤ ((a + δ : ℝ) : EReal)) : L ≤ (a : EReal) := by
  by_contra hnot; push Not at hnot
  obtain ⟨r, har, hrL⟩ := EReal.exists_between_coe_real hnot
  have har' : a < r := EReal.coe_lt_coe_iff.mp har
  exact hrL.not_ge ((h ((r - a) / 2) (by linarith)).trans
    (EReal.coe_le_coe_iff.mpr (by linarith)))

private lemma tendsto_inv_add_two :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma spectrumVal_ofReal_le_of_forall_add {γ b : ℝ} {D : ℝ≥0∞}
    (hγ : 1 < γ) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (1 / ((γ - 1) * (b + ε) + 1)) ≤ D) :
    ENNReal.ofReal (1 / ((γ - 1) * b + 1)) ≤ D := by
  have hden_pos : 0 < (γ - 1) * b + 1 := by nlinarith
  have hb_tend : Tendsto (fun k : ℕ ↦ b + 1 / ((k : ℝ) + 1)) atTop (𝓝 b) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hden_tend : Tendsto (fun k : ℕ ↦ (γ - 1) * (b + 1 / ((k : ℝ) + 1)) + 1)
      atTop (𝓝 ((γ - 1) * b + 1)) :=
    (hb_tend.const_mul (γ - 1)).add tendsto_const_nhds
  have henn_tend :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((γ - 1) * (b + 1 / ((k : ℝ) + 1)) + 1)))
        atTop (𝓝 (ENNReal.ofReal (1 / ((γ - 1) * b + 1)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div hden_tend hden_pos.ne')
  exact le_of_tendsto henn_tend (Eventually.of_forall fun k ↦ h _ (by positivity))

private lemma le_spectrumVal_ofReal_of_forall_sub {γ b : ℝ} {D : ℝ≥0∞}
    (hγ : 1 < γ) (hb : 1 < b)
    (h : ∀ ε : ℝ, 0 < ε → ε < b - 1 → D ≤ ENNReal.ofReal (1 / ((γ - 1) * (b - ε) + 1))) :
    D ≤ ENNReal.ofReal (1 / ((γ - 1) * b + 1)) := by
  have hden_pos : 0 < (γ - 1) * b + 1 := by nlinarith
  have hb1 : 0 < b - 1 := sub_pos.mpr hb
  have hε0 : Tendsto (fun k : ℕ ↦ (b - 1) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_add_two.const_mul (b - 1)
  have hb_tend : Tendsto (fun k : ℕ ↦ b - (b - 1) / ((k : ℝ) + 2)) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hε0
  have hden_tend : Tendsto (fun k : ℕ ↦ (γ - 1) * (b - (b - 1) / ((k : ℝ) + 2)) + 1)
      atTop (𝓝 ((γ - 1) * b + 1)) :=
    (hb_tend.const_mul (γ - 1)).add tendsto_const_nhds
  have henn_tend :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((γ - 1) * (b - (b - 1) / ((k : ℝ) + 2)) + 1)))
        atTop (𝓝 (ENNReal.ofReal (1 / ((γ - 1) * b + 1)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div hden_tend hden_pos.ne')
  refine ge_of_tendsto henn_tend (Eventually.of_forall fun k ↦ h _ (by positivity) ?_)
  have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

private lemma eq_zero_of_forall_le_spectrumVal {γ : ℝ} {D : ℝ≥0∞} (hγ : 1 < γ)
    (h : ∀ K : ℝ, 1 < K → D ≤ ENNReal.ofReal (1 / ((γ - 1) * K + 1))) : D = 0 := by
  have hden : Tendsto (fun k : ℕ ↦ (γ - 1) * ((k : ℝ) + 2) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (sub_pos.mpr hγ)).atTop_add tendsto_const_nhds
  have hreal : Tendsto (fun k : ℕ ↦ 1 / ((γ - 1) * ((k : ℝ) + 2) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
  have henn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((γ - 1) * ((k : ℝ) + 2) + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact le_antisymm (ge_of_tendsto henn (Eventually.of_forall fun k ↦
    h ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k]))) zero_le

private lemma rpow_le_of_ofReal_root_lt {y r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hy : 0 ≤ y) (hr : 0 < r)
    (hlt : ENNReal.ofReal (y ^ ((n : ℝ)⁻¹)) < ENNReal.ofReal r) : y ≤ r ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : y ^ ((n : ℝ)⁻¹) ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr).mp hlt).le
  calc
    y = (y ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_inv_rpow hy hn_pos.ne').symm
    _ ≤ r ^ (n : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hy _) hle hn_pos.le
    _ = r ^ n := Real.rpow_natCast r n

private lemma pow_le_of_ofReal_lt_root {y r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hy : 0 < y) (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < ENNReal.ofReal (y ^ ((n : ℝ)⁻¹))) : r ^ n ≤ y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : r ≤ y ^ ((n : ℝ)⁻¹) :=
    ((ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hy _)).mp hlt).le
  calc
    r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
    _ ≤ (y ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := Real.rpow_le_rpow hr hle hn_pos.le
    _ = y := Real.rpow_inv_rpow hy.le hn_pos.ne'

private lemma tendsto_nat_div_psi_mul_log2 {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ψ n) * (1 + Real.log 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ψ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hψ.2).congr fun n ↦ by simp [Function.comp_apply, inv_div]
  simpa only [zero_mul] using hinv.mul_const (1 + Real.log 2)

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

private lemma codingProd_succ (x : ℝ) (n : ℕ) :
    M.codingProd x (n + 1) = M.codingProd x n * (M.coding x n : ℕ) :=
  Finset.prod_range_succ _ n

private lemma coding_le_codingProd_succ (x : ℝ) (m : ℕ) :
    ((M.coding x m : ℕ) : ℝ) ≤ (M.codingProd x (m + 1) : ℝ) := by
  have h1 : (M.coding x m : ℕ) ≤ M.codingProd x (m + 1) := by
    rw [M.codingProd_succ]; exact Nat.le_mul_of_pos_left _ (M.codingProd_pos x m)
  exact_mod_cast h1

private lemma logCodingSum_eq_sum (x : ℝ) (n : ℕ) :
    M.logCodingSum x n = ∑ k ∈ Finset.range n, Real.log ((M.coding x k : ℕ) : ℝ) := rfl

/-! ### Section 4: Doubly-exponential product sets and Lemma 4.1 -/

/-- Upper doubly-exponential product set
`\overline{D}(b, c) = {x ∈ Λ : Π_n(x) ≥ b^{c^n} for infinitely many n}`
(`MR_FMWZ.tex`, Section 4, L1327–1329). -/
def upperProdSet (b c : ℝ) : Set ℝ :=
  {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, b ^ (c ^ n) ≤ (M.codingProd x n : ℝ)}

/-- Definitional unfolding of `MarkovRenyiMap.upperProdSet`. -/
lemma upperProdSet_def (b c : ℝ) :
    M.upperProdSet b c =
      {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, b ^ (c ^ n) ≤ (M.codingProd x n : ℝ)} := rfl

/-- Lower doubly-exponential product set
`\underline{D}(b, c) = {x ∈ Λ : Π_n(x) ≥ b^{c^n} for all sufficiently large n}`
(`MR_FMWZ.tex`, Section 4, L1331–1335). -/
def lowerProdSet (b c : ℝ) : Set ℝ :=
  {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, b ^ (c ^ n) ≤ (M.codingProd x n : ℝ)}

/-- Definitional unfolding of `MarkovRenyiMap.lowerProdSet`. -/
lemma lowerProdSet_def (b c : ℝ) :
    M.lowerProdSet b c =
      {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, b ^ (c ^ n) ≤ (M.codingProd x n : ℝ)} := rfl

/-- Inclusion `\underline{D}(b, c) ⊆ \overline{D}(b, c)`. -/
lemma lowerProdSet_subset_upperProdSet (b c : ℝ) :
    M.lowerProdSet b c ⊆ M.upperProdSet b c := fun _ hx ↦ ⟨hx.1, hx.2.frequently⟩

/-- Lemma 4.1 (`MR_FMWZ.tex`, L1339–1370): for `1 < b` and `1 < d < c`, every point
`x ∈ \overline{D}(b, c)` satisfies `Π_{n+1}(x) > max(Π_n(x)^d, b^{d^{n+1}})` for infinitely many
`n : ℕ`. -/
theorem luczak_jump_frequently {b c d : ℝ} (hb : 1 < b) (hd : 1 < d) (hdc : d < c)
    {x : ℝ} (hx : x ∈ M.upperProdSet b c) :
    ∃ᶠ n : ℕ in atTop,
      max ((M.codingProd x n : ℝ) ^ d) (b ^ (d ^ (n + 1))) < (M.codingProd x (n + 1) : ℝ) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hq : 1 < c / d := (one_lt_div hd_pos).mpr hdc
  rw [frequently_atTop]
  intro m
  have hexp_tend : Tendsto (fun k : ℕ ↦ d ^ m * (c / d) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop (pow_pos hd_pos m)
  have hbase_tend : Tendsto (fun k : ℕ ↦ b ^ (d ^ m * (c / d) ^ k)) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp (hexp_tend.const_mul_atTop (Real.log_pos hb))).congr
      fun k ↦ (Real.rpow_def_of_pos hb_pos _).symm
  have hev : ∀ᶠ k : ℕ in atTop, m < k ∧ (M.codingProd x m : ℝ) < b ^ (d ^ m * (c / d) ^ k) :=
    (eventually_gt_atTop m).and (hbase_tend.eventually (Ioi_mem_atTop (M.codingProd x m : ℝ)))
  obtain ⟨k, hk_ge, hmk, hPm_lt⟩ := (hx.2.and_eventually hev).exists
  let f : ℕ → ℝ := fun j ↦ b ^ (d ^ j * (c / d) ^ k)
  have hf_k : f k ≤ (M.codingProd x k : ℝ) := by
    have hpow : d ^ k * (c / d) ^ k = c ^ k := by rw [← mul_pow, mul_div_cancel₀ c hd_pos.ne']
    simpa only [f, hpow] using hk_ge
  let S : Finset ℕ := (Finset.Ico m k).filter fun j ↦ (M.codingProd x j : ℝ) < f j
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hmk⟩, hPm_lt⟩
  let n : ℕ := S.max' ⟨m, hmS⟩
  have hn_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨m, hmS⟩)
  have hmn : m ≤ n := (Finset.mem_Ico.mp hn_mem.1).1
  have hnk : n < k := (Finset.mem_Ico.mp hn_mem.1).2
  have hPn1_ge : f (n + 1) ≤ (M.codingProd x (n + 1) : ℝ) := by
    rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hnk) with hEq | hLt
    · rw [hEq]; exact hf_k
    · by_contra hlt; push Not at hlt
      have hn1S : n + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hLt⟩, hlt⟩
      exact absurd (Finset.le_max' S (n + 1) hn1S) (by omega)
  have hf_step : (f n) ^ d = f (n + 1) := by
    dsimp only [f]; rw [← Real.rpow_mul hb_pos.le, pow_succ]; ring_nf
  have hlt1 : (M.codingProd x n : ℝ) ^ d < f (n + 1) :=
    hf_step ▸ Real.rpow_lt_rpow (Nat.cast_nonneg _) hn_mem.2 hd_pos
  have hlt2 : b ^ (d ^ (n + 1)) < f (n + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hb
      (lt_mul_of_one_lt_right (pow_pos hd_pos (n + 1)) (one_lt_pow₀ hq (by omega)))
  exact ⟨n, hmn, (max_lt hlt1 hlt2).trans_le hPn1_ge⟩

/-! ### Section 4: Hausdorff dimension of `\underline{D}(b, c)` and `\overline{D}(b, c)` -/

private lemma dimH_codingBox_doublyExp {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (M.codingBox (fun k : ℕ ↦ 2 * b ^ (c ^ (k + 1)))
      (fun k : ℕ ↦ 2 * b ^ (c ^ (k + 1)))) = ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) := by
  let s : ℕ → ℝ := fun k ↦ 2 * b ^ (c ^ (k + 1))
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hs_ge2 : ∀ k : ℕ, 2 ≤ s k := fun k ↦ by
    have h1 : 1 ≤ b ^ (c ^ (k + 1)) := Real.one_le_rpow hb.le (pow_nonneg hc_pos.le _)
    dsimp only [s]; linarith
  have hlog_s : ∀ k : ℕ, Real.log (s k) = Real.log 2 + c ^ (k + 1) * Real.log b := fun k ↦ by
    dsimp only [s]
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hb_pos _).ne', Real.log_rpow hb_pos]
  have hsum_log : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, Real.log (s k) =
        (n : ℝ) * Real.log 2 + Real.log b * (c * (c ^ n - 1) / (c - 1)) := fun n ↦ by
    have hpow : ∑ k ∈ Finset.range n, c ^ (k + 1) = c * (c ^ n - 1) / (c - 1) := by
      have h1 : ∑ k ∈ Finset.range n, c ^ (k + 1) = c * ∑ k ∈ Finset.range n, c ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' c k
      rw [h1, geom_sum_eq hc.ne', mul_div_assoc]
    simp_rw [hlog_s]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, hpow, mul_comm (Real.log b)]
  have hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_div_nat_atTop' hc).const_mul_atTop hlogb)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsingle := Finset.single_le_sum (f := fun k ↦ Real.log (s k))
      (fun k _ ↦ Real.log_nonneg (by linarith [hs_ge2 k]))
      (Finset.mem_range.mpr (by omega : n - 1 < n))
    rw [hlog_s (n - 1), Nat.sub_add_cancel hn] at hsingle
    have hterm : Real.log b * c ^ n ≤ ∑ k ∈ Finset.range n, Real.log (s k) := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    calc
      Real.log b * (c ^ n / (n : ℝ)) = Real.log b * c ^ n / (n : ℝ) := by ring
      _ ≤ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hterm (Nat.cast_pos.mpr hn).le
  have hratio : 0 < liminf (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) atTop := by
    have h1 : (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) = fun _ ↦ (1 : EReal) :=
      funext fun n ↦ by rw [div_self (by linarith [hs_ge2 n])]; rfl
    rw [h1, liminf_const]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  rw [M.dimH_codingBox hs_ge2 hs_ge2 hgrow hratio]
  let L : ℝ := Real.log b * c / (c - 1)
  have hL_pos : 0 < L := div_pos (mul_pos hlogb hc_pos) hc1
  have hinv_c : Tendsto (fun n : ℕ ↦ (c⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hc_pos.le) (inv_lt_one_of_one_lt₀ hc)
  have hnat_div_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) / c ^ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_div_nat_atTop' hc)).congr fun n ↦ by
      simp [Function.comp_apply, inv_div]
  have hA_tend : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / c ^ n)
      atTop (𝓝 L) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / c ^ n) * Real.log 2 + L * (1 - (c⁻¹) ^ n))
        atTop (𝓝 (0 * Real.log 2 + L * (1 - 0))) :=
      (hnat_div_pow.mul_const (Real.log 2)).add ((tendsto_const_nhds.sub hinv_c).const_mul L)
    rw [zero_mul, sub_zero, mul_one, zero_add] at h1
    refine h1.congr fun n ↦ ?_
    rw [hsum_log n, inv_pow]
    have hcn : c ^ n ≠ 0 := (pow_pos hc_pos n).ne'
    dsimp only [L]; field_simp [hcn, hc1.ne']
  have hA1_tend : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), Real.log (s k)) / c ^ n)
      atTop (𝓝 (c * L)) := by
    refine ((hA_tend.comp (tendsto_add_atTop_nat 1)).const_mul c).congr fun n ↦ ?_
    have hcn : c ^ n ≠ 0 := (pow_pos hc_pos n).ne'
    simp only [Function.comp_apply, pow_succ']; field_simp [hcn, hc_pos.ne']
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (s n) / c ^ n) atTop (𝓝 (c * Real.log b)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 * (c⁻¹) ^ n + c * Real.log b)
        atTop (𝓝 (Real.log 2 * 0 + c * Real.log b)) :=
      (hinv_c.const_mul (Real.log 2)).add tendsto_const_nhds
    rw [mul_zero, zero_add] at h1
    refine h1.congr fun n ↦ ?_
    rw [hlog_s n, pow_succ', inv_pow]; field_simp [(pow_pos hc_pos n).ne']
  have hD_lim : M.γ * (c * L) - c * Real.log b = L * ((M.γ - 1) * c + 1) := by
    dsimp only [L]; field_simp [hc1.ne']; ring
  have hD_pos : 0 < L * ((M.γ - 1) * c + 1) := mul_pos hL_pos (by nlinarith [M.hγ])
  have hD_tend : Tendsto (fun n : ℕ ↦
      (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (s n)) / c ^ n)
      atTop (𝓝 (L * ((M.γ - 1) * c + 1))) := by
    rw [← hD_lim]; exact ((hA1_tend.const_mul M.γ).sub hlog_tend).congr fun n ↦ by ring
  have hquot_tend : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, Real.log (s k)) /
        (M.γ * ∑ k ∈ Finset.range (n + 1), Real.log (s k) - Real.log (s n)))
      atTop (𝓝 (1 / ((M.γ - 1) * c + 1))) := by
    have h1 := hA_tend.div hD_tend hD_pos.ne'
    rw [show L / (L * ((M.γ - 1) * c + 1)) = 1 / ((M.γ - 1) * c + 1) by field_simp [hL_pos.ne']]
      at h1
    exact h1.congr fun n ↦ div_div_div_cancel_right₀ (pow_pos hc_pos n).ne' _ _
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hquot_tend).liminf_eq

private lemma codingBox_doublyExp_subset_coding_eventually {b c : ℝ} (hb : 1 < b) :
    M.codingBox (fun k : ℕ ↦ 2 * b ^ (c ^ (k + 1)))
      (fun k : ℕ ↦ 2 * b ^ (c ^ (k + 1))) ⊆
      {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, b ^ (c ^ (n + 1)) ≤ ((M.coding x n : ℕ) : ℝ)} := by
  intro x hx
  refine ⟨hx.1, Eventually.of_forall fun n ↦ ?_⟩
  have hpos : 0 < b ^ (c ^ (n + 1)) := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  linarith [(hx.2 n).1]

private lemma coding_eventually_subset_lowerProdSet (b c : ℝ) :
    {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, b ^ (c ^ (n + 1)) ≤ ((M.coding x n : ℕ) : ℝ)} ⊆
      M.lowerProdSet b c := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx.2
  refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  exact (hN m (by omega)).trans (M.coding_le_codingProd_succ x m)

private lemma coding_frequently_subset_upperProdSet (b c : ℝ) :
    {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, b ^ (c ^ (n + 1)) ≤ ((M.coding x n : ℕ) : ℝ)} ⊆
      M.upperProdSet b c := by
  intro x hx
  refine ⟨hx.1, frequently_atTop.mpr fun N ↦ ?_⟩
  obtain ⟨m, hmN, hm⟩ := frequently_atTop.mp hx.2 N
  exact ⟨m + 1, by omega, hm.trans (M.coding_le_codingProd_succ x m)⟩

private lemma dimH_upperProdSet_le_of_params {b c d s ε : ℝ}
    (hb : 1 < b) (hd : 1 < d) (hdc : d < c)
    (hs_lo : d⁻¹ < s) (hs_hi : s < 1) (hε_pos : 0 < ε) :
    dimH (M.upperProdSet b c) ≤ ENNReal.ofReal ((1 + ε) / ((M.γ - 1) * s * d + 1)) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hγ1 : 0 < M.γ - 1 := sub_pos.mpr M.hγ
  have hs_pos : 0 < s := (inv_pos.mpr hd_pos).trans hs_lo
  have hsd_gt1 : 1 < s * d := (inv_lt_iff_one_lt_mul₀ hd_pos).mp hs_lo
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_hi
  set t : ℝ := (1 + ε) / ((M.γ - 1) * s * d + 1)
  have hden_pos : 0 < (M.γ - 1) * s * d + 1 := by
    have : 0 < (M.γ - 1) * s * d := mul_pos (mul_pos hγ1 hs_pos) hd_pos
    linarith
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  set K₀ : ℝ := 2 ^ (M.γ - 1) / (M.γ - 1)
  have hK₀_pos : 0 < K₀ := div_pos (Real.rpow_pos_of_pos two_pos _) hγ1
  set Jε : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(1 + ε))
  have hJε_pos : 0 < Jε := tsum_pnat_rpow_inv_pos (by linarith)
  let thresh : ∀ n : ℕ, (Fin n → ℕ+) → ℝ := fun n w ↦
    (∏ i : Fin n, ((w i : ℕ) : ℝ)) ^ (s * d - 1) * b ^ ((1 - s) * d ^ (n + 1))
  have hthresh_ge1 : ∀ (n : ℕ) (w : Fin n → ℕ+), 1 ≤ thresh n w := fun n w ↦
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (Finset.one_le_prod₀ fun i _ ↦ by exact_mod_cast (w i).pos) (by linarith))
      (Real.one_le_rpow hb.le (mul_nonneg h1ms.le (pow_nonneg hd_pos.le _)))
  let k₀ : ∀ n : ℕ, (Fin n → ℕ+) → ℕ+ := fun n w ↦ ⟨⌊thresh n w⌋₊ + 1, Nat.succ_pos _⟩
  let J : ∀ n : ℕ, (Fin n → ℕ+) → Set ℝ := fun n w ↦
    ⋃ (j : ℕ+) (_ : k₀ n w ≤ j), M.cylinder (Fin.snoc w j)
  have hJ_ediam : ∀ (n : ℕ) (w : Fin n → ℕ+),
      Metric.ediam (J n w) ≤ ENNReal.ofReal
        (K₀ * M.C ^ (n + 1) /
          ((∏ i : Fin n, ((w i : ℕ) : ℝ)) ^ ((M.γ - 1) * s * d + 1) *
            b ^ ((M.γ - 1) * (1 - s) * d ^ (n + 1)))) := fun n w ↦ by
    set P : ℝ := ∏ i : Fin n, ((w i : ℕ) : ℝ)
    have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (w i).pos
    have hterm : ∀ j : ℕ+,
        (if k₀ n w ≤ j then ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w j))) else 0) ≤
          ENNReal.ofReal (M.C ^ (n + 1) / P ^ M.γ) *
            (if k₀ n w ≤ j then ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-M.γ)) else 0) := fun j ↦ by
      split_ifs with hle
      · rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod : (∏ i : Fin (n + 1), (((Fin.snoc w j : Fin (n + 1) → ℕ+) i : ℕ) : ℝ)) =
            P * ((j : ℕ) : ℝ) := by
          rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, P]
        have hj_pos : (0 : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_pos.mpr j.pos
        calc
          Metric.diam (M.cylinder (Fin.snoc w j))
            ≤ M.C ^ (n + 1) / (P * ((j : ℕ) : ℝ)) ^ M.γ := by
              rw [← hprod]; exact (M.cylinder_diam_bounds (Nat.succ_pos n) (Fin.snoc w j)).2
          _ = M.C ^ (n + 1) / P ^ M.γ * ((j : ℕ) : ℝ) ^ (-M.γ) := by
              rw [Real.mul_rpow hP_pos.le hj_pos.le, Real.rpow_neg hj_pos.le,
                div_mul_eq_div_div, div_eq_mul_inv]
      · simp
    calc
      Metric.ediam (J n w)
        ≤ ∑' j : ℕ+, (if k₀ n w ≤ j then
            ENNReal.ofReal (Metric.diam (M.cylinder (Fin.snoc w j))) else 0) :=
            M.ediam_iUnion_cylinder_snoc_le w (k₀ n w)
      _ ≤ ENNReal.ofReal (M.C ^ (n + 1) / P ^ M.γ) *
            ∑' j : ℕ+, (if k₀ n w ≤ j then ENNReal.ofReal (((j : ℕ) : ℝ) ^ (-M.γ)) else 0) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hterm
      _ ≤ ENNReal.ofReal (M.C ^ (n + 1) / P ^ M.γ) *
            ENNReal.ofReal (K₀ / (thresh n w) ^ (M.γ - 1)) :=
            mul_le_mul_right (tsum_pnat_tail_rpow_le M.hγ (hthresh_ge1 n w)) _
      _ = ENNReal.ofReal (K₀ * M.C ^ (n + 1) /
            (P ^ ((M.γ - 1) * s * d + 1) * b ^ ((M.γ - 1) * (1 - s) * d ^ (n + 1)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hTpow : (thresh n w) ^ (M.γ - 1) =
                P ^ ((s * d - 1) * (M.γ - 1)) * b ^ ((M.γ - 1) * (1 - s) * d ^ (n + 1)) := by
              dsimp only [thresh]
              rw [Real.mul_rpow (Real.rpow_nonneg hP_pos.le _) (Real.rpow_nonneg hb_pos.le _),
                ← Real.rpow_mul hP_pos.le, ← Real.rpow_mul hb_pos.le]
              ring_nf
            have hPcomb : P ^ M.γ * P ^ ((s * d - 1) * (M.γ - 1)) =
                P ^ ((M.γ - 1) * s * d + 1) := by
              rw [← Real.rpow_add hP_pos]; congr 1; ring
            rw [hTpow, div_mul_div_comm, mul_comm (M.C ^ (n + 1)), ← mul_assoc, hPcomb]
  have hev_diam := eventually_mul_pow_le_rpow_pow (A := K₀ * (2 * M.C)) (R := 2 * M.C)
    (by positivity) (by positivity) hb (mul_pos hγ1 h1ms) hd
  have hev_sum := eventually_mul_pow_le_rpow_pow (A := 2 * K₀ ^ t * M.C ^ t)
    (R := 2 * Jε * M.C ^ t) (by positivity) (by positivity) hb
    (mul_pos (mul_pos hγ1 h1ms) ht_pos) hd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_diam.and hev_sum)
  let ι : ℕ → Type := fun N ↦ Σ m : ℕ, Fin (N + m) → ℕ+
  let cov : ∀ N : ℕ, ι N → Set ℝ := fun N p ↦ J (N + p.1) p.2
  let r : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hdiam_ev : ∀ᶠ N : ℕ in atTop, ∀ p : ι N, Metric.ediam (cov N p) ≤ r N := by
    refine eventually_atTop.mpr ⟨N₀, fun N hN ⟨m, w⟩ ↦ ?_⟩
    have hbd := (hN₀ (N + m) (by omega)).1
    have hP1 : (1 : ℝ) ≤ (∏ i : Fin (N + m), ((w i : ℕ) : ℝ)) ^ ((M.γ - 1) * s * d + 1) :=
      Real.one_le_rpow (Finset.one_le_prod₀ fun i _ ↦ by exact_mod_cast (w i).pos) hden_pos.le
    have hBpos : 0 < b ^ ((M.γ - 1) * (1 - s) * d ^ (N + m + 1)) :=
      Real.rpow_pos_of_pos hb_pos _
    refine (hJ_ediam (N + m) w).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : K₀ * M.C ^ (N + m + 1) /
        ((∏ i : Fin (N + m), ((w i : ℕ) : ℝ)) ^ ((M.γ - 1) * s * d + 1) *
          b ^ ((M.γ - 1) * (1 - s) * d ^ (N + m + 1))) ≤
        K₀ * M.C ^ (N + m + 1) / b ^ ((M.γ - 1) * (1 - s) * d ^ (N + m + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hBpos (le_mul_of_one_le_left hBpos.le hP1)
    have h2 : K₀ * M.C ^ (N + m + 1) / b ^ ((M.γ - 1) * (1 - s) * d ^ (N + m + 1)) ≤
        (1 / 2 : ℝ) ^ (N + m + 1) := by
      rw [div_le_iff₀ hBpos]
      have hmul : (1 / 2 : ℝ) ^ (N + m + 1) * ((K₀ * (2 * M.C)) * (2 * M.C) ^ (N + m)) =
          K₀ * M.C ^ (N + m + 1) := by
        calc
          (1 / 2 : ℝ) ^ (N + m + 1) * ((K₀ * (2 * M.C)) * (2 * M.C) ^ (N + m))
            = (1 / 2 : ℝ) ^ (N + m + 1) * (K₀ * (2 * M.C) ^ (N + m + 1)) := by
              rw [mul_assoc K₀, ← pow_succ']
          _ = ((1 / 2 : ℝ) ^ (N + m + 1) * 2 ^ (N + m + 1)) * (K₀ * M.C ^ (N + m + 1)) := by
              rw [mul_pow]; ring
          _ = K₀ * M.C ^ (N + m + 1) := by rw [half_pow_mul_two_pow, one_mul]
      have h3 := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + m + 1))
      linarith
    exact h1.trans (h2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hcov : ∀ N : ℕ, M.upperProdSet b c ⊆ ⋃ p : ι N, cov N p := fun N x hx ↦ by
    obtain ⟨n, hnN, hjump⟩ :=
      frequently_atTop.mp (M.luczak_jump_frequently hb hd hdc hx) N
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = N + m := ⟨n - N, by omega⟩
    set P : ℝ := (M.codingProd x (N + m) : ℝ)
    have hP_pos : 0 < P := Nat.cast_pos.mpr (M.codingProd_pos x (N + m))
    set B : ℝ := b ^ (d ^ (N + m + 1))
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hb_pos _
    have hmax_pos : 0 < max (P ^ d) B := lt_of_lt_of_le hB_pos (le_max_right _ _)
    have hgeom_le : P ^ (s * d) * b ^ ((1 - s) * d ^ (N + m + 1)) ≤ max (P ^ d) B := by
      calc
        P ^ (s * d) * b ^ ((1 - s) * d ^ (N + m + 1))
          = (P ^ d) ^ s * B ^ (1 - s) := by
            rw [← Real.rpow_mul hP_pos.le, mul_comm d s, ← Real.rpow_mul hb_pos.le,
              mul_comm (d ^ (N + m + 1))]
        _ ≤ (max (P ^ d) B) ^ s * (max (P ^ d) B) ^ (1 - s) :=
            mul_le_mul
              (Real.rpow_le_rpow (Real.rpow_nonneg hP_pos.le _) (le_max_left _ _) hs_pos.le)
              (Real.rpow_le_rpow hB_pos.le (le_max_right _ _) h1ms.le)
              (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hmax_pos.le _)
        _ = max (P ^ d) B := by rw [← Real.rpow_add hmax_pos, add_sub_cancel, Real.rpow_one]
    have hprod_succ : (M.codingProd x (N + m + 1) : ℝ) = P * ((M.coding x (N + m) : ℕ) : ℝ) := by
      dsimp only [P]; rw [M.codingProd_succ, Nat.cast_mul]
    have hlt_digit :
        P ^ (s * d - 1) * b ^ ((1 - s) * d ^ (N + m + 1)) < ((M.coding x (N + m) : ℕ) : ℝ) := by
      have hPsplit : P * P ^ (s * d - 1) = P ^ (s * d) := by
        calc
          P * P ^ (s * d - 1) = P ^ (1 : ℝ) * P ^ (s * d - 1) := by rw [Real.rpow_one]
          _ = P ^ (s * d) := by rw [← Real.rpow_add hP_pos]; ring_nf
      refine lt_of_mul_lt_mul_left ?_ hP_pos.le
      calc
        P * (P ^ (s * d - 1) * b ^ ((1 - s) * d ^ (N + m + 1)))
          = P ^ (s * d) * b ^ ((1 - s) * d ^ (N + m + 1)) := by rw [← mul_assoc, hPsplit]
        _ < (M.codingProd x (N + m + 1) : ℝ) := lt_of_le_of_lt hgeom_le hjump
        _ = P * ((M.coding x (N + m) : ℕ) : ℝ) := hprod_succ
    let w : Fin (N + m) → ℕ+ := fun i ↦ M.coding x i.1
    have hw_prod : (∏ i : Fin (N + m), ((w i : ℕ) : ℝ)) = P := by
      rw [Fin.prod_univ_eq_prod_range (fun i ↦ ((M.coding x i : ℕ) : ℝ))]
      exact (Nat.cast_prod (fun i ↦ (M.coding x i : ℕ)) (Finset.range (N + m))).symm
    have hthresh_lt : thresh (N + m) w < ((M.coding x (N + m) : ℕ) : ℝ) := by
      simpa only [thresh, hw_prod] using hlt_digit
    have hk₀_le : k₀ (N + m) w ≤ M.coding x (N + m) := by
      change ⌊thresh (N + m) w⌋₊ + 1 ≤ (M.coding x (N + m) : ℕ)
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by linarith [hthresh_ge1 (N + m) w])).mpr hthresh_lt)
    have hmem_cyl : x ∈ M.cylinder (Fin.snoc w (M.coding x (N + m))) := by
      have hsnoc :
          Fin.snoc w (M.coding x (N + m)) = fun i : Fin (N + m + 1) ↦ M.coding x i.1 := by
        funext i
        exact Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc, w]) i
      rw [hsnoc]; exact M.mem_cylinder_coding hx.1 (N + m + 1)
    exact mem_iUnion.mpr ⟨⟨m, w⟩, mem_iUnion₂.mpr ⟨M.coding x (N + m), hk₀_le, hmem_cyl⟩⟩
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_tsum t (M.upperProdSet b c) r hr_tend cov
    hdiam_ev (Eventually.of_forall hcov)
  have hsum_le : ∀ N ≥ N₀, ∑' p : ι N, Metric.ediam (cov N p) ^ t ≤ (1 : ℝ≥0∞) := fun N hN ↦ by
    rw [tsum_sigma']
    have hterm_m : ∀ m : ℕ,
        ∑' w : Fin (N + m) → ℕ+, Metric.ediam (J (N + m) w) ^ t ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      have hterm_w : ∀ w : Fin (N + m) → ℕ+, Metric.ediam (J (N + m) w) ^ t ≤
          ENNReal.ofReal (K₀ ^ t * M.C ^ ((N + m + 1 : ℕ) * t) /
            b ^ ((M.γ - 1) * (1 - s) * t * d ^ (N + m + 1))) *
          ENNReal.ofReal ((∏ i : Fin (N + m), ((w i : ℕ) : ℝ)) ^ (-(1 + ε))) := fun w ↦ by
        set P : ℝ := ∏ i : Fin (N + m), ((w i : ℕ) : ℝ)
        have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (w i).pos
        have hB_pos : 0 < b ^ ((M.γ - 1) * (1 - s) * d ^ (N + m + 1)) :=
          Real.rpow_pos_of_pos hb_pos _
        refine (ENNReal.rpow_le_rpow (hJ_ediam (N + m) w) ht_pos.le).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hK₀_pos.le (pow_nonneg hC_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hP_pos.le _) hB_pos.le,
          ← Real.rpow_natCast M.C, ← Real.rpow_mul hC_pos.le,
          ← Real.rpow_mul hP_pos.le, ← Real.rpow_mul hb_pos.le,
          show ((M.γ - 1) * s * d + 1) * t = 1 + ε by dsimp only [t]; field_simp [hden_pos.ne'],
          Real.rpow_neg hP_pos.le, div_mul_eq_div_div, div_eq_mul_inv,
          show (M.γ - 1) * (1 - s) * d ^ (N + m + 1) * t =
            (M.γ - 1) * (1 - s) * t * d ^ (N + m + 1) by ring]
        ring
      calc
        ∑' w : Fin (N + m) → ℕ+, Metric.ediam (J (N + m) w) ^ t
          ≤ ENNReal.ofReal (K₀ ^ t * M.C ^ ((N + m + 1 : ℕ) * t) /
              b ^ ((M.γ - 1) * (1 - s) * t * d ^ (N + m + 1))) *
            (ENNReal.ofReal Jε) ^ (N + m) := by
              simpa only [ENNReal.tsum_mul_left, tsum_fin_pnat_prod_rpow_ennreal_eq,
                tsum_pnat_rpow_inv_ennreal (by linarith : 1 < 1 + ε)] using tsum_le_tsum hterm_w
        _ = ENNReal.ofReal (K₀ ^ t * M.C ^ ((N + m + 1 : ℕ) * t) * Jε ^ (N + m) /
              b ^ ((M.γ - 1) * (1 - s) * t * d ^ (N + m + 1))) := by
              rw [← ENNReal.ofReal_pow hJε_pos.le, ← ENNReal.ofReal_mul (by positivity),
                div_mul_eq_mul_div]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hB_pos : 0 < b ^ ((M.γ - 1) * (1 - s) * t * d ^ (N + m + 1)) :=
                Real.rpow_pos_of_pos hb_pos _
              have hbd := (hN₀ (N + m) (by omega)).2
              have hCpow : M.C ^ ((N + m + 1 : ℕ) * t) = M.C ^ t * (M.C ^ t) ^ (N + m) := by
                rw [mul_comm, Real.rpow_mul hC_pos.le, Real.rpow_natCast, pow_succ']
              have h1 : K₀ ^ t * M.C ^ ((N + m + 1 : ℕ) * t) * Jε ^ (N + m) /
                  b ^ ((M.γ - 1) * (1 - s) * t * d ^ (N + m + 1)) ≤ (1 / 2 : ℝ) ^ (N + m + 1) := by
                rw [div_le_iff₀ hB_pos, hCpow]
                have hmul : (1 / 2 : ℝ) ^ (N + m + 1) *
                    ((2 * K₀ ^ t * M.C ^ t) * (2 * Jε * M.C ^ t) ^ (N + m)) =
                    K₀ ^ t * (M.C ^ t * (M.C ^ t) ^ (N + m)) * Jε ^ (N + m) := by
                  calc
                    (1 / 2 : ℝ) ^ (N + m + 1) *
                        ((2 * K₀ ^ t * M.C ^ t) * (2 * Jε * M.C ^ t) ^ (N + m))
                      = ((1 / 2 : ℝ) ^ (N + m + 1) * 2 ^ (N + m + 1)) *
                          (K₀ ^ t * (M.C ^ t * (M.C ^ t) ^ (N + m)) * Jε ^ (N + m)) := by
                        rw [pow_succ' (2 : ℝ), mul_pow, mul_pow]; ring
                    _ = K₀ ^ t * (M.C ^ t * (M.C ^ t) ^ (N + m)) * Jε ^ (N + m) := by
                        rw [half_pow_mul_two_pow, one_mul]
                have h2 := mul_le_mul_of_nonneg_left hbd
                  (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + m + 1))
                linarith
              exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    calc
      ∑' m : ℕ, ∑' w : Fin (N + m) → ℕ+, Metric.ediam (J (N + m) w) ^ t
        ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := tsum_le_tsum hterm_m
      _ = (1 : ℝ≥0∞) := by
          have hsumm : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) :=
            summable_geometric_two.comp_injective (add_left_injective 1)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
          have hval : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_two]; norm_num
          rw [hval, ENNReal.ofReal_one]
  have hne_top : μH[t] (M.upperProdSet b c) ≠ ∞ := by
    have hlim_le : liminf (fun N : ℕ ↦ ∑' p : ι N, Metric.ediam (cov N p) ^ t) atTop ≤ 1 :=
      liminf_le_of_frequently_le (eventually_atTop.mpr ⟨N₀, hsum_le⟩).frequently
        (by isBoundedDefault)
    exact ((hmeas_le.trans hlim_le).trans_lt ENNReal.one_lt_top).ne
  let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
  have hdim_le : dimH (M.upperProdSet b c) ≤ (t_nn : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top hne_top
  rwa [← ENNReal.ofReal_coe_nnreal] at hdim_le

private lemma dimH_upperProdSet_le {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (M.upperProdSet b c) ≤ ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) := by
  have hstep_s : ∀ d s : ℝ, 1 < d → d < c → d⁻¹ < s → s < 1 →
      dimH (M.upperProdSet b c) ≤ ENNReal.ofReal (1 / ((M.γ - 1) * s * d + 1)) := by
    intro d s hd hdc hs_lo hs_hi
    have hnum : Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_add_two
    have henn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 + ((k : ℝ) + 2)⁻¹) /
        ((M.γ - 1) * s * d + 1))) atTop (𝓝 (ENNReal.ofReal (1 / ((M.γ - 1) * s * d + 1)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hnum.div_const _)
    exact ge_of_tendsto henn (Eventually.of_forall fun k ↦
      M.dimH_upperProdSet_le_of_params hb hd hdc hs_lo hs_hi (by positivity))
  have hstep_d : ∀ d : ℝ, 1 < d → d < c →
      dimH (M.upperProdSet b c) ≤ ENNReal.ofReal (1 / ((M.γ - 1) * d + 1)) := by
    intro d hd hdc
    have h1md : 0 < 1 - d⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hd)
    have hs_tend : Tendsto (fun k : ℕ ↦ 1 - (1 - d⁻¹) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 - d⁻¹) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_add_two.const_mul (1 - d⁻¹)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hden_tend : Tendsto (fun k : ℕ ↦ (M.γ - 1) * (1 - (1 - d⁻¹) / ((k : ℝ) + 2)) * d + 1)
        atTop (𝓝 ((M.γ - 1) * d + 1)) := by
      simpa only [mul_one] using ((hs_tend.const_mul (M.γ - 1)).mul_const d).add tendsto_const_nhds
    have hden_pos : 0 < (M.γ - 1) * d + 1 := by nlinarith [M.hγ]
    have henn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 /
        ((M.γ - 1) * (1 - (1 - d⁻¹) / ((k : ℝ) + 2)) * d + 1)))
        atTop (𝓝 (ENNReal.ofReal (1 / ((M.γ - 1) * d + 1)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div hden_tend hden_pos.ne')
    refine ge_of_tendsto henn (Eventually.of_forall fun k ↦ hstep_s d _ hd hdc ?_ ?_)
    · have hlt : (1 - d⁻¹) / ((k : ℝ) + 2) < 1 - d⁻¹ :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    · have : 0 < (1 - d⁻¹) / ((k : ℝ) + 2) := by positivity
      linarith
  exact le_spectrumVal_ofReal_of_forall_sub M.hγ hc fun ε hε hεc ↦
    hstep_d (c - ε) (by linarith) (by linarith)

/-- Lemma 4.2 (`MR_FMWZ.tex`, L1376–1501) for
`\underline{D}(b, c)`: for any `b, c > 1`, `dim_H \underline{D}(b, c) = 1 / ((γ - 1) c + 1)`. -/
theorem dimH_lowerProdSet_eq {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (M.lowerProdSet b c) = ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) := by
  refine le_antisymm
    ((dimH_mono (M.lowerProdSet_subset_upperProdSet b c)).trans (M.dimH_upperProdSet_le hb hc)) ?_
  rw [← M.dimH_codingBox_doublyExp hb hc]
  exact dimH_mono ((M.codingBox_doublyExp_subset_coding_eventually hb).trans
    (M.coding_eventually_subset_lowerProdSet b c))

/-- Lemma 4.2 (`MR_FMWZ.tex`, L1376–1501) for
`\overline{D}(b, c)`: for any `b, c > 1`, `dim_H \overline{D}(b, c) = 1 / ((γ - 1) c + 1)`. -/
theorem dimH_upperProdSet_eq {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (M.upperProdSet b c) = ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) :=
  le_antisymm (M.dimH_upperProdSet_le hb hc)
    ((M.dimH_lowerProdSet_eq hb hc).symm.trans_le
      (dimH_mono (M.lowerProdSet_subset_upperProdSet b c)))

/-- Unlabelled Łuczak-type corollary (`MR_FMWZ.tex`, L1506–1517, infinitely often): for any
`b, c > 1`, `dim_H {x ∈ Λ : a_{n+1}(x) ≥ b^{c^{n+1}} i.o.} = 1 / ((γ - 1) c + 1)`. -/
theorem dimH_coding_ge_doubly_exp_frequently {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, b ^ (c ^ (n + 1)) ≤ ((M.coding x n : ℕ) : ℝ)} =
      ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) := by
  refine le_antisymm
    ((dimH_mono (M.coding_frequently_subset_upperProdSet b c)).trans_eq
      (M.dimH_upperProdSet_eq hb hc)) ?_
  rw [← M.dimH_codingBox_doublyExp hb hc]
  exact dimH_mono ((M.codingBox_doublyExp_subset_coding_eventually hb).trans
    fun _ hx ↦ ⟨hx.1, hx.2.frequently⟩)

/-- Unlabelled Łuczak-type corollary (`MR_FMWZ.tex`, L1506–1517, eventually): for any `b, c > 1`,
`dim_H {x ∈ Λ : a_{n+1}(x) ≥ b^{c^{n+1}} eventually} = 1 / ((γ - 1) c + 1)`. -/
theorem dimH_coding_ge_doubly_exp_eventually {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, b ^ (c ^ (n + 1)) ≤ ((M.coding x n : ℕ) : ℝ)} =
      ENNReal.ofReal (1 / ((M.γ - 1) * c + 1)) := by
  refine le_antisymm
    ((dimH_mono (M.coding_eventually_subset_lowerProdSet b c)).trans_eq
      (M.dimH_lowerProdSet_eq hb hc)) ?_
  rw [← M.dimH_codingBox_doublyExp hb hc]
  exact dimH_mono (M.codingBox_doublyExp_subset_coding_eventually hb)

/-! ### Shared envelope coding-box lower bound for Subsections 4.1.2 and 4.2.2 -/

private lemma dimH_envelopeBox_ge {f : ℕ → ℝ} {a q : ℝ} (ha : 0 < a) (hq : 1 < q)
    (hf_pos : ∀ n ≥ 1, 0 < f n) (hf_mono : ∀ n ≥ 1, f n ≤ f (n + 1))
    (hf_step : ∀ n ≥ 1, f (n + 1) ≤ q * f n)
    (hf_grow : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop atTop) :
    let f0 : ℕ → ℝ := fun n ↦ if n = 0 then 0 else f n
    let s : ℕ → ℝ := fun k ↦ Real.exp (a * (f0 (k + 1) - f0 k) + 1)
    ENNReal.ofReal (1 / ((M.γ - 1) * q + 1)) ≤ dimH (M.codingBox s s) := by
  intro f0 s
  have hdiff_nn : ∀ k : ℕ, 0 ≤ f0 (k + 1) - f0 k := fun k ↦ by
    cases k with
    | zero => simp only [f0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
              exact (hf_pos 1 le_rfl).le
    | succ k =>
      simp only [f0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact sub_nonneg.mpr (hf_mono (k + 1) (Nat.succ_pos k))
  have hs_ge2 : ∀ k : ℕ, 2 ≤ s k := fun k ↦
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith [mul_nonneg ha.le (hdiff_nn k)]))
  have hsum_log : ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.log (s k) = a * f0 n + (n : ℝ) := by
    intro n; induction n with
    | zero => simp [f0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [s]; rw [Real.log_exp]; push_cast; ring
  have hgrow : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Real.log (s k)) / (n : ℝ))
      atTop atTop := by
    refine ((hf_grow.const_mul_atTop ha).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum_log n]; simp only [f0, show n ≠ 0 by omega, ↓reduceIte]; field_simp [hn_ne]
  have hratio : 0 < liminf (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) atTop := by
    have h1 : (fun n : ℕ ↦ ((s n / s n : ℝ) : EReal)) = fun _ ↦ (1 : EReal) :=
      funext fun n ↦ by rw [div_self (by linarith [hs_ge2 n])]; rfl
    rw [h1, liminf_const]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  rw [M.dimH_codingBox hs_ge2 hs_ge2 hgrow hratio]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil ((q - 1)⁻¹) + 1))] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : (q - 1)⁻¹ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((q - 1)⁻¹) ≤ n by omega))
  have hn_step : (n : ℝ) + 1 ≤ q * (n : ℝ) := by
    linarith [(inv_le_iff_one_le_mul₀' hq1).mp hn_ceil]
  set S_n : ℝ := ∑ k ∈ Finset.range n, Real.log (s k)
  set S_n1 : ℝ := ∑ k ∈ Finset.range (n + 1), Real.log (s k)
  have hSn_eq : S_n = a * f n + (n : ℝ) := by
    dsimp only [S_n]; rw [hsum_log n]; simp [f0, show n ≠ 0 by omega]
  have hSn1_eq : S_n1 = a * f (n + 1) + ((n : ℝ) + 1) := by
    dsimp only [S_n1]; rw [hsum_log (n + 1)]; simp [f0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have haf_pos : 0 < a * f n := mul_pos ha (hf_pos n hn1)
  have haf1_pos : 0 < a * f (n + 1) := mul_pos ha (hf_pos (n + 1) (by omega))
  have hSn_pos : 0 < S_n := by linarith
  have hSn1_pos : 0 < S_n1 := by linarith
  have hSn1_le : S_n1 ≤ q * S_n := by
    rw [hSn1_eq, hSn_eq]
    have hf' := mul_le_mul_of_nonneg_left (hf_step n hn1) ha.le
    linarith
  have hden_eq : M.γ * S_n1 - Real.log (s n) = (M.γ - 1) * S_n1 + S_n := by
    have hlog_eq : Real.log (s n) = S_n1 - S_n := by
      dsimp only [S_n1, S_n]; rw [Finset.sum_range_succ]; ring
    rw [hlog_eq]; ring
  have hden_pos : 0 < M.γ * S_n1 - Real.log (s n) := by rw [hden_eq]; nlinarith [M.hγ]
  have hden_le : M.γ * S_n1 - Real.log (s n) ≤ ((M.γ - 1) * q + 1) * S_n := by
    rw [hden_eq]; nlinarith [M.hγ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, inv_le_iff_one_le_mul₀' (by nlinarith [M.hγ]),
    mul_div_assoc', one_le_div hden_pos]
  linarith

private lemma logCodingSum_envelopeBox_bounds {f : ℕ → ℝ} {a : ℝ} {x : ℝ}
    (hx : x ∈ M.codingBox
      (fun k : ℕ ↦ Real.exp (a * ((if k + 1 = 0 then 0 else f (k + 1)) -
        (if k = 0 then 0 else f k)) + 1))
      (fun k : ℕ ↦ Real.exp (a * ((if k + 1 = 0 then 0 else f (k + 1)) -
        (if k = 0 then 0 else f k)) + 1))) {n : ℕ} (hn : 1 ≤ n) :
    a * f n + (n : ℝ) ≤ M.logCodingSum x n ∧
      M.logCodingSum x n ≤ a * f n + (n : ℝ) * (1 + Real.log 2) := by
  let f0 : ℕ → ℝ := fun k ↦ if k = 0 then 0 else f k
  let s : ℕ → ℝ := fun k ↦ Real.exp (a * (f0 (k + 1) - f0 k) + 1)
  have hsum_log : ∀ m : ℕ, ∑ k ∈ Finset.range m, Real.log (s k) = a * f0 m + (m : ℝ) := by
    intro m; induction m with
    | zero => simp [f0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [s]; rw [Real.log_exp]; push_cast; ring
  have hSn : ∑ k ∈ Finset.range n, Real.log (s k) = a * f n + (n : ℝ) := by
    rw [hsum_log n]; simp [f0, show n ≠ 0 by omega]
  constructor
  · rw [← hSn, M.logCodingSum_eq_sum]
    exact Finset.sum_le_sum fun k _ ↦ (Real.log_lt_log (Real.exp_pos _) (hx.2 k).1).le
  · have hle : M.logCodingSum x n ≤
        (∑ k ∈ Finset.range n, Real.log (s k)) + (n : ℝ) * Real.log 2 := by
      rw [M.logCodingSum_eq_sum]
      calc
        ∑ k ∈ Finset.range n, Real.log ((M.coding x k : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.range n, (Real.log (s k) + Real.log 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hlog := Real.log_le_log (Nat.cast_pos.mpr (M.coding x k).pos)
                (by linarith [(hx.2 k).2] : ((M.coding x k : ℕ) : ℝ) ≤ 2 * s k)
              rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne'] at hlog; linarith
        _ = (∑ k ∈ Finset.range n, Real.log (s k)) + (n : ℝ) * Real.log 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hSn] at hle; linarith

/-! ### Section 4.1: `\overline{F}(\psi)`, `\overline{E}_\psi(\alpha)`, and `\overline{F}_\psi` -/

/-- Upper exponential-product set
`\overline{F}(\psi) = {x ∈ Λ : Π_n(x) ≥ A^{ψ(n)} for infinitely many n}`
(`MR_FMWZ.tex`, Lemma 4.4, L1549–1555). -/
def upperExpProdSet (A : ℝ) (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, A ^ (ψ n) ≤ (M.codingProd x n : ℝ)}

/-- Definitional unfolding of `MarkovRenyiMap.upperExpProdSet`. -/
lemma upperExpProdSet_def (A : ℝ) (ψ : ℕ → ℝ) :
    M.upperExpProdSet A ψ =
      {x ∈ M.repeller | ∃ᶠ n : ℕ in atTop, A ^ (ψ n) ≤ (M.codingProd x n : ℝ)} := rfl

private lemma upperExpProdSet_subset_lambdaInfty {A : ℝ} (hA : 1 < A)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) : M.upperExpProdSet A ψ ⊆ M.lambdaInfty := by
  intro x hx
  refine ⟨hx.1, ereal_eq_top_of_forall_coe_le fun R ↦ ?_⟩
  have hgrow : Tendsto (fun n : ℕ ↦ (ψ n / (n : ℝ)) * Real.log A) atTop atTop :=
    hψ.2.atTop_mul_const (Real.log_pos hA)
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  have hev := (eventually_ge_atTop 1).and (hgrow.eventually (Ici_mem_atTop R))
  refine (hx.2.and_eventually hev).mono fun n ⟨hAn, hn1, hR⟩ ↦ ?_
  have hlog_le : ψ n * Real.log A ≤ M.logCodingSum x n := by
    rw [M.logCodingSum_eq_log_codingProd]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hA) _) hAn
    rwa [Real.log_rpow (zero_lt_one.trans hA)] at h1
  have hdiv : (ψ n / (n : ℝ)) * Real.log A ≤ M.logCodingSum x n / (n : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlog_le (Nat.cast_pos.mpr hn1).le
  exact EReal.coe_le_coe_iff.mpr (hR.trans hdiv)

/-- Lemma 4.4 (`MR_FMWZ.tex`, L1546–1612): for any `A > 1` and any
scaling function `ψ`, `dim_H \overline{F}(\psi) = 1 / ((γ - 1) b_ψ + 1)`. -/
theorem dimH_upperExpProdSet {A : ℝ} (hA : 1 < A) {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    dimH (M.upperExpProdSet A ψ) = spectrumVal M.γ (smallBPsi ψ) := by
  rcases eq_or_ne (smallBPsi ψ) ⊤ with htop | hne_top
  · rw [htop, spectrumVal_top M.hγ]
    refine eq_zero_of_forall_le_spectrumVal M.hγ fun K hK ↦ ?_
    have hev := eventually_lt_of_lt_liminf (htop.symm ▸ ENNReal.ofReal_lt_top :
      ENNReal.ofReal K < smallBPsi ψ)
    have hsub : M.upperExpProdSet A ψ ⊆ M.upperProdSet A K := fun x hx ↦ ⟨hx.1,
      (hx.2.and_eventually ((eventually_ge_atTop 1).and hev)).mono fun n ⟨hAn, hn1, hKn⟩ ↦
        (Real.rpow_le_rpow_of_exponent_le hA.le
          (pow_le_of_ofReal_lt_root hn1 (hψ.1 n hn1) (by linarith) hKn)).trans hAn⟩
    exact (dimH_mono hsub).trans_eq (M.dimH_upperProdSet_eq hA hK)
  · set b : ℝ := (smallBPsi ψ).toReal
    have hsmall_eq : smallBPsi ψ = ENNReal.ofReal b := (ENNReal.ofReal_toReal hne_top).symm
    have hb1 : 1 ≤ b := by
      have h1 := one_le_smallBPsi hψ
      rw [hsmall_eq, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    rw [hsmall_eq, spectrumVal_ofReal M.hγ (by linarith)]
    refine le_antisymm ?_ ?_
    · rcases eq_or_lt_of_le hb1 with hb_eq | hb_gt1
      · rw [← hb_eq, show (M.γ - 1) * 1 + 1 = M.γ by ring]
        exact (dimH_mono (M.upperExpProdSet_subset_lambdaInfty hA hψ)).trans_eq M.dimH_lambdaInfty
      · refine le_spectrumVal_ofReal_of_forall_sub M.hγ hb_gt1 fun ε hε hεb ↦ ?_
        have hlt : ENNReal.ofReal (b - ε) < smallBPsi ψ :=
          hsmall_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        have hev := eventually_lt_of_lt_liminf hlt
        have hsub : M.upperExpProdSet A ψ ⊆ M.upperProdSet A (b - ε) := fun x hx ↦ ⟨hx.1,
          (hx.2.and_eventually ((eventually_ge_atTop 1).and hev)).mono fun n ⟨hAn, hn1, hlt_n⟩ ↦
            (Real.rpow_le_rpow_of_exponent_le hA.le
              (pow_le_of_ofReal_lt_root hn1 (hψ.1 n hn1) (by linarith) hlt_n)).trans hAn⟩
        exact (dimH_mono hsub).trans_eq (M.dimH_upperProdSet_eq hA (by linarith))
    · refine spectrumVal_ofReal_le_of_forall_add M.hγ (by linarith) fun ε hε ↦ ?_
      have hlt : smallBPsi ψ < ENNReal.ofReal (b + ε) :=
        hsmall_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
      have hsub : M.lowerProdSet A (b + ε) ⊆ M.upperExpProdSet A ψ := fun x hx ↦ ⟨hx.1,
        (hfreq.and_eventually ((eventually_ge_atTop 1).and hx.2)).mono fun n ⟨hlt_n, hn1, hAn⟩ ↦
          (Real.rpow_le_rpow_of_exponent_le hA.le
            (rpow_le_of_ofReal_root_lt hn1 (hψ.1 n hn1).le (by linarith) hlt_n)).trans hAn⟩
      exact (M.dimH_lowerProdSet_eq hA (by linarith)).symm.trans_le (dimH_mono hsub)

private lemma upperFastCodingLevelSet_subset_upperExpProdSet {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) {α : ℝ≥0∞} (hα : 0 < α) :
    ∃ A : ℝ, 1 < A ∧ M.upperFastCodingLevelSet ψ α ⊆ M.upperExpProdSet A ψ := by
  cases α with
  | top =>
    refine ⟨Real.exp 1, Real.one_lt_exp_iff.mpr zero_lt_one, fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hlt : (1 : EReal) <
        limsup (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop := by
      rw [hx.2, EReal.coe_ennreal_top]; exact EReal.coe_lt_top 1
    refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
      (eventually_ge_atTop 1)).mono fun n ⟨h1, hn1⟩ ↦ ?_
    have hlog : ψ n ≤ Real.log (M.codingProd x n : ℝ) := by
      rw [← M.logCodingSum_eq_log_codingProd]
      linarith [(lt_div_iff₀ (hψ.1 n hn1)).mp (EReal.coe_lt_coe_iff.mp h1)]
    rw [← Real.exp_mul, one_mul, ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
    exact Real.exp_le_exp.mpr hlog
  | coe a =>
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hα
    refine ⟨Real.exp ((a : ℝ) / 2), Real.one_lt_exp_iff.mpr (half_pos ha_pos),
      fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hlt : (((a : ℝ) / 2 : ℝ) : EReal) <
        limsup (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop := by
      rw [hx.2]; exact EReal.coe_lt_coe_iff.mpr (half_lt_self ha_pos)
    refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
      (eventually_ge_atTop 1)).mono fun n ⟨h1, hn1⟩ ↦ ?_
    have hlog : (a : ℝ) / 2 * ψ n ≤ Real.log (M.codingProd x n : ℝ) := by
      rw [← M.logCodingSum_eq_log_codingProd]
      exact ((lt_div_iff₀ (hψ.1 n hn1)).mp (EReal.coe_lt_coe_iff.mp h1)).le
    rw [← Real.exp_mul, ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
    exact Real.exp_le_exp.mpr hlog

private lemma dimH_upperFastCodingLevelSet_ge_coe {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {a : ℝ≥0} (ha : (0 : ℝ≥0) < a) :
    spectrumVal M.γ (smallBPsi ψ) ≤ dimH (M.upperFastCodingLevelSet ψ (a : ℝ≥0∞)) := by
  rcases eq_or_ne (smallBPsi ψ) ⊤ with htop | hne_top
  · rw [htop, spectrumVal_top M.hγ]; exact zero_le
  · set b : ℝ := (smallBPsi ψ).toReal
    have hsmall_eq : smallBPsi ψ = ENNReal.ofReal b := (ENNReal.ofReal_toReal hne_top).symm
    have hb1 : 1 ≤ b := by
      have h1 := one_le_smallBPsi hψ
      rw [hsmall_eq, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    rw [hsmall_eq, spectrumVal_ofReal M.hγ (by linarith)]
    refine spectrumVal_ofReal_le_of_forall_add M.hγ (by linarith) fun ε hε ↦ ?_
    obtain ⟨g, hg_pos, hg_mono, hg_step, hg_le, hg_eq, _, hg_grow⟩ :=
      exists_lower_envelope_smallBPsi hψ hb1 hsmall_eq hε
    let g0 : ℕ → ℝ := fun n ↦ if n = 0 then 0 else g n
    let s : ℕ → ℝ := fun k ↦ Real.exp ((a : ℝ) * (g0 (k + 1) - g0 k) + 1)
    have ha_pos : (0 : ℝ) < (a : ℝ) := ha
    have hsub : M.codingBox s s ⊆ M.upperFastCodingLevelSet ψ (a : ℝ≥0∞) := fun x hx ↦ by
      refine ⟨hx.1, le_antisymm ?_ ?_⟩
      · refine ereal_le_coe_of_forall_add fun δ hδ ↦ limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop 1,
          (tendsto_nat_div_psi_mul_log2 hψ).eventually (Iic_mem_nhds hδ)] with n hn1 hδn
        have hψn : 0 < ψ n := hψ.1 n hn1
        have hhi := (M.logCodingSum_envelopeBox_bounds hx hn1).2
        have hdiv : M.logCodingSum x n / ψ n ≤ (a : ℝ) + δ := by
          calc
            M.logCodingSum x n / ψ n
              ≤ ((a : ℝ) * g n + (n : ℝ) * (1 + Real.log 2)) / ψ n :=
                div_le_div_of_nonneg_right hhi hψn.le
            _ = (a : ℝ) * (g n / ψ n) + ((n : ℝ) / ψ n) * (1 + Real.log 2) := by ring
            _ ≤ (a : ℝ) * 1 + δ := by
                have h1 : g n / ψ n ≤ 1 := (div_le_one hψn).mpr (hg_le n hn1)
                nlinarith
            _ = (a : ℝ) + δ := by ring
        exact EReal.coe_le_coe_iff.mpr hdiv
      · refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
        obtain ⟨m, hmN, hm1, hmeq⟩ := hg_eq N
        have hlo := (M.logCodingSum_envelopeBox_bounds hx hm1).1
        have hdiv : (a : ℝ) ≤ M.logCodingSum x m / ψ m := by
          rw [le_div_iff₀ (hψ.1 m hm1), ← hmeq]; linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ⟨m, hmN, EReal.coe_le_coe_iff.mpr hdiv⟩
    exact (M.dimH_envelopeBox_ge ha_pos (by linarith) hg_pos hg_mono hg_step hg_grow).trans
      (dimH_mono hsub)

private lemma div_psi_ge_half_of_half_lt_div_mul_nat {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {x : ℝ} {n : ℕ} (hn1 : 1 ≤ n)
    (hlt : ((1 / 2 : ℝ) : EReal) < ((M.logCodingSum x n / ((n : ℝ) * ψ n) : ℝ) : EReal)) :
    (n : ℝ) / 2 ≤ M.logCodingSum x n / ψ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hψn : 0 < ψ n := hψ.1 n hn1
  have hmul := (lt_div_iff₀ (mul_pos hn_pos hψn)).mp (EReal.coe_lt_coe_iff.mp hlt)
  rw [le_div_iff₀ hψn]; linarith

/-- Section 4.1 (`MR_FMWZ.tex`, L1524–1840): for any scaling function `ψ` and any `0 < α ≤ ∞`,
`dim_H \overline{E}_ψ(α) = 1 / ((γ - 1) b_ψ + 1)`. -/
theorem dimH_upperFastCodingLevelSet {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα : 0 < α) :
    dimH (M.upperFastCodingLevelSet ψ α) = spectrumVal M.γ (smallBPsi ψ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hsub⟩ := M.upperFastCodingLevelSet_subset_upperExpProdSet hψ hα
    exact (dimH_mono hsub).trans_eq (M.dimH_upperExpProdSet hA hψ)
  · cases α with
    | coe a => exact M.dimH_upperFastCodingLevelSet_ge_coe hψ (ENNReal.coe_pos.mp hα)
    | top =>
      let ψstar : ℕ → ℝ := fun n ↦ (n : ℝ) * ψ n
      have hsub : M.upperFastCodingLevelSet ψstar 1 ⊆ M.upperFastCodingLevelSet ψ ⊤ := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        rw [EReal.coe_ennreal_top]
        refine ereal_eq_top_of_forall_coe_le fun R ↦ le_limsup_of_frequently_le ?_
          (by isBoundedDefault)
        have hlt : ((1 / 2 : ℝ) : EReal) <
            limsup (fun n : ℕ ↦ ((M.logCodingSum x n / ψstar n : ℝ) : EReal)) atTop := by
          rw [hx.2]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
        have hR_ev : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) / 2 :=
          ((tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)).eventually
            (Ici_mem_atTop R)).mono fun n hn ↦ by simpa only [div_eq_mul_inv] using hn
        refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
          ((eventually_ge_atTop 1).and hR_ev)).mono fun n ⟨hn_lt, hn1, hRn⟩ ↦
          EReal.coe_le_coe_iff.mpr
            (hRn.trans (M.div_psi_ge_half_of_half_lt_div_mul_nat hψ hn1 hn_lt))
      have hge := M.dimH_upperFastCodingLevelSet_ge_coe (isScalingFunction_mul_nat hψ)
        (a := 1) zero_lt_one
      rw [smallBPsi_mul_nat hψ] at hge
      exact hge.trans (dimH_mono hsub)

/-- Upper fast Lyapunov spectrum for `0 < α ≤ ∞` (`MR_FMWZ.tex`, Section 4.1, Theorem B(ii)):
`overline{F}_ψ(α) = 1 / ((γ - 1) b_ψ + 1)`. -/
theorem upperFastLyapunovSpectrum_pos {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα : 0 < α) :
    M.upperFastLyapunovSpectrum ψ α = spectrumVal M.γ (smallBPsi ψ) :=
  (congrArg dimH (M.upperFastLyapunovLevelSet_eq_upperFastCodingLevelSet hψ α)).trans
    (M.dimH_upperFastCodingLevelSet hψ (ENNReal.div_pos hα.ne' ENNReal.ofReal_ne_top))

/-! ### Section 4.2: `\underline{F}(\psi)` and lower fast spectrum -/

/-- Lower exponential-product set
`\underline{F}(\psi) = {x ∈ Λ : Π_n(x) ≥ A^{ψ(n)} for all sufficiently large n}`
(`MR_FMWZ.tex`, Lemma 4.5, L1866–1873). -/
def lowerExpProdSet (A : ℝ) (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, A ^ (ψ n) ≤ (M.codingProd x n : ℝ)}

/-- Definitional unfolding of `MarkovRenyiMap.lowerExpProdSet`. -/
lemma lowerExpProdSet_def (A : ℝ) (ψ : ℕ → ℝ) :
    M.lowerExpProdSet A ψ =
      {x ∈ M.repeller | ∀ᶠ n : ℕ in atTop, A ^ (ψ n) ≤ (M.codingProd x n : ℝ)} := rfl

/-- Inclusion `\underline{F}(\psi) ⊆ \overline{F}(\psi)`. -/
lemma lowerExpProdSet_subset_upperExpProdSet (A : ℝ) (ψ : ℕ → ℝ) :
    M.lowerExpProdSet A ψ ⊆ M.upperExpProdSet A ψ := fun _ hx ↦ ⟨hx.1, hx.2.frequently⟩

/-- Lemma 4.5 (`MR_FMWZ.tex`, L1864–1925): for any `A > 1` and any
scaling function `ψ`, `dim_H \underline{F}(\psi) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem dimH_lowerExpProdSet {A : ℝ} (hA : 1 < A) {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    dimH (M.lowerExpProdSet A ψ) = spectrumVal M.γ (bigBPsi ψ) := by
  rcases eq_or_ne (bigBPsi ψ) ⊤ with htop | hne_top
  · rw [htop, spectrumVal_top M.hγ]
    refine eq_zero_of_forall_le_spectrumVal M.hγ fun K hK ↦ ?_
    have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault)
      (htop.symm ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal K < bigBPsi ψ)
    have hsub : M.lowerExpProdSet A ψ ⊆ M.upperProdSet A K := fun x hx ↦ ⟨hx.1,
      (hfreq.and_eventually ((eventually_ge_atTop 1).and hx.2)).mono fun n ⟨hKn, hn1, hAn⟩ ↦
        (Real.rpow_le_rpow_of_exponent_le hA.le
          (pow_le_of_ofReal_lt_root hn1 (hψ.1 n hn1) (by linarith) hKn)).trans hAn⟩
    exact (dimH_mono hsub).trans_eq (M.dimH_upperProdSet_eq hA hK)
  · set B : ℝ := (bigBPsi ψ).toReal
    have hbig_eq : bigBPsi ψ = ENNReal.ofReal B := (ENNReal.ofReal_toReal hne_top).symm
    have hB1 : 1 ≤ B := by
      have h1 := one_le_bigBPsi hψ
      rw [hbig_eq, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    rw [hbig_eq, spectrumVal_ofReal M.hγ (by linarith)]
    refine le_antisymm ?_ ?_
    · rcases eq_or_lt_of_le hB1 with hB_eq | hB_gt1
      · rw [← hB_eq, show (M.γ - 1) * 1 + 1 = M.γ by ring]
        exact (dimH_mono ((M.lowerExpProdSet_subset_upperExpProdSet A ψ).trans
          (M.upperExpProdSet_subset_lambdaInfty hA hψ))).trans_eq M.dimH_lambdaInfty
      · refine le_spectrumVal_ofReal_of_forall_sub M.hγ hB_gt1 fun ε hε hεB ↦ ?_
        have hlt : ENNReal.ofReal (B - ε) < bigBPsi ψ :=
          hbig_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
        have hsub : M.lowerExpProdSet A ψ ⊆ M.upperProdSet A (B - ε) := fun x hx ↦ ⟨hx.1,
          (hfreq.and_eventually ((eventually_ge_atTop 1).and hx.2)).mono fun n ⟨hlt_n, hn1, hAn⟩ ↦
            (Real.rpow_le_rpow_of_exponent_le hA.le
              (pow_le_of_ofReal_lt_root hn1 (hψ.1 n hn1) (by linarith) hlt_n)).trans hAn⟩
        exact (dimH_mono hsub).trans_eq (M.dimH_upperProdSet_eq hA (by linarith))
    · refine spectrumVal_ofReal_le_of_forall_add M.hγ (by linarith) fun ε hε ↦ ?_
      have hlt : bigBPsi ψ < ENNReal.ofReal (B + ε) :=
        hbig_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      have hsub : M.lowerProdSet A (B + ε) ⊆ M.lowerExpProdSet A ψ := fun x hx ↦ ⟨hx.1, by
        filter_upwards [hev, eventually_ge_atTop 1, hx.2] with n hlt_n hn1 hAn
        exact (Real.rpow_le_rpow_of_exponent_le hA.le
          (rpow_le_of_ofReal_root_lt hn1 (hψ.1 n hn1).le (by linarith) hlt_n)).trans hAn⟩
      exact (M.dimH_lowerProdSet_eq hA (by linarith)).symm.trans_le (dimH_mono hsub)

private lemma lowerFastCodingLevelSet_subset_lowerExpProdSet {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) {α : ℝ≥0∞} (hα : 0 < α) :
    ∃ A : ℝ, 1 < A ∧ M.lowerFastCodingLevelSet ψ α ⊆ M.lowerExpProdSet A ψ := by
  cases α with
  | top =>
    refine ⟨Real.exp 1, Real.one_lt_exp_iff.mpr zero_lt_one, fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hlt : (1 : EReal) <
        liminf (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop := by
      rw [hx.2, EReal.coe_ennreal_top]; exact EReal.coe_lt_top 1
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_ge_atTop 1] with n h1 hn1
    have hlog : ψ n ≤ Real.log (M.codingProd x n : ℝ) := by
      rw [← M.logCodingSum_eq_log_codingProd]
      linarith [(lt_div_iff₀ (hψ.1 n hn1)).mp (EReal.coe_lt_coe_iff.mp h1)]
    rw [← Real.exp_mul, one_mul, ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
    exact Real.exp_le_exp.mpr hlog
  | coe a =>
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ENNReal.coe_pos.mp hα
    refine ⟨Real.exp ((a : ℝ) / 2), Real.one_lt_exp_iff.mpr (half_pos ha_pos),
      fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hlt : (((a : ℝ) / 2 : ℝ) : EReal) <
        liminf (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop := by
      rw [hx.2]; exact EReal.coe_lt_coe_iff.mpr (half_lt_self ha_pos)
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_ge_atTop 1] with n h1 hn1
    have hlog : (a : ℝ) / 2 * ψ n ≤ Real.log (M.codingProd x n : ℝ) := by
      rw [← M.logCodingSum_eq_log_codingProd]
      exact ((lt_div_iff₀ (hψ.1 n hn1)).mp (EReal.coe_lt_coe_iff.mp h1)).le
    rw [← Real.exp_mul, ← Real.exp_log (Nat.cast_pos.mpr (M.codingProd_pos x n))]
    exact Real.exp_le_exp.mpr hlog

private lemma dimH_lowerFastCodingLevelSet_ge_coe {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {a : ℝ≥0} (ha : (0 : ℝ≥0) < a) :
    spectrumVal M.γ (bigBPsi ψ) ≤ dimH (M.lowerFastCodingLevelSet ψ (a : ℝ≥0∞)) := by
  rcases eq_or_ne (bigBPsi ψ) ⊤ with htop | hne_top
  · rw [htop, spectrumVal_top M.hγ]; exact zero_le
  · set B : ℝ := (bigBPsi ψ).toReal
    have hbig_eq : bigBPsi ψ = ENNReal.ofReal B := (ENNReal.ofReal_toReal hne_top).symm
    have hB1 : 1 ≤ B := by
      have h1 := one_le_bigBPsi hψ
      rw [hbig_eq, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    rw [hbig_eq, spectrumVal_ofReal M.hγ (by linarith)]
    refine spectrumVal_ofReal_le_of_forall_add M.hγ (by linarith) fun ε hε ↦ ?_
    obtain ⟨h, hh_pos, hh_mono, hh_step, hh_ge, hh_eq, _, hh_grow⟩ :=
      exists_upper_envelope_bigBPsi hψ hB1 hbig_eq hε
    let h0 : ℕ → ℝ := fun n ↦ if n = 0 then 0 else h n
    let s : ℕ → ℝ := fun k ↦ Real.exp ((a : ℝ) * (h0 (k + 1) - h0 k) + 1)
    have ha_pos : (0 : ℝ) < (a : ℝ) := ha
    have hsub : M.codingBox s s ⊆ M.lowerFastCodingLevelSet ψ (a : ℝ≥0∞) := fun x hx ↦ by
      refine ⟨hx.1, le_antisymm ?_ ?_⟩
      · refine ereal_le_coe_of_forall_add fun δ hδ ↦ ?_
        obtain ⟨N₀, hN₀⟩ :=
          eventually_atTop.mp ((tendsto_nat_div_psi_mul_log2 hψ).eventually (Iic_mem_nhds hδ))
        refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
        obtain ⟨m, hm_ge, hm1, hmeq⟩ := hh_eq (max N N₀)
        have hψm : 0 < ψ m := hψ.1 m hm1
        have hhi := (M.logCodingSum_envelopeBox_bounds hx hm1).2
        have hδm := hN₀ m ((le_max_right N N₀).trans hm_ge)
        have hdiv : M.logCodingSum x m / ψ m ≤ (a : ℝ) + δ := by
          calc
            M.logCodingSum x m / ψ m
              ≤ ((a : ℝ) * h m + (m : ℝ) * (1 + Real.log 2)) / ψ m :=
                div_le_div_of_nonneg_right hhi hψm.le
            _ = (a : ℝ) * (h m / ψ m) + ((m : ℝ) / ψ m) * (1 + Real.log 2) := by ring
            _ ≤ (a : ℝ) * 1 + δ := by rw [hmeq, div_self hψm.ne']; linarith
            _ = (a : ℝ) + δ := by ring
        exact ⟨m, (le_max_left N N₀).trans hm_ge, EReal.coe_le_coe_iff.mpr hdiv⟩
      · refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hlo := (M.logCodingSum_envelopeBox_bounds hx hn1).1
        have hdiv : (a : ℝ) ≤ M.logCodingSum x n / ψ n := by
          rw [le_div_iff₀ (hψ.1 n hn1)]
          have h1 := mul_le_mul_of_nonneg_left (hh_ge n hn1) ha_pos.le
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact EReal.coe_le_coe_iff.mpr hdiv
    exact (M.dimH_envelopeBox_ge ha_pos (by linarith) hh_pos hh_mono hh_step hh_grow).trans
      (dimH_mono hsub)

/-- Section 4.2 (`MR_FMWZ.tex`, L1842–1985): for any scaling function `ψ` and any `0 < α ≤ ∞`,
`dim_H \underline{E}_ψ(α) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem dimH_lowerFastCodingLevelSet {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα : 0 < α) :
    dimH (M.lowerFastCodingLevelSet ψ α) = spectrumVal M.γ (bigBPsi ψ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hsub⟩ := M.lowerFastCodingLevelSet_subset_lowerExpProdSet hψ hα
    exact (dimH_mono hsub).trans_eq (M.dimH_lowerExpProdSet hA hψ)
  · cases α with
    | coe a => exact M.dimH_lowerFastCodingLevelSet_ge_coe hψ (ENNReal.coe_pos.mp hα)
    | top =>
      let ψstar : ℕ → ℝ := fun n ↦ (n : ℝ) * ψ n
      have hsub : M.lowerFastCodingLevelSet ψstar 1 ⊆ M.lowerFastCodingLevelSet ψ ⊤ := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        rw [EReal.coe_ennreal_top]
        refine ereal_eq_top_of_forall_coe_le fun R ↦ le_liminf_of_le (by isBoundedDefault) ?_
        have hlt : ((1 / 2 : ℝ) : EReal) <
            liminf (fun n : ℕ ↦ ((M.logCodingSum x n / ψstar n : ℝ) : EReal)) atTop := by
          rw [hx.2]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
        have hR_ev : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) / 2 :=
          ((tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)).eventually
            (Ici_mem_atTop R)).mono fun n hn ↦ by simpa only [div_eq_mul_inv] using hn
        filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_ge_atTop 1, hR_ev]
          with n hn_lt hn1 hRn
        exact EReal.coe_le_coe_iff.mpr
          (hRn.trans (M.div_psi_ge_half_of_half_lt_div_mul_nat hψ hn1 hn_lt))
      have hge := M.dimH_lowerFastCodingLevelSet_ge_coe (isScalingFunction_mul_nat hψ)
        (a := 1) zero_lt_one
      rw [bigBPsi_mul_nat hψ] at hge
      exact hge.trans (dimH_mono hsub)

/-- Lower fast Lyapunov spectrum for `0 < α ≤ ∞` (`MR_FMWZ.tex`, Section 4.2, Theorem B(ii)):
`underline{F}_ψ(α) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem lowerFastLyapunovSpectrum_pos {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα : 0 < α) :
    M.lowerFastLyapunovSpectrum ψ α = spectrumVal M.γ (bigBPsi ψ) :=
  (congrArg dimH (M.lowerFastLyapunovLevelSet_eq_lowerFastCodingLevelSet hψ α)).trans
    (M.dimH_lowerFastCodingLevelSet hψ (ENNReal.div_pos hα.ne' ENNReal.ofReal_ne_top))

/-! ### Section 3.3: Case `α = ∞` (Theorem A(iii), `MR_FMWZ.tex`, L1197–1215) -/

/-- Section 3.3 (`MR_FMWZ.tex`, L1198–1205): for `α = ∞`, the fast coding level set `E_ψ(∞)`
coincides with the lower fast coding level set `\underline{E}_ψ(∞)`. -/
theorem fastCodingLevelSet_top_eq_lowerFastCodingLevelSet_top (ψ : ℕ → ℝ) :
    M.fastCodingLevelSet ψ ⊤ = M.lowerFastCodingLevelSet ψ ⊤ := by
  ext x
  refine and_congr_right fun _ ↦ ⟨fun ht ↦ ht.liminf_eq, fun hinf ↦ ?_⟩
  rw [EReal.coe_ennreal_top] at hinf ⊢
  have hsup : limsup (fun n : ℕ ↦ ((M.logCodingSum x n / ψ n : ℝ) : EReal)) atTop = ⊤ :=
    top_unique (hinf ▸ liminf_le_limsup)
  exact tendsto_of_le_liminf_of_limsup_le hinf.ge hsup.le

/-- Section 3.3 (`MR_FMWZ.tex`, L1206–1214): for any scaling function `ψ`,
`dim_H E_ψ(∞) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem dimH_fastCodingLevelSet_top {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    dimH (M.fastCodingLevelSet ψ ⊤) = spectrumVal M.γ (bigBPsi ψ) := by
  rw [M.fastCodingLevelSet_top_eq_lowerFastCodingLevelSet_top ψ]
  exact M.dimH_lowerFastCodingLevelSet hψ ENNReal.zero_lt_top

/-- Theorem A(iii) (`MR_FMWZ.tex`, Section 3.3, L1197–1215): for any scaling function `ψ`, the
fast Lyapunov spectrum at infinity equals `F_ψ(∞) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem fastLyapunovSpectrum_top {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    M.fastLyapunovSpectrum ψ ⊤ = spectrumVal M.γ (bigBPsi ψ) :=
  (congrArg dimH (M.fastLyapunovLevelSet_eq_fastCodingLevelSet hψ ⊤)).trans <| by
    rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact M.dimH_fastCodingLevelSet_top hψ

end MarkovRenyiMap

end Papers.arxiv_2506_16291
