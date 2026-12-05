module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.ThreeDissections
public import Papers.arxiv_2510_21157.JacobiTheta
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Sqrt

/-!
# Lemma 3.3(vi) and the New $\omega(q)$ Identity

Formalization of Lemma 3.3(vi) (`lem:mudiss` (vi)), Section 3.5 (`subsec:toget`), and the new
third-order mock theta identity `eq:NEWOMEGA` (in pure $q$-series, Dedekind $\eta$-quotient,
Appell–Lerch $\mu$, and $\tau \mapsto \tau / 6$ rescaled forms) from Frank Garvan and Avi
Mukhopadhyay, *Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`):

- A pure $q$-series proof of Zwegers' Proposition 1.4(7) difference identity for bilateral
  Appell–Lerch series via removable singularities and Liouville's theorem.
- Lemma 3.3(vi): $2 Y_{02}(q) / E(q^2) = \omega(-q) + e_2(q)$.
- The assembled $3$-dissection of $Y_0(q) + \zeta_3 Y_1(q) + \zeta_3^2 Y_2(q)$ and the new
  $\omega(-q^3)$ identity `eq:NEWOMEGA` in $q$-series, Dedekind $\eta$, Appell–Lerch $\mu$,
  and $\tau \mapsto \tau / 6$ forms.

## Main declarations

* `Papers.arxiv_2510_21157.two_mul_appellSumY02_div_eulerProd`: Lemma 3.3(vi) (`lem:mudiss`).
* `Papers.arxiv_2510_21157.appellSumY_comb_eq`: assembled $3$-dissection of
  $Y_0(q) + \zeta_3 Y_1(q) + \zeta_3^2 Y_2(q)$ (Section 3.5).
* `Papers.arxiv_2510_21157.new_omega_identity_q`: pure $q$-series form of `eq:NEWOMEGA`.
* `Papers.arxiv_2510_21157.new_omega_identity_eta`: Dedekind $\eta$-quotient form
  (`eq:NEWOMEGA`, Section 1).
* `Papers.arxiv_2510_21157.new_omega_identity_mu`: Appell–Lerch $\mu$ form (Section 3.5).
* `Papers.arxiv_2510_21157.new_omega_identity_mu_div_six`: $\tau \mapsto \tau / 6$ rescaled
  form used in Section 3.2.

## Source correspondence

Corresponds to Lemma 3.3(vi) (lines 839 and 896–919), Section 3.5 (`subsec:toget`, lines 923–959),
Section 1 (`eq:NEWOMEGA`, line 228), and Section 3.2 (lines 743–746) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Bilateral Appell–Lerch Shift Identity (Zwegers Prop. 1.4(7) in $q$-Form) -/

/-- Bilateral $q$-Appell sum $\sum_{n \in \mathbb{Z}} \frac{(-1)^n Q^{n(n+1)/2} b^n}{1 - a Q^n}$. -/
noncomputable def appellQSum (a b Q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n / (1 - a * Q ^ n)

lemma appellQSum_def (a b Q : ℂ) :
    appellQSum a b Q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n / (1 - a * Q ^ n) := by rfl

private lemma norm_pow_lt_one_pos' {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) (hm : 0 < m := by omega) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma mul_zpow_ne_one_of_ne_zpow {Q u : ℂ} (hQ0 : Q ≠ 0) (hu : ∀ m : ℤ, u ≠ Q ^ m)
    (n : ℤ) : u * Q ^ n ≠ 1 := fun h ↦ hu (-n) <| by
  have := congrArg (· * Q ^ (-n)) h
  rwa [mul_assoc, ← zpow_add₀ hQ0, add_neg_cancel, zpow_zero, mul_one, one_mul] at this

private lemma zpow_odd_ne_neg_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ) :
    q ^ (2 * n + 1) ≠ -1 := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_neg, norm_one, norm_zpow] at hnorm
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases lt_trichotomy (2 * n + 1) 0 with hlt | heq | hgt
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hq_pos hq).mpr hlt; rw [zpow_zero] at this; linarith
  · omega
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hq_pos hq).mpr hgt; rw [zpow_zero] at this; linarith

private lemma two_mul_tri_div (n : ℤ) : 2 * (n * (n + 1) / 2) = n ^ 2 + n := by
  obtain ⟨u, hu⟩ : Even (n * (n + 1)) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h2 : n * (n + 1) = 2 * u := by linarith
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith [show n * (n + 1) = n ^ 2 + n by ring]

private lemma two_mul_tri_pred_div (n : ℤ) : 2 * (n * (n - 1) / 2) = n ^ 2 - n := by
  have h := two_mul_tri_div (n - 1)
  rw [show (n - 1) * (n - 1 + 1) = n * (n - 1) by ring] at h
  linarith [show (n - 1) ^ 2 + (n - 1) = n ^ 2 - n by ring]

private lemma summable_tri_nat {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C) :
    Summable fun n : ℕ ↦ r ^ (n * (n - 1) / 2) * C ^ n := by
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  have hN1 : r ^ (N + 1) * C ≤ 1 / 2 := by
    have h := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
  rw [← summable_nat_add_iff (2 * N + 3)]
  refine (summable_geometric_two.comp_injective (add_left_injective (2 * N + 3))).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  dsimp only [Function.comp_apply]
  set m := n + (2 * N + 3)
  have hdiv : (N + 1) * m ≤ m * (m - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    calc (N + 1) * m * 2 = m * (2 * (N + 1)) := by ring
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  calc r ^ (m * (m - 1) / 2) * C ^ m
      ≤ r ^ ((N + 1) * m) * C ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le hr1.le hdiv) (by positivity)
    _ = (r ^ (N + 1) * C) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) hN1 m

private lemma summable_tri_zpow {Q b : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hb0 : b ≠ 0) :
    Summable fun n : ℤ ↦ ‖Q‖ ^ (n * (n + 1) / 2) * ‖b‖ ^ n := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine (summable_tri_nat hQ_pos hQ hb_pos.le).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [zpow_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← zpow_natCast ‖Q‖ (n * (n - 1) / 2)]
    refine zpow_le_zpow_right_of_le_one₀ hQ_pos hQ.le ?_
    have h1 := two_mul_tri_div (n : ℤ)
    have h2 : ((n * (n - 1) / 2 : ℕ) : ℤ) * 2 ≤ (n : ℤ) * (n : ℤ) := by
      exact_mod_cast (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    linarith [show (n : ℤ) * (n : ℤ) ≤ (n : ℤ) ^ 2 + (n : ℤ) by nlinarith]
  · refine (summable_tri_nat hQ_pos hQ (inv_nonneg.mpr hb_pos.le)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← zpow_natCast ‖Q‖ (n * (n - 1) / 2)]
    refine zpow_le_zpow_right_of_le_one₀ hQ_pos hQ.le ?_
    have h1 := two_mul_tri_div (-(n : ℤ))
    rcases n with _ | k
    · simp
    · have h3 : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [Nat.add_sub_cancel]; push_cast at h1 h3 ⊢
      linarith [show (-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1) = ((k : ℤ) + 1) * (k : ℤ) by ring]


private lemma jacobiThetaProd_eq_eulerProd_mul_qTheta' {z Q : ℂ} (hQ : ‖Q‖ < 1) :
    jacobiThetaProd z Q = eulerProd Q * TauCeti.qTheta Q z := by
  rw [jacobiThetaProd_def, eulerProd_def, TauCeti.qTheta_eq_qPochhammerInf_mul hQ z, mul_comm Q z⁻¹]
  ring

private lemma jacobiThetaProd_ne_zero' {z Q : ℂ} (hQ : ‖Q‖ < 1)
    (hzQ : ∀ m : ℤ, z ≠ Q ^ m) : jacobiThetaProd z Q ≠ 0 := by
  rw [jacobiThetaProd_eq_eulerProd_mul_qTheta' hQ]
  exact mul_ne_zero (eulerProd_ne_zero hQ) (TauCeti.qTheta_ne_zero hQ hzQ)

private lemma jacobiThetaProd_one' {Q : ℂ} (hQ : ‖Q‖ < 1) : jacobiThetaProd 1 Q = 0 := by
  rw [jacobiThetaProd_def, TauCeti.qPochhammerInf_eq_mul_shift hQ 1]; simp

private lemma jacobiThetaProd_mul_self' {z Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    jacobiThetaProd (z * Q) Q = -z⁻¹ * jacobiThetaProd z Q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def,
    show (z * Q)⁻¹ * Q = z⁻¹ by field_simp [hQ0],
    TauCeti.qPochhammerInf_eq_mul_shift hQ z,
    TauCeti.qPochhammerInf_eq_mul_shift hQ z⁻¹]
  have hfac : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp [hz]; ring
  rw [hfac]; ring

private lemma jacobiThetaProd_inv' {z Q : ℂ} (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    jacobiThetaProd z⁻¹ Q = -z⁻¹ * jacobiThetaProd z Q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def, inv_inv,
    TauCeti.qPochhammerInf_eq_mul_shift hQ z⁻¹,
    TauCeti.qPochhammerInf_eq_mul_shift hQ z]
  have hfac : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp [hz]; ring
  rw [hfac]; ring

private lemma jacobiThetaProd_div_self' {z Q : ℂ} (hQ0 : Q ≠ 0) (hz : z ≠ 0) :
    jacobiThetaProd (Q / z) Q = jacobiThetaProd z Q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def,
    show (Q / z)⁻¹ * Q = z by field_simp [hQ0, hz],
    show z⁻¹ * Q = Q / z by field_simp [hz]]
  ring

private lemma differentiableOn_jacobiThetaProd' {Q : ℂ} (hQ : ‖Q‖ < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦ jacobiThetaProd w Q) {0}ᶜ := by
  have h_eq : (fun w : ℂ ↦ jacobiThetaProd w Q) = fun w ↦ eulerProd Q * TauCeti.qTheta Q w :=
    funext fun w ↦ jacobiThetaProd_eq_eulerProd_mul_qTheta' hQ
  rw [h_eq]; exact (TauCeti.differentiableOn_qTheta hQ).const_mul _

private lemma hasDerivAt_jacobiThetaProd_one' {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ jacobiThetaProd w Q) (-eulerProd Q ^ 3) 1 := by
  have h_eq : (fun w : ℂ ↦ jacobiThetaProd w Q) = fun w ↦ eulerProd Q * TauCeti.qTheta Q w :=
    funext fun w ↦ jacobiThetaProd_eq_eulerProd_mul_qTheta' hQ
  rw [h_eq]
  convert (TauCeti.hasDerivAt_qTheta_one hQ).const_mul (eulerProd Q) using 1
  rw [eulerProd_def, QSeries.qPochhammerInf_self_eq_tprod hQ]; ring

private lemma tsum_jacobiThetaProd_tri {Q b : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hb0 : b ≠ 0) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (n - 1) / 2) * b ^ n) = jacobiThetaProd b Q := by
  let w : ℂ := Complex.sqrt Q
  have hw_sq : w ^ 2 = Q := Complex.sq_sqrt Q
  have hw0 : w ≠ 0 := fun h ↦ hQ0 (by rw [← hw_sq, h]; ring)
  have hw_norm : ‖w‖ < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 ^ 2 := by rw [← norm_pow, hw_sq, one_pow]; exact hQ
    nlinarith [norm_nonneg w]
  have hjtp := jacobi_triple_product_qPochhammer hw_norm (div_ne_zero hb0 hw0)
  have hterm : ∀ n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (n - 1) / 2) * b ^ n =
      (-1 : ℂ) ^ n * (b / w) ^ n * w ^ (n ^ 2) := by
    intro n
    rw [div_zpow, ← hw_sq, ← zpow_natCast w 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * (n * (n - 1) / 2) = n ^ 2 - n by
        push_cast; exact two_mul_tri_pred_div n]
    have hpow : w ^ (n ^ 2 - n) * w ^ n = w ^ (n ^ 2) := by
      rw [← zpow_add₀ hw0]; congr 1; ring
    have hw_ne : w ^ n ≠ 0 := zpow_ne_zero _ hw0
    field_simp [hw_ne]; exact hpow
  simp_rw [hterm]
  rw [← hjtp, hw_sq, jacobiThetaProd_def, eulerProd_def,
    show w * (b / w) = b by field_simp [hw0],
    show w / (b / w) = b⁻¹ * Q by rw [← hw_sq]; field_simp [hw0, hb0]]
  ring

private lemma exists_ball_lower_bound_one_sub_zpow {Q a₀ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (ha₀_ne : a₀ ≠ 0) (P : ℤ → Prop) (hP : ∀ n : ℤ, P n → a₀ * Q ^ n ≠ 1) :
    ∃ δ > 0, ∃ c₀ > 0, ∀ a ∈ Metric.ball a₀ δ, ∀ n : ℤ, P n → c₀ ≤ ‖1 - a * Q ^ n‖ := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have ha_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  have ht1 : Tendsto (fun n : ℕ ↦ (2 * ‖a₀‖) * ‖Q‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hQ_pos.le hQ).const_mul (2 * ‖a₀‖)
  have ht2 : Tendsto (fun n : ℕ ↦ (2 / ‖a₀‖) * ‖Q‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hQ_pos.le hQ).const_mul (2 / ‖a₀‖)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht1) (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (1 / 2) (by norm_num)
  let M : ℕ := max N₁ N₂ + 1
  let F : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  classical
  let F' : Finset ℤ := F.filter P
  have hpos_F : ∀ n ∈ F', 0 < ‖1 - a₀ * Q ^ n‖ := fun n hn ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hP n (Finset.mem_filter.mp hn).2).symm)
  have hfin_ex : ∃ δ' c₀ : ℝ, 0 < δ' ∧ δ' ≤ ‖a₀‖ / 2 ∧ 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      ∀ n ∈ F', δ' * ‖Q‖ ^ n ≤ ‖1 - a₀ * Q ^ n‖ / 2 ∧ c₀ ≤ ‖1 - a₀ * Q ^ n‖ / 2 := by
    by_cases hne : F'.Nonempty
    · let r := F'.inf' hne fun n ↦ ‖1 - a₀ * Q ^ n‖ / (2 * ‖Q‖ ^ n)
      let m := F'.inf' hne fun n ↦ ‖1 - a₀ * Q ^ n‖ / 2
      have hr : 0 < r := (Finset.lt_inf'_iff hne).mpr fun n hn ↦ by
        have := hpos_F n hn; have := zpow_pos hQ_pos n; positivity
      have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun n hn ↦ by linarith [hpos_F n hn]
      refine ⟨min (‖a₀‖ / 2) r, min (1 / 2) m, lt_min (by positivity) hr, min_le_left _ _,
        lt_min (by norm_num) hm, min_le_left _ _, fun n hn ↦ ⟨?_, ?_⟩⟩
      · have hle := (min_le_right (‖a₀‖ / 2) r).trans (Finset.inf'_le _ hn)
        have hQp : 0 < ‖Q‖ ^ n := zpow_pos hQ_pos n
        rw [le_div_iff₀ (by positivity)] at hle; linarith
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hn)
    · exact ⟨‖a₀‖ / 2, 1 / 2, by positivity, le_rfl, by norm_num, le_rfl,
        fun n hn ↦ (hne ⟨n, hn⟩).elim⟩
  obtain ⟨δ', c₀, hδ'_pos, hδ'_le, hc₀_pos, hc₀_le, hfin⟩ := hfin_ex
  refine ⟨δ', hδ'_pos, c₀, hc₀_pos, fun a ha n hPn ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha
  by_cases hnF : n ∈ F
  · have hnF' : n ∈ F' := Finset.mem_filter.mpr ⟨hnF, hPn⟩
    have hdiff : ‖(1 - a₀ * Q ^ n) - (1 - a * Q ^ n)‖ ≤ ‖1 - a₀ * Q ^ n‖ / 2 := by
      calc ‖(1 - a₀ * Q ^ n) - (1 - a * Q ^ n)‖ = ‖(a - a₀) * Q ^ n‖ := by ring_nf
        _ = ‖a - a₀‖ * ‖Q‖ ^ n := by rw [norm_mul, norm_zpow]
        _ ≤ δ' * ‖Q‖ ^ n := mul_le_mul_of_nonneg_right ha.le (zpow_nonneg hQ_pos.le n)
        _ ≤ ‖1 - a₀ * Q ^ n‖ / 2 := (hfin n hnF').1
    have htri := norm_sub_norm_le (1 - a₀ * Q ^ n) ((1 - a₀ * Q ^ n) - (1 - a * Q ^ n))
    rw [sub_sub_cancel] at htri; linarith [(hfin n hnF').2]
  · simp only [F, Finset.mem_Icc, not_and_or, not_le] at hnF
    have ha_up : ‖a‖ ≤ 2 * ‖a₀‖ := by
      have := norm_sub_le (a - a₀) (-a₀)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this; linarith
    have ha_lo : ‖a₀‖ / 2 ≤ ‖a‖ := by
      have := norm_sub_norm_le a₀ (a₀ - a); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    rcases hnF with hlt | hgt
    · have hge : (N₂ : ℤ) ≤ -n := by dsimp only [M] at hlt; omega
      have h := hN₂ N₂ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have ha_pos' : 0 < ‖a‖ := by linarith
      have hinv : ‖(a * Q ^ n)⁻¹‖ < 1 / 2 := by
        rw [norm_inv, norm_mul, norm_zpow, mul_inv, ← zpow_neg]
        calc ‖a‖⁻¹ * ‖Q‖ ^ (-n)
            ≤ (2 / ‖a₀‖) * ‖Q‖ ^ (N₂ : ℤ) := by
              refine mul_le_mul ?_ (zpow_le_zpow_right_of_le_one₀ hQ_pos hQ.le hge)
                (by positivity) (by positivity)
              rw [inv_le_comm₀ ha_pos' (by positivity), inv_div]; exact ha_lo
          _ < 1 / 2 := by rw [zpow_natCast]; exact h
      have hpos : 0 < ‖a * Q ^ n‖ := by rw [norm_mul, norm_zpow]; positivity
      have hgt2 : 2 < ‖a * Q ^ n‖ := by
        rw [norm_inv, inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)] at hinv; linarith
      have htri := norm_sub_norm_le (a * Q ^ n) (1 : ℂ); rw [norm_one, norm_sub_rev] at htri
      linarith
    · have hge : (N₁ : ℤ) ≤ n := by dsimp only [M] at hgt; omega
      have h := hN₁ N₁ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have hlt_half : ‖a * Q ^ n‖ < 1 / 2 := by
        rw [norm_mul, norm_zpow]
        calc ‖a‖ * ‖Q‖ ^ n
            ≤ (2 * ‖a₀‖) * ‖Q‖ ^ (N₁ : ℤ) :=
              mul_le_mul ha_up (zpow_le_zpow_right_of_le_one₀ hQ_pos hQ.le hge)
                (by positivity) (by positivity)
          _ < 1 / 2 := by rw [zpow_natCast]; exact h
      have htri := norm_sub_norm_le (1 : ℂ) (a * Q ^ n); rw [norm_one] at htri; linarith

private lemma differentiableAt_appellQ_filter {Q b a₀ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hb0 : b ≠ 0) (ha₀_ne : a₀ ≠ 0) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ n : ℤ, P n → a₀ * Q ^ n ≠ 1) :
    DifferentiableAt ℂ
      (fun a ↦ ∑' n : ℤ, if P n then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n /
        (1 - a * Q ^ n) else 0) a₀ := by
  obtain ⟨δ, hδ, c₀, hc₀, hlow⟩ := exists_ball_lower_bound_one_sub_zpow hQ0 hQ ha₀_ne P hP
  have h_loc : SummableLocallyUniformlyOn
      (fun (n : ℤ) (a : ℂ) ↦ if P n then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n /
        (1 - a * Q ^ n) else 0) (Metric.ball a₀ δ) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded Metric.isOpen_ball fun K hK _ ↦
      ⟨fun n ↦ c₀⁻¹ * (‖Q‖ ^ (n * (n + 1) / 2) * ‖b‖ ^ n),
        (summable_tri_zpow hQ0 hQ hb0).mul_left c₀⁻¹, fun n a ha ↦ ?_⟩
    split_ifs with hPn
    · rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_zpow, norm_zpow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hlow a (hK ha) n hPn)) (by positivity)
    · rw [norm_zero]; positivity
  refine (h_loc.differentiableOn Metric.isOpen_ball fun n a ha ↦ ?_).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  by_cases hPn : P n
  · have hfun : (fun x : ℂ ↦ if P n then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n /
        (1 - x * Q ^ n) else 0) =
        fun x ↦ (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n / (1 - x * Q ^ n) := by
      ext x; exact ite_eq_left_iff.mpr fun h ↦ (h hPn).elim
    rw [hfun]
    exact (differentiableAt_const _).div
      ((differentiableAt_const _).sub (differentiableAt_id.mul_const _))
      (norm_pos_iff.mp (hc₀.trans_le (hlow a ha n hPn)))
  · have hfun : (fun x : ℂ ↦ if P n then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n /
        (1 - x * Q ^ n) else 0) = fun _ ↦ (0 : ℂ) := by
      ext x; exact ite_eq_right_iff.mpr fun h ↦ (hPn h).elim
    rw [hfun]; exact differentiableAt_const (0 : ℂ)

private lemma summable_appellQ {Q b a : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hb0 : b ≠ 0) (ha0 : a ≠ 0) (haQ : ∀ n : ℤ, a * Q ^ n ≠ 1) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n / (1 - a * Q ^ n) := by
  obtain ⟨δ, hδ, c₀, hc₀, hlow⟩ := exists_ball_lower_bound_one_sub_zpow hQ0 hQ ha0
    (fun _ ↦ True) (fun n _ ↦ haQ n)
  refine ((summable_tri_zpow hQ0 hQ hb0).mul_left c₀⁻¹).of_norm_bounded fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, norm_zpow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hc₀ (hlow a (Metric.mem_ball_self hδ) n trivial)) (by positivity)

private lemma appellQSum_mul_shift {Q b a : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hb0 : b ≠ 0) (ha0 : a ≠ 0) (haQ : ∀ m : ℤ, a ≠ Q ^ m) :
    appellQSum (a * Q) b Q + (a / b) * appellQSum a b Q = -jacobiThetaProd b Q / b := by
  have haQn : ∀ n : ℤ, a * Q ^ n ≠ 1 := mul_zpow_ne_one_of_ne_zpow hQ0 haQ
  have haQ1n : ∀ n : ℤ, (a * Q) * Q ^ n ≠ 1 := fun n h ↦ haQn (n + 1) <| by
    rw [mul_assoc] at h; nth_rw 1 [← zpow_one Q] at h
    rwa [← zpow_add₀ hQ0, add_comm 1 n] at h
  have hsum1 := summable_appellQ hQ0 hQ hb0 ha0 haQn
  have hsum2' : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ (n + -1) * Q ^ ((n + -1) * (n + -1 + 1) / 2) * b ^ (n + -1) /
        (1 - a * Q * Q ^ (n + -1)) :=
    (summable_appellQ hQ0 hQ hb0 (mul_ne_zero ha0 hQ0) haQ1n).comp_injective
      (Equiv.addRight (-1 : ℤ)).injective
  have hshift_eq : appellQSum (a * Q) b Q =
      ∑' n : ℤ, (-1 : ℂ) ^ (n + -1) * Q ^ ((n + -1) * (n + -1 + 1) / 2) * b ^ (n + -1) /
        (1 - a * Q * Q ^ (n + -1)) := by
    rw [appellQSum, ← (Equiv.addRight (-1 : ℤ)).tsum_eq]; rfl
  rw [hshift_eq, appellQSum, ← tsum_mul_left, ← hsum2'.tsum_add (hsum1.mul_left (a / b))]
  have hcongr : (∑' n : ℤ,
      ((-1 : ℂ) ^ (n + -1) * Q ^ ((n + -1) * (n + -1 + 1) / 2) * b ^ (n + -1) /
          (1 - a * Q * Q ^ (n + -1)) +
        a / b * ((-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n / (1 - a * Q ^ n)))) =
      ∑' n : ℤ, -(b⁻¹) * ((-1 : ℂ) ^ n * Q ^ (n * (n - 1) / 2) * b ^ n) := by
    refine tsum_congr fun n ↦ ?_
    have hden_eq : a * Q * Q ^ (n + -1) = a * Q ^ n := by
      rw [mul_assoc]; nth_rw 1 [← zpow_one Q]; rw [← zpow_add₀ hQ0]; congr 2; ring
    have hsign : (-1 : ℂ) ^ (n + -1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_neg_one]; ring
    have hb_shift : b ^ (n + -1) = b ^ n * b⁻¹ := by rw [zpow_add₀ hb0, zpow_neg_one]
    have htri_eq : (n + -1) * (n + -1 + 1) / 2 = n * (n - 1) / 2 := by congr 1; ring
    have htri_step : Q ^ (n * (n + 1) / 2) = Q ^ (n * (n - 1) / 2) * Q ^ n := by
      rw [← zpow_add₀ hQ0]; congr 1; linarith [two_mul_tri_div n, two_mul_tri_pred_div n]
    have hden_ne : 1 - a * Q ^ n ≠ 0 := sub_ne_zero.mpr (haQn n).symm
    rw [hden_eq, hsign, hb_shift, htri_eq, htri_step]; field_simp [hb0, hden_ne]; ring
  rw [hcongr, tsum_mul_left, tsum_jacobiThetaProd_tri hQ0 hQ hb0]; ring

private lemma exists_punctured_ball_avoiding_lattice {Q c a₀ : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hc0 : c ≠ 0) (ha₀ : a₀ ≠ 0) :
    ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ, a ≠ a₀ →
      a ≠ 0 ∧ ∀ m : ℤ, a ≠ Q ^ m ∧ a * c ≠ Q ^ m := by
  have havoid : ∀ x₀ : ℂ, x₀ ≠ 0 → ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, x ≠ x₀ →
      ∀ m : ℤ, x ≠ Q ^ m := fun x₀ hx₀ ↦ by
    obtain ⟨δ, hδ, c₀, hc₀, hlow⟩ := exists_ball_lower_bound_one_sub_zpow hQ0 hQ hx₀
      (fun m ↦ x₀ * Q ^ m ≠ 1) (fun _ h ↦ h)
    refine ⟨δ, hδ, fun x hx hne m hm ↦ ?_⟩
    by_cases h0 : x₀ * Q ^ (-m) = 1
    · have hx₀_eq : x₀ = Q ^ m := by
        have := congrArg (· * Q ^ m) h0
        rwa [mul_assoc, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, mul_one, one_mul] at this
      exact hne (hm.trans hx₀_eq.symm)
    · have hpos := hc₀.trans_le (hlow x hx (-m) h0)
      rw [show 1 - x * Q ^ (-m) = 0 by
        rw [hm, ← zpow_add₀ hQ0, add_neg_cancel, zpow_zero, sub_self], norm_zero] at hpos
      exact lt_irrefl 0 hpos
  obtain ⟨δ₁, hδ₁, h₁⟩ := havoid a₀ ha₀
  obtain ⟨δ₂, hδ₂, h₂⟩ := havoid (a₀ * c) (mul_ne_zero ha₀ hc0)
  let δ : ℝ := min (min (‖a₀‖ / 2) δ₁) (δ₂ / ‖c‖)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) hδ₁) (div_pos hδ₂ (norm_pos_iff.mpr hc0))
  refine ⟨δ, hδ, fun a ha hne ↦ ⟨?_, fun m ↦ ⟨?_, ?_⟩⟩⟩
  · intro ha0
    rw [Metric.mem_ball, ha0, dist_zero_left] at ha
    have h1 : δ ≤ ‖a₀‖ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [norm_pos_iff.mpr ha₀]
  · exact h₁ a (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ha) hne m
  · refine h₂ (a * c) ?_ (fun h ↦ hne (mul_right_cancel₀ hc0 h)) m
    rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, norm_mul]
    rw [Metric.mem_ball, dist_eq_norm] at ha
    calc ‖a - a₀‖ * ‖c‖ < δ * ‖c‖ := mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hc0)
      _ ≤ (δ₂ / ‖c‖) * ‖c‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg c)
      _ = δ₂ := div_mul_cancel₀ δ₂ (norm_ne_zero_iff.mpr hc0)

private lemma tendsto_zero_and_bdd_of_shift {f : ℂ → ℂ} {Q b : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hb0 : b ≠ 0)
    (hcont : ∀ w ≠ 0, ContinuousAt f w) (hshift : ∀ w ≠ 0, f (w * Q) = -(w / b) * f w) :
    Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ‖f w‖ ≤ B := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hnorm_pos : ∀ (N : ℕ) (w : ℂ), w ≠ 0 →
      ‖f (w * Q ^ N)‖ = ‖w‖ ^ N * ‖Q‖ ^ (N * (N - 1) / 2) / ‖b‖ ^ N * ‖f w‖ := by
    intro N
    induction N with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw0
      rw [pow_succ, ← mul_assoc, hshift (w * Q ^ k) (mul_ne_zero hw0 (pow_ne_zero k hQ0)),
        norm_mul, norm_neg, norm_div, norm_mul, norm_pow, ih w hw0]
      have htri : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
        rcases k with _ | j
        · simp
        · have h1 : 2 * ((j + 1) * j / 2) = (j + 1) * j :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 1)).two_dvd
          have h2 : 2 * ((j + 1 + 1) * (j + 1) / 2) = (j + 1 + 1) * (j + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 1 + 1)).two_dvd
          rw [Nat.add_sub_cancel]
          exact Nat.eq_of_mul_eq_mul_left two_pos (by
            linarith [show (j + 1 + 1) * (j + 1) = 2 * (j + 1) + (j + 1) * j by ring])
      rw [Nat.add_sub_cancel, ← htri, pow_add, pow_succ, pow_succ]; ring
  let K : Set ℂ := {w : ℂ | ‖Q‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hK_compact : IsCompact K := by
    have hK_eq : K = {w : ℂ | ‖Q‖ ≤ ‖w‖} ∩ Metric.closedBall (0 : ℂ) 1 := by
      ext w; simp [K, Metric.mem_closedBall, dist_zero_right]
    rw [hK_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).inter_left (isClosed_le continuous_const continuous_norm)
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn fun w hw ↦
    (hcont w (norm_pos_iff.mp (hQ_pos.trans_le hw.1))).continuousWithinAt
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hK_bound : ∀ w ∈ K, ‖f w‖ ≤ M := fun w hw ↦ (hM₀ w hw).trans (le_max_left _ _)
  let u : ℕ → ℝ := fun N ↦ ‖Q‖ ^ (N * (N - 1) / 2) * (‖b‖⁻¹) ^ N
  have hu_zero : Tendsto u atTop (𝓝 0) :=
    (summable_tri_nat hQ_pos hQ (inv_nonneg.mpr hb_pos.le)).tendsto_atTop_zero
  have hstep : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 →
      ∃ N : ℕ, ‖Q‖ ^ (N + 1) < ‖w‖ ∧ ‖f w‖ ≤ M * u N := by
    intro w hw0 hw1
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hex : ∃ n : ℕ, ‖Q‖ ^ (n + 1) < ‖w‖ := by
      obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hQ_pos.le hQ)) ‖w‖ hw_pos
      have h := hn (n + 1) (Nat.le_succ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact ⟨n, h⟩
    classical
    let N := Nat.find hex
    have hN_lt : ‖Q‖ ^ (N + 1) < ‖w‖ := Nat.find_spec hex
    have hN_le : ‖w‖ ≤ ‖Q‖ ^ N := by
      rcases hN_eq : N with _ | k
      · simpa using hw1
      · by_contra hgt; push Not at hgt; exact Nat.find_min hex (by omega : k < N) hgt
    let w₀ : ℂ := w * (Q ^ N)⁻¹
    have hw₀_K : w₀ ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hQ_pos N),
          ← pow_succ']
        exact hN_lt.le
      · rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_one (pow_pos hQ_pos N)]
        exact hN_le
    refine ⟨N, hN_lt, ?_⟩
    rw [show w = w₀ * Q ^ N by dsimp only [w₀]; rw [inv_mul_cancel_right₀ (pow_ne_zero N hQ0)],
      hnorm_pos N w₀ (mul_ne_zero hw0 (inv_ne_zero (pow_ne_zero N hQ0)))]
    have hw₀_pow : ‖w₀‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg w₀) hw₀_K.2
    have h1 : ‖w₀‖ ^ N * ‖Q‖ ^ (N * (N - 1) / 2) / ‖b‖ ^ N ≤ u N := by
      dsimp only [u]; rw [inv_pow, div_eq_mul_inv]
      calc ‖w₀‖ ^ N * ‖Q‖ ^ (N * (N - 1) / 2) * (‖b‖ ^ N)⁻¹
          ≤ 1 * ‖Q‖ ^ (N * (N - 1) / 2) * (‖b‖ ^ N)⁻¹ := by gcongr
        _ = ‖Q‖ ^ (N * (N - 1) / 2) * (‖b‖ ^ N)⁻¹ := by ring
    calc ‖w₀‖ ^ N * ‖Q‖ ^ (N * (N - 1) / 2) / ‖b‖ ^ N * ‖f w₀‖
        ≤ u N * M := mul_le_mul h1 (hK_bound w₀ hw₀_K) (norm_nonneg _) (by positivity)
      _ = M * u N := mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htM : Tendsto (fun N ↦ M * u N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu_zero.const_mul M
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htM) ε hε
    refine ⟨min 1 (‖Q‖ ^ N₀), lt_min zero_lt_one (pow_pos hQ_pos N₀), fun w hw_ne hdist ↦ ?_⟩
    rw [dist_zero_right] at hdist ⊢
    obtain ⟨N, hN_lt, hbound⟩ := hstep w hw_ne (hdist.trans_le (min_le_left _ _)).le
    have hN_ge : N₀ ≤ N := by
      have hlt : ‖Q‖ ^ (N + 1) < ‖Q‖ ^ N₀ := hN_lt.trans (hdist.trans_le (min_le_right _ _))
      by_contra hnot; push Not at hnot
      linarith [pow_le_pow_of_le_one hQ_pos.le hQ.le (by omega : N + 1 ≤ N₀)]
    have hMε := hN₀ N hN_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMε
    exact hbound.trans_lt hMε
  · obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u hu_zero).subset_closedBall 0
    refine ⟨M * max C 0, by positivity, fun w hw0 hw1 ↦ ?_⟩
    obtain ⟨N, _, hbound⟩ := hstep w hw0 hw1
    have huN : u N ≤ max C 0 := by
      have h := hC ⟨N, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at h
      exact h.trans (le_max_left _ _)
    exact hbound.trans (mul_le_mul_of_nonneg_left huN hM_nn)

private lemma eq_zero_of_holo_punctured_shift {f : ℂ → ℂ} {Q b : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hb0 : b ≠ 0)
    (hdiff : ∀ w ≠ 0, DifferentiableAt ℂ f w) (hshift : ∀ w ≠ 0, f (w * Q) = -(w / b) * f w) :
    ∀ w ≠ 0, f w = 0 := by
  have hcont : ∀ w ≠ 0, ContinuousAt f w := fun w hw ↦ (hdiff w hw).continuousAt
  obtain ⟨htend0, B₁, hB₁_nn, hB₁⟩ := tendsto_zero_and_bdd_of_shift hQ0 hQ hb0 hcont hshift
  let g : ℂ → ℂ := fun z ↦ f z⁻¹
  have hg_cont : ∀ z ≠ 0, ContinuousAt g z := fun z hz ↦
    (hcont z⁻¹ (inv_ne_zero hz)).comp (continuousAt_inv₀ hz)
  have hg_shift : ∀ z ≠ 0, g (z * Q) = -(z / (b * Q)⁻¹) * g z := by
    intro z hz
    dsimp only [g]
    have hsh := hshift (z⁻¹ * Q⁻¹) (mul_ne_zero (inv_ne_zero hz) (inv_ne_zero hQ0))
    rw [inv_mul_cancel_right₀ hQ0, show z⁻¹ * Q⁻¹ = (z * Q)⁻¹ by rw [mul_inv, mul_comm]] at hsh
    calc f (z * Q)⁻¹
        = -(z * Q * b) * (-((z * Q)⁻¹ / b) * f (z * Q)⁻¹) := by
            field_simp [hz, hb0, hQ0]
      _ = -(z * Q * b) * f z⁻¹ := by rw [← hsh]
      _ = -(z / (b * Q)⁻¹) * f z⁻¹ := by field_simp [hz, hb0, hQ0]
  obtain ⟨_, B₂, hB₂_nn, hB₂⟩ :=
    tendsto_zero_and_bdd_of_shift hQ0 hQ (inv_ne_zero (mul_ne_zero hb0 hQ0)) hg_cont hg_shift
  let F : ℂ → ℂ := fun w ↦ if w = 0 then 0 else f w
  have hF_nz : ∀ w ≠ 0, F w = f w := fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ (hw h).elim
  have hF_diff_nz : ∀ w ≠ 0, DifferentiableAt ℂ F w := fun w hw ↦
    (hdiff w hw).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz; exact hF_nz z hz
  have hF_diff0 : DifferentiableAt ℂ F 0 := by
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw; exact hF_diff_nz w hw
    · rw [continuousAt_iff_punctured_nhds, show F 0 = 0 by simp [F]]
      exact htend0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw; exact (hF_nz w hw).symm)
  have hF_diff : Differentiable ℂ F := fun w ↦ by
    by_cases hw : w = 0
    · rw [hw]; exact hF_diff0
    · exact hF_diff_nz w hw
  have hF_bdd : Bornology.IsBounded (Set.range F) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max B₁ B₂, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw0 : w = 0
    · rw [hw0, show F 0 = 0 by simp [F], norm_zero]; positivity
    · rw [hF_nz w hw0]
      by_cases hw1 : ‖w‖ ≤ 1
      · exact (hB₁ w hw0 hw1).trans (le_max_left _ _)
      · push Not at hw1
        have hwinv : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1.le
        have hle := hB₂ w⁻¹ (inv_ne_zero hw0) hwinv
        dsimp only [g] at hle; rw [inv_inv] at hle
        exact hle.trans (le_max_right _ _)
  intro w hw0
  have h0 := hF_diff.apply_eq_apply_of_bounded hF_bdd w 0
  rw [hF_nz w hw0] at h0
  simpa [F] using h0

/-- Bilateral $q$-Appell diagonal shift identity (Zwegers' thesis, Proposition 1.4(7)):
expressing the difference of two Appell sums with the same ratio $a / b$ as a Jacobi theta
quotient. -/
theorem appellQSum_shift_identity {Q b c a : ℂ}
    (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (ha0 : a ≠ 0)
    (hbQ : ∀ m : ℤ, b ≠ Q ^ m) (hbcQ : ∀ m : ℤ, b * c ≠ Q ^ m)
    (hcQ : ∀ m : ℤ, c ≠ Q ^ m)
    (haQ : ∀ m : ℤ, a ≠ Q ^ m) (hacQ : ∀ m : ℤ, a * c ≠ Q ^ m) :
    appellQSum a b Q / jacobiThetaProd b Q -
      c * appellQSum (a * c) (b * c) Q / jacobiThetaProd (b * c) Q =
    eulerProd Q ^ 3 * jacobiThetaProd (a * b * c) Q * jacobiThetaProd c Q /
      (jacobiThetaProd a Q * jacobiThetaProd b Q * jacobiThetaProd (a * c) Q *
        jacobiThetaProd (b * c) Q) := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hbc0 : b * c ≠ 0 := mul_ne_zero hb0 hc0
  have hEQ : eulerProd Q ≠ 0 := eulerProd_ne_zero hQ
  have hjb : jacobiThetaProd b Q ≠ 0 := jacobiThetaProd_ne_zero' hQ hbQ
  have hjbc : jacobiThetaProd (b * c) Q ≠ 0 := jacobiThetaProd_ne_zero' hQ hbcQ
  have hjc : jacobiThetaProd c Q ≠ 0 := jacobiThetaProd_ne_zero' hQ hcQ
  let Ω : Set ℂ := {w : ℂ | w ≠ 0 ∧ ∀ m : ℤ, w ≠ Q ^ m ∧ w * c ≠ Q ^ m}
  let F : ℂ → ℂ := fun w ↦
    appellQSum w b Q / jacobiThetaProd b Q -
      c * appellQSum (w * c) (b * c) Q / jacobiThetaProd (b * c) Q
  let R : ℂ → ℂ := fun w ↦
    eulerProd Q ^ 3 * jacobiThetaProd (w * b * c) Q * jacobiThetaProd c Q /
      (jacobiThetaProd w Q * jacobiThetaProd b Q * jacobiThetaProd (w * c) Q *
        jacobiThetaProd (b * c) Q)
  let D : ℂ → ℂ := fun w ↦ F w - R w
  have hQ_ne_one : ∀ n : ℤ, n ≠ 0 → 1 * Q ^ n ≠ 1 := fun n hn h ↦ by
    rw [one_mul] at h
    have hnorm := congrArg norm h; rw [norm_zpow, norm_one] at hnorm
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hQ_pos hQ).mpr hlt
      rw [zpow_zero] at this; linarith
    · exact hn rfl
    · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hQ_pos hQ).mpr hgt
      rw [zpow_zero] at this; linarith
  have hΩ_shift : ∀ {z : ℂ}, z ∈ Ω → ∀ k : ℤ, z * Q ^ k ∈ Ω := by
    rintro z ⟨hz0, hz_av⟩ k
    refine ⟨mul_ne_zero hz0 (zpow_ne_zero k hQ0), fun m ↦ ⟨fun h ↦ (hz_av (m - k)).1 ?_,
      fun h ↦ (hz_av (m - k)).2 ?_⟩⟩
    · have := congrArg (· * Q ^ (-k)) h
      rwa [mul_assoc, ← zpow_add₀ hQ0, add_neg_cancel, zpow_zero, mul_one,
        ← zpow_add₀ hQ0, ← sub_eq_add_neg] at this
    · have := congrArg (· * Q ^ (-k)) h
      rw [show z * Q ^ k * c * Q ^ (-k) = z * c * (Q ^ k * Q ^ (-k)) by ring,
        ← zpow_add₀ hQ0, add_neg_cancel, zpow_zero, mul_one,
        ← zpow_add₀ hQ0, ← sub_eq_add_neg] at this
      exact this
  have hD_diff_Ω : ∀ w ∈ Ω, DifferentiableAt ℂ D w := by
    rintro w ⟨hw0, hw_av⟩
    have hA1 : DifferentiableAt ℂ (fun u ↦ appellQSum u b Q) w := by
      simpa only [ite_true, appellQSum] using differentiableAt_appellQ_filter hQ0 hQ hb0 hw0
        (fun _ ↦ True) (fun n _ ↦ mul_zpow_ne_one_of_ne_zpow hQ0 (fun m ↦ (hw_av m).1) n)
    have hA2 : DifferentiableAt ℂ (fun u ↦ appellQSum (u * c) (b * c) Q) w := by
      have h' : DifferentiableAt ℂ (fun u ↦ appellQSum u (b * c) Q) (w * c) := by
        simpa only [ite_true, appellQSum] using differentiableAt_appellQ_filter hQ0 hQ hbc0
          (mul_ne_zero hw0 hc0) (fun _ ↦ True)
          (fun n _ ↦ mul_zpow_ne_one_of_ne_zpow hQ0 (fun m ↦ (hw_av m).2) n)
      exact h'.comp w (differentiableAt_id.mul_const c)
    have hjt_w := (differentiableOn_jacobiThetaProd' hQ).differentiableAt
      (isOpen_compl_singleton.mem_nhds hw0)
    have hjt_wc := ((differentiableOn_jacobiThetaProd' hQ).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hw0 hc0))).comp w
      (differentiableAt_id.mul_const c)
    have hjt_wbc := ((differentiableOn_jacobiThetaProd' hQ).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero (mul_ne_zero hw0 hb0) hc0))).comp w
      ((differentiableAt_id.mul_const b).mul_const c)
    have hR_den_ne : jacobiThetaProd w Q * jacobiThetaProd b Q * jacobiThetaProd (w * c) Q *
        jacobiThetaProd (b * c) Q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (jacobiThetaProd_ne_zero' hQ fun m ↦ (hw_av m).1) hjb)
        (jacobiThetaProd_ne_zero' hQ fun m ↦ (hw_av m).2)) hjbc
    exact ((hA1.div_const _).sub ((hA2.const_mul c).div_const _)).sub
      (((hjt_wbc.const_mul _).mul_const _).div
        (((hjt_w.mul_const _).mul hjt_wc).mul_const _) hR_den_ne)
  have hD_shift : ∀ w ∈ Ω, D (w * Q) = -(w / b) * D w := by
    rintro w ⟨hw0, hw_av⟩
    have hF_eq : F (w * Q) = -(w / b) * F w := by
      have h1 := appellQSum_mul_shift hQ0 hQ hb0 hw0 (fun m ↦ (hw_av m).1)
      have h2 := appellQSum_mul_shift hQ0 hQ hbc0 (mul_ne_zero hw0 hc0) (fun m ↦ (hw_av m).2)
      dsimp only [F]; rw [show w * Q * c = w * c * Q by ring]
      have h1' : appellQSum (w * Q) b Q =
          -(w / b) * appellQSum w b Q - jacobiThetaProd b Q / b := by linear_combination h1
      have h2' : appellQSum (w * c * Q) (b * c) Q =
          -(w * c / (b * c)) * appellQSum (w * c) (b * c) Q -
            jacobiThetaProd (b * c) Q / (b * c) := by linear_combination h2
      rw [h1', h2']; field_simp [hb0, hc0, hjb, hjbc]; ring
    have hR_eq : R (w * Q) = -(w / b) * R w := by
      dsimp only [R]
      rw [show w * Q * b * c = (w * b * c) * Q by ring,
        show w * Q * c = (w * c) * Q by ring,
        jacobiThetaProd_mul_self' hQ0 hQ (mul_ne_zero (mul_ne_zero hw0 hb0) hc0),
        jacobiThetaProd_mul_self' hQ0 hQ hw0,
        jacobiThetaProd_mul_self' hQ0 hQ (mul_ne_zero hw0 hc0)]
      have h1 := jacobiThetaProd_ne_zero' hQ fun m ↦ (hw_av m).1
      have h2 := jacobiThetaProd_ne_zero' hQ fun m ↦ (hw_av m).2
      field_simp [hw0, hb0, hc0, h1, h2, hjb, hjbc]
    dsimp only [D]; rw [hF_eq, hR_eq]; ring
  let g₁ : ℂ → ℂ := dslope (fun u ↦ jacobiThetaProd u Q) 1
  have hg₁_diff : DifferentiableOn ℂ g₁ {0}ᶜ :=
    (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds one_ne_zero)).mpr
      (differentiableOn_jacobiThetaProd' hQ)
  have hg₁_one : g₁ 1 = -eulerProd Q ^ 3 := by
    dsimp only [g₁]; rw [dslope_same, (hasDerivAt_jacobiThetaProd_one' hQ).deriv]
  have hg₁_mul : ∀ u : ℂ, (u - 1) * g₁ u = jacobiThetaProd u Q := fun u ↦ by
    have h := sub_smul_dslope (fun v ↦ jacobiThetaProd v Q) 1 u
    rwa [smul_eq_mul, jacobiThetaProd_one' hQ, sub_zero] at h
  have hlim_one : ∃ L : ℂ, Tendsto D (𝓝[≠] 1) (𝓝 L) := by
    let Arest : ℂ → ℂ := fun u ↦
      ∑' n : ℤ, if n ≠ 0 then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * b ^ n /
        (1 - u * Q ^ n) else 0
    have hArest_diff := differentiableAt_appellQ_filter hQ0 hQ hb0 one_ne_zero
      (fun n ↦ n ≠ 0) hQ_ne_one
    have hA2_diff : DifferentiableAt ℂ (fun u ↦ appellQSum (u * c) (b * c) Q) 1 := by
      have h' : DifferentiableAt ℂ (fun u ↦ appellQSum u (b * c) Q) (1 * c) := by
        simpa only [ite_true, one_mul, appellQSum] using differentiableAt_appellQ_filter hQ0 hQ
          hbc0 hc0 (fun _ ↦ True) (fun n _ ↦ mul_zpow_ne_one_of_ne_zpow hQ0 hcQ n)
      exact h'.comp 1 (differentiableAt_id.mul_const c)
    let h₁ : ℂ → ℂ := fun u ↦
      -(eulerProd Q ^ 3 * jacobiThetaProd (u * b * c) Q * jacobiThetaProd c Q) /
        (g₁ u * jacobiThetaProd b Q * jacobiThetaProd (u * c) Q * jacobiThetaProd (b * c) Q)
    have hh₁_diff : DifferentiableAt ℂ h₁ 1 := by
      have hden_ne : g₁ 1 * jacobiThetaProd b Q * jacobiThetaProd (1 * c) Q *
          jacobiThetaProd (b * c) Q ≠ 0 := by
        rw [hg₁_one, one_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hEQ)) hjb) hjc)
          hjbc
      have hjt_ubc := ((differentiableOn_jacobiThetaProd' hQ).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hbc0))).comp 1
        ((differentiableAt_id.mul_const b).mul_const c)
      have hjt_uc := ((differentiableOn_jacobiThetaProd' hQ).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hc0))).comp 1
        (differentiableAt_id.mul_const c)
      have hg₁_at := hg₁_diff.differentiableAt (isOpen_compl_singleton.mem_nhds one_ne_zero)
      exact (((hjt_ubc.const_mul _).mul_const _).neg).div
        (((hg₁_at.mul_const _).mul hjt_uc).mul_const _) hden_ne
    have hh₁_one : h₁ 1 = (jacobiThetaProd b Q)⁻¹ := by
      dsimp only [h₁]; rw [hg₁_one, one_mul, one_mul]; field_simp [hEQ, hjb, hjc, hjbc]
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0 one_ne_zero
    have hD_ev : D =ᶠ[𝓝[≠] (1 : ℂ)] fun u ↦
        Arest u / jacobiThetaProd b Q -
          c * appellQSum (u * c) (b * c) Q / jacobiThetaProd (b * c) Q + slope h₁ 1 u := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with u hu hu_ne
      have hu_ne1 : u ≠ 1 := hu_ne
      have huΩ := hball u hu hu_ne1
      have hu_sum : appellQSum u b Q = 1 / (1 - u) + Arest u := by
        have hsu := summable_appellQ hQ0 hQ hb0 huΩ.1
          (mul_zpow_ne_one_of_ne_zpow hQ0 fun m ↦ (huΩ.2 m).1)
        rw [appellQSum, hsu.tsum_eq_add_tsum_ite (0 : ℤ)]
        simp only [zpow_zero, mul_one]; congr 1
        · simp
        · exact tsum_congr fun n ↦ by split_ifs <;> simp_all
      have hR_eq : R u = h₁ u / (1 - u) := by
        dsimp only [R, h₁]; rw [← hg₁_mul u]
        have hg_ne : g₁ u ≠ 0 := fun hg0 ↦
          jacobiThetaProd_ne_zero' hQ (fun m ↦ (huΩ.2 m).1) (by rw [← hg₁_mul u, hg0, mul_zero])
        have hjuc := jacobiThetaProd_ne_zero' hQ (fun m ↦ (huΩ.2 m).2)
        field_simp [sub_ne_zero.mpr hu_ne1, sub_ne_zero.mpr hu_ne1.symm, hg_ne, hjb, hjuc, hjbc]
        ring
      dsimp only [D, F]; rw [hu_sum, hR_eq, slope_def_field, hh₁_one]
      field_simp [sub_ne_zero.mpr hu_ne1, sub_ne_zero.mpr hu_ne1.symm, hjb]; ring
    have htend := ((hArest_diff.continuousAt.div_const (jacobiThetaProd b Q)).sub
      ((hA2_diff.continuousAt.const_mul c).div_const (jacobiThetaProd (b * c) Q))).tendsto.mono_left
      nhdsWithin_le_nhds |>.add (hasDerivAt_iff_tendsto_slope.mp hh₁_diff.hasDerivAt)
    exact ⟨_, htend.congr' hD_ev.symm⟩
  have hlim_cinv : ∃ L : ℂ, Tendsto D (𝓝[≠] c⁻¹) (𝓝 L) := by
    have hcinv_ne : ∀ n : ℤ, c⁻¹ * Q ^ n ≠ 1 := fun n h ↦ hcQ n <| by
      have := congrArg (c * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, mul_one] at this; exact this.symm
    have hA1_diff : DifferentiableAt ℂ (fun u ↦ appellQSum u b Q) c⁻¹ := by
      simpa only [ite_true, appellQSum] using differentiableAt_appellQ_filter hQ0 hQ hb0
        (inv_ne_zero hc0) (fun _ ↦ True) (fun n _ ↦ hcinv_ne n)
    let Arest₂ : ℂ → ℂ := fun u ↦
      ∑' n : ℤ, if n ≠ 0 then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * (b * c) ^ n /
        (1 - (u * c) * Q ^ n) else 0
    have hArest₂_diff : DifferentiableAt ℂ Arest₂ c⁻¹ := by
      have h' : DifferentiableAt ℂ
          (fun a ↦ ∑' n : ℤ, if n ≠ 0 then (-1 : ℂ) ^ n * Q ^ (n * (n + 1) / 2) * (b * c) ^ n /
            (1 - a * Q ^ n) else 0) (c⁻¹ * c) := by
        rw [inv_mul_cancel₀ hc0]
        exact differentiableAt_appellQ_filter hQ0 hQ hbc0 one_ne_zero (fun n ↦ n ≠ 0) hQ_ne_one
      exact h'.comp c⁻¹ (differentiableAt_id.mul_const c)
    let h₂ : ℂ → ℂ := fun u ↦
      -(eulerProd Q ^ 3 * jacobiThetaProd (u * b * c) Q * jacobiThetaProd c Q) /
        (jacobiThetaProd u Q * jacobiThetaProd b Q * g₁ (u * c) * jacobiThetaProd (b * c) Q)
    have hh₂_diff : DifferentiableAt ℂ h₂ c⁻¹ := by
      have hjcinv : jacobiThetaProd c⁻¹ Q ≠ 0 := by
        rw [jacobiThetaProd_inv' hQ hc0]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc0)) hjc
      have hden_ne : jacobiThetaProd c⁻¹ Q * jacobiThetaProd b Q * g₁ (c⁻¹ * c) *
          jacobiThetaProd (b * c) Q ≠ 0 := by
        rw [inv_mul_cancel₀ hc0, hg₁_one]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hjcinv hjb)
          (neg_ne_zero.mpr (pow_ne_zero 3 hEQ))) hjbc
      have hcbc_ne : c⁻¹ * b * c ≠ 0 := by
        rw [mul_assoc, mul_comm b c, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]; exact hb0
      have hjt_ubc := ((differentiableOn_jacobiThetaProd' hQ).differentiableAt
        (isOpen_compl_singleton.mem_nhds hcbc_ne)).comp c⁻¹
        ((differentiableAt_id.mul_const b).mul_const c)
      have hjt_u := (differentiableOn_jacobiThetaProd' hQ).differentiableAt
        (isOpen_compl_singleton.mem_nhds (inv_ne_zero hc0))
      have hg₁_uc := (hg₁_diff.differentiableAt (isOpen_compl_singleton.mem_nhds (by
          dsimp; rw [inv_mul_cancel₀ hc0]; exact one_ne_zero))).comp
        c⁻¹ (differentiableAt_id.mul_const c)
      exact (((hjt_ubc.const_mul _).mul_const _).neg).div
        (((hjt_u.mul_const _).mul hg₁_uc).mul_const _) hden_ne
    have hh₂_val : h₂ c⁻¹ = -c / jacobiThetaProd (b * c) Q := by
      dsimp only [h₂]
      rw [show c⁻¹ * b * c = b by field_simp [hc0], inv_mul_cancel₀ hc0, hg₁_one,
        jacobiThetaProd_inv' hQ hc0]
      field_simp [hc0, hEQ, hjb, hjc, hjbc]
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0 (inv_ne_zero hc0)
    have hD_ev : D =ᶠ[𝓝[≠] c⁻¹] fun u ↦
        appellQSum u b Q / jacobiThetaProd b Q -
          c * Arest₂ u / jacobiThetaProd (b * c) Q + c⁻¹ * slope h₂ c⁻¹ u := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with u hu hu_ne
      have hu_nec : u ≠ c⁻¹ := hu_ne
      have huΩ := hball u hu hu_nec
      have hu_sum : appellQSum (u * c) (b * c) Q = 1 / (1 - u * c) + Arest₂ u := by
        have hsu := summable_appellQ hQ0 hQ hbc0 (mul_ne_zero huΩ.1 hc0)
          (mul_zpow_ne_one_of_ne_zpow hQ0 fun m ↦ (huΩ.2 m).2)
        rw [appellQSum, hsu.tsum_eq_add_tsum_ite (0 : ℤ)]
        simp only [zpow_zero, mul_one]; congr 1
        · simp
        · exact tsum_congr fun n ↦ by split_ifs <;> simp_all
      have huc1 : u * c - 1 ≠ 0 := fun h ↦ hu_nec <| by
        calc u = u * c * c⁻¹ := (mul_inv_cancel_right₀ hc0 u).symm
          _ = c⁻¹ := by rw [sub_eq_zero.mp h, one_mul]
      have h1uc : 1 - u * c ≠ 0 := fun h ↦ huc1 (by linear_combination -h)
      have hR_eq : R u = h₂ u / (1 - u * c) := by
        dsimp only [R, h₂]; rw [← hg₁_mul (u * c)]
        have hg_ne : g₁ (u * c) ≠ 0 := fun hg0 ↦
          jacobiThetaProd_ne_zero' hQ (fun m ↦ (huΩ.2 m).2)
            (by rw [← hg₁_mul (u * c), hg0, mul_zero])
        have hju := jacobiThetaProd_ne_zero' hQ (fun m ↦ (huΩ.2 m).1)
        field_simp [huc1, h1uc, hg_ne, hju, hjb, hjbc]; ring
      have h_sub : u - c⁻¹ = -(1 - u * c) / c := by field_simp [hc0]; ring
      dsimp only [D, F]; rw [hu_sum, hR_eq, slope_def_field, hh₂_val, h_sub]
      field_simp [hc0, h1uc, hjb, hjbc]; ring
    have htend := ((hA1_diff.continuousAt.div_const (jacobiThetaProd b Q)).sub
      ((hArest₂_diff.continuousAt.const_mul c).div_const (jacobiThetaProd (b * c) Q))).tendsto
      |>.mono_left nhdsWithin_le_nhds
      |>.add ((hasDerivAt_iff_tendsto_slope.mp hh₂_diff.hasDerivAt).const_mul c⁻¹)
    exact ⟨_, htend.congr' hD_ev.symm⟩
  have hlim_step_pos : ∀ w ≠ 0, (∃ L, Tendsto D (𝓝[≠] w) (𝓝 L)) →
      ∃ L', Tendsto D (𝓝[≠] (w * Q)) (𝓝 L') := by
    rintro w hw0 ⟨L, hL⟩
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0 (mul_ne_zero hw0 hQ0)
    have hmap : Tendsto (fun u : ℂ ↦ u * Q⁻¹) (𝓝[≠] (w * Q)) (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht := (by fun_prop : ContinuousAt (fun u : ℂ ↦ u * Q⁻¹) (w * Q)).tendsto
        rw [mul_inv_cancel_right₀ hQ0] at ht; exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu heq
        exact hu (by change u = w * Q; rw [← (heq : u * Q⁻¹ = w), inv_mul_cancel_right₀ hQ0])
    have hev : D =ᶠ[𝓝[≠] (w * Q)] fun u ↦ -(u * Q⁻¹ / b) * D (u * Q⁻¹) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with u hu hu_ne
      have huQΩ : u * Q⁻¹ ∈ Ω := by simpa only [zpow_neg_one] using hΩ_shift (hball u hu hu_ne) (-1)
      have hsh := hD_shift (u * Q⁻¹) huQΩ; rwa [inv_mul_cancel_right₀ hQ0] at hsh
    have hfac : Tendsto (fun u : ℂ ↦ -(u * Q⁻¹ / b)) (𝓝[≠] (w * Q)) (𝓝 (-(w / b))) := by
      have hc := (by fun_prop : ContinuousAt (fun u : ℂ ↦ -(u * Q⁻¹ / b)) (w * Q)).tendsto
      rw [mul_inv_cancel_right₀ hQ0] at hc; exact hc.mono_left nhdsWithin_le_nhds
    exact ⟨-(w / b) * L, (hfac.mul (hL.comp hmap)).congr' hev.symm⟩
  have hlim_step_neg : ∀ w ≠ 0, (∃ L, Tendsto D (𝓝[≠] w) (𝓝 L)) →
      ∃ L', Tendsto D (𝓝[≠] (w * Q⁻¹)) (𝓝 L') := by
    rintro w hw0 ⟨L, hL⟩
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0
      (mul_ne_zero hw0 (inv_ne_zero hQ0))
    have hmap : Tendsto (fun u : ℂ ↦ u * Q) (𝓝[≠] (w * Q⁻¹)) (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht := (by fun_prop : ContinuousAt (fun u : ℂ ↦ u * Q) (w * Q⁻¹)).tendsto
        rw [inv_mul_cancel_right₀ hQ0] at ht; exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu heq
        exact hu (by change u = w * Q⁻¹; rw [← (heq : u * Q = w), mul_inv_cancel_right₀ hQ0])
    have hev : D =ᶠ[𝓝[≠] (w * Q⁻¹)] fun u ↦ -(b / u) * D (u * Q) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with u hu hu_ne
      have huΩ := hball u hu hu_ne
      calc D u = -(b / u) * (-(u / b) * D u) := by field_simp [huΩ.1, hb0]
        _ = -(b / u) * D (u * Q) := by rw [← hD_shift u huΩ]
    have hfac : Tendsto (fun u : ℂ ↦ -(b / u)) (𝓝[≠] (w * Q⁻¹)) (𝓝 (-(b / (w * Q⁻¹)))) :=
      ((continuousAt_const.div continuousAt_id
        (mul_ne_zero hw0 (inv_ne_zero hQ0))).neg).tendsto.mono_left nhdsWithin_le_nhds
    exact ⟨-(b / (w * Q⁻¹)) * L, (hfac.mul (hL.comp hmap)).congr' hev.symm⟩
  have hlim_pow : ∀ (s : ℂ), s ≠ 0 → (∃ L, Tendsto D (𝓝[≠] s) (𝓝 L)) →
      ∀ m : ℤ, ∃ L, Tendsto D (𝓝[≠] (s * Q ^ m)) (𝓝 L) := by
    intro s hs0 hs_lim m
    induction m using Int.induction_on with
    | zero => simpa using hs_lim
    | succ k ih =>
      rw [zpow_add₀ hQ0, zpow_one, ← mul_assoc]
      exact hlim_step_pos _ (mul_ne_zero hs0 (zpow_ne_zero _ hQ0)) ih
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add₀ hQ0, zpow_neg_one, ← mul_assoc]
      exact hlim_step_neg _ (mul_ne_zero hs0 (zpow_ne_zero _ hQ0)) ih
  have hlim_all : ∀ w ≠ 0, ∃ L, Tendsto D (𝓝[≠] w) (𝓝 L) := by
    intro w hw0
    by_cases hwΩ : w ∈ Ω
    · exact ⟨D w, (hD_diff_Ω w hwΩ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    · simp only [Ω, Set.mem_ofPred_eq, not_and_or, not_forall, not_ne_iff] at hwΩ
      rcases hwΩ with hw_zero | ⟨m, hm | hm⟩
      · exact (hw0 hw_zero).elim
      · rw [hm, ← one_mul (Q ^ m)]; exact hlim_pow 1 one_ne_zero hlim_one m
      · rw [show w = c⁻¹ * Q ^ m by field_simp [hc0]; linear_combination hm]
        exact hlim_pow c⁻¹ (inv_ne_zero hc0) hlim_cinv m
  let D_ext : ℂ → ℂ := fun w ↦ limUnder (𝓝[≠] w) D
  have hD_ext_Ω : ∀ w ∈ Ω, D_ext w = D w := fun w hw ↦
    ((hD_diff_Ω w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hD_ext_diff : ∀ w ≠ 0, DifferentiableAt ℂ D_ext w := by
    intro w hw0
    obtain ⟨L, hL⟩ := hlim_all w hw0
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0 hw0
    have hev_eq : D_ext =ᶠ[𝓝[≠] w] D := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with z hz hz_ne
      exact hD_ext_Ω z (hball z hz hz_ne)
    have hcont : ContinuousAt D_ext w := by
      rw [continuousAt_iff_punctured_nhds, show D_ext w = L from hL.limUnder_eq]
      exact hL.congr' hev_eq.symm
    have hdiff_punc : ∀ᶠ z in 𝓝[≠] w, DifferentiableAt ℂ D_ext z := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with z hz hz_ne
      have hz_open : IsOpen (Metric.ball w δ \ {w}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hev_z : D_ext =ᶠ[𝓝 z] D := by
        filter_upwards [hz_open.mem_nhds ⟨hz, hz_ne⟩] with u hu
        exact hD_ext_Ω u (hball u hu.1 hu.2)
      exact (hD_diff_Ω z (hball z hz hz_ne)).congr_of_eventuallyEq hev_z
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_punc hcont).differentiableAt
  have hD_ext_shift : ∀ w ≠ 0, D_ext (w * Q) = -(w / b) * D_ext w := by
    intro w hw0
    obtain ⟨δ, hδ, hball⟩ := exists_punctured_ball_avoiding_lattice hQ0 hQ hc0 hw0
    have hev : (fun z ↦ D_ext (z * Q)) =ᶠ[𝓝[≠] w] fun z ↦ -(z / b) * D_ext z := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)),
        self_mem_nhdsWithin] with z hz hz_ne
      have hzΩ := hball z hz hz_ne
      have hzQΩ : z * Q ∈ Ω := by simpa only [zpow_one] using hΩ_shift hzΩ 1
      rw [hD_ext_Ω (z * Q) hzQΩ, hD_ext_Ω z hzΩ]; exact hD_shift z hzΩ
    have hL : Tendsto (fun z ↦ D_ext (z * Q)) (𝓝[≠] w) (𝓝 (D_ext (w * Q))) :=
      (hD_ext_diff (w * Q) (mul_ne_zero hw0 hQ0)).continuousAt.tendsto.comp
        ((by fun_prop : ContinuousAt (fun z : ℂ ↦ z * Q) w).tendsto.mono_left nhdsWithin_le_nhds)
    have hR : Tendsto (fun z ↦ -(z / b) * D_ext z) (𝓝[≠] w) (𝓝 (-(w / b) * D_ext w)) :=
      (((continuousAt_id.div_const b).neg).mul
        (hD_ext_diff w hw0).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hL (hR.congr' hev.symm)
  have hzero := eq_zero_of_holo_punctured_shift hQ0 hQ hb0 hD_ext_diff hD_ext_shift a ha0
  rw [hD_ext_Ω a ⟨ha0, fun m ↦ ⟨haQ m, hacQ m⟩⟩] at hzero
  exact sub_eq_zero.mp hzero

/-! ### 2. Lemma 3.3(vi): $2 Y_{02}(q) / E(q^2) = \omega(-q) + e_2(q)$ -/

private lemma qPochhammerInf_neg_odd_eq_div' {Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf (-Q) (Q ^ 2) =
      eulerProd (Q ^ 2) ^ 2 / (eulerProd Q * eulerProd (Q ^ 4)) := by
  have hne1 := eulerProd_ne_zero hQ
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos' hQ 2)
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos' hQ 4)
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-Q) (by simpa using hQ : ‖-Q‖ < 1)
  rw [neg_sq, show (-Q) * (-Q) = Q ^ 2 by ring, ← eulerProd_def (-Q),
    ← eulerProd_def (Q ^ 2), eulerProd_neg_eq hQ] at hsplit
  field_simp [hne1, hne2, hne4] at hsplit ⊢
  linear_combination -hsplit

private lemma zpow_not_pow_six {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {k : ℕ} (hk : ¬ 6 ∣ k) (s : ℂ) (hs : ‖s‖ = 1) (m : ℤ) : s * q ^ k ≠ (q ^ 6) ^ m := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_mul, hs, one_mul, norm_pow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ k,
    ← zpow_natCast ‖q‖ 6, ← zpow_mul] at hnorm
  have hinj := zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne hnorm
  exact hk (Int.natCast_dvd_natCast.mp ⟨m, hinj⟩)

private lemma appellQ_term_q6 {q : ℂ} (hq0 : q ≠ 0) (r k : ℕ) (n : ℤ) :
    q ^ r * ((-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) * (q ^ k) ^ n /
      (1 - (-q ^ 3) * (q ^ 6) ^ n)) =
    (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + (3 + (k : ℤ)) * n + (r : ℤ)) / (1 + q ^ (6 * n + 3)) := by
  have hden : 1 - (-q ^ 3) * (q ^ 6) ^ n = 1 + q ^ (6 * n + 3) := by
    rw [neg_mul, sub_neg_eq_add, ← zpow_natCast q 3, ← zpow_natCast q 6, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  have hnum : q ^ r * ((q ^ 6) ^ (n * (n + 1) / 2) * (q ^ k) ^ n) =
      q ^ (3 * n ^ 2 + (3 + (k : ℤ)) * n + (r : ℤ)) := by
    rw [← zpow_natCast q r, ← zpow_natCast q 6, ← zpow_mul, ← zpow_natCast q k, ← zpow_mul,
      show ((6 : ℕ) : ℤ) * (n * (n + 1) / 2) = 3 * n ^ 2 + 3 * n by
        have := two_mul_tri_div n; push_cast; linarith,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; ring
  rw [hden, ← hnum]; ring

/-- Lemma 3.3(vi) (`lem:mudiss` (vi)): for $0 < \lVert q \rVert < 1$ with $q^{2n+1} \ne -1$ for
all $n \in \mathbb{Z}$, $2 Y_{02}(q) / E(q^2) = \omega(-q) + e_2(q)$. -/
theorem two_mul_appellSumY02_div_eulerProd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ -1) :
    2 * appellSumY02 q / eulerProd (q ^ 2) = mockThetaOmega (-q) + etaQuotientDissectE2 q := by
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq6_0 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos' hq 2
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos' hq 3
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_pos' hq 6
  have hne2 := eulerProd_ne_zero hq2
  have hne3 := eulerProd_ne_zero hq3
  have hne6 := eulerProd_ne_zero hq6
  have hne12 := eulerProd_ne_zero (norm_pow_lt_one_pos' hq 12)
  have homega_sum : eulerProd (q ^ 2) * mockThetaOmega (-q) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (2 * n + 1)) := by
    have h12 := appellSumY12_div_eulerProd hq0 hq hq_odd
    rw [appellSumY12_def] at h12; field_simp [hne2] at h12; linear_combination h12
  have hq6n3 : ∀ n : ℤ, (-q ^ 3) * (q ^ 6) ^ n ≠ 1 := fun n h ↦ hq_odd (3 * n + 1) (by
    rw [← zpow_natCast q 3, ← zpow_natCast q 6, ← zpow_mul, neg_mul, ← zpow_add₀ hq0] at h
    have heq : q ^ (((3 : ℕ) : ℤ) + ((6 : ℕ) : ℤ) * n) = -1 := by linear_combination -h
    convert heq using 2; push_cast; ring)
  have hS1_sum : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3)) := by
    refine ((summable_appellQ hq6_0 hq6 (pow_ne_zero 0 hq0)
      (neg_ne_zero.mpr hq3_0) hq6n3).mul_left (q ^ 0)).congr fun n ↦ ?_
    simpa [add_zero] using appellQ_term_q6 hq0 0 0 n
  have hS2_sum : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 7 * n + 2) / (1 + q ^ (6 * n + 3)) := by
    refine ((summable_appellQ hq6_0 hq6 (pow_ne_zero 4 hq0)
      (neg_ne_zero.mpr hq3_0) hq6n3).mul_left (q ^ 2)).congr fun n ↦ ?_
    simpa [show (3 + (4 : ℤ)) = 7 by norm_num] using appellQ_term_q6 hq0 2 4 n
  have hSmid_sum : Summable fun n : ℤ ↦
      -((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 5 * n + 1) / (1 + q ^ (6 * n + 3))) := by
    refine (((summable_appellQ hq6_0 hq6 hq2_0
      (neg_ne_zero.mpr hq3_0) hq6n3).mul_left (q ^ 1)).neg).congr fun n ↦ ?_
    simpa [show (3 + (2 : ℤ)) = 5 by norm_num] using congrArg Neg.neg (appellQ_term_q6 hq0 1 2 n)
  have hmid_eq : (∑' n : ℤ, -((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 5 * n + 1) / (1 + q ^ (6 * n + 3)))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 7 * n + 2) / (1 + q ^ (6 * n + 3)) := by
    rw [← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, ← sub_eq_add_neg]
    have hsign : (-1 : ℂ) ^ (-n - 1) = -((-1 : ℂ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg]
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
      rw [inv_eq_of_mul_eq_one_right hsq]; ring
    have hden : q ^ (6 * (-n - 1) + 3) = (q ^ (6 * n + 3))⁻¹ := by
      rw [← zpow_neg]; congr 1; ring
    have hq_ne : q ^ (6 * n + 3) ≠ 0 := zpow_ne_zero _ hq0
    have hden_eq : 1 + (q ^ (6 * n + 3))⁻¹ = (1 + q ^ (6 * n + 3)) / q ^ (6 * n + 3) := by
      field_simp [hq_ne]; ring
    have hnum : q ^ (3 * (-n - 1) ^ 2 + 5 * (-n - 1) + 1) * q ^ (6 * n + 3) =
        q ^ (3 * n ^ 2 + 7 * n + 2) := by rw [← zpow_add₀ hq0]; congr 1; ring
    rw [hsign, hden, hden_eq, div_div_eq_mul_div]
    calc -(-((-1 : ℂ) ^ n) * q ^ (3 * (-n - 1) ^ 2 + 5 * (-n - 1) + 1) * q ^ (6 * n + 3) /
          (1 + q ^ (6 * n + 3)))
        = (-1 : ℂ) ^ n * (q ^ (3 * (-n - 1) ^ 2 + 5 * (-n - 1) + 1) * q ^ (6 * n + 3)) /
            (1 + q ^ (6 * n + 3)) := by ring
      _ = (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 7 * n + 2) / (1 + q ^ (6 * n + 3)) := by rw [hnum]
  have homega_split : eulerProd (q ^ 2) * mockThetaOmega (-q) =
      (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3))) +
      2 * (q ^ 2 * appellQSum (-q ^ 3) (q ^ 4) (q ^ 6)) := by
    have hterm_split : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (2 * n + 1))) =
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3))) +
        (∑' n : ℤ, -((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 5 * n + 1) / (1 + q ^ (6 * n + 3)))) +
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 7 * n + 2) / (1 + q ^ (6 * n + 3))) := by
      rw [← hS1_sum.tsum_add hSmid_sum, ← (hS1_sum.add hSmid_sum).tsum_add hS2_sum]
      refine tsum_congr fun n ↦ ?_
      have hd1 : 1 + q ^ (2 * n + 1) ≠ 0 := fun h ↦ hq_odd n (eq_neg_of_add_eq_zero_right h)
      have hd3 : 1 + q ^ (6 * n + 3) ≠ 0 := fun h ↦ hq_odd (3 * n + 1) (by
        convert eq_neg_of_add_eq_zero_right h using 2; ring)
      have hcube : (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1) + q ^ (4 * n + 2)) =
          1 + q ^ (6 * n + 3) := by
        have h2 : q ^ (4 * n + 2) = q ^ (2 * n + 1) * q ^ (2 * n + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; ring
        have h3 : q ^ (6 * n + 3) = q ^ (2 * n + 1) * (q ^ (2 * n + 1) * q ^ (2 * n + 1)) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
        rw [h2, h3]; ring
      have hp1 : q ^ (3 * n ^ 2 + 5 * n + 1) = q ^ (3 * n ^ 2 + 3 * n) * q ^ (2 * n + 1) := by
        rw [← zpow_add₀ hq0]; congr 1; ring
      have hp2 : q ^ (3 * n ^ 2 + 7 * n + 2) = q ^ (3 * n ^ 2 + 3 * n) * q ^ (4 * n + 2) := by
        rw [← zpow_add₀ hq0]; congr 1; ring
      rw [hp1, hp2]; field_simp [hd1, hd3]; rw [← hcube]; ring
    have hS2_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 7 * n + 2) / (1 + q ^ (6 * n + 3))) =
        q ^ 2 * appellQSum (-q ^ 3) (q ^ 4) (q ^ 6) := by
      rw [appellQSum, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simpa [show (3 + (4 : ℤ)) = 7 by norm_num] using (appellQ_term_q6 hq0 2 4 n).symm
    rw [homega_sum, hterm_split, hmid_eq, hS2_eq]; ring
  have h36 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) =
      eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 3) * eulerProd (q ^ 12)) := by
    have h := qPochhammerInf_neg_odd_eq_div' hq3
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h; exact h
  have hratio_e2 : eulerProd (q ^ 6) ^ 3 / jacobiThetaProd (-q ^ 3) (q ^ 6) =
      eulerProd (q ^ 2) * etaQuotientDissectE2 q := by
    rw [jacobiThetaProd_def, show (-q ^ 3)⁻¹ * q ^ 6 = -q ^ 3 by field_simp [hq3_0], h36,
      etaQuotientDissectE2_def]
    field_simp [hne2, hne3, hne6, hne12]
  have hS1_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3))) =
      eulerProd (q ^ 2) * etaQuotientDissectE2 q := by
    have hcr := crank_generating_identity hq6_0 hq6 (neg_ne_zero.mpr hq3_0) fun n h ↦
      hq6n3 n (by linear_combination h)
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq6 (-q ^ 3)
    have h1q : 1 - (-q ^ 3) = 1 + q ^ 3 := by ring
    have h1q_ne : 1 + q ^ 3 ≠ 0 := fun h ↦ hq_odd 1 (by
      convert eq_neg_of_add_eq_zero_right h using 1; norm_num)
    rw [h1q, show -q ^ 3 * q ^ 6 = -q ^ 9 by ring] at hshift
    rw [h1q, show -q ^ 3 * q ^ 6 = -q ^ 9 by ring,
      show (-q ^ 3)⁻¹ * q ^ 6 = -q ^ 3 by field_simp [hq3_0]] at hcr
    have hsum_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) /
          (1 - -q ^ 3 * (q ^ 6) ^ n)) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3)) := by
      refine tsum_congr fun n ↦ ?_
      simpa [add_zero] using appellQ_term_q6 hq0 0 0 n
    rw [hsum_eq] at hcr
    have hprod_ne1 : TauCeti.qPochhammerInf (-q ^ 9) (q ^ 6) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 (by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    have hprod_ne2 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 (by rw [norm_neg]; exact hq3)
    have hS1_qp : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 3))) =
        eulerProd (q ^ 6) ^ 2 / TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) ^ 2 := by
      rw [hshift] at hcr ⊢
      field_simp [hne6, h1q_ne, hprod_ne1, hprod_ne2] at hcr ⊢
      linear_combination -hcr
    rw [hS1_qp, h36, etaQuotientDissectE2_def]
    field_simp [hne2, hne3, hne6, hne12]
  have hY02_eq : appellSumY02 q = appellQSum (-q) (q ^ 2) (q ^ 6) := by
    rw [appellSumY02_def, appellQSum]
    refine tsum_congr fun n ↦ ?_
    have hden : 1 - -q * (q ^ 6) ^ n = 1 + q ^ (6 * n + 1) := by
      rw [neg_mul, sub_neg_eq_add, ← zpow_natCast q 6, ← zpow_mul]
      nth_rw 1 [← zpow_one q]; rw [← zpow_add₀ hq0]; congr 2; push_cast; ring
    have hnum : (q ^ 6) ^ (n * (n + 1) / 2) * (q ^ 2) ^ n = q ^ (3 * n ^ 2 + 5 * n) := by
      rw [← zpow_natCast q 6, ← zpow_mul, ← zpow_natCast q 2, ← zpow_mul,
        show ((6 : ℕ) : ℤ) * (n * (n + 1) / 2) = 3 * n ^ 2 + 3 * n by
          have := two_mul_tri_div n; push_cast; linarith, ← zpow_add₀ hq0]
      congr 1; push_cast; ring
    rw [hden, mul_assoc, hnum]
  have hne_q2 : ∀ m : ℤ, q ^ 2 ≠ (q ^ 6) ^ m := fun m ↦ by
    simpa using zpow_not_pow_six hq0 hq (by decide : ¬ 6 ∣ 2) 1 norm_one m
  have hne_nq1 : ∀ m : ℤ, -q ≠ (q ^ 6) ^ m := fun m ↦ by
    rw [show -q = (-1 : ℂ) * q ^ 1 by ring]
    exact zpow_not_pow_six hq0 hq (by decide : ¬ 6 ∣ 1) (-1) (by simp) m
  have hne_nq3 : ∀ m : ℤ, -q ^ 3 ≠ (q ^ 6) ^ m := fun m ↦ by
    rw [show -q ^ 3 = (-1 : ℂ) * q ^ 3 by ring]
    exact zpow_not_pow_six hq0 hq (by decide : ¬ 6 ∣ 3) (-1) (by simp) m
  have hshift_id := appellQSum_shift_identity (Q := q ^ 6) (b := q ^ 2) (c := q ^ 2) (a := -q)
    hq6_0 hq6 hq2_0 hq2_0 (neg_ne_zero.mpr hq0) hne_q2
    (fun m ↦ by
      rw [show q ^ 2 * q ^ 2 = 1 * q ^ 4 by ring]
      exact zpow_not_pow_six hq0 hq (by decide : ¬ 6 ∣ 4) 1 norm_one m)
    hne_q2 hne_nq1 (fun m ↦ by rw [show -q * q ^ 2 = -q ^ 3 by ring]; exact hne_nq3 m)
  rw [show -q * q ^ 2 = -q ^ 3 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
    show -q ^ 3 * q ^ 2 = -q ^ 5 by ring] at hshift_id
  have hjt_42 : jacobiThetaProd (q ^ 4) (q ^ 6) = jacobiThetaProd (q ^ 2) (q ^ 6) := by
    rw [show q ^ 4 = q ^ 6 / q ^ 2 by field_simp [hq2_0]]
    exact jacobiThetaProd_div_self' hq6_0 hq2_0
  have hjt_51 : jacobiThetaProd (-q ^ 5) (q ^ 6) = jacobiThetaProd (-q) (q ^ 6) := by
    rw [show -q ^ 5 = q ^ 6 / (-q) by field_simp [hq0]]
    exact jacobiThetaProd_div_self' hq6_0 (neg_ne_zero.mpr hq0)
  have hj2_ne : jacobiThetaProd (q ^ 2) (q ^ 6) ≠ 0 := jacobiThetaProd_ne_zero' hq6 hne_q2
  have hj1_ne : jacobiThetaProd (-q) (q ^ 6) ≠ 0 := jacobiThetaProd_ne_zero' hq6 hne_nq1
  have hj3_ne : jacobiThetaProd (-q ^ 3) (q ^ 6) ≠ 0 := jacobiThetaProd_ne_zero' hq6 hne_nq3
  rw [hjt_42, hjt_51] at hshift_id
  have hdiff_eq : appellSumY02 q - q ^ 2 * appellQSum (-q ^ 3) (q ^ 4) (q ^ 6) =
      eulerProd (q ^ 2) * etaQuotientDissectE2 q := by
    rw [hY02_eq, ← hratio_e2]
    field_simp [hj1_ne, hj2_ne, hj3_ne] at hshift_id ⊢
    exact hshift_id
  rw [hS1_eq] at homega_split
  field_simp [hne2]
  linear_combination 2 * hdiff_eq - homega_split

/-! ### 3. Assembled $3$-Dissection and the New $\omega(q)$ Identities -/

private lemma rootOfUnity_three_sq_add : 1 + rootOfUnity 3 + rootOfUnity 3 ^ 2 = 0 := by
  have h3 : rootOfUnity 3 ^ 3 = 1 := by
    rw [rootOfUnity_def, ← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * π * I / 3) = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  have hne : rootOfUnity 3 ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    rw [rootOfUnity_def] at hre; push_cast at hre
    rw [show 2 * π * I / (3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hre
    simp only [add_re, mul_re, I_re, mul_zero, I_im, mul_one, one_re, ofReal_re, ofReal_im] at hre
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at hre
    linarith
  exact (mul_eq_zero.mp (by linear_combination h3 :
    (rootOfUnity 3 - 1) * (1 + rootOfUnity 3 + rootOfUnity 3 ^ 2) = 0)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Assembled $3$-dissection of $Y_0(q) + \zeta_3 Y_1(q) + \zeta_3^2 Y_2(q)$ (Section 3.5):
for $0 < \lVert q \rVert < 1$ with $q^{2n+1} \ne -1$ for all $n \in \mathbb{Z}$,
$$
Y_0(q) + \zeta_3 Y_1(q) + \zeta_3^2 Y_2(q) = \frac{E(q^6)}{2}\Big[
  (1 + \zeta_3^2) e_0(q^3) + (1 - \zeta_3^2) - 2 q (1 + \zeta_3^2) e_1(q^3)
  + q^2 (1 + \zeta_3^2) e_2(q^3) - 3 q^2 \zeta_3 \omega(-q^3)\Big].
$$ -/
theorem appellSumY_comb_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ -1) :
    appellSumY 0 q + rootOfUnity 3 * appellSumY 1 q + rootOfUnity 3 ^ 2 * appellSumY 2 q =
      (eulerProd (q ^ 6) / 2) *
        ((1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE0 (q ^ 3) + (1 - rootOfUnity 3 ^ 2) -
          2 * q * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE1 (q ^ 3) +
          q ^ 2 * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE2 (q ^ 3) -
          3 * q ^ 2 * rootOfUnity 3 * mockThetaOmega (-q ^ 3)) := by
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos' hq 3
  have hq6 : ∀ n : ℤ, q ^ (6 * n + 1) ≠ -1 := fun n ↦ by
    simpa [show 2 * (3 * n) + 1 = 6 * n + 1 by ring] using hq_odd (3 * n)
  have hq3_odd := zpow_odd_ne_neg_one hq3_0 hq3
  have hq3_6 : ∀ n : ℤ, (q ^ 3) ^ (6 * n + 1) ≠ -1 := fun n ↦ by
    simpa [show 2 * (3 * n) + 1 = 6 * n + 1 by ring] using hq3_odd (3 * n)
  have hne6 := eulerProd_ne_zero (norm_pow_lt_one_pos' hq 6)
  have hpow6 : (q ^ 3) ^ 2 = q ^ 6 := by ring
  have hY02_sub := appellSumY0_sub_appellSumY2 hq0 hq hq6
  have hY0_diss := appellSumY0_three_dissection hq0 hq hq6
  have hY1_diss := appellSumY1_three_dissection hq0
  have hY00 := appellSumY00_div_eulerProd hq3_0 hq3 hq3_6
  have hY01 := appellSumY01_div_eulerProd hq3_0 hq3 hq3_6
  have hY02 := two_mul_appellSumY02_div_eulerProd hq3_0 hq3 hq3_odd
  have hY12 := appellSumY12_div_eulerProd hq3_0 hq3 hq3_odd
  rw [hpow6] at hY00 hY01 hY02 hY12
  have hY00' : appellSumY00 (q ^ 3) =
      (eulerProd (q ^ 6) / 2) * (etaQuotientDissectE0 (q ^ 3) + 1) := by
    field_simp [hne6] at hY00 ⊢; linear_combination hY00
  have hY01' : appellSumY01 (q ^ 3) = -eulerProd (q ^ 6) * etaQuotientDissectE1 (q ^ 3) := by
    field_simp [hne6] at hY01 ⊢; linear_combination hY01
  have hY02' : appellSumY02 (q ^ 3) =
      (eulerProd (q ^ 6) / 2) * (mockThetaOmega (-q ^ 3) + etaQuotientDissectE2 (q ^ 3)) := by
    field_simp [hne6] at hY02 ⊢; linear_combination hY02
  have hY12' : appellSumY12 (q ^ 3) = -eulerProd (q ^ 6) * mockThetaOmega (-q ^ 3) := by
    field_simp [hne6] at hY12 ⊢; linear_combination hY12
  have hY2' : appellSumY 2 q = appellSumY 0 q - eulerProd (q ^ 6) := by
    linear_combination -hY02_sub
  rw [hY2', hY0_diss, hY1_diss, appellSumY10_eq_zero, appellSumY11_eq_zero,
    hY00', hY01', hY02', hY12']
  linear_combination (eulerProd (q ^ 6) / 2) * q ^ 2 * mockThetaOmega (-q ^ 3) *
    rootOfUnity_three_sq_add

/-- Pure $q$-series form of the new $\omega(-q^3)$ identity (`eq:NEWOMEGA`): for
$0 < \lVert q \rVert < 1$ with $q^{2n+1} \ne -1$ for all $n \in \mathbb{Z}$,
$$
2 q^2 \omega(-q^3) = -\frac{2i}{\sqrt{3}}
  - \frac{2}{3} \frac{E(q)^2 E(q^4)^2}{E(q^2)^2 E(q^6)}
  + \frac{4}{3} \frac{e^{\pi i / 3}}{E(q^6)}
    \sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^n q^{n^2 + n}}{1 + q^{2n + 1}}.
$$ -/
theorem new_omega_identity_q {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ -1) :
    2 * q ^ 2 * mockThetaOmega (-q ^ 3) =
      -2 * I / (Real.sqrt 3 : ℂ) -
        (2 / 3) * (eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2 /
          (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6))) +
        (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ (n ^ 2 + n) /
            (1 + q ^ (2 * n + 1)) := by
  have hne6 := eulerProd_ne_zero (norm_pow_lt_one_pos' hq 6)
  rw [appellSum_three_split hq0 hq hq_odd, appellSumY_comb_eq hq0 hq hq_odd,
    eta_quotient_three_dissection hq0 hq]
  have h1 : Complex.exp (π * I / 3) * rootOfUnity 3 = -1 := by
    rw [rootOfUnity_def, ← Complex.exp_add]; push_cast
    rw [show π * I / 3 + 2 * π * I / (3 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have h2 : Complex.exp (π * I / 3) * (1 + rootOfUnity 3 ^ 2) = 1 := by
    linear_combination Complex.exp (π * I / 3) * rootOfUnity_three_sq_add - h1
  have h3 : Complex.exp (π * I / 3) * (1 - rootOfUnity 3 ^ 2) = I * (Real.sqrt 3 : ℂ) := by
    have hexp_sq : Complex.exp (π * I / 3) * rootOfUnity 3 ^ 2 = Complex.exp (-π * I / 3) := by
      rw [rootOfUnity_def, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast
      rw [show π * I / 3 + (2 : ℂ) * (2 * π * I / 3) = -π * I / 3 + 2 * π * I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    calc Complex.exp (π * I / 3) * (1 - rootOfUnity 3 ^ 2)
        = Complex.exp (π * I / 3) - Complex.exp (π * I / 3) * rootOfUnity 3 ^ 2 := by ring
      _ = Complex.exp (π * I / 3) - Complex.exp (-π * I / 3) := by rw [hexp_sq]
      _ = I * (Real.sqrt 3 : ℂ) := by linear_combination -exp_pi_I_div_three_sub_neg
  have hsqrt3_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hconst : -2 * I / (Real.sqrt 3 : ℂ) + (2 / 3) * (I * (Real.sqrt 3 : ℂ)) = 0 := by
    field_simp [hsqrt3_ne]; rw [hsqrt3_sq]; ring
  have hmain : (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) *
        ((eulerProd (q ^ 6) / 2) *
          ((1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE0 (q ^ 3) + (1 - rootOfUnity 3 ^ 2) -
            2 * q * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE1 (q ^ 3) +
            q ^ 2 * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE2 (q ^ 3) -
            3 * q ^ 2 * rootOfUnity 3 * mockThetaOmega (-q ^ 3))) =
      (2 / 3) * (etaQuotientDissectE0 (q ^ 3) + I * (Real.sqrt 3 : ℂ) -
        2 * q * etaQuotientDissectE1 (q ^ 3) + q ^ 2 * etaQuotientDissectE2 (q ^ 3) +
        3 * q ^ 2 * mockThetaOmega (-q ^ 3)) := by
    have hE : (4 / 3 : ℂ) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) *
        (eulerProd (q ^ 6) / 2) = (2 / 3) * Complex.exp (π * I / 3) := by
      field_simp [hne6]; ring
    rw [← mul_assoc, hE]
    calc (2 / 3 : ℂ) * Complex.exp (π * I / 3) *
          ((1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE0 (q ^ 3) + (1 - rootOfUnity 3 ^ 2) -
            2 * q * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE1 (q ^ 3) +
            q ^ 2 * (1 + rootOfUnity 3 ^ 2) * etaQuotientDissectE2 (q ^ 3) -
            3 * q ^ 2 * rootOfUnity 3 * mockThetaOmega (-q ^ 3))
        = (2 / 3) *
          ((Complex.exp (π * I / 3) * (1 + rootOfUnity 3 ^ 2)) * etaQuotientDissectE0 (q ^ 3) +
            Complex.exp (π * I / 3) * (1 - rootOfUnity 3 ^ 2) -
            2 * q * (Complex.exp (π * I / 3) * (1 + rootOfUnity 3 ^ 2)) *
              etaQuotientDissectE1 (q ^ 3) +
            q ^ 2 * (Complex.exp (π * I / 3) * (1 + rootOfUnity 3 ^ 2)) *
              etaQuotientDissectE2 (q ^ 3) -
            3 * q ^ 2 * (Complex.exp (π * I / 3) * rootOfUnity 3) * mockThetaOmega (-q ^ 3)) := by
              ring
      _ = _ := by rw [h1, h2, h3]; ring
  rw [hmain]
  linear_combination -hconst

/-- Dedekind $\eta$-quotient form of the new $\omega(-q^3)$ identity (`eq:NEWOMEGA`, Section 1):
for $\tau \in \mathbb{H}$ with $q = e^{2\pi i \tau}$,
$$
2 q^2 \omega(-q^3) = -\frac{2i}{\sqrt{3}}
  - \frac{2}{3} \frac{\eta(\tau)^2 \eta(4\tau)^2}{\eta(2\tau)^2 \eta(6\tau)}
  + \frac{4}{3} \frac{e^{\pi i / 3}}{E(q^6)}
    \sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^n q^{n^2 + n}}{1 + q^{2n + 1}}.
$$ -/
theorem new_omega_identity_eta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * π * I * τ)
    2 * q ^ 2 * mockThetaOmega (-q ^ 3) =
      -2 * I / (Real.sqrt 3 : ℂ) -
        (2 / 3) * (ModularForm.eta τ ^ 2 * ModularForm.eta (4 * τ) ^ 2 /
          (ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ))) +
        (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ (n ^ 2 + n) /
            (1 + q ^ (2 * n + 1)) := by
  intro q
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have heta : ModularForm.eta τ ^ 2 * ModularForm.eta (4 * τ) ^ 2 /
        (ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (6 * τ)) =
      eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2 / (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6)) := by
    rw [dedekindEta_eq_exp_mul_eulerProd hτ,
      dedekindEta_eq_exp_mul_eulerProd (by simp [hτ] : 0 < (4 * τ).im),
      dedekindEta_eq_exp_mul_eulerProd (by simp [hτ] : 0 < (2 * τ).im),
      dedekindEta_eq_exp_mul_eulerProd (by simp [hτ] : 0 < (6 * τ).im)]
    have hp2 : Complex.exp (2 * π * I * (2 * τ)) = q ^ 2 := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp4 : Complex.exp (2 * π * I * (4 * τ)) = q ^ 4 := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp6 : Complex.exp (2 * π * I * (6 * τ)) = q ^ 6 := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hp2, hp4, hp6]
    have hexp_cancel :
        Complex.exp (2 * π * I * τ / 24) ^ 2 * Complex.exp (2 * π * I * (4 * τ) / 24) ^ 2 =
        Complex.exp (2 * π * I * (2 * τ) / 24) ^ 2 * Complex.exp (2 * π * I * (6 * τ) / 24) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have he_ne : Complex.exp (2 * π * I * (2 * τ) / 24) ^ 2 *
        Complex.exp (2 * π * I * (6 * τ) / 24) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
    calc (Complex.exp (2 * π * I * τ / 24) * eulerProd (Complex.exp (2 * π * I * τ))) ^ 2 *
          (Complex.exp (2 * π * I * (4 * τ) / 24) * eulerProd (q ^ 4)) ^ 2 /
          ((Complex.exp (2 * π * I * (2 * τ) / 24) * eulerProd (q ^ 2)) ^ 2 *
            (Complex.exp (2 * π * I * (6 * τ) / 24) * eulerProd (q ^ 6)))
        = (Complex.exp (2 * π * I * τ / 24) ^ 2 * Complex.exp (2 * π * I * (4 * τ) / 24) ^ 2) *
            (eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2) /
          ((Complex.exp (2 * π * I * (2 * τ) / 24) ^ 2 * Complex.exp (2 * π * I * (6 * τ) / 24)) *
            (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6))) := by dsimp only [q]; ring
      _ = eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2 /
            (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6)) := by
          rw [hexp_cancel, mul_div_mul_left _ _ he_ne]
  rw [heta]
  exact new_omega_identity_q hq0 hq (zpow_odd_ne_neg_one hq0 hq)

/-- Appell–Lerch $\mu$ form of the new $\omega(-q^3)$ identity (Section 3.5): for
$\tau \in \mathbb{H}$ with $q = e^{2\pi i \tau}$,
$$
2 q^2 \omega(-q^3) = -\frac{2i}{\sqrt{3}}
  - \frac{2}{3} \frac{E(q)^2 E(q^4)^2}{E(q^2)^2 E(q^6)}
  - \frac{4}{\sqrt{3}} \exp\!\left(-\frac{\pi i \tau}{2} - \frac{\pi i}{6}\right)
    \mu\!\left(\tau + \frac{1}{2}, \frac{1}{3}; 2\tau\right).
$$ -/
theorem new_omega_identity_mu {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * π * I * τ)
    2 * q ^ 2 * mockThetaOmega (-q ^ 3) =
      -2 * I / (Real.sqrt 3 : ℂ) -
        (2 / 3) * (eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2 /
          (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6))) -
        (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 - π * I / 6) *
          appellLerchMu (τ + 1 / 2) (1 / 3) (2 * τ) := by
  intro q
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  rw [new_omega_identity_q hq0 hq (zpow_odd_ne_neg_one hq0 hq)]
  have hmu_eq :
      -(4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 - π * I / 6) *
        appellLerchMu (τ + 1 / 2) (1 / 3) (2 * τ) =
      (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ (n ^ 2 + n) /
          (1 + q ^ (2 * n + 1)) := by
    rw [appellLerchMu_def, jacobiThetaZwegers_one_third_two_mul hτ,
      show Complex.exp (12 * π * I * τ) = q ^ 6 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (1 / 3)) /
          (1 - Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ + 1 / 2)))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ n * q ^ (n ^ 2 + n) /
          (1 + q ^ (2 * n + 1)) := by
      refine tsum_congr fun n ↦ ?_
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (1 / 3)) =
          rootOfUnity 3 ^ n * q ^ (n ^ 2 + n) := by
        dsimp only [q]
        rw [Complex.exp_add, mul_comm, rootOfUnity_def, ← Complex.exp_int_mul,
          ← Complex.exp_int_mul]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      have hden : 1 - Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ + 1 / 2)) =
          1 + q ^ (2 * n + 1) := by
        have hexp : Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ + 1 / 2)) =
            -q ^ (2 * n + 1) := by
          dsimp only [q]
          rw [show 2 * π * I * (n : ℂ) * (2 * τ) + 2 * π * I * (τ + 1 / 2) =
                π * I + ((2 * n + 1 : ℤ) : ℂ) * (2 * π * I * τ) by push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul]
          ring
        rw [hexp, sub_neg_eq_add]
      rw [hnum, hden, mul_assoc]
    rw [hsum]
    have hpref : -(4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 - π * I / 6) *
          (Complex.exp (π * I * (τ + 1 / 2)) /
            (-Real.sqrt 3 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6))) =
        (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) := by
      have hsqrt3_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
        rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      have hne6 := eulerProd_ne_zero (norm_pow_lt_one_pos' hq 6)
      have he_ne : Complex.exp (π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
      have hexp_comb : Complex.exp (-π * I * τ / 2 - π * I / 6) *
            Complex.exp (π * I * (τ + 1 / 2)) =
          Complex.exp (π * I / 3) * Complex.exp (π * I * τ / 2) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc -(4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 - π * I / 6) *
            (Complex.exp (π * I * (τ + 1 / 2)) /
              (-Real.sqrt 3 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)))
          = 4 * (Complex.exp (-π * I * τ / 2 - π * I / 6) * Complex.exp (π * I * (τ + 1 / 2))) /
              (((Real.sqrt 3 : ℂ)) ^ 2 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)) := by
              field_simp [hsqrt3_ne, he_ne, hne6]
        _ = 4 * (Complex.exp (π * I / 3) * Complex.exp (π * I * τ / 2)) /
              (3 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)) := by
              rw [hexp_comb, hsqrt3_sq]
        _ = (4 / 3) * (Complex.exp (π * I / 3) / eulerProd (q ^ 6)) := by
              field_simp [he_ne, hne6]
    rw [← mul_assoc, hpref]
  linear_combination -hmu_eq

/-- Rescaled ($\tau \mapsto \tau / 6$) Appell–Lerch $\mu$ and Dedekind $\eta$ form of the new
$\omega$ identity (Section 3.2): for $\tau \in \mathbb{H}$,
$$
2 e^{2\pi i \tau / 3} \omega(-e^{\pi i \tau}) = -\frac{2i}{\sqrt{3}}
  - \frac{2}{3} \frac{\eta(\tau / 6)^2 \eta(2\tau / 3)^2}{\eta(\tau / 3)^2 \eta(\tau)}
  - \frac{4}{\sqrt{3}} \exp\!\left(-\frac{\pi i \tau}{12} - \frac{\pi i}{6}\right)
    \mu\!\left(\frac{\tau}{6} + \frac{1}{2}, \frac{1}{3}; \frac{\tau}{3}\right).
$$ -/
theorem new_omega_identity_mu_div_six {τ : ℂ} (hτ : 0 < τ.im) :
    2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (-Complex.exp (π * I * τ)) =
      -2 * I / (Real.sqrt 3 : ℂ) -
        (2 / 3) * (ModularForm.eta (τ / 6) ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2 /
          (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta τ)) -
        (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 12 - π * I / 6) *
          appellLerchMu (τ / 6 + 1 / 2) (1 / 3) (τ / 3) := by
  have hτ6 : 0 < (τ / 6).im := by rw [div_ofNat_im]; positivity
  have hmu := new_omega_identity_mu hτ6
  have heta := new_omega_identity_eta hτ6
  have hq0 : Complex.exp (2 * π * I * (τ / 6)) ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖Complex.exp (2 * π * I * (τ / 6))‖ < 1 := norm_exp_two_pi_I_lt_one hτ6
  have hq_id := new_omega_identity_q hq0 hq (zpow_odd_ne_neg_one hq0 hq)
  dsimp only at hmu heta
  have heta_eq :
      eulerProd (Complex.exp (2 * π * I * (τ / 6))) ^ 2 *
        eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 4) ^ 2 /
        (eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 2) ^ 2 *
          eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 6)) =
      ModularForm.eta (τ / 6) ^ 2 * ModularForm.eta (2 * τ / 3) ^ 2 /
        (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta τ) := by
    rw [show 4 * (τ / 6) = 2 * τ / 3 by ring, show 2 * (τ / 6) = τ / 3 by ring,
      show 6 * (τ / 6) = τ by ring] at heta
    linear_combination -(3 / 2 : ℂ) * (heta - hq_id)
  rw [heta_eq] at hmu
  have hp2 : Complex.exp (2 * π * I * (τ / 6)) ^ 2 = Complex.exp (2 * π * I * τ / 3) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp3 : Complex.exp (2 * π * I * (τ / 6)) ^ 3 = Complex.exp (π * I * τ) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hp2, hp3, show -π * I * (τ / 6) / 2 - π * I / 6 = -π * I * τ / 12 - π * I / 6 by ring,
    show 2 * (τ / 6) = τ / 3 by ring] at hmu
  exact hmu

end Papers.arxiv_2510_21157
