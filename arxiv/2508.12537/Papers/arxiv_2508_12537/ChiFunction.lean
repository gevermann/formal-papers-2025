module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.Defs
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Entire Function $\chi(u, z; q)$ (Appendix C and Eq. 6.15)

Formalization of Appendix C (`Chi-Section`) and the pole-cancellation identity (eq. 6.15) of
Sergey Sergeev, *On algebraic structures underlying the rational Kashiwara-Miwa-type models*
(`arXiv:2508.12537v1`), under standard Lean axioms:

- Absolute convergence, continuity in $z$, and evaluation at $z = 0$ via Euler's identity.
- Polynomial specialization $\chi(u, q^{-2m}; q) = u^m \mathsf{P}_m(u)$ (eq. C.2).
- The four $q$-difference equations in $u$ and $z$ (eqs. `Bchieq`, C.4a, C.4b, C.5).
- The Wronskian identity (`BWr`, eq. C.6) and the pole-cancellation law
  $\chi(q^{-m}, z; q) = z^m \chi(q^m, z; q)$ (eq. 6.15).
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

private lemma chi_norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; have h0 : 0 ≤ ‖q‖ := norm_nonneg q; nlinarith

private lemma chi_qPochhammer_self_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) :
    qPochhammer Q Q m ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ h
  have hn : ‖Q * Q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le)
      (norm_nonneg _)) (by simpa using hQ)
  rw [h, norm_one] at hn; exact lt_irrefl 1 hn

private lemma chi_exists_pos_le_norm_qPochhammer {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖qPochhammer Q Q m‖ := by
  have hinf_pos : 0 < ‖qPochhammerInf Q Q‖ :=
    norm_pos_iff.mpr (qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ)
  have hev : ∀ᶠ m in Filter.atTop, ‖qPochhammerInf Q Q‖ / 2 < ‖qPochhammer Q Q m‖ :=
    (TauCeti.tendsto_qPochhammer hQ Q).norm.eventually (lt_mem_nhds (half_lt_self hinf_pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℝ := insert (‖qPochhammerInf Q Q‖ / 2)
    ((Finset.range N).image (fun m => ‖qPochhammer Q Q m‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr fun y hy => ?_, fun m => ?_⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · positivity
    · rcases Finset.mem_image.mp hy' with ⟨m, _, rfl⟩
      exact norm_pos_iff.mpr (chi_qPochhammer_self_ne_zero hQ m)
  · by_cases hm : m < N
    · exact Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
    · exact le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) (hN m (not_lt.mp hm)).le

private lemma chi_nat_two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩

private lemma summable_chi_majorant {q u : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ g : ℕ → ℝ, Summable g ∧
      ∀ (z : ℂ), ‖z‖ ≤ R → ∀ n : ℕ, ‖chiTerm q u z n‖ ≤ g n := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  obtain ⟨δ, hδpos, hδ⟩ := chi_exists_pos_le_norm_qPochhammer hq2
  have h1q2 : 0 < 1 - ‖q ^ 2‖ := sub_pos.mpr hq2
  set M : ℝ := Real.exp (max R 0 / (1 - ‖q ^ 2‖))
  have hMpos : 0 < M := Real.exp_pos _
  refine ⟨fun n => (M / δ) * (‖q‖ ^ (n * (n + 1)) * ‖u‖ ^ (2 * n)), ?_, ?_⟩
  · have htend : Tendsto (fun n : ℕ => ‖q‖ ^ (n + 1) * ‖u‖ ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ‖q‖ ^ (n + 1)) atTop (nhds 0) := by
        simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).mul_const
          ‖q‖
      simpa using h1.mul_const (‖u‖ ^ 2)
    have hev : ∀ᶠ n : ℕ in atTop, ‖q‖ ^ (n + 1) * ‖u‖ ^ 2 ≤ 1 / 2 :=
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hgeom : Summable (fun n : ℕ => (M / δ) * (1 / 2 : ℝ) ^ (n + N)) := by
      have hg : Summable (fun n : ℕ => (M / δ) * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      exact (summable_nat_add_iff N).mpr hg
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hMpos.le hδpos.le)
    have hpow_eq : ‖q‖ ^ ((n + N) * (n + N + 1)) * ‖u‖ ^ (2 * (n + N)) =
        (‖q‖ ^ (n + N + 1) * ‖u‖ ^ 2) ^ (n + N) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n + N + 1) (n + N)]
    rw [hpow_eq]
    exact pow_le_pow_left₀ (by positivity) (hN (n + N) (Nat.le_add_left N n)) (n + N)
  · intro z hz n
    rw [chiTerm_def, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow, norm_pow]
    have hnum : ‖qPochhammer z (q ^ 2) n‖ ≤ M := by
      refine le_trans (QCalculus.norm_qPochhammer_le_exp z hq2 n) ?_
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_trans hz (le_max_left R 0)) h1q2.le)
    have hdiv : ‖qPochhammer z (q ^ 2) n‖ / ‖qPochhammer (q ^ 2) (q ^ 2) n‖ ≤ M / δ :=
      div_le_div₀ hMpos.le hnum hδpos (hδ n)
    calc ‖q‖ ^ (n * (n + 1)) * (‖qPochhammer z (q ^ 2) n‖ / ‖qPochhammer (q ^ 2) (q ^ 2) n‖) *
          ‖u‖ ^ (2 * n)
        = (‖qPochhammer z (q ^ 2) n‖ / ‖qPochhammer (q ^ 2) (q ^ 2) n‖) *
            (‖q‖ ^ (n * (n + 1)) * ‖u‖ ^ (2 * n)) := by ring
      _ ≤ (M / δ) * (‖q‖ ^ (n * (n + 1)) * ‖u‖ ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- Absolute summability of the series defining $\chi(u, z; q)$ for all $u, z \in \mathbb{C}$. -/
theorem summable_norm_chiTerm {q u z : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖chiTerm q u z n‖) := by
  obtain ⟨g, hg, hle⟩ := summable_chi_majorant (q := q) (u := u) hq ‖z‖
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hle z le_rfl) hg

/-- Summability of the series defining $\chi(u, z; q)$ for all $u, z \in \mathbb{C}$. -/
theorem summable_chiTerm {q u z : ℂ} (hq : ‖q‖ < 1) : Summable (chiTerm q u z) :=
  (summable_norm_chiTerm hq).of_norm

private lemma continuous_qPochhammer_left (Q : ℂ) (n : ℕ) :
    Continuous (fun z : ℂ => qPochhammer z Q n) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [qPochhammer_succ]
    exact ih.mul (continuous_const.sub (continuous_id.mul continuous_const))

/-- Continuity of $\chi(u, z; q)$ along convergent sequences in $z$. -/
theorem tendsto_chiFn_of_tendsto {q u : ℂ} (hq : ‖q‖ < 1) {w : ℕ → ℂ} {z₀ : ℂ}
    (hw : Tendsto w atTop (nhds z₀)) :
    Tendsto (fun N : ℕ => chiFn q u (w N)) atTop (nhds (chiFn q u z₀)) := by
  obtain ⟨g, hg, hle⟩ := summable_chi_majorant (q := q) (u := u) hq (‖z₀‖ + 1)
  have hbd : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ‖chiTerm q u (w N) n‖ ≤ g n := by
    have hev : ∀ᶠ N : ℕ in atTop, ‖w N‖ < ‖z₀‖ + 1 :=
      hw.norm.eventually (gt_mem_nhds (lt_add_one ‖z₀‖))
    exact hev.mono fun N hN n => hle (w N) hN.le n
  have hpt : ∀ n : ℕ, Tendsto (fun N : ℕ => chiTerm q u (w N) n) atTop (nhds (chiTerm q u z₀ n)) :=
    fun n => by
      have hcont : Continuous (fun z : ℂ => chiTerm q u z n) := by
        simp_rw [chiTerm_def]
        exact ((continuous_const.mul ((continuous_qPochhammer_left (q ^ 2) n).div_const _)).mul
          continuous_const)
      exact (hcont.tendsto z₀).comp hw
  simp_rw [chiFn_def]
  exact tendsto_tsum_of_dominated_convergence hg hpt hbd

/-- Evaluation at $z = 0$: $\chi(u, 0; q) = (q^2 u^2; q^2)_\infty$. -/
theorem chiFn_zero {q u : ℂ} (hq : ‖q‖ < 1) :
    chiFn q u 0 = qPochhammerInf (q ^ 2 * u ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  rw [chiFn_def, ← QCalculus.tsum_euler_qPochhammerInf hq2 (q ^ 2 * u ^ 2)]
  refine tsum_congr fun n => ?_
  rw [chiTerm_def]
  have hqp0 : qPochhammer (0 : ℂ) (q ^ 2) n = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [qPochhammer_succ, ih]; ring
  have hqpow : (q ^ 2) ^ (n.choose 2) * (q ^ 2 * u ^ 2) ^ n = q ^ (n * (n + 1)) * u ^ (2 * n) := by
    rw [Nat.choose_two_right, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_div_cancel' (chi_nat_two_dvd_mul_pred n)]
    have hexp : q ^ (n * (n - 1)) * q ^ (2 * n) = q ^ (n * (n + 1)) := by
      rw [← pow_add]; congr 1
      cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
    linear_combination u ^ (2 * n) * hexp
  rw [hqp0]
  linear_combination ((-1 : ℂ) ^ n / qPochhammer (q ^ 2) (q ^ 2) n) * hqpow.symm

/-- Polynomial specialization $\chi(u, q^{-2m}; q) = u^m \mathsf{P}_m(u)$
(Appendix C, eq. C.2). -/
theorem chiFn_pow_neg_two_mul {q u : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) (m : ℕ) :
    chiFn q u (q ^ (-(2 * (m : ℤ)))) = u ^ m * polyP q m u := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have harg : q ^ (-(2 * (m : ℤ))) = ((q ^ 2) ^ m)⁻¹ := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_neg]; congr 1
  rw [chiFn_def, harg, tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [polyP_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [chiTerm_def,
      QCalculus.qPochhammer_inv_pow_eq hq20 hnm (chi_qPochhammer_self_ne_zero hq2 (m - n)),
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 hnm]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
    have hu_pow : u ^ m * u ^ ((2 * (n : ℤ)) - (m : ℤ)) = u ^ (2 * n) := by
      rw [← zpow_natCast u m, ← zpow_add₀ hu, ← zpow_natCast u (2 * n)]
      congr 1; push_cast; ring
    have hq_pow : q ^ (n * (n + 1)) * (q ^ 2) ^ (n.choose 2) * ((q ^ 2) ^ (m * n))⁻¹ =
        q ^ (-(2 * ((n : ℤ) * ((m : ℤ) - (n : ℤ))))) := by
      rw [Nat.choose_two_right, ← pow_mul, Nat.mul_div_cancel' (chi_nat_two_dvd_mul_pred n),
        ← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]
      congr 1
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring
    have hqp1 : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := chi_qPochhammer_self_ne_zero hq2 n
    have hqp2 : qPochhammer (q ^ 2) (q ^ 2) (m - n) ≠ 0 := chi_qPochhammer_self_ne_zero hq2 (m - n)
    calc (-1 : ℂ) ^ n * q ^ (n * (n + 1)) *
          ((-1 : ℂ) ^ n * (q ^ 2) ^ (n.choose 2) * ((q ^ 2) ^ (m * n))⁻¹ *
            (qPochhammer (q ^ 2) (q ^ 2) m / qPochhammer (q ^ 2) (q ^ 2) (m - n)) /
            qPochhammer (q ^ 2) (q ^ 2) n) * u ^ (2 * n)
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (q ^ (n * (n + 1)) * (q ^ 2) ^ (n.choose 2) * ((q ^ 2) ^ (m * n))⁻¹) *
          (qPochhammer (q ^ 2) (q ^ 2) m /
            (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) (m - n))) *
          u ^ (2 * n) := by field_simp [hqp1, hqp2]
      _ = u ^ m * (u ^ ((2 * (n : ℤ)) - (m : ℤ)) *
            q ^ (-(2 * ((n : ℤ) * ((m : ℤ) - (n : ℤ))))) *
            (qPochhammer (q ^ 2) (q ^ 2) m /
              (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) (m - n)))) := by
          rw [hsign, one_mul, hq_pow, ← hu_pow]; ring
  · intro n hn
    have hmn : m < n := Nat.lt_of_succ_le (not_lt.mp (by simpa [Finset.mem_range] using hn))
    rw [chiTerm_def]
    have hzero : qPochhammer ((q ^ 2) ^ m)⁻¹ (q ^ 2) n = 0 := by
      by_contra hne
      rw [← ne_eq, qPochhammer_ne_zero_iff] at hne
      exact hne m hmn (inv_mul_cancel₀ (pow_ne_zero m hq20))
    rw [hzero, zero_div, mul_zero, zero_mul]

/-- Fundamental $q$-difference equation for $\chi(u, z; q)$ in $u$
(Appendix C, eq. `Bchieq`). -/
theorem chiFn_diff_u {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    chiFn q (u / q) z = (1 - u ^ 2) * chiFn q u z + z * u ^ 2 * chiFn q (q * u) z := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  have hs0 : Summable (chiTerm q (u / q) z) := summable_chiTerm hq
  have hs1 : Summable (chiTerm q u z) := summable_chiTerm hq
  have hs2 : Summable (chiTerm q (q * u) z) := summable_chiTerm hq
  rw [chiFn_def, chiFn_def, chiFn_def, hs0.tsum_eq_zero_add, sub_mul, one_mul]
  nth_rw 1 [hs1.tsum_eq_zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left]
  have h0 : chiTerm q (u / q) z 0 = chiTerm q u z 0 := by simp [chiTerm_def]
  have hstep : ∀ n : ℕ,
      chiTerm q (u / q) z (n + 1) =
        chiTerm q u z (n + 1) - u ^ 2 * chiTerm q u z n +
          z * u ^ 2 * chiTerm q (q * u) z n := by
    intro n
    have hqp : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := chi_qPochhammer_self_ne_zero hq2 n
    have hne : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := fun h =>
      chi_qPochhammer_self_ne_zero hq2 (n + 1)
        (by rw [qPochhammer_succ, ← pow_succ' (q ^ 2), h, mul_zero])
    rw [chiTerm_def, chiTerm_def, chiTerm_def, chiTerm_def]
    rw [qPochhammer_succ z (q ^ 2) n, qPochhammer_succ (q ^ 2) (q ^ 2) n, ← pow_succ' (q ^ 2) n]
    have hqpow : q ^ ((n + 1) * (n + 1 + 1)) = q ^ (n * (n + 1)) * (q ^ 2) ^ (n + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hu1 : (u / q) ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 / (q ^ 2) ^ (n + 1) := by
      rw [div_pow, ← pow_mul q 2 (n + 1), ← pow_add]; congr 2
    have hu2 : u ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 := by rw [← pow_add]; congr 1
    have hu3 : (q * u) ^ (2 * n) = (q ^ 2) ^ n * u ^ (2 * n) := by
      rw [mul_pow, ← pow_mul q 2 n]
    have hq2n_ne : (q ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hq0)
    rw [hqpow, hu1, hu2, hu3, pow_succ (-1 : ℂ) n]
    field_simp [hq0, hqp, hne, hq2n_ne]
    ring
  have htail :
      (∑' n : ℕ, chiTerm q (u / q) z (n + 1)) =
        (∑' n : ℕ, chiTerm q u z (n + 1)) -
          (∑' n : ℕ, u ^ 2 * chiTerm q u z n) +
          (∑' n : ℕ, z * u ^ 2 * chiTerm q (q * u) z n) := by
    have hsh := (summable_nat_add_iff 1).mpr hs1
    rw [← hsh.tsum_sub (hs1.mul_left _),
      ← (hsh.sub (hs1.mul_left _)).tsum_add (hs2.mul_left _)]
    exact tsum_congr hstep
  linear_combination h0 + htail

/-- Unfactored upward $z$-shift identity $(1 - z)\chi(u, q^2 z) = \chi(u, z) - z\chi(q u, z)$. -/
theorem chiFn_shift_z_up_unfactored {q u z : ℂ} (hq : ‖q‖ < 1) :
    (1 - z) * chiFn q u (q ^ 2 * z) = chiFn q u z - z * chiFn q (q * u) z := by
  have hs1 : Summable (chiTerm q u z) := summable_chiTerm hq
  have hs2 : Summable (chiTerm q (q * u) z) := summable_chiTerm hq
  rw [chiFn_def, chiFn_def, chiFn_def, ← tsum_mul_left, ← tsum_mul_left,
    ← hs1.tsum_sub (hs2.mul_left _)]
  refine tsum_congr fun n => ?_
  rw [chiTerm_def, chiTerm_def, chiTerm_def]
  have hp : (1 - z) * qPochhammer (q ^ 2 * z) (q ^ 2) n =
      (1 - z * (q ^ 2) ^ n) * qPochhammer z (q ^ 2) n := by
    rw [mul_comm (q ^ 2) z, ← qPochhammer_succ_left, qPochhammer_succ]; ring
  have hu : (q * u) ^ (2 * n) = (q ^ 2) ^ n * u ^ (2 * n) := by rw [mul_pow, ← pow_mul q 2 n]
  rw [hu]
  linear_combination ((-1 : ℂ) ^ n * q ^ (n * (n + 1)) / qPochhammer (q ^ 2) (q ^ 2) n *
    u ^ (2 * n)) * hp

/-- Unfactored downward $z$-shift identity $\chi(u, q^{-2} z) = \chi(u, z) + z u^2 \chi(q u, z)$. -/
theorem chiFn_shift_z_down_unfactored {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    chiFn q u (q⁻¹ ^ 2 * z) = chiFn q u z + z * u ^ 2 * chiFn q (q * u) z := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  have hs0 : Summable (chiTerm q u (q⁻¹ ^ 2 * z)) := summable_chiTerm hq
  have hs1 : Summable (chiTerm q u z) := summable_chiTerm hq
  have hs2 : Summable (chiTerm q (q * u) z) := summable_chiTerm hq
  rw [chiFn_def, chiFn_def, chiFn_def, hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add,
    ← tsum_mul_left]
  have h0 : chiTerm q u (q⁻¹ ^ 2 * z) 0 = chiTerm q u z 0 := by simp [chiTerm_def]
  have hstep : ∀ n : ℕ,
      chiTerm q u (q⁻¹ ^ 2 * z) (n + 1) =
        chiTerm q u z (n + 1) + z * u ^ 2 * chiTerm q (q * u) z n := by
    intro n
    have hqp : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := chi_qPochhammer_self_ne_zero hq2 n
    have hne : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := fun h =>
      chi_qPochhammer_self_ne_zero hq2 (n + 1)
        (by rw [qPochhammer_succ, ← pow_succ' (q ^ 2), h, mul_zero])
    rw [chiTerm_def, chiTerm_def, chiTerm_def]
    have hleft : qPochhammer (q⁻¹ ^ 2 * z) (q ^ 2) (n + 1) =
        (1 - q⁻¹ ^ 2 * z) * qPochhammer z (q ^ 2) n := by
      rw [qPochhammer_succ_left, show q⁻¹ ^ 2 * z * q ^ 2 = z by field_simp [hq0]]
    rw [hleft, qPochhammer_succ z (q ^ 2) n, qPochhammer_succ (q ^ 2) (q ^ 2) n,
      ← pow_succ' (q ^ 2) n]
    have hqpow : q ^ ((n + 1) * (n + 1 + 1)) = q ^ (n * (n + 1)) * (q ^ 2) ^ (n + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hu2 : u ^ (2 * (n + 1)) = u ^ (2 * n) * u ^ 2 := by rw [← pow_add]; congr 1
    have hu3 : (q * u) ^ (2 * n) = (q ^ 2) ^ n * u ^ (2 * n) := by rw [mul_pow, ← pow_mul q 2 n]
    have hq2_step : q ^ 2 * (q ^ 2) ^ n = (q ^ 2) ^ (n + 1) := (pow_succ' (q ^ 2) n).symm
    rw [hqpow, hu2, hu3, pow_succ (-1 : ℂ) n]
    field_simp [hq0, hqp, hne]
    linear_combination -((-1 : ℂ) ^ n * q ^ (n * (n + 1)) * qPochhammer z (q ^ 2) n *
      u ^ (2 * n) * u ^ 2 * z * (q ^ 2) ^ (n + 1)) * hq2_step
  have htail :
      (∑' n : ℕ, chiTerm q u (q⁻¹ ^ 2 * z) (n + 1)) =
        (∑' n : ℕ, chiTerm q u z (n + 1)) + (∑' n : ℕ, z * u ^ 2 * chiTerm q (q * u) z n) := by
    rw [← ((summable_nat_add_iff 1).mpr hs1).tsum_add (hs2.mul_left _)]
    exact tsum_congr hstep
  linear_combination h0 + htail

/-- Upward $z$-shift equation for $\chi(u, z; q)$ (Appendix C, eq. C.4a). -/
theorem chiFn_shift_z_up {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (1 - z) * (1 - u ^ 2) * chiFn q u (q ^ 2 * z) =
      chiFn q (u / q) z - z * chiFn q (q * u) z := by
  linear_combination (1 - u ^ 2) * chiFn_shift_z_up_unfactored (u := u) (z := z) hq -
    chiFn_diff_u (u := u) (z := z) hq hq0

/-- Downward $z$-shift equation for $\chi(u, z; q)$ (Appendix C, eq. C.4b). -/
theorem chiFn_shift_z_down {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (1 - u ^ 2) * chiFn q u (q⁻¹ ^ 2 * z) =
      chiFn q (u / q) z - z * u ^ 4 * chiFn q (q * u) z := by
  linear_combination (1 - u ^ 2) * chiFn_shift_z_down_unfactored (u := u) (z := z) hq hq0 -
    chiFn_diff_u (u := u) (z := z) hq hq0

/-- Three-term difference equation in $z$ for $\chi(u, z; q)$ (Appendix C, eq. C.5). -/
theorem chiFn_three_term_z {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) :
    u⁻¹ * chiFn q u (q⁻¹ ^ 2 * z) + u * (1 - z) * chiFn q u (q ^ 2 * z) =
      (u + u⁻¹) * chiFn q u z := by
  have hu2 : u⁻¹ * u ^ 2 = u := by field_simp [hu]
  linear_combination u⁻¹ * chiFn_shift_z_down_unfactored (u := u) (z := z) hq hq0 +
    u * chiFn_shift_z_up_unfactored (u := u) (z := z) hq +
    z * chiFn q (q * u) z * hu2

/-- Wronskian identity for $\chi(u, z; q)$ (Appendix C, eq. `BWr`). -/
theorem chiFn_wronskian {q u z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) :
    chiFn q (u / q) z * chiFn q u⁻¹ z - z * chiFn q u z * chiFn q (q / u) z =
      qPochhammerInf (u ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / u ^ 2) (q ^ 2) *
        qPochhammerInf z (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := chi_norm_sq_lt_one hq
  set W : ℂ → ℂ := fun w =>
    chiFn q (u / q) w * chiFn q u⁻¹ w - w * chiFn q u w * chiFn q (q / u) w
  have hstep : ∀ w : ℂ, W w = (1 - w) * W (q ^ 2 * w) := by
    intro w
    dsimp only [W]
    have h1 := chiFn_diff_u (q := q) (u := u) (z := w) hq hq0
    have h2 := chiFn_shift_z_up_unfactored (q := q) (u := u) (z := w) hq
    have h3 := chiFn_shift_z_up_unfactored (q := q) (u := u⁻¹) (z := w) hq
    rw [show q * u⁻¹ = q / u by rw [div_eq_mul_inv]] at h3
    have h4 := chiFn_shift_z_down_unfactored (q := q) (u := u / q) (z := q ^ 2 * w) hq hq0
    rw [show q⁻¹ ^ 2 * (q ^ 2 * w) = w by field_simp [hq0],
      show q * (u / q) = u by field_simp [hq0],
      show q ^ 2 * w * (u / q) ^ 2 = w * u ^ 2 by field_simp [hq0]] at h4
    have h5 := chiFn_shift_z_down_unfactored (q := q) (u := u⁻¹) (z := q ^ 2 * w) hq hq0
    rw [show q⁻¹ ^ 2 * (q ^ 2 * w) = w by field_simp [hq0],
      show q * u⁻¹ = q / u by rw [div_eq_mul_inv]] at h5
    have h5' : u ^ 2 * chiFn q u⁻¹ w =
        u ^ 2 * chiFn q u⁻¹ (q ^ 2 * w) + q ^ 2 * w * chiFn q (q / u) (q ^ 2 * w) := by
      have huinv : u ^ 2 * (u⁻¹) ^ 2 = 1 := by field_simp [hu]
      linear_combination u ^ 2 * h5 + q ^ 2 * w * chiFn q (q / u) (q ^ 2 * w) * huinv
    linear_combination (w * chiFn q (q / u) w) * h1 +
      (w * u ^ 2 * chiFn q (q / u) w) * h2 -
      (chiFn q (u / q) w + u ^ 2 * (1 - w) * chiFn q u (q ^ 2 * w)) * h3 +
      ((1 - w) * chiFn q u⁻¹ (q ^ 2 * w)) * h4 -
      ((1 - w) * chiFn q u (q ^ 2 * w)) * h5'
  have hiter : ∀ N : ℕ, W z = qPochhammer z (q ^ 2) N * W ((q ^ 2) ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [qPochhammer_succ, ih, hstep ((q ^ 2) ^ N * z),
        show (q ^ 2) ^ N * z = z * (q ^ 2) ^ N by ring,
        show q ^ 2 * (z * (q ^ 2) ^ N) = (q ^ 2) ^ (N + 1) * z by rw [pow_succ']; ring]
      ring
  have hqN : Tendsto (fun N : ℕ => (q ^ 2) ^ N * z) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).mul_const z
  have hW_tend : Tendsto (fun N : ℕ => W ((q ^ 2) ^ N * z)) atTop (nhds (W 0)) := by
    dsimp only [W]
    have ht1 := (tendsto_chiFn_of_tendsto (u := u / q) hq hqN).mul
      (tendsto_chiFn_of_tendsto (u := u⁻¹) hq hqN)
    have ht2 := (hqN.mul (tendsto_chiFn_of_tendsto (u := u) hq hqN)).mul
      (tendsto_chiFn_of_tendsto (u := q / u) hq hqN)
    exact ht1.sub ht2
  have hW0 : W 0 = qPochhammerInf (u ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 / u ^ 2) (q ^ 2) := by
    dsimp only [W]
    rw [chiFn_zero hq, chiFn_zero hq, zero_mul, zero_mul, sub_zero,
      show q ^ 2 * (u / q) ^ 2 = u ^ 2 by field_simp [hq0],
      show q ^ 2 * u⁻¹ ^ 2 = q ^ 2 / u ^ 2 by rw [div_eq_mul_inv, inv_pow]]
  have hR : Tendsto (fun N : ℕ => qPochhammer z (q ^ 2) N * W ((q ^ 2) ^ N * z)) atTop
      (nhds (qPochhammerInf z (q ^ 2) * W 0)) :=
    (TauCeti.tendsto_qPochhammer hq2 z).mul hW_tend
  have hL : Tendsto (fun N : ℕ => qPochhammer z (q ^ 2) N * W ((q ^ 2) ^ N * z)) atTop
      (nhds (W z)) :=
    (tendsto_const_nhds (x := W z)).congr hiter
  have hEq : W z = qPochhammerInf z (q ^ 2) * W 0 := tendsto_nhds_unique hL hR
  rw [hW0] at hEq
  simpa only [W, mul_comm (qPochhammerInf z (q ^ 2))] using hEq

/-- Pole-cancellation identity for non-negative integer powers:
$\chi(q^{-m}, z; q) = z^m \chi(q^m, z; q)$ for all $m \in \mathbb{N}$ and $z \in \mathbb{C}$
(Section 6, eq. 6.15). -/
theorem chiFn_pow_neg_eq_nat {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) (z : ℂ) :
    chiFn q (q ^ (-(m : ℤ))) z = z ^ m * chiFn q (q ^ m) z := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      have h := chiFn_diff_u (q := q) (u := 1) (z := z) hq hq0
      simpa [one_div, zpow_neg_one] using h
    | n + 2 =>
      have ihm1 := ih (n + 1) (by omega)
      have ihm0 := ih n (by omega)
      have h1 := chiFn_diff_u (q := q) (u := q ^ (-((n + 1 : ℕ) : ℤ))) (z := z) hq hq0
      have h2 := chiFn_diff_u (q := q) (u := q ^ (n + 1)) (z := z) hq hq0
      rw [show q ^ (-((n + 1 : ℕ) : ℤ)) / q = q ^ (-((n + 2 : ℕ) : ℤ)) by
            rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hq0]; congr 1,
          show q * q ^ (-((n + 1 : ℕ) : ℤ)) = q ^ (-(n : ℤ)) by
            rw [← zpow_one_add₀ hq0]; congr 1; push_cast; ring] at h1
      rw [show q ^ (n + 1) / q = q ^ n by rw [pow_succ, mul_div_cancel_right₀ _ hq0],
          show q * q ^ (n + 1) = q ^ (n + 2) by exact (pow_succ' q (n + 1)).symm] at h2
      have hqq : (q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2 * (q ^ (n + 1)) ^ 2 = 1 := by
        rw [← mul_pow, ← zpow_natCast q (n + 1), ← zpow_add₀ hq0, neg_add_cancel, zpow_zero,
          one_pow]
      have hzpow1 : z * z ^ n = z ^ (n + 1) := (pow_succ' z n).symm
      have hzpow2 : z * z ^ (n + 1) = z ^ (n + 2) := (pow_succ' z (n + 1)).symm
      linear_combination h1 + (1 - (q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2) * ihm1 +
        (z * (q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2) * ihm0 +
        (z ^ (n + 1) * (q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2) * h2 +
        (chiFn q (q ^ n) z * (q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2) * hzpow1 -
        (z ^ (n + 1) * chiFn q (q ^ (n + 1)) z) * hqq +
        (z ^ (n + 2) * chiFn q (q ^ (n + 2)) z) * hqq +
        (chiFn q (q ^ (n + 2)) z * ((q ^ (-((n + 1 : ℕ) : ℤ))) ^ 2 * (q ^ (n + 1)) ^ 2)) * hzpow2

/-- Pole-cancellation identity $\chi(q^{-m}, z; q) = z^m \chi(q^m, z; q)$ for all
$m \in \mathbb{Z}$ and $z \neq 0$ (Section 6, eq. 6.15). -/
theorem chiFn_pow_neg_eq {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℤ) :
    chiFn q (q ^ (-m)) z = z ^ m * chiFn q (q ^ m) z := by
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using chiFn_pow_neg_eq_nat hq hq0 n z
  | negSucc n =>
    have hnat := chiFn_pow_neg_eq_nat hq hq0 (n + 1) z
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
    have hpos : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, hpos, zpow_natCast, hnat, zpow_neg, zpow_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

end Papers.arxiv_2508_12537
