module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "On the Commutativity of the Berezin Transform", arXiv:2510.07887,
   https://arxiv.org/abs/2510.07887, DOI: https://doi.org/10.1007/s00013-026-02222-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07887.BerezinTransform

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Analytic.Binomial

/-!
# Even Positive Integer Moments and Proof of `m = 2`

Formalizes the even-exponent moment analysis and proof that `m = 2` for commuting Berezin
transforms when `m = 2 * p` (`p ≥ 1`), under standard Lean axioms:
1. Binomial series extraction of the radial Berezin moment relations at orders `0`, `p`, `2 * p`.
2. Joint continuity and parametric `β`-differentiation of `berezinMomentIntegral`.
3. Schwarz symmetry of `∂²/(∂α ∂β) (α ^ 2 * β ^ 2 * U_{α,β}(0))` and the `α = 1` identity.
4. Radial Laplace bounds at `α = 1` forcing `m = 2`.

## Main declarations
- `Papers.arxiv_2510_07887.berezinMomentIntegral_zero_eq`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_p_eq`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_two_p_eq`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_p_sub`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_two_p_sub`
- `Papers.arxiv_2510_07887.continuousOn_berezinMomentIntegral`,
  `Papers.arxiv_2510_07887.hasDerivAt_berezinMomentIntegral_snd`
- `Papers.arxiv_2510_07887.berezinMomentIntegral_mixedPartial_eq`,
  `Papers.arxiv_2510_07887.berezinMomentIntegral_one_rel`
- `Papers.arxiv_2510_07887.integral_exp_div_stieltjesSeriesReal_ge`,
  `Papers.arxiv_2510_07887.integral_norm_pow_mul_exp_div_stieltjesSeriesReal_le`,
  `Papers.arxiv_2510_07887.even_eq_two_of_comm_zero`

## Source correspondence
From `BFY6.tex`, lines 362–503:
- Lemma `\label{moments}`: `even_eq_two_of_comm_zero`
- Equations `\label{tt1}`–`\label{tt5}`: `berezinMomentIntegral_zero_eq`,
  `berezinMomentIntegral_p_eq`, `berezinMomentIntegral_two_p_eq`, `berezinMomentIntegral_p_sub`,
  `berezinMomentIntegral_two_p_sub`
- Equations `\label{tt6}`–`\label{start}`: `hasDerivAt_berezinMomentIntegral_snd`
- Equation `\label{tttdif}` and algebraic reduction: `berezinMomentIntegral_mixedPartial_eq`,
  `berezinMomentIntegral_one_rel`

## Formalization Notes
None.
-/

public noncomputable section
open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real
namespace Papers.arxiv_2510_07887

private lemma rpow_two_mul_nat (p : ℕ) (z : ℂ) : ‖z‖ ^ (2 * (p : ℝ)) = ‖z‖ ^ (2 * p) := by
  rw [show 2 * (p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-! ### 1. Binomial Series Expansion and Moment Extraction -/

private def binomCoeff (p : ℕ) (a b : ℝ) (x : ℕ × ℕ) : ℝ :=
  (-1 : ℝ) ^ x.2 * Ring.multichoose (((x.1 : ℝ) + 1) / p) x.2 * a ^ x.2 *
    berezinMomentIntegral (2 * (p : ℝ)) a b x.1

private def binomTerm (p : ℕ) (a b t : ℝ) (x : ℕ × ℕ) : ℝ :=
  binomCoeff p a b x * t ^ (x.1 + x.2 * p)

private lemma multichoose_binom_pos {p : ℕ} (hp : 1 ≤ p) (n s : ℕ) :
    0 < Ring.multichoose (((n : ℝ) + 1) / p) s := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((n : ℝ) + 1) / p) s
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  exact pos_of_mul_pos_right (h ▸ ascPochhammer_pos s _ (by positivity)) (by positivity)

private lemma multichoose_two_real (r : ℝ) : Ring.multichoose r 2 = r * (r + 1) / 2 := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r 2
  rw [Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, ascPochhammer_succ_right,
    ascPochhammer_one] at h
  simp only [pow_zero, pow_one, one_smul, Nat.cast_one, Polynomial.smeval_mul,
    Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_one] at h; linarith

private lemma norm_binomTerm_eq {p : ℕ} (hp : 1 ≤ p) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (x : ℕ × ℕ) : ‖binomTerm p a b t x‖ =
      Ring.multichoose (((x.1 : ℝ) + 1) / p) x.2 * a ^ x.2 * t ^ (x.1 + x.2 * p) *
        berezinMomentIntegral (2 * (p : ℝ)) a b x.1 := by
  have hU := (berezinMomentIntegral_pos (m := 2 * (p : ℝ)) (by positivity) ha hb x.1).le
  have hmc := (multichoose_binom_pos hp x.1 x.2).le
  simp only [binomTerm, binomCoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg hmc, Real.norm_of_nonneg (pow_nonneg ha.le _),
    Real.norm_of_nonneg hU, Real.norm_of_nonneg (pow_nonneg ht _)]; ring

private lemma norm_binomTerm_le_of_le {p : ℕ} (hp : 1 ≤ p) {a b t r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (htr : t ≤ r) (x : ℕ × ℕ) : ‖binomTerm p a b t x‖ ≤ ‖binomTerm p a b r x‖ := by
  rw [norm_binomTerm_eq hp ha hb ht x, norm_binomTerm_eq hp ha hb (ht.trans htr) x]
  have hU := (berezinMomentIntegral_pos (m := 2 * (p : ℝ)) (by positivity) ha hb x.1).le
  have hmc := (multichoose_binom_pos hp x.1 x.2).le; gcongr

private lemma hasSum_binomTerm_snd {p : ℕ} {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (ht_lt : a * t ^ p < 1) (n : ℕ) : HasSum (fun s : ℕ ↦ binomTerm p a b t (n, s))
      (t ^ n / (1 + a * t ^ p) ^ (((n : ℝ) + 1) / p) *
        berezinMomentIntegral (2 * (p : ℝ)) a b n) := by
  have h_abs : |-(a * t ^ p)| < 1 := by
    rwa [abs_neg, abs_of_nonneg (mul_nonneg ha.le (pow_nonneg ht p))]
  have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((n : ℝ) + 1) / p)
    h_abs).mul_left (t ^ n * berezinMomentIntegral (2 * (p : ℝ)) a b n)
  rw [show (t ^ n * berezinMomentIntegral (2 * (p : ℝ)) a b n) *
      (1 / (1 - -(a * t ^ p)) ^ (((n : ℝ) + 1) / p)) = t ^ n /
      (1 + a * t ^ p) ^ (((n : ℝ) + 1) / p) * berezinMomentIntegral (2 * (p : ℝ)) a b n by
        rw [sub_neg_eq_add]; ring] at hs
  refine hs.congr_fun fun s ↦ ?_; dsimp only [binomTerm, binomCoeff]
  rw [neg_pow (a * t ^ p) s, mul_pow, ← pow_mul, mul_comm p s, pow_add]; ring

private lemma mul_rpow_le_half_imp {p : ℕ} (hp : 1 ≤ p) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h : (2 : ℝ) ^ (1 / (p : ℝ)) * a ^ (1 / (p : ℝ)) * r ≤ 1 / 2) : a * r ^ p ≤ 1 / 2 := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hp1 := pow_le_pow_left₀ (by positivity) h p
  have hpow : ∀ {c : ℝ}, 0 ≤ c → (c ^ (1 / (p : ℝ))) ^ p = c := fun hc ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div_mul_cancel hp0, Real.rpow_one]
  rw [mul_pow, mul_pow, hpow zero_le_two, hpow ha.le] at hp1
  have hhalf : ((1 / 2 : ℝ) ^ p) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp).trans_eq (pow_one _)
  linarith [mul_nonneg ha.le (pow_nonneg hr p)]

private lemma summable_norm_binomTerm_at {p : ℕ} (hp : 1 ≤ p) {a b r : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hr0 : 0 < r) (hr2 : (2 : ℝ) ^ (1 / (p : ℝ)) * a ^ (1 / (p : ℝ)) * r ≤ 1 / 2) :
    Summable fun x : ℕ × ℕ ↦ ‖binomTerm p a b r x‖ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hm : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hr1 : a * r ^ p ≤ 1 / 2 := mul_rpow_le_half_imp hp ha hr0.le hr2
  have h_abs : |a * r ^ p| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  let U := berezinMomentIntegral (2 * (p : ℝ)) a b
  have h_in : ∀ n : ℕ, HasSum (fun s : ℕ ↦ ‖binomTerm p a b r (n, s)‖)
      (r ^ n / (1 - a * r ^ p) ^ (((n : ℝ) + 1) / p) * U n) := fun n ↦ by
    have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((n : ℝ) + 1) / p)
      h_abs).mul_left (r ^ n * U n)
    rw [show (r ^ n * U n) * (1 / (1 - a * r ^ p) ^ (((n : ℝ) + 1) / p)) =
      r ^ n / (1 - a * r ^ p) ^ (((n : ℝ) + 1) / p) * U n by ring] at hs
    exact hs.congr_fun fun s ↦ by
      rw [norm_binomTerm_eq hp ha hb hr0.le (n, s), mul_pow, ← pow_mul, mul_comm p s, pow_add]
      dsimp only [U]; ring
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun n ↦ (h_in n).summable, ?_⟩; simp_rw [fun n ↦ (h_in n).tsum_eq]
  obtain ⟨C, _, hU⟩ := exists_berezinMomentIntegral_le hm ha hb
  have hden_pos : 0 < 1 - a * r ^ p := by linarith
  have hinv_le : (1 - a * r ^ p)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hden_pos]; linarith
  refine (summable_geometric_two.mul_left (C * (2 : ℝ) ^ (1 / (p : ℝ)))).of_nonneg_of_le
    (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hr0.le n) (Real.rpow_nonneg hden_pos.le _))
      (berezinMomentIntegral_pos hm ha hb n).le) fun n ↦ ?_
  have hUn : U n ≤ C * (a ^ (1 / (p : ℝ))) ^ n := (hU n).trans_eq (by
    rw [show 2 * (n : ℝ) / (2 * (p : ℝ)) = (1 / (p : ℝ)) * (n : ℝ) by field_simp [hp0.ne'],
      Real.rpow_mul ha.le, Real.rpow_natCast])
  have hrpow : ((1 - a * r ^ p) ^ (((n : ℝ) + 1) / p))⁻¹ ≤
      (2 : ℝ) ^ (1 / (p : ℝ)) * ((2 : ℝ) ^ (1 / (p : ℝ))) ^ n := by
    rw [← Real.inv_rpow hden_pos.le]
    refine (Real.rpow_le_rpow (by positivity) hinv_le (by positivity)).trans_eq ?_
    rw [show ((n : ℝ) + 1) / p = 1 / (p : ℝ) + (1 / (p : ℝ)) * (n : ℝ) by
      field_simp [hp0.ne']; ring, Real.rpow_add zero_lt_two,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  calc r ^ n / (1 - a * r ^ p) ^ (((n : ℝ) + 1) / p) * U n
      = r ^ n * ((1 - a * r ^ p) ^ (((n : ℝ) + 1) / p))⁻¹ * U n := by rw [div_eq_mul_inv]
    _ ≤ r ^ n * ((2 : ℝ) ^ (1 / (p : ℝ)) * ((2 : ℝ) ^ (1 / (p : ℝ))) ^ n) *
          (C * (a ^ (1 / (p : ℝ))) ^ n) := by
        gcongr; exact (berezinMomentIntegral_pos hm ha hb n).le
    _ = C * (2 : ℝ) ^ (1 / (p : ℝ)) *
          ((2 : ℝ) ^ (1 / (p : ℝ)) * a ^ (1 / (p : ℝ)) * r) ^ n := by rw [mul_pow, mul_pow]; ring
    _ ≤ C * (2 : ℝ) ^ (1 / (p : ℝ)) * (1 / 2) ^ n := by gcongr

private def binomFinset (p N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x ↦ x.1 + x.2 * p ≤ N)

private lemma mem_binomFinset_iff {p N : ℕ} (hp : 1 ≤ p) (x : ℕ × ℕ) :
    x ∈ binomFinset p N ↔ x.1 + x.2 * p ≤ N := by
  simp only [binomFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by have := Nat.le_mul_of_pos_right x.2 hp; omega⟩, h⟩⟩

private lemma binomTerm_split_bound {p N : ℕ} (hp : 1 ≤ p) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hr_sum : Summable fun x : ℕ × ℕ ↦ ‖binomTerm p a b r x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 r,
      |(∑' x : ℕ × ℕ, binomTerm p a b t x) - ∑ k ∈ Finset.range (N + 1),
        (∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = k), binomCoeff p a b x) *
          t ^ k| ≤ C * t ^ (N + 1) := by
  refine ⟨(∑' x : ℕ × ℕ, ‖binomTerm p a b r x‖) / r ^ (N + 1), by positivity, fun t ht ↦ ?_⟩
  have hsum : Summable (binomTerm p a b t) := (hr_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_binomTerm_le_of_le hp ha hb ht.1.le ht.2.le)).of_norm
  have hpoly : (∑ x ∈ binomFinset p N, binomTerm p a b t x) = ∑ k ∈ Finset.range (N + 1),
      (∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = k), binomCoeff p a b x) *
        t ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 + x.2 * p)
      (t := Finset.range (N + 1)) (fun x hx ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((mem_binomFinset_iff hp x).mp hx)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      dsimp only [binomTerm]; rw [(Finset.mem_filter.mp hx).2]
  rw [show (∑' x : ℕ × ℕ, binomTerm p a b t x) - ∑ k ∈ Finset.range (N + 1),
      (∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = k), binomCoeff p a b x) * t ^ k =
      ∑' x : ↑(binomFinset p N : Set (ℕ × ℕ))ᶜ, binomTerm p a b t x by
        rw [← hpoly, ← hsum.sum_add_tsum_compl (s := binomFinset p N)]; ring, ← Real.norm_eq_abs]
  have hnorm_sub : Summable fun x : ↑(binomFinset p N : Set (ℕ × ℕ))ᶜ ↦ ‖binomTerm p a b t x‖ :=
    hsum.norm.subtype _
  have hle_pt : ∀ x : ↑(binomFinset p N : Set (ℕ × ℕ))ᶜ,
      ‖binomTerm p a b t x‖ ≤ (t / r) ^ (N + 1) * ‖binomTerm p a b r x‖ := fun ⟨x, hx⟩ ↦ by
    have hx_not : N + 1 ≤ x.1 + x.2 * p := by
      simp only [mem_compl_iff, Finset.mem_coe, mem_binomFinset_iff hp] at hx; omega
    rw [norm_binomTerm_eq hp ha hb ht.1.le x, norm_binomTerm_eq hp ha hb hr.le x]
    have htr : t ^ (x.1 + x.2 * p) ≤ (t / r) ^ (N + 1) * r ^ (x.1 + x.2 * p) := by
      rw [show t ^ (x.1 + x.2 * p) = (t / r) ^ (x.1 + x.2 * p) * r ^ (x.1 + x.2 * p) by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (div_nonneg ht.1.le hr.le)
        ((div_le_one hr).mpr ht.2.le) hx_not) (pow_nonneg hr.le _)
    have hU := (berezinMomentIntegral_pos (m := 2 * (p : ℝ)) (by positivity) ha hb x.1).le
    have hmc := (multichoose_binom_pos hp x.1 x.2).le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (by positivity)) hU).trans_eq
      (by ring)
  have hsub_le : (∑' x : ↑(binomFinset p N : Set (ℕ × ℕ))ᶜ, ‖binomTerm p a b r x‖) ≤
      ∑' x : ℕ × ℕ, ‖binomTerm p a b r x‖ := by
    linarith [(hr_sum.sum_add_tsum_compl (s := binomFinset p N)).symm, Finset.sum_nonneg
      (s := binomFinset p N) fun (x : ℕ × ℕ) _ ↦ norm_nonneg (binomTerm p a b r x)]
  refine (norm_tsum_le_tsum_norm hnorm_sub).trans
    ((hnorm_sub.tsum_le_tsum hle_pt ((hr_sum.subtype _).mul_left ((t / r) ^ (N + 1)))).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hsub_le
    (pow_nonneg (div_nonneg ht.1.le hr.le) _)).trans_eq (by rw [div_pow]; ring)

private lemma poly_eq_of_sub_le_pow {N : ℕ} {P Q : ℕ → ℝ} {C r : ℝ} (hr : 0 < r)
    (hbound : ∀ t ∈ Ioo 0 r,
      |∑ k ∈ Finset.range (N + 1), (P k - Q k) * t ^ k| ≤ C * t ^ (N + 1)) :
    ∀ k ≤ N, P k = Q k := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h_zero : ∀ j < k, P j - Q j = 0 := fun j hj ↦ sub_eq_zero.mpr (ih j hj (hj.le.trans hk))
    let rem : ℝ → ℝ := fun t ↦
      |C| * t ^ (N + 1 - k) + ∑ j ∈ Finset.Ico (k + 1) (N + 1), |P j - Q j| * t ^ (j - k)
    have h_rem : ∀ t ∈ Ioo 0 r, |P k - Q k| ≤ rem t := fun t ht ↦ by
      have hsplit : (∑ j ∈ Finset.range (N + 1), (P j - Q j) * t ^ j) =
          (P k - Q k) * t ^ k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), (P j - Q j) * t ^ j := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hk), Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by rw [h_zero j (Finset.mem_range.mp hj), zero_mul],
          zero_add]
      have htri : |(P k - Q k) * t ^ k| ≤ |∑ j ∈ Finset.range (N + 1), (P j - Q j) * t ^ j| +
          |∑ j ∈ Finset.Ico (k + 1) (N + 1), (P j - Q j) * t ^ j| := by
        rw [show (P k - Q k) * t ^ k = (∑ j ∈ Finset.range (N + 1), (P j - Q j) * t ^ j) -
          ∑ j ∈ Finset.Ico (k + 1) (N + 1), (P j - Q j) * t ^ j by linarith]
        exact abs_sub _ _
      have hsum_abs : |∑ j ∈ Finset.Ico (k + 1) (N + 1), (P j - Q j) * t ^ j| ≤
          ∑ j ∈ Finset.Ico (k + 1) (N + 1), |P j - Q j| * t ^ j :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1.le j)])
      have hle_tk : |P k - Q k| * t ^ k ≤
          |C| * t ^ (N + 1) + ∑ j ∈ Finset.Ico (k + 1) (N + 1), |P j - Q j| * t ^ j := by
        rw [← abs_of_nonneg (pow_nonneg ht.1.le k), ← abs_mul]
        linarith [hbound t ht, mul_le_mul_of_nonneg_right (le_abs_self C)
          (pow_nonneg ht.1.le (N + 1))]
      rw [← mul_le_mul_iff_left₀ (pow_pos ht.1 k)]; refine hle_tk.trans_eq ?_
      dsimp only [rem]; rw [add_mul, Finset.sum_mul, mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Nat.le_succ_of_le hk)]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := (Finset.mem_Ico.mp hj).1; omega)]
    have hrem0 : rem 0 = 0 := by
      dsimp only [rem]; rw [zero_pow (by omega), mul_zero, zero_add, Finset.sum_eq_zero fun j hj ↦
        by rw [zero_pow (by have := (Finset.mem_Ico.mp hj).1; omega), mul_zero]]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (hrem0 ▸ ((by dsimp only [rem]; fun_prop : Continuous rem).tendsto 0).mono_left
        nhdsWithin_le_nhds) (by filter_upwards [Ioo_mem_nhdsGT hr] with t ht using h_rem t ht)))

private lemma binomCoeff_sum_eq {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0)
    (N b : ℕ) (hbN : b ≤ N) :
    (∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = b), binomCoeff p α β x) =
      ∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = b), binomCoeff p β α x := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hm : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  let r : ℝ := 1 / (2 * (2 : ℝ) ^ (1 / (p : ℝ)) * (max α β) ^ (1 / (p : ℝ)))
  have hr_pos : 0 < r := by positivity
  have hr_cond : ∀ {c : ℝ}, 0 < c → c ≤ max α β →
      (2 : ℝ) ^ (1 / (p : ℝ)) * c ^ (1 / (p : ℝ)) * r ≤ 1 / 2 := fun {c} hc hcm ↦ by
    have := Real.rpow_le_rpow hc.le hcm (by positivity : 0 ≤ 1 / (p : ℝ))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
      hr_pos.le).trans_eq (by dsimp only [r]; field_simp)
  have hsum_α := summable_norm_binomTerm_at hp hα hβ hr_pos (hr_cond hα (le_max_left _ _))
  have hsum_β := summable_norm_binomTerm_at hp hβ hα hr_pos (hr_cond hβ (le_max_right _ _))
  obtain ⟨Cα, _, hCα⟩ := binomTerm_split_bound (N := N) hp hα hβ hr_pos hsum_α
  obtain ⟨Cβ, _, hCβ⟩ := binomTerm_split_bound (N := N) hp hβ hα hr_pos hsum_β
  let P : ℕ → ℝ := fun k ↦
    ∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = k), binomCoeff p α β x
  let Q : ℕ → ℝ := fun k ↦
    ∑ x ∈ (binomFinset p N).filter (fun x ↦ x.1 + x.2 * p = k), binomCoeff p β α x
  refine poly_eq_of_sub_le_pow (N := N) (P := P) (Q := Q) hr_pos
    (C := Cα + Cβ) (fun t ht ↦ ?_) b hbN
  have htsum_eq : ∀ {a b' : ℝ}, 0 < a → 0 < b' → a ≤ max α β →
      Summable (fun x : ℕ × ℕ ↦ ‖binomTerm p a b' r x‖) → (∑' x : ℕ × ℕ, binomTerm p a b' t x) =
        ∑' n : ℕ, t ^ n / (1 + a * t ^ p) ^ (((n : ℝ) + 1) / p) *
          berezinMomentIntegral (2 * (p : ℝ)) a b' n := fun {a b'} ha hb' ham hr_s ↦ by
    have hat : a * t ^ p < 1 := by
      have ha1 := mul_rpow_le_half_imp hp ha hr_pos.le (hr_cond ha ham)
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le p) ha.le]
    have hs : Summable (binomTerm p a b' t) := (hr_s.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_binomTerm_le_of_le hp ha hb' ht.1.le ht.2.le)).of_norm
    rw [hs.tsum_prod' (fun n ↦ (hasSum_binomTerm_snd ha ht.1.le hat n).summable)]
    exact tsum_congr fun n ↦ (hasSum_binomTerm_snd ha ht.1.le hat n).tsum_eq
  have heq_tsum : (∑' x : ℕ × ℕ, binomTerm p α β t x) = ∑' x : ℕ × ℕ, binomTerm p β α t x := by
    rw [htsum_eq hα hβ (le_max_left _ _) hsum_α, htsum_eq hβ hα (le_max_right _ _) hsum_β]
    have hs := tsum_berezinMomentIntegral_scaled_eq hm hα hβ hcomm ht.1
    simp_rw [show 2 * (p : ℝ) / 2 = (p : ℝ) by ring, Real.rpow_natCast t p, show ∀ n : ℕ,
      (2 * (n : ℝ) + 2) / (2 * (p : ℝ)) = ((n : ℝ) + 1) / p by intro n; field_simp [hp0.ne']] at hs
    exact hs
  rw [show (∑ k ∈ Finset.range (N + 1), (P k - Q k) * t ^ k) =
      (∑' x : ℕ × ℕ, binomTerm p β α t x - ∑ k ∈ Finset.range (N + 1), Q k * t ^ k) -
      (∑' x : ℕ × ℕ, binomTerm p α β t x - ∑ k ∈ Finset.range (N + 1), P k * t ^ k) by
    simp_rw [sub_mul, Finset.sum_sub_distrib, heq_tsum]; ring]
  exact (abs_sub _ _).trans ((add_le_add (hCβ t ht) (hCα t ht)).trans_eq (by ring))

private lemma filter_binomFinset_zero {p : ℕ} (hp : 1 ≤ p) :
    (binomFinset p (2 * p)).filter (fun x ↦ x.1 + x.2 * p = 0) = {(0, 0)} := by
  ext ⟨n, s⟩; simp only [Finset.mem_filter, mem_binomFinset_iff hp, Finset.mem_singleton,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨by omega, (mul_eq_zero.mp (by omega : s * p = 0)).resolve_right (by omega)⟩,
    fun ⟨hn, hs⟩ ↦ ⟨by simp [hn, hs], by simp [hn, hs]⟩⟩

private lemma filter_binomFinset_p {p : ℕ} (hp : 1 ≤ p) :
    (binomFinset p (2 * p)).filter (fun x ↦ x.1 + x.2 * p = p) = {(p, 0), (0, 1)} := by
  ext ⟨n, s⟩; simp only [Finset.mem_filter, mem_binomFinset_iff hp, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega⟩
  rcases eq_or_ne s 0 with rfl | hs0; · exact Or.inl ⟨by omega, rfl⟩
  have hs1 : s = 1 := by nlinarith [Nat.pos_of_ne_zero hs0]
  subst hs1; exact Or.inr ⟨by omega, rfl⟩

private lemma filter_binomFinset_two_p {p : ℕ} (hp : 1 ≤ p) :
    (binomFinset p (2 * p)).filter (fun x ↦ x.1 + x.2 * p = 2 * p) =
      {(2 * p, 0), (p, 1), (0, 2)} := by
  ext ⟨n, s⟩; simp only [Finset.mem_filter, mem_binomFinset_iff hp, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega⟩
  rcases eq_or_ne s 0 with rfl | hs0; · exact Or.inl ⟨by omega, rfl⟩
  rcases eq_or_ne s 1 with rfl | hs1; · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  have hs2 : s = 2 := by nlinarith [show 2 ≤ s by omega]
  subst hs2; exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-- Symmetry of the zeroth radial Berezin moment `U_{α,β}(0) = U_{β,α}(0)` for `m = 2 * p`. -/
theorem berezinMomentIntegral_zero_eq {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0) :
    berezinMomentIntegral (2 * (p : ℝ)) α β 0 = berezinMomentIntegral (2 * (p : ℝ)) β α 0 := by
  have h := binomCoeff_sum_eq hp hα hβ hcomm (2 * p) 0 (Nat.zero_le _)
  rw [filter_binomFinset_zero hp] at h; simpa [binomCoeff, Ring.multichoose_zero_right] using h

/-- First-order binomial coefficient identity for `U_{α,β}(p)` and `U_{α,β}(0)` (`m = 2 * p`). -/
theorem berezinMomentIntegral_p_eq {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0) :
    berezinMomentIntegral (2 * (p : ℝ)) α β p -
        (α / p) * berezinMomentIntegral (2 * (p : ℝ)) α β 0 =
      berezinMomentIntegral (2 * (p : ℝ)) β α p -
        (β / p) * berezinMomentIntegral (2 * (p : ℝ)) β α 0 := by
  have h := binomCoeff_sum_eq hp hα hβ hcomm (2 * p) p (by omega)
  rw [filter_binomFinset_p hp] at h; simp_rw [Finset.sum_pair (by simp : (p, 0) ≠ (0, 1))] at h
  simpa [binomCoeff, Ring.multichoose_zero_right, Ring.multichoose_one_right,
    sub_eq_add_neg, mul_comm, mul_assoc, div_eq_mul_inv] using h

/-- Second-order binomial coefficient identity for `U_{α,β}(2 * p)`, `U_{α,β}(p)`, and
`U_{α,β}(0)` (`m = 2 * p`). -/
theorem berezinMomentIntegral_two_p_eq {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0) :
    berezinMomentIntegral (2 * (p : ℝ)) α β (2 * p) -
        (α * ((p : ℝ) + 1) / p) * berezinMomentIntegral (2 * (p : ℝ)) α β p +
        (α ^ 2 * ((p : ℝ) + 1) / (2 * (p : ℝ) ^ 2)) *
          berezinMomentIntegral (2 * (p : ℝ)) α β 0 =
      berezinMomentIntegral (2 * (p : ℝ)) β α (2 * p) -
        (β * ((p : ℝ) + 1) / p) * berezinMomentIntegral (2 * (p : ℝ)) β α p +
        (β ^ 2 * ((p : ℝ) + 1) / (2 * (p : ℝ) ^ 2)) *
          berezinMomentIntegral (2 * (p : ℝ)) β α 0 := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have h := binomCoeff_sum_eq hp hα hβ hcomm (2 * p) (2 * p) le_rfl
  rw [filter_binomFinset_two_p hp] at h
  simp_rw [Finset.sum_insert (by simp : (2 * p, 0) ∉ ({(p, 1), (0, 2)} : Finset (ℕ × ℕ))),
    Finset.sum_pair (by simp : (p, 1) ≠ (0, 2))] at h
  dsimp only [binomCoeff] at h
  rw [Ring.multichoose_zero_right, Ring.multichoose_one_right, multichoose_two_real] at h
  simp only [pow_zero, one_mul, mul_one, pow_one, neg_one_sq, Nat.cast_zero, zero_add] at h
  have h_side : ∀ a b : ℝ, berezinMomentIntegral (2 * (p : ℝ)) a b (2 * p) +
        (-1 * (((p : ℝ) + 1) / p) * a * berezinMomentIntegral (2 * (p : ℝ)) a b p +
          1 / p * (1 / p + 1) / 2 * a ^ 2 * berezinMomentIntegral (2 * (p : ℝ)) a b 0) =
      berezinMomentIntegral (2 * (p : ℝ)) a b (2 * p) - (a * ((p : ℝ) + 1) / p) *
        berezinMomentIntegral (2 * (p : ℝ)) a b p + (a ^ 2 * ((p : ℝ) + 1) / (2 * (p : ℝ) ^ 2)) *
          berezinMomentIntegral (2 * (p : ℝ)) a b 0 := fun a b ↦ by field_simp [hp0]; ring
  rwa [h_side α β, h_side β α] at h

/-- Difference identity `U_{α,β}(p) - U_{β,α}(p) = ((α - β) / p) * U_{α,β}(0)` for
`m = 2 * p`. -/
theorem berezinMomentIntegral_p_sub {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0) :
    berezinMomentIntegral (2 * (p : ℝ)) α β p - berezinMomentIntegral (2 * (p : ℝ)) β α p =
      ((α - β) / p) * berezinMomentIntegral (2 * (p : ℝ)) α β 0 := by
  have hp_eq := berezinMomentIntegral_p_eq hp hα hβ hcomm
  rw [← berezinMomentIntegral_zero_eq hp hα hβ hcomm] at hp_eq
  rw [sub_div, sub_mul]; linarith

/-- Second-order difference identity expressing `U_{α,β}(2 * p) - U_{β,α}(2 * p)` in terms of
`U_{α,β}(p)` and `U_{α,β}(0)` for `m = 2 * p`. -/
theorem berezinMomentIntegral_two_p_sub {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomm : ∀ δ : ℝ, 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0) :
    berezinMomentIntegral (2 * (p : ℝ)) α β (2 * p) -
        berezinMomentIntegral (2 * (p : ℝ)) β α (2 * p) =
      ((α - β) * ((p : ℝ) + 1) / p) * berezinMomentIntegral (2 * (p : ℝ)) α β p -
        ((α - β) ^ 2 * ((p : ℝ) + 1) / (2 * (p : ℝ) ^ 2)) *
          berezinMomentIntegral (2 * (p : ℝ)) α β 0 := by
  have hp_sub := berezinMomentIntegral_p_sub hp hα hβ hcomm
  have h2p := berezinMomentIntegral_two_p_eq hp hα hβ hcomm
  rw [← berezinMomentIntegral_zero_eq hp hα hβ hcomm, show berezinMomentIntegral (2 * (p : ℝ)) β α
    p = berezinMomentIntegral (2 * (p : ℝ)) α β p - ((α - β) / p) *
      berezinMomentIntegral (2 * (p : ℝ)) α β 0 by linarith] at h2p; linear_combination h2p

/-! ### 2. Joint Continuity and Parametric Differentiation of `berezinMomentIntegral` -/

/-- Joint continuity of `(α, β) ↦ berezinMomentIntegral m α β n` on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_berezinMomentIntegral {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ berezinMomentIntegral m q.1 q.2 n) (Ioi 0 ×ˢ Ioi 0) := by
  have hpre : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ (4 * (n : ℝ) / m) /
      Real.Gamma ((2 * (n : ℝ) + 2) / m)) (Ioi 0 ×ˢ Ioi 0) :=
    (continuousOn_fst.rpow_const fun _ hq ↦ Or.inl (mem_Ioi.mp (mem_prod.mp hq).1).ne').div_const _
  have hint : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ z : ℂ, ‖z‖ ^ (2 * n) *
      Real.exp (-q.2 * ‖z‖ ^ m) / stieltjesSeriesReal q.1 m (‖z‖ ^ 2)) (Ioi 0 ×ˢ Ioi 0) := by
    intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hq₀1, hq₀2⟩ := mem_prod.mp hq₀; rw [mem_Ioi] at hq₀1 hq₀2
    have hs_nhds : (Ioi 0 ×ˢ Ioi (q₀.2 / 2) : Set (ℝ × ℝ)) ∈ 𝓝 q₀ :=
      (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hq₀1, half_lt_self hq₀2⟩
    let F : ℝ × ℝ → ℂ → ℝ := fun q z ↦
      ‖z‖ ^ (2 * n) * Real.exp (-q.2 * ‖z‖ ^ m) / stieltjesSeriesReal q.1 m (‖z‖ ^ 2)
    have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (F q) volume := by
      filter_upwards [hs_nhds] with q hq
      have hq1 : 0 < q.1 := mem_Ioi.mp (mem_prod.mp hq).1
      exact (((continuous_norm.pow (2 * n)).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hm.le)))).div
          ((contDiff_stieltjesSeriesReal hq1 hm).continuous.comp (continuous_norm.pow 2))
          fun z ↦ (stieltjesSeriesReal_pos hq1 hm (sq_nonneg ‖z‖)).ne').aestronglyMeasurable
    have h_bound : ∀ᶠ q in 𝓝 q₀, ∀ᵐ z ∂(volume : Measure ℂ), ‖F q z‖ ≤
        Real.Gamma (2 / m) * (‖z‖ ^ (2 * n) * Real.exp (-(q₀.2 / 2) * ‖z‖ ^ m)) := by
      filter_upwards [hs_nhds] with q hq; refine ae_of_all _ fun z ↦ ?_
      obtain ⟨hq1, hq2⟩ := mem_prod.mp hq; rw [mem_Ioi] at hq1 hq2
      have hS_pos := stieltjesSeriesReal_pos hq1 hm (sq_nonneg ‖z‖)
      have hG_pos : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (div_pos zero_lt_two hm)
      have h_inv_S : (stieltjesSeriesReal q.1 m (‖z‖ ^ 2))⁻¹ ≤ Real.Gamma (2 / m) := by
        rw [← inv_inv (Real.Gamma (2 / m))]
        exact inv_anti₀ (inv_pos.mpr hG_pos) (inv_Gamma_le_stieltjesSeriesReal hq1 hm (sq_nonneg _))
      have h_exp : Real.exp (-q.2 * ‖z‖ ^ m) ≤ Real.exp (-(q₀.2 / 2) * ‖z‖ ^ m) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg z) m])
      dsimp only [F]; rw [Real.norm_of_nonneg (div_nonneg (by positivity) hS_pos.le),
        div_eq_mul_inv, mul_comm _ _⁻¹]; gcongr
    have h_cont : ∀ᵐ z ∂(volume : Measure ℂ), ContinuousAt (fun q ↦ F q z) q₀ := ae_of_all _
      fun z ↦ (ContinuousAt.mul (by fun_prop) (by fun_prop)).div
        (((continuousOn_stieltjesSeriesReal_uncurry hm).comp
          (continuousOn_fst.prodMk continuousOn_const) fun _ hq ↦
          ⟨mem_Ioi.mp (mem_prod.mp hq).1, mem_univ _⟩).continuousAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq₀1, mem_univ _⟩))
        (stieltjesSeriesReal_pos hq₀1 hm (sq_nonneg ‖z‖)).ne'
    exact continuousAt_of_dominated hF_meas h_bound
      ((integrable_norm_pow_mul_exp_neg_mul_rpow hm (half_pos hq₀2) (2 * n)).const_mul _) h_cont
  refine (hpre.mul hint).congr fun q _ ↦ ?_; rw [Pi.mul_apply, berezinMomentIntegral_def]

/-- Partial derivative with respect to the second parameter `β` of `berezinMomentIntegral` when
`m = 2 * p`. -/
theorem hasDerivAt_berezinMomentIntegral_snd {p : ℕ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (n : ℕ) :
    HasDerivAt (fun b ↦ berezinMomentIntegral (2 * (p : ℝ)) α b n)
      (-((n : ℝ) + 1) / (α ^ 2 * p) * berezinMomentIntegral (2 * (p : ℝ)) α β (n + p)) β := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hm : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  let F : ℝ → ℂ → ℝ := fun b z ↦ ‖z‖ ^ (2 * n) * Real.exp (-b * ‖z‖ ^ (2 * (p : ℝ))) /
    stieltjesSeriesReal α (2 * (p : ℝ)) (‖z‖ ^ 2)
  let F' : ℝ → ℂ → ℝ := fun b z ↦ -(‖z‖ ^ (2 * (n + p)) *
    Real.exp (-b * ‖z‖ ^ (2 * (p : ℝ))) / stieltjesSeriesReal α (2 * (p : ℝ)) (‖z‖ ^ 2))
  have hc := (contDiff_stieltjesSeriesReal hα hm).continuous
  have hrpow_cont : Continuous fun z : ℂ ↦ ‖z‖ ^ (2 * (p : ℝ)) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
  have hmeas : ∀ (k : ℕ) (b : ℝ), AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ (2 * k) *
      Real.exp (-b * ‖z‖ ^ (2 * (p : ℝ))) / stieltjesSeriesReal α (2 * (p : ℝ)) (‖z‖ ^ 2))
      volume := fun k b ↦ (((continuous_norm.pow (2 * k)).mul (Real.continuous_exp.comp
        (continuous_const.mul hrpow_cont))).div (hc.comp (continuous_norm.pow 2)) fun z ↦
        (stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)).ne').aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(volume : Measure ℂ), ∀ b ∈ Ioi (β / 2),
      ‖F' b z‖ ≤ ‖z‖ ^ (2 * (n + p)) * Real.exp (-(β / 2) * ‖z‖ ^ (2 * (p : ℝ))) /
        stieltjesSeriesReal α (2 * (p : ℝ)) (‖z‖ ^ 2) := ae_of_all _ fun z b hb ↦ by
    have hS_pos := stieltjesSeriesReal_pos hα hm (sq_nonneg ‖z‖)
    have h_exp : Real.exp (-b * ‖z‖ ^ (2 * (p : ℝ))) ≤
        Real.exp (-(β / 2) * ‖z‖ ^ (2 * (p : ℝ))) := Real.exp_le_exp.mpr
      (by nlinarith [mem_Ioi.mp hb, Real.rpow_nonneg (norm_nonneg z) (2 * (p : ℝ))])
    dsimp only [F']; rw [norm_neg, Real.norm_of_nonneg (div_nonneg (by positivity) hS_pos.le)]
    gcongr
  have h_diff : ∀ᵐ z ∂(volume : Measure ℂ), ∀ b ∈ Ioi (β / 2),
      HasDerivAt (fun x ↦ F x z) (F' b z) b := ae_of_all _ fun z b _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * ‖z‖ ^ (2 * (p : ℝ))))
        (-(‖z‖ ^ (2 * (p : ℝ))) * Real.exp (-b * ‖z‖ ^ (2 * (p : ℝ)))) b :=
      (((hasDerivAt_neg b).mul_const (‖z‖ ^ (2 * (p : ℝ)))).exp).congr_deriv (by ring)
    refine ((hexp.const_mul (‖z‖ ^ (2 * n))).div_const
      (stieltjesSeriesReal α (2 * (p : ℝ)) (‖z‖ ^ 2))).congr_deriv ?_
    dsimp only [F']; rw [rpow_two_mul_nat, show 2 * (n + p) = 2 * n + 2 * p by ring, pow_add]; ring
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioi.mem_nhds (half_lt_self hβ)) (Filter.Eventually.of_forall fun b ↦ hmeas n b)
    (integrable_norm_pow_mul_exp_div_stieltjesSeriesReal hm hα hβ (2 * n)) (hmeas (n + p) β).neg
    h_bound (integrable_norm_pow_mul_exp_div_stieltjesSeriesReal hm hα (half_pos hβ) (2 * (n + p)))
    h_diff).2
  have hconst := (hint.const_mul (α ^ (4 * (n : ℝ) / (2 * (p : ℝ))) /
    Real.Gamma ((2 * (n : ℝ) + 2) / (2 * (p : ℝ))))).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ berezinMomentIntegral_def (2 * (p : ℝ)) α b n :
        (fun b ↦ berezinMomentIntegral (2 * (p : ℝ)) α b n) =ᶠ[𝓝 β] _)
  refine hconst.congr_deriv ?_; rw [berezinMomentIntegral_def, integral_neg]
  have hGn_pos : 0 < Real.Gamma ((2 * (n : ℝ) + 2) / (2 * (p : ℝ))) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [show (2 * ((n + p : ℕ) : ℝ) + 2) / (2 * (p : ℝ)) = (2 * (n : ℝ) + 2) / (2 * (p : ℝ)) + 1 by
      push_cast; field_simp [hp0.ne']; ring, Real.Gamma_add_one (by positivity),
    show (2 * (n : ℝ) + 2) / (2 * (p : ℝ)) = ((n : ℝ) + 1) / p by field_simp [hp0.ne'],
    show 4 * ((n + p : ℕ) : ℝ) / (2 * (p : ℝ)) = 4 * (n : ℝ) / (2 * (p : ℝ)) + 2 by
      push_cast; field_simp [hp0.ne']; ring, Real.rpow_add hα, Real.rpow_two]
  have hα_pow_ne : α ^ (4 * (n : ℝ) / (2 * (p : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  field_simp [hp0.ne', hα.ne', hα_pow_ne, hGn_pos.ne']

/-! ### 3. Mixed Partial Symmetry and Algebraic Identity at `α = 1` -/

private lemma hasFDerivAt_of_continuousOn_partialDerivs {f f₁ f₂ : ℝ → ℝ → ℝ}
    {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hf₁ : ∀ q ∈ s, HasDerivAt (fun x ↦ f x q.2) (f₁ q.1 q.2) q.1)
    (hf₂ : ∀ q ∈ s, HasDerivAt (fun y ↦ f q.1 y) (f₂ q.1 q.2) q.2)
    (hc₁ : ContinuousOn (fun q : ℝ × ℝ ↦ f₁ q.1 q.2) s)
    (hc₂ : ContinuousOn (fun q : ℝ × ℝ ↦ f₂ q.1 q.2) s) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ s) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2) (f₁ q₀.1 q₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f₂ q₀.1 q₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ := by
  let φ₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f₁ x y)
  let φ₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f₂ x y)
  have hnhds : s ∈ 𝓝 q₀ := hs.mem_nhds hq₀
  have hφ₁ : ∀ᶠ q in 𝓝 q₀, HasFDerivAt (fun x ↦ f x q.2) (↿φ₁ q) q.1 := by
    filter_upwards [hnhds] with ⟨x, y⟩ hq
    exact (hf₁ (x, y) hq).hasFDerivAt.congr_fderiv (by
      ext; change (ContinuousLinearMap.toSpanSingleton ℝ (f₁ x y)) 1 = φ₁ x y 1; simp [φ₁])
  have hφ₂ : ∀ᶠ q in 𝓝 q₀, HasFDerivAt (fun y ↦ f q.1 y) (↿φ₂ q) q.2 := by
    filter_upwards [hnhds] with ⟨x, y⟩ hq
    exact (hf₂ (x, y) hq).hasFDerivAt.congr_fderiv (by
      ext; change (ContinuousLinearMap.toSpanSingleton ℝ (f₂ x y)) 1 = φ₂ x y 1; simp [φ₂])
  refine (hasStrictFDerivAt_uncurry_coprod (f₁ := φ₁) (f₂ := φ₂) hφ₁ hφ₂
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp (hc₁.continuousAt hnhds))
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp
      (hc₂.continuousAt hnhds))).hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  change φ₁ q₀.1 q₀.2 u + φ₂ q₀.1 q₀.2 v = _; simp [φ₁, φ₂, mul_comm]

private def weightedMomentZero (p : ℕ) (a b : ℝ) : ℝ :=
  a ^ 2 * b ^ 2 * berezinMomentIntegral (2 * (p : ℝ)) a b 0

private def weightedMomentZeroDeriv2 (p : ℕ) (a b : ℝ) : ℝ :=
  2 * a ^ 2 * b * berezinMomentIntegral (2 * (p : ℝ)) a b 0 -
    (b ^ 2 / p) * berezinMomentIntegral (2 * (p : ℝ)) a b p

private def weightedMomentZeroDeriv2Snd (p : ℕ) (a b : ℝ) : ℝ :=
  2 * a ^ 2 * berezinMomentIntegral (2 * (p : ℝ)) a b 0 -
    (2 * a ^ 2 * b / (a ^ 2 * p)) * berezinMomentIntegral (2 * (p : ℝ)) a b p -
    (2 * b / p) * berezinMomentIntegral (2 * (p : ℝ)) a b p +
    (b ^ 2 * ((p : ℝ) + 1) / (a ^ 2 * p ^ 2)) * berezinMomentIntegral (2 * (p : ℝ)) a b (2 * p)

private def weightedMomentMixedExpr (p : ℕ) (a b : ℝ) : ℝ :=
  4 * a * b * berezinMomentIntegral (2 * (p : ℝ)) b a 0 -
    (2 * a ^ 2 / (b * p)) * berezinMomentIntegral (2 * (p : ℝ)) b a p +
    (((p : ℝ) + 1) / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) b a (2 * p) -
    (b ^ 2 / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) b a 0 +
    ((a - b) / p ^ 3) * berezinMomentIntegral (2 * (p : ℝ)) b a p

private lemma hasDerivAt_weightedMomentZero_snd {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    HasDerivAt (fun y ↦ weightedMomentZero p a y) (weightedMomentZeroDeriv2 p a b) b := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  refine ((((hasDerivAt_pow 2 b).const_mul (a ^ 2)).mul (hasDerivAt_berezinMomentIntegral_snd hp ha
    hb 0)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [weightedMomentZeroDeriv2]; rw [Nat.zero_add]; simp only [Nat.cast_zero, zero_add]
  field_simp [hp0, ha.ne']; ring

private lemma hasDerivAt_weightedMomentZeroDeriv2_snd {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : HasDerivAt (fun y ↦ weightedMomentZeroDeriv2 p a y)
      (weightedMomentZeroDeriv2Snd p a b) b := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  refine ((((hasDerivAt_id b).const_mul (2 * a ^ 2)).mul (hasDerivAt_berezinMomentIntegral_snd hp ha
    hb 0)).sub (((hasDerivAt_pow 2 b).div_const (p : ℝ)).mul
      (hasDerivAt_berezinMomentIntegral_snd hp ha hb p))).congr_deriv ?_
  dsimp only [weightedMomentZeroDeriv2Snd, id_eq]; rw [Nat.zero_add, two_mul p]
  simp only [Nat.cast_zero, zero_add]; field_simp [hp0, ha.ne']; ring

private lemma hasDerivAt_weightedMomentZeroDeriv2_fst {p : ℕ} (hp : 1 ≤ p)
    (hcomm : ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ weightedMomentZeroDeriv2 p x b) (weightedMomentMixedExpr p a b) a := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  let g : ℝ → ℝ := fun x ↦ 2 * x ^ 2 * b * berezinMomentIntegral (2 * (p : ℝ)) b x 0 -
    (b ^ 2 / p) * berezinMomentIntegral (2 * (p : ℝ)) b x p -
    ((x - b) * b ^ 2 / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) b x 0
  have heq : (fun x ↦ weightedMomentZeroDeriv2 p x b) =ᶠ[𝓝 a] g := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx; have hx0 : 0 < x := mem_Ioi.mp hx
    have h0 := berezinMomentIntegral_zero_eq hp hx0 hb (fun δ hδ ↦ hcomm x b δ hx0 hb hδ)
    have hp_sub := berezinMomentIntegral_p_sub hp hx0 hb (fun δ hδ ↦ hcomm x b δ hx0 hb hδ)
    have hUp_eq : berezinMomentIntegral (2 * (p : ℝ)) x b p = berezinMomentIntegral (2 * (p : ℝ))
        b x p + ((x - b) / p) * berezinMomentIntegral (2 * (p : ℝ)) b x 0 := by rw [← h0]; linarith
    dsimp only [weightedMomentZeroDeriv2, g]; rw [h0, hUp_eq]; ring
  have hU0 := hasDerivAt_berezinMomentIntegral_snd hp hb ha 0
  have h1 := ((hasDerivAt_pow 2 a).const_mul (2 * b)).mul hU0
  have h2 := (hasDerivAt_berezinMomentIntegral_snd hp hb ha p).const_mul (b ^ 2 / p)
  have h3 := ((((hasDerivAt_id a).sub_const b).mul_const (b ^ 2)).div_const ((p : ℝ) ^ 2)).mul hU0
  refine (((h1.sub h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    dsimp only [g, Pi.mul_apply, Pi.sub_apply, id_eq]; ring)
    |>.congr_deriv ?_).congr_of_eventuallyEq heq
  dsimp only [weightedMomentMixedExpr, id_eq]; rw [Nat.zero_add, two_mul p]
  simp only [Nat.cast_zero, zero_add]; field_simp [hp0, hb.ne']; ring

/-- Mixed partial symmetry for `berezinMomentIntegral` when `m = 2 * p`. -/
theorem berezinMomentIntegral_mixedPartial_eq {p : ℕ} (hp : 1 ≤ p)
    (hcomm : ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    4 * α * β * berezinMomentIntegral (2 * (p : ℝ)) β α 0 -
        (2 * α ^ 2 / (β * p)) * berezinMomentIntegral (2 * (p : ℝ)) β α p +
        (((p : ℝ) + 1) / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) β α (2 * p) -
        (β ^ 2 / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) β α 0 +
        ((α - β) / p ^ 3) * berezinMomentIntegral (2 * (p : ℝ)) β α p =
      4 * β * α * berezinMomentIntegral (2 * (p : ℝ)) α β 0 -
        (2 * β ^ 2 / (α * p)) * berezinMomentIntegral (2 * (p : ℝ)) α β p +
        (((p : ℝ) + 1) / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) α β (2 * p) -
        (α ^ 2 / p ^ 2) * berezinMomentIntegral (2 * (p : ℝ)) α β 0 +
        ((β - α) / p ^ 3) * berezinMomentIntegral (2 * (p : ℝ)) α β p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let s : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0; have hs_open : IsOpen s := isOpen_Ioi.prod isOpen_Ioi
  have hU : ∀ n : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦
      berezinMomentIntegral (2 * (p : ℝ)) q.1 q.2 n) s :=
    fun n ↦ continuousOn_berezinMomentIntegral (by positivity) n
  have hUs : ∀ n : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦
      berezinMomentIntegral (2 * (p : ℝ)) q.2 q.1 n) s :=
    fun n ↦ (hU n).comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hq ↦
      ⟨(mem_prod.mp hq).2, (mem_prod.mp hq).1⟩
  have hG2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ weightedMomentZeroDeriv2 p q.1 q.2) s := by
    have := hU 0; have := hU p; dsimp only [weightedMomentZeroDeriv2]; fun_prop
  have hG1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ weightedMomentZeroDeriv2 p q.2 q.1) s :=
    hG2_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hq ↦
      ⟨(mem_prod.mp hq).2, (mem_prod.mp hq).1⟩
  have hG_fderiv : ∀ q ∈ s, HasFDerivAt (fun r : ℝ × ℝ ↦ weightedMomentZero p r.1 r.2)
      (weightedMomentZeroDeriv2 p q.2 q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        weightedMomentZeroDeriv2 p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun q hq ↦ by
    refine hasFDerivAt_of_continuousOn_partialDerivs (f := weightedMomentZero p)
      (f₁ := fun x y ↦ weightedMomentZeroDeriv2 p y x) (f₂ := weightedMomentZeroDeriv2 p)
      hs_open (fun r hr ↦ ?_) (fun r hr ↦ hasDerivAt_weightedMomentZero_snd hp
        (mem_Ioi.mp (mem_prod.mp hr).1) (mem_Ioi.mp (mem_prod.mp hr).2)) hG1_cont hG2_cont hq
    obtain ⟨hr1, hr2⟩ := mem_prod.mp hr; rw [mem_Ioi] at hr1 hr2
    refine (hasDerivAt_weightedMomentZero_snd hp hr2 hr1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr1] with x hx; have hx0 := mem_Ioi.mp hx
    have h0 := berezinMomentIntegral_zero_eq hp hx0 hr2 (fun δ hδ ↦ hcomm x r.2 δ hx0 hr2 hδ)
    dsimp only [weightedMomentZero]; rw [h0]; ring
  have hG2_fst_cont : ContinuousOn (fun q : ℝ × ℝ ↦ weightedMomentMixedExpr p q.1 q.2) s := by
    have := hUs 0; have := hUs p; have := hUs (2 * p); dsimp only [weightedMomentMixedExpr]
    fun_prop (disch := intro q hq; first
      | exact mul_ne_zero (mem_Ioi.mp (mem_prod.mp hq).2).ne' hp0.ne'
      | exact pow_ne_zero _ hp0.ne')
  have hG2_snd_cont : ContinuousOn (fun q : ℝ × ℝ ↦ weightedMomentZeroDeriv2Snd p q.1 q.2) s := by
    have := hU 0; have := hU p; have := hU (2 * p); dsimp only [weightedMomentZeroDeriv2Snd]
    fun_prop (disch := intro q hq; first
      | exact mul_ne_zero (pow_ne_zero 2 (mem_Ioi.mp (mem_prod.mp hq).1).ne') hp0.ne'
      | exact mul_ne_zero (pow_ne_zero 2 (mem_Ioi.mp (mem_prod.mp hq).1).ne')
          (pow_ne_zero 2 hp0.ne'))
  have hG2_fderiv : ∀ q ∈ s, HasFDerivAt (fun r : ℝ × ℝ ↦ weightedMomentZeroDeriv2 p r.1 r.2)
      (weightedMomentMixedExpr p q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        weightedMomentZeroDeriv2Snd p q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun q hq ↦
    hasFDerivAt_of_continuousOn_partialDerivs (f := weightedMomentZeroDeriv2 p) hs_open
      (fun r hr ↦ hasDerivAt_weightedMomentZeroDeriv2_fst hp hcomm
        (mem_Ioi.mp (mem_prod.mp hr).1) (mem_Ioi.mp (mem_prod.mp hr).2))
      (fun r hr ↦ hasDerivAt_weightedMomentZeroDeriv2_snd hp
        (mem_Ioi.mp (mem_prod.mp hr).1) (mem_Ioi.mp (mem_prod.mp hr).2))
      hG2_fst_cont hG2_snd_cont hq
  let swapL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hsymm := second_derivative_symmetric_of_eventually
    (by filter_upwards [hs_open.mem_nhds ⟨hα, hβ⟩] with q hq using hG_fderiv q hq)
    ((((hG2_fderiv (β, α) ⟨hβ, hα⟩).comp (α, β) swapL.hasFDerivAt).smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hG2_fderiv (α, β) ⟨hα, hβ⟩).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))) (1, 0) (0, 1)
  simpa [swapL, weightedMomentMixedExpr] using hsymm

/-- Algebraic identity at `α = 1` relating `U_{1,β}(p)` and `U_{1,β}(0)` for `m = 2 * p`. -/
theorem berezinMomentIntegral_one_rel {p : ℕ} (hp : 1 ≤ p)
    (hcomm : ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ → berezinTransformFun β (2 * (p : ℝ))
        (berezinTransform α (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0 =
      berezinTransformFun α (2 * (p : ℝ))
        (berezinTransform β (2 * (p : ℝ)) (radialExpLp (2 * (p : ℝ)) δ)) 0)
    {β : ℝ} (hβ : 1 < β) :
    (((p : ℝ) + 1) ^ 2 / p ^ 3 + 2 * (1 + β + β ^ 2) / (β * p) - 2 / p ^ 3) *
        berezinMomentIntegral (2 * (p : ℝ)) 1 β p =
      ((1 - β) * ((p : ℝ) + 1) ^ 2 / (2 * p ^ 4) + (1 + β) / p ^ 2 +
          2 / (β * p ^ 2) - (1 - β) / p ^ 4) *
        berezinMomentIntegral (2 * (p : ℝ)) 1 β 0 := by
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'; have hβ0 : 0 < β := by linarith
  have hcomm1 : ∀ δ : ℝ, 0 < δ → _ := fun δ hδ ↦ hcomm 1 β δ zero_lt_one hβ0 hδ
  have hmix := berezinMomentIntegral_mixedPartial_eq hp hcomm zero_lt_one hβ0
  set U0 := berezinMomentIntegral (2 * (p : ℝ)) 1 β 0
  set Up := berezinMomentIntegral (2 * (p : ℝ)) 1 β p
  set U2p := berezinMomentIntegral (2 * (p : ℝ)) 1 β (2 * p)
  have hba_p : berezinMomentIntegral (2 * (p : ℝ)) β 1 p = Up - ((1 - β) / p) * U0 := by
    linarith [berezinMomentIntegral_p_sub hp zero_lt_one hβ0 hcomm1]
  have hba_2p : berezinMomentIntegral (2 * (p : ℝ)) β 1 (2 * p) = U2p -
      ((1 - β) * ((p : ℝ) + 1) / p) * Up + ((1 - β) ^ 2 * ((p : ℝ) + 1) / (2 * p ^ 2)) * U0 := by
    linarith [berezinMomentIntegral_two_p_sub hp zero_lt_one hβ0 hcomm1]
  rw [← berezinMomentIntegral_zero_eq hp zero_lt_one hβ0 hcomm1, hba_p, hba_2p] at hmix
  have hdiff : (1 - β) *
      ((((p : ℝ) + 1) ^ 2 / p ^ 3 + 2 * (1 + β + β ^ 2) / (β * p) - 2 / p ^ 3) * Up -
      ((1 - β) * ((p : ℝ) + 1) ^ 2 / (2 * p ^ 4) + (1 + β) / p ^ 2 +
        2 / (β * p ^ 2) - (1 - β) / p ^ 4) * U0) =
      -((4 * 1 * β * U0 - (2 * 1 ^ 2 / (β * p)) * (Up - ((1 - β) / p) * U0) +
          (((p : ℝ) + 1) / p ^ 2) * (U2p - ((1 - β) * ((p : ℝ) + 1) / p) * Up +
            ((1 - β) ^ 2 * ((p : ℝ) + 1) / (2 * p ^ 2)) * U0) -
          (β ^ 2 / p ^ 2) * U0 + ((1 - β) / p ^ 3) * (Up - ((1 - β) / p) * U0)) -
        (4 * β * 1 * U0 - (2 * β ^ 2 / (1 * p)) * Up + (((p : ℝ) + 1) / p ^ 2) * U2p -
          (1 ^ 2 / p ^ 2) * U0 + ((β - 1) / p ^ 3) * Up)) := by field_simp [hp0, hβ0.ne']; ring
  rw [sub_eq_zero.mpr hmix, neg_zero] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by linarith))

/-! ### 4. Radial Laplace Bounds and Lemma 2.3 (`m = 2`) -/

/-- Lower Laplace bound for the zeroth moment integral at `α = 1` and `β ≥ 1`. -/
theorem integral_exp_div_stieltjesSeriesReal_ge {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ : 1 ≤ β) :
    (π * Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1) * β ^ (-(1 : ℝ) / p) ≤
      ∫ z : ℂ, Real.exp (-β * ‖z‖ ^ (2 * p)) /
        stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hm : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let r : ℝ := β ^ (-(1 : ℝ) / (2 * (p : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hβ_pos _
  have hr_le_one : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le)
  let f : ℂ → ℝ := fun z ↦
    Real.exp (-β * ‖z‖ ^ (2 * p)) / stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2)
  have hf_int : Integrable f volume := (integrable_norm_pow_mul_exp_div_stieltjesSeriesReal
    hm zero_lt_one hβ_pos 0).congr (ae_of_all _ fun z ↦ by
      dsimp only [f]; rw [pow_zero, one_mul, rpow_two_mul_nat])
  have hvol_ball : volume (ball (0 : ℂ) r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal π := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by rw [Complex.finrank_real_complex]),
      Complex.finrank_real_complex, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
  have h_ball_int :
      (∫ z in ball (0 : ℂ) r, (Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1 : ℝ)) ≤
        ∫ z in ball (0 : ℂ) r, f z := by
    refine setIntegral_mono_on (integrableOn_const (by rw [hvol_ball]; finiteness))
      hf_int.integrableOn measurableSet_ball fun z hz ↦ ?_
    have hz_norm : ‖z‖ < r := by simpa [mem_ball_zero_iff] using hz
    have hz_sq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz_norm.le.trans hr_le_one]
    have hrpow_r : r ^ (2 * p) = β⁻¹ := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le, show (-(1 : ℝ) /
        (2 * (p : ℝ))) * ((2 * p : ℕ) : ℝ) = -1 by push_cast; field_simp [hp0.ne'],
        Real.rpow_neg_one]
    have hexp : Real.exp (-1) ≤ Real.exp (-β * ‖z‖ ^ (2 * p)) := Real.exp_le_exp.mpr (by
      have h1 : β * ‖z‖ ^ (2 * p) ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg z) hz_norm.le (2 * p)).trans_eq hrpow_r) hβ_pos.le
      rw [mul_inv_cancel₀ hβ_pos.ne'] at h1; linarith)
    exact div_le_div₀ (Real.exp_nonneg _) hexp
      (stieltjesSeriesReal_pos zero_lt_one hm (sq_nonneg ‖z‖))
      (monotoneOn_stieltjesSeriesReal zero_lt_one hm (sq_nonneg ‖z‖) zero_le_one hz_sq_le)
  have h_const_val :
      (∫ z in ball (0 : ℂ) r, (Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1 : ℝ)) =
        (π * Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1) * β ^ (-(1 : ℝ) / p) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal Real.pi_nonneg,
      show r ^ 2 = β ^ (-(1 : ℝ) / p) by dsimp only [r]; rw [← Real.rpow_natCast,
        ← Real.rpow_mul hβ_pos.le, show (-(1 : ℝ) / (2 * (p : ℝ))) * ((2 : ℕ) : ℝ) =
        -(1 : ℝ) / p by push_cast; field_simp [hp0.ne']]]; ring
  exact h_const_val.symm.trans_le (h_ball_int.trans (setIntegral_le_integral hf_int
    (ae_of_all _ fun z ↦ div_nonneg (Real.exp_nonneg _)
      (stieltjesSeriesReal_pos zero_lt_one hm (sq_nonneg ‖z‖)).le)))

/-- Upper Laplace bound for the `(2 * p)`-th moment integral at `α = 1` and `0 < β`. -/
theorem integral_norm_pow_mul_exp_div_stieltjesSeriesReal_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ}
    (hβ : 0 < β) :
    (∫ z : ℂ, ‖z‖ ^ (2 * p) * Real.exp (-β * ‖z‖ ^ (2 * p)) /
        stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2)) ≤
      Real.Gamma (1 / p) * (π / p) * Real.Gamma (1 + 1 / p) * β ^ (-((p : ℝ) + 1) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp; have hm : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hq : (-2 : ℝ) < 2 * (p : ℝ) := by linarith
  have hf_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * p) * Real.exp (-β * ‖z‖ ^ (2 * p)) /
      stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2)) volume := by
    have h := integrable_norm_pow_mul_exp_div_stieltjesSeriesReal hm zero_lt_one hβ (2 * p)
    simp_rw [rpow_two_mul_nat] at h; exact h
  have hg_int : Integrable (fun z : ℂ ↦ Real.Gamma (1 / (p : ℝ)) *
      (‖z‖ ^ (2 * (p : ℝ)) * Real.exp (-β * ‖z‖ ^ (2 * (p : ℝ))))) volume :=
    (integrable_rpow_mul_exp_neg_mul_rpow_of_pos hm hq hβ).const_mul _
  refine (integral_mono hf_int hg_int fun z ↦ ?_).trans_eq ?_
  · have hS_ge := inv_Gamma_le_stieltjesSeriesReal zero_lt_one hm (sq_nonneg ‖z‖)
    rw [show 2 / (2 * (p : ℝ)) = 1 / (p : ℝ) by field_simp [hp0.ne']] at hS_ge
    have hinv : (stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2))⁻¹ ≤ Real.Gamma (1 / (p : ℝ)) := by
      rw [← inv_inv (Real.Gamma (1 / (p : ℝ)))]
      exact inv_anti₀ (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))) hS_ge
    rw [div_eq_mul_inv, mul_comm _ _⁻¹, rpow_two_mul_nat]
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow_of_pos hm hq hβ,
      show 2 * π / (2 * (p : ℝ)) = π / p by field_simp [hp0.ne'],
      show -(2 * (p : ℝ) + 2) / (2 * (p : ℝ)) = -((p : ℝ) + 1) / p by field_simp [hp0.ne'],
      show (2 * (p : ℝ) + 2) / (2 * (p : ℝ)) = 1 + 1 / p by field_simp [hp0.ne']]; ring

/-- If `m` is an even positive integer and `(B_{β,m} B_{α,m} f_δ)(0) =
(B_{α,m} B_{β,m} f_δ)(0)` for all `α, β, δ > 0`, then `m = 2`. -/
theorem even_eq_two_of_comm_zero {m : ℝ} (hm_even : ∃ p : ℕ, 0 < p ∧ m = 2 * (p : ℝ))
    (hcomm : ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ → berezinTransformFun β m
        (berezinTransform α m (radialExpLp m δ)) 0 =
      berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0) : m = 2 := by
  rcases hm_even with ⟨p, hp, rfl⟩; by_contra hne
  have hp2 : 2 ≤ p := by
    by_contra hlt; have hp1 : p = 1 := (by omega); subst hp1; exact hne (by norm_num)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_real2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hG1_pos : 0 < Real.Gamma (1 / (p : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  let c₀ : ℝ := ((p : ℝ) - 1) ^ 2 / (20 * p ^ 5) *
    (π * Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1)
  let C₁ : ℝ := Real.Gamma (1 / p) * (π / p) * Real.Gamma (1 + 1 / p)
  have hc₀_pos : 0 < c₀ := by
    have := sq_pos_of_ne_zero (by linarith : (p : ℝ) - 1 ≠ 0)
    have := stieltjesSeriesReal_pos zero_lt_one (by positivity : (0 : ℝ) < 2 * (p : ℝ)) zero_le_one
    dsimp only [c₀]; positivity
  let β : ℝ := max 2 (C₁ / c₀ + 1)
  have hβ_gt_one : 1 < β := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt_one
  have hrel := berezinMomentIntegral_one_rel hp hcomm hβ_gt_one
  set U0 := berezinMomentIntegral (2 * (p : ℝ)) 1 β 0
  set Up := berezinMomentIntegral (2 * (p : ℝ)) 1 β p
  set I0 := ∫ z : ℂ, Real.exp (-β * ‖z‖ ^ (2 * p)) /
    stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2)
  set Ip := ∫ z : ℂ, ‖z‖ ^ (2 * p) * Real.exp (-β * ‖z‖ ^ (2 * p)) /
    stieltjesSeriesReal 1 (2 * (p : ℝ)) (‖z‖ ^ 2)
  have hA_le : ((p : ℝ) + 1) ^ 2 / p ^ 3 + 2 * (1 + β + β ^ 2) / (β * p) - 2 / p ^ 3 ≤ 10 * β := by
    have h1 : ((p : ℝ) + 1) ^ 2 / p ^ 3 - 2 / p ^ 3 ≤ 4 * β := by
      rw [← sub_div, div_le_iff₀ (by positivity)]
      nlinarith [show (4 : ℝ) * (p : ℝ) ^ 3 ≤ 4 * (p : ℝ) ^ 3 * β by nlinarith [pow_pos hp0 3]]
    linarith [show 2 * (1 + β + β ^ 2) / (β * p) ≤ 6 * β by
      rw [div_le_iff₀ (by positivity)]; nlinarith]
  have hB_ge : ((p : ℝ) - 1) ^ 2 / (2 * p ^ 4) * β ≤
      (1 - β) * ((p : ℝ) + 1) ^ 2 / (2 * p ^ 4) + (1 + β) / p ^ 2 +
        2 / (β * p ^ 2) - (1 - β) / p ^ 4 := by
    have h_id : (1 - β) * ((p : ℝ) + 1) ^ 2 / (2 * p ^ 4) + (1 + β) / p ^ 2 +
        2 / (β * p ^ 2) - (1 - β) / p ^ 4 = ((p : ℝ) - 1) ^ 2 / (2 * p ^ 4) * β +
        (3 * (p : ℝ) ^ 2 + 2 * p - 1) / (2 * p ^ 4) + 2 / (β * p ^ 2) := by
      field_simp [hp0.ne', hβ_pos.ne']; ring
    linarith [show 0 ≤ (3 * (p : ℝ) ^ 2 + 2 * p - 1) / (2 * p ^ 4) by
      exact div_nonneg (by nlinarith) (by positivity), show 0 ≤ 2 / (β * p ^ 2) by positivity]
  have hU_rel : (((p : ℝ) - 1) ^ 2 / (20 * p ^ 4)) * U0 ≤ Up := by
    have h1 : (((p : ℝ) - 1) ^ 2 / (2 * p ^ 4) * β) * U0 ≤ 10 * β * Up :=
      (mul_le_mul_of_nonneg_right hB_ge (berezinMomentIntegral_pos (m := 2 * (p : ℝ))
        (by positivity) zero_lt_one hβ_pos 0).le).trans
        (hrel.symm ▸ mul_le_mul_of_nonneg_right hA_le
          (berezinMomentIntegral_pos (m := 2 * (p : ℝ)) (by positivity) zero_lt_one hβ_pos p).le)
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < 10 * β)]
    linarith [show (10 * β) * ((((p : ℝ) - 1) ^ 2 / (20 * p ^ 4)) * U0) =
      (((p : ℝ) - 1) ^ 2 / (2 * p ^ 4) * β) * U0 by ring]
  have hI0 : Real.Gamma (1 / p) * U0 = I0 := by
    rw [show U0 = berezinMomentIntegral (2 * (p : ℝ)) 1 β 0 from rfl, berezinMomentIntegral_def,
      show 4 * ((0 : ℕ) : ℝ) / (2 * (p : ℝ)) = 0 by simp, Real.rpow_zero,
      show (2 * ((0 : ℕ) : ℝ) + 2) / (2 * (p : ℝ)) = 1 / (p : ℝ) by
        rw [Nat.cast_zero, mul_zero, zero_add]; field_simp [hp0.ne'],
      ← mul_assoc, mul_div_cancel₀ _ hG1_pos.ne', one_mul]
    simp_rw [mul_zero, pow_zero, one_mul, rpow_two_mul_nat]; rfl
  have hIp : ((1 / (p : ℝ)) * Real.Gamma (1 / p)) * Up = Ip := by
    rw [show Up = berezinMomentIntegral (2 * (p : ℝ)) 1 β p from rfl, berezinMomentIntegral_def,
      Real.one_rpow, show (2 * (p : ℝ) + 2) / (2 * (p : ℝ)) = 1 / (p : ℝ) + 1 by
      field_simp [hp0.ne']; ring, Real.Gamma_add_one (by positivity : (1 / (p : ℝ)) ≠ 0),
      ← mul_assoc, mul_div_cancel₀ _ (mul_pos (by positivity) hG1_pos).ne', one_mul]
    simp_rw [rpow_two_mul_nat]; rfl
  have hpow_le : c₀ * β ^ (-(1 : ℝ) / p) ≤ C₁ * β ^ (-((p : ℝ) + 1) / p) := calc
    c₀ * β ^ (-(1 : ℝ) / p) = ((p : ℝ) - 1) ^ 2 / (20 * p ^ 5) *
        ((π * Real.exp (-1) / stieltjesSeriesReal 1 (2 * (p : ℝ)) 1) * β ^ (-(1 : ℝ) / p)) := by
      dsimp only [c₀]; ring
    _ ≤ ((p : ℝ) - 1) ^ 2 / (20 * p ^ 5) * I0 := mul_le_mul_of_nonneg_left
        (integral_exp_div_stieltjesSeriesReal_ge hp hβ_gt_one.le) (by positivity)
    _ = (1 / (p : ℝ) * Real.Gamma (1 / p)) * ((((p : ℝ) - 1) ^ 2 / (20 * p ^ 4)) * U0) := by
      rw [← hI0]; ring
    _ ≤ (1 / (p : ℝ) * Real.Gamma (1 / p)) * Up := by gcongr
    _ = Ip := hIp
    _ ≤ C₁ * β ^ (-((p : ℝ) + 1) / p) :=
        integral_norm_pow_mul_exp_div_stieltjesSeriesReal_le hp hβ_pos
  have hmul_pow : c₀ * β ≤ C₁ := by
    have h1 := mul_le_mul_of_nonneg_right hpow_le
      (Real.rpow_nonneg hβ_pos.le (((p : ℝ) + 1) / p))
    rwa [mul_assoc c₀, ← Real.rpow_add hβ_pos, show -(1 : ℝ) / p + ((p : ℝ) + 1) / p = 1 by
        field_simp [hp0.ne']; ring, Real.rpow_one, mul_assoc C₁, ← Real.rpow_add hβ_pos,
      show -((p : ℝ) + 1) / p + ((p : ℝ) + 1) / p = 0 by ring, Real.rpow_zero, mul_one] at h1
  linarith [calc C₁ + c₀ = c₀ * (C₁ / c₀ + 1) := by field_simp [hc₀_pos.ne']
    _ ≤ c₀ * β := mul_le_mul_of_nonneg_left (le_max_right _ _) hc₀_pos.le
    _ ≤ C₁ := hmul_pow]

end Papers.arxiv_2510_07887
