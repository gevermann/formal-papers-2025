module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Goto, Genki Shibukawa,
   "Monotonicity of solutions to second order linear difference equations with constant
   coefficients", arXiv:2511.11728 (v1), https://arxiv.org/abs/2511.11728. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11728.Preliminaries
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp

/-!
# Monotone Properties 2 and 3 for Second-Order Linear Difference Equations

Formalizes Theorems 1.2, 1.5, 1.6 and Remarks 3.2, 3.4, 3.5 of Goto and Shibukawa
(`arXiv:2511.11728v1`, `GS_monotone.tex`).

## Main declarations

* Eventual monotone property 2 (Theorem 1.2): `domRoot_sub_ratio_succ`,
  `abs_domRoot_sub_ratio_succ`, `eventually_monotone_prop2_real_iff`,
  `eventually_monotone_prop2_iff`.
* Global monotone property 2 with `a_{-1} = 0` (Theorem 1.5): `seq_init_neg_one_zero_binet`,
  `seq_init_neg_one_zero_parabolic`, `seq_init_neg_one_zero_ne_zero`,
  `monot2_case_ii3_identity`, `monotone_prop2_iff`.
* Remarks 3.2 and 3.4 (difference Riccati equation): `rmk_monot2_general_init_counterexample`,
  `riccatiRatio`, `riccatiRatio_def`, `riccatiRatio_apply`, `riccatiRatio_zero_of_init`,
  `riccati_step_eq`, `riccati_monotone_iff`, `riccati_tendsto_domRootR_of_monotone`.
* Monotone property 3 (Theorem 1.6 and erratum): `seq_mul_domRoot_sub_eq`,
  `norm_seq_mul_domRoot_sub_eq`, `monotone_prop3_iff`, `monotone_prop3_real_iff`,
  `monotone_prop3_forall_init_iff`, `errata_thm1_6_counterexample`.
* Pisot number characterization (Remark 3.5 and errata): `IsPisotNumber`,
  `isPisotNumber_def`, `isPisotNumber_iff_tauCeti_isPisot`, `pisot_quadratic_char_iff`,
  `pisot_quadratic_subRoot_le_one_iff`, `errata_rmk3_5_counterexample_complex`,
  `errata_rmk3_5_counterexample_neg`.

## Source correspondence

* `GS_monotone.tex` (`arXiv:2511.11728v1`, Sections 1 and 3):
  `\label{thm:monot2-2}`, `\label{rmk:Pisot}`.

## Formalization Notes

* Theorem 1.6: when `c₁ = c₀ * domRoot a b` (an eigenmode),
  `‖a_n * α - a_{n+1}‖ = 0` for all `n`, so monotone property 3 holds even if `‖β‖ > 1`
  (`errata_thm1_6_counterexample`).
* Remark 3.5: `‖β‖ ≤ 1` for irreducible `x^2 - a*x + b` does not rule out
  complex conjugate roots (`a^2 - 4*b < 0`, `errata_rmk3_5_counterexample_complex`) or
  `α < -1` (`a < 0`, `errata_rmk3_5_counterexample_neg`); adding `0 ≤ a^2 - 4*b` and `0 < a`
  gives the exact equivalence (`pisot_quadratic_char_iff`).
-/

public section

namespace Papers.arxiv_2511_11728

/-! ### Theorem 1.2: Eventual monotone property 2 -/

/-- Exact ratio-error recurrence identity for `domRootR a b` when `0 ≤ a ^ 2 - 4 * b`. -/
theorem domRoot_sub_ratio_succ {a b c₀ c₁ : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b)
    {n : ℕ} (hn0 : seq a b c₀ c₁ n ≠ 0) (hn1 : seq a b c₀ c₁ (n + 1) ≠ 0) :
    domRootR a b - seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1) =
      (subRootR a b * (seq a b c₀ c₁ n / seq a b c₀ c₁ (n + 1))) *
        (domRootR a b - seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) := by
  have hsum : domRootR a b + subRootR a b = a := domRootR_add_subRootR a b
  have hmul : domRootR a b * subRootR a b = b := domRootR_mul_subRootR hΔ
  rw [seq_add_two_eq]
  field_simp [hn0, hn1]
  linear_combination seq a b c₀ c₁ (n + 1) * hsum - seq a b c₀ c₁ n * hmul

/-- Modulus form of the ratio-error recurrence identity when `a * b ≠ 0` and `0 ≤ a ^ 2 - 4 * b`. -/
theorem abs_domRoot_sub_ratio_succ {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    {n : ℕ} (hn0 : seq a b c₀ c₁ n ≠ 0) (hn1 : seq a b c₀ c₁ (n + 1) ≠ 0) :
    |domRootR a b - seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1)| =
      |subRootR a b * (seq a b c₀ c₁ n / seq a b c₀ c₁ (n + 1))| *
        |domRootR a b - seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n| := by
  let _ := hab
  rw [domRoot_sub_ratio_succ hΔ hn0 hn1, abs_mul]

private lemma domRootR_ne_zero_of_mul_ne_zero {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) : domRootR a b ≠ 0 := by
  have h0 : domRoot a b ≠ 0 := domRoot_ne_zero hab
  rw [domRoot_of_nonneg hΔ, Complex.ofReal_ne_zero] at h0
  exact h0

private lemma subRootR_ne_zero_of_mul_ne_zero {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) : subRootR a b ≠ 0 := by
  have h0 : subRoot a b ≠ 0 := subRoot_ne_zero hab
  rw [subRoot_of_nonneg hΔ, Complex.ofReal_ne_zero] at h0
  exact h0

private lemma domRootR_eq_half_of_disc_nonpos {a b : ℝ} (hΔ : a ^ 2 - 4 * b ≤ 0) :
    domRootR a b = a / 2 := by
  have hp : alphaPlus a b = a / 2 := by
    rw [alphaPlus_def, Real.sqrt_eq_zero_of_nonpos hΔ, add_zero]
  have hm : alphaMinus a b = a / 2 := by
    rw [alphaMinus_def, Real.sqrt_eq_zero_of_nonpos hΔ, sub_zero]
  rw [domRootR_def, hp, hm, ite_self]

private lemma norm_domRoot_sub_ratio_eq_abs {a b c₀ c₁ : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b) (m : ℕ) :
    ‖domRoot a b - (seq a b c₀ c₁ (m + 1) : ℂ) / (seq a b c₀ c₁ m : ℂ)‖ =
      |domRootR a b - seq a b c₀ c₁ (m + 1) / seq a b c₀ c₁ m| := by
  rw [domRoot_of_nonneg hΔ, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

private lemma domRoot_sub_real_norm_sq {a b x : ℝ} (hΔ : a ^ 2 - 4 * b < 0) :
    ‖domRoot a b - (x : ℂ)‖ ^ 2 = (x - a / 2) ^ 2 + (4 * b - a ^ 2) / 4 := by
  set z := domRoot a b
  have hquad : z ^ 2 - (a : ℂ) * z + (b : ℂ) = 0 := by
    linear_combination z * domRoot_add_subRoot a b - domRoot_mul_subRoot a b
  have him : z.im ≠ 0 := by
    intro him0
    have h0 := congr_arg Complex.re hquad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, him0, mul_zero, Complex.zero_re] at h0
    nlinarith [sq_nonneg (2 * z.re - a)]
  have hre : z.re = a / 2 := by
    have h0 := congr_arg Complex.im hquad
    simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h0
    have h2 : 2 * z.re - a = 0 := (mul_eq_zero.mp (by linarith)).resolve_right him
    linarith
  have him_sq : z.im ^ 2 = (4 * b - a ^ 2) / 4 := by
    have h0 := congr_arg Complex.re hquad
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h0
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, hre]
  nlinarith

private lemma disc_nonneg_of_eventually_abs_half_antitone {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hmon : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      seq a b c₀ c₁ n ≠ 0 ∧ seq a b c₀ c₁ (n + 1) ≠ 0 ∧
      |seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1) - a / 2| ≤
        |seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n - a / 2|) :
    0 ≤ a ^ 2 - 4 * b := by
  by_contra! hΔ
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  obtain ⟨n₀, hn₀⟩ := hmon
  set r : ℕ → ℝ := fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n
  have hr_step (k : ℕ) : r (n₀ + k + 1) = a - b / r (n₀ + k) := by
    obtain ⟨h0, h1, _⟩ := hn₀ (n₀ + k) (Nat.le_add_right n₀ k)
    dsimp [r]; rw [seq_add_two_eq]; field_simp [h0, h1]
  set d : ℕ → ℝ := fun k ↦ |r (n₀ + k) - a / 2|
  have hd_anti : Antitone d :=
    antitone_nat_of_succ_le fun k ↦ (hn₀ (n₀ + k) (Nat.le_add_right n₀ k)).2.2
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
  set D := ⨅ k, d k
  have hd_lim : Filter.Tendsto d Filter.atTop (nhds D) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hsubseq_lim (φ : ℕ → ℕ) (hφ : StrictMono φ) (L : ℝ)
      (hL : Filter.Tendsto (fun k ↦ r (n₀ + φ k)) Filter.atTop (nhds L)) : L ^ 2 = b := by
    have hL_ne : L ≠ 0 := by
      intro hL0
      have hbound : ∀ k, |r (n₀ + φ k + 1)| ≤ |a / 2| + d 0 := fun k ↦ by
        have hdk : d (φ k + 1) ≤ d 0 := hd_anti (Nat.zero_le _)
        have htri : |r (n₀ + φ k + 1)| ≤ |r (n₀ + (φ k + 1)) - a / 2| + |a / 2| := by
          calc
            |r (n₀ + φ k + 1)| = |(r (n₀ + (φ k + 1)) - a / 2) + a / 2| := by ring_nf
            _ ≤ |r (n₀ + (φ k + 1)) - a / 2| + |a / 2| := abs_add_le _ _
        linarith
      have hpos : 0 < |a| + |a / 2| + d 0 + 1 := by positivity
      have hδ := Metric.tendsto_nhds.mp (hL0 ▸ hL)
        (|b| / (|a| + |a / 2| + d 0 + 1)) (by positivity)
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hδ
      have hlt : |r (n₀ + φ k)| < |b| / (|a| + |a / 2| + d 0 + 1) := by
        simpa [Real.dist_eq] using hk k le_rfl
      have hr_ne : r (n₀ + φ k) ≠ 0 := by
        obtain ⟨h0, h1, _⟩ := hn₀ (n₀ + φ k) (Nat.le_add_right n₀ _)
        exact div_ne_zero h1 h0
      have hb_le : |b| ≤ |r (n₀ + φ k)| * (|a| + |a / 2| + d 0 + 1) := by
        have hstep_sub : a - r (n₀ + φ k + 1) = b / r (n₀ + φ k) := by
          rw [hr_step (φ k)]; ring
        have hdiv : |r (n₀ + φ k)| * |b / r (n₀ + φ k)| = |b| := by
          rw [← abs_mul, mul_div_cancel₀ _ hr_ne]
        rw [← hdiv, ← hstep_sub]
        exact mul_le_mul_of_nonneg_left
          (by linarith [abs_sub a (r (n₀ + φ k + 1)), hbound k]) (abs_nonneg _)
      have hlt' := mul_lt_mul_of_pos_right hlt hpos
      rw [div_mul_cancel₀ _ hpos.ne'] at hlt'
      linarith
    have hL_succ : Filter.Tendsto (fun k ↦ r (n₀ + φ k + 1)) Filter.atTop (nhds (a - b / L)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div hL hL_ne)).congr fun k ↦ (hr_step (φ k)).symm
    have habs1 : |L - a / 2| = D :=
      tendsto_nhds_unique ((hL.sub_const (a / 2)).norm) (hd_lim.comp hφ.tendsto_atTop)
    have habs2 : |(a - b / L) - a / 2| = D :=
      tendsto_nhds_unique ((hL_succ.sub_const (a / 2)).norm)
        (hd_lim.comp (hφ.add_const 1).tendsto_atTop)
    have hsq_eq : (L - a / 2) ^ 2 = ((a - b / L) - a / 2) ^ 2 := by
      rw [← sq_abs (L - a / 2), ← sq_abs ((a - b / L) - a / 2), habs1, habs2]
    have hpoly : (L ^ 2 - b) * (L ^ 2 - a * L + b) = 0 := by
      have hdivL : (a - b / L) * L = a * L - b := by field_simp [hL_ne]
      have hcleared : (L - a / 2) ^ 2 * L ^ 2 = ((a - b / L) * L - (a / 2) * L) ^ 2 := by
        calc
          (L - a / 2) ^ 2 * L ^ 2 = ((a - b / L) - a / 2) ^ 2 * L ^ 2 := by rw [hsq_eq]
          _ = ((a - b / L) * L - (a / 2) * L) ^ 2 := by ring
      rw [hdivL] at hcleared
      linear_combination hcleared
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right
      (by nlinarith [sq_nonneg (2 * L - a)]))
  have hmem : ∀ k : ℕ, r (n₀ + k) ∈ Set.Icc (a / 2 - d 0) (a / 2 + d 0) := fun k ↦ by
    have hdk : |r (n₀ + k) - a / 2| ≤ d 0 := hd_anti (Nat.zero_le k)
    rw [abs_le] at hdk
    exact ⟨by linarith [hdk.1], by linarith [hdk.2]⟩
  obtain ⟨L, _, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq hmem
  change Filter.Tendsto (fun k ↦ r (n₀ + φ k)) Filter.atTop (nhds L) at hL
  have hL_sq : L ^ 2 = b := hsubseq_lim φ hφ L hL
  have hL_ne : L ≠ 0 := fun h0 ↦ hb (by rw [← hL_sq, h0]; norm_num)
  have hL'_sq : (a - b / L) ^ 2 = b :=
    hsubseq_lim (fun k ↦ φ k + 1) (hφ.add_const 1) _
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div hL hL_ne)).congr fun k ↦ by
        rw [show n₀ + (φ k + 1) = n₀ + φ k + 1 by omega]; exact (hr_step (φ k)).symm)
  have hb_div : b / L = L := by rw [← hL_sq]; field_simp [hL_ne]
  rw [hb_div] at hL'_sq
  have hL_eq : L = a / 2 := by
    have h2 : a - 2 * L = 0 :=
      (mul_eq_zero.mp (by linear_combination hL'_sq - hL_sq)).resolve_left ha
    linarith
  rw [hL_eq] at hL_sq; linarith

private lemma disc_nonneg_of_eventually_monotone_prop2 {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hmon : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      seq a b c₀ c₁ n ≠ 0 ∧ seq a b c₀ c₁ (n + 1) ≠ 0 ∧
      ‖domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ) / (seq a b c₀ c₁ n : ℂ)‖ ≥
        ‖domRoot a b - (seq a b c₀ c₁ (n + 2) : ℂ) / (seq a b c₀ c₁ (n + 1) : ℂ)‖) :
    0 ≤ a ^ 2 - 4 * b := by
  by_contra! hΔ
  obtain ⟨n₀, hn₀⟩ := hmon
  refine (not_le_of_gt hΔ)
    (disc_nonneg_of_eventually_abs_half_antitone (c₀ := c₀) (c₁ := c₁) hab ⟨n₀, fun n hn ↦ ?_⟩)
  obtain ⟨h0, h1, hge⟩ := hn₀ n hn
  refine ⟨h0, h1, ?_⟩
  set r : ℕ → ℝ := fun m ↦ seq a b c₀ c₁ (m + 1) / seq a b c₀ c₁ m
  have hcast (m : ℕ) : (seq a b c₀ c₁ (m + 1) : ℂ) / (seq a b c₀ c₁ m : ℂ) = (r m : ℂ) := by
    dsimp [r]; push_cast; rfl
  rw [hcast, hcast, ge_iff_le] at hge
  have hsq : ‖domRoot a b - (r (n + 1) : ℂ)‖ ^ 2 ≤ ‖domRoot a b - (r n : ℂ)‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  rw [domRoot_sub_real_norm_sq hΔ, domRoot_sub_real_norm_sq hΔ] at hsq
  exact sq_le_sq.mp (by linarith)

private lemma eventually_monotone_prop2_of_disc_nonneg {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hc : c₀ * c₁ ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      seq a b c₀ c₁ n ≠ 0 ∧ seq a b c₀ c₁ (n + 1) ≠ 0 ∧
      |domRootR a b - seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n| ≥
        |domRootR a b - seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1)| := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hc
  by_cases heig : c₁ = c₀ * subRootR a b
  · have hβ0 : subRootR a b ≠ 0 := subRootR_ne_zero_of_mul_ne_zero hab hΔ
    have hsub_root : subRootR a b = alphaPlus a b ∨ subRootR a b = alphaMinus a b := by
      rw [subRootR_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨0, fun n _ ↦ ?_⟩
    have hseq (m : ℕ) : seq a b c₀ c₁ m = c₀ * subRootR a b ^ m :=
      seq_eq_geom_of_eigenmode hΔ hsub_root heig m
    have hrat (m : ℕ) : seq a b c₀ c₁ (m + 1) / seq a b c₀ c₁ m = subRootR a b := by
      rw [hseq, hseq, pow_succ]
      have hden : c₀ * subRootR a b ^ m ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero m hβ0)
      field_simp [hden]
    refine ⟨by rw [hseq]; exact mul_ne_zero hc₀ (pow_ne_zero n hβ0),
      by rw [hseq]; exact mul_ne_zero hc₀ (pow_ne_zero (n + 1) hβ0), ?_⟩
    rw [hrat n, hrat (n + 1)]
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (eventually_seq_ne_zero hab hc hΔ)
    rcases hΔ.eq_or_lt with h0 | hΔ_pos
    · replace h0 := h0.symm
      set α := domRootR a b
      have hα0 : α ≠ 0 := domRootR_ne_zero_of_mul_ne_zero hab hΔ
      set d := c₁ - c₀ * α
      have hd0 : d ≠ 0 := by
        dsimp [d, α]
        rw [(domRootR_eq_subRootR_iff hab hΔ).mpr h0]
        exact sub_ne_zero.mpr heig
      have hd_sq_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|d * (2 * c₀ * α + d)| / (2 * d ^ 2))
      refine ⟨max (max N₁ 1) N₂, fun n hn ↦ ?_⟩
      have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn0 : seq a b c₀ c₁ n ≠ 0 := hN₁ n hn_N1
      have hn1 : seq a b c₀ c₁ (n + 1) ≠ 0 := hN₁ (n + 1) (by omega)
      have hn_1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_N2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      refine ⟨hn0, hn1, ?_⟩
      set u : ℕ → ℝ := fun m ↦ c₀ * α + d * (m : ℝ)
      have hpar (m : ℕ) (hm : 1 ≤ m) : seq a b c₀ c₁ m = α ^ (m - 1) * u m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [show 1 + k = k + 1 by omega, seq_eq_parabolic c₀ c₁ ha h0 (k + 1), Nat.add_sub_cancel]
        dsimp [u, d]; push_cast; rw [pow_succ]; ring
      have hu_ne (m : ℕ) (hm1 : 1 ≤ m) (hs : seq a b c₀ c₁ m ≠ 0) : u m ≠ 0 := fun hu0 ↦ by
        rw [hpar m hm1, hu0, mul_zero] at hs; exact hs rfl
      have herr (m : ℕ) (hm1 : 1 ≤ m) (hum : u m ≠ 0) :
          |α - seq a b c₀ c₁ (m + 1) / seq a b c₀ c₁ m| = |α * d| / |u m| := by
        rw [hpar m hm1, hpar (m + 1) (by omega), Nat.add_sub_cancel]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
        rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega]
        have hum' : u (k + 1) ≠ 0 := by rwa [add_comm] at hum
        have hpow : α ^ k ≠ 0 := pow_ne_zero k hα0
        have hu_succ : u (k + 1 + 1) = u (k + 1) + d := by dsimp [u]; push_cast; ring
        have hcalc : α - α ^ (k + 1) * u (k + 1 + 1) / (α ^ k * u (k + 1)) =
            -(α * d / u (k + 1)) := by
          rw [hu_succ, pow_succ]; field_simp [hpow, hum']; ring
        rw [hcalc, abs_neg, abs_div]
      rw [herr n hn_1 (hu_ne n hn_1 hn0), herr (n + 1) (by omega) (hu_ne (n + 1) (by omega) hn1),
        ge_iff_le]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr (hu_ne n hn_1 hn0)) ?_
      rw [← sq_le_sq]
      have hdiff_sq : u (n + 1) ^ 2 - u n ^ 2 = 2 * d ^ 2 * (n : ℝ) + d * (2 * c₀ * α + d) := by
        dsimp [u]; push_cast; ring
      have hmul_ge : |d * (2 * c₀ * α + d)| ≤ 2 * d ^ 2 * (n : ℝ) := by
        have h := (div_le_iff₀ (by positivity : 0 < 2 * d ^ 2)).mp
          (le_trans hN₂.le (Nat.cast_le.mpr hn_N2))
        linarith
      linarith [neg_le_abs (d * (2 * c₀ * α + d))]
    · have ht := tendsto_ratio_of_disc_nonneg hab hc hΔ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (sub_ne_zero.mpr heig) h] at ht
      have hα0 : domRootR a b ≠ 0 := domRootR_ne_zero_of_mul_ne_zero hab hΔ
      have hlt : |subRootR a b| < |domRootR a b| :=
        abs_subRootR_lt_abs_domRootR_of_disc_pos hab hΔ_pos
      have hq_lim : Filter.Tendsto
          (fun n ↦ |subRootR a b * (seq a b c₀ c₁ n / seq a b c₀ c₁ (n + 1))|)
          Filter.atTop (nhds (|subRootR a b| / |domRootR a b|)) := by
        have hmul_lim := ((ht.inv₀ hα0).const_mul (subRootR a b)).norm
        simpa only [Real.norm_eq_abs, abs_div, ← div_eq_mul_inv, inv_div] using hmul_lim
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (hq_lim.eventually (Iio_mem_nhds ((div_lt_one (abs_pos.mpr hα0)).mpr hlt)))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn0 : seq a b c₀ c₁ n ≠ 0 := hN₁ n (le_trans (le_max_left _ _) hn)
      have hn1 : seq a b c₀ c₁ (n + 1) ≠ 0 := hN₁ (n + 1) (by omega)
      refine ⟨hn0, hn1, ?_⟩
      rw [abs_domRoot_sub_ratio_succ hab hΔ hn0 hn1, ge_iff_le]
      exact mul_le_of_le_one_left (abs_nonneg _) (hN₂ n (le_trans (le_max_right _ _) hn)).le

/-- Real-root version of Theorem 1.2 when `0 ≤ a ^ 2 - 4 * b`. -/
theorem eventually_monotone_prop2_real_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hc : c₀ * c₁ ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      seq a b c₀ c₁ n ≠ 0 ∧ seq a b c₀ c₁ (n + 1) ≠ 0 ∧
      |domRootR a b - seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n| ≥
        |domRootR a b - seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1)| :=
  eventually_monotone_prop2_of_disc_nonneg hab hc hΔ

/-- Theorem 1.2 (`thm:monot2-2`): monotone property 2 holds eventually if and only if
`0 ≤ a ^ 2 - 4 * b`. -/
theorem eventually_monotone_prop2_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      seq a b c₀ c₁ n ≠ 0 ∧ seq a b c₀ c₁ (n + 1) ≠ 0 ∧
      ‖domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ) / (seq a b c₀ c₁ n : ℂ)‖ ≥
        ‖domRoot a b - (seq a b c₀ c₁ (n + 2) : ℂ) / (seq a b c₀ c₁ (n + 1) : ℂ)‖) ↔
      0 ≤ a ^ 2 - 4 * b := by
  refine ⟨disc_nonneg_of_eventually_monotone_prop2 hab, fun hΔ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_monotone_prop2_of_disc_nonneg hab hc hΔ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨h0, h1, hge⟩ := hn₀ n hn
  rw [norm_domRoot_sub_ratio_eq_abs hΔ n, norm_domRoot_sub_ratio_eq_abs hΔ (n + 1)]
  exact ⟨h0, h1, hge⟩

/-! ### Theorem 1.5: Global monotone property 2 with `a_{-1} = 0` -/

/-- Binet formula when `a_{-1} = 0` (`c₁ = a * c₀`) and `0 < a ^ 2 - 4 * b`. -/
theorem seq_init_neg_one_zero_binet {a b c₀ : ℝ} (hΔ : 0 < a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ (a * c₀) n =
      c₀ * (domRootR a b ^ (n + 1) - subRootR a b ^ (n + 1)) / (domRootR a b - subRootR a b) := by
  set α := domRootR a b
  set β := subRootR a b
  have ha_eq : a = α + β := (domRootR_add_subRootR a b).symm
  rw [seq_eq_binet_dom_sub c₀ (a * c₀) hΔ n]
  change ((a * c₀ - c₀ * β) * α ^ n - (a * c₀ - c₀ * α) * β ^ n) / (α - β) = _
  rw [ha_eq, pow_succ α n, pow_succ β n]
  ring

/-- Parabolic closed-form formula when `a_{-1} = 0` (`c₁ = a * c₀`), `a ≠ 0`, and
`a ^ 2 - 4 * b = 0`. -/
theorem seq_init_neg_one_zero_parabolic {a b c₀ : ℝ} (ha : a ≠ 0) (hΔ : a ^ 2 - 4 * b = 0)
    (n : ℕ) :
    seq a b c₀ (a * c₀) n = c₀ * (n + 1 : ℝ) * domRootR a b ^ n := by
  rw [seq_eq_parabolic c₀ (a * c₀) ha hΔ n]
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ, domRootR_eq_half_of_disc_nonpos hΔ.le]
    push_cast; ring

/-- Every term `seq a b c₀ (a * c₀) n` is nonzero when `a * b ≠ 0`, `c₀ ≠ 0`, and
`0 ≤ a ^ 2 - 4 * b`. -/
theorem seq_init_neg_one_zero_ne_zero {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ (a * c₀) n ≠ 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  rcases hΔ.eq_or_lt with h0 | hΔ_pos
  · rw [seq_init_neg_one_zero_parabolic ha h0.symm n]
    exact mul_ne_zero (mul_ne_zero hc₀ (by positivity))
      (pow_ne_zero n (domRootR_ne_zero_of_mul_ne_zero hab hΔ))
  · rw [seq_init_neg_one_zero_binet hΔ_pos n]
    have hlt : |subRootR a b| < |domRootR a b| :=
      abs_subRootR_lt_abs_domRootR_of_disc_pos hab hΔ_pos
    have hdiff_roots : domRootR a b - subRootR a b ≠ 0 :=
      fun hd ↦ lt_irrefl _ (sub_eq_zero.mp hd ▸ hlt)
    have hnum_ne : domRootR a b ^ (n + 1) - subRootR a b ^ (n + 1) ≠ 0 := fun h0_num ↦ by
      have habs_eq : |domRootR a b| ^ (n + 1) = |subRootR a b| ^ (n + 1) := by
        simpa only [abs_pow] using congr_arg abs (sub_eq_zero.mp h0_num)
      have hpow_lt : |subRootR a b| ^ (n + 1) < |domRootR a b| ^ (n + 1) :=
        pow_lt_pow_left₀ hlt (abs_nonneg _) (Nat.add_one_ne_zero n)
      linarith
    exact div_ne_zero (mul_ne_zero hc₀ hnum_ne) hdiff_roots

/-- Key algebraic identity in Case `(ii-3)` (`α > 0`, `β < 0`, `|α| > |β|`) of Theorem 1.5. -/
theorem monot2_case_ii3_identity {α β : ℝ} (hα : 0 < α) (hβ : β < 0) (habs : |β| < |α|) (n : ℕ) :
    |α ^ (n + 2) - β ^ (n + 2)| - |β * (α ^ (n + 1) - β ^ (n + 1))| =
      α ^ (n + 1) * (α + 2 * β) - β * (α ^ (n + 1) + 2 * β ^ (n + 1)) := by
  have habs_α : |α| = α := abs_of_pos hα
  have habs_β : |β| = -β := abs_of_neg hβ
  have hpow_lt (m : ℕ) : |β ^ (m + 1)| < α ^ (m + 1) := by
    rw [abs_pow, habs_β]; exact pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.add_one_ne_zero m)
  have hpos1 : 0 < α ^ (n + 2) - β ^ (n + 2) := by
    have h1 := le_abs_self (β ^ (n + 2))
    have h2 : |β ^ (n + 2)| < α ^ (n + 2) := hpow_lt (n + 1)
    linarith
  have hpos2 : 0 < α ^ (n + 1) - β ^ (n + 1) := by
    have h1 := le_abs_self (β ^ (n + 1))
    have h2 : |β ^ (n + 1)| < α ^ (n + 1) := hpow_lt n
    linarith
  rw [abs_of_pos hpos1, abs_mul, habs_β, abs_of_pos hpos2, pow_succ α (n + 1),
    pow_succ β (n + 1)]
  ring

private lemma monot2_case_ii1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlt : β < α) (n : ℕ) :
    |β * (α ^ (n + 1) - β ^ (n + 1))| ≤ |α ^ (n + 2) - β ^ (n + 2)| := by
  have hpos1 : 0 < α ^ (n + 1) - β ^ (n + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt hβ.le (Nat.succ_ne_zero n))
  have hpos2 : 0 < α ^ (n + 2) - β ^ (n + 2) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt hβ.le (Nat.succ_ne_zero (n + 1)))
  rw [abs_mul, abs_of_pos hβ, abs_of_pos hpos1, abs_of_pos hpos2]
  have hid : (α ^ (n + 2) - β ^ (n + 2)) - β * (α ^ (n + 1) - β ^ (n + 1)) =
      α ^ (n + 1) * (α - β) := by rw [pow_succ α (n + 1), pow_succ β (n + 1)]; ring
  linarith [mul_nonneg (pow_nonneg hα.le (n + 1)) (sub_nonneg.mpr hlt.le)]

private lemma monot2_case_ii3 {α β : ℝ} (hα : 0 < α) (hβ : β < 0) (habs : |β| < |α|)
    (hsum : |β| ≤ |α + β|) (n : ℕ) :
    |β * (α ^ (n + 1) - β ^ (n + 1))| ≤ |α ^ (n + 2) - β ^ (n + 2)| := by
  have hα2β : 0 ≤ α + 2 * β := by
    rw [abs_of_neg hβ, abs_of_pos (by linarith [abs_of_pos hα, abs_of_neg hβ])] at hsum; linarith
  have hterm : 0 ≤ α ^ (n + 1) + 2 * β ^ (n + 1) := by
    have hpow1 : (2 * (-β)) ^ (n + 1) ≤ α ^ (n + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
    have hpow2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
      linarith
    have hpow3 := mul_le_mul_of_nonneg_right hpow2 (pow_nonneg (by linarith : 0 ≤ -β) (n + 1))
    have hneg_pow : -((-β) ^ (n + 1)) ≤ β ^ (n + 1) := by
      have h1 := neg_abs_le (β ^ (n + 1)); rw [abs_pow, abs_of_neg hβ] at h1; linarith
    rw [mul_pow] at hpow1; linarith
  have h1 := mul_nonneg (pow_nonneg hα.le (n + 1)) hα2β
  have h2 := mul_nonneg (by linarith : 0 ≤ -β) hterm
  linarith [monot2_case_ii3_identity hα hβ habs n]

/-- Theorem 1.5 (`thm:monot2`): when `a * b ≠ 0` and `c₀ ≠ 0` with `c₁ = a * c₀` (`a_{-1} = 0`),
monotone property 2 holds for all `n : ℕ` if and only if `0 ≤ a ^ 2 - 4 * b` and
`|subRootR a b| ≤ |a|`. -/
theorem monotone_prop2_iff {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0) :
    (∀ n : ℕ, seq a b c₀ (a * c₀) n ≠ 0 ∧ seq a b c₀ (a * c₀) (n + 1) ≠ 0 ∧
      ‖domRoot a b - (seq a b c₀ (a * c₀) (n + 1) : ℂ) / (seq a b c₀ (a * c₀) n : ℂ)‖ ≥
        ‖domRoot a b - (seq a b c₀ (a * c₀) (n + 2) : ℂ) / (seq a b c₀ (a * c₀) (n + 1) : ℂ)‖) ↔
      0 ≤ a ^ 2 - 4 * b ∧ |subRootR a b| ≤ |a| := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  constructor
  · intro h
    have hΔ : 0 ≤ a ^ 2 - 4 * b :=
      (eventually_monotone_prop2_iff hab (mul_ne_zero hc₀ (mul_ne_zero ha hc₀))).mp
        ⟨0, fun n _ ↦ h n⟩
    refine ⟨hΔ, ?_⟩
    obtain ⟨hn0, hn1, hge0⟩ := h 0
    rw [norm_domRoot_sub_ratio_eq_abs hΔ 0, norm_domRoot_sub_ratio_eq_abs hΔ 1,
      abs_domRoot_sub_ratio_succ hab hΔ hn0 hn1, ge_iff_le] at hge0
    have hpos_err : 0 < |domRootR a b - seq a b c₀ (a * c₀) 1 / seq a b c₀ (a * c₀) 0| := by
      rw [seq_one, seq_zero, mul_div_cancel_right₀ a hc₀,
        show domRootR a b - a = -subRootR a b by linarith [domRootR_add_subRootR a b],
        abs_neg, abs_pos]
      exact subRootR_ne_zero_of_mul_ne_zero hab hΔ
    have hle1 : |subRootR a b * (seq a b c₀ (a * c₀) 0 / seq a b c₀ (a * c₀) 1)| ≤ 1 :=
      le_of_mul_le_mul_right (by simpa only [one_mul] using hge0) hpos_err
    rw [seq_zero, seq_one, abs_mul, abs_div, abs_mul] at hle1
    have hsimp : |subRootR a b| * (|c₀| / (|a| * |c₀|)) = |subRootR a b| / |a| := by
      have hc₀_abs : |c₀| ≠ 0 := abs_ne_zero.mpr hc₀; field_simp [hc₀_abs]
    rw [hsimp] at hle1
    exact (div_le_one (abs_pos.mpr ha)).mp hle1
  · rintro ⟨hΔ, hβa⟩ n
    have hn0 := seq_init_neg_one_zero_ne_zero hab hc₀ hΔ n
    have hn1 := seq_init_neg_one_zero_ne_zero hab hc₀ hΔ (n + 1)
    refine ⟨hn0, hn1, ?_⟩
    rw [norm_domRoot_sub_ratio_eq_abs hΔ n, norm_domRoot_sub_ratio_eq_abs hΔ (n + 1)]
    rcases hΔ.eq_or_lt with h0 | hΔ_pos
    · replace h0 := h0.symm
      set α := domRootR a b
      have hα0 : α ≠ 0 := domRootR_ne_zero_of_mul_ne_zero hab hΔ
      have herr (m : ℕ) :
          |α - seq a b c₀ (a * c₀) (m + 1) / seq a b c₀ (a * c₀) m| = |α| / ((m : ℝ) + 1) := by
        rw [seq_init_neg_one_zero_parabolic ha h0 m, seq_init_neg_one_zero_parabolic ha h0 (m + 1)]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hpow : α ^ m ≠ 0 := pow_ne_zero m hα0
        have hcalc :
            α - c₀ * (((m + 1 : ℕ) : ℝ) + 1) * α ^ (m + 1) / (c₀ * ((m : ℝ) + 1) * α ^ m) =
              -(α / ((m : ℝ) + 1)) := by
          push_cast; rw [pow_succ]; field_simp [hc₀, hm1, hpow]; ring
        rw [hcalc, abs_neg, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) + 1)]
      rw [herr n, herr (n + 1), ge_iff_le]; push_cast; gcongr; linarith
    · rw [abs_domRoot_sub_ratio_succ hab hΔ hn0 hn1, ge_iff_le]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      set α := domRootR a b
      set β := subRootR a b
      have hα0 : α ≠ 0 := domRootR_ne_zero_of_mul_ne_zero hab hΔ
      have hβ0 : β ≠ 0 := subRootR_ne_zero_of_mul_ne_zero hab hΔ
      have hlt : |β| < |α| := abs_subRootR_lt_abs_domRootR_of_disc_pos hab hΔ_pos
      have hsum : |β| ≤ |α + β| := by rwa [domRootR_add_subRootR]
      rw [seq_init_neg_one_zero_binet hΔ_pos n, seq_init_neg_one_zero_binet hΔ_pos (n + 1)]
      have hdiff_ne : α - β ≠ 0 := fun hd ↦ lt_irrefl _ (sub_eq_zero.mp hd ▸ hlt)
      have hden_ne : α ^ (n + 2) - β ^ (n + 2) ≠ 0 := fun hd ↦ by
        have : |β| ^ (n + 2) = |α| ^ (n + 2) := by
          simpa only [abs_pow] using congr_arg abs (sub_eq_zero.mp hd).symm
        have hpow_lt : |β| ^ (n + 2) < |α| ^ (n + 2) :=
          pow_lt_pow_left₀ hlt (abs_nonneg _) (Nat.add_one_ne_zero (n + 1))
        linarith
      have hquot :
          β * ((c₀ * (α ^ (n + 1) - β ^ (n + 1)) / (α - β)) /
            (c₀ * (α ^ (n + 2) - β ^ (n + 2)) / (α - β))) =
          (β * (α ^ (n + 1) - β ^ (n + 1))) / (α ^ (n + 2) - β ^ (n + 2)) := by
        field_simp [hc₀, hdiff_ne, hden_ne]
      rw [hquot, abs_div]
      refine (div_le_one (abs_pos.mpr hden_ne)).mpr ?_
      have hneg_pow_sub (m : ℕ) : |(-α) ^ m - (-β) ^ m| = |α ^ m - β ^ m| := by
        have hfac : (-α) ^ m - (-β) ^ m = (-1) ^ m * (α ^ m - β ^ m) := by
          rw [neg_pow, neg_pow]; ring
        rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hneg_lhs : |(-β) * ((-α) ^ (n + 1) - (-β) ^ (n + 1))| =
          |β * (α ^ (n + 1) - β ^ (n + 1))| := by
        rw [abs_mul, abs_mul, abs_neg, hneg_pow_sub (n + 1)]
      rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos <;>
        rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
      · have h1 := monot2_case_ii1 (neg_pos.mpr hα_neg) (neg_pos.mpr hβ_neg)
          (by rw [abs_of_neg hβ_neg, abs_of_neg hα_neg] at hlt; linarith) n
        rw [hneg_lhs, hneg_pow_sub (n + 2)] at h1; exact h1
      · have h1 := monot2_case_ii3 (neg_pos.mpr hα_neg) (neg_lt_zero.mpr hβ_pos)
          (by rw [abs_neg, abs_neg]; exact hlt)
          (by rw [abs_neg, show -α + -β = -(α + β) by ring, abs_neg]; exact hsum) n
        rw [hneg_lhs, hneg_pow_sub (n + 2)] at h1; exact h1
      · exact monot2_case_ii3 hα_pos hβ_neg hlt hsum n
      · exact monot2_case_ii1 hα_pos hβ_pos
          (by rw [abs_of_pos hβ_pos, abs_of_pos hα_pos] at hlt; exact hlt) n

/-! ### Remarks 3.2 and 3.4: General initial values and Riccati recurrence -/

/-- Remark 3.2 counterexample: `c₀ = 1`, `c₁ = 3`, `α = 21 / 10`, `β = -2` (`a = 1 / 10`,
`b = -21 / 5`) satisfy `0 ≤ a ^ 2 - 4 * b` and `|β * c₀ / c₁| = 2 / 3 ≤ 1`, yet
`|β * a₁ / a₂| = 4 / 3 > 1` so monotone property 2 fails at `n = 1`. -/
theorem rmk_monot2_general_init_counterexample :
    let a : ℝ := 1 / 10
    let b : ℝ := -21 / 5
    let c₀ : ℝ := 1
    let c₁ : ℝ := 3
    0 ≤ a ^ 2 - 4 * b ∧
      domRootR a b = 21 / 10 ∧
      subRootR a b = -2 ∧
      |subRootR a b * c₀ / c₁| ≤ 1 ∧
      1 < |subRootR a b * seq a b c₀ c₁ 1 / seq a b c₀ c₁ 2| ∧
      |domRootR a b - seq a b c₀ c₁ 2 / seq a b c₀ c₁ 1| <
        |domRootR a b - seq a b c₀ c₁ 3 / seq a b c₀ c₁ 2| := by
  dsimp only
  have hsqrt : Real.sqrt ((1 / 10 : ℝ) ^ 2 - 4 * (-21 / 5)) = 41 / 10 := by
    rw [show (1 / 10 : ℝ) ^ 2 - 4 * (-21 / 5) = (41 / 10) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hdom : domRootR (1 / 10) (-21 / 5) = 21 / 10 := by
    rw [domRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]; norm_num
  have hsub : subRootR (1 / 10) (-21 / 5) = -2 := by
    rw [subRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]; norm_num
  have ha2 : seq (1 / 10) (-21 / 5) 1 3 2 = 9 / 2 := by
    rw [seq_add_two_eq, seq_one, seq_zero]; norm_num
  have ha3 : seq (1 / 10) (-21 / 5) 1 3 3 = 261 / 20 := by
    rw [seq_add_two_eq, ha2, seq_one]; norm_num
  rw [hdom, hsub, ha3, ha2, seq_one]; norm_num

/-- Consecutive-term ratio `b_n := a_{n+1} / a_n` solving the difference Riccati equation
`b_{n+1} = (a * b_n - b) / b_n`. -/
noncomputable def riccatiRatio (a b c₀ c₁ : ℝ) (n : ℕ) : ℝ :=
  seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n

/-- Definitional unfolding of `riccatiRatio`. -/
theorem riccatiRatio_def (a b c₀ c₁ : ℝ) (n : ℕ) :
    riccatiRatio a b c₀ c₁ n = seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n := by
  rw [riccatiRatio]

/-- Applied evaluation of `riccatiRatio`. -/
@[simp] theorem riccatiRatio_apply (a b c₀ c₁ : ℝ) (n : ℕ) :
    riccatiRatio a b c₀ c₁ n = seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n :=
  riccatiRatio_def a b c₀ c₁ n

/-- Initial value `riccatiRatio a b c₀ (a * c₀) 0 = a` when `c₀ ≠ 0`. -/
theorem riccatiRatio_zero_of_init {a b c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    riccatiRatio a b c₀ (a * c₀) 0 = a := by
  rw [riccatiRatio_apply, seq_one, seq_zero, mul_div_cancel_right₀ a hc₀]

/-- Remark 3.4: `riccatiRatio` satisfies the autonomous first-order difference Riccati
recurrence `b_{n+1} = (a * b_n - b) / b_n`. -/
theorem riccati_step_eq {a b c₀ c₁ : ℝ} {n : ℕ}
    (hn0 : seq a b c₀ c₁ n ≠ 0) (hn1 : seq a b c₀ c₁ (n + 1) ≠ 0) :
    riccatiRatio a b c₀ c₁ (n + 1) =
      (a * riccatiRatio a b c₀ c₁ n - b) / riccatiRatio a b c₀ c₁ n := by
  rw [riccatiRatio_apply, riccatiRatio_apply, seq_add_two_eq]
  field_simp [hn0, hn1]

/-- Remark 3.4: monotonic approach of the Riccati orbit with `b₀ = a` to the fixed point
`domRootR a b`. -/
theorem riccati_monotone_iff {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0) :
    (∀ n : ℕ, seq a b c₀ (a * c₀) n ≠ 0 ∧
      |domRootR a b - riccatiRatio a b c₀ (a * c₀) (n + 1)| ≤
        |domRootR a b - riccatiRatio a b c₀ (a * c₀) n|) ↔
      0 ≤ a ^ 2 - 4 * b ∧ |subRootR a b| ≤ |a| := by
  have h1 := monotone_prop2_iff hab hc₀
  constructor
  · intro h
    have hΔ : 0 ≤ a ^ 2 - 4 * b := by
      by_contra! hΔ_neg
      refine (not_le_of_gt hΔ_neg)
        (disc_nonneg_of_eventually_abs_half_antitone (c₀ := c₀) (c₁ := a * c₀) hab
          ⟨0, fun m _ ↦ ?_⟩)
      have hle := (h m).2
      rw [domRootR_eq_half_of_disc_nonpos hΔ_neg.le, riccatiRatio_apply, riccatiRatio_apply,
        abs_sub_comm (a / 2), abs_sub_comm (a / 2)] at hle
      exact ⟨(h m).1, (h (m + 1)).1, hle⟩
    refine h1.mp fun n ↦ ⟨(h n).1, (h (n + 1)).1, ?_⟩
    rw [norm_domRoot_sub_ratio_eq_abs hΔ n, norm_domRoot_sub_ratio_eq_abs hΔ (n + 1), ge_iff_le]
    exact (h n).2
  · rintro ⟨hΔ, hβa⟩ n
    obtain ⟨hn0, _, hge⟩ := h1.mpr ⟨hΔ, hβa⟩ n
    rw [norm_domRoot_sub_ratio_eq_abs hΔ n, norm_domRoot_sub_ratio_eq_abs hΔ (n + 1)] at hge
    exact ⟨hn0, hge⟩

/-- Under the condition of Remark 3.4, `riccatiRatio a b c₀ (a * c₀)` converges monotonically to
`domRootR a b`. -/
theorem riccati_tendsto_domRootR_of_monotone {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    Filter.Tendsto (riccatiRatio a b c₀ (a * c₀)) Filter.atTop (nhds (domRootR a b)) := by
  have ht := tendsto_ratio_of_disc_nonneg hab
    (mul_ne_zero hc₀ (mul_ne_zero (left_ne_zero_of_mul hab) hc₀)) hΔ
  have hne : a * c₀ - c₀ * subRootR a b ≠ 0 := by
    have heq : a * c₀ - c₀ * subRootR a b = c₀ * domRootR a b := by
      linear_combination c₀ * (domRootR_add_subRootR a b).symm
    rw [heq]
    exact mul_ne_zero hc₀ (domRootR_ne_zero_of_mul_ne_zero hab hΔ)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h] at ht
  exact ht

/-! ### Theorem 1.6: Monotone property 3 and erratum counterexample -/

/-- Exact complex algebraic identity `a_n * α - a_{n+1} = β^n * (c₀ * α - c₁)`. -/
theorem seq_mul_domRoot_sub_eq (a b c₀ c₁ : ℝ) (n : ℕ) :
    (seq a b c₀ c₁ n : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ) =
      subRoot a b ^ n * ((c₀ : ℂ) * domRoot a b - (c₁ : ℂ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsum : domRoot a b + subRoot a b = (a : ℂ) := domRoot_add_subRoot a b
    have hmul : domRoot a b * subRoot a b = (b : ℂ) := domRoot_mul_subRoot a b
    rw [seq_add_two_eq, pow_succ]
    push_cast
    rw [← hsum, ← hmul]
    have hstep :
        (seq a b c₀ c₁ (k + 1) : ℂ) * domRoot a b -
          ((domRoot a b + subRoot a b) * (seq a b c₀ c₁ (k + 1) : ℂ) -
            domRoot a b * subRoot a b * (seq a b c₀ c₁ k : ℂ)) =
        subRoot a b * ((seq a b c₀ c₁ k : ℂ) * domRoot a b -
          (seq a b c₀ c₁ (k + 1) : ℂ)) := by
      rw [add_comm k 1]; ring
    rw [hstep, ih]
    ring

/-- Fundamental norm formula `‖a_n * α - a_{n+1}‖ = ‖c₁ - c₀ * α‖ * ‖β‖ ^ n` valid for all
`a, b, c₀, c₁ ∈ ℝ` and all `n : ℕ`. -/
theorem norm_seq_mul_domRoot_sub_eq (a b c₀ c₁ : ℝ) (n : ℕ) :
    ‖(seq a b c₀ c₁ n : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ)‖ =
      ‖(c₁ : ℂ) - (c₀ : ℂ) * domRoot a b‖ * ‖subRoot a b‖ ^ n := by
  rw [seq_mul_domRoot_sub_eq, norm_mul, norm_pow, norm_sub_rev, mul_comm]

/-- Sharp repaired Theorem 1.6 (`thm:monot3`): when `a * b ≠ 0` and `(c₀, c₁) ≠ (0, 0)`,
monotone property 3 holds for all `n : ℕ` if and only if either `c₁ = c₀ * domRoot a b`
(the eigenmode case where `‖a_n * α - a_{n+1}‖ = 0`) or `‖subRoot a b‖ ≤ 1`. -/
theorem monotone_prop3_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (∀ n : ℕ,
      ‖(seq a b c₀ c₁ n : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ)‖ ≥
        ‖(seq a b c₀ c₁ (n + 1) : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 2) : ℂ)‖) ↔
      (c₁ : ℂ) = (c₀ : ℂ) * domRoot a b ∨ ‖subRoot a b‖ ≤ 1 := by
  let _ := hc
  let _ := hab
  constructor
  · intro h
    by_cases heig : (c₁ : ℂ) = (c₀ : ℂ) * domRoot a b
    · exact Or.inl heig
    · refine Or.inr ?_
      have h0 := h 0
      rw [norm_seq_mul_domRoot_sub_eq, norm_seq_mul_domRoot_sub_eq, pow_zero, pow_one,
        ge_iff_le] at h0
      exact le_of_mul_le_mul_left h0 (norm_pos_iff.mpr (sub_ne_zero.mpr heig))
  · rintro (heig | hβ1) n
    · rw [norm_seq_mul_domRoot_sub_eq, norm_seq_mul_domRoot_sub_eq, heig, sub_self, norm_zero,
        zero_mul, zero_mul]
    · rw [norm_seq_mul_domRoot_sub_eq, norm_seq_mul_domRoot_sub_eq, ge_iff_le, pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) hβ1

/-- Real-root version of Theorem 1.6 when `0 ≤ a ^ 2 - 4 * b`. -/
theorem monotone_prop3_real_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    (∀ n : ℕ,
      |seq a b c₀ c₁ n * domRootR a b - seq a b c₀ c₁ (n + 1)| ≥
        |seq a b c₀ c₁ (n + 1) * domRootR a b - seq a b c₀ c₁ (n + 2)|) ↔
      c₁ = c₀ * domRootR a b ∨ |subRootR a b| ≤ 1 := by
  have hnorm (m : ℕ) :
      ‖(seq a b c₀ c₁ m : ℂ) * domRoot a b - (seq a b c₀ c₁ (m + 1) : ℂ)‖ =
        |seq a b c₀ c₁ m * domRootR a b - seq a b c₀ c₁ (m + 1)| := by
    rw [domRoot_of_nonneg hΔ, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have h1 := monotone_prop3_iff (c₀ := c₀) (c₁ := c₁) hab hc
  simp_rw [hnorm] at h1
  rw [domRoot_of_nonneg hΔ, subRoot_of_nonneg hΔ, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  exact h1

/-- Universal-initial-values version of Theorem 1.6: monotone property 3 holds for all initial
values `(c₀, c₁)` if and only if `‖subRoot a b‖ ≤ 1`. -/
theorem monotone_prop3_forall_init_iff {a b : ℝ} (hab : a * b ≠ 0) :
    (∀ c₀ c₁ : ℝ, ∀ n : ℕ,
      ‖(seq a b c₀ c₁ n : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 1) : ℂ)‖ ≥
        ‖(seq a b c₀ c₁ (n + 1) : ℂ) * domRoot a b - (seq a b c₀ c₁ (n + 2) : ℂ)‖) ↔
      ‖subRoot a b‖ ≤ 1 := by
  constructor
  · intro h
    rcases (monotone_prop3_iff (c₀ := 0) (c₁ := 1) hab (Or.inr one_ne_zero)).mp (h 0 1) with
      heig | hle
    · exfalso; simp at heig
    · exact hle
  · intro hle c₀ c₁ n
    rw [norm_seq_mul_domRoot_sub_eq, norm_seq_mul_domRoot_sub_eq, ge_iff_le, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) hle

/-- Compiled-source erratum counterexample for Theorem 1.6: for `(a, b, c₀, c₁) = (5, 6, 1, 3)`,
`‖subRoot 5 6‖ = 2 > 1`, yet `seq 5 6 1 3 n = 3 ^ n` is an eigenmode of `domRoot 5 6 = 3`, so
`‖a_n * domRoot 5 6 - a_{n+1}‖ = 0` for all `n : ℕ`. -/
theorem errata_thm1_6_counterexample :
    (5 : ℝ) * 6 ≠ 0 ∧
      (1 : ℝ) * 3 ≠ 0 ∧
      domRoot 5 6 = 3 ∧
      subRoot 5 6 = 2 ∧
      1 < ‖subRoot 5 6‖ ∧
      (∀ n : ℕ, seq 5 6 1 3 n = 3 ^ n) ∧
      (∀ n : ℕ, ‖(seq 5 6 1 3 n : ℂ) * domRoot 5 6 - (seq 5 6 1 3 (n + 1) : ℂ)‖ = 0) := by
  have hΔ : (0 : ℝ) ≤ 5 ^ 2 - 4 * 6 := by norm_num
  have hsqrt : Real.sqrt ((5 : ℝ) ^ 2 - 4 * 6) = 1 := by
    rw [show (5 : ℝ) ^ 2 - 4 * 6 = 1 by norm_num, Real.sqrt_one]
  have hdom : domRoot 5 6 = 3 := by
    rw [domRoot_of_nonneg hΔ, domRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]; norm_num
  have hsub : subRoot 5 6 = 2 := by
    rw [subRoot_of_nonneg hΔ, subRootR_def, alphaPlus_def, alphaMinus_def, hsqrt]; norm_num
  have hseq : ∀ n : ℕ, seq 5 6 1 3 n = 3 ^ n := fun n ↦ by
    simpa using seq_eq_geom_of_eigenmode (a := 5) (b := 6) (c₀ := 1) (c₁ := 3) (ρ := 3) hΔ
      (Or.inl (by rw [alphaPlus_def, hsqrt]; norm_num)) (by norm_num) n
  refine ⟨by norm_num, by norm_num, hdom, hsub, by rw [hsub]; norm_num, hseq, fun n ↦ ?_⟩
  rw [hseq n, hseq (n + 1), hdom, pow_succ]
  push_cast; ring_nf; simp

/-! ### Remark 3.5: Pisot number characterization and erratum counterexamples -/

/-- A real number `α` is a *Pisot number* if `1 < α`, `α` is an algebraic integer
(`IsIntegral ℤ α`), and every other complex root `z ≠ α` of `minpoly ℚ α` satisfies `‖z‖ < 1`. -/
def IsPisotNumber (α : ℝ) : Prop :=
  1 < α ∧ IsIntegral ℤ α ∧
    ∀ z : ℂ, z ≠ (α : ℂ) → Polynomial.aeval z (minpoly ℚ α) = 0 → ‖z‖ < 1

/-- Definitional unfolding of `IsPisotNumber`. -/
theorem isPisotNumber_def (α : ℝ) :
    IsPisotNumber α ↔
      1 < α ∧ IsIntegral ℤ α ∧
        ∀ z : ℂ, z ≠ (α : ℂ) → Polynomial.aeval z (minpoly ℚ α) = 0 → ‖z‖ < 1 := by
  rw [IsPisotNumber]

/-- Equivalence between `IsPisotNumber` and `TauCeti.IsPisot`. -/
theorem isPisotNumber_iff_tauCeti_isPisot {α : ℝ} :
    IsPisotNumber α ↔ TauCeti.IsPisot α := by
  rw [isPisotNumber_def, TauCeti.isPisot_iff_minpoly_rat]
  refine ⟨fun ⟨h1, hint, h⟩ ↦ ⟨hint, h1, fun z hz hne ↦ h z hne (Polynomial.mem_aroots.mp hz).2⟩,
    fun ⟨hint, h1, h⟩ ↦ ⟨h1, hint, fun z hne haev ↦ ?_⟩⟩
  exact h z (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint.tower_top, haev⟩) hne

private lemma irreducible_of_monic_natDegree_two {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.natDegree = 2) (hnoroot : ∀ x : ℤ, P.eval x ≠ 0) : Irreducible P := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hdeg_sum : f.natDegree + g.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  have hlead : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hfg, hmon.leadingCoeff]
  rcases Nat.eq_zero_or_pos f.natDegree with hf_deg | hf_pos
  · left
    have hlc : f.leadingCoeff = f.coeff 0 := by rw [← hf_deg, Polynomial.coeff_natDegree]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg, Polynomial.isUnit_C]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨h0, _⟩ | ⟨h0, _⟩
    · rw [h0]; exact isUnit_one
    · rw [h0]; exact isUnit_one.neg
  · rcases Nat.eq_zero_or_pos g.natDegree with hg_deg | hg_pos
    · right
      have hlc : g.leadingCoeff = g.coeff 0 := by rw [← hg_deg, Polynomial.coeff_natDegree]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, Polynomial.isUnit_C]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨_, h0⟩ | ⟨_, h0⟩
      · rw [h0]; exact isUnit_one
      · rw [h0]; exact isUnit_one.neg
    · exfalso
      have hf1 : f.natDegree = 1 := by omega
      have hlc : f.leadingCoeff = f.coeff 1 := by rw [← hf1, Polynomial.coeff_natDegree]
      have feq := Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hlc ▸ hlead) with ⟨hc1, _⟩ | ⟨hc1, _⟩
      · have hroot : f.eval (-f.coeff 0) = 0 := by conv_lhs => rw [feq]; simp [hc1]
        exact hnoroot (-f.coeff 0) (by rw [hfg, Polynomial.eval_mul, hroot, zero_mul])
      · have hroot : f.eval (f.coeff 0) = 0 := by conv_lhs => rw [feq]; simp [hc1]
        exact hnoroot (f.coeff 0) (by rw [hfg, Polynomial.eval_mul, hroot, zero_mul])

private lemma irreducible_quad_no_rat_root {a b : ℤ}
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℤ)) (q : ℚ) :
    Polynomial.aeval q (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℤ) ≠ 0 := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg, add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hirrQ : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hirr
  intro haev
  have hisroot : Polynomial.IsRoot (P.map (algebraMap ℤ ℚ)) q := by
    rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hisroot
  have hQ0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (hmon.map (algebraMap ℤ ℚ)).ne_zero
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hQ0)
  have hdegQ : (P.map (algebraMap ℤ ℚ)).natDegree = 2 := by
    rw [hmon.natDegree_map]; dsimp [P]; compute_degree!
  have hdeg_sum : (Polynomial.X - Polynomial.C q).natDegree + R.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero q) hR0, ← hQR, hdegQ]
  rw [Polynomial.natDegree_X_sub_C] at hdeg_sum
  rcases hirrQ.isUnit_or_isUnit hQR with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at this; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

private lemma aeval_quad_int {R : Type*} [CommRing R] (a b : ℤ) (x : R) :
    Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℤ) = x ^ 2 - (a : R) * x + (b : R) := by
  simp

/-- Sharp repaired Remark 3.5 (`rmk:Pisot`): for `a, b : ℤ` with `a * b ≠ 0` and
`X ^ 2 - a * X + b` irreducible over `ℤ`, `domRootR a b` is a Pisot number with
`0 ≤ a ^ 2 - 4 * b` and `0 < a` if and only if `0 ≤ a ^ 2 - 4 * b`, `0 < a`, and
`|subRootR a b| ≤ 1` (equivalently `subRootR a b ≠ 0` and `|subRootR a b| < 1`, or monotone
property 3 holds for all initial values). -/
theorem pisot_quadratic_char_iff {a b : ℤ} (hab : (a : ℝ) * (b : ℝ) ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℤ)) :
    (0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ) ∧ 0 < (a : ℝ) ∧ IsPisotNumber (domRootR a b)) ↔
      0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ) ∧ 0 < (a : ℝ) ∧
        subRootR a b ≠ 0 ∧ |subRootR a b| < 1 := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg, add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hirrQ : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hirr
  have haev_roots (hΔ : 0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ)) :
      Polynomial.aeval (domRootR a b) P = 0 ∧ Polynomial.aeval (subRootR a b) P = 0 ∧
        ∀ z : ℂ, Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 ↔
          z = (domRootR a b : ℂ) ∨ z = (subRootR a b : ℂ) := by
    set α := domRootR a b
    set β := subRootR a b
    have hsum : α + β = (a : ℝ) := domRootR_add_subRootR a b
    have hmul : α * β = (b : ℝ) := domRootR_mul_subRootR hΔ
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · change Polynomial.aeval α (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) = 0
      rw [aeval_quad_int]; linear_combination α * hsum - hmul
    · change Polynomial.aeval β (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) = 0
      rw [aeval_quad_int]; linear_combination β * hsum - hmul
    · rw [Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
        Polynomial ℤ) = 0 ↔ _
      rw [aeval_quad_int]
      have hsumC : (α : ℂ) + (β : ℂ) = (a : ℂ) := by exact_mod_cast hsum
      have hmulC : (α : ℂ) * (β : ℂ) = (b : ℂ) := by exact_mod_cast hmul
      have hfac : z ^ 2 - (a : ℂ) * z + (b : ℂ) = (z - (α : ℂ)) * (z - (β : ℂ)) := by
        linear_combination z * hsumC - hmulC
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hmin (hΔ : 0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ)) :
      minpoly ℚ (domRootR a b) = P.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirrQ
      (by rw [Polynomial.aeval_map_algebraMap]; exact (haev_roots hΔ).1)
      (hmon.map (algebraMap ℤ ℚ))).symm
  have hne_roots (hΔ : 0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ)) : domRootR a b ≠ subRootR a b := by
    intro heq
    have h2 : 2 * domRootR a b = (a : ℝ) := by linarith [domRootR_add_subRootR a b]
    refine irreducible_quad_no_rat_root hirr ((a : ℚ) / 2) ?_
    have h0 : domRootR a b ^ 2 - (a : ℝ) * domRootR a b + (b : ℝ) = 0 := by
      have h' := (haev_roots hΔ).1
      change Polynomial.aeval (domRootR a b)
        (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ) = 0
        at h'
      rwa [aeval_quad_int] at h'
    rw [aeval_quad_int]
    apply (algebraMap ℚ ℝ).injective
    simp only [map_add, map_sub, map_pow, map_mul, map_div₀, map_intCast, map_ofNat, map_zero]
    linear_combination h0 - ((a : ℝ) / 2 + domRootR a b - (a : ℝ)) *
      (by linarith : domRootR a b - (a : ℝ) / 2 = 0)
  constructor
  · rintro ⟨hΔ, ha, hpis⟩
    refine ⟨hΔ, ha, subRootR_ne_zero_of_mul_ne_zero hab hΔ, ?_⟩
    have hneC : (subRootR a b : ℂ) ≠ (domRootR a b : ℂ) := by
      exact_mod_cast (hne_roots hΔ).symm
    have haevC : Polynomial.aeval (subRootR a b : ℂ) (minpoly ℚ (domRootR a b)) = 0 := by
      rw [hmin hΔ, (haev_roots hΔ).2.2]; exact Or.inr rfl
    simpa [Complex.norm_real, Real.norm_eq_abs] using hpis.2.2 _ hneC haevC
  · rintro ⟨hΔ, ha, _, hβ_lt1⟩
    have hint : IsIntegral ℤ (domRootR a b) := ⟨P, hmon, (haev_roots hΔ).1⟩
    have hα_pos : 0 < domRootR a b := by
      rw [domRootR_eq_alphaPlus_of_pos ha hΔ, alphaPlus_def]
      linarith [Real.sqrt_nonneg ((a : ℝ) ^ 2 - 4 * (b : ℝ))]
    have hα_gt1 : 1 < domRootR a b := by
      by_contra! hα_le1
      have hΔ_pos : 0 < (a : ℝ) ^ 2 - 4 * (b : ℝ) := lt_of_le_of_ne hΔ fun h0 ↦
        hne_roots hΔ ((domRootR_eq_subRootR_iff hab hΔ).mpr h0.symm)
      have hlt_abs := abs_subRootR_lt_abs_domRootR_of_disc_pos hab hΔ_pos
      rw [abs_of_pos hα_pos] at hlt_abs
      have ha_lt2 : (a : ℝ) < 2 := by
        linarith [domRootR_add_subRootR a b, le_abs_self (subRootR a b)]
      have ha_int : a = 1 := by
        have : (0 : ℤ) < a := by exact_mod_cast ha
        have : a < 2 := by exact_mod_cast ha_lt2
        omega
      have hb_lt1 : |(b : ℝ)| < 1 := by
        rw [← domRootR_mul_subRootR hΔ, abs_mul, abs_of_pos hα_pos]
        nlinarith [abs_nonneg (subRootR a b)]
      have hb_int : b = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hb_lt1)
      exact hab (by simp [ha_int, hb_int])
    refine ⟨hΔ, ha, hα_gt1, hint, fun z hne haev ↦ ?_⟩
    rw [hmin hΔ, (haev_roots hΔ).2.2] at haev
    rcases haev with rfl | rfl
    · exact absurd rfl hne
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hβ_lt1

/-- Equivalence between `|subRootR a b| ≤ 1` and `subRootR a b ≠ 0 ∧ |subRootR a b| < 1` in
Remark 3.5 when `a * b ≠ 0`, `0 ≤ a ^ 2 - 4 * b`, and `X ^ 2 - a * X + b` is irreducible
over `ℤ`. -/
theorem pisot_quadratic_subRoot_le_one_iff {a b : ℤ} (hab : (a : ℝ) * (b : ℝ) ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b :
      Polynomial ℤ)) (hΔ : 0 ≤ (a : ℝ) ^ 2 - 4 * (b : ℝ)) :
    |subRootR a b| ≤ 1 ↔ subRootR a b ≠ 0 ∧ |subRootR a b| < 1 := by
  refine ⟨fun hle ↦ ⟨subRootR_ne_zero_of_mul_ne_zero hab hΔ, lt_of_le_of_ne hle fun h1 ↦ ?_⟩,
    fun h ↦ h.2.le⟩
  have hβ_root : Polynomial.aeval (subRootR a b)
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℤ) = 0 := by
    rw [aeval_quad_int]
    linear_combination subRootR a b * domRootR_add_subRootR a b - domRootR_mul_subRootR hΔ
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with hpos1 | hneg1
  · refine irreducible_quad_no_rat_root hirr 1 ?_
    apply (algebraMap ℚ ℝ).injective
    simpa [Polynomial.aeval_algebraMap_apply, hpos1] using hβ_root
  · refine irreducible_quad_no_rat_root hirr (-1) ?_
    apply (algebraMap ℚ ℝ).injective
    simpa [Polynomial.aeval_algebraMap_apply, hneg1] using hβ_root

/-- Compiled-source erratum counterexample 1 for Remark 3.5: `(a, b) = (1, 1)` has
`X ^ 2 - X + 1` irreducible over `ℤ` and `‖subRoot 1 1‖ = 1 ≤ 1` (so monotone property 3 holds
for all initial values), yet `(1 : ℝ) ^ 2 - 4 * (1 : ℝ) = -3 < 0` (`domRoot 1 1 ∉ ℝ`). -/
theorem errata_rmk3_5_counterexample_complex :
    ((1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) ≠ 0 ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C 1 :
        Polynomial ℤ) ∧
      ‖subRoot (1 : ℤ) (1 : ℤ)‖ ≤ 1 ∧
      ((1 : ℤ) : ℝ) ^ 2 - 4 * ((1 : ℤ) : ℝ) < 0 ∧
      domRoot (1 : ℤ) (1 : ℤ) ∉ Set.range Complex.ofReal := by
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C (1 : ℤ) * Polynomial.X + Polynomial.C 1
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg, add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hirr : Irreducible P := by
    refine irreducible_of_monic_natDegree_two hmon (by dsimp [P]; compute_degree!) fun x hx ↦ ?_
    dsimp [P] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hx
    nlinarith [sq_nonneg (2 * x - 1)]
  have hnorm_dom : ‖domRoot 1 1‖ = 1 := by
    have hsq := domRoot_sub_real_norm_sq (a := 1) (b := 1) (x := 0) (by norm_num)
    simp only [Complex.ofReal_zero, sub_zero] at hsq
    nlinarith [norm_nonneg (domRoot 1 1)]
  have hnorm_sub : ‖subRoot 1 1‖ = 1 := by
    have hmul : ‖domRoot 1 1‖ * ‖subRoot 1 1‖ = 1 := by
      simpa [norm_mul] using congr_arg norm (domRoot_mul_subRoot (1 : ℝ) 1)
    rw [hnorm_dom, one_mul] at hmul
    exact hmul
  have hnot_real : domRoot 1 1 ∉ Set.range Complex.ofReal := by
    rintro ⟨r, hr⟩
    have hsq := domRoot_sub_real_norm_sq (a := 1) (b := 1) (x := r) (by norm_num)
    rw [hr, sub_self, norm_zero] at hsq
    nlinarith [sq_nonneg (r - 1 / 2)]
  refine ⟨by norm_num, hirr, ?_, by norm_num, ?_⟩
  · simpa using hnorm_sub.le
  · simpa using hnot_real

/-- Compiled-source erratum counterexample 2 for Remark 3.5: `(a, b) = (-3, 1)` has
`X ^ 2 + 3 * X + 1` irreducible over `ℤ`, `0 ≤ (-3 : ℝ) ^ 2 - 4 * 1`, and
`|subRootR (-3) 1| < 1`, yet `domRootR (-3) 1 = (-3 - Real.sqrt 5) / 2 < -1` is not a Pisot
number. -/
theorem errata_rmk3_5_counterexample_neg :
    ((-3 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) ≠ 0 ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (-3 : ℤ) * Polynomial.X + Polynomial.C 1 :
        Polynomial ℤ) ∧
      0 ≤ ((-3 : ℤ) : ℝ) ^ 2 - 4 * ((1 : ℤ) : ℝ) ∧
      |subRootR ((-3 : ℤ) : ℝ) ((1 : ℤ) : ℝ)| < 1 ∧
      domRootR ((-3 : ℤ) : ℝ) ((1 : ℤ) : ℝ) < -1 ∧
      ¬ IsPisotNumber (domRootR ((-3 : ℤ) : ℝ) ((1 : ℤ) : ℝ)) := by
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C (-3 : ℤ) * Polynomial.X + Polynomial.C 1
  have hmon : P.Monic := by
    dsimp [P]; rw [sub_eq_add_neg, add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hirr : Irreducible P := by
    refine irreducible_of_monic_natDegree_two hmon (by dsimp [P]; compute_degree!) fun x hx ↦ ?_
    dsimp [P] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hx
    have hfac : (x + 1) * (x + 2) = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hΔ : (0 : ℝ) ≤ (-3 : ℝ) ^ 2 - 4 * 1 := by norm_num
  have hdom : domRootR (-3) 1 = (-3 - Real.sqrt 5) / 2 := by
    rw [domRootR_eq_alphaMinus_of_neg (by norm_num) hΔ, alphaMinus_def]; norm_num
  have hsub : subRootR (-3) 1 = (-3 + Real.sqrt 5) / 2 := by
    rw [subRootR_eq_alphaPlus_of_neg (by norm_num) hΔ, alphaPlus_def]; norm_num
  refine ⟨by norm_num, hirr, by norm_num, ?_, ?_, fun hpis ↦ ?_⟩
  · norm_num [hsub]; rw [abs_lt]; constructor <;> linarith
  · norm_num [hdom]; linarith
  · norm_num [hdom] at hpis; linarith [hpis.1]

end Papers.arxiv_2511_11728
