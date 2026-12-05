module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Transcendental Ratio-Limit Diophantine Estimates for Lacunary Sums

This module formalizes the Diophantine and asymptotic lower-bound estimates from Section 2 of
Aistleitner, Kabluchko, and Prochno (`arXiv:2512.15501v1`), which underlie the proof that cumulants
of lacunary cosine sums with a transcendental ratio limit match those of the independent model up to
a bounded error.

## Main declarations

- `Papers.arxiv_2512_15501.exists_delta_eps_abs_sum_pow_ge`: uniform lower bound on
  signed sparse integer-coefficient polynomial sums evaluated at points with consecutive power
  ratios close to a transcendental number `η > 1` (`lemma_poly`).
- `Papers.arxiv_2512_15501.exists_delta_eps_abs_sum_pow_ge_of_transcendental_rat`:
  the same uniform lower bound formulated with `Transcendental ℚ η`.
- `Papers.arxiv_2512_15501.exists_hadamard_ratio_of_strictMono_tendsto`: a strictly
  increasing positive integer sequence whose consecutive ratios tend to `η > 1` satisfies a uniform
  Hadamard gap condition `a (k + 1) / a k ≥ γ > 1` for all `k ≥ 1`.
- `Papers.arxiv_2512_15501.exists_cutoff_diophantine_split_and_trivial`: for every
  integer order `m`, constructs a single threshold `ℓ ≥ 1` beyond which (a) no mixed `±`-signed
  sum of length `≤ m` splits irreducibly across `≤ ℓ` and `> ℓ`, and (b) every vanishing `±`-signed
  sum of length `≤ m` supported strictly above `ℓ` cancels index by index.
- `exists_cutoff_diophantine_split_and_trivial_of_transcendental_rat`:
  the same threshold theorem formulated with `Transcendental ℚ η`.

## Source correspondence

- `lemma_poly` (`Cumulants.tex`, `arXiv:2512.15501v1`):
  `Papers.arxiv_2512_15501.exists_delta_eps_abs_sum_pow_ge`,
  `Papers.arxiv_2512_15501.exists_delta_eps_abs_sum_pow_ge_of_transcendental_rat`.
- Diophantine Claim in `lemma1` and `lemma2` (`Cumulants.tex`, `arXiv:2512.15501v1`):
  `Papers.arxiv_2512_15501.exists_cutoff_diophantine_split_and_trivial`,
  `exists_cutoff_diophantine_split_and_trivial_of_transcendental_rat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_15501

open Filter Topology Finset

/-! ### Auxiliary lemmas for `lemma_poly` -/

private lemma pow_sum_ne_zero_of_transcendental {h : ℕ} {η : ℝ} (hη : Transcendental ℤ η)
    {e : Fin h → ℕ} (he : StrictMono e) {b : Fin h → ℤ} (hb : ∃ i, b i ≠ 0) :
    ∑ i : Fin h, (b i : ℝ) * η ^ e i ≠ 0 := by
  intro hsum
  let P : Polynomial ℤ := ∑ i : Fin h, Polynomial.monomial (e i) (b i)
  have hP_eval : Polynomial.aeval η P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial, eq_intCast]
    exact hsum
  have hP_zero : P = 0 := (transcendental_iff.mp hη) P hP_eval
  obtain ⟨i₀, hi₀⟩ := hb
  have hcoeff : P.coeff (e i₀) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hcalc : P.coeff (e i₀) = b i₀ := by
    have hcoeff_sum : ∀ s : Finset (Fin h),
        (∑ i ∈ s, Polynomial.monomial (e i) (b i)).coeff (e i₀) =
          ∑ i ∈ s, (Polynomial.monomial (e i) (b i)).coeff (e i₀) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
    rw [show P.coeff (e i₀) = _ from hcoeff_sum Finset.univ, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      simp [Polynomial.coeff_monomial, show e i ≠ e i₀ from fun h' ↦ hne (he.injective h')]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact hi₀ (hcalc ▸ hcoeff)

private lemma pow_bounds_of_ratio_bounds {h : ℕ} (hh : 1 ≤ h) {η δ : ℝ}
    {e : Fin h → ℕ} (he0 : e ⟨0, hh⟩ = 0) {y : Fin h → ℝ}
    (hy : ∀ i j : Fin h, i < j →
      (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) (j : Fin h) :
    (η - δ) ^ e j ≤ y j ^ e j ∧ y j ^ e j ≤ (η + δ) ^ e j := by
  by_cases hj : j = ⟨0, hh⟩
  · subst hj; simp [he0]
  · have hlt : (⟨0, hh⟩ : Fin h) < j :=
      Nat.pos_of_ne_zero (Ne.symm fun h' ↦ hj (Fin.ext h'.symm))
    have h0j := hy ⟨0, hh⟩ j hlt
    rwa [he0, Nat.sub_zero, pow_zero, div_one] at h0j

private lemma one_le_pow_of_ratio_bounds {h : ℕ} (hh : 1 ≤ h) {η δ : ℝ} (hηδ : 1 ≤ η - δ)
    {e : Fin h → ℕ} (he0 : e ⟨0, hh⟩ = 0) {y : Fin h → ℝ}
    (hy : ∀ i j : Fin h, i < j →
      (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) (j : Fin h) :
    1 ≤ y j ^ e j :=
  le_trans (one_le_pow₀ hηδ) (pow_bounds_of_ratio_bounds hh he0 hy j).1

private lemma abs_sub_pow_le_of_mem_Icc {η δ x : ℝ}
    (n : ℕ) (hx1 : (η - δ) ^ n ≤ x) (hx2 : x ≤ (η + δ) ^ n) :
    |x - η ^ n| ≤ max ((η + δ) ^ n - η ^ n) (η ^ n - (η - δ) ^ n) :=
  abs_le.mpr ⟨by linarith [le_max_right ((η + δ) ^ n - η ^ n) (η ^ n - (η - δ) ^ n)],
    by linarith [le_max_left ((η + δ) ^ n - η ^ n) (η ^ n - (η - δ) ^ n)]⟩

private lemma ratio_bounds_weaken {h : ℕ} {η δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hηδ₂ : 0 ≤ η - δ₂) {e : Fin h → ℕ} {y : Fin h → ℝ}
    (hy : ∀ i j : Fin h, i < j →
      (η - δ₁) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ₁) ^ (e j - e i)) :
    ∀ i j : Fin h, i < j →
      (η - δ₂) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ₂) ^ (e j - e i) := fun i j hij ↦
  ⟨(pow_le_pow_left₀ hηδ₂ (by linarith) _).trans (hy i j hij).1,
    (hy i j hij).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

private noncomputable def rootOfRatio (q : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else q ^ ((1 : ℝ) / (n : ℝ))

private lemma rootOfRatio_pow {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : n ≠ 0) :
    rootOfRatio q n ^ n = q := by
  simp only [rootOfRatio, ite_eq_right hn]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

private lemma exists_delta_case2 (m h C : ℕ) (hh : 1 ≤ h) {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η) :
    ∃ δ > 0, ∃ ε > 0, δ ≤ (η - 1) / 2 ∧
      ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh⟩ = 0 → (∀ i, e i ≤ C) →
        ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin h → ℝ),
            (∀ i j : Fin h, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| := by
  classical
  let EType := Fin h → Fin (C + 1)
  let BType := Fin h → Set.Icc (-(m : ℤ)) (m : ℤ)
  let good : Finset (EType × BType) :=
    Finset.univ.filter fun p ↦
      StrictMono (fun i ↦ (p.1 i).val) ∧ (p.1 ⟨0, hh⟩).val = 0 ∧ ∃ i, (p.2 i).val ≠ 0
  let valη : EType × BType → ℝ :=
    fun p ↦ |∑ i : Fin h, ((p.2 i).val : ℝ) * η ^ (p.1 i).val|
  have hval_pos : ∀ p ∈ good, 0 < valη p := by
    intro p hp
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact abs_pos.mpr (pow_sum_ne_zero_of_transcendental hη hp.1 hp.2.2)
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ > 0, ∀ p ∈ good, 2 * ε₀ ≤ valη p := by
    by_cases hne : good.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := good.exists_min_image valη hne
      refine ⟨valη p₀ / 2, half_pos (hval_pos p₀ hp₀), fun p hp ↦ ?_⟩
      linarith [hmin p hp]
    · refine ⟨1, one_pos, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩
  let err (n : ℕ) (δ : ℝ) : ℝ := max ((η + δ) ^ n - η ^ n) (η ^ n - (η - δ) ^ n)
  have herr_cont : ∀ n : ℕ, Continuous (err n) := fun n ↦
    (((continuous_const.add continuous_id).pow n).sub continuous_const).max
      (continuous_const.sub ((continuous_const.sub continuous_id).pow n))
  let totalErr (δ : ℝ) : ℝ := ∑ n ∈ Finset.range (C + 1), err n δ
  have htot_cont : Continuous totalErr := by
    have hcs : ∀ s : Finset ℕ, Continuous (fun δ : ℝ ↦ ∑ n ∈ s, err n δ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s has ih =>
        rw [show (fun δ : ℝ ↦ ∑ n ∈ Finset.cons a s has, err n δ) =
          fun δ : ℝ ↦ err a δ + ∑ n ∈ s, err n δ by funext δ; exact Finset.sum_cons has]
        exact (herr_cont a).add ih
    exact hcs (Finset.range (C + 1))
  have htot_tendsto : Tendsto totalErr (𝓝 0) (𝓝 0) := by
    simpa [show totalErr 0 = 0 by simp [totalErr, err]] using htot_cont.tendsto 0
  let thresh : ℝ := ε₀ / ((m : ℝ) * h + 1)
  have hthresh_pos : 0 < thresh := div_pos hε₀_pos (by positivity)
  obtain ⟨r, hr_pos, hr_spec⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htot_tendsto thresh hthresh_pos)
  let δ : ℝ := min ((η - 1) / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hr_pos)
  have hδ_le_half : δ ≤ (η - 1) / 2 := min_le_left _ _
  have htot_lt : totalErr δ < thresh := by
    have hδ_lt_r : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
    have hspec := hr_spec hδ_lt_r; rw [Real.dist_eq, sub_zero] at hspec
    exact (le_abs_self _).trans_lt hspec
  have herr_lt : ∀ n ≤ C, err n δ < thresh := fun n hn ↦ by
    have hnn : ∀ k, 0 ≤ err k δ := fun k ↦
      (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k)).trans (le_max_right _ _)
    exact (Finset.single_le_sum (fun k _ ↦ hnn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans_lt htot_lt
  refine ⟨δ, hδ_pos, ε₀, hε₀_pos, hδ_le_half, fun e he he0 heC b hb hbne y hy ↦ ?_⟩
  let e' : EType := fun i ↦ ⟨e i, Nat.lt_succ_of_le (heC i)⟩
  let b' : BType := fun i ↦ ⟨b i, abs_le.mp (hb i)⟩
  have hη_lower : 2 * ε₀ ≤ |∑ i : Fin h, (b i : ℝ) * η ^ e i| :=
    hε₀_le (e', b') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, he0, hbne⟩)
  have hdiff_le :
      |∑ i : Fin h, (b i : ℝ) * y i ^ e i - ∑ i : Fin h, (b i : ℝ) * η ^ e i| ≤ ε₀ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin h, ((b i : ℝ) * y i ^ e i - (b i : ℝ) * η ^ e i)|
          ≤ ∑ i : Fin h, |(b i : ℝ) * y i ^ e i - (b i : ℝ) * η ^ e i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, (m : ℝ) * thresh := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_sub, abs_mul]
        have hyi := pow_bounds_of_ratio_bounds hh he0 hy i
        exact mul_le_mul (by exact_mod_cast hb i)
          ((abs_sub_pow_le_of_mem_Icc (e i) hyi.1 hyi.2).trans (le_of_lt (herr_lt (e i) (heC i))))
          (abs_nonneg _) (Nat.cast_nonneg m)
      _ = ((h : ℝ) * (m : ℝ)) * ε₀ / ((m : ℝ) * h + 1) := by
        simp [thresh, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ ((m : ℝ) * h + 1) * ε₀ / ((m : ℝ) * h + 1) := by
        have : (h : ℝ) * (m : ℝ) ≤ (m : ℝ) * h + 1 := by linarith
        gcongr
      _ = ε₀ := mul_div_cancel_left₀ ε₀ (by positivity)
  have htri := abs_sub_abs_le_abs_sub (∑ i : Fin h, (b i : ℝ) * η ^ e i)
    (∑ i : Fin h, (b i : ℝ) * y i ^ e i)
  rw [abs_sub_comm] at htri; linarith

private lemma exists_delta_eps_case1_step {m h c : ℕ} (hh : 1 ≤ h) {η δ ε_prev : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ (η - 1) / 2)
    (hε_prev_pos : 0 < ε_prev)
    (hc_mul : 2 * (m : ℝ) * h + 1 ≤ ((η + 1) / 2) ^ c * ε_prev)
    (hsub : ∀ k, (hk1 : 1 ≤ k) → k < h →
      ∀ (e : Fin k → ℕ), StrictMono e → e ⟨0, hk1⟩ = 0 →
        ∀ (b : Fin k → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin k → ℝ),
            (∀ i j : Fin k, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε_prev ≤ |∑ i : Fin k, (b i : ℝ) * y i ^ e i|)
    {e : Fin h → ℕ} (he : StrictMono e) (he0 : e ⟨0, hh⟩ = 0)
    {b : Fin h → ℤ} (hb : ∀ i, |b i| ≤ m) (hblast : b ⟨h - 1, by omega⟩ ≠ 0)
    {y : Fin h → ℝ}
    (hy : ∀ i j : Fin h, i < j →
      (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i))
    {r : ℕ} (hr : r + 1 < h) (hgap_r : c ≤ e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩) :
    1 ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| := by
  have hηδ_ge_mid : (η + 1) / 2 ≤ η - δ := by linarith
  have hηδ_ge1 : 1 ≤ η - δ := by linarith
  let k : ℕ := h - (r + 1)
  have hk1 : 1 ≤ k := by omega
  have hkh : k < h := by omega
  have hx_pos : ∀ j : Fin h, 0 < y j ^ e j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_pow_of_ratio_bounds hh hηδ_ge1 he0 hy j)
  let idx : Fin k → Fin h := fun j ↦ ⟨r + 1 + j.val, by omega⟩
  have hidx_strict : StrictMono idx := fun i j hij ↦ by change r + 1 + i.val < r + 1 + j.val; omega
  let f : Fin k → ℕ := fun j ↦ e (idx j) - e ⟨r + 1, hr⟩
  let cb : Fin k → ℤ := fun j ↦ b (idx j)
  let z : Fin k → ℝ := fun j ↦
    rootOfRatio (y (idx j) ^ e (idx j) / y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩) (f j)
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have := he.monotone (show ⟨r + 1, hr⟩ ≤ idx i by change r + 1 ≤ r + 1 + i.val; omega)
    have := he (hidx_strict hij)
    change e (idx i) - e ⟨r + 1, hr⟩ < e (idx j) - e ⟨r + 1, hr⟩; omega
  have hf0 : f ⟨0, hk1⟩ = 0 := by change e ⟨r + 1 + 0, _⟩ - e ⟨r + 1, hr⟩ = 0; simp
  have hz_pow : ∀ j : Fin k,
      z j ^ f j = y (idx j) ^ e (idx j) / y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩ := fun j ↦ by
    by_cases hfj : f j = 0
    · obtain rfl : j = ⟨0, hk1⟩ := hf_strict.injective (hfj.trans hf0.symm)
      have hidx0 : idx ⟨0, hk1⟩ = ⟨r + 1, hr⟩ := Fin.ext (by simp [idx])
      simp [z, rootOfRatio, hfj, hidx0, div_self (ne_of_gt (hx_pos ⟨r + 1, hr⟩))]
    · exact rootOfRatio_pow (le_of_lt (div_pos (hx_pos (idx j)) (hx_pos ⟨r + 1, hr⟩))) hfj
  have hcb_ne : ∃ j, cb j ≠ 0 := ⟨⟨k - 1, by omega⟩, by
    have hlast : idx ⟨k - 1, by omega⟩ = ⟨h - 1, by omega⟩ :=
      Fin.ext (by change r + 1 + (h - (r + 1) - 1) = h - 1; omega)
    simpa [cb, hlast] using hblast⟩
  have hz_ratio : ∀ i j : Fin k, i < j →
      (η - δ) ^ (f j - f i) ≤ z j ^ f j / z i ^ f i ∧
      z j ^ f j / z i ^ f i ≤ (η + δ) ^ (f j - f i) := by
    intro i j hij
    rw [hz_pow j, hz_pow i, div_div_div_cancel_right₀ (ne_of_gt (hx_pos ⟨r + 1, hr⟩))]
    have hle1 : e ⟨r + 1, hr⟩ ≤ e (idx i) :=
      he.monotone (by change r + 1 ≤ r + 1 + i.val; omega)
    have hle2 : e (idx i) ≤ e (idx j) := he.monotone (hidx_strict.monotone (le_of_lt hij))
    have hfeq : f j - f i = e (idx j) - e (idx i) := by
      change (e (idx j) - e ⟨r + 1, hr⟩) - (e (idx i) - e ⟨r + 1, hr⟩) =
        e (idx j) - e (idx i)
      omega
    rw [hfeq]
    exact hy (idx i) (idx j) (hidx_strict hij)
  have htail_norm : ε_prev ≤ |∑ j : Fin k, (cb j : ℝ) * z j ^ f j| :=
    hsub k hk1 hkh f hf_strict hf0 cb (fun j ↦ hb (idx j)) hcb_ne z hz_ratio
  let headSet : Finset (Fin h) := Finset.univ.filter fun i ↦ i.val ≤ r
  let tailSet : Finset (Fin h) := Finset.univ.filter fun i ↦ r + 1 ≤ i.val
  have hdisj : Disjoint headSet tailSet := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hsum_split : ∑ i : Fin h, (b i : ℝ) * y i ^ e i =
      (∑ i ∈ headSet, (b i : ℝ) * y i ^ e i) + (∑ i ∈ tailSet, (b i : ℝ) * y i ^ e i) := by
    rw [← Finset.sum_union hdisj]
    rw [show headSet ∪ tailSet = Finset.univ by
      ext i
      simp only [headSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩]
  have htail_eq : ∑ i ∈ tailSet, (b i : ℝ) * y i ^ e i =
      y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩ * ∑ j : Fin k, (cb j : ℝ) * z j ^ f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (r + 1), by
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hval : i₁.val - (r + 1) = i₂.val - (r + 1) := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨idx j, by
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega,
        Fin.ext (by simp [idx])⟩)
      (fun i hi ↦ by
        simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hidx_eq : idx ⟨i.val - (r + 1), by omega⟩ = i :=
          Fin.ext (by change r + 1 + (i.val - (r + 1)) = i.val; omega)
        rw [hz_pow, hidx_eq]; simp only [cb, hidx_eq]
        have hne : y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩ ≠ 0 := ne_of_gt (hx_pos ⟨r + 1, hr⟩)
        field_simp)
  have hhead_le : |∑ i ∈ headSet, (b i : ℝ) * y i ^ e i| ≤
      (m : ℝ) * (h : ℝ) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ := by
    calc |∑ i ∈ headSet, (b i : ℝ) * y i ^ e i|
          ≤ ∑ i ∈ headSet, |(b i : ℝ) * y i ^ e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ headSet, (m : ℝ) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [abs_mul, abs_of_pos (hx_pos i)]
        have hyi_le : y i ^ e i ≤ y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ := by
          by_cases hir : i = ⟨r, by omega⟩
          · rw [hir]
          · have hlt : i < ⟨r, by omega⟩ := by
              change i.val < r; exact lt_of_le_of_ne hi fun h' ↦ hir (Fin.ext h')
            exact (one_le_div (hx_pos i)).mp ((one_le_pow₀ hηδ_ge1).trans (hy i _ hlt).1)
        exact mul_le_mul (by exact_mod_cast hb i) hyi_le (le_of_lt (hx_pos i)) (Nat.cast_nonneg m)
      _ = (headSet.card : ℝ) * ((m : ℝ) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * ((m : ℝ) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩) := by
        have hcard : headSet.card ≤ h :=
          (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg m) (le_of_lt (hx_pos _)))
      _ = (m : ℝ) * (h : ℝ) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ := by ring
  have hgap_rat : ((η + 1) / 2) ^ c * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ ≤
      y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩ := by
    have h2 : ((η + 1) / 2) ^ c ≤ (η - δ) ^ (e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩) :=
      (pow_le_pow_left₀ (by linarith) hηδ_ge_mid c).trans (pow_le_pow_right₀ hηδ_ge1 hgap_r)
    exact (le_div_iff₀ (hx_pos ⟨r, by omega⟩)).mp
      (h2.trans (hy ⟨r, by omega⟩ ⟨r + 1, hr⟩ (Nat.lt_succ_self r)).1)
  have htail_ge : (2 * (m : ℝ) * (h : ℝ) + 1) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ ≤
      |∑ i ∈ tailSet, (b i : ℝ) * y i ^ e i| := by
    rw [htail_eq, abs_mul, abs_of_pos (hx_pos ⟨r + 1, hr⟩)]
    calc (2 * (m : ℝ) * (h : ℝ) + 1) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩
          ≤ (((η + 1) / 2) ^ c * ε_prev) * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ :=
        mul_le_mul_of_nonneg_right hc_mul (le_of_lt (hx_pos _))
      _ = (((η + 1) / 2) ^ c * y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩) * ε_prev := by ring
      _ ≤ y ⟨r + 1, hr⟩ ^ e ⟨r + 1, hr⟩ * |∑ j : Fin k, (cb j : ℝ) * z j ^ f j| :=
        mul_le_mul hgap_rat htail_norm (le_of_lt hε_prev_pos) (le_of_lt (hx_pos _))
  have hyr_ge1 : 1 ≤ y ⟨r, by omega⟩ ^ e ⟨r, by omega⟩ :=
    one_le_pow_of_ratio_bounds hh hηδ_ge1 he0 hy ⟨r, by omega⟩
  have htri : |∑ i ∈ tailSet, (b i : ℝ) * y i ^ e i| -
      |∑ i ∈ headSet, (b i : ℝ) * y i ^ e i| ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| := by
    rw [hsum_split, add_comm]
    simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub
      (∑ i ∈ tailSet, (b i : ℝ) * y i ^ e i) (-(∑ i ∈ headSet, (b i : ℝ) * y i ^ e i))
  have : 0 ≤ (m : ℝ) * (h : ℝ) := by positivity
  nlinarith

private lemma exists_uniform_poly_constants (m H : ℕ) {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η) :
    ∃ δ > 0, ∃ ε > 0, δ ≤ (η - 1) / 2 ∧
      ∀ h, (hh1 : 1 ≤ h) → h ≤ H →
        ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh1⟩ = 0 →
          ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
            ∀ (y : Fin h → ℝ),
              (∀ i j : Fin h, i < j →
                (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
                y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
              ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| := by
  classical
  induction H with
  | zero =>
    exact ⟨(η - 1) / 2, by linarith, 1, one_pos, le_rfl, fun h hh1 hh0 ↦ by omega⟩
  | succ H ih =>
    obtain ⟨δ_prev, hδ_prev_pos, ε_prev, hε_prev_pos, hδ_prev_half, hsub_prev⟩ := ih
    by_cases hH0 : H = 0
    · subst hH0
      refine ⟨(η - 1) / 2, by linarith, 1, one_pos, le_rfl, fun h hh1 hle e _ he0 b _ hbne _ _ ↦ ?_⟩
      obtain rfl : h = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := hbne
      obtain rfl : i₀ = 0 := Subsingleton.elim _ _
      have he0' : e 0 = 0 := he0
      rw [Fin.sum_univ_one, he0', pow_zero, mul_one]
      exact_mod_cast Int.one_le_abs hi₀
    · have hh2 : 2 ≤ H + 1 := by omega
      obtain ⟨c, hc⟩ : ∃ c : ℕ, (2 * (m : ℝ) * (H + 1 : ℕ) + 1) / ε_prev ≤ ((η + 1) / 2) ^ c := by
        obtain ⟨c, hc⟩ := Filter.tendsto_atTop_atTop.mp
          (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < (η + 1) / 2))
          ((2 * (m : ℝ) * (H + 1 : ℕ) + 1) / ε_prev)
        exact ⟨c, hc c le_rfl⟩
      have hc_mul : 2 * (m : ℝ) * (H + 1 : ℕ) + 1 ≤ ((η + 1) / 2) ^ c * ε_prev := by
        have := mul_le_mul_of_nonneg_right hc (le_of_lt hε_prev_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hε_prev_pos)] at this
      obtain ⟨δ₂, hδ₂_pos, ε₂, hε₂_pos, _, hcase2⟩ :=
        exists_delta_case2 m (H + 1) (c * (H + 1)) (by omega) hη1 hη
      let δ : ℝ := min δ_prev δ₂
      let ε : ℝ := min (min ε_prev ε₂) 1
      have hδ_pos : 0 < δ := lt_min hδ_prev_pos hδ₂_pos
      have hε_pos : 0 < ε := lt_min (lt_min hε_prev_pos hε₂_pos) one_pos
      have hδ_le_half : δ ≤ (η - 1) / 2 := (min_le_left _ _).trans hδ_prev_half
      have hsub_unif : ∀ k, (hk1 : 1 ≤ k) → k < H + 1 →
          ∀ (e : Fin k → ℕ), StrictMono e → e ⟨0, hk1⟩ = 0 →
            ∀ (b : Fin k → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
              ∀ (y : Fin k → ℝ),
                (∀ i j : Fin k, i < j →
                  (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
                  y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
                ε_prev ≤ |∑ i : Fin k, (b i : ℝ) * y i ^ e i| :=
        fun k hk1 hkh e he he0 b hb hbne y hy ↦ hsub_prev k hk1 (by omega) e he he0 b hb hbne y
          (ratio_bounds_weaken hδ_pos (min_le_left _ _) (by linarith) hy)
      refine ⟨δ, hδ_pos, ε, hε_pos, hδ_le_half, fun h hh1 hle e he he0 b hb hbne y hy ↦ ?_⟩
      by_cases hh_lt : h < H + 1
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          (hsub_unif h hh1 hh_lt e he he0 b hb hbne y hy)
      · obtain rfl : h = H + 1 := by omega
        let last : Fin (H + 1) := ⟨H, Nat.lt_succ_self H⟩
        by_cases hblast : b last = 0
        · let emb : Fin H → Fin (H + 1) := Fin.castSucc
          have hb'_ne : ∃ i : Fin H, b (emb i) ≠ 0 := by
            obtain ⟨i₀, hi₀⟩ := hbne
            refine ⟨⟨i₀.val, by
              by_contra hge
              exact hi₀ ((Fin.ext (by change i₀.val = H; omega) : i₀ = last) ▸ hblast)⟩, hi₀⟩
          have hih := hsub_unif H (by omega) (Nat.lt_succ_self H) (fun i ↦ e (emb i))
            (he.comp fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr hij) he0 (fun i ↦ b (emb i))
            (fun i ↦ hb (emb i)) hb'_ne (fun i ↦ y (emb i)) (fun i j hij ↦ hy (emb i) (emb j) hij)
          rw [Fin.sum_univ_castSucc, show Fin.last H = last from rfl, hblast, Int.cast_zero,
            zero_mul, add_zero]
          exact ((min_le_left _ _).trans (min_le_left _ _)).trans hih
        · by_cases hgap : ∃ r : ℕ, ∃ hr : r + 1 < H + 1, c ≤ e ⟨r + 1, hr⟩ - e ⟨r, by omega⟩
          · obtain ⟨r, hr, hgap_r⟩ := hgap
            exact (min_le_right _ _).trans (exists_delta_eps_case1_step hh1 hδ_pos hδ_le_half
              hε_prev_pos hc_mul hsub_unif he he0 hb hblast hy hr hgap_r)
          · push Not at hgap
            have he_bound : ∀ i : Fin (H + 1), e i ≤ c * (H + 1) := by
              have hstep : ∀ n (hn : n < H + 1), e ⟨n, hn⟩ ≤ c * n := fun n ↦ by
                induction n with
                | zero => intro _; simpa using he0
                | succ n ihn =>
                  intro hn; have := hgap n hn; have := ihn (by omega)
                  calc e ⟨n + 1, hn⟩ ≤ c * n + c := by omega
                    _ = c * (n + 1) := by ring
              exact fun i ↦ (hstep i.val i.isLt).trans (Nat.mul_le_mul_left c (le_of_lt i.isLt))
            exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hcase2 e he he0 he_bound b hb
              hbne y (ratio_bounds_weaken hδ_pos (min_le_right _ _) (by linarith) hy))

/-- Uniform lower bound on sparse integer-coefficient sums of powers whose consecutive ratios lie
close to a transcendental number `η > 1`.

For any `m : ℕ`, `h ≥ 1`, and transcendental `η > 1` over `ℤ`, there exist `δ > 0` and `ε > 0`
depending only on `η, m, h` such that for every strictly increasing `e : Fin h → ℕ` with
`e ⟨0, hh⟩ = 0`, every nonzero `b : Fin h → ℤ` with `|b i| ≤ m`, and every `y : Fin h → ℝ` whose
consecutive power ratios `y j ^ e j / y i ^ e i` lie in
`[(η - δ) ^ (e j - e i), (η + δ) ^ (e j - e i)]` for all `i < j`, one has
`ε ≤ |∑ i, b i * y i ^ e i|`. -/
theorem exists_delta_eps_abs_sum_pow_ge (m h : ℕ) (hh : 1 ≤ h) {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η) :
    ∃ δ > 0, ∃ ε > 0,
      ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh⟩ = 0 →
        ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin h → ℝ),
            (∀ i j : Fin h, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| := by
  obtain ⟨δ, hδ, ε, hε, _, hspec⟩ := exists_uniform_poly_constants m h hη1 hη
  exact ⟨δ, hδ, ε, hε, hspec h hh le_rfl⟩

/-- Version of `exists_delta_eps_abs_sum_pow_ge` assuming `Transcendental ℚ η`. -/
theorem exists_delta_eps_abs_sum_pow_ge_of_transcendental_rat (m h : ℕ) (hh : 1 ≤ h) {η : ℝ}
    (hη1 : 1 < η) (hη : Transcendental ℚ η) :
    ∃ δ > 0, ∃ ε > 0,
      ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh⟩ = 0 →
        ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin h → ℝ),
            (∀ i j : Fin h, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i| :=
  exists_delta_eps_abs_sum_pow_ge m h hh hη1
    (hη.restrictScalars (algebraMap ℤ ℚ).injective_int)

/-! ### Hadamard gap and Diophantine split/triviality lemmas -/

/-- A strictly increasing positive integer sequence whose consecutive ratios converge to `η > 1`
satisfies a uniform Hadamard gap condition `a (k + 1) / a k ≥ γ > 1` for all `k ≥ 1`. -/
theorem exists_hadamard_ratio_of_strictMono_tendsto {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) :
    ∃ γ > 1, ∀ k ≥ 1, γ ≤ (a (k + 1) : ℝ) / (a k : ℝ) := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Ioi_mem_nhds (by linarith : (η + 1) / 2 < η)))
  let s : Finset ℕ := Finset.Ico 1 (max K 1)
  let f : ℕ → ℝ := fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)
  have hf_gt1 : ∀ k ≥ 1, 1 < f k := fun k hk ↦
    (one_lt_div (Nat.cast_pos.mpr (hpos k hk))).mpr (Nat.cast_lt.mpr (hinc k hk))
  by_cases hs : s.Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := s.exists_min_image f hs
    refine ⟨min ((η + 1) / 2) (f k₀), lt_min (by linarith) (hf_gt1 k₀ (Finset.mem_Ico.mp hk₀).1),
      fun k hk ↦ ?_⟩
    exact if hlt : k < max K 1 then (min_le_right _ _).trans (hmin k (Finset.mem_Ico.mpr ⟨hk, hlt⟩))
      else (min_le_left _ _).trans (le_of_lt (hK k ((le_max_left K 1).trans (not_lt.mp hlt))))
  · refine ⟨(η + 1) / 2, by linarith, fun k hk ↦ le_of_lt (hK k (le_trans ?_ hk))⟩
    by_contra hgt
    exact hs ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, lt_max_of_lt_left (by omega)⟩⟩

private lemma ratio_pow_bounds_of_step_bounds {a : ℕ → ℕ} {L : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hpos : ∀ k ≥ L, 0 < a k)
    (hstep : ∀ k ≥ L, r₁ ≤ (a (k + 1) : ℝ) / (a k : ℝ) ∧ (a (k + 1) : ℝ) / (a k : ℝ) ≤ r₂)
    {i j : ℕ} (hi : L ≤ i) (hij : i ≤ j) :
    r₁ ^ (j - i) ≤ (a j : ℝ) / (a i : ℝ) ∧ (a j : ℝ) / (a i : ℝ) ≤ r₂ ^ (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [Nat.add_sub_cancel_left]; clear hij
  induction d with
  | zero => simp [div_self (ne_of_gt (Nat.cast_pos.mpr (hpos i hi) : (0 : ℝ) < a i))]
  | succ d ih =>
    have hstep_d := hstep (i + d) (by omega)
    have ha_id : (0 : ℝ) < (a (i + d) : ℝ) := Nat.cast_pos.mpr (hpos (i + d) (by omega))
    have ha_i : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (hpos i hi)
    rw [show (a (i + (d + 1)) : ℝ) / (a i : ℝ) =
      ((a (i + d) : ℝ) / (a i : ℝ)) * ((a (i + d + 1) : ℝ) / (a (i + d) : ℝ)) by
      rw [← add_assoc]; field_simp, pow_succ, pow_succ]
    exact ⟨mul_le_mul ih.1 hstep_d.1 hr₁ (div_nonneg (le_of_lt ha_id) (le_of_lt ha_i)),
      mul_le_mul ih.2 hstep_d.2 (div_nonneg (Nat.cast_nonneg _) (le_of_lt ha_id))
        (pow_nonneg (hr₁.trans (hstep_d.1.trans hstep_d.2)) d)⟩

private lemma hadamard_ratio_pow_ge {a : ℕ → ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hpos : ∀ k ≥ 1, 0 < a k) (hgap : ∀ k ≥ 1, γ ≤ (a (k + 1) : ℝ) / (a k : ℝ))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    γ ^ (j - i) * (a i : ℝ) ≤ (a j : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [Nat.add_sub_cancel_left]; clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    have ha_id : (0 : ℝ) < (a (i + d) : ℝ) := Nat.cast_pos.mpr (hpos (i + d) (by omega))
    have hmul : γ * (a (i + d) : ℝ) ≤ (a (i + d + 1) : ℝ) :=
      (le_div_iff₀ ha_id).mp (hgap (i + d) (by omega))
    calc γ ^ (d + 1) * (a i : ℝ) = γ * (γ ^ d * (a i : ℝ)) := by ring
      _ ≤ γ * (a (i + d) : ℝ) := mul_le_mul_of_nonneg_left ih hγ
      _ ≤ (a (i + (d + 1)) : ℝ) := by simpa [add_assoc] using hmul

private lemma abs_sum_ge_eps_mul_min_of_lemma_poly {a : ℕ → ℕ} {m L : ℕ} {η δ ε : ℝ}
    (hηδ : 0 ≤ η - δ)
    (hpoly : ∀ h, (hh1 : 1 ≤ h) → h ≤ m →
      ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh1⟩ = 0 →
        ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin h → ℝ),
            (∀ i j : Fin h, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i|)
    (hpos : ∀ k ≥ L, 0 < a k)
    (hstep : ∀ k ≥ L, η - δ ≤ (a (k + 1) : ℝ) / (a k : ℝ) ∧
      (a (k + 1) : ℝ) / (a k : ℝ) ≤ η + δ)
    {s : Finset ℕ} (hs_ne : s.Nonempty) (hs_card : s.card ≤ m)
    (hs_ge : ∀ k ∈ s, L ≤ k)
    {coeff : ℕ → ℤ} (hcoeff_le : ∀ k ∈ s, |coeff k| ≤ m)
    (hcoeff_ne : ∃ k ∈ s, coeff k ≠ 0) :
    ε * (a (s.min' hs_ne) : ℝ) ≤ |∑ k ∈ s, (coeff k : ℝ) * (a k : ℝ)| := by
  classical
  let h := s.card
  have hh1 : 1 ≤ h := Finset.Nonempty.card_pos hs_ne
  let emb : Fin h ↪o ℕ := s.orderEmbOfFin rfl
  let k₀ : ℕ := emb ⟨0, hh1⟩
  have hzero_le : ∀ j : Fin h, (⟨0, hh1⟩ : Fin h) ≤ j := fun j ↦ Nat.zero_le j.val
  have hk₀_eq : k₀ = s.min' hs_ne := le_antisymm
    (by
      obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin s rfl ▸ Finset.min'_mem s hs_ne :
        s.min' hs_ne ∈ Set.range emb)
      exact hj ▸ emb.monotone (hzero_le j))
    (Finset.min'_le s k₀ (Finset.orderEmbOfFin_mem s rfl ⟨0, hh1⟩))
  have hk₀_ge : L ≤ k₀ := hs_ge k₀ (Finset.orderEmbOfFin_mem s rfl ⟨0, hh1⟩)
  have hak₀_pos : (0 : ℝ) < (a k₀ : ℝ) := Nat.cast_pos.mpr (hpos k₀ hk₀_ge)
  let e : Fin h → ℕ := fun i ↦ emb i - k₀
  let b : Fin h → ℤ := fun i ↦ coeff (emb i)
  let y : Fin h → ℝ := fun i ↦ rootOfRatio ((a (emb i) : ℝ) / (a k₀ : ℝ)) (e i)
  have he_strict : StrictMono e := fun i j hij ↦ by
    have := emb.monotone (hzero_le i); have := emb.strictMono hij
    change emb i - k₀ < emb j - k₀; omega
  have he0 : e ⟨0, hh1⟩ = 0 := Nat.sub_self k₀
  have hy_pow : ∀ i : Fin h, y i ^ e i = (a (emb i) : ℝ) / (a k₀ : ℝ) := fun i ↦ by
    by_cases hei : e i = 0
    · obtain rfl : i = ⟨0, hh1⟩ := he_strict.injective (hei.trans he0.symm)
      simp [y, rootOfRatio, hei, k₀, div_self (ne_of_gt hak₀_pos)]
    · exact rootOfRatio_pow (div_nonneg (Nat.cast_nonneg _) (le_of_lt hak₀_pos)) hei
  have hb_ne : ∃ i : Fin h, b i ≠ 0 := by
    obtain ⟨k, hk_mem, hk_ne⟩ := hcoeff_ne
    obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s rfl ▸ hk_mem : k ∈ Set.range emb)
    exact ⟨i, hk_ne⟩
  have hy_ratio : ∀ i j : Fin h, i < j →
      (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
      y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i) := fun i j hij ↦ by
    rw [hy_pow j, hy_pow i, div_div_div_cancel_right₀ (ne_of_gt hak₀_pos)]
    have hle0 : k₀ ≤ emb i := emb.monotone (hzero_le i)
    have hij' : emb i ≤ emb j := emb.monotone (le_of_lt hij)
    rw [show e j - e i = emb j - emb i by change (emb j - k₀) - (emb i - k₀) = _; omega]
    exact ratio_pow_bounds_of_step_bounds hηδ hpos hstep (hk₀_ge.trans hle0) hij'
  have hlow := hpoly h hh1 hs_card e he_strict he0 b
    (fun i ↦ hcoeff_le (emb i) (Finset.orderEmbOfFin_mem s rfl i)) hb_ne y hy_ratio
  have hsum_eq : ∑ k ∈ s, (coeff k : ℝ) * (a k : ℝ) =
      (a k₀ : ℝ) * ∑ i : Fin h, (b i : ℝ) * y i ^ e i := by
    rw [Finset.mul_sum, show ∑ k ∈ s, (coeff k : ℝ) * (a k : ℝ) =
        ∑ i : Fin h, (coeff (emb i) : ℝ) * (a (emb i) : ℝ) from
      (Finset.sum_bij (fun i _ ↦ emb i) (fun i _ ↦ Finset.orderEmbOfFin_mem s rfl i)
        (fun _ _ _ _ h12 ↦ emb.injective h12)
        (fun k hk ↦ by
          obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin s rfl ▸ hk : k ∈ Set.range emb)
          exact ⟨i, Finset.mem_univ i, hi⟩) (fun _ _ ↦ rfl)).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy_pow i]; simp only [b]; have : (a k₀ : ℝ) ≠ 0 := ne_of_gt hak₀_pos; field_simp
  rw [hsum_eq, abs_mul, abs_of_pos hak₀_pos, ← hk₀_eq, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hlow (le_of_lt hak₀_pos)

private lemma emb_sub_le_mul_of_step_le {d c : ℕ} (emb : Fin d ↪o ℕ) {p q : ℕ}
    (hpq : p ≤ q) (hq : q < d)
    (hgap : ∀ t : ℕ, ∀ ht : t + 1 < d, p ≤ t → t < q → emb ⟨t + 1, ht⟩ - emb ⟨t, by omega⟩ ≤ c) :
    emb ⟨q, hq⟩ - emb ⟨p, by omega⟩ ≤ c * (q - p) := by
  have haux : ∀ k (hk : p + k < d),
      (∀ t : ℕ, ∀ ht : t + 1 < d, p ≤ t → t < p + k → emb ⟨t + 1, ht⟩ - emb ⟨t, by omega⟩ ≤ c) →
      emb ⟨p + k, hk⟩ - emb ⟨p, by omega⟩ ≤ c * k := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro hk hg_all
      have hprev := ih (by omega) fun t ht h1 h2 ↦ hg_all t ht h1 (by omega)
      have hg := hg_all (p + k) (by omega) (by omega) (by omega)
      have := emb.monotone (show ⟨p, by omega⟩ ≤ (⟨p + k, by omega⟩ : Fin d) by
        change p ≤ p + k; omega)
      have := emb.monotone (show ⟨p + k, by omega⟩ ≤ (⟨p + k + 1, by omega⟩ : Fin d) by
        change p + k ≤ p + k + 1; omega)
      rw [show (⟨p + (k + 1), hk⟩ : Fin d) = ⟨p + k + 1, by omega⟩ from
        Fin.ext (by change p + (k + 1) = p + k + 1; omega)]
      calc emb ⟨p + k + 1, by omega⟩ - emb ⟨p, by omega⟩
          = (emb ⟨p + k + 1, by omega⟩ - emb ⟨p + k, by omega⟩) +
            (emb ⟨p + k, by omega⟩ - emb ⟨p, by omega⟩) := by omega
        _ ≤ c + c * k := add_le_add hg hprev
        _ = c * (k + 1) := by ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [Nat.add_sub_cancel_left]; exact haux k hq hgap

private lemma abs_fiber_sum_le_card {u : ℕ} (k : Fin u → ℕ) (ε : Fin u → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : ℕ) :
    |∑ i ∈ Finset.univ.filter (fun i ↦ k i = x), ε i| ≤
      ((Finset.univ.filter (fun i ↦ k i = x)).card : ℤ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℤ)) fun i _ ↦ by
      rcases hε i with h | h <;> simp [h]).trans (by simp))

private lemma sum_card_fiber_eq_fin {u : ℕ} (k : Fin u → ℕ) {s : Finset ℕ}
    (hsub : ∀ i : Fin u, k i ∈ s) :
    ∑ x ∈ s, (Finset.univ.filter (fun i ↦ k i = x)).card = u := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := s) (g := k)
  rw [show Finset.univ.filter (fun i ↦ k i ∈ s) = Finset.univ by ext i; simp [hsub i],
    Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma sum_grouped_eq {u : ℕ} (a : ℕ → ℕ) (k : Fin u → ℕ) (ε : Fin u → ℤ) :
    ∑ x ∈ Finset.univ.image k,
      (∑ i ∈ Finset.univ.filter (fun i ↦ k i = x), ε i) * (a x : ℤ) =
    ∑ i : Fin u, ε i * (a (k i) : ℤ) := by
  have hcongr : ∑ x ∈ Finset.univ.image k,
      (∑ i ∈ Finset.univ.filter (fun i ↦ k i = x), ε i) * (a x : ℤ) =
      ∑ x ∈ Finset.univ.image k,
        ∑ i ∈ Finset.univ.filter (fun i ↦ k i = x), ε i * (a (k i) : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  exact hcongr.trans (Finset.sum_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_image_of_mem k (Finset.mem_univ i)) _)

private lemma mono_of_step_lt {a : ℕ → ℕ} (hinc : ∀ k ≥ 1, a k < a (k + 1))
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) : a n₁ ≤ a n₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction t with
  | zero => simp
  | succ t iht => exact le_trans iht (le_of_lt (hinc (n₁ + t) (by omega)))

private lemma no_nonzero_support_zero_sum {a : ℕ → ℕ} {m L c : ℕ} (hm1 : 1 ≤ m)
    {η δ ε γ : ℝ} (hε_pos : 0 < ε) (hηδ_nonneg : 0 ≤ η - δ) (hγ1 : 1 < γ)
    (hc_mul : 2 * (m : ℝ) ≤ ε * γ ^ c)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hγ_gap : ∀ k ≥ 1, γ ≤ (a (k + 1) : ℝ) / (a k : ℝ))
    (hpos_L : ∀ k ≥ L, 0 < a k)
    (hstep : ∀ k ≥ L, η - δ ≤ (a (k + 1) : ℝ) / (a k : ℝ) ∧
      (a (k + 1) : ℝ) / (a k : ℝ) ≤ η + δ)
    (hpoly : ∀ h, (hh1 : 1 ≤ h) → h ≤ m →
      ∀ (e : Fin h → ℕ), StrictMono e → e ⟨0, hh1⟩ = 0 →
        ∀ (b : Fin h → ℤ), (∀ i, |b i| ≤ m) → (∃ i, b i ≠ 0) →
          ∀ (y : Fin h → ℝ),
            (∀ i j : Fin h, i < j →
              (η - δ) ^ (e j - e i) ≤ y j ^ e j / y i ^ e i ∧
              y j ^ e j / y i ^ e i ≤ (η + δ) ^ (e j - e i)) →
            ε ≤ |∑ i : Fin h, (b i : ℝ) * y i ^ e i|)
    {s_nz : Finset ℕ} {coeff : ℕ → ℤ}
    (hsnz_nz : ∀ x ∈ s_nz, coeff x ≠ 0)
    (hsnz_card : s_nz.card ≤ m) (hsnz_ge1 : ∀ x ∈ s_nz, 1 ≤ x)
    (hsum_abs : ∑ x ∈ s_nz, |coeff x| ≤ (m : ℤ))
    (hsum_zero : ∑ x ∈ s_nz, coeff x * (a x : ℤ) = 0)
    {x_hi : ℕ} (hx_hi : x_hi ∈ s_nz) (hx_hi_gt : L + c * m < x_hi) : False := by
  classical
  have hcoeff_le : ∀ x ∈ s_nz, |coeff x| ≤ m := fun x hx ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hx).trans hsum_abs
  have hsnz_ne : s_nz.Nonempty := ⟨x_hi, hx_hi⟩
  let d := s_nz.card
  let emb : Fin d ↪o ℕ := s_nz.orderEmbOfFin rfl
  have hd_pos : 1 ≤ d := Finset.Nonempty.card_pos hsnz_ne
  obtain ⟨i_hi, hi_hi⟩ := (Finset.range_orderEmbOfFin s_nz rfl ▸ hx_hi : x_hi ∈ Set.range emb)
  have hmax_gt : L + c * m < emb ⟨d - 1, by omega⟩ :=
    lt_of_lt_of_le hx_hi_gt (hi_hi ▸ emb.monotone (by change i_hi.val ≤ d - 1; omega))
  let gaps : Finset (Fin d) :=
    Finset.univ.filter fun r ↦ ∃ hr : r.val + 1 < d, c < emb ⟨r.val + 1, hr⟩ - emb r
  by_cases hgaps : gaps.Nonempty
  · let r_max : Fin d := gaps.max' hgaps
    obtain ⟨hr_lt, hgap_gt⟩ := (Finset.mem_filter.mp (Finset.max'_mem gaps hgaps)).2
    let head : Finset ℕ := s_nz.filter fun x ↦ x ≤ emb r_max
    let tail : Finset ℕ := s_nz.filter fun x ↦ emb ⟨r_max.val + 1, hr_lt⟩ ≤ x
    have hht_disj : Disjoint head tail := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
      have hlt_r : r_max < ⟨r_max.val + 1, hr_lt⟩ := Nat.lt_succ_self r_max.val
      have := emb.strictMono hlt_r; omega
    have hht_union : head ∪ tail = s_nz := by
      ext x; simp only [head, tail, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s_nz rfl ▸ hx : x ∈ Set.range emb)
      exact if hi : i.val ≤ r_max.val then Or.inl ⟨hx, emb.monotone hi⟩
        else Or.inr ⟨hx, emb.monotone (by change r_max.val + 1 ≤ i.val; omega)⟩
    have htail_dist : emb ⟨d - 1, by omega⟩ - emb ⟨r_max.val + 1, hr_lt⟩ ≤
        c * (d - 1 - (r_max.val + 1)) := by
      refine emb_sub_le_mul_of_step_le emb (by omega) (by omega) fun t ht h1 _ ↦ ?_
      by_contra hbig
      have hmem_t : (⟨t, by omega⟩ : Fin d) ∈ gaps :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, not_le.mp hbig⟩
      exact absurd (Finset.le_max' gaps _ hmem_t) (not_le.mpr (show r_max.val < t by omega))
    have htail_min_ge_L : L ≤ emb ⟨r_max.val + 1, hr_lt⟩ := by
      have h1 : d - 1 - (r_max.val + 1) ≤ m := by omega
      have h2 := htail_dist.trans (Nat.mul_le_mul_left c h1); omega
    have htail_mem_min : emb ⟨r_max.val + 1, hr_lt⟩ ∈ tail :=
      Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s_nz rfl _, le_rfl⟩
    have htail_ne : tail.Nonempty := ⟨_, htail_mem_min⟩
    have htail_low : ε * (a (emb ⟨r_max.val + 1, hr_lt⟩) : ℝ) ≤
        |∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)| := by
      rw [← le_antisymm (Finset.min'_le tail _ htail_mem_min)
        (Finset.mem_filter.mp (Finset.min'_mem tail htail_ne)).2]
      exact abs_sum_ge_eps_mul_min_of_lemma_poly hηδ_nonneg hpoly hpos_L hstep htail_ne
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans hsnz_card)
        (fun x hx ↦ htail_min_ge_L.trans (Finset.mem_filter.mp hx).2)
        (fun x hx ↦ hcoeff_le x (Finset.filter_subset _ _ hx))
        ⟨_, htail_mem_min, hsnz_nz _ (Finset.orderEmbOfFin_mem s_nz rfl _)⟩
    have hhead_le : |∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)| ≤
        (m : ℝ) * (a (emb r_max) : ℝ) := by
      have hsum_abs_head : ∑ x ∈ head, |(coeff x : ℝ)| ≤ (m : ℝ) := by
        exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ abs_nonneg _)).trans hsum_abs
      calc |∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)|
            ≤ ∑ x ∈ head, |(coeff x : ℝ) * (a x : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ head, |(coeff x : ℝ)| * (a (emb r_max) : ℝ) := Finset.sum_le_sum fun x hx ↦ by
            have hax_nn : (0 : ℝ) ≤ (a x : ℝ) := Nat.cast_nonneg (a x)
            rw [abs_mul, abs_of_nonneg hax_nn]
            have ha_le : (a x : ℝ) ≤ (a (emb r_max) : ℝ) := by
              exact_mod_cast mono_of_step_lt hinc
                (hsnz_ge1 x (Finset.filter_subset _ _ hx)) (Finset.mem_filter.mp hx).2
            exact mul_le_mul_of_nonneg_left ha_le (abs_nonneg _)
        _ = (∑ x ∈ head, |(coeff x : ℝ)|) * (a (emb r_max) : ℝ) := by rw [← Finset.sum_mul]
        _ ≤ (m : ℝ) * (a (emb r_max) : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_abs_head (Nat.cast_nonneg _)
    have hr_ge1 : 1 ≤ emb r_max := hsnz_ge1 _ (Finset.orderEmbOfFin_mem s_nz rfl r_max)
    have hgap_le_a : γ ^ c * (a (emb r_max) : ℝ) ≤ (a (emb ⟨r_max.val + 1, hr_lt⟩) : ℝ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hγ1) (le_of_lt hgap_gt))
        (Nat.cast_nonneg _)).trans
        (hadamard_ratio_pow_ge (by linarith) hpos hγ_gap hr_ge1
          (emb.monotone (Nat.le_succ r_max.val)))
    have ha_pos : (0 : ℝ) < (a (emb r_max) : ℝ) := Nat.cast_pos.mpr (hpos _ hr_ge1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have htail_gt_head : |∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)| <
        |∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)| :=
      calc |∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)|
            ≤ (m : ℝ) * (a (emb r_max) : ℝ) := hhead_le
        _ < (2 * (m : ℝ)) * (a (emb r_max) : ℝ) := by nlinarith
        _ ≤ (ε * γ ^ c) * (a (emb r_max) : ℝ) :=
          mul_le_mul_of_nonneg_right hc_mul (le_of_lt ha_pos)
        _ = ε * (γ ^ c * (a (emb r_max) : ℝ)) := by ring
        _ ≤ ε * (a (emb ⟨r_max.val + 1, hr_lt⟩) : ℝ) :=
          mul_le_mul_of_nonneg_left hgap_le_a (le_of_lt hε_pos)
        _ ≤ |∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)| := htail_low
    have hsum_R : (∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)) +
        (∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)) = 0 := by
      have h0 : ∑ x ∈ s_nz, (coeff x : ℝ) * (a x : ℝ) = 0 := by exact_mod_cast hsum_zero
      rwa [← hht_union, Finset.sum_union hht_disj] at h0
    have heq_abs : |∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ)| =
        |∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)| := by
      rw [show ∑ x ∈ head, (coeff x : ℝ) * (a x : ℝ) =
        -(∑ x ∈ tail, (coeff x : ℝ) * (a x : ℝ)) by linarith, abs_neg]
    linarith
  · have hs_dist : emb ⟨d - 1, by omega⟩ - emb ⟨0, hd_pos⟩ ≤ c * (d - 1) := by
      refine emb_sub_le_mul_of_step_le emb (Nat.zero_le _) (by omega) fun t ht _ _ ↦ ?_
      by_contra hbig
      exact hgaps ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, not_le.mp hbig⟩⟩
    have hmin_ge_L : L ≤ emb ⟨0, hd_pos⟩ := by
      have h2 := hs_dist.trans (Nat.mul_le_mul_left c (show d - 1 ≤ m by omega)); omega
    have hsnz_ge_L : ∀ x ∈ s_nz, L ≤ x := fun x hx ↦ by
      obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s_nz rfl ▸ hx : x ∈ Set.range emb)
      exact hmin_ge_L.trans (emb.monotone (Nat.zero_le i.val))
    have hlow := abs_sum_ge_eps_mul_min_of_lemma_poly hηδ_nonneg hpoly hpos_L hstep
      hsnz_ne hsnz_card hsnz_ge_L hcoeff_le ⟨x_hi, hx_hi, hsnz_nz x_hi hx_hi⟩
    have h0 : ∑ x ∈ s_nz, (coeff x : ℝ) * (a x : ℝ) = 0 := by exact_mod_cast hsum_zero
    rw [h0, abs_zero] at hlow
    have ha_pos : (0 : ℝ) < (a (s_nz.min' hsnz_ne) : ℝ) :=
      Nat.cast_pos.mpr (hpos_L _ (hsnz_ge_L _ (Finset.min'_mem s_nz hsnz_ne)))
    linarith [mul_pos hε_pos ha_pos]

private lemma filter_eq_empty_of_notMem_image {u : ℕ} (k : Fin u → ℕ) {x : ℕ}
    (hx : x ∉ Finset.univ.image k) : Finset.univ.filter (fun i ↦ k i = x) = ∅ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact fun heq ↦ hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)

/-- Simultaneous Diophantine split-independence and triviality-in-the-tail threshold for a strictly
increasing positive integer sequence with transcendental ratio limit `η > 1`.

For every `m : ℕ`, there exists `ℓ ≥ 1` such that:
1. (No irreducible mixed solutions across `ℓ`) For all `u v : ℕ` with `u + v ≤ m`, all index tuples
   `k₁ : Fin u → ℕ` in `[1, ℓ]` and `k₂ : Fin v → ℕ` in `(ℓ, ∞)`, and all sign choices
   `ε₁ : Fin u → ℤ`, `ε₂ : Fin v → ℤ` in `{-1, 1}`, if
   `∑ i, ε₁ i * a (k₁ i) + ∑ j, ε₂ j * a (k₂ j) = 0`, then both partial sums vanish individually.
2. (Only index-wise cancelling solutions above `ℓ`) For all `u ≤ m`, all `k : Fin u → ℕ` strictly
   above `ℓ`, and all signs `ε : Fin u → ℤ` in `{-1, 1}`, if `∑ i, ε i * a (k i) = 0`, then
   `∑ i ∈ univ.filter (fun i ↦ k i = j), ε i = 0` for every `j : ℕ`. -/
theorem exists_cutoff_diophantine_split_and_trivial {a : ℕ → ℕ} {η : ℝ} (hη1 : 1 < η)
    (hη : Transcendental ℤ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1,
      (∀ (u v : ℕ), u + v ≤ m →
        ∀ (k₁ : Fin u → ℕ) (k₂ : Fin v → ℕ),
          (∀ i, 1 ≤ k₁ i ∧ k₁ i ≤ ℓ) → (∀ j, ℓ < k₂ j) →
          ∀ (ε₁ : Fin u → ℤ) (ε₂ : Fin v → ℤ),
            (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) → (∀ j, ε₂ j = 1 ∨ ε₂ j = -1) →
            ∑ i : Fin u, ε₁ i * (a (k₁ i) : ℤ) + ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) = 0 →
            ∑ i : Fin u, ε₁ i * (a (k₁ i) : ℤ) = 0 ∧
              ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) = 0) ∧
      (∀ (u : ℕ), u ≤ m →
        ∀ (k : Fin u → ℕ), (∀ i, ℓ < k i) →
          ∀ (ε : Fin u → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
            ∑ i : Fin u, ε i * (a (k i) : ℤ) = 0 →
            ∀ j : ℕ, ∑ i ∈ Finset.univ.filter (fun i ↦ k i = j), ε i = 0) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; refine ⟨1, le_rfl, ?_, ?_⟩
    · intro u v huv _ _ _ _ _ _ _ _ _; obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := ⟨by omega, by omega⟩
      simp
    · intro u hu
      obtain rfl : u = 0 := by omega
      simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  obtain ⟨δ, hδ_pos, ε, hε_pos, hδ_half, hpoly⟩ := exists_uniform_poly_constants m m hη1 hη
  have hηδ_nonneg : 0 ≤ η - δ := by linarith
  obtain ⟨γ, hγ1, hγ_gap⟩ := exists_hadamard_ratio_of_strictMono_tendsto hη1 hpos hinc hlim
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (2 * (m : ℝ)) / ε ≤ γ ^ c := by
    obtain ⟨c, hc⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hγ1)
      ((2 * (m : ℝ)) / ε)
    exact ⟨c, hc c le_rfl⟩
  have hc_mul : 2 * (m : ℝ) ≤ ε * γ ^ c := by
    have := mul_le_mul_of_nonneg_left hc (le_of_lt hε_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε_pos)] at this
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Icc_mem_nhds (by linarith : η - δ < η) (by linarith : η < η + δ)))
  let L : ℕ := max K 1
  have hstep : ∀ k ≥ L, η - δ ≤ (a (k + 1) : ℝ) / (a k : ℝ) ∧
      (a (k + 1) : ℝ) / (a k : ℝ) ≤ η + δ := fun k hk ↦ hK k ((le_max_left K 1).trans hk)
  have hpos_L : ∀ k ≥ L, 0 < a k := fun k hk ↦ hpos k ((le_max_right K 1).trans hk)
  let ℓ : ℕ := L + c * m
  refine ⟨ℓ, by omega, ?_, ?_⟩
  · intro u v huv k₁ k₂ hk₁ hk₂ ε₁ ε₂ hε₁ hε₂ hsum_zero
    suffices h2 : ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) = 0 by exact ⟨by linarith, h2⟩
    by_contra h2_ne
    let s₁ : Finset ℕ := Finset.univ.image k₁
    let s₂ : Finset ℕ := Finset.univ.image k₂
    have hs_disj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j, _, _⟩ := Finset.mem_image.mp hx₂
      have := hk₁ i; have := hk₂ j; omega
    let s : Finset ℕ := s₁ ∪ s₂
    let coeff : ℕ → ℤ := fun x ↦
      (∑ i ∈ Finset.univ.filter (fun i ↦ k₁ i = x), ε₁ i) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ k₂ j = x), ε₂ j)
    have hsum_coeff_s₂ : ∑ x ∈ s₂, coeff x * (a x : ℤ) = ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) := by
      have hcongr : ∑ x ∈ s₂, coeff x * (a x : ℤ) =
          ∑ x ∈ s₂, (∑ j ∈ Finset.univ.filter (fun j ↦ k₂ j = x), ε₂ j) * (a x : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [coeff, filter_eq_empty_of_notMem_image k₁ (Finset.disjoint_right.mp hs_disj hx)]
      exact hcongr.trans (sum_grouped_eq a k₂ ε₂)
    have hsum_coeff_s₁ : ∑ x ∈ s₁, coeff x * (a x : ℤ) = ∑ i : Fin u, ε₁ i * (a (k₁ i) : ℤ) := by
      have hcongr : ∑ x ∈ s₁, coeff x * (a x : ℤ) =
          ∑ x ∈ s₁, (∑ i ∈ Finset.univ.filter (fun i ↦ k₁ i = x), ε₁ i) * (a x : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [coeff, filter_eq_empty_of_notMem_image k₂ (Finset.disjoint_left.mp hs_disj hx)]
      exact hcongr.trans (sum_grouped_eq a k₁ ε₁)
    have hsum_abs_s : ∑ x ∈ s, |coeff x| ≤ (m : ℤ) := by
      calc ∑ x ∈ s, |coeff x|
            ≤ ∑ x ∈ s, (((Finset.univ.filter (fun i ↦ k₁ i = x)).card : ℤ) +
                ((Finset.univ.filter (fun j ↦ k₂ j = x)).card : ℤ)) :=
          Finset.sum_le_sum fun x _ ↦ (abs_add_le _ _).trans
            (add_le_add (abs_fiber_sum_le_card k₁ ε₁ hε₁ x) (abs_fiber_sum_le_card k₂ ε₂ hε₂ x))
        _ = ((∑ x ∈ s, (Finset.univ.filter (fun i ↦ k₁ i = x)).card : ℕ) : ℤ) +
            ((∑ x ∈ s, (Finset.univ.filter (fun j ↦ k₂ j = x)).card : ℕ) : ℤ) := by
          rw [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
        _ = (u : ℤ) + (v : ℤ) := by
          rw [sum_card_fiber_eq_fin k₁
                (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem k₁ (Finset.mem_univ i))),
              sum_card_fiber_eq_fin k₂
                (fun j ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem k₂ (Finset.mem_univ j)))]
        _ ≤ (m : ℤ) := by exact_mod_cast huv
    have hs₂_coeff_ne : ∃ x ∈ s₂, coeff x ≠ 0 := by
      by_contra hall; push Not at hall
      exact h2_ne (hsum_coeff_s₂ ▸ Finset.sum_eq_zero fun x hx ↦ by rw [hall x hx, zero_mul])
    obtain ⟨x_hi, hx_hi_mem, hx_hi_ne⟩ := hs₂_coeff_ne
    obtain ⟨j_hi, _, rfl⟩ := Finset.mem_image.mp hx_hi_mem
    have hs_card : s.card ≤ m :=
      (Finset.card_union_of_disjoint hs_disj).trans_le
        ((add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))).trans huv)
    let s_nz : Finset ℕ := s.filter fun x ↦ coeff x ≠ 0
    have hsum_snz_zero : ∑ x ∈ s_nz, coeff x * (a x : ℤ) = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot ↦ by
        have hcz : coeff x = 0 := by by_contra hne; exact hxnot (Finset.mem_filter.mpr ⟨hx, hne⟩)
        rw [hcz, zero_mul]]
      rw [Finset.sum_union hs_disj, hsum_coeff_s₁, hsum_coeff_s₂, hsum_zero]
    exact no_nonzero_support_zero_sum hm1 hε_pos hηδ_nonneg hγ1 hc_mul hpos hinc hγ_gap
      hpos_L hstep hpoly (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hs_card)
      (fun x hx ↦ by
        rcases Finset.mem_union.mp (Finset.filter_subset _ _ hx) with hx₁ | hx₂
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁; exact (hk₁ i).1
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx₂; have := hk₂ j; omega)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ abs_nonneg _)).trans hsum_abs_s)
      hsum_snz_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx_hi_mem, hx_hi_ne⟩) (hk₂ j_hi)
  · intro u hu k hk ε' hε' hsum_zero j
    by_contra hj_ne
    let s : Finset ℕ := Finset.univ.image k
    let coeff : ℕ → ℤ := fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ k i = x), ε' i
    have hj_mem : j ∈ s := by
      by_contra hnot; exact hj_ne (by simp [filter_eq_empty_of_notMem_image k hnot])
    have hs_ne : s.Nonempty := ⟨j, hj_mem⟩
    have hs_ge_L : ∀ x ∈ s, L ≤ x := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; have := hk i; omega
    have hcoeff_le : ∀ x ∈ s, |coeff x| ≤ m := fun x _ ↦ by
      have hcard : (Finset.univ.filter (fun i ↦ k i = x)).card ≤ u :=
        (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      exact (abs_fiber_sum_le_card k ε' hε' x).trans ((by exact_mod_cast hcard : _ ≤ (u : ℤ)).trans
        (by exact_mod_cast hu))
    have hlow := abs_sum_ge_eps_mul_min_of_lemma_poly hηδ_nonneg hpoly hpos_L hstep
      hs_ne ((Finset.card_image_le.trans (by simp)).trans hu) hs_ge_L hcoeff_le ⟨j, hj_mem, hj_ne⟩
    have h0 : ∑ x ∈ s, (coeff x : ℝ) * (a x : ℝ) = 0 := by
      exact_mod_cast (sum_grouped_eq a k ε').trans hsum_zero
    rw [h0, abs_zero] at hlow
    linarith [mul_pos hε_pos (Nat.cast_pos.mpr (hpos_L _ (hs_ge_L _ (Finset.min'_mem s hs_ne))))]

/-- Version of `exists_cutoff_diophantine_split_and_trivial` assuming `Transcendental ℚ η`. -/
theorem exists_cutoff_diophantine_split_and_trivial_of_transcendental_rat {a : ℕ → ℕ} {η : ℝ}
    (hη1 : 1 < η) (hη : Transcendental ℚ η)
    (hpos : ∀ k ≥ 1, 0 < a k) (hinc : ∀ k ≥ 1, a k < a (k + 1))
    (hlim : Tendsto (fun k ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 η)) (m : ℕ) :
    ∃ ℓ ≥ 1,
      (∀ (u v : ℕ), u + v ≤ m →
        ∀ (k₁ : Fin u → ℕ) (k₂ : Fin v → ℕ),
          (∀ i, 1 ≤ k₁ i ∧ k₁ i ≤ ℓ) → (∀ j, ℓ < k₂ j) →
          ∀ (ε₁ : Fin u → ℤ) (ε₂ : Fin v → ℤ),
            (∀ i, ε₁ i = 1 ∨ ε₁ i = -1) → (∀ j, ε₂ j = 1 ∨ ε₂ j = -1) →
            ∑ i : Fin u, ε₁ i * (a (k₁ i) : ℤ) + ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) = 0 →
            ∑ i : Fin u, ε₁ i * (a (k₁ i) : ℤ) = 0 ∧
              ∑ j : Fin v, ε₂ j * (a (k₂ j) : ℤ) = 0) ∧
      (∀ (u : ℕ), u ≤ m →
        ∀ (k : Fin u → ℕ), (∀ i, ℓ < k i) →
          ∀ (ε : Fin u → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
            ∑ i : Fin u, ε i * (a (k i) : ℤ) = 0 →
            ∀ j : ℕ, ∑ i ∈ Finset.univ.filter (fun i ↦ k i = j), ε i = 0) :=
  exists_cutoff_diophantine_split_and_trivial hη1
    (hη.restrictScalars (algebraMap ℤ ℚ).injective_int) hpos hinc hlim m

end Papers.arxiv_2512_15501

end
