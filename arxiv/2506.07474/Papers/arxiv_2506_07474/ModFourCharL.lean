module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The Odd Dirichlet Character Modulo 4 and $L(1, \chi) = \pi / 4$

This module defines the nontrivial odd Dirichlet character $\chi$ modulo $4$ appearing in Section 2
of Sudhir Pujahari and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of scattering
geodesics on modular surface"* (`arXiv:2506.07474`), and establishes the special value
$L(1, \chi) = \pi / 4$ via Abel's summation-by-parts theorem applied to the Leibniz series.

## Main declarations

- `Papers.arxiv_2506_07474.modFourChar`,
  `Papers.arxiv_2506_07474.modFourChar_natCast`,
  `Papers.arxiv_2506_07474.modFourChar_ne_one`,
  `Papers.arxiv_2506_07474.modFourChar_odd`
- `Papers.arxiv_2506_07474.LFunction_modFourChar_one`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Section 2 (lines 395–413): definition of the non-principal character $\chi \pmod 4$ and its
special value $L(1, \chi) = \pi / 4$ entering the constant $C = \frac{9}{4\pi} G(1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07474

open Filter
open scoped Topology

/-! ### Odd Dirichlet Character Modulo 4 and $L(1, \chi) = \pi / 4$ -/

/-- The unique odd Dirichlet character $\chi$ modulo $4$. -/
noncomputable def modFourChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `modFourChar`. -/
lemma modFourChar_def :
    modFourChar = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
  rfl

/-- Explicit values of `modFourChar` on natural numbers. -/
lemma modFourChar_natCast (n : ℕ) :
    modFourChar n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [modFourChar_def]
  change ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

/-- `modFourChar` is nontrivial ($\chi \neq 1$). -/
lemma modFourChar_ne_one : modFourChar ≠ 1 := by
  intro h
  have h3 : modFourChar (3 : ℕ) = (1 : DirichletCharacter ℂ 4) (3 : ℕ) := by rw [h]
  have hunit : IsUnit ((3 : ℕ) : ZMod 4) := by
    rw [ZMod.isUnit_iff_coprime]
    decide
  rw [MulChar.one_apply hunit, modFourChar_natCast] at h3
  norm_num at h3

/-- `modFourChar` is odd ($\chi(-1) = -1$). -/
lemma modFourChar_odd : modFourChar.Odd := by
  rw [DirichletCharacter.Odd, modFourChar_def]
  change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  have h3 : (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
  rw [h3, ZMod.χ₄_nat_three_mod_four (by decide)]
  norm_num

private lemma modFourChar_tsum_odd {σ : ℝ} (hσ : 1 < σ) :
    (DirichletCharacter.LFunction modFourChar (σ : ℂ)).re =
      ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries modFourChar hs, LSeries]
  have hsum : Summable (LSeries.term (modFourChar ·) (σ : ℂ)) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re modFourChar hs
  have hre : (∑' n : ℕ, LSeries.term (modFourChar ·) (σ : ℂ) n).re =
      ∑' n : ℕ, (LSeries.term (modFourChar ·) (σ : ℂ) n).re :=
    Complex.re_tsum hsum
  rw [hre]
  have hsup : Function.support (fun n : ℕ ↦ (LSeries.term (modFourChar ·) (σ : ℂ) n).re) ⊆
      Set.range (fun k : ℕ ↦ 2 * k + 1) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero] at hn
    · rw [LSeries.term_of_ne_zero hn0, modFourChar_natCast] at hn
      by_cases hn2 : n % 2 = 0
      · simp [hn2] at hn
      · refine ⟨n / 2, ?_⟩
        dsimp only
        omega
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    dsimp only at hab
    omega
  rw [← hinj.tsum_eq hsup]
  refine tsum_congr fun k ↦ ?_
  have hk_ne : 2 * k + 1 ≠ 0 := by omega
  have hmod2 : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hk_ne, modFourChar_natCast]
  simp only [hmod2, ↓reduceIte]
  have hcpow : (((2 * k + 1 : ℕ) : ℂ) ^ (σ : ℂ)) =
      ((((2 * k + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_natCast] using
      (Complex.ofReal_cpow (Nat.cast_nonneg (2 * k + 1)) σ).symm
  rw [hcpow]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod4 : (2 * (m + m) + 1) % 4 = 1 := by omega
    have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp [hmod4, hpow]
  · have hmod4 : (2 * (2 * m + 1) + 1) % 4 ≠ 1 := by omega
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [hmod4, hpow, neg_div]

private lemma tendsto_leibniz_dirichlet_real :
    Filter.Tendsto
      (fun σ : ℝ ↦ ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (2 * k + 1 : ℝ)
  let A : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, a i
  have hA_lim : Filter.Tendsto A Filter.atTop (𝓝 (Real.pi / 4)) := by
    simpa [A, a] using Real.tendsto_sum_pi_div_four
  have hA_bdd : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |A n - Real.pi / 4| ≤ M := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hA_lim 1 zero_lt_one
    let M0 : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      (fun n ↦ |A n - Real.pi / 4|)
    refine ⟨max 1 M0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n ≤ K
    · exact le_trans (Finset.le_sup' (fun i ↦ |A i - Real.pi / 4|)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    · have hlt := hK n (by omega)
      rw [Real.dist_eq] at hlt
      exact le_trans hlt.le (le_max_left _ _)
  rcases hA_bdd with ⟨M, hM_pos, hM⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hA_lim (ε / 2) (half_pos hε)
  have hK_cont : Continuous (fun σ : ℝ ↦ (1 : ℝ) - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) := by
    refine continuous_const.sub ?_
    have hpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * K + 1)
    exact continuous_const.rpow (continuous_const.sub continuous_id) (fun _ ↦ Or.inl hpos.ne')
  have hK_val : (1 : ℝ) - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ)) = 0 := by simp
  have hK_tend : Filter.Tendsto
      (fun σ : ℝ ↦ M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have := (hK_cont.tendsto 1).const_mul M
    rw [hK_val, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hK_tend) (ε / 2) (half_pos hε)] with σ hσ1 hσ_small
  have hσ : (1 : ℝ) < σ := hσ1
  let b : ℕ → ℝ := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) ^ (1 - σ)
  have hb0 : b 0 = 1 := by simp [b]
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    dsimp [b]
    positivity
  have hb_anti : Antitone b := by
    intro i j hij
    dsimp [b]
    have hi_pos : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * i + 1)
    have hij' : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * j + 1)
    exact Real.rpow_le_rpow_of_nonpos hi_pos hij' (by linarith)
  have hb_lim : Filter.Tendsto b Filter.atTop (𝓝 0) := by
    have hpos_exp : 0 < σ - 1 := by linarith
    have hlin :
        Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro c
      obtain ⟨N, hN⟩ := exists_nat_gt c
      refine ⟨N, fun n hn ↦ le_trans hN.le (by exact_mod_cast (by omega : N ≤ 2 * n + 1))⟩
    have hrpow : Filter.Tendsto (fun y : ℝ ↦ y ^ (-(σ - 1))) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hpos_exp
    refine (hrpow.comp hlin).congr fun k ↦ ?_
    dsimp [Function.comp_def, b]
    congr 1
    ring
  have hterm_eq : ∀ k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ = a k * b k := by
    intro k
    dsimp [a, b]
    have hk_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * k + 1)
    have hk_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
    rw [Real.rpow_sub hk_pos, Real.rpow_one]
    push_cast
    field_simp
  have hsum_series : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ) := by
    have hpow : Summable (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ σ) := by
      have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹) :=
        Real.summable_nat_rpow_inv.mpr hσ
      refine (hnat.comp_injective (i := fun k : ℕ ↦ 2 * k + 1)
        (fun a b hab ↦ by change 2 * a + 1 = 2 * b + 1 at hab; omega)).of_nonneg_of_le
        (fun k ↦ by positivity) (fun k ↦ ?_)
      simp [one_div]
    refine hpow.of_norm_bounded (fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hparts : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, a k * b k) - Real.pi / 4 =
        (A n - Real.pi / 4) * b (n - 1) +
        ∑ i ∈ Finset.range (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)) := by
    intro n hn1
    have hby := Finset.sum_range_by_parts' a b n
    simp only [smul_eq_mul] at hby
    have hsum1 : ∑ i ∈ Finset.range (n - 1), (b i - b (i + 1)) = b 0 - b (n - 1) :=
      Finset.sum_range_sub' b (n - 1)
    have hpi : Real.pi / 4 = (Real.pi / 4) * b (n - 1) +
        ∑ i ∈ Finset.range (n - 1), (Real.pi / 4) * (b i - b (i + 1)) := by
      rw [← Finset.mul_sum, hsum1, hb0]
      ring
    have hA_eq : ∑ i ∈ Finset.range n, a i = A n := rfl
    have hA_eq' : ∀ i : ℕ, ∑ j ∈ Finset.range (i + 1), a j = A (i + 1) := fun _ ↦ rfl
    have hby' : ∑ k ∈ Finset.range n, a k * b k =
        A n * b (n - 1) +
          ∑ i ∈ Finset.range (n - 1), A (i + 1) * (b i - b (i + 1)) := by
      rw [hby, hA_eq]
      simp_rw [hA_eq']
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hby']
    nth_rw 1 [hpi]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hbound : ∀ n : ℕ, K + 1 ≤ n →
      |(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ) - Real.pi / 4| ≤
        |A n - Real.pi / 4| * b (n - 1) +
        M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) +
        (ε / 2) * b K := by
    intro n hnK
    simp_rw [hterm_eq]
    rw [hparts n (by omega)]
    have hn1 : K ≤ n - 1 := by omega
    have h0 : Finset.range K ⊆ Finset.range (n - 1) := Finset.range_mono hn1
    have hsdiff : Finset.range (n - 1) \ Finset.range K = Finset.Ico K (n - 1) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsplit : ∑ i ∈ Finset.range (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)) =
        (∑ i ∈ Finset.range K, (A (i + 1) - Real.pi / 4) * (b i - b (i + 1))) +
        ∑ i ∈ Finset.Ico K (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)) := by
      rw [← Finset.sum_sdiff h0, hsdiff, add_comm]
    rw [hsplit]
    have htri1 := abs_add_le
      ((A n - Real.pi / 4) * b (n - 1))
      ((∑ i ∈ Finset.range K, (A (i + 1) - Real.pi / 4) * (b i - b (i + 1))) +
        ∑ i ∈ Finset.Ico K (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)))
    have htri2 := abs_add_le
      (∑ i ∈ Finset.range K, (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)))
      (∑ i ∈ Finset.Ico K (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1)))
    have hterm1 : |(A n - Real.pi / 4) * b (n - 1)| = |A n - Real.pi / 4| * b (n - 1) := by
      rw [abs_mul, abs_of_nonneg (hb_nonneg _)]
    have hsum_head : |∑ i ∈ Finset.range K, (A (i + 1) - Real.pi / 4) * (b i - b (i + 1))| ≤
        M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle_each : ∀ i ∈ Finset.range K,
          |(A (i + 1) - Real.pi / 4) * (b i - b (i + 1))| ≤ M * (b i - b (i + 1)) := by
        intro i _
        have hdiff_nn : 0 ≤ b i - b (i + 1) := sub_nonneg.mpr (hb_anti (Nat.le_succ i))
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hM (i + 1)) hdiff_nn
      refine le_trans (Finset.sum_le_sum hle_each) ?_
      rw [← Finset.mul_sum]
      have htel : ∑ i ∈ Finset.range K, (b i - b (i + 1)) = b 0 - b K :=
        Finset.sum_range_sub' b K
      rw [htel, hb0]
    have hsum_tail :
        |∑ i ∈ Finset.Ico K (n - 1), (A (i + 1) - Real.pi / 4) * (b i - b (i + 1))| ≤
          (ε / 2) * b K := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle_each : ∀ i ∈ Finset.Ico K (n - 1),
          |(A (i + 1) - Real.pi / 4) * (b i - b (i + 1))| ≤
            (ε / 2) * (b i - b (i + 1)) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hdiff_nn : 0 ≤ b i - b (i + 1) := sub_nonneg.mpr (hb_anti (Nat.le_succ i))
        have hAi : |A (i + 1) - Real.pi / 4| < ε / 2 := by
          simpa [Real.dist_eq] using hK (i + 1) (by omega)
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right hAi.le hdiff_nn
      refine le_trans (Finset.sum_le_sum hle_each) ?_
      rw [← Finset.mul_sum]
      have hsum_split :
          (∑ i ∈ Finset.Ico K (n - 1), (b i - b (i + 1))) +
            (∑ i ∈ Finset.range K, (b i - b (i + 1))) =
            ∑ i ∈ Finset.range (n - 1), (b i - b (i + 1)) := by
        rw [← hsdiff]
        exact Finset.sum_sdiff h0
      have htel1 : ∑ i ∈ Finset.range K, (b i - b (i + 1)) = b 0 - b K :=
        Finset.sum_range_sub' b K
      have htel2 : ∑ i ∈ Finset.range (n - 1), (b i - b (i + 1)) = b 0 - b (n - 1) :=
        Finset.sum_range_sub' b (n - 1)
      have htel : ∑ i ∈ Finset.Ico K (n - 1), (b i - b (i + 1)) = b K - b (n - 1) := by
        linarith
      rw [htel]
      have hsub_le : b K - b (n - 1) ≤ b K := sub_le_self _ (hb_nonneg _)
      exact mul_le_mul_of_nonneg_left hsub_le (half_pos hε).le
    linarith
  have hlim_seq : Filter.Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ)
      Filter.atTop (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ)) :=
    hsum_series.hasSum.tendsto_sum_nat
  have hlim_tail : Filter.Tendsto (fun n : ℕ ↦ |A n - Real.pi / 4| * b (n - 1))
      Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ M * b (n - 1)) Filter.atTop (𝓝 0) := by
      have := (hb_lim.comp (tendsto_sub_atTop_nat 1)).const_mul M
      simpa using this
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) h0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hb_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM n) (hb_nonneg _)
  have htsum_bound :
      |(∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ) - Real.pi / 4| ≤
        M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) + (ε / 2) * b K := by
    have hlim_abs : Filter.Tendsto
        (fun n : ℕ ↦ |(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ) -
          Real.pi / 4|)
        Filter.atTop
        (𝓝 |(∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ σ) - Real.pi / 4|) :=
      (hlim_seq.sub_const _).abs
    have hlim_rhs : Filter.Tendsto
        (fun n : ℕ ↦ |A n - Real.pi / 4| * b (n - 1) +
          M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) + (ε / 2) * b K)
        Filter.atTop
        (𝓝 (0 + M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) + (ε / 2) * b K)) :=
      (hlim_tail.add_const _).add_const _
    rw [zero_add] at hlim_rhs
    exact le_of_tendsto_of_tendsto hlim_abs hlim_rhs
      (Filter.eventually_atTop.mpr ⟨K + 1, fun n hn ↦ hbound n hn⟩)
  have hbK_le_one : b K ≤ 1 := by
    rw [← hb0]
    exact hb_anti (Nat.zero_le K)
  have hM_small : M * (1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ)) < ε / 2 := by
    have hsub_nn : 0 ≤ 1 - ((2 * K + 1 : ℕ) : ℝ) ^ (1 - σ) :=
      sub_nonneg.mpr hbK_le_one
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_pos.le hsub_nn)] at hσ_small
    exact hσ_small
  rw [Real.dist_eq]
  nlinarith [half_pos hε]

/-- Exact special value $L(1, \chi) = \pi / 4$ for the odd character modulo $4$. -/
theorem LFunction_modFourChar_one :
    DirichletCharacter.LFunction modFourChar 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
  have hcont : Continuous (DirichletCharacter.LFunction modFourChar) :=
    (DirichletCharacter.differentiable_LFunction modFourChar_ne_one).continuous
  have htendC : Filter.Tendsto (fun σ : ℝ ↦ DirichletCharacter.LFunction modFourChar (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction modFourChar 1)) := by
    have h1 := (hcont.tendsto (1 : ℂ)).comp
      (Complex.continuous_ofReal.continuousAt.tendsto (x := (1 : ℝ)))
    simpa [Function.comp_def] using h1.mono_left nhdsWithin_le_nhds
  have him_zero : ∀ σ > (1 : ℝ), (DirichletCharacter.LFunction modFourChar (σ : ℂ)).im = 0 := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    rw [DirichletCharacter.LFunction_eq_LSeries modFourChar hs, LSeries]
    have hsum : Summable (LSeries.term (modFourChar ·) (σ : ℂ)) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re modFourChar hs
    rw [Complex.im_tsum hsum]
    have hterm0 : (fun n : ℕ ↦ (LSeries.term (modFourChar ·) (σ : ℂ) n).im) = fun _ ↦ 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero hn0, modFourChar_natCast]
        have hcpow : (((n : ℕ) : ℂ) ^ (σ : ℂ)) = ((((n : ℕ) : ℝ) ^ σ : ℝ) : ℂ) := by
          simpa [Complex.ofReal_natCast] using (Complex.ofReal_cpow n.cast_nonneg σ).symm
        rw [hcpow]
        split_ifs <;> simp
    rw [hterm0, tsum_zero]
  have htend_re : Filter.Tendsto
      (fun σ : ℝ ↦ (DirichletCharacter.LFunction modFourChar (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction modFourChar 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp htendC
  have htend_re' : Filter.Tendsto
      (fun σ : ℝ ↦ (DirichletCharacter.LFunction modFourChar (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
    refine tendsto_leibniz_dirichlet_real.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (modFourChar_tsum_odd hσ).symm
  have hre_eq : (DirichletCharacter.LFunction modFourChar 1).re = Real.pi / 4 :=
    tendsto_nhds_unique htend_re htend_re'
  have htend_im : Filter.Tendsto
      (fun σ : ℝ ↦ (DirichletCharacter.LFunction modFourChar (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction modFourChar 1).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp htendC
  have htend_im0 : Filter.Tendsto
      (fun σ : ℝ ↦ (DirichletCharacter.LFunction modFourChar (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (him_zero σ hσ).symm
  have him_eq : (DirichletCharacter.LFunction modFourChar 1).im = 0 :=
    tendsto_nhds_unique htend_im htend_im0
  apply Complex.ext
  · simpa using hre_eq
  · simpa using him_eq

end Papers.arxiv_2506_07474
