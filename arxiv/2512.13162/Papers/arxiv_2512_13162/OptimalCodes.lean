module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2512_13162.LargeLength
public import Papers.arxiv_2512_13162.SmallLength
public import TauCeti.InformationTheory.Hamming

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Regime Synthesis, Inequivalent Optimal Codes, and Matrix-Setting MWS Codes

This module formalizes under standard Lean axioms the unified closed-form determination of
$L_{\mathrm{rk}}(n, m, k, q)$ across both regimes $n \le m$ and $n > m$, the projective weight-count
obstruction to naive vector rank-metric MWS codes, the plotted regime profiles and step-width
transitions, the existence and full-weight-spectrum coincidence corollaries for
$L_{\mathrm{rk}}$-optimal codes, explicit inequivalent $L_{\mathrm{rk}}$-optimal codes and optimal
codes with distinct weight spectra, and the matrix-setting MWS bound with its diagonal Hamming
embedding from Castello, Santonastaso, and Scotti, *The maximum number of nonzero weights of linear
rank-metric codes* (`arXiv:2512.13162v1`).

## Main declarations

* `Papers.arxiv_2512_13162.largeLengthT_eq_rat_floor`,
  `Papers.arxiv_2512_13162.maxCodeWeightSpectrumSize_eq`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_eq`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_eq_rat_floor`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_eq_of_isPrimePow`:
  the unified Main Theorem closed form for $L_{\mathrm{rk}}(n, m, k, q)$ in both integer and
  rational-floor forms, and independence of the base field size $q$.
* `Papers.arxiv_2512_13162.ncard_rankWeightSpectrum_le_projective`,
  `Papers.arxiv_2512_13162.projective_mws_obstruction_ineq`,
  `Papers.arxiv_2512_13162.ncard_rankWeightSpectrum_lt_projective_of_one_lt`,
  `Papers.arxiv_2512_13162.finrank_eq_one_of_ncard_rankWeightSpectrum_eq_projective`:
  the projective upper bound $(q^{km} - 1) / (q^m - 1)$ on $|\mathrm{WS}(\mathcal{C})|$ and the
  impossibility of attaining it for $k > 1$.
* `Papers.arxiv_2512_13162.rankWeightBoundFormula`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_mono_of_le`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_anti_of_ge`,
  `Papers.arxiv_2512_13162.plotSevenThreeValues`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_seven_three_eq`,
  `Papers.arxiv_2512_13162.plotTenFourValues`,
  `Papers.arxiv_2512_13162.maxNumRankWeights_ten_four_eq`:
  small-length monotonicity, large-length antitonicity, exact coordinate tables for the $(m, k) =
  (7, 3)$ and $(m, k) = (10, 4)$ plots, regime-boundary evaluations, global non-monotonicity, and
  non-uniform large-length plateau widths.
* `Papers.arxiv_2512_13162.isLRkOptimal_smallLengthCode_and_largeLengthCode`,
  `Papers.arxiv_2512_13162.exists_isLRkOptimal`,
  `Papers.arxiv_2512_13162.exists_isLRkOptimal_params`,
  `Papers.arxiv_2512_13162.IsFWSRankCode.isNondegenerateRankCode_of_le`,
  `Papers.arxiv_2512_13162.isLRkOptimal_iff_isFWSRankCode_of_le`,
  `Papers.arxiv_2512_13162.isLRkOptimal_iff_isFWSRankCode_of_gt_of_largeLengthA_lt`,
  `Papers.arxiv_2512_13162.isLRkOptimal_iff_isFWSRankCode_of_gt`,
  `Papers.arxiv_2512_13162.unrestrictedAchievableCodeSpectrumSizes`,
  `Papers.arxiv_2512_13162.unrestrictedMaxCodeWeightSpectrumSize`,
  `Papers.arxiv_2512_13162.unrestrictedAchievableRankSpectrumSizes`,
  `Papers.arxiv_2512_13162.unrestrictedMaxNumRankWeights`,
  `Papers.arxiv_2512_13162.unrestrictedMaxNumRankWeights_eq_of_le`,
  `Papers.arxiv_2512_13162.unrestricted_wlog_counterexample_four_three_two`:
  explicit $L_{\mathrm{rk}}$-optimal constructions, existence, FWS coincidence, and nondegenerate
  vs. unrestricted (possibly degenerate) maximum rank-weight counts.
* `Papers.arxiv_2512_13162.AreEquivalentRankCodes.exists_linearIndependent_of_rankWeight`,
  `Papers.arxiv_2512_13162.exampleOptimalCode₁`,
  `Papers.arxiv_2512_13162.exampleOptimalCode₂`,
  `Papers.arxiv_2512_13162.exampleOptimalCode₃`,
  `Papers.arxiv_2512_13162.not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₂`,
  `Papers.arxiv_2512_13162.exists_inequivalent_isLRkOptimal_and_distinct_spectra`:
  three $L_{\mathrm{rk}}$-optimal $[9, 3]_{q^6/q}$ codes witnessing inequivalent optimal codes with
  identical weight spectrum $[2, 6]$ and optimal codes with distinct weight spectrum
  $\{1, 3, 4, 5, 6\}$.
* `Papers.arxiv_2512_13162.matrixRankSpectrum`,
  `Papers.arxiv_2512_13162.hammingWeightSpectrum`,
  `Papers.arxiv_2512_13162.ncard_matrixRankSpectrum_le_projective`,
  `Papers.arxiv_2512_13162.IsMWSMatrixRankCode`,
  `Papers.arxiv_2512_13162.IsMWSHammingCode`,
  `Papers.arxiv_2512_13162.diagMatrixEmbedding`,
  `Papers.arxiv_2512_13162.rank_diagMatrixEmbedding`,
  `Papers.arxiv_2512_13162.isMWSMatrixRankCode_map_diagMatrixEmbedding_iff`,
  `Papers.arxiv_2512_13162.exists_isMWSMatrixRankCode_three_two`:
  matrix rank-metric weight spectrum, projective MWS upper bound $(q^k - 1) / (q - 1)$, diagonal
  embedding preserving dimension and mapping Hamming weight to matrix rank, and an explicit
  $[3, 2]_2$ MWS matrix code.

## Source correspondence

* `main.tex`, Section 1, Main Theorem (`\label{thm:maintheorem}`,
  `lines 306–316`) and Section 4.2 (`line 1636`): `largeLengthT_eq_rat_floor`,
  `maxCodeWeightSpectrumSize_eq`, `maxNumRankWeights_eq`, `maxNumRankWeights_eq_rat_floor`,
  `maxNumRankWeights_eq_of_isPrimePow`.
* `main.tex`, Section 2 (`lines 350–358`):
  `ncard_rankWeightSpectrum_le_projective`, `projective_mws_obstruction_ineq`,
  `ncard_rankWeightSpectrum_lt_projective_of_one_lt`,
  `finrank_eq_one_of_ncard_rankWeightSpectrum_eq_projective`.
* `main.tex`, Section 4.2 (`lines 1636–1756`):
  `rankWeightBoundFormula`, `maxNumRankWeights_mono_of_le`, `maxNumRankWeights_anti_of_ge`,
  `plotSevenThreeValues`, `maxNumRankWeights_seven_three_eq`, `plotTenFourValues`,
  `maxNumRankWeights_ten_four_eq`.
* `main.tex`, Section 4.2, Corollaries 4.15–4.16 and
  Proposition 4.17 (`\label{prop:existenceofLoptimal}`, `lines 1772–1793`):
  `isLRkOptimal_smallLengthCode_and_largeLengthCode`, `exists_isLRkOptimal`,
  `exists_isLRkOptimal_params`, `IsFWSRankCode.isNondegenerateRankCode_of_le`,
  `isLRkOptimal_iff_isFWSRankCode_of_le`,
  `isLRkOptimal_iff_isFWSRankCode_of_gt_of_largeLengthA_lt`,
  `isLRkOptimal_iff_isFWSRankCode_of_gt`.
* `main.tex`, Section 5, Example 5.1 (`lines 1833–1857`):
  `exampleOptimalCode₁`, `exampleOptimalCode₂`, `exampleOptimalCode₃`,
  `not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₂`,
  `not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₃`,
  `not_areEquivalentRankCodes_exampleOptimalCode₂_exampleOptimalCode₃`,
  `exists_inequivalent_isLRkOptimal_and_distinct_spectra`.
* `main.tex`, Section 6 (`lines 1985–1993`):
  `matrixRankSpectrum`, `hammingWeightSpectrum`, `ncard_matrixRankSpectrum_le_projective`,
  `IsMWSMatrixRankCode`, `IsMWSHammingCode`, `diagMatrixEmbedding`, `rank_diagMatrixEmbedding`,
  `matrixRankSpectrum_map_diagMatrixEmbedding`,
  `isMWSMatrixRankCode_map_diagMatrixEmbedding_iff`, `exists_isMWSMatrixRankCode_three_two`.

## Formalization notes

Section 4 (`main.tex` line 941) restricts to nondegenerate codes as a standing convention:
`unrestrictedMaxNumRankWeights_eq_of_le` shows equality holds for `1 ≤ k ≤ n ≤ m`, whereas for
`n > m` degenerate codes can attain strictly more nonzero weights by zero-padding
(`unrestricted_wlog_counterexample_four_three_two`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2512_13162

/-! ### 1. Main Theorem Closed Form and Section 2 Projective MWS Obstruction -/

section MainTheoremAndProjectiveBound

/-- For `1 ≤ m` and `n ≤ k * m`, `largeLengthT n m k` agrees with the `ℕ`-floor
$\lfloor k - n / m \rfloor_+$. -/
theorem largeLengthT_eq_rat_floor {n m k : ℕ} (hm : 1 ≤ m) (hn : n ≤ k * m) :
    largeLengthT n m k = ⌊(k : ℚ) - (n : ℚ) / (m : ℚ)⌋₊ := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have hnonneg : (0 : ℚ) ≤ (k : ℚ) - (n : ℚ) / (m : ℚ) := by
    rw [sub_nonneg, div_le_iff₀ hm_pos]
    exact_mod_cast hn
  apply Nat.cast_injective (R := ℤ)
  rw [coe_largeLengthT_eq_floor_sub hm hn, Int.natCast_floor_eq_floor hnonneg]

/-- Rational `ℕ`-floor characterization of `largeLengthParam` when `m < n ≤ k * m`. -/
theorem largeLengthParam_eq_rat_floor {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    largeLengthParam n m k =
      let t := ⌊(k : ℚ) - (n : ℚ) / (m : ℚ)⌋₊
      max ⌊((n : ℚ) - ((k : ℚ) - (t : ℚ) - 2) * (m : ℚ)) / (2 : ℚ) ^ (t + 1)⌋₊ 1 := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  dsimp only
  rw [← largeLengthT_eq_rat_floor hm hn]
  set t := largeLengthT n m k
  have ht_le : t ≤ k - 2 := largeLengthT_le_sub_two hmn hn
  have hsub_le : (k - t - 2) * m ≤ n := sub_largeLengthT_sub_two_mul_le hmn hn
  have ha_rat : (largeLengthA n m k : ℚ) = (n : ℚ) - ((k : ℚ) - (t : ℚ) - 2) * (m : ℚ) := by
    have hk_sub : ((k - t - 2 : ℕ) : ℚ) = (k : ℚ) - (t : ℚ) - 2 := by
      have hk2 : 2 ≤ k := (one_le_and_two_le_of_lt_of_le_mul hmn hn).2
      have hkt : t + 2 ≤ k := by omega
      have h1 : ((k - t - 2 : ℕ) : ℚ) + (t : ℚ) + 2 = (k : ℚ) := by exact_mod_cast (by omega)
      linarith
    rw [largeLengthA_def, Nat.cast_sub hsub_le, Nat.cast_mul, hk_sub]
  have hdiv_nonneg : (0 : ℚ) ≤ (largeLengthA n m k : ℚ) / (2 : ℚ) ^ (t + 1) := by positivity
  apply Nat.cast_injective (R := ℤ)
  rw [coe_largeLengthParam_eq_max_floor, ← ha_rat, Nat.cast_max, Nat.cast_one,
    Int.natCast_floor_eq_floor hdiv_nonneg]

/-- **Main Theorem (fixed finite field extension form)**: for any finite extension `E / F` and any
`1 ≤ k`, `k ≤ n`, `n ≤ k * [E : F]`, `maxCodeWeightSpectrumSize F E n k` equals
`n - smallLengthParam n k + 1` if `n ≤ [E : F]` and
`[E : F] - largeLengthParam n [E : F] k + 1` if `n > [E : F]`. -/
theorem maxCodeWeightSpectrumSize_eq (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * Module.finrank F E) :
    maxCodeWeightSpectrumSize F E n k =
      if n ≤ Module.finrank F E then n - smallLengthParam n k + 1
      else Module.finrank F E - largeLengthParam n (Module.finrank F E) k + 1 := by
  split_ifs with hnm
  · exact maxCodeWeightSpectrumSize_eq_of_le_finrank F E hk1 hkn hnm
  · exact maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (not_le.mp hnm) hkn hn

/-- **Main Theorem (parameter-tuple form)**: for every prime power `q` and admissible parameters
`1 ≤ m`, `1 ≤ k`, `k ≤ n`, `n ≤ k * m`, $L_{\mathrm{rk}}(n, m, k, q)$ equals
$n - s + 1$ when $n \le m$ and $m - h + 1$ when $n > m$. -/
theorem maxNumRankWeights_eq {n m k q : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q =
      if n ≤ m then n - smallLengthParam n k + 1
      else m - largeLengthParam n m k + 1 := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg,
    maxCodeWeightSpectrumSize_eq F E hk1 hkn (hdeg.symm ▸ hn), hdeg]

/-- **Main Theorem (rational floor display form)**: exact closed form for
$L_{\mathrm{rk}}(n, m, k, q)$ written directly in terms of rational floors
$t = \lfloor k - n / m \rfloor_+$. -/
theorem maxNumRankWeights_eq_rat_floor {n m k q : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q =
      let t := ⌊(k : ℚ) - (n : ℚ) / (m : ℚ)⌋₊
      if n ≤ m then
        n - max ⌊(n : ℚ) / (2 : ℚ) ^ (k - 1)⌋₊ 1 + 1
      else
        m - max ⌊((n : ℚ) - ((k : ℚ) - (t : ℚ) - 2) * (m : ℚ)) / (2 : ℚ) ^ (t + 1)⌋₊ 1 + 1 := by
  rw [maxNumRankWeights_eq hq hm hk1 hkn hn]
  dsimp only
  split_ifs with hnm
  · rw [smallLengthParam_eq_rat_floor]
  · rw [largeLengthParam_eq_rat_floor (not_le.mp hnm) hn]

/-- The maximum number of nonzero rank weights $L_{\mathrm{rk}}(n, m, k, q)$ is independent of the
prime-power field size `q`. -/
theorem maxNumRankWeights_eq_of_isPrimePow {n m k q₁ q₂ : ℕ} (hq₁ : IsPrimePow q₁)
    (hq₂ : IsPrimePow q₂) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q₁ = maxNumRankWeights n m k q₂ := by
  rw [maxNumRankWeights_eq hq₁ hm hk1 hkn hn, maxNumRankWeights_eq hq₂ hm hk1 hkn hn]

private lemma ncard_spectrum_le_projective_card {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] (W : Submodule K V) (wt : V → ℕ)
    (hsmul : ∀ (c : K), c ≠ 0 → ∀ v : V, wt (c • v) = wt v) :
    ({ w : ℕ | ∃ v ∈ W, v ≠ 0 ∧ wt v = w }).ncard ≤
      (Nat.card K ^ Module.finrank K W - 1) / (Nat.card K - 1) := by
  classical
  cases nonempty_fintype K
  cases nonempty_fintype W
  set S : Set ℕ := { w : ℕ | ∃ v ∈ W, v ≠ 0 ∧ wt v = w }
  let Sfin : Finset ℕ := Finset.univ.image (fun x : { x : W // x ≠ 0 } ↦ wt x.1.1)
  have hS_eq : (Sfin : Set ℕ) = S := by
    ext w
    simp only [Sfin, S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, hw⟩ ↦ ⟨a.1.1, a.1.2, fun h0 ↦ a.2 (Subtype.ext h0), hw⟩,
      fun ⟨v, hv, hne, hw⟩ ↦ ⟨⟨⟨v, hv⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩, hw⟩⟩
  have hpick : ∀ w : Sfin, ∃ x : { x : W // x ≠ 0 }, wt x.1.1 = w.1 := fun w ↦ by
    obtain ⟨v, hv, hne, hw⟩ := (Set.ext_iff.mp hS_eq w.1).mp w.2
    exact ⟨⟨⟨v, hv⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩, hw⟩
  let rep : Sfin → { x : W // x ≠ 0 } := fun w ↦ (hpick w).choose
  have hrep_wt : ∀ w : Sfin, wt (rep w).1.1 = w.1 := fun w ↦ (hpick w).choose_spec
  let f : Sfin × Kˣ → { x : W // x ≠ 0 } := fun ⟨w, u⟩ ↦
    ⟨(u : K) • (rep w).1, smul_ne_zero u.ne_zero (rep w).2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ hfeq
    have hval : (u₁ : K) • (rep w₁).1.1 = (u₂ : K) • (rep w₂).1.1 :=
      congrArg (fun z : { x : W // x ≠ 0 } ↦ z.1.1) hfeq
    have hw_eq : w₁ = w₂ := Subtype.ext <| by
      calc w₁.1 = wt ((u₁ : K) • (rep w₁).1.1) := by rw [hsmul _ u₁.ne_zero, hrep_wt]
        _ = wt ((u₂ : K) • (rep w₂).1.1) := congrArg wt hval
        _ = w₂.1 := by rw [hsmul _ u₂.ne_zero, hrep_wt]
    subst hw_eq
    have hsub : ((u₁ : K) - (u₂ : K)) • (rep w₁).1.1 = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hval
    have hrep_ne : (rep w₁).1.1 ≠ 0 := fun h0 ↦ (rep w₁).2 (Subtype.ext h0)
    have hu_eq : u₁ = u₂ :=
      Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hrep_ne))
    subst hu_eq; rfl
  have hcard_ne : Fintype.card { x : W // x ≠ 0 } = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl (fun x : W ↦ x = 0),
      Fintype.card_unique (α := { x : W // x = 0 })]
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_units, hcard_ne] at hcard_le
  have hcardK : Fintype.card K = Nat.card K := Fintype.card_eq_nat_card
  have hcardW : Fintype.card W = Nat.card K ^ Module.finrank K W := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K) (V := W)]
  have hK_gt1 : 1 < Nat.card K := by rw [← hcardK]; exact Fintype.one_lt_card
  rw [← hS_eq, Set.ncard_coe_finset, Nat.le_div_iff_mul_le (by omega)]
  rwa [hcardK, hcardW] at hcard_le

/-- **Projective upper bound on the number of nonzero rank weights**: for any $[n, k]_{q^m/q}$
linear rank-metric code `C`, `(rankWeightSpectrum F C).ncard ≤ (q ^ (k * m) - 1) / (q ^ m - 1)`. -/
theorem ncard_rankWeightSpectrum_le_projective (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n m k q : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hq : Nat.card F = q) (hm : Module.finrank F E = m) (hk : Module.finrank E C = k) :
    (rankWeightSpectrum F C).ncard ≤ (q ^ (k * m) - 1) / (q ^ m - 1) := by
  have hcardE : Nat.card E = q ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hm]
  have hle := ncard_spectrum_le_projective_card C (rankWeight F)
    (fun c hc v ↦ rankWeight_smul_of_ne_zero F hc v)
  rwa [← rankWeightSpectrum_def, hcardE, hk, ← pow_mul, mul_comm m k] at hle

/-- **Arithmetic obstruction to vector rank-metric MWS codes**: for `2 ≤ q`, `1 ≤ m`, and `1 < k`,
$m (k - 1) \le q^{m (k - 1)} < (q^{km} - 1) / (q^m - 1)$ and $m < (q^{km} - 1) / (q^m - 1)$. -/
theorem projective_mws_obstruction_ineq {q m k : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hk : 1 < k) :
    m * (k - 1) ≤ q ^ (m * (k - 1)) ∧
      q ^ (m * (k - 1)) < (q ^ (k * m) - 1) / (q ^ m - 1) ∧
      m < (q ^ (k * m) - 1) / (q ^ m - 1) := by
  have h1 : m * (k - 1) ≤ q ^ (m * (k - 1)) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq _)
  set Q := q ^ m
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  have hpow_mk : q ^ (m * (k - 1)) = Q ^ (k - 1) := pow_mul q m (k - 1)
  have hpow_km : q ^ (k * m) = Q ^ (k - 1) * Q := by
    rw [mul_comm k m, pow_mul, ← pow_succ, show k - 1 + 1 = k by omega]
  have hQ_le : Q ≤ Q ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < Q) (by omega : 1 ≤ k - 1)
  have h2 : q ^ (m * (k - 1)) < (q ^ (k * m) - 1) / (q ^ m - 1) := by
    rw [hpow_mk, hpow_km, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
    have hle_z : (((Q ^ (k - 1) + 1) * (Q - 1) : ℕ) : ℤ) ≤
        ((Q ^ (k - 1) * Q - 1 : ℕ) : ℤ) := by
      have hQ1 : 1 ≤ Q := by omega
      have hprod1 : 1 ≤ Q ^ (k - 1) * Q := by nlinarith
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hQ1, Nat.cast_sub hprod1,
        Nat.cast_mul, Nat.cast_one]
      have hring : (((Q ^ (k - 1) : ℕ) : ℤ) + 1) * ((Q : ℤ) - 1) =
          ((Q ^ (k - 1) : ℕ) : ℤ) * (Q : ℤ) - ((Q ^ (k - 1) : ℕ) : ℤ) + (Q : ℤ) - 1 := by ring
      have hQz : (Q : ℤ) ≤ ((Q ^ (k - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hQ_le
      linarith
    exact Nat.cast_le.mp hle_z
  have hm_le : m ≤ m * (k - 1) := by
    simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ k - 1)
  exact ⟨h1, h2, (hm_le.trans h1).trans_lt h2⟩

/-- No $[n, k]_{q^m/q}$ linear rank-metric code of dimension `k > 1` can attain
`(q ^ (k * m) - 1) / (q ^ m - 1)` distinct nonzero rank weights. -/
theorem ncard_rankWeightSpectrum_lt_projective_of_one_lt (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k q : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (hq : Nat.card F = q) (hm : Module.finrank F E = m) (hk : Module.finrank E C = k)
    (hk_gt : 1 < k) :
    (rankWeightSpectrum F C).ncard < (q ^ (k * m) - 1) / (q ^ m - 1) := by
  subst hq; subst hm; subst hk
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  cases nonempty_fintype F
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hq2 : 2 ≤ Nat.card F := by rw [← Fintype.card_eq_nat_card]; exact Fintype.one_lt_card
  have hm1 : 1 ≤ Module.finrank F E := Module.finrank_pos
  have hle_m : (rankWeightSpectrum F C).ncard ≤ Module.finrank F E :=
    (ncard_rankWeightSpectrum_le_min F C).trans (min_le_left _ _)
  exact hle_m.trans_lt (projective_mws_obstruction_ineq hq2 hm1 hk_gt).2.2

/-- Any nontrivial $[n, k]_{q^m/q}$ linear rank-metric code attaining
`(q ^ (k * m) - 1) / (q ^ m - 1)` distinct nonzero rank weights necessarily has `k = 1`. -/
theorem finrank_eq_one_of_ncard_rankWeightSpectrum_eq_projective (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k q : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hq : Nat.card F = q) (hm : Module.finrank F E = m) (hk : Module.finrank E C = k)
    (hk1 : 1 ≤ k) (heq : (rankWeightSpectrum F C).ncard = (q ^ (k * m) - 1) / (q ^ m - 1)) :
    k = 1 := by
  by_contra hne
  exact (ncard_rankWeightSpectrum_lt_projective_of_one_lt F C hq hm hk (by omega)).ne heq

end MainTheoremAndProjectiveBound

/-! ### 2. Regime Monotonicity, Plot Coordinate Tables, and Non-Uniform Plateaus -/

section PlotsAndRegimeBehavior

/-- Combinatorial formula plotted as a function of `(n, m, k)` across $n \le m$ and $n > m$. -/
def rankWeightBoundFormula (n m k : ℕ) : ℕ :=
  if n ≤ m then n - smallLengthParam n k + 1 else m - largeLengthParam n m k + 1

/-- Unfolding characterization of `rankWeightBoundFormula`. -/
theorem rankWeightBoundFormula_def (n m k : ℕ) :
    rankWeightBoundFormula n m k =
      if n ≤ m then n - smallLengthParam n k + 1 else m - largeLengthParam n m k + 1 := by rfl

/-- Agreement of `maxNumRankWeights` with `rankWeightBoundFormula` for admissible parameters. -/
theorem maxNumRankWeights_eq_rankWeightBoundFormula {n m k q : ℕ} (hq : IsPrimePow q)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q = rankWeightBoundFormula n m k :=
  maxNumRankWeights_eq hq hm hk1 hkn hn

private lemma sub_smallLengthParam_step (n k : ℕ) :
    n - smallLengthParam n k + 1 ≤ (n + 1) - smallLengthParam (n + 1) k + 1 := by
  set p := 2 ^ (k - 1)
  have hp : 1 ≤ p := Nat.one_le_pow _ 2 two_pos
  have hself : n / p ≤ n := Nat.div_le_self n p
  have hself1 : (n + 1) / p ≤ n + 1 := Nat.div_le_self (n + 1) p
  have hdiv : (n + 1) / p ≤ n / p + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hp]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    nlinarith
  rw [smallLengthParam_def, smallLengthParam_def]
  change n - max (n / p) 1 + 1 ≤ n + 1 - max ((n + 1) / p) 1 + 1
  omega

private lemma sub_smallLengthParam_mono {n₁ n₂ k : ℕ} (hle : n₁ ≤ n₂) :
    n₁ - smallLengthParam n₁ k + 1 ≤ n₂ - smallLengthParam n₂ k + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (sub_smallLengthParam_step (n₁ + d) k)

/-- **Monotonicity of $L_{\mathrm{rk}}(n, m, k, q)$ in the small-length regime $k \le n \le m$**. -/
theorem maxNumRankWeights_mono_of_le {n₁ n₂ m k q : ℕ} (hq : IsPrimePow q) (hk1 : 1 ≤ k)
    (hkn₁ : k ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂m : n₂ ≤ m) :
    maxNumRankWeights n₁ m k q ≤ maxNumRankWeights n₂ m k q := by
  rw [maxNumRankWeights_eq_of_le hq hk1 hkn₁ (hn₁₂.trans hn₂m),
    maxNumRankWeights_eq_of_le hq hk1 (hkn₁.trans hn₁₂) hn₂m]
  exact sub_smallLengthParam_mono hn₁₂

private lemma largeLengthParam_step_le {n m k : ℕ} (hmn : m < n) (hn_lt : n < k * m) :
    largeLengthParam n m k ≤ largeLengthParam (n + 1) m k := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn_lt.le
  have hn1 : n + 1 ≤ k * m := hn_lt
  set μ := k * m - (n + 1)
  have hμ : k * m - n = μ + 1 := by omega
  by_cases hmod : (μ + 1) % m = 0
  · obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hr_pos : 1 ≤ r := by
      rcases r with _ | r
      · simp at hr
      · omega
    have ht1 : largeLengthT n m k = r := by
      rw [largeLengthT_def, hμ, hr, Nat.mul_div_right _ hm1]
    have hdiv_pred : μ = (m - 1) + m * (r - 1) := by
      have : m * r = m * (r - 1) + m := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, mul_add, mul_one]
      omega
    have ht2 : largeLengthT (n + 1) m k = r - 1 := by
      rw [largeLengthT_def, show k * m - (n + 1) = μ from rfl, hdiv_pred,
        Nat.add_mul_div_left _ _ hm1, Nat.div_eq_of_lt (by omega), zero_add]
    have ha1 : largeLengthA n m k = 2 * m := by
      rw [largeLengthA_eq_two_mul_sub_mod hmn hn_lt.le, hμ, hmod, Nat.sub_zero]
    have hmod2 : μ % m = m - 1 := by
      rw [hdiv_pred, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have ha2 : largeLengthA (n + 1) m k = m + 1 := by
      rw [largeLengthA_eq_two_mul_sub_mod (by omega) hn1, show k * m - (n + 1) = μ from rfl, hmod2]
      omega
    rw [largeLengthParam_def, largeLengthParam_def, ha1, ha2, ht1, ht2]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ (r - 1 + 1) := by
      rw [show r + 1 = (r - 1 + 1) + 1 by omega, pow_succ']
    rw [hpow, Nat.mul_div_mul_left _ _ two_pos]
    exact max_le_max (Nat.div_le_div_right (by omega)) le_rfl
  · have hdiv_eq : (μ + 1) / m = μ / m := by
      have h1 := Nat.div_add_mod μ m
      have hlt : μ % m + 1 < m := by
        have hlt0 := Nat.mod_lt μ hm1
        by_contra hge
        have hm_eq : μ % m + 1 = m := by omega
        have hdvd : μ + 1 = m * (μ / m + 1) := by rw [mul_add, mul_one]; omega
        exact hmod (by rw [hdvd, Nat.mul_mod_right])
      have h2 : μ + 1 = (μ % m + 1) + m * (μ / m) := by omega
      rw [h2, Nat.add_mul_div_left _ _ hm1, Nat.div_eq_of_lt hlt, zero_add]
    have ht_eq : largeLengthT (n + 1) m k = largeLengthT n m k := by
      rw [largeLengthT_def, largeLengthT_def, hμ, hdiv_eq]
    have ha_le : largeLengthA n m k ≤ largeLengthA (n + 1) m k := by
      rw [largeLengthA_def, largeLengthA_def, ht_eq]; omega
    rw [largeLengthParam_def, largeLengthParam_def, ht_eq]
    exact max_le_max (Nat.div_le_div_right ha_le) le_rfl

/-- **Antitonicity of $L_{\mathrm{rk}}(n, m, k, q)$ in the large-length regime
$m \le n \le km$**. -/
theorem maxNumRankWeights_anti_of_ge {n₁ n₂ m k q : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkn₁ : k ≤ n₁) (hmn₁ : m ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hn₂ : n₂ ≤ k * m) :
    maxNumRankWeights n₂ m k q ≤ maxNumRankWeights n₁ m k q := by
  have hform_anti : ∀ n : ℕ, m ≤ n → n < k * m →
      rankWeightBoundFormula (n + 1) m k ≤ rankWeightBoundFormula n m k := by
    intro n hmn hn_lt
    rcases eq_or_lt_of_le hmn with hmn_eq | hgt
    · subst hmn_eq
      have hk2 : 2 ≤ k := (one_le_and_two_le_of_lt_of_le_mul (by omega : m < m + 1) hn_lt).2
      have ht : largeLengthT (m + 1) m k = k - 2 := by
        have hkm : k * m - (m + 1) = (m - 1) + m * (k - 2) := by
          have : k = (k - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring_nf; omega
        rw [largeLengthT_def, hkm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega),
          zero_add]
      have ha : largeLengthA (m + 1) m k = m + 1 := by
        rw [largeLengthA_def, ht, show k - (k - 2) - 2 = 0 by omega, zero_mul, Nat.sub_zero]
      have hexp : k - 2 + 1 = k - 1 := by omega
      have hparam_le : smallLengthParam m k ≤ largeLengthParam (m + 1) m k := by
        rw [smallLengthParam_def, largeLengthParam_def, ha, ht, hexp]
        exact max_le_max (Nat.div_le_div_right (by omega)) le_rfl
      have hh_le : largeLengthParam (m + 1) m k ≤ m := largeLengthParam_le_deg (by omega) hn_lt
      rw [rankWeightBoundFormula_def, rankWeightBoundFormula_def]
      simp only [le_refl, ↓reduceIte, show ¬ (m + 1 ≤ m) by omega]
      omega
    · have hh_step := largeLengthParam_step_le hgt hn_lt
      have hh_le := largeLengthParam_le_deg (by omega : m < n + 1) hn_lt
      rw [rankWeightBoundFormula_def, rankWeightBoundFormula_def]
      simp only [show ¬ (n ≤ m) by omega, show ¬ (n + 1 ≤ m) by omega, ↓reduceIte]
      omega
  rw [maxNumRankWeights_eq_rankWeightBoundFormula hq hm hk1 (hkn₁.trans hn₁₂) hn₂,
    maxNumRankWeights_eq_rankWeightBoundFormula hq hm hk1 hkn₁ (hn₁₂.trans hn₂)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₁₂
  clear hn₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hform_anti (n₁ + d) (by omega) (by omega)).trans (ih (by omega))

/-- Exact 21-point coordinate table plotted for `m = 7, k = 3` and `n = 1, ..., 21`. -/
def plotSevenThreeValues : Fin 21 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 6, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 2, 2, 1]

/-- Pointwise agreement of `rankWeightBoundFormula (i + 1) 7 3` with `plotSevenThreeValues i` for
all `21` plotted coordinates `1 ≤ n ≤ 21`. -/
theorem rankWeightBoundFormula_seven_three_eq (i : Fin 21) :
    rankWeightBoundFormula ((i : ℕ) + 1) 7 3 = plotSevenThreeValues i := by
  simp only [rankWeightBoundFormula_def, smallLengthParam_def, largeLengthParam_def,
    largeLengthA_def, largeLengthT_def, plotSevenThreeValues]
  revert i; decide

/-- **First plotted example (`m = 7, k = 3`)**: for every prime power `q` and every admissible
length `3 ≤ n ≤ 21`, `maxNumRankWeights n 7 3 q` matches `plotSevenThreeValues ⟨n - 1, _⟩`. -/
theorem maxNumRankWeights_seven_three_eq {n q : ℕ} (hq : IsPrimePow q) (hn_lo : 3 ≤ n)
    (hn_hi : n ≤ 21) :
    maxNumRankWeights n 7 3 q = plotSevenThreeValues ⟨n - 1, by omega⟩ := by
  rw [maxNumRankWeights_eq_rankWeightBoundFormula hq (by decide) (by decide) hn_lo
    (by omega : n ≤ 3 * 7)]
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    rankWeightBoundFormula_seven_three_eq ⟨n - 1, by omega⟩

/-- Evaluations at the red dashed regime-boundary lines `n ∈ {7, 14, 21}` and non-uniform plateau
structure for `(m, k) = (7, 3)`. -/
theorem maxNumRankWeights_seven_three_highlights {q : ℕ} (hq : IsPrimePow q) :
    maxNumRankWeights 3 7 3 q = 3 ∧
      maxNumRankWeights 7 7 3 q = 7 ∧
      maxNumRankWeights 8 7 3 q = 6 ∧
      maxNumRankWeights 11 7 3 q = 6 ∧
      maxNumRankWeights 12 7 3 q = 5 ∧
      maxNumRankWeights 14 7 3 q = 5 ∧
      maxNumRankWeights 15 7 3 q = 4 ∧
      maxNumRankWeights 21 7 3 q = 1 ∧
      ¬ MonotoneOn (fun n ↦ maxNumRankWeights n 7 3 q) (Set.Icc 3 21) ∧
      ¬ AntitoneOn (fun n ↦ maxNumRankWeights n 7 3 q) (Set.Icc 3 21) := by
  have ev {n v} (h1 : 3 ≤ n) (h2 : n ≤ 21) (hv : plotSevenThreeValues ⟨n - 1, by omega⟩ = v) :
      maxNumRankWeights n 7 3 q = v := (maxNumRankWeights_seven_three_eq hq h1 h2).trans hv
  have h3 : maxNumRankWeights 3 7 3 q = 3 := ev (by decide) (by decide) rfl
  have h7 : maxNumRankWeights 7 7 3 q = 7 := ev (by decide) (by decide) rfl
  have h8 : maxNumRankWeights 8 7 3 q = 6 := ev (by decide) (by decide) rfl
  refine ⟨h3, h7, h8, ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl,
    ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl,
    fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle := hmono ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide : 7 ≤ 8)
    dsimp only at hle; omega
  · have hle := hanti ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide : 3 ≤ 7)
    dsimp only at hle; omega

/-- Exact 40-point coordinate table plotted for `m = 10, k = 4` and `n = 1, ..., 40`. -/
def plotTenFourValues : Fin 40 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
    10, 10, 10, 10, 10, 9, 9, 9, 9, 9,
    9, 8, 8, 8, 8, 7, 7, 7, 7, 6,
    6, 5, 5, 4, 4, 3, 3, 2, 2, 1]

/-- Pointwise agreement of `rankWeightBoundFormula (i + 1) 10 4` with `plotTenFourValues i` for
all `40` plotted coordinates `1 ≤ n ≤ 40`. -/
theorem rankWeightBoundFormula_ten_four_eq (i : Fin 40) :
    rankWeightBoundFormula ((i : ℕ) + 1) 10 4 = plotTenFourValues i := by
  simp only [rankWeightBoundFormula_def, smallLengthParam_def, largeLengthParam_def,
    largeLengthA_def, largeLengthT_def, plotTenFourValues]
  revert i; decide

/-- **Second plotted example (`m = 10, k = 4`)**: for every prime power `q` and every admissible
length `4 ≤ n ≤ 40`, `maxNumRankWeights n 10 4 q` matches `plotTenFourValues ⟨n - 1, _⟩`. -/
theorem maxNumRankWeights_ten_four_eq {n q : ℕ} (hq : IsPrimePow q) (hn_lo : 4 ≤ n)
    (hn_hi : n ≤ 40) :
    maxNumRankWeights n 10 4 q = plotTenFourValues ⟨n - 1, by omega⟩ := by
  rw [maxNumRankWeights_eq_rankWeightBoundFormula hq (by decide) (by decide) hn_lo
    (by omega : n ≤ 4 * 10)]
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    rankWeightBoundFormula_ten_four_eq ⟨n - 1, by omega⟩

/-- Evaluations at the red dashed regime-boundary lines `n ∈ {10, 20, 30, 40}`, cross-boundary
plateaus (`20..21` and `30..31`), and global non-monotonicity for `(m, k) = (10, 4)`. -/
theorem maxNumRankWeights_ten_four_highlights {q : ℕ} (hq : IsPrimePow q) :
    maxNumRankWeights 4 10 4 q = 4 ∧
      maxNumRankWeights 10 10 4 q = 10 ∧
      maxNumRankWeights 15 10 4 q = 10 ∧
      maxNumRankWeights 16 10 4 q = 9 ∧
      maxNumRankWeights 20 10 4 q = 9 ∧
      maxNumRankWeights 21 10 4 q = 9 ∧
      maxNumRankWeights 22 10 4 q = 8 ∧
      maxNumRankWeights 30 10 4 q = 6 ∧
      maxNumRankWeights 31 10 4 q = 6 ∧
      maxNumRankWeights 32 10 4 q = 5 ∧
      maxNumRankWeights 40 10 4 q = 1 ∧
      ¬ MonotoneOn (fun n ↦ maxNumRankWeights n 10 4 q) (Set.Icc 4 40) ∧
      ¬ AntitoneOn (fun n ↦ maxNumRankWeights n 10 4 q) (Set.Icc 4 40) := by
  have ev {n v} (h1 : 4 ≤ n) (h2 : n ≤ 40) (hv : plotTenFourValues ⟨n - 1, by omega⟩ = v) :
      maxNumRankWeights n 10 4 q = v := (maxNumRankWeights_ten_four_eq hq h1 h2).trans hv
  have h4 : maxNumRankWeights 4 10 4 q = 4 := ev (by decide) (by decide) rfl
  have h10 : maxNumRankWeights 10 10 4 q = 10 := ev (by decide) (by decide) rfl
  have h15 : maxNumRankWeights 15 10 4 q = 10 := ev (by decide) (by decide) rfl
  have h16 : maxNumRankWeights 16 10 4 q = 9 := ev (by decide) (by decide) rfl
  refine ⟨h4, h10, h15, h16, ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl,
    ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl,
    ev (by decide) (by decide) rfl, ev (by decide) (by decide) rfl, fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hle := hmono ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide : 15 ≤ 16)
    dsimp only at hle; omega
  · have hle := hanti ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide : 4 ≤ 10)
    dsimp only at hle; omega

end PlotsAndRegimeBehavior

/-! ### 3. Explicit Optimality, Existence, and Coincidence with FWS Codes -/

section OptimalityAndFWS

/-- **Unified explicit optimality of the small-length and large-length constructions**:
`smallLengthCode` is an $L_{\mathrm{rk}}$-optimal $[n, k]$ code whenever $1 \le k < n \le [E : F]$,
and `largeLengthCode` is an $L_{\mathrm{rk}}$-optimal $[n, k]$ code whenever
$[E : F] < n \le k [E : F]$. -/
theorem isLRkOptimal_smallLengthCode_and_largeLengthCode (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {x : E}
    (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    (∀ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n), n ≤ Module.finrank F E →
      Module.finrank E (smallLengthCode x hk1 hkn) = k ∧
        IsLRkOptimal F (smallLengthCode x hk1 hkn)) ∧
    (∀ {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m),
      Module.finrank F E = m →
      Module.finrank E (largeLengthCode x hmn hkn hn) = k ∧
        IsLRkOptimal F (largeLengthCode x hmn hkn hn)) :=
  ⟨fun hk1 hkn hnm ↦ ⟨finrank_smallLengthCode x hk1 hkn,
      isLRkOptimal_smallLengthCode F hx hk1 hkn hnm⟩,
   fun hmn hkn hn hm ↦ ⟨finrank_largeLengthCode x hmn hkn hn,
      isLRkOptimal_largeLengthCode F hmn hkn hn hm hx⟩⟩

/-- **Existence of $L_{\mathrm{rk}}$-optimal codes for all admissible parameters**: over any finite
extension `E / F`, whenever `1 ≤ k`, `k ≤ n`, and `n ≤ k * [E : F]`, there exists a
`k`-dimensional $L_{\mathrm{rk}}$-optimal rank-metric code of length `n`. -/
theorem exists_isLRkOptimal (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * Module.finrank F E) :
    ∃ C : TauCeti.LinearCode E (Fin n), Module.finrank E C = k ∧ IsLRkOptimal F C := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  by_cases hnm : n ≤ Module.finrank F E
  · rcases lt_or_eq_of_le hkn with hkn_lt | rfl
    · obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
      exact ⟨smallLengthCode x hk1 hkn_lt, finrank_smallLengthCode x hk1 hkn_lt,
        isLRkOptimal_smallLengthCode F hx hk1 hkn_lt hnm⟩
    · obtain ⟨C, hfin, hnd, hfws⟩ :=
        (exists_isNondegenerate_isFWSRankCode_iff_lt_two_pow F E hk1 le_rfl hnm).mpr
          Nat.lt_two_pow_self
      exact ⟨C, hfin, hfws.isLRkOptimal hnd⟩
  · have hgt : Module.finrank F E < n := not_le.mp hnm
    obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
    exact ⟨largeLengthCode x hgt hkn hn, finrank_largeLengthCode x hgt hkn hn,
      isLRkOptimal_largeLengthCode F hgt hkn hn rfl hx⟩

/-- **Existence of $L_{\mathrm{rk}}$-optimal codes (parameter-tuple form)**: for every prime power
`q` and `1 ≤ m`, `1 ≤ k ≤ n ≤ k * m`, a `k`-dimensional $L_{\mathrm{rk}}$-optimal code exists. -/
theorem exists_isLRkOptimal_params {n m k q : ℕ} (hq : IsPrimePow q) (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * m) :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (C : TauCeti.LinearCode E (Fin n)), Nat.card F = q ∧ Module.finrank F E = m ∧
        Module.finrank E C = k ∧ IsLRkOptimal F C := by
  obtain ⟨F, E, iF, iE, iA, iFin, hcard, hdeg⟩ := exists_finiteField_extension hq hm
  obtain ⟨C, hkC, hopt⟩ := exists_isLRkOptimal F E hk1 hkn (hdeg.symm ▸ hn)
  exact ⟨F, E, iF, iE, iA, iFin, C, hcard, hdeg, hkC, hopt⟩

/-- For every prime power `q` and admissible parameters `1 ≤ m`, `1 ≤ k`, `k ≤ n`, `n ≤ k * m`,
`maxNumRankWeights n m k q` belongs to `achievableRankSpectrumSizes n m k q`. -/
theorem maxNumRankWeights_mem_achievableRankSpectrumSizes {n m k q : ℕ} (hq : IsPrimePow q)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q ∈ achievableRankSpectrumSizes n m k q := by
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm
  obtain ⟨C, hkC, hopt⟩ := exists_isLRkOptimal F E hk1 hkn (hdeg.symm ▸ hn)
  rw [achievableRankSpectrumSizes_eq_achievableCodeSpectrumSizes F E hcard hdeg,
    maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg, achievableCodeSpectrumSizes_def]
  obtain ⟨hnd, hnc⟩ := (isLRkOptimal_def F C).mp hopt
  exact ⟨C, hkC, hnd, (hkC ▸ hnc).symm⟩

/-- Every full weight spectrum (FWS) code of length `1 ≤ n ≤ [E : F]` is automatically
nondegenerate over `F`, because a codeword of rank weight `n` has `F`-linearly independent
coordinates. -/
theorem IsFWSRankCode.isNondegenerateRankCode_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hn1 : 1 ≤ n)
    (hnm : n ≤ Module.finrank F E) (hfws : IsFWSRankCode F C) :
    IsNondegenerateRankCode F C := by
  have hn_mem : n ∈ rankWeightSpectrum F C := by
    rw [(isFWSRankCode_def F C).mp hfws, min_eq_right hnm]
    exact ⟨hn1, le_rfl⟩
  obtain ⟨c, hc, -, hwt⟩ := (mem_rankWeightSpectrum_iff F).mp hn_mem
  let L : (Fin n → F) →ₗ[F] E := Fintype.linearCombination F c
  have hdim := L.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination F c, ← entrySpan_def, ← rankWeight_def, hwt,
    Module.finrank_fin_fun] at hdim
  have hker : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [isNondegenerateRankCode_iff_forall_ne_zero_dotProduct]
  intro a ha
  refine ⟨c, hc, fun hdot ↦ ha ?_⟩
  have hLa : L a = 0 := by
    simpa [L, Fintype.linearCombination_apply, dotProduct, Algebra.smul_def] using hdot
  exact (Submodule.mem_bot F).mp (hker ▸ hLa)

/-- **Small-length coincidence of $L_{\mathrm{rk}}$-optimality and FWS (`n ≤ [E : F]`,
`n < 2 ^ k`)**: for any `k`-dimensional code `C ≤ (Fin n → E)` with `1 ≤ k`, `n ≤ [E : F]`, and
`n < 2 ^ k` (without assuming `C` is nondegenerate beforehand), `IsLRkOptimal F C` holds if and
only if `IsFWSRankCode F C`. -/
theorem isLRkOptimal_iff_isFWSRankCode_of_le (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k) (hnm : n ≤ Module.finrank F E)
    (hlt : n < 2 ^ k) :
    IsLRkOptimal F C ↔ IsFWSRankCode F C := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hkn : k ≤ n := hk ▸ (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
  constructor
  · intro hopt
    obtain ⟨-, hcard⟩ := (isLRkOptimal_def F C).mp hopt
    rw [hk, maxCodeWeightSpectrumSize_eq_of_le_finrank F E hk1 hkn hnm,
      smallLengthParam_of_lt_two_pow hk1 hlt] at hcard
    rw [isFWSRankCode_iff_ncard_eq, min_eq_right hnm]
    omega
  · intro hfws
    exact hfws.isLRkOptimal (hfws.isNondegenerateRankCode_of_le (hk1.trans hkn) hnm)

/-- **Large-length coincidence of $L_{\mathrm{rk}}$-optimality and FWS under `a < 2 ^ (t + 2)`**:
for any nondegenerate `k`-dimensional code `C ≤ (Fin n → E)` with `[E : F] = m < n` and
`largeLengthA n m k < 2 ^ (largeLengthT n m k + 2)`, `IsLRkOptimal F C ↔ IsFWSRankCode F C`. -/
theorem isLRkOptimal_iff_isFWSRankCode_of_gt_of_largeLengthA_lt (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hm : Module.finrank F E = m) (hk : Module.finrank E C = k) (hmn : m < n)
    (hnd : IsNondegenerateRankCode F C)
    (hlt : largeLengthA n m k < 2 ^ (largeLengthT n m k + 2)) :
    IsLRkOptimal F C ↔ IsFWSRankCode F C := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hkn : k ≤ n := hk ▸ (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
  have hn : n ≤ k * m := by
    have h := length_le_mul_finrank_of_isNondegenerateRankCode F hnd
    rwa [hk, hm] at h
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  constructor
  · intro hopt
    obtain ⟨-, hcard⟩ := (isLRkOptimal_def F C).mp hopt
    have hh1 : largeLengthParam n m k = 1 := (largeLengthParam_eq_one_iff n m k).mpr hlt
    rw [hk, maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (hm ▸ hmn) hkn (hm ▸ hn), hm,
      hh1] at hcard
    rw [isFWSRankCode_iff_ncard_eq, hm, min_eq_left hmn.le]
    omega
  · intro hfws
    exact hfws.isLRkOptimal hnd

/-- **Large-length coincidence of $L_{\mathrm{rk}}$-optimality and FWS under `n < 2 ^ (t + 2)`**:
for any nondegenerate `k`-dimensional code `C ≤ (Fin n → E)` with `[E : F] = m < n` and
`n < 2 ^ (largeLengthT n m k + 2)`, `IsLRkOptimal F C ↔ IsFWSRankCode F C`. -/
theorem isLRkOptimal_iff_isFWSRankCode_of_gt (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {n m k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hm : Module.finrank F E = m) (hk : Module.finrank E C = k) (hmn : m < n)
    (hnd : IsNondegenerateRankCode F C) (hlt : n < 2 ^ (largeLengthT n m k + 2)) :
    IsLRkOptimal F C ↔ IsFWSRankCode F C :=
  isLRkOptimal_iff_isFWSRankCode_of_gt_of_largeLengthA_lt F hm hk hmn hnd
    ((largeLengthA_le_length n m k).trans_lt hlt)

/-- **Unified cross-regime FWS-optimality coincidence**: for any nondegenerate `k`-dimensional
code `C ≤ (Fin n → E)` with `1 ≤ k` and `[E : F] = m`, under either `n ≤ m ∧ n < 2 ^ k` or
`m < n ∧ n < 2 ^ (largeLengthT n m k + 2)`, `IsLRkOptimal F C ↔ IsFWSRankCode F C`. -/
theorem isLRkOptimal_iff_isFWSRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {n m k : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hm : Module.finrank F E = m)
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k) (hnd : IsNondegenerateRankCode F C)
    (hregime : (n ≤ m ∧ n < 2 ^ k) ∨ (m < n ∧ n < 2 ^ (largeLengthT n m k + 2))) :
    IsLRkOptimal F C ↔ IsFWSRankCode F C := by
  rcases hregime with ⟨hnm, hlt⟩ | ⟨hmn, hlt⟩
  · exact isLRkOptimal_iff_isFWSRankCode_of_le F hk hk1 (hm ▸ hnm) hlt
  · exact isLRkOptimal_iff_isFWSRankCode_of_gt F hm hk hmn hnd hlt

/-- Spectrum sizes achieved by arbitrary (possibly degenerate) `[n, k]` codes over `E / F`. -/
def unrestrictedAchievableCodeSpectrumSizes (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k : ℕ) : Set ℕ :=
  { s : ℕ | ∃ C : TauCeti.LinearCode E (Fin n),
      Module.finrank E C = k ∧ s = (rankWeightSpectrum F C).ncard }

/-- Maximum nonzero rank-weight count of an arbitrary `[n, k]` code over `E / F`. -/
def unrestrictedMaxCodeWeightSpectrumSize (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k : ℕ) : ℕ := sSup (unrestrictedAchievableCodeSpectrumSizes F E n k)

/-- Spectrum sizes achieved by arbitrary (possibly degenerate) `[n, k]_{q^m/q}` codes. -/
def unrestrictedAchievableRankSpectrumSizes (n m k q : ℕ) : Set ℕ :=
  { s : ℕ | ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (C : TauCeti.LinearCode E (Fin n)), Nat.card F = q ∧ Module.finrank F E = m ∧
        Module.finrank E C = k ∧ s = (rankWeightSpectrum F C).ncard }

/-- Maximum nonzero rank-weight count of an arbitrary `[n, k]_{q^m/q}` code. -/
def unrestrictedMaxNumRankWeights (n m k q : ℕ) : ℕ :=
  sSup (unrestrictedAchievableRankSpectrumSizes n m k q)

/-- For `1 ≤ k ≤ n ≤ m`, allowing degenerate codes does not change the maximum weight count. -/
theorem unrestrictedMaxNumRankWeights_eq_of_le {n m k q : ℕ} (hq : IsPrimePow q) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hnm : n ≤ m) :
    unrestrictedMaxNumRankWeights n m k q = maxNumRankWeights n m k q := by
  have hsub : achievableRankSpectrumSizes n m k q ⊆
      unrestrictedAchievableRankSpectrumSizes n m k q := fun _ hs ↦ by
    obtain ⟨F, E, iF, iE, iA, iFin, C, hc, hm, hk, -, rfl⟩ :=
      (achievableRankSpectrumSizes_def n m k q ▸ hs)
    exact ⟨F, E, iF, iE, iA, iFin, C, hc, hm, hk, rfl⟩
  have hne : (achievableRankSpectrumSizes n m k q).Nonempty :=
    ⟨_, maxNumRankWeights_mem_achievableRankSpectrumSizes hq (hk1.trans (hkn.trans hnm))
      hk1 hkn (hnm.trans (Nat.le_mul_of_pos_left m hk1))⟩
  have hbd : ∀ s ∈ unrestrictedAchievableRankSpectrumSizes n m k q,
      s ≤ n - smallLengthParam n k + 1 := fun _ ⟨F, _, _, _, _, _, C, _, _, hk, hs⟩ ↦
    hs ▸ hk ▸ ncard_rankWeightSpectrum_le_sub_smallLengthParam F C
  refine le_antisymm ?_ (by rw [maxNumRankWeights_def]; exact csSup_le_csSup ⟨_, hbd⟩ hne hsub)
  rw [maxNumRankWeights_eq_of_le hq hk1 hkn hnm]; exact csSup_le (hne.mono hsub) hbd

/-- In the large-length regime `n > m`, dropping nondegeneracy strictly increases the maximum
number of nonzero weights: at `(n, m, k, q) = (4, 3, 2, 2)`, `maxNumRankWeights 4 3 2 2 = 2`,
whereas zero-padding a `[3, 2]_{2^3/2}` FWS code yields a degenerate `[4, 2]_{2^3/2}` code `C`
with `rankWeightSpectrum (ZMod 2) C = {1, 2, 3}`, so `unrestrictedMaxNumRankWeights 4 3 2 2 = 3`. -/
theorem unrestricted_wlog_counterexample_four_three_two :
    maxNumRankWeights 4 3 2 2 = 2 ∧
    (∃ C : TauCeti.LinearCode (GaloisField 2 3) (Fin 4),
      Module.finrank (GaloisField 2 3) C = 2 ∧
      ¬ IsNondegenerateRankCode (ZMod 2) C ∧
      rankWeightSpectrum (ZMod 2) C = Set.Icc 1 3) ∧
    unrestrictedMaxNumRankWeights 4 3 2 2 = 3 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  obtain ⟨C₀, hfin0, -, hfws0⟩ := (exists_isNondegenerate_isFWSRankCode_iff_lt_two_pow
    (ZMod 2) (GaloisField 2 3) (n := 3) (k := 2) (by decide) (by decide) hm.ge).mpr (by decide)
  let pad : (Fin 3 → GaloisField 2 3) →ₗ[GaloisField 2 3] (Fin 4 → GaloisField 2 3) :=
    { toFun := fun v i ↦ if h : (i : ℕ) < 3 then v ⟨i, h⟩ else 0
      map_add' := fun u v ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun a v ↦ by ext i; dsimp; split_ifs <;> simp }
  have hinj : Function.Injective pad := fun u v h ↦
    funext fun i ↦ by simpa [pad, i.2] using congrFun h i.castSucc
  let C : TauCeti.LinearCode (GaloisField 2 3) (Fin 4) := C₀.map pad
  have hfinC : Module.finrank (GaloisField 2 3) C = 2 :=
    ((Submodule.equivMapOfInjective pad hinj C₀).symm.finrank_eq).trans hfin0
  have hwt (v) : rankWeight (ZMod 2) (pad v) = rankWeight (ZMod 2) v := by
    have hr : Set.range (pad v) = insert 0 (Set.range v) := by
      ext y; simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_range, Set.mem_insert_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ if h : (i : ℕ) < 3 then Or.inr ⟨⟨i, h⟩, by simpa [h] using hi⟩
        else Or.inl (by simpa [h] using hi.symm), fun h ↦ h.elim (fun hy ↦ ⟨3, by simp [hy]⟩)
        (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [j.2, hj]⟩)⟩
    rw [rankWeight_def, rankWeight_def, entrySpan_def, entrySpan_def, hr,
      Submodule.span_insert_zero]
  have hspecC : rankWeightSpectrum (ZMod 2) C = Set.Icc 1 3 := by
    have h0 : rankWeightSpectrum (ZMod 2) C₀ = Set.Icc 1 3 := by
      simpa [hm] using (isFWSRankCode_def (ZMod 2) C₀).mp hfws0
    rw [← h0]; ext w; simp only [mem_rankWeightSpectrum_iff, C, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hne, hw⟩ ↦ ⟨v, hv, fun h ↦ hne (by simp [h]),
      (hwt v).symm.trans hw⟩,
      fun ⟨v, hv, hne, hw⟩ ↦ ⟨pad v, ⟨v, hv, rfl⟩, fun h ↦ hne (hinj (by simpa using h)),
        (hwt v).trans hw⟩⟩
  have hub : ∀ s ∈ unrestrictedAchievableRankSpectrumSizes 4 3 2 2, s ≤ 3 := by
    rintro s ⟨F, E, _, _, _, _, C', -, hm', -, rfl⟩
    have _ : FiniteDimensional F E := Module.Finite.of_finite
    exact (hm' ▸ ncard_rankWeightSpectrum_le_min F C').trans (min_le_left 3 4)
  have hmem3 : 3 ∈ unrestrictedAchievableRankSpectrumSizes 4 3 2 2 :=
    ⟨ZMod 2, GaloisField 2 3, inferInstance, inferInstance, inferInstance, inferInstance, C,
      Nat.card_zmod 2, hm, hfinC, by rw [hspecC, ← Finset.coe_Icc, Set.ncard_coe_finset]; rfl⟩
  refine ⟨(by rw [maxNumRankWeights_eq_of_gt (by decide) (by decide) (by decide) (by decide)]
              simp only [largeLengthParam_def, largeLengthA_def, largeLengthT_def]; decide),
    ⟨C, hfinC, ?_, hspecC⟩, le_antisymm (csSup_le ⟨3, hmem3⟩ hub) (le_csSup ⟨3, hub⟩ hmem3)⟩
  rw [isNondegenerateRankCode_iff_forall_ne_zero_dotProduct]; intro h
  obtain ⟨_, ⟨v, -, rfl⟩, hne⟩ := h ![0, 0, 0, 1] (by decide)
  exact hne (by simp [dotProduct, Fin.sum_univ_four, pad])

end OptimalityAndFWS

/-! ### 4. Inequivalent $L_{\mathrm{rk}}$-Optimal Codes and Distinct Optimal Weight Spectra -/

section InequivalentOptimalCodes

private lemma gl_mul_inv_opt {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) : A.1 * (A⁻¹).1 = 1 := A.val_inv

/-- Rank-metric code equivalence preserves the existence of `ι`-indexed `E`-linearly independent
families of codewords of prescribed rank weight `w`. -/
theorem AreEquivalentRankCodes.exists_linearIndependent_of_rankWeight {F E ι : Type*} [Field F]
    [Field E] [Algebra F E] {n w : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (heq : AreEquivalentRankCodes F C C') {v : ι → Fin n → E} (hv : ∀ i, v i ∈ C)
    (hwt : ∀ i, rankWeight F (v i) = w) (hli : LinearIndependent E v) :
    ∃ v' : ι → Fin n → E,
      (∀ i, v' i ∈ C') ∧ (∀ i, rankWeight F (v' i) = w) ∧ LinearIndependent E v' := by
  obtain ⟨A, rfl⟩ := (areEquivalentRankCodes_def F C C').mp heq
  let f : (Fin n → E) →ₗ[E] (Fin n → E) := Matrix.vecMulLinear (A.1.map (algebraMap F E))
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have hmul : ∀ z : Fin n → E, (z ᵥ* A.1.map (algebraMap F E)) ᵥ*
        (A⁻¹).1.map (algebraMap F E) = z := fun z ↦ by
      rw [vecMul_vecMul, ← Matrix.map_mul, gl_mul_inv_opt,
        Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]
    have hcongr := congrArg (fun z ↦ z ᵥ* (A⁻¹).1.map (algebraMap F E)) hxy
    dsimp [f] at hcongr
    rwa [hmul, hmul] at hcongr
  refine ⟨fun i ↦ f (v i), fun i ↦ Submodule.mem_map_of_mem (hv i),
    fun i ↦ (rankWeight_vecMul_map_gl F (v i) A).trans (hwt i),
    hli.map' f (LinearMap.ker_eq_bot.mpr hf_inj)⟩

/-- The first $[9, 3]$ block-power code $\mathcal{C}_1 = \mathcal{C}_{\lambda, (5, 2, 2)}$. -/
def exampleOptimalCode₁ {E : Type*} [Field E] (lam : E) : TauCeti.LinearCode E (Fin 9) :=
  blockPowerCode lam ![5, 2, 2] (by decide)

/-- The second $[9, 3]$ block-power code $\mathcal{C}_2 = \mathcal{C}_{\lambda, (4, 3, 2)}$. -/
def exampleOptimalCode₂ {E : Type*} [Field E] (lam : E) : TauCeti.LinearCode E (Fin 9) :=
  blockPowerCode lam ![4, 3, 2] (by decide)

/-- The third $[9, 3]$ block-power code $\mathcal{C}_3 = \mathcal{C}_{\lambda, (5, 3, 1)}$. -/
def exampleOptimalCode₃ {E : Type*} [Field E] (lam : E) : TauCeti.LinearCode E (Fin 9) :=
  blockPowerCode lam ![5, 3, 1] (by decide)

/-- Unfolding characterization of `exampleOptimalCode₁`. -/
theorem exampleOptimalCode₁_def {E : Type*} [Field E] (lam : E) :
    exampleOptimalCode₁ lam = blockPowerCode lam ![5, 2, 2] (by decide) := by rfl

/-- Unfolding characterization of `exampleOptimalCode₂`. -/
theorem exampleOptimalCode₂_def {E : Type*} [Field E] (lam : E) :
    exampleOptimalCode₂ lam = blockPowerCode lam ![4, 3, 2] (by decide) := by rfl

/-- Unfolding characterization of `exampleOptimalCode₃`. -/
theorem exampleOptimalCode₃_def {E : Type*} [Field E] (lam : E) :
    exampleOptimalCode₃ lam = blockPowerCode lam ![5, 3, 1] (by decide) := by rfl

/-- At `(n, m, k) = (9, 6, 3)` over a finite extension `E / F` of degree `6`,
`maxCodeWeightSpectrumSize F E 9 3 = 5`. -/
theorem maxCodeWeightSpectrumSize_nine_three (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] (hm : Module.finrank F E = 6) :
    maxCodeWeightSpectrumSize F E 9 3 = 5 := by
  rw [maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (by omega) (by decide) (by omega), hm,
    largeLengthParam_def, largeLengthA_def, largeLengthT_def]
  decide

/-- Dimensions and nondegeneracy of `exampleOptimalCode₁`, `exampleOptimalCode₂`, and
`exampleOptimalCode₃`. -/
theorem finrank_and_nondegenerate_exampleOptimalCodes (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {lam : E} (hm : Module.finrank F E = 6)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    (Module.finrank E (exampleOptimalCode₁ lam) = 3 ∧
      IsNondegenerateRankCode F (exampleOptimalCode₁ lam)) ∧
    (Module.finrank E (exampleOptimalCode₂ lam) = 3 ∧
      IsNondegenerateRankCode F (exampleOptimalCode₂ lam)) ∧
    (Module.finrank E (exampleOptimalCode₃ lam) = 3 ∧
      IsNondegenerateRankCode F (exampleOptimalCode₃ lam)) := by
  rw [exampleOptimalCode₁_def, exampleOptimalCode₂_def, exampleOptimalCode₃_def]
  refine ⟨⟨finrank_blockPowerCode lam (fun i ↦ by fin_cases i <;> decide) (by decide),
      isNondegenerateRankCode_blockPowerCode F hlam (fun i ↦ by fin_cases i <;> decide)
        (fun i ↦ by rw [hm]; fin_cases i <;> decide) (by decide)⟩,
    ⟨finrank_blockPowerCode lam (fun i ↦ by fin_cases i <;> decide) (by decide),
      isNondegenerateRankCode_blockPowerCode F hlam (fun i ↦ by fin_cases i <;> decide)
        (fun i ↦ by rw [hm]; fin_cases i <;> decide) (by decide)⟩,
    ⟨finrank_blockPowerCode lam (fun i ↦ by fin_cases i <;> decide) (by decide),
      isNondegenerateRankCode_blockPowerCode F hlam (fun i ↦ by fin_cases i <;> decide)
        (fun i ↦ by rw [hm]; fin_cases i <;> decide) (by decide)⟩⟩

/-- `exampleOptimalCode₁ lam` has rank-weight spectrum `Set.Icc 2 6 = {2, 3, 4, 5, 6}` and is
$L_{\mathrm{rk}}$-optimal. -/
theorem rankWeightSpectrum_exampleOptimalCode₁ (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {lam : E} (hm : Module.finrank F E = 6)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    rankWeightSpectrum F (exampleOptimalCode₁ lam) = Set.Icc 2 6 ∧
      IsLRkOptimal F (exampleOptimalCode₁ lam) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hpsi : psiPartition 9 3 = ![5, 2, 2] := by ext i; fin_cases i <;> simp [psiPartition_apply]
  have hcode : exampleOptimalCode₁ lam =
      blockPowerCode lam (psiPartition 9 3) (sum_psiPartition 9 (by decide)) := by
    rw [exampleOptimalCode₁_def]; congr 1; exact hpsi.symm
  have hspec : rankWeightSpectrum F (exampleOptimalCode₁ lam) = Set.Icc 2 6 := by
    rw [hcode, rankWeightSpectrum_blockPowerCode_psiPartition F hlam (by decide) (by decide)
      (fun i ↦ by rw [hpsi, hm]; fin_cases i <;> decide) (sum_psiPartition 9 (by decide)), hm]
    rfl
  obtain ⟨⟨hfin, hnd⟩, -, -⟩ := finrank_and_nondegenerate_exampleOptimalCodes F hm hlam
  refine ⟨hspec, (isLRkOptimal_def F _).mpr ⟨hnd, ?_⟩⟩
  rw [hspec, hfin, maxCodeWeightSpectrumSize_nine_three F E hm, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]

/-- `exampleOptimalCode₂ lam` also has rank-weight spectrum `Set.Icc 2 6 = {2, 3, 4, 5, 6}` and is
$L_{\mathrm{rk}}$-optimal. -/
theorem rankWeightSpectrum_exampleOptimalCode₂ (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {lam : E} (hm : Module.finrank F E = 6)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    rankWeightSpectrum F (exampleOptimalCode₂ lam) = Set.Icc 2 6 ∧
      IsLRkOptimal F (exampleOptimalCode₂ lam) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨-, ⟨hfin, hnd⟩, -⟩ := finrank_and_nondegenerate_exampleOptimalCodes F hm hlam
  have hsum432 : ∑ i : Fin 3, ![4, 3, 2] i = 9 := by decide
  have hmin : minRankDist F (exampleOptimalCode₂ lam) = 2 := by
    rw [exampleOptimalCode₂_def, minRankDist_blockPowerCode F hlam (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by rw [hm]; fin_cases i <;> decide)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hsum432]
    rfl
  have hne_bot : exampleOptimalCode₂ lam ≠ ⊥ := ne_bot_of_isNondegenerateRankCode F (by decide) hnd
  have h2_mem : 2 ∈ rankWeightSpectrum F (exampleOptimalCode₂ lam) :=
    hmin ▸ minRankDist_mem_rankWeightSpectrum F hne_bot
  have hpsi72 : psiPartition 7 2 = ![4, 3] := by ext i; fin_cases i <;> simp [psiPartition_apply]
  have hsub36 : Set.Icc 3 6 ⊆ rankWeightSpectrum F (exampleOptimalCode₂ lam) := by
    have hincl := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F lam
      (sum_psiPartition 7 (by decide)) hsum432
      (f := Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective _)
      (fun i ↦ by rw [hpsi72]; fin_cases i <;> rfl)
    have hspec72 := rankWeightSpectrum_blockPowerCode_psiPartition F hlam (u := 7) (v := 2)
      (by decide) (by decide) (fun i ↦ by rw [hpsi72, hm]; fin_cases i <;> decide)
      (sum_psiPartition 7 (by decide))
    rw [hm] at hspec72
    simpa [exampleOptimalCode₂_def, hspec72] using hincl
  have hspec : rankWeightSpectrum F (exampleOptimalCode₂ lam) = Set.Icc 2 6 := by
    refine Set.Subset.antisymm ?_ fun w ⟨hw2, hw6⟩ ↦ ?_
    · intro w hw
      obtain ⟨c, hc, hne, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw
      exact ⟨hmin ▸ minRankDist_le_rankWeight F hc hne, hm ▸ rankWeight_le_finrank F c⟩
    · rcases eq_or_lt_of_le hw2 with rfl | hgt
      · exact h2_mem
      · exact hsub36 ⟨by omega, hw6⟩
  refine ⟨hspec, (isLRkOptimal_def F _).mpr ⟨hnd, ?_⟩⟩
  rw [hspec, hfin, maxCodeWeightSpectrumSize_nine_three F E hm, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]

/-- `exampleOptimalCode₃ lam` has rank-weight spectrum `{1, 3, 4, 5, 6}` (distinct from
`Set.Icc 2 6`) and is $L_{\mathrm{rk}}$-optimal. -/
theorem rankWeightSpectrum_exampleOptimalCode₃ (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {lam : E} (hm : Module.finrank F E = 6)
    (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    rankWeightSpectrum F (exampleOptimalCode₃ lam) = {1, 3, 4, 5, 6} ∧
      rankWeightSpectrum F (exampleOptimalCode₃ lam) ≠
        rankWeightSpectrum F (exampleOptimalCode₁ lam) ∧
      IsLRkOptimal F (exampleOptimalCode₃ lam) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨-, -, ⟨hfin, hnd⟩⟩ := finrank_and_nondegenerate_exampleOptimalCodes F hm hlam
  have hsum531 : ∑ i : Fin 3, ![5, 3, 1] i = 9 := by decide
  have hsum31 : ∑ i : Fin 2, ![3, 1] i = 4 := by decide
  have hsum51 : ∑ i : Fin 2, ![5, 1] i = 6 := by decide
  have hincl31 : insert 1 (Set.Icc 3 4) ⊆ rankWeightSpectrum F (exampleOptimalCode₃ lam) := by
    have hpair := rankWeightSpectrum_blockPowerCode_pair F hlam (a := 3) (b := 1) (n := 4)
      (by decide) (by decide) hsum31 (by omega)
    have hsub := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F lam hsum31
      hsum531 (f := ![1, 2])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i ↦ by fin_cases i <;> rfl)
    rwa [hpair, ← exampleOptimalCode₃_def] at hsub
  have hincl51 : insert 1 (Set.Icc 5 6) ⊆ rankWeightSpectrum F (exampleOptimalCode₃ lam) := by
    have hpair := rankWeightSpectrum_blockPowerCode_pair F hlam (a := 5) (b := 1) (n := 6)
      (by decide) (by decide) hsum51 (by omega)
    have hsub := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F lam hsum51
      hsum531 (f := ![0, 2])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun i ↦ by fin_cases i <;> rfl)
    rwa [hpair, ← exampleOptimalCode₃_def] at hsub
  have hnot2 : 2 ∉ rankWeightSpectrum F (exampleOptimalCode₃ lam) := by
    intro h2
    obtain ⟨c, hc, -, hwt⟩ := (mem_rankWeightSpectrum_iff F).mp h2
    rw [exampleOptimalCode₃_def, blockPowerCode_def, Matrix.mem_generatedBy_iff] at hc
    obtain ⟨α, rfl⟩ := hc
    have hns_le : ∀ i : Fin 3, ![5, 3, 1] i ≤ Module.finrank F E := fun i ↦ by
      rw [hm]; fin_cases i <;> decide
    have hα0 : α 0 = 0 := by
      by_contra hne
      have hge := le_rankWeight_vecMul_blockPowerMatrix_of_ne_zero F hlam hns_le hsum531 hne
      simp only [Matrix.cons_val_zero, hwt] at hge; omega
    have hα1 : α 1 = 0 := by
      by_contra hne
      have hge := le_rankWeight_vecMul_blockPowerMatrix_of_ne_zero F hlam hns_le hsum531 hne
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hwt] at hge; omega
    have hle_span : entrySpan F (α ᵥ* blockPowerMatrix lam ![5, 3, 1] hsum531) ≤
        Submodule.map (LinearMap.mulLeft F (α 2)) (powerSpan F lam 1) := by
      rw [entrySpan_vecMul_blockPowerMatrix]
      refine iSup_le fun i ↦ ?_
      fin_cases i
      · simp [hα0]
      · simp [hα1]
      · exact le_rfl
    have hmap_le : Module.finrank F
        (Submodule.map (LinearMap.mulLeft F (α 2)) (powerSpan F lam 1)) ≤ 1 := by
      by_cases hα2 : α 2 = 0
      · rw [hα2, LinearMap.mulLeft_zero_eq_zero, Submodule.map_zero, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_map_mulLeft_of_ne_zero F hα2, finrank_powerSpan hlam (by omega)]
    have hdim_le := (Submodule.finrank_mono hle_span).trans hmap_le
    rw [← rankWeight_def, hwt] at hdim_le
    omega
  have hspec : rankWeightSpectrum F (exampleOptimalCode₃ lam) = {1, 3, 4, 5, 6} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro w hw
      have hbounds : 1 ≤ w ∧ w ≤ 6 := by
        have hsub := rankWeightSpectrum_subset_Icc F (exampleOptimalCode₃ lam) hw
        rwa [hm, show min 6 9 = 6 by decide] at hsub
      have hw_ne2 : w ≠ 2 := fun h2 ↦ hnot2 (h2 ▸ hw)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hincl31 (Set.mem_insert 1 _)
      · exact hincl31 (Set.mem_insert_of_mem 1 ⟨by decide, by decide⟩)
      · exact hincl31 (Set.mem_insert_of_mem 1 ⟨by decide, by decide⟩)
      · exact hincl51 (Set.mem_insert_of_mem 1 ⟨by decide, by decide⟩)
      · exact hincl51 (Set.mem_insert_of_mem 1 ⟨by decide, by decide⟩)
  have hne_spec : rankWeightSpectrum F (exampleOptimalCode₃ lam) ≠
      rankWeightSpectrum F (exampleOptimalCode₁ lam) := by
    rw [hspec, (rankWeightSpectrum_exampleOptimalCode₁ F hm hlam).1]
    intro heq
    have h2 : (2 : ℕ) ∈ ({1, 3, 4, 5, 6} : Set ℕ) := heq.symm ▸ ⟨by decide, by decide⟩
    simp at h2
  have hncard5 : ({1, 3, 4, 5, 6} : Set ℕ).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_singleton]
  refine ⟨hspec, hne_spec, (isLRkOptimal_def F _).mpr ⟨hnd, ?_⟩⟩
  rw [hspec, hncard5, hfin, maxCodeWeightSpectrumSize_nine_three F E hm]

/-- `exampleOptimalCode₁ lam` contains two `E`-linearly independent codewords of rank weight `2`. -/
theorem exists_two_linearIndependent_rankWeight_two_exampleOptimalCode₁ (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {lam : E}
    (hm : Module.finrank F E = 6) (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    ∃ v : Fin 2 → Fin 9 → E,
      (∀ i, v i ∈ exampleOptimalCode₁ lam) ∧
      (∀ i, rankWeight F (v i) = 2) ∧
      LinearIndependent E v := by
  have hsum522 : ∑ i : Fin 3, ![5, 2, 2] i = 9 := by decide
  let G₁ := blockPowerMatrix lam ![5, 2, 2] hsum522
  let α : Fin 2 → Fin 3 → E := ![![0, 1, 0], ![0, 0, 1]]
  let v : Fin 2 → Fin 9 → E := fun r ↦ α r ᵥ* G₁
  have hv_mem : ∀ r, v r ∈ exampleOptimalCode₁ lam := fun r ↦ by
    rw [exampleOptimalCode₁_def, blockPowerCode_def, Matrix.mem_generatedBy_iff]
    exact ⟨α r, rfl⟩
  have hv_span : ∀ r : Fin 2, entrySpan F (v r) = powerSpan F lam 2 := fun r ↦ by
    dsimp only [v, G₁]
    rw [entrySpan_vecMul_blockPowerMatrix]
    fin_cases r <;> refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · fin_cases i <;> simp [α, LinearMap.mulLeft_one]
    · refine le_trans ?_ (le_iSup
        (fun i : Fin 3 ↦ Submodule.map (LinearMap.mulLeft F (α 0 i))
          (powerSpan F lam (![5, 2, 2] i))) 1)
      simp [α, LinearMap.mulLeft_one]
    · fin_cases i <;> simp [α, LinearMap.mulLeft_one]
    · refine le_trans ?_ (le_iSup
        (fun i : Fin 3 ↦ Submodule.map (LinearMap.mulLeft F (α 1 i))
          (powerSpan F lam (![5, 2, 2] i))) 2)
      simp [α, LinearMap.mulLeft_one]
  have hv_wt : ∀ r : Fin 2, rankWeight F (v r) = 2 := fun r ↦ by
    rw [rankWeight_def, hv_span r, finrank_powerSpan hlam (by omega)]
  have hli_row : LinearIndependent E G₁.row :=
    linearIndependent_row_blockPowerMatrix lam (fun i ↦ by fin_cases i <;> decide) hsum522
  have hli_v : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : (c 0 • α 0 + c 1 • α 1) ᵥ* G₁ = 0 := by
      simpa [v, Fin.sum_univ_two, add_vecMul, smul_vecMul] using hc
    have hcomb : c 0 • α 0 + c 1 • α 1 = 0 := funext fun j ↦
      Fintype.linearIndependent_iff.mp hli_row (c 0 • α 0 + c 1 • α 1)
        (by simpa [Matrix.vecMul_eq_sum, Matrix.row_def] using hsum) j
    intro r; fin_cases r
    · simpa [α] using congrFun hcomb 1
    · simpa [α] using congrFun hcomb 2
  exact ⟨v, hv_mem, hv_wt, hli_v⟩

/-- `exampleOptimalCode₂ lam` does **not** contain two `E`-linearly independent codewords of rank
weight `2`, since every rank-`2` codeword is supported solely on the third block. -/
theorem not_exists_two_linearIndependent_rankWeight_two_exampleOptimalCode₂ (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {lam : E}
    (hm : Module.finrank F E = 6) (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    ¬ ∃ v : Fin 2 → Fin 9 → E,
      (∀ i, v i ∈ exampleOptimalCode₂ lam) ∧
      (∀ i, rankWeight F (v i) = 2) ∧
      LinearIndependent E v := by
  rintro ⟨v, hv_mem, hv_wt, hli⟩
  have hsum432 : ∑ i : Fin 3, ![4, 3, 2] i = 9 := by decide
  let G₂ := blockPowerMatrix lam ![4, 3, 2] hsum432
  have hns_le : ∀ i : Fin 3, ![4, 3, 2] i ≤ Module.finrank F E := fun i ↦ by
    rw [hm]; fin_cases i <;> decide
  have hex_c : ∀ r : Fin 2, ∃ c : E, c ≠ 0 ∧ v r = c • ((![0, 0, 1] : Fin 3 → E) ᵥ* G₂) := by
    intro r
    have hmem := hv_mem r
    rw [exampleOptimalCode₂_def, blockPowerCode_def, Matrix.mem_generatedBy_iff] at hmem
    obtain ⟨α, hα⟩ := hmem
    have hα0 : α 0 = 0 := by
      by_contra hne
      have hge := le_rankWeight_vecMul_blockPowerMatrix_of_ne_zero F hlam hns_le hsum432 hne
      rw [hα, hv_wt r] at hge; simp at hge
    have hα1 : α 1 = 0 := by
      by_contra hne
      have hge := le_rankWeight_vecMul_blockPowerMatrix_of_ne_zero F hlam hns_le hsum432 hne
      rw [hα, hv_wt r] at hge; simp at hge
    have hα_eq : α = α 2 • (![0, 0, 1] : Fin 3 → E) := by
      ext i; fin_cases i <;> simp [hα0, hα1]
    have hvr : v r = α 2 • ((![0, 0, 1] : Fin 3 → E) ᵥ* G₂) := by
      rw [← hα]; conv_lhs => rw [hα_eq]
      rw [smul_vecMul]
    have hα2_ne : α 2 ≠ 0 := by
      intro h0
      have hv0 : v r = 0 := by rw [hvr, h0, zero_smul]
      have := hv_wt r
      rw [hv0, rankWeight_zero] at this; omega
    exact ⟨α 2, hα2_ne, hvr⟩
  obtain ⟨c₀, hc₀_ne, hv0⟩ := hex_c 0
  obtain ⟨c₁, -, hv1⟩ := hex_c 1
  have hrel : ∑ r : Fin 2, (![c₁, -c₀] r) • v r = 0 := by
    rw [Fin.sum_univ_two, hv0, hv1]
    simp [smul_smul, mul_comm c₁ c₀]
  exact hc₀_ne
    (neg_eq_zero.mp (by simpa using Fintype.linearIndependent_iff.mp hli ![c₁, -c₀] hrel 1))

/-- **Inequivalence of $\mathcal{C}_1$ and $\mathcal{C}_2$**: although both $[9, 3]$ codes are
$L_{\mathrm{rk}}$-optimal with identical weight spectrum $\{2, 3, 4, 5, 6\}$, they are not
equivalent rank-metric codes. -/
theorem not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₂ (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {lam : E}
    (hm : Module.finrank F E = 6) (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    ¬ AreEquivalentRankCodes F (exampleOptimalCode₁ lam) (exampleOptimalCode₂ lam) := by
  intro heq
  obtain ⟨v, hv, hwt, hli⟩ :=
    exists_two_linearIndependent_rankWeight_two_exampleOptimalCode₁ F hm hlam
  exact not_exists_two_linearIndependent_rankWeight_two_exampleOptimalCode₂ F hm hlam
    (heq.exists_linearIndependent_of_rankWeight hv hwt hli)

/-- $\mathcal{C}_1$ and $\mathcal{C}_3$ are inequivalent because their rank-weight spectra
differ. -/
theorem not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₃ (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {lam : E}
    (hm : Module.finrank F E = 6) (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    ¬ AreEquivalentRankCodes F (exampleOptimalCode₁ lam) (exampleOptimalCode₃ lam) := fun heq ↦
  (rankWeightSpectrum_exampleOptimalCode₃ F hm hlam).2.1 heq.rankWeightSpectrum_eq.symm

/-- $\mathcal{C}_2$ and $\mathcal{C}_3$ are inequivalent because their rank-weight spectra
differ. -/
theorem not_areEquivalentRankCodes_exampleOptimalCode₂_exampleOptimalCode₃ (F : Type*)
    {E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] {lam : E}
    (hm : Module.finrank F E = 6) (hlam : IntermediateField.adjoin F ({lam} : Set E) = ⊤) :
    ¬ AreEquivalentRankCodes F (exampleOptimalCode₂ lam) (exampleOptimalCode₃ lam) := by
  intro heq
  have h12 : rankWeightSpectrum F (exampleOptimalCode₂ lam) =
      rankWeightSpectrum F (exampleOptimalCode₁ lam) := by
    rw [(rankWeightSpectrum_exampleOptimalCode₂ F hm hlam).1,
      (rankWeightSpectrum_exampleOptimalCode₁ F hm hlam).1]
  exact (rankWeightSpectrum_exampleOptimalCode₃ F hm hlam).2.1
    (heq.rankWeightSpectrum_eq.symm.trans h12)

/-- Concrete non-vacuity witness over `GaloisField 2 6 / ZMod 2`: there exist three pairwise
inequivalent $L_{\mathrm{rk}}$-optimal $[9, 3]_{2^6/2}$ codes `C₁, C₂, C₃` such that `C₁` and `C₂`
share the weight spectrum `Set.Icc 2 6` while `C₃` achieves a distinct optimal weight spectrum
`{1, 3, 4, 5, 6}`. -/
theorem exists_inequivalent_isLRkOptimal_and_distinct_spectra :
    ∃ C₁ C₂ C₃ : TauCeti.LinearCode (GaloisField 2 6) (Fin 9),
      Module.finrank (GaloisField 2 6) C₁ = 3 ∧
      Module.finrank (GaloisField 2 6) C₂ = 3 ∧
      Module.finrank (GaloisField 2 6) C₃ = 3 ∧
      IsLRkOptimal (ZMod 2) C₁ ∧ IsLRkOptimal (ZMod 2) C₂ ∧ IsLRkOptimal (ZMod 2) C₃ ∧
      rankWeightSpectrum (ZMod 2) C₁ = Set.Icc 2 6 ∧
      rankWeightSpectrum (ZMod 2) C₂ = Set.Icc 2 6 ∧
      rankWeightSpectrum (ZMod 2) C₃ = {1, 3, 4, 5, 6} ∧
      ¬ AreEquivalentRankCodes (ZMod 2) C₁ C₂ ∧
      ¬ AreEquivalentRankCodes (ZMod 2) C₁ C₃ ∧
      ¬ AreEquivalentRankCodes (ZMod 2) C₂ C₃ := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 :=
    GaloisField.finrank 2 (by decide : 6 ≠ 0)
  have _ : FiniteDimensional (ZMod 2) (GaloisField 2 6) := Module.Finite.of_finite
  obtain ⟨lam, hlam⟩ := exists_primitiveElement_of_finite (ZMod 2) (GaloisField 2 6)
  obtain ⟨⟨hf1, -⟩, ⟨hf2, -⟩, ⟨hf3, -⟩⟩ :=
    finrank_and_nondegenerate_exampleOptimalCodes (ZMod 2) hm hlam
  obtain ⟨hs1, ho1⟩ := rankWeightSpectrum_exampleOptimalCode₁ (ZMod 2) hm hlam
  obtain ⟨hs2, ho2⟩ := rankWeightSpectrum_exampleOptimalCode₂ (ZMod 2) hm hlam
  obtain ⟨hs3, -, ho3⟩ := rankWeightSpectrum_exampleOptimalCode₃ (ZMod 2) hm hlam
  exact ⟨exampleOptimalCode₁ lam, exampleOptimalCode₂ lam, exampleOptimalCode₃ lam,
    hf1, hf2, hf3, ho1, ho2, ho3, hs1, hs2, hs3,
    not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₂ (ZMod 2) hm hlam,
    not_areEquivalentRankCodes_exampleOptimalCode₁_exampleOptimalCode₃ (ZMod 2) hm hlam,
    not_areEquivalentRankCodes_exampleOptimalCode₂_exampleOptimalCode₃ (ZMod 2) hm hlam⟩

end InequivalentOptimalCodes

/-! ### 5. Matrix Rank-Metric MWS Bound and Diagonal Hamming Embedding -/

section MatrixMWSSetting

/-- Nonzero matrix-rank spectrum $\{\mathrm{rk}(A) : A \in M, A \neq 0\}$ of an `F`-linear matrix
code `M ≤ Matrix (Fin m) (Fin n) F`. -/
def matrixRankSpectrum {F : Type*} [Field F] {m n : ℕ}
    (M : Submodule F (Matrix (Fin m) (Fin n) F)) : Set ℕ :=
  { r : ℕ | ∃ A ∈ M, A ≠ 0 ∧ A.rank = r }

/-- Unfolding characterization of `matrixRankSpectrum`. -/
theorem matrixRankSpectrum_def {F : Type*} [Field F] {m n : ℕ}
    (M : Submodule F (Matrix (Fin m) (Fin n) F)) :
    matrixRankSpectrum M = { r : ℕ | ∃ A ∈ M, A ≠ 0 ∧ A.rank = r } := by rfl

/-- Membership characterization for `matrixRankSpectrum`. -/
@[simp, grind =]
theorem mem_matrixRankSpectrum_iff {F : Type*} [Field F] {m n : ℕ}
    {M : Submodule F (Matrix (Fin m) (Fin n) F)} {r : ℕ} :
    r ∈ matrixRankSpectrum M ↔ ∃ A ∈ M, A ≠ 0 ∧ A.rank = r := by rfl

/-- Nonzero Hamming-weight spectrum $\{\mathrm{wt}_H(c) : c \in C, c \neq 0\}$ of an `F`-linear
code `C ≤ (Fin n → F)`. -/
def hammingWeightSpectrum {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Set ℕ :=
  let _ := Classical.decEq F
  { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w }

private lemma hammingNorm_congr_decEq {F : Type*} [Zero F] (d₁ d₂ : DecidableEq F) {n : ℕ}
    (c : Fin n → F) :
    @hammingNorm (Fin n) (fun _ ↦ F) _ (fun _ ↦ d₁) (fun _ ↦ inferInstance) c =
      @hammingNorm (Fin n) (fun _ ↦ F) _ (fun _ ↦ d₂) (fun _ ↦ inferInstance) c := by
  congr 1

/-- Unfolding characterization of `hammingWeightSpectrum`. -/
theorem hammingWeightSpectrum_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    hammingWeightSpectrum C = { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w } := by
  ext w; simp only [hammingWeightSpectrum, Set.mem_ofPred_eq, hammingNorm_congr_decEq _ ‹_›]

/-- Membership characterization for `hammingWeightSpectrum`. -/
@[simp, grind =]
theorem mem_hammingWeightSpectrum_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {w : ℕ} :
    w ∈ hammingWeightSpectrum C ↔ ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w := by
  rw [hammingWeightSpectrum_def]; rfl

/-- DecidableEq-free support characterization of `hammingWeightSpectrum`. -/
theorem mem_hammingWeightSpectrum_iff_ncard_support {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {w : ℕ} :
    w ∈ hammingWeightSpectrum C ↔ ∃ c ∈ C, c ≠ 0 ∧ (Function.support c).ncard = w := by
  classical
  simp [TauCeti.hammingNorm_eq_ncard_support]

/-- **Projective upper bound for `F`-linear matrix rank-metric codes**: if `Nat.card F = q` and
`Module.finrank F M = k`, then `(matrixRankSpectrum M).ncard ≤ (q ^ k - 1) / (q - 1)`. -/
theorem ncard_matrixRankSpectrum_le_projective {F : Type*} [Field F] [Finite F] {m n k q : ℕ}
    (M : Submodule F (Matrix (Fin m) (Fin n) F)) (hq : Nat.card F = q)
    (hk : Module.finrank F M = k) :
    (matrixRankSpectrum M).ncard ≤ (q ^ k - 1) / (q - 1) := by
  have hle := ncard_spectrum_le_projective_card M Matrix.rank
    (fun c hc A ↦ Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc))
  rwa [← matrixRankSpectrum_def, hq, hk] at hle

/-- **Projective upper bound for `F`-linear Hamming-metric codes**: if `Nat.card F = q` and
`Module.finrank F C = k`, then `(hammingWeightSpectrum C).ncard ≤ (q ^ k - 1) / (q - 1)`. -/
theorem ncard_hammingWeightSpectrum_le_projective {F : Type*} [Field F] [Finite F] {n k q : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (hq : Nat.card F = q) (hk : Module.finrank F C = k) :
    (hammingWeightSpectrum C).ncard ≤ (q ^ k - 1) / (q - 1) := by
  classical
  have hle := ncard_spectrum_le_projective_card C hammingNorm fun c hc v ↦ by
    have hsupp : Function.support (c • v) = Function.support v := by ext i; simp [hc]
    rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support, hsupp]
  rwa [← hammingWeightSpectrum_def, hq, hk] at hle

/-- An `F`-linear matrix code `M ≤ Matrix (Fin m) (Fin n) F` is maximum weight spectrum (MWS) in
the matrix rank metric if its nonzero rank spectrum attains `(q ^ k - 1) / (q - 1)`. -/
def IsMWSMatrixRankCode {F : Type*} [Field F] {m n : ℕ}
    (M : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  (matrixRankSpectrum M).ncard = (Nat.card F ^ Module.finrank F M - 1) / (Nat.card F - 1)

/-- Unfolding characterization of `IsMWSMatrixRankCode`. -/
@[simp, grind =]
theorem isMWSMatrixRankCode_def {F : Type*} [Field F] {m n : ℕ}
    (M : Submodule F (Matrix (Fin m) (Fin n) F)) :
    IsMWSMatrixRankCode M ↔
      (matrixRankSpectrum M).ncard =
        (Nat.card F ^ Module.finrank F M - 1) / (Nat.card F - 1) := by rfl

/-- An `F`-linear block code `C ≤ (Fin n → F)` is maximum weight spectrum (MWS) in the Hamming
metric if its nonzero Hamming-weight spectrum attains `(q ^ k - 1) / (q - 1)`. -/
def IsMWSHammingCode {F : Type*} [Field F] {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  (hammingWeightSpectrum C).ncard = (Nat.card F ^ Module.finrank F C - 1) / (Nat.card F - 1)

/-- Unfolding characterization of `IsMWSHammingCode`. -/
@[simp, grind =]
theorem isMWSHammingCode_def {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsMWSHammingCode C ↔
      (hammingWeightSpectrum C).ncard =
        (Nat.card F ^ Module.finrank F C - 1) / (Nat.card F - 1) := by rfl

/-- The `F`-linear diagonal embedding $\phi : F^n \to F^{n \times n}$,
$(x_1, \dots, x_n) \mapsto \mathrm{diag}(x_1, \dots, x_n)$. -/
def diagMatrixEmbedding (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun := Matrix.diagonal
  map_add' x y := (Matrix.diagonal_add x y).symm
  map_smul' r x := Matrix.diagonal_smul r x

/-- Unapplied characterization of `diagMatrixEmbedding`. -/
theorem diagMatrixEmbedding_def (F : Type*) [Field F] (n : ℕ) :
    ⇑(diagMatrixEmbedding F n) = Matrix.diagonal := by rfl

/-- Pointwise evaluation of `diagMatrixEmbedding`. -/
@[simp, grind =]
theorem diagMatrixEmbedding_apply (F : Type*) [Field F] (n : ℕ) (x : Fin n → F) :
    diagMatrixEmbedding F n x = Matrix.diagonal x := by rfl

/-- The diagonal embedding `diagMatrixEmbedding F n` is injective. -/
theorem diagMatrixEmbedding_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (diagMatrixEmbedding F n) := fun x y hxy ↦
  funext fun i ↦ by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M i i) hxy

/-- For every `x : Fin n → F`, the matrix rank of `diagMatrixEmbedding F n x` equals the Hamming
weight `hammingNorm x`. -/
@[grind =]
theorem rank_diagMatrixEmbedding {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) :
    (diagMatrixEmbedding F n x).rank = hammingNorm x := by
  rw [diagMatrixEmbedding_apply, Matrix.rank_diagonal, TauCeti.hammingNorm_eq_ncard_support,
    Set.ncard_def, Fintype.card_eq_nat_card]
  rfl

/-- Mapping a linear code `C ≤ (Fin n → F)` through `diagMatrixEmbedding F n` preserves its
`F`-dimension. -/
theorem finrank_map_diagMatrixEmbedding {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    Module.finrank F (C.map (diagMatrixEmbedding F n)) = Module.finrank F C :=
  (Submodule.equivMapOfInjective (diagMatrixEmbedding F n) (diagMatrixEmbedding_injective F n)
    C).symm.finrank_eq

/-- Mapping a linear code `C ≤ (Fin n → F)` through `diagMatrixEmbedding F n` transforms its
Hamming weight spectrum identically into its matrix rank spectrum. -/
@[simp, grind =]
theorem matrixRankSpectrum_map_diagMatrixEmbedding {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    matrixRankSpectrum (C.map (diagMatrixEmbedding F n)) = hammingWeightSpectrum C := by
  classical
  ext w
  simp only [mem_matrixRankSpectrum_iff, Submodule.mem_map, mem_hammingWeightSpectrum_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hne, rfl⟩
    exact ⟨c, hc, fun h0 ↦ hne (by simp [h0]), (rank_diagMatrixEmbedding c).symm⟩
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨diagMatrixEmbedding F n c, ⟨c, hc, rfl⟩,
      fun h0 ↦ hne ((diagMatrixEmbedding_injective F n) (by simpa using h0)),
      rank_diagMatrixEmbedding c⟩

/-- **Diagonal embedding MWS equivalence**: `C.map (diagMatrixEmbedding F n)` is an MWS matrix
rank-metric code if and only if `C` is an MWS Hamming-metric code. -/
theorem isMWSMatrixRankCode_map_diagMatrixEmbedding_iff {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsMWSMatrixRankCode (C.map (diagMatrixEmbedding F n)) ↔ IsMWSHammingCode C := by
  rw [isMWSMatrixRankCode_def, isMWSHammingCode_def, matrixRankSpectrum_map_diagMatrixEmbedding,
    finrank_map_diagMatrixEmbedding]

/-- **Diagonal embedding construction of MWS matrix rank-metric codes**: every MWS Hamming-metric
code `C ≤ (Fin n → F)` embeds via `diagMatrixEmbedding F n` as an MWS matrix rank-metric code in
`Matrix (Fin n) (Fin n) F`. -/
theorem IsMWSHammingCode.isMWSMatrixRankCode_map_diagMatrixEmbedding {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMWSHammingCode C) :
    IsMWSMatrixRankCode (C.map (diagMatrixEmbedding F n)) :=
  (isMWSMatrixRankCode_map_diagMatrixEmbedding_iff C).mpr hC

/-- Concrete non-vacuity witness: the `[3, 2]` binary code spanned by `(1, 0, 0)` and `(0, 1, 1)`
over `ZMod 2` is an MWS Hamming code with weight spectrum `{1, 2, 3}`, and its diagonal image in
`Matrix (Fin 3) (Fin 3) (ZMod 2)` is a `2`-dimensional MWS matrix rank-metric code attaining all
`(2 ^ 2 - 1) / (2 - 1) = 3` nonzero ranks. -/
theorem exists_isMWSMatrixRankCode_three_two :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 3))
      (M : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))),
      M = C.map (diagMatrixEmbedding (ZMod 2) 3) ∧
      Module.finrank (ZMod 2) C = 2 ∧
      Module.finrank (ZMod 2) M = 2 ∧
      hammingWeightSpectrum C = {1, 2, 3} ∧
      matrixRankSpectrum M = {1, 2, 3} ∧
      IsMWSHammingCode C ∧
      IsMWSMatrixRankCode M := by
  let v₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v₁ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![v₀, v₁]
  let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases i
    · simpa [G, v₀, v₁, row, Fin.sum_univ_two] using h0
    · simpa [G, v₀, v₁, row, Fin.sum_univ_two] using h1
  have hfinC : Module.finrank (ZMod 2) C = 2 := by
    have h := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    rw [← h, Fintype.card_fin]
  have hspecC : hammingWeightSpectrum C = {1, 2, 3} := by
    ext w
    simp only [mem_hammingWeightSpectrum_iff, C, Matrix.mem_generatedBy_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, hne, rfl⟩
      revert a
      decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 0] ᵥ* G, ⟨![1, 0], rfl⟩, by decide, by decide⟩
      · exact ⟨![0, 1] ᵥ* G, ⟨![0, 1], rfl⟩, by decide, by decide⟩
      · exact ⟨![1, 1] ᵥ* G, ⟨![1, 1], rfl⟩, by decide, by decide⟩
  have hncard3 : ({1, 2, 3} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp),
      Set.ncard_insert_of_notMem (by simp) (by simp), Set.ncard_singleton]
  have hmwsC : IsMWSHammingCode C := by
    rw [isMWSHammingCode_def, hspecC, hncard3, hfinC, Nat.card_zmod]; decide
  let M := C.map (diagMatrixEmbedding (ZMod 2) 3)
  exact ⟨C, M, rfl, hfinC, (finrank_map_diagMatrixEmbedding C).trans hfinC, hspecC,
    (matrixRankSpectrum_map_diagMatrixEmbedding C).trans hspecC, hmwsC,
    hmwsC.isMWSMatrixRankCode_map_diagMatrixEmbedding⟩

end MatrixMWSSetting

end Papers.arxiv_2512_13162
