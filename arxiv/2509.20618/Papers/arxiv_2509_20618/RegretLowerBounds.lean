module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.SeqOffsetLowerBounds
public import Papers.arxiv_2509_20618.NonSequentialCovering
public import Papers.arxiv_2509_20618.SequentialCovering

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transductive and Online Regression Lower Bounds (Corollaries 1 and 2)

Formalization of Corollaries 1 and 2
for `arXiv:2509.20618v1`:

- **Corollary 1 (`corr: transductive`)**: `tildeOmegaNat_transductiveRegretValue_of_entropy` and
  `tildeOmegaNat_transductiveRegretValue` prove
  `TildeOmegaNat (transductiveRegretValue F) (p / (p + 2))` for all `0 ≤ p` whenever
  `sup_{x : Fin n → X} log N_∞(F, x, α) = \tilde{\Omega}(α^{-p})` (`TildeOmegaEntropy` or
  `TildeOmegaScale`), combining `log_nonseqRealCoveringNumber_le`,
  `tildeOmegaNat_nonseqOffsetRademacher_of_enat` (at `p > 0`), `transductiveRegretValue_ge_of_pair`
  (at `p = 0`), and `sSup_expectedNonseqOffsetRademacher_le_transductiveRegretValue`.
- **Corollary 2 (`corr: sequential`)**: `tildeOmegaNat_onlineRegressionValue_of_entropy` and
  `tildeOmegaNat_onlineRegressionValue` prove
  `TildeOmegaNat (onlineRegressionValue F) (p / (p + 2))` for all `0 ≤ p` whenever
  `sup_{x : MistakeTree X n} log N_∞^{seq}(F, x, α) = \tilde{\Omega}(α^{-p})` (`TildeOmegaEntropy`
  or `TildeOmegaScale`), combining `log_seqRealCoveringNumber_le_of_beta_le_two`,
  `tildeOmegaNat_seqOffsetRademacher_of_enat`, `onlineRegressionValue_ge_of_pair` (at `p = 0`), and
  `sSup_expectedSeqOffsetRademacher_le_onlineRegressionValue`.

## Main declarations

- `Papers.arxiv_2509_20618.tildeOmegaNat_transductiveRegretValue_of_entropy`
- `Papers.arxiv_2509_20618.tildeOmegaNat_transductiveRegretValue`
- `Papers.arxiv_2509_20618.tildeOmegaNat_onlineRegressionValue_of_entropy`
- `Papers.arxiv_2509_20618.tildeOmegaNat_onlineRegressionValue`

## Source correspondence

- `natarajan.tex` (`arXiv:2509.20618v1`):
  - `\label{corr: transductive}` (`L246-250`, proof Appendix A.5 `L697-702`):
    `tildeOmegaNat_transductiveRegretValue_of_entropy`, `tildeOmegaNat_transductiveRegretValue`.
  - `\label{corr: sequential}` (`L389-392`, proof Appendix B.3 `L944-949`):
    `tildeOmegaNat_onlineRegressionValue_of_entropy`, `tildeOmegaNat_onlineRegressionValue`.

## Formalization Notes

Theorem 1 (`natarajan.tex:221`) is stated for `p ≥ 0` but fails at `p = 0` (`X = Unit`, `F = {±1}`),
while the literal `∀ α > 0` quantifier in `natarajan.tex:102, 221, 247, 376, 390` collapses to `0`
for `α > 2`; moreover for bounded classes `F ⊆ [-1, 1]^X` and `p > 0`, `log N_∞ = O(log(1/α))` at
`n = 1` prevents `TildeOmegaScale` without the packing condition `α^(-p) ≤ n` (`TildeOmegaEntropy`).
See `Theorem1Counterexample.lean`, `GlobalScaleGuards.lean`, and `LipschitzNonVacuity.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Corollary 1 (`corr: transductive`) and Corollary 2 (`corr: sequential`) -/

section RegressionCorollaries

private lemma two_lt_exp_one_reg : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma tildeOmegaNat_anti_const {G H : ℕ → ℝ} {q : ℝ} (hle : ∀ n : ℕ, 1 ≤ n → G n ≤ H n)
    (hG : TildeOmegaNat G q) : TildeOmegaNat H q := by
  obtain ⟨c, hc, r, hr, hspec⟩ := tildeOmegaNat_iff.mp hG
  exact tildeOmegaNat_iff.mpr ⟨c, hc, r, hr, fun n hn ↦ (hspec n hn).trans (hle n hn)⟩

private lemma nonseqRealCoveringNumber_pos_pair {X : Type*} {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} {x : Fin n → X} {α : ℝ}
    (hcov : 1 < nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α) :
    ∃ f₀ ∈ F, ∃ f₁ ∈ F, ∃ t : Fin n, α < |f₁ (x t) - f₀ (x t)| := by
  by_contra! hno
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · have hcov0 : IsNonseqRealCover (fun a b ↦ |a - b|) (∅ : Set (X → ℝ)) x α ∅ :=
      isNonseqRealCover_iff.mpr ⟨fun _ hv ↦ by simp at hv, fun _ hf ↦ False.elim hf⟩
    have hle0 : nonseqRealCoveringNumber (fun a b ↦ |a - b|) (∅ : Set (X → ℝ)) x α ≤ 0 := by
      simpa using nonseqRealCoveringNumber_le_card hcov0
    exact absurd (lt_of_lt_of_le hcov hle0) (by decide)
  · have hcov1 : IsNonseqRealCover (fun a b ↦ |a - b|) F x α {fun t ↦ f₀ (x t)} :=
      isNonseqRealCover_iff.mpr ⟨fun v hv t ↦ by
        rw [Finset.mem_singleton.mp hv]; exact hFbdd f₀ hf₀ (x t),
        fun f hf ↦ ⟨fun t ↦ f₀ (x t), Finset.mem_singleton_self _, fun t ↦ by
          simpa using hno f₀ hf₀ f hf t⟩⟩
    have hle1 : nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 := by
      simpa using nonseqRealCoveringNumber_le_card hcov1
    exact absurd (lt_of_lt_of_le hcov hle1) (lt_irrefl 1)

private lemma seqRealCoveringNumber_pos_pair {X : Type*} {F : Set (X → ℝ)}
    {n : ℕ} {x : MistakeTree X n} {α : ℝ}
    (hcov : 1 < seqRealCoveringNumber (fun a b ↦ |a - b|) F x α) :
    ∃ f₀ ∈ F, ∃ f₁ ∈ F, ∃ x₀ : X, α < |f₁ x₀ - f₀ x₀| := by
  by_contra! hno
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · have hcov0 : IsSeqRealCover (fun a b ↦ |a - b|) (∅ : Set (X → ℝ)) x α ∅ :=
      isSeqRealCover_iff.mpr fun _ hf ↦ False.elim hf
    have hle0 : seqRealCoveringNumber (fun a b ↦ |a - b|) (∅ : Set (X → ℝ)) x α ≤ 0 := by
      simpa using seqRealCoveringNumber_le_card hcov0
    exact absurd (lt_of_lt_of_le hcov hle0) (by decide)
  · have hcov1 : IsSeqRealCover (fun a b ↦ |a - b|) F x α {mapMistakeTree f₀ x} :=
      isSeqRealCover_iff.mpr fun f hf b ↦ ⟨mapMistakeTree f₀ x, Finset.mem_singleton_self _,
        fun t ↦ by rw [queryAt_mapMistakeTree]; exact hno f₀ hf₀ f hf (x.queryAt b t)⟩
    have hle1 : seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≤ 1 := by
      simpa using seqRealCoveringNumber_le_card hcov1
    exact absurd (lt_of_lt_of_le hcov hle1) (lt_irrefl 1)

private lemma enat_toNat_gt_one_of_log_pos {N : ℕ∞} (hN_ne : N ≠ ⊤)
    (hlog : 0 < Real.log (N.toNat : ℝ)) : 1 < N := by
  have h1 : (1 : ℝ) < (N.toNat : ℝ) := by
    by_contra! hle
    rcases le_or_gt (N.toNat : ℝ) 0 with h0 | hpos
    · have h0' : N.toNat = 0 := by
        have : (N.toNat : ℝ) ≤ 0 := h0
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      rw [h0', Nat.cast_zero, Real.log_zero] at hlog
      exact lt_irrefl 0 hlog
    · have hlog0 : Real.log (N.toNat : ℝ) ≤ 0 := Real.log_nonpos hpos.le hle
      linarith
  have hnat : 1 < N.toNat := by exact_mod_cast h1
  exact (ENat.natCast_toNat hN_ne) ▸ (Nat.cast_lt (α := ℕ∞).mpr hnat)

private lemma log_arg_le_pow_two {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2)
    {C : ℝ} (hC : 2 ≤ C) :
    Real.log (2 * Real.exp 1 * (n : ℝ) / (α / (20 * (n : ℝ) * C))) ≤
      (2 + Real.log (40 * C)) * Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
  have hexp2 := two_lt_exp_one_reg
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hC_pos : 0 < C := by linarith
  have hbase_ge : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
    rw [le_div_iff₀ hα]
    have h1 : α ≤ 2 * (n : ℝ) := by nlinarith
    nlinarith [Real.exp_pos 1]
  have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
    linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hbase_ge]
  have hid : 2 * Real.exp 1 * (n : ℝ) / (α / (20 * (n : ℝ) * C)) =
      (2 * Real.exp 1 * (n : ℝ) / α) * (20 * (n : ℝ) * C) := by
    field_simp [hα.ne']
  have hn_le_base : 20 * (n : ℝ) * C ≤ (2 * Real.exp 1 * (n : ℝ) / α) * (40 * C) := by
    have h1 : 1 ≤ 2 * Real.exp 1 / α := by
      rw [one_le_div hα]; linarith
    have h20 : (20 : ℝ) * C ≤ 40 * C := by linarith
    have hmul := mul_le_mul h20 h1 (by norm_num) (by positivity)
    calc 20 * (n : ℝ) * C
        = (20 * C) * (n : ℝ) := by ring
      _ ≤ (40 * C * (2 * Real.exp 1 / α)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      _ = (2 * Real.exp 1 * (n : ℝ) / α) * (40 * C) := by ring
  have hlog_le : Real.log (2 * Real.exp 1 * (n : ℝ) / (α / (20 * (n : ℝ) * C))) ≤
      2 * Real.log (2 * Real.exp 1 * (n : ℝ) / α) + Real.log (40 * C) := by
    rw [hid]
    have hpos1 : 0 < 2 * Real.exp 1 * (n : ℝ) / α := by positivity
    have hpos2 : 0 < 20 * (n : ℝ) * C := by positivity
    rw [Real.log_mul hpos1.ne' hpos2.ne']
    have hle2 := Real.log_le_log hpos2 hn_le_base
    rw [Real.log_mul hpos1.ne' (by positivity : (40 * C : ℝ) ≠ 0)] at hle2
    linarith
  have hlog40C : 0 ≤ Real.log (40 * C) := Real.log_nonneg (by linarith)
  exact hlog_le.trans (by nlinarith)

/-- **Transductive Square-Loss Regret Lower Bound (Packing-Regime Form `TildeOmegaEntropy`)**:
for any function class `F ⊆ [-1, 1]^X` over nonempty `X` and any `p ≥ 0`, if
`sup_{x : Fin n → X} log N_∞(F, x, α)` (over tuples with finite covering number) satisfies
`TildeOmegaEntropy · p` in the packing regime `α^(-p) ≤ n`, then
`TildeOmegaNat (transductiveRegretValue F) (p / (p + 2))`. -/
theorem tildeOmegaNat_transductiveRegretValue_of_entropy {X : Type*} [Nonempty X]
    {F : Set (X → ℝ)} (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : 0 ≤ p)
    (hcov : TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ | ∃ x : Fin n → X,
      nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
      v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p) :
    TildeOmegaNat (transductiveRegretValue F) (p / (p + 2)) := by
  obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c, hc, r, hr, hcov_spec⟩ := tildeOmegaEntropy_iff.mp hcov
  have hexp2 := two_lt_exp_one_reg
  let n₀ : ℕ := Nat.ceil (α₀ ^ (-p)) + 1
  have hn₀ : 1 ≤ n₀ := by omega
  have hα₀_le_n₀ : α₀ ^ (-p) ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hmem_F_nonempty : F.Nonempty := by
    have hspec := hcov_spec n₀ hn₀ α₀ ⟨hα₀_pos, le_rfl⟩ hα₀_le_n₀
    have hn₀1R : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    have harg : 1 < 2 * Real.exp 1 * (n₀ : ℝ) / α₀ := by
      rw [lt_div_iff₀ hα₀_pos]; nlinarith
    have hlog_pos1 : 0 < Real.log (2 * Real.exp 1 * (n₀ : ℝ) / α₀) := Real.log_pos harg
    have hden : 0 < (Real.log (2 * Real.exp 1 * (n₀ : ℝ) / α₀)) ^ r :=
      Real.rpow_pos_of_pos hlog_pos1 r
    have hnum : 0 < c * α₀ ^ (-p) := mul_pos hc (Real.rpow_pos_of_pos hα₀_pos (-p))
    have hlog_pos : 0 < sSup { v : ℝ | ∃ x : Fin n₀ → X,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀).toNat : ℝ) } :=
      lt_of_lt_of_le (div_pos hnum hden) hspec
    obtain ⟨v, ⟨x, hne, rfl⟩, hv_pos⟩ := exists_lt_of_lt_csSup
      (by by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hlog_pos
          exact lt_irrefl 0 hlog_pos) hlog_pos
    have hcov_gt : 1 < nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ :=
      enat_toNat_gt_one_of_log_pos hne hv_pos
    obtain ⟨f₀, hf₀, _, _, _, _⟩ := nonseqRealCoveringNumber_pos_pair hFbdd hcov_gt
    exact ⟨f₀, hf₀⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hspec := hcov_spec 1 le_rfl α₀ ⟨hα₀_pos, le_rfl⟩
      (by rw [neg_zero, Real.rpow_zero]; norm_num)
    have harg : 1 < 2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α₀ := by
      rw [Nat.cast_one, lt_div_iff₀ hα₀_pos]; nlinarith
    have hden_pos : 0 < (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α₀)) ^ r :=
      Real.rpow_pos_of_pos (Real.log_pos harg) r
    have hsSup_pos : 0 < sSup { v : ℝ | ∃ x : Fin 1 → X,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀).toNat : ℝ) } := by
      refine lt_of_lt_of_le ?_ hspec
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact div_pos hc hden_pos
    obtain ⟨v, ⟨x, hne, rfl⟩, hv_pos⟩ := exists_lt_of_lt_csSup
      (by by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hsSup_pos
          exact lt_irrefl 0 hsSup_pos) hsSup_pos
    have hcov_gt : 1 < nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ :=
      enat_toNat_gt_one_of_log_pos hne hv_pos
    obtain ⟨f₀, hf₀, f₁, hf₁, _, hgap⟩ := nonseqRealCoveringNumber_pos_pair hFbdd hcov_gt
    rw [zero_div, tildeOmegaNat_iff]
    refine ⟨(α₀ / 2) ^ 2, by positivity, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have h1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
      have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le h1R
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
    have hdiv : (α₀ / 2) ^ 2 * (n : ℝ) ^ (0 : ℝ) / (Real.log (Real.exp 1 * (n : ℝ))) ^ (1 : ℝ) ≤
        (α₀ / 2) ^ 2 := by
      rw [Real.rpow_zero, Real.rpow_one, mul_one]
      exact div_le_self (by positivity) hlog1
    exact hdiv.trans (transductiveRegretValue_ge_of_pair hFbdd hn hf₁ hf₀ hα₀_pos.le hgap.le)
  · have hdim_enat : ∃ α₁ ∈ Set.Ioc (0 : ℝ) 2, ∃ c₁ > 0, ∃ r₁ > (0 : ℝ),
        ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₁, α ^ (-p) ≤ (n : ℝ) →
          ∃ d : ℕ, c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ ≤ (d : ℝ) ∧
            (d : ℕ∞) ≤ nonseqRealGappedDim (fun a b ↦ |a - b|) F α (α / (20 * (n : ℝ) * 2)) := by
      let α₁ : ℝ := α₀ * (40 / 41)
      let K : ℝ := 2 + Real.log (40 * 2)
      have hK_pos : 0 < K := by
        have : 0 ≤ Real.log (40 * 2) := Real.log_nonneg (by norm_num)
        linarith
      let r₁ : ℝ := r + 2
      let c₁ : ℝ := c * (40 / 41) ^ p / (32 * K ^ 2)
      have hc₁ : 0 < c₁ := by positivity
      have hr₁ : 0 < r₁ := by positivity
      refine ⟨α₁, ⟨by positivity, by dsimp [α₁]; linarith⟩, c₁, hc₁, r₁, hr₁,
        fun n hn α hα hpack ↦ ?_⟩
      let β : ℝ := α / (20 * (n : ℝ) * 2)
      let γ : ℝ := α + β
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hβ_pos : 0 < β := div_pos hα.1 (by positivity)
      have hγ_pos : 0 < γ := add_pos hα.1 hβ_pos
      have hβ_le_40 : β ≤ α / 40 := by
        dsimp [β]; exact div_le_div_of_nonneg_left hα.1.le (by norm_num) (by linarith)
      have hγ_le_41 : γ ≤ α * (41 / 40) := by dsimp [γ]; linarith
      have hγ_mem : γ ∈ Set.Ioc (0 : ℝ) α₀ :=
        ⟨hγ_pos, by dsimp [α₁] at hα; linarith [hα.2]⟩
      have hγ_pack : γ ^ (-p) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos hα.1 (by dsimp [γ]; linarith : α ≤ γ)
          (by linarith)).trans hpack
      have hα_le2 : α ≤ 2 := hα.2.trans (by dsimp [α₁]; linarith)
      have hlog_γ_pos : 0 < Real.log (2 * Real.exp 1 * (n : ℝ) / γ) := by
        have hγ2 : γ ≤ 2 := hγ_mem.2.trans hα₀_le2
        exact Real.log_pos ((lt_div_iff₀ hγ_pos).mpr (by nlinarith))
      have hlog_α_pos : 0 < Real.log (2 * Real.exp 1 * (n : ℝ) / α) :=
        Real.log_pos ((lt_div_iff₀ hα.1).mpr (by nlinarith))
      have hlog_γ_le : Real.log (2 * Real.exp 1 * (n : ℝ) / γ) ≤
          Real.log (2 * Real.exp 1 * (n : ℝ) / α) :=
        Real.log_le_log (div_pos (by positivity) hγ_pos)
          (div_le_div_of_nonneg_left (by positivity) hα.1 (by dsimp [γ]; linarith))
      have hγ_rpow : (40 / 41 : ℝ) ^ p * α ^ (-p) ≤ γ ^ (-p) := by
        have h1 : (α * (41 / 40 : ℝ)) ^ (-p) ≤ γ ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hγ_pos hγ_le_41 (by linarith)
        rw [Real.mul_rpow hα.1.le (by norm_num : (0 : ℝ) ≤ 41 / 40)] at h1
        have hinv : (41 / 40 : ℝ) ^ (-p) = (40 / 41 : ℝ) ^ p := by
          rw [show (41 / 40 : ℝ) = (40 / 41 : ℝ)⁻¹ by norm_num,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [hinv] at h1
        linarith [h1]
      have htarget_lo : c * (40 / 41 : ℝ) ^ p * α ^ (-p) /
            (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r ≤
          c * γ ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r := by
        have hden_pow : (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r ≤
            (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r :=
          Real.rpow_le_rpow hlog_γ_pos.le hlog_γ_le hr.le
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_α_pos r)
          (Real.rpow_pos_of_pos hlog_γ_pos r)]
        have h1 : c * (40 / 41 : ℝ) ^ p * α ^ (-p) ≤ c * γ ^ (-p) := by
          calc c * (40 / 41 : ℝ) ^ p * α ^ (-p)
              = c * ((40 / 41 : ℝ) ^ p * α ^ (-p)) := by ring
            _ ≤ c * γ ^ (-p) := mul_le_mul_of_nonneg_left hγ_rpow hc.le
        exact mul_le_mul h1 hden_pow (Real.rpow_nonneg hlog_γ_pos.le r)
          (mul_nonneg hc.le (Real.rpow_nonneg hγ_pos.le (-p)))
      let L : ℝ := c * (40 / 41 : ℝ) ^ p * α ^ (-p) /
        (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r
      have hL_pos : 0 < L := div_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) p))
        (Real.rpow_pos_of_pos hα.1 (-p))) (Real.rpow_pos_of_pos hlog_α_pos r)
      have hcov_sup : L ≤ sSup { v : ℝ | ∃ x : Fin n → X,
          nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x γ ≠ ⊤ ∧
          v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x γ).toNat : ℝ) } :=
        htarget_lo.trans (hcov_spec n hn γ hγ_mem hγ_pack)
      have hS_ne : { v : ℝ | ∃ x : Fin n → X,
          nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x γ ≠ ⊤ ∧
          v = Real.log
            ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x γ).toNat : ℝ) }.Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hcov_sup
        linarith
      obtain ⟨v, ⟨x, _, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L / 2 < _)
      have hlog_wide_lo : L / 2 ≤
          Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) :=
        hv_gt.le
      by_cases hdim_top : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = ⊤
      · let d := Nat.ceil (c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁)
        refine ⟨d, Nat.le_ceil _, ?_⟩
        rw [hdim_top]; exact le_top
      · let d := (nonseqRealGappedDim (fun a b ↦ |a - b|) F α β).toNat
        have hd_eq : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β = d :=
          (ENat.natCast_toNat hdim_top).symm
        obtain ⟨_, hcov_half⟩ := log_nonseqRealCoveringNumber_le hFbdd hα.1 hβ_pos hd_eq.le x
        have hlog_bound : L / 2 ≤
            16 * (d : ℝ) * (Real.log (2 * Real.exp 1 * (n : ℝ) / β)) ^ 2 :=
          hlog_wide_lo.trans hcov_half
        have hlogβ_le : Real.log (2 * Real.exp 1 * (n : ℝ) / β) ≤
            K * Real.log (2 * Real.exp 1 * (n : ℝ) / α) :=
          log_arg_le_pow_two hn hα.1 hα_le2 le_rfl
        have hlogβ_pos : 0 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / β) := by
          have h1 : 1 ≤ 2 * Real.exp 1 * (n : ℝ) / β := by
            have : β ≤ 2 := by linarith
            rw [one_le_div hβ_pos]; nlinarith
          exact Real.log_nonneg h1
        have hsq : (Real.log (2 * Real.exp 1 * (n : ℝ) / β)) ^ 2 ≤
            K ^ 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2 := by
          have h1 := pow_le_pow_left₀ hlogβ_pos hlogβ_le 2
          rwa [mul_pow] at h1
        have h16 : L / 2 ≤ 16 * (d : ℝ) * (K ^ 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2) :=
          hlog_bound.trans (by gcongr)
        have hd_lo : c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ ≤ (d : ℝ) := by
          have hlog_pow : (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ =
              (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2 := by
            dsimp [r₁]
            rw [Real.rpow_add hlog_α_pos, Real.rpow_two]
          rw [hlog_pow, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hlog_α_pos r)
            (sq_pos_of_pos hlog_α_pos))]
          have hmul : L / 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r =
              c * (40 / 41 : ℝ) ^ p / 2 * α ^ (-p) := by
            dsimp [L]; field_simp [(Real.rpow_pos_of_pos hlog_α_pos r).ne']
          have h16' : c * (40 / 41 : ℝ) ^ p / 2 * α ^ (-p) ≤
              ((d : ℝ) * ((Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2)) * (16 * K ^ 2) := by
            calc c * (40 / 41 : ℝ) ^ p / 2 * α ^ (-p)
                = L / 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r := hmul.symm
              _ ≤ 16 * (d : ℝ) * (K ^ 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2) *
                    (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r := by gcongr
              _ = ((d : ℝ) * ((Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                    (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ 2)) * (16 * K ^ 2) := by ring
          have hK2 : (16 * K ^ 2 : ℝ) ≠ 0 := by positivity
          have hdiv := (div_le_iff₀ (show 0 < 16 * K ^ 2 by positivity)).mpr h16'
          calc c₁ * α ^ (-p)
              = (c * (40 / 41 : ℝ) ^ p / 2 * α ^ (-p)) / (16 * K ^ 2) := by
                  dsimp [c₁]; field_simp [hK2]; ring
            _ ≤ _ := hdiv
        exact ⟨d, hd_lo, hd_eq ▸ le_rfl⟩
    exact tildeOmegaNat_anti_const
      (fun n _ ↦ sSup_expectedNonseqOffsetRademacher_le_transductiveRegretValue
        hmem_F_nonempty hFbdd n)
      (tildeOmegaNat_nonseqOffsetRademacher_of_enat hFbdd le_rfl hp_pos hdim_enat)

/-- **Transductive Square-Loss Regret Lower Bound (`TildeOmegaScale` Form)**: for any function
class `F ⊆ [-1, 1]^X` over nonempty `X` and any `p ≥ 0`, if
`sup_{x : Fin n → X} log N_∞(F, x, α)` (over tuples with finite covering number) satisfies
`TildeOmegaScale · p`, then `TildeOmegaNat (transductiveRegretValue F) (p / (p + 2))`. Note
that for `p > 0` and bounded `F`, `TildeOmegaEntropy` is the non-vacuous covering-rate
hypothesis. -/
theorem tildeOmegaNat_transductiveRegretValue {X : Type*} [Nonempty X] {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : 0 ≤ p)
    (hcov : TildeOmegaScale (fun α n ↦ sSup { v : ℝ | ∃ x : Fin n → X,
      nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
      v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p) :
    TildeOmegaNat (transductiveRegretValue F) (p / (p + 2)) := by
  obtain ⟨α₀, hα₀, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hcov
  exact tildeOmegaNat_transductiveRegretValue_of_entropy hFbdd hp
    (tildeOmegaEntropy_iff.mpr ⟨α₀, hα₀, c, hc, r, hr, fun n hn α hα _ ↦ hspec n hn α hα⟩)

/-- **Online Regression Regret Lower Bound (Packing-Regime Form `TildeOmegaEntropy`)**: for any
function class `F ⊆ [-1, 1]^X` over nonempty `X` and any `p ≥ 0`, if
`sup_{x : MistakeTree X n} log N_∞^{seq}(F, x, α)` (over trees with finite covering number)
satisfies `TildeOmegaEntropy · p` in the packing regime `α^(-p) ≤ n`, then
`TildeOmegaNat (onlineRegressionValue F) (p / (p + 2))`. -/
theorem tildeOmegaNat_onlineRegressionValue_of_entropy {X : Type*} [Nonempty X]
    {F : Set (X → ℝ)} (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : 0 ≤ p)
    (hcov : TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ | ∃ x : MistakeTree X n,
      seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
      v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p) :
    TildeOmegaNat (onlineRegressionValue F) (p / (p + 2)) := by
  obtain ⟨α₀, ⟨hα₀_pos, hα₀_le2⟩, c, hc, r, hr, hcov_spec⟩ := tildeOmegaEntropy_iff.mp hcov
  have hexp2 := two_lt_exp_one_reg
  let n₀ : ℕ := Nat.ceil (α₀ ^ (-p)) + 1
  have hn₀ : 1 ≤ n₀ := by omega
  have hα₀_le_n₀ : α₀ ^ (-p) ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hmem_F_nonempty : F.Nonempty := by
    have hspec := hcov_spec n₀ hn₀ α₀ ⟨hα₀_pos, le_rfl⟩ hα₀_le_n₀
    have hn₀1R : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    have harg : 1 < 2 * Real.exp 1 * (n₀ : ℝ) / α₀ := by
      rw [lt_div_iff₀ hα₀_pos]; nlinarith
    have hden : 0 < (Real.log (2 * Real.exp 1 * (n₀ : ℝ) / α₀)) ^ r :=
      Real.rpow_pos_of_pos (Real.log_pos harg) r
    have hnum : 0 < c * α₀ ^ (-p) := mul_pos hc (Real.rpow_pos_of_pos hα₀_pos (-p))
    have hlog_pos : 0 < sSup { v : ℝ | ∃ x : MistakeTree X n₀,
        seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀).toNat : ℝ) } :=
      lt_of_lt_of_le (div_pos hnum hden) hspec
    obtain ⟨v, ⟨x, hne, rfl⟩, hv_pos⟩ := exists_lt_of_lt_csSup
      (by by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hlog_pos
          exact lt_irrefl 0 hlog_pos) hlog_pos
    have hcov_gt : 1 < seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ :=
      enat_toNat_gt_one_of_log_pos hne hv_pos
    obtain ⟨f₀, hf₀, _, _, _, _⟩ := seqRealCoveringNumber_pos_pair hcov_gt
    exact ⟨f₀, hf₀⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have hspec := hcov_spec 1 le_rfl α₀ ⟨hα₀_pos, le_rfl⟩
      (by rw [neg_zero, Real.rpow_zero]; norm_num)
    have harg : 1 < 2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α₀ := by
      rw [Nat.cast_one, lt_div_iff₀ hα₀_pos]; nlinarith
    have hden_pos : 0 < (Real.log (2 * Real.exp 1 * ((1 : ℕ) : ℝ) / α₀)) ^ r :=
      Real.rpow_pos_of_pos (Real.log_pos harg) r
    have hsSup_pos : 0 < sSup { v : ℝ | ∃ x : MistakeTree X 1,
        seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀).toNat : ℝ) } := by
      refine lt_of_lt_of_le ?_ hspec
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact div_pos hc hden_pos
    obtain ⟨v, ⟨x, hne, rfl⟩, hv_pos⟩ := exists_lt_of_lt_csSup
      (by by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hsSup_pos
          exact lt_irrefl 0 hsSup_pos) hsSup_pos
    have hcov_gt : 1 < seqRealCoveringNumber (fun a b ↦ |a - b|) F x α₀ :=
      enat_toNat_gt_one_of_log_pos hne hv_pos
    obtain ⟨f₀, hf₀, f₁, hf₁, _, hgap⟩ := seqRealCoveringNumber_pos_pair hcov_gt
    rw [zero_div, tildeOmegaNat_iff]
    refine ⟨(α₀ / 2) ^ 2, by positivity, 1, zero_lt_one, fun n hn ↦ ?_⟩
    have h1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
      have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) :=
        le_mul_of_one_le_right (Real.exp_pos 1).le h1R
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
    have hdiv : (α₀ / 2) ^ 2 * (n : ℝ) ^ (0 : ℝ) / (Real.log (Real.exp 1 * (n : ℝ))) ^ (1 : ℝ) ≤
        (α₀ / 2) ^ 2 := by
      rw [Real.rpow_zero, Real.rpow_one, mul_one]
      exact div_le_self (by positivity) hlog1
    exact hdiv.trans (onlineRegressionValue_ge_of_pair hFbdd hn hf₁ hf₀ hα₀_pos.le hgap.le)
  · have hdim_enat : ∃ α₁ ∈ Set.Ioc (0 : ℝ) 2, ∃ c₁ > 0, ∃ r₁ > (0 : ℝ),
        ∀ n : ℕ, 1 ≤ n → ∀ α ∈ Set.Ioc (0 : ℝ) α₁, α ^ (-p) ≤ (n : ℝ) →
          ∃ d : ℕ, c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ ≤ (d : ℝ) ∧
            (d : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) F α (α / 20) := by
      let α₁ : ℝ := α₀ * (20 / 21)
      let K : ℝ := 1 + Real.log 20
      have hK_pos : 0 < K := by
        have : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
        linarith
      let r₁ : ℝ := r + 1
      let c₁ : ℝ := c * (20 / 21) ^ p / (2 * K)
      have hc₁ : 0 < c₁ := by positivity
      have hr₁ : 0 < r₁ := by positivity
      refine ⟨α₁, ⟨by positivity, by dsimp [α₁]; linarith⟩, c₁, hc₁, r₁, hr₁,
        fun n hn α hα hpack ↦ ?_⟩
      let β : ℝ := α / 20
      let γ : ℝ := α + β
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < n := by linarith
      have hβ_pos : 0 < β := div_pos hα.1 (by norm_num)
      have hγ_pos : 0 < γ := add_pos hα.1 hβ_pos
      have hγ_eq : γ = α * (21 / 20) := by dsimp [γ, β]; ring
      have hγ_mem : γ ∈ Set.Ioc (0 : ℝ) α₀ :=
        ⟨hγ_pos, by rw [hγ_eq]; dsimp [α₁] at hα; linarith [hα.2]⟩
      have hγ_pack : γ ^ (-p) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos hα.1 (by dsimp [γ]; linarith : α ≤ γ)
          (by linarith)).trans hpack
      have hα_le2 : α ≤ 2 := hα.2.trans (by dsimp [α₁]; linarith)
      have hβ_le2 : β ≤ 2 := by dsimp [β]; linarith
      have hlog_α_pos : 0 < Real.log (2 * Real.exp 1 * (n : ℝ) / α) :=
        Real.log_pos ((lt_div_iff₀ hα.1).mpr (by nlinarith))
      have hlog_γ_le_α : Real.log (2 * Real.exp 1 * (n : ℝ) / γ) ≤
          Real.log (2 * Real.exp 1 * (n : ℝ) / α) :=
        Real.log_le_log (div_pos (by positivity) hγ_pos)
          (div_le_div_of_nonneg_left (by positivity) hα.1 (by dsimp [γ]; linarith))
      have hlog_γ_pos : 0 < Real.log (2 * Real.exp 1 * (n : ℝ) / γ) := by
        have hγ2 : γ ≤ 2 := hγ_mem.2.trans hα₀_le2
        exact Real.log_pos ((lt_div_iff₀ hγ_pos).mpr (by nlinarith))
      have hγ_rpow : (20 / 21 : ℝ) ^ p * α ^ (-p) = γ ^ (-p) := by
        rw [hγ_eq, Real.mul_rpow hα.1.le (by positivity : (0 : ℝ) ≤ 21 / 20)]
        have hinv : (21 / 20 : ℝ) ^ (-p) = (20 / 21 : ℝ) ^ p := by
          rw [show (21 / 20 : ℝ) = (20 / 21 : ℝ)⁻¹ by norm_num,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [hinv]; ring
      have htarget_lo : c * (20 / 21 : ℝ) ^ p * α ^ (-p) /
            (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r ≤
          c * γ ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r := by
        have hden_pow : (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r ≤
            (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r :=
          Real.rpow_le_rpow hlog_γ_pos.le hlog_γ_le_α hr.le
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_α_pos r)
          (Real.rpow_pos_of_pos hlog_γ_pos r)]
        calc c * (20 / 21 : ℝ) ^ p * α ^ (-p) * (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r
            = (c * ((20 / 21 : ℝ) ^ p * α ^ (-p))) *
                (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r := by ring
          _ = c * γ ^ (-p) * (Real.log (2 * Real.exp 1 * (n : ℝ) / γ)) ^ r := by
                rw [hγ_rpow]
          _ ≤ c * γ ^ (-p) * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r :=
                mul_le_mul_of_nonneg_left hden_pow
                  (mul_nonneg hc.le (Real.rpow_nonneg hγ_pos.le _))
      let L : ℝ := c * (20 / 21 : ℝ) ^ p * α ^ (-p) /
        (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r
      have hL_pos : 0 < L := div_pos (mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) p))
        (Real.rpow_pos_of_pos hα.1 (-p))) (Real.rpow_pos_of_pos hlog_α_pos r)
      have hcov_sup : L ≤ sSup { v : ℝ | ∃ x : MistakeTree X n,
          seqRealCoveringNumber (fun a b ↦ |a - b|) F x γ ≠ ⊤ ∧
          v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x γ).toNat : ℝ) } :=
        htarget_lo.trans (hcov_spec n hn γ hγ_mem hγ_pack)
      have hS_ne : { v : ℝ | ∃ x : MistakeTree X n,
          seqRealCoveringNumber (fun a b ↦ |a - b|) F x γ ≠ ⊤ ∧
          v = Real.log
            ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x γ).toNat : ℝ) }.Nonempty := by
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hcov_sup
        linarith
      obtain ⟨v, ⟨x, _, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L / 2 < _)
      have hlog_wide_lo : L / 2 ≤
          Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) :=
        hv_gt.le
      by_cases hdim_top : seqRealGappedDim (fun a b ↦ |a - b|) F α β = ⊤
      · let d := Nat.ceil (c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁)
        refine ⟨d, Nat.le_ceil _, ?_⟩
        rw [hdim_top]; exact le_top
      · let d := (seqRealGappedDim (fun a b ↦ |a - b|) F α β).toNat
        have hd_eq : seqRealGappedDim (fun a b ↦ |a - b|) F α β = d :=
          (ENat.natCast_toNat hdim_top).symm
        obtain ⟨_, hcov_bound⟩ := log_seqRealCoveringNumber_le_of_beta_le_two F hFbdd hα.1
          ⟨hβ_pos, hβ_le2⟩ hd_eq.le hn x
        have hlog_ge1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
          have hexp_le : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
            rw [le_div_iff₀ hα.1]; nlinarith [Real.exp_pos 1]
          linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) hexp_le]
        have hlogβ_le : Real.log (2 * Real.exp 1 * (n : ℝ) / β) ≤
            K * Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
          have hid : 2 * Real.exp 1 * (n : ℝ) / β = (2 * Real.exp 1 * (n : ℝ) / α) * 20 := by
            dsimp [β]; field_simp [hα.1.ne']
          rw [hid, Real.log_mul (div_pos (by positivity) hα.1).ne' (by norm_num)]
          have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
          dsimp [K]; nlinarith
        have hbound : L / 2 ≤ (d : ℝ) * (K * Real.log (2 * Real.exp 1 * (n : ℝ) / α)) :=
          hlog_wide_lo.trans (hcov_bound.trans (mul_le_mul_of_nonneg_left hlogβ_le
            (Nat.cast_nonneg d)))
        have hd_lo : c₁ * α ^ (-p) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ ≤ (d : ℝ) := by
          have hlog_pow : (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r₁ =
              (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
            dsimp [r₁]; rw [Real.rpow_add hlog_α_pos, Real.rpow_one]
          rw [hlog_pow, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hlog_α_pos r) hlog_α_pos)]
          have hmul : L / 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r =
              c * (20 / 21 : ℝ) ^ p / 2 * α ^ (-p) := by
            dsimp [L]; field_simp [(Real.rpow_pos_of_pos hlog_α_pos r).ne']
          have hK_step : c * (20 / 21 : ℝ) ^ p / 2 * α ^ (-p) ≤
              ((d : ℝ) * ((Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                Real.log (2 * Real.exp 1 * (n : ℝ) / α))) * K := by
            calc c * (20 / 21 : ℝ) ^ p / 2 * α ^ (-p)
                = L / 2 * (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r := hmul.symm
              _ ≤ (d : ℝ) * (K * Real.log (2 * Real.exp 1 * (n : ℝ) / α)) *
                    (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r := by gcongr
              _ = ((d : ℝ) * ((Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ r *
                    Real.log (2 * Real.exp 1 * (n : ℝ) / α))) * K := by ring
          have hdiv := (div_le_iff₀ hK_pos).mpr hK_step
          calc c₁ * α ^ (-p)
              = (c * (20 / 21 : ℝ) ^ p / 2 * α ^ (-p)) / K := by
                  dsimp [c₁]; field_simp [hK_pos.ne']
            _ ≤ _ := hdiv
        exact ⟨d, hd_lo, hd_eq ▸ le_rfl⟩
    exact tildeOmegaNat_anti_const
      (fun n _ ↦ sSup_expectedSeqOffsetRademacher_le_onlineRegressionValue
        hmem_F_nonempty hFbdd n)
      (tildeOmegaNat_seqOffsetRademacher_of_enat hFbdd le_rfl hp_pos.le hdim_enat)

/-- **Online Regression Regret Lower Bound (`TildeOmegaScale` Form)**: for any function class
`F ⊆ [-1, 1]^X` over nonempty `X` and any `p ≥ 0`, if
`sup_{x : MistakeTree X n} log N_∞^{seq}(F, x, α)` (over trees with finite covering number)
satisfies `TildeOmegaScale · p`, then `TildeOmegaNat (onlineRegressionValue F) (p / (p + 2))`.
Note that for `p > 0` and bounded `F`, `TildeOmegaEntropy` is the non-vacuous covering-rate
hypothesis. -/
theorem tildeOmegaNat_onlineRegressionValue {X : Type*} [Nonempty X] {F : Set (X → ℝ)}
    (hFbdd : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : 0 ≤ p)
    (hcov : TildeOmegaScale (fun α n ↦ sSup { v : ℝ | ∃ x : MistakeTree X n,
      seqRealCoveringNumber (fun a b ↦ |a - b|) F x α ≠ ⊤ ∧
      v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|) F x α).toNat : ℝ) }) p) :
    TildeOmegaNat (onlineRegressionValue F) (p / (p + 2)) := by
  obtain ⟨α₀, hα₀, c, hc, r, hr, hspec⟩ := tildeOmegaScale_iff.mp hcov
  exact tildeOmegaNat_onlineRegressionValue_of_entropy hFbdd hp
    (tildeOmegaEntropy_iff.mpr ⟨α₀, hα₀, c, hc, r, hr, fun n hn α hα _ ↦ hspec n hn α hα⟩)

end RegressionCorollaries

end Papers.arxiv_2509_20618
