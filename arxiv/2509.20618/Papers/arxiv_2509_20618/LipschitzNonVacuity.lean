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

public import Papers.arxiv_2509_20618.LipschitzShattering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Intended-Domain Non-Vacuity on Bounded 1-Lipschitz Functions

Verification that `unitIntervalLipClass` simultaneously satisfies the boundedness,
gapped-dimension `TildeOmegaScale`, sample-consistent covering `TildeOmegaEntropy`, and
`TildeOmegaNat` (`n^{1 / 3}`) lower-bound conclusions at `p = 1`.

## Main declarations

- `Papers.arxiv_2509_20618.unitIntervalLipClass_nonvacuity`

## Source correspondence

Intended-domain non-vacuity witness at `p = 1` for `\label{thm: offset-lower-bound-2}`
(`natarajan.tex:220-226`), `\label{corr: transductive}` (`L246-249`),
`\label{thm: offset-lower-bound}` (`L375-379`), and `\label{corr: sequential}` (`L389-392`)
of `arXiv:2509.20618v1`.

## Formalization Notes

Uses `TildeOmegaEntropy` (`α^(-1) ≤ n`) for the covering-rate hypotheses of
`\label{corr: transductive}` and `\label{corr: sequential}` because `TildeOmegaScale` fails at
`n = 1` for `p > 0` (`README.md#formalization-notes` item 3).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Joint Intended-Domain Non-Vacuity Theorem -/

section LipNonVacuity

/-- **Joint Intended-Domain Non-Vacuity on 1-Lipschitz Functions**: `unitIntervalLipClass`
jointly satisfies the `[-1, 1]`-boundedness hypothesis, all gapped-dimension `TildeOmegaScale`
and sample-consistent covering `TildeOmegaEntropy` hypotheses (with `p = 1`), and all
`TildeOmegaNat` lower bounds (`n^{1 / 3}` up to polylog factors) for non-sequential and
sequential offset Rademacher complexity, transductive minimax regret, and online regression
(`tildeOmegaNat_transductiveRegretValue_of_entropy` and
`tildeOmegaNat_onlineRegressionValue_of_entropy`). -/
theorem unitIntervalLipClass_nonvacuity :
    (∀ f ∈ unitIntervalLipClass, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ C ≥ (2 : ℝ), TildeOmegaScale (fun α n ↦
        ((nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α
          (α / (20 * (n : ℝ) * C))).toNat : ℝ)) 1 ∧
        TildeOmegaNat (fun n ↦ sSup { v : ℝ |
          ∃ (x : Fin n → Set.Icc (0 : ℝ) 1) (μ : Fin n → ℝ),
          (∀ t, μ t ∈ Set.Icc (-1 : ℝ) 1) ∧
          v = expectedNonseqOffsetRademacher unitIntervalLipClass C μ x }) (1 / 3)) ∧
      (∀ C ≥ (2 : ℝ), TildeOmegaScale (fun α _ ↦
        ((seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α (α / 20)).toNat : ℝ)) 1 ∧
        TildeOmegaNat (fun n ↦ sSup { v : ℝ |
          ∃ (x : MistakeTree (Set.Icc (0 : ℝ) 1) n) (μ : MistakeTree ℝ n),
          (∀ b t, μ.queryAt b t ∈ Set.Icc (-1 : ℝ) 1) ∧
          v = expectedSeqOffsetRademacher unitIntervalLipClass C μ x }) (1 / 3)) ∧
      (TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ | ∃ x : Fin n → Set.Icc (0 : ℝ) 1,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) }) 1 ∧
        TildeOmegaNat (transductiveRegretValue unitIntervalLipClass) (1 / 3)) ∧
      (TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ | ∃ x : MistakeTree (Set.Icc (0 : ℝ) 1) n,
        seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) }) 1 ∧
        TildeOmegaNat (onlineRegressionValue unitIntervalLipClass) (1 / 3)) := by
  have hFbdd : ∀ f ∈ unitIntervalLipClass, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ hf z ↦ (mem_unitIntervalLipClass_iff.mp hf).2 z
  have hnon_scale : ∀ C ≥ (2 : ℝ), TildeOmegaScale (fun α n ↦
      ((nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α
        (α / (20 * (n : ℝ) * C))).toNat : ℝ)) 1 := by
    intro C hC
    refine tildeOmegaScale_iff.mpr ⟨1, ⟨zero_lt_one, by norm_num⟩, 1 / 2, by norm_num, 1,
      zero_lt_one, fun n hn α hα ↦ ?_⟩
    have hα_pos : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2
    let β : ℝ := α / (20 * (n : ℝ) * C)
    have hβ0 : 0 ≤ β := by positivity
    have h2β : 2 * β < α := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hden : (40 : ℝ) ≤ 20 * (n : ℝ) * C := by nlinarith
      have hle : β ≤ α / 40 := div_le_div_of_nonneg_left hα_pos.le (by norm_num) hden
      linarith
    obtain ⟨hk1, hklo, hnon, _⟩ := unitIntervalLipClass_shatters_floor_inv hα_pos hα1 hβ0
    obtain ⟨D, hD⟩ := unitIntervalLipClass_nonseqRealGappedDim_le h2β
    have hne : nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top D) hD
    set k := Nat.floor (1 / α)
    have hdim_le :
        (k : ℕ∞) ≤ nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β :=
      (natCast_le_nonseqRealGappedDim_iff hk1).mpr hnon
    have hk_le_toNat : (k : ℝ) ≤ ((nonseqRealGappedDim (fun a b ↦ |a - b|)
        unitIntervalLipClass α β).toNat : ℝ) := by
      have hle :
          k ≤ (nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β).toNat := by
        have := (ENat.natCast_toNat hne) ▸ hdim_le
        exact Nat.cast_le.mp this
      exact_mod_cast hle
    have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
      have hexp2 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [Real.exp_pos 1]
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) h1]
    have hlhs :
        (1 / 2 : ℝ) * α ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ (1 : ℝ) ≤
          1 / (2 * α) := by
      rw [Real.rpow_neg_one, Real.rpow_one]
      have hdiv1 : (1 / 2 : ℝ) * α⁻¹ = 1 / (2 * α) := by ring
      rw [hdiv1]
      exact div_le_self (by positivity) hlog1
    exact hlhs.trans (hklo.trans hk_le_toNat)
  have hseq_scale : TildeOmegaScale (fun α _ ↦
      ((seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α (α / 20)).toNat : ℝ)) 1 := by
    refine tildeOmegaScale_iff.mpr ⟨1, ⟨zero_lt_one, by norm_num⟩, 1 / 2, by norm_num, 1,
      zero_lt_one, fun n hn α hα ↦ ?_⟩
    have hα_pos : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2
    let β : ℝ := α / 20
    have hβ0 : 0 ≤ β := by positivity
    have h2β : 2 * β < α := by dsimp [β]; linarith
    obtain ⟨hk1, hklo, _, hseq⟩ := unitIntervalLipClass_shatters_floor_inv hα_pos hα1 hβ0
    obtain ⟨D, hD⟩ := unitIntervalLipClass_seqRealGappedDim_le h2β
    have hne : seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top D) hD
    set k := Nat.floor (1 / α)
    have hdim_le :
        (k : ℕ∞) ≤ seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β :=
      (natCast_le_seqRealGappedDim_iff hk1).mpr hseq
    have hk_le_toNat : (k : ℝ) ≤ ((seqRealGappedDim (fun a b ↦ |a - b|)
        unitIntervalLipClass α β).toNat : ℝ) := by
      have hle : k ≤ (seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β).toNat := by
        have := (ENat.natCast_toNat hne) ▸ hdim_le
        exact Nat.cast_le.mp this
      exact_mod_cast hle
    have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
      have hexp2 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [Real.exp_pos 1]
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) h1]
    have hlhs :
        (1 / 2 : ℝ) * α ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ (1 : ℝ) ≤
          1 / (2 * α) := by
      rw [Real.rpow_neg_one, Real.rpow_one]
      have hdiv1 : (1 / 2 : ℝ) * α⁻¹ = 1 / (2 * α) := by ring
      rw [hdiv1]
      exact div_le_self (by positivity) hlog1
    exact hlhs.trans (hklo.trans hk_le_toNat)
  have hnon_cov_entropy : TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ |
      ∃ x : Fin n → Set.Icc (0 : ℝ) 1,
      nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
      v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
        unitIntervalLipClass x α).toNat : ℝ) }) 1 := by
    refine tildeOmegaEntropy_iff.mpr ⟨1 / 3, ⟨by norm_num, by norm_num⟩, Real.log 2 / 6,
      by positivity, 1, zero_lt_one, fun n hn α hα hpack ↦ ?_⟩
    have hα_pos : 0 < α := hα.1
    have hα1 : α ≤ 1 / 3 := hα.2
    let γ : ℝ := 3 * α
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    obtain ⟨hk1, hklo, hnon_shat, _⟩ :=
      unitIntervalLipClass_shatters_floor_inv hγ_pos hγ1 (by norm_num : (0 : ℝ) ≤ 0)
    let k := Nat.floor (1 / γ)
    obtain ⟨x₀, hx₀⟩ := hasNonseqRealGappedDimGe_iff.mp hnon_shat
    obtain ⟨_, s, _, hsγ, hreal⟩ := nonseqRealGappedShatters_iff.mp hx₀
    have hk_le_n : k ≤ n := by
      have hk_le_inv : (k : ℝ) ≤ 1 / (3 * α) := Nat.floor_le (by positivity)
      have h13 : 1 / (3 * α) ≤ (n : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div] at hpack
        have h3a : 1 / (3 * α) ≤ 1 / α :=
          div_le_div_of_nonneg_left zero_le_one hα_pos (by linarith)
        exact h3a.trans hpack
      exact_mod_cast hk_le_inv.trans h13
    let x : Fin n → Set.Icc (0 : ℝ) 1 := fun t ↦
      if ht : t.val < k then x₀ ⟨t.val, ht⟩ else ⟨0, le_rfl, zero_le_one⟩
    have h2pow_le : ((2 ^ k : ℕ) : ℕ∞) ≤
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α := by
      rw [nonseqRealCoveringNumber_def]
      refine le_sInf fun _ ⟨V, hV_eq, hV⟩ ↦ hV_eq ▸ ?_
      rw [isNonseqRealCover_iff] at hV
      let φ : (Fin k → Bool) → Fin n → ℝ := fun ε ↦
        let f := (hreal ε).choose
        Classical.choose (hV.2 f (hreal ε).choose_spec.1)
      have hφ_mem : ∀ ε, φ ε ∈ V := fun ε ↦
        (Classical.choose_spec (hV.2 _ (hreal ε).choose_spec.1)).1
      have hφ_inj : Function.Injective φ := fun ε₁ ε₂ hEq ↦ by
        by_contra hne
        obtain ⟨i_k, hi⟩ : ∃ i_k : Fin k, ε₁ i_k ≠ ε₂ i_k := by
          by_contra hno; push Not at hno; exact hne (funext hno)
        let i_n : Fin n := ⟨i_k.val, lt_of_lt_of_le i_k.isLt hk_le_n⟩
        let f₁ := (hreal ε₁).choose
        let f₂ := (hreal ε₂).choose
        have hf₁ := (hreal ε₁).choose_spec.2 i_k
        have hf₂ := (hreal ε₂).choose_spec.2 i_k
        have hdist1 : |f₁ (x i_n) - φ ε₁ i_n| ≤ α :=
          (Classical.choose_spec (hV.2 f₁ (hreal ε₁).choose_spec.1)).2 i_n
        have hdist2 : |f₂ (x i_n) - φ ε₂ i_n| ≤ α :=
          (Classical.choose_spec (hV.2 f₂ (hreal ε₂).choose_spec.1)).2 i_n
        rw [hEq] at hdist1
        have hxi : x i_n = x₀ i_k := by
          change (if ht : i_k.val < k then x₀ ⟨i_k.val, ht⟩ else ⟨0, le_rfl, zero_le_one⟩) = x₀ i_k
          simp only [i_k.isLt, ↓reduceDIte]
          exact congrArg x₀ (Fin.ext rfl)
        rw [hxi] at hdist1 hdist2
        have hdiff_s : γ ≤ |f₁ (x₀ i_k) - f₂ (x₀ i_k)| := by
          have hs_gap := hsγ i_k
          cases h1 : ε₁ i_k <;> cases h2 : ε₂ i_k <;>
            simp only [h1, h2] at hi hf₁ hf₂
          · exact absurd rfl hi
          · have h_f1 : f₁ (x₀ i_k) = (s i_k).1 := by
              have hle0 : |f₁ (x₀ i_k) - (s i_k).1| ≤ 0 := by simpa using hf₁
              linarith [abs_nonpos_iff.mp hle0]
            have h_f2 : f₂ (x₀ i_k) = (s i_k).2 := by
              have hle0 : |f₂ (x₀ i_k) - (s i_k).2| ≤ 0 := by simpa using hf₂
              linarith [abs_nonpos_iff.mp hle0]
            rw [h_f1, h_f2, abs_sub_comm]; exact hs_gap
          · have h_f1 : f₁ (x₀ i_k) = (s i_k).2 := by
              have hle0 : |f₁ (x₀ i_k) - (s i_k).2| ≤ 0 := by simpa using hf₁
              linarith [abs_nonpos_iff.mp hle0]
            have h_f2 : f₂ (x₀ i_k) = (s i_k).1 := by
              have hle0 : |f₂ (x₀ i_k) - (s i_k).1| ≤ 0 := by simpa using hf₂
              linarith [abs_nonpos_iff.mp hle0]
            rw [h_f1, h_f2]; exact hs_gap
          · exact absurd rfl hi
        have tri := abs_sub_le (f₁ (x₀ i_k)) (φ ε₂ i_n) (f₂ (x₀ i_k))
        rw [abs_sub_comm (φ ε₂ i_n) (f₂ (x₀ i_k))] at tri
        dsimp [γ] at hdiff_s
        linarith
      have hcard : (Fintype.card (Fin k → Bool)) ≤ V.card :=
        Finset.card_le_card_of_injOn φ (fun ε _ ↦ hφ_mem ε) fun ε₁ _ ε₂ _ h ↦ hφ_inj h
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
      exact_mod_cast hcard
    have hcov_fin :
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ := by
      obtain ⟨D, hD⟩ := unitIntervalLipClass_nonseqRealGappedDim_le (α := 3 * α / 4) (β := α / 4)
        (by linarith)
      have hcov_le :=
        (log_nonseqRealCoveringNumber_le hFbdd (α := 3 * α / 4) (β := α / 4)
          (by linarith) (by linarith) hD x).1
      simpa [show 3 * α / 4 + α / 4 = α by ring] using hcov_le
    have h2pow_toNat : (2 ^ k : ℝ) ≤
        ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α).toNat : ℝ) := by
      have hle : 2 ^ k ≤
          (nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α).toNat := by
        have := (ENat.natCast_toNat hcov_fin) ▸ h2pow_le
        exact Nat.cast_le.mp this
      exact_mod_cast hle
    have hlog_ge : (k : ℝ) * Real.log 2 ≤
        Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2pow_toNat
      simpa [Real.log_pow] using h1
    have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
      have hexp2 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [Real.exp_pos 1]
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) h1]
    have hlhs :
        (Real.log 2 / 6) * α ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ (1 : ℝ) ≤
          (k : ℝ) * Real.log 2 := by
      rw [Real.rpow_neg_one, Real.rpow_one]
      have h16 : (Real.log 2 / 6) * α⁻¹ = ((1 : ℝ) / (2 * γ)) * Real.log 2 := by
        dsimp [γ]; ring
      have hdiv : (Real.log 2 / 6) * α⁻¹ / Real.log (2 * Real.exp 1 * (n : ℝ) / α) ≤
          (Real.log 2 / 6) * α⁻¹ :=
        div_le_self (by positivity) hlog1
      have hmul_le : ((1 : ℝ) / (2 * γ)) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hklo (Real.log_pos one_lt_two).le
      linarith
    have hmem_log : Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
        unitIntervalLipClass x α).toNat : ℝ) ∈ { v : ℝ | ∃ x : Fin n → Set.Icc (0 : ℝ) 1,
          nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
          v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
            unitIntervalLipClass x α).toNat : ℝ) } := ⟨x, hcov_fin, rfl⟩
    have hbdd_set : BddAbove { v : ℝ | ∃ x : Fin n → Set.Icc (0 : ℝ) 1,
        nonseqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
        v = Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) } := by
      obtain ⟨D, hD⟩ := unitIntervalLipClass_nonseqRealGappedDim_le (α := 3 * α / 4) (β := α / 4)
        (by linarith)
      refine ⟨16 * (D : ℝ) * (Real.log (2 * Real.exp 1 * n / (α / 4))) ^ 2, ?_⟩
      rintro _ ⟨x', _, rfl⟩
      have hcov_le :=
        (log_nonseqRealCoveringNumber_le hFbdd (α := 3 * α / 4) (β := α / 4)
          (by linarith) (by linarith) hD x').2
      simpa [show 3 * α / 4 + α / 4 = α by ring] using hcov_le
    exact hlhs.trans (hlog_ge.trans (le_csSup hbdd_set hmem_log))
  have hseq_cov_entropy : TildeOmegaEntropy (fun α n ↦ sSup { v : ℝ |
      ∃ x : MistakeTree (Set.Icc (0 : ℝ) 1) n,
      seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
      v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
        unitIntervalLipClass x α).toNat : ℝ) }) 1 := by
    refine tildeOmegaEntropy_iff.mpr ⟨1 / 3, ⟨by norm_num, by norm_num⟩, Real.log 2 / 6,
      by positivity, 1, zero_lt_one, fun n hn α hα hpack ↦ ?_⟩
    have hα_pos : 0 < α := hα.1
    have hα1 : α ≤ 1 / 3 := hα.2
    let γ : ℝ := 3 * α
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    obtain ⟨hk1, hklo, hnon_shat, _⟩ :=
      unitIntervalLipClass_shatters_floor_inv hγ_pos hγ1 (by norm_num : (0 : ℝ) ≤ 0)
    let k := Nat.floor (1 / γ)
    obtain ⟨x₀, hx₀⟩ := hasNonseqRealGappedDimGe_iff.mp hnon_shat
    obtain ⟨_, s, _, hsγ, hreal⟩ := nonseqRealGappedShatters_iff.mp hx₀
    have hk_le_n : k ≤ n := by
      have hk_le_inv : (k : ℝ) ≤ 1 / (3 * α) := Nat.floor_le (by positivity)
      have h13 : 1 / (3 * α) ≤ (n : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div] at hpack
        have h3a : 1 / (3 * α) ≤ 1 / α :=
          div_le_div_of_nonneg_left zero_le_one hα_pos (by linarith)
        exact h3a.trans hpack
      exact_mod_cast hk_le_inv.trans h13
    let ptsN : Fin n → Set.Icc (0 : ℝ) 1 := fun t ↦
      if ht : t.val < k then x₀ ⟨t.val, ht⟩ else ⟨0, le_rfl, zero_le_one⟩
    let x : MistakeTree (Set.Icc (0 : ℝ) 1) n := tupleMistakeTree ptsN
    have h2pow_le : ((2 ^ k : ℕ) : ℕ∞) ≤
        seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α := by
      rw [seqRealCoveringNumber_def]
      refine le_sInf fun _ ⟨V, hV_eq, hV⟩ ↦ hV_eq ▸ ?_
      rw [isSeqRealCover_iff] at hV
      let bConst : Fin n → Bool := fun _ ↦ false
      let φ : (Fin k → Bool) → MistakeTree ℝ n := fun ε ↦
        let f := (hreal ε).choose
        Classical.choose (hV f (hreal ε).choose_spec.1 bConst)
      have hφ_mem : ∀ ε, φ ε ∈ V := fun ε ↦
        (Classical.choose_spec (hV _ (hreal ε).choose_spec.1 bConst)).1
      have hφ_inj : Function.Injective φ := fun ε₁ ε₂ hEq ↦ by
        by_contra hne
        obtain ⟨i_k, hi⟩ : ∃ i_k : Fin k, ε₁ i_k ≠ ε₂ i_k := by
          by_contra hno; push Not at hno; exact hne (funext hno)
        let i_n : Fin n := ⟨i_k.val, lt_of_lt_of_le i_k.isLt hk_le_n⟩
        let f₁ := (hreal ε₁).choose
        let f₂ := (hreal ε₂).choose
        have hf₁ := (hreal ε₁).choose_spec.2 i_k
        have hf₂ := (hreal ε₂).choose_spec.2 i_k
        have hdist1 : |f₁ (x.queryAt bConst i_n) - (φ ε₁).queryAt bConst i_n| ≤ α :=
          (Classical.choose_spec (hV f₁ (hreal ε₁).choose_spec.1 bConst)).2 i_n
        have hdist2 : |f₂ (x.queryAt bConst i_n) - (φ ε₂).queryAt bConst i_n| ≤ α :=
          (Classical.choose_spec (hV f₂ (hreal ε₂).choose_spec.1 bConst)).2 i_n
        rw [hEq] at hdist1
        have hxi : x.queryAt bConst i_n = x₀ i_k := by
          dsimp [x, i_n]; rw [queryAt_tupleMistakeTree]
          change (if ht : i_k.val < k then x₀ ⟨i_k.val, ht⟩ else ⟨0, le_rfl, zero_le_one⟩) = x₀ i_k
          simp only [i_k.isLt, ↓reduceDIte]
          exact congrArg x₀ (Fin.ext rfl)
        rw [hxi] at hdist1 hdist2
        have hdiff_s : γ ≤ |f₁ (x₀ i_k) - f₂ (x₀ i_k)| := by
          have hs_gap := hsγ i_k
          cases h1 : ε₁ i_k <;> cases h2 : ε₂ i_k <;>
            simp only [h1, h2] at hi hf₁ hf₂
          · exact absurd rfl hi
          · have h_f1 : f₁ (x₀ i_k) = (s i_k).1 := by
              have hle0 : |f₁ (x₀ i_k) - (s i_k).1| ≤ 0 := by simpa using hf₁
              linarith [abs_nonpos_iff.mp hle0]
            have h_f2 : f₂ (x₀ i_k) = (s i_k).2 := by
              have hle0 : |f₂ (x₀ i_k) - (s i_k).2| ≤ 0 := by simpa using hf₂
              linarith [abs_nonpos_iff.mp hle0]
            rw [h_f1, h_f2, abs_sub_comm]; exact hs_gap
          · have h_f1 : f₁ (x₀ i_k) = (s i_k).2 := by
              have hle0 : |f₁ (x₀ i_k) - (s i_k).2| ≤ 0 := by simpa using hf₁
              linarith [abs_nonpos_iff.mp hle0]
            have h_f2 : f₂ (x₀ i_k) = (s i_k).1 := by
              have hle0 : |f₂ (x₀ i_k) - (s i_k).1| ≤ 0 := by simpa using hf₂
              linarith [abs_nonpos_iff.mp hle0]
            rw [h_f1, h_f2]; exact hs_gap
          · exact absurd rfl hi
        have tri := abs_sub_le (f₁ (x₀ i_k)) ((φ ε₂).queryAt bConst i_n) (f₂ (x₀ i_k))
        rw [abs_sub_comm ((φ ε₂).queryAt bConst i_n) (f₂ (x₀ i_k))] at tri
        dsimp [γ] at hdiff_s
        linarith
      have hcard : (Fintype.card (Fin k → Bool)) ≤ V.card :=
        Finset.card_le_card_of_injOn φ (fun ε _ ↦ hφ_mem ε) fun ε₁ _ ε₂ _ h ↦ hφ_inj h
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
      exact_mod_cast hcard
    have hα_quarter_le2 : α / 4 ≤ 2 := by linarith
    have hcov_fin :
        seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ := by
      obtain ⟨D, hD⟩ := unitIntervalLipClass_seqRealGappedDim_le (α := 3 * α / 4) (β := α / 4)
        (by linarith)
      have hcov_le := (log_seqRealCoveringNumber_le_of_beta_le_two unitIntervalLipClass hFbdd
        (α := 3 * α / 4) (β := α / 4) (by linarith) ⟨by linarith, hα_quarter_le2⟩ hD hn x).1
      simpa [show 3 * α / 4 + α / 4 = α by ring] using hcov_le
    have h2pow_toNat : (2 ^ k : ℝ) ≤
        ((seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α).toNat : ℝ) := by
      have hle : 2 ^ k ≤
          (seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α).toNat := by
        have := (ENat.natCast_toNat hcov_fin) ▸ h2pow_le
        exact Nat.cast_le.mp this
      exact_mod_cast hle
    have hlog_ge : (k : ℝ) * Real.log 2 ≤
        Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2pow_toNat
      simpa [Real.log_pow] using h1
    have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / α) := by
      have hexp2 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / α := by
        rw [le_div_iff₀ hα_pos]; nlinarith [Real.exp_pos 1]
      linarith [Real.log_exp (1 : ℝ), Real.log_le_log (Real.exp_pos 1) h1]
    have hlhs :
        (Real.log 2 / 6) * α ^ (-1 : ℝ) / (Real.log (2 * Real.exp 1 * (n : ℝ) / α)) ^ (1 : ℝ) ≤
          (k : ℝ) * Real.log 2 := by
      rw [Real.rpow_neg_one, Real.rpow_one]
      have h16 : (Real.log 2 / 6) * α⁻¹ = ((1 : ℝ) / (2 * γ)) * Real.log 2 := by
        dsimp [γ]; ring
      have hdiv : (Real.log 2 / 6) * α⁻¹ / Real.log (2 * Real.exp 1 * (n : ℝ) / α) ≤
          (Real.log 2 / 6) * α⁻¹ :=
        div_le_self (by positivity) hlog1
      have hmul_le : ((1 : ℝ) / (2 * γ)) * Real.log 2 ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hklo (Real.log_pos one_lt_two).le
      linarith
    have hmem_log : Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
        unitIntervalLipClass x α).toNat : ℝ) ∈ { v : ℝ |
          ∃ x : MistakeTree (Set.Icc (0 : ℝ) 1) n,
          seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
          v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
            unitIntervalLipClass x α).toNat : ℝ) } := ⟨x, hcov_fin, rfl⟩
    have hbdd_set : BddAbove { v : ℝ | ∃ x : MistakeTree (Set.Icc (0 : ℝ) 1) n,
        seqRealCoveringNumber (fun a b ↦ |a - b|) unitIntervalLipClass x α ≠ ⊤ ∧
        v = Real.log ((seqRealCoveringNumber (fun a b ↦ |a - b|)
          unitIntervalLipClass x α).toNat : ℝ) } := by
      obtain ⟨D, hD⟩ := unitIntervalLipClass_seqRealGappedDim_le (α := 3 * α / 4) (β := α / 4)
        (by linarith)
      refine ⟨(D : ℝ) * Real.log (2 * Real.exp 1 * n / (α / 4)), ?_⟩
      rintro _ ⟨x', _, rfl⟩
      have hcov_le := (log_seqRealCoveringNumber_le_of_beta_le_two unitIntervalLipClass hFbdd
        (α := 3 * α / 4) (β := α / 4) (by linarith) ⟨by linarith, hα_quarter_le2⟩ hD hn x').2
      simpa [show 3 * α / 4 + α / 4 = α by ring] using hcov_le
    exact hlhs.trans (hlog_ge.trans (le_csSup hbdd_set hmem_log))
  refine ⟨hFbdd, fun C hC ↦ ⟨hnon_scale C hC, ?_⟩, fun C hC ↦ ⟨hseq_scale, ?_⟩,
    ⟨hnon_cov_entropy, ?_⟩, ⟨hseq_cov_entropy, ?_⟩⟩
  · simpa [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] using
      tildeOmegaNat_nonseqOffsetRademacher hFbdd hC zero_lt_one (hnon_scale C hC)
  · simpa [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] using
      tildeOmegaNat_seqOffsetRademacher hFbdd hC zero_le_one hseq_scale
  · simpa [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] using
      tildeOmegaNat_transductiveRegretValue_of_entropy hFbdd zero_le_one hnon_cov_entropy
  · simpa [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] using
      tildeOmegaNat_onlineRegressionValue_of_entropy hFbdd zero_le_one hseq_cov_entropy

end LipNonVacuity

end Papers.arxiv_2509_20618
