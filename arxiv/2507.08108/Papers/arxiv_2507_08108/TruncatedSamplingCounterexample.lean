module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.TruncatedSamplingBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unshifted Logarithmic Bandwidth Counterexample on `Fin 8` (`arXiv:2507.08108v1`)

This module formalizes the compiling counterexample to the unshifted logarithmic bandwidth formula
in Lemma 3.3 (`\label{lm:tv_distance}`, `text/sampling.tex` line 104) under standard Lean axioms:

1. **Band-$1$ matching permanent recurrence**: `bandOneMatchings`, `l1BandDist`,
   `bandOneWeightSum` satisfying the exact Fibonacci-like recurrence
   `bandOneWeightSum (m + 2) β = bandOneWeightSum (m + 1) β + exp (-2β) * bandOneWeightSum m β`,
   giving `(truncatedMallowsMatrix 8 1 1 β).permanent =
   1 + 7 e^{-2β} + 15 e^{-4β} + 10 e^{-6β} + e^{-8β}`.
2. **Eighteen explicit out-of-band permutations on `Fin 8`**: `witnessOutPermFin8` enumerates $18$
   distinct permutations in `outOfBandFinset 8 1` of $L_1$ distance $4$ (weight $e^{-4\beta}$).
3. **Counterexample (`counterexample_lemma33_unshifted_bandwidth`)**: at $n = 8, \alpha = 1,
   \beta = 2, \varepsilon = 13/1250$, the unshifted formula
   $k_{\mathrm{raw}} = \log(n/\varepsilon) / \log((1 + e^{-2\beta}) / (2 e^{-2\beta}))$
   satisfies $1 < k_{\mathrm{raw}} < 2$, yet for integer bandwidth $k = \lfloor k_{\mathrm{raw}}
   \rfloor = 1$, $\mathrm{tvDist}(\mathbb{P}_{1, 2}, \mathbb{P}_{1, 2}^{(1)}) > \varepsilon$.

## Main declarations

* `Papers.arxiv_2507_08108.counterexample_lemma33_unshifted_bandwidth`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`, `text/sampling.tex` (`\label{lm:tv_distance}`, line 104).
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### Lemma 3.3 Unshifted Bandwidth Counterexample (`Fin 8`) -/

private def bandOneMatchings (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π ↦ ∀ i : Fin n, Int.natAbs ((π i : ℤ) - (i : ℤ)) ≤ 1

private def l1BandDist {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((π i : ℤ) - (i : ℤ))

private lemma mallowsDist_one_eq_l1BandDist {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mallowsDist 1 π 1 = (l1BandDist π : ℝ) := by
  rw [mallowsDist_def, l1BandDist, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mallowsCoordDist_one, Equiv.Perm.one_apply, coordAbsDiff_def]
  rcases le_total i.val (π i).val with h | h
  · have hnat : Int.natAbs ((π i : ℤ) - (i : ℤ)) = (π i).val - i.val := by omega
    rw [hnat, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hnat : Int.natAbs ((π i : ℤ) - (i : ℤ)) = i.val - (π i).val := by omega
    rw [hnat, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma bandOne_perm_weight {n : ℕ} {β : ℝ} {π : Equiv.Perm (Fin n)} (d : ℕ)
    (hd : l1BandDist π = d) :
    mallowsWeight 1 β π 1 = Real.exp (-β * (d : ℝ)) := by
  rw [mallowsWeight_def, mallowsDist_one_eq_l1BandDist, hd]

private noncomputable def bandOneWeightSum (n : ℕ) (β : ℝ) : ℝ :=
  ∑ π ∈ bandOneMatchings n, mallowsWeight 1 β π 1

private lemma bandOneWeightSum_zero (β : ℝ) : bandOneWeightSum 0 β = 1 := by
  classical
  have huniv : bandOneMatchings 0 = {1} := by
    ext π
    simp [bandOneMatchings, Subsingleton.elim π 1]
  rw [bandOneWeightSum, huniv, Finset.sum_singleton, bandOne_perm_weight 0]
  · norm_num
  · simp [l1BandDist]

private lemma bandOneWeightSum_one (β : ℝ) : bandOneWeightSum 1 β = 1 := by
  classical
  have huniv : bandOneMatchings 1 = {1} := by
    ext π
    simp [bandOneMatchings, Subsingleton.elim π 1]
  rw [bandOneWeightSum, huniv, Finset.sum_singleton, bandOne_perm_weight 0]
  · norm_num
  · simp [l1BandDist]

private noncomputable def bandOne_lift1 {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun r : Fin (m + 2) ↦ if hr : r.val < m + 1 then ⟨(σ ⟨r.val, hr⟩).val, by omega⟩
      else Fin.last (m + 1))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ by
      by_cases h₁ : r₁.val < m + 1 <;> by_cases h₂ : r₂.val < m + 1
      · simp only [h₁, ↓reduceDIte, h₂, Fin.ext_iff] at h
        have hs : (⟨r₁.val, h₁⟩ : Fin (m + 1)) = ⟨r₂.val, h₂⟩ := σ.injective (Fin.ext h)
        have hval := congrArg (Fin.val : Fin (m + 1) → ℕ) hs
        exact Fin.ext hval
      · simp only [h₁, ↓reduceDIte, h₂, Fin.ext_iff, Fin.val_last] at h
        exact absurd h (Nat.ne_of_lt (σ ⟨r₁.val, h₁⟩).isLt)
      · simp only [h₁, ↓reduceDIte, h₂, Fin.ext_iff, Fin.val_last] at h
        exact absurd h.symm (Nat.ne_of_lt (σ ⟨r₂.val, h₂⟩).isLt)
      · exact Fin.ext (by omega), rfl⟩)

private noncomputable def bandOne_lift2 {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun r : Fin (m + 2) ↦
      if hr : r.val < m then ⟨(σ ⟨r.val, hr⟩).val, by omega⟩
      else if r.val = m then Fin.last (m + 1)
      else ⟨m, by omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ by
      by_cases h₁ : r₁.val < m <;> by_cases h₂ : r₂.val < m
      · simp only [h₁, ↓reduceDIte, h₂, Fin.ext_iff] at h
        have hs : (⟨r₁.val, h₁⟩ : Fin m) = ⟨r₂.val, h₂⟩ := σ.injective (Fin.ext h)
        have hval := congrArg (Fin.val : Fin m → ℕ) hs
        exact Fin.ext hval
      · simp only [h₁, ↓reduceDIte, h₂] at h
        have hlt := (σ ⟨r₁.val, h₁⟩).isLt
        split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_last] at h <;> omega
      · simp only [h₁, ↓reduceDIte, h₂] at h
        have hlt := (σ ⟨r₂.val, h₂⟩).isLt
        split_ifs at h <;> simp only [Fin.ext_iff, Fin.val_last] at h <;> omega
      · simp only [h₁, ↓reduceDIte, h₂] at h
        by_cases e₁ : r₁.val = m <;> by_cases e₂ : r₂.val = m
        · exact Fin.ext (by omega)
        · simp only [e₁, ↓reduceIte, e₂, Fin.ext_iff, Fin.val_last] at h; omega
        · simp only [e₁, ↓reduceIte, e₂, Fin.ext_iff, Fin.val_last] at h; omega
        · exact Fin.ext (by omega), rfl⟩)

private lemma bandOne_lift1_lt {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (r : Fin (m + 2))
    (hr : r.val < m + 1) :
    bandOne_lift1 σ r = ⟨(σ ⟨r.val, hr⟩).val, by omega⟩ := by
  rw [bandOne_lift1, Equiv.ofBijective_apply]
  split_ifs
  rfl

private lemma bandOne_lift1_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    bandOne_lift1 σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
  rw [bandOne_lift1, Equiv.ofBijective_apply]
  split_ifs with h
  · simp at h
  · rfl

private lemma bandOne_lift2_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m + 2))
    (hr : r.val < m) :
    bandOne_lift2 σ r = ⟨(σ ⟨r.val, hr⟩).val, by omega⟩ := by
  rw [bandOne_lift2, Equiv.ofBijective_apply]
  split_ifs
  rfl

private lemma bandOne_lift2_m {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    bandOne_lift2 σ ⟨m, by omega⟩ = Fin.last (m + 1) := by
  rw [bandOne_lift2, Equiv.ofBijective_apply]
  split_ifs with h1 h2
  · simp at h1
  · rfl
  · simp at h2

private lemma bandOne_lift2_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    bandOne_lift2 σ (Fin.last (m + 1)) = ⟨m, by omega⟩ := by
  rw [bandOne_lift2, Equiv.ofBijective_apply]
  split_ifs with h1 h2
  · simp at h1
  · simp at h2
  · rfl

private lemma bandOneWeightSum_succ_succ (m : ℕ) (β : ℝ) :
    bandOneWeightSum (m + 2) β =
      bandOneWeightSum (m + 1) β + Real.exp (-2 * β) * bandOneWeightSum m β := by
  classical
  let S_fix := (bandOneMatchings (m + 2)).filter fun π ↦ π (Fin.last (m + 1)) = Fin.last (m + 1)
  let S_swap := (bandOneMatchings (m + 2)).filter fun π ↦ π (Fin.last (m + 1)) ≠ Fin.last (m + 1)
  have hsplit : bandOneWeightSum (m + 2) β =
      (∑ π ∈ S_fix, mallowsWeight 1 β π 1) + (∑ π ∈ S_swap, mallowsWeight 1 β π 1) := by
    rw [bandOneWeightSum, ← Finset.sum_filter_add_sum_filter_not (bandOneMatchings (m + 2))
      (fun π ↦ π (Fin.last (m + 1)) = Fin.last (m + 1))]
  have hfix : ∑ π ∈ S_fix, mallowsWeight 1 β π 1 = bandOneWeightSum (m + 1) β := by
    rw [bandOneWeightSum]
    symm
    refine Finset.sum_bij (fun σ _ ↦ bandOne_lift1 σ) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ ?_) (fun π hπ ↦ ?_) (fun σ _ ↦ ?_)
    · have hσb := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩, ?_⟩
      · by_cases hr : r.val < m + 1
        · rw [bandOne_lift1_lt σ r hr]
          simpa using hσb ⟨r.val, hr⟩
        · have hrl : r = Fin.last (m + 1) := Fin.ext (by simp; omega)
          subst hrl
          rw [bandOne_lift1_last]
          simp
      · exact bandOne_lift1_last σ
    · ext r
      have hr := congrFun (congrArg DFunLike.coe h) r.castSucc
      have h1 := bandOne_lift1_lt σ₁ r.castSucc r.isLt
      have h2 := bandOne_lift1_lt σ₂ r.castSucc r.isLt
      rw [h1, h2] at hr
      simpa [Fin.ext_iff] using hr
    · obtain ⟨hπb, hπfix⟩ := Finset.mem_filter.mp hπ
      have hπb' := (Finset.mem_filter.mp hπb).2
      have hlt_lt : ∀ r : Fin (m + 1), (π r.castSucc).val < m + 1 := fun r ↦ by
        have hne : π r.castSucc ≠ π (Fin.last (m + 1)) :=
          π.injective.ne (Fin.castSucc_lt_last r).ne
        rw [hπfix] at hne
        have := Fin.val_ne_of_ne hne
        have := (π r.castSucc).isLt
        simp only [Fin.val_last] at *
        omega
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective
        (fun r : Fin (m + 1) ↦ ⟨(π r.castSucc).val, hlt_lt r⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ by
          have hv : (π r₁.castSucc).val = (π r₂.castSucc).val := by
            simpa [Fin.ext_iff] using h
          exact Fin.castSucc_inj.mp (π.injective (Fin.ext hv)), rfl⟩)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩, ?_⟩
      · simpa [σ] using hπb' r.castSucc
      · ext r
        by_cases hr : r.val < m + 1
        · rw [bandOne_lift1_lt σ r hr]
          rfl
        · have hrl : r = Fin.last (m + 1) := Fin.ext (by simp; omega)
          subst hrl
          rw [bandOne_lift1_last, hπfix]
    · rw [bandOne_perm_weight (l1BandDist σ) rfl, bandOne_perm_weight (l1BandDist σ)]
      rw [l1BandDist, l1BandDist, Fin.sum_univ_castSucc]
      have hlast : Int.natAbs ((bandOne_lift1 σ (Fin.last (m + 1)) : ℤ) -
          ((Fin.last (m + 1) : Fin (m + 2)) : ℤ)) = 0 := by
        rw [bandOne_lift1_last]
        simp
      have hinit : ∑ r : Fin (m + 1), Int.natAbs ((bandOne_lift1 σ r.castSucc : ℤ) -
          (r.castSucc : ℤ)) = ∑ r : Fin (m + 1), Int.natAbs ((σ r : ℤ) - (r : ℤ)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [bandOne_lift1_lt σ r.castSucc r.isLt]
          rfl
      rw [hinit, hlast, add_zero]
  have hswap : ∑ π ∈ S_swap, mallowsWeight 1 β π 1 =
      Real.exp (-2 * β) * bandOneWeightSum m β := by
    rw [bandOneWeightSum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun σ _ ↦ bandOne_lift2 σ) (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ h ↦ ?_) (fun π hπ ↦ ?_) (fun σ _ ↦ ?_)
    · have hσb := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩, ?_⟩
      · by_cases hr : r.val < m
        · rw [bandOne_lift2_lt σ r hr]
          simpa using hσb ⟨r.val, hr⟩
        · by_cases hrm : r.val = m
          · have hr_eq : r = ⟨m, by omega⟩ := Fin.ext hrm
            rw [hr_eq, bandOne_lift2_m]
            simp only [Fin.val_last]
            omega
          · have hr_eq : r = Fin.last (m + 1) := Fin.ext (by simp; omega)
            rw [hr_eq, bandOne_lift2_last]
            simp only [Fin.val_last]
            omega
      · rw [bandOne_lift2_last]
        simp [Fin.ext_iff]
    · ext r
      have hr := congrFun (congrArg DFunLike.coe h) r.castSucc.castSucc
      have h1 := bandOne_lift2_lt σ₁ r.castSucc.castSucc r.isLt
      have h2 := bandOne_lift2_lt σ₂ r.castSucc.castSucc r.isLt
      rw [h1, h2] at hr
      simpa [Fin.ext_iff] using hr
    · obtain ⟨hπb, hπne⟩ := Finset.mem_filter.mp hπ
      have hπb' := (Finset.mem_filter.mp hπb).2
      have hlast_val : (π (Fin.last (m + 1))).val = m := by
        have h1 := hπb' (Fin.last (m + 1))
        have h2 := Fin.val_ne_of_ne hπne
        simp only [Fin.val_last] at *
        omega
      let u := π⁻¹ (Fin.last (m + 1))
      have hu_eq : π u = Fin.last (m + 1) := π.apply_symm_apply _
      have hu_val : u.val = m := by
        have h1 := hπb' u
        rw [hu_eq, Fin.val_last] at h1
        have hu_ne : u ≠ Fin.last (m + 1) := fun h ↦ by
          rw [h] at hu_eq; exact hπne hu_eq
        have := Fin.val_ne_of_ne hu_ne
        simp only [Fin.val_last] at *
        omega
      have hm_eq : π ⟨m, by omega⟩ = Fin.last (m + 1) := by
        rwa [show (⟨m, by omega⟩ : Fin (m + 2)) = u from Fin.ext hu_val.symm]
      have hlt_lt : ∀ r : Fin m, (π ⟨r.val, by omega⟩).val < m := fun r ↦ by
        have h1 : π ⟨r.val, by omega⟩ ≠ π ⟨m, by omega⟩ :=
          π.injective.ne (Fin.ne_of_val_ne (by simp; omega))
        have h2 : π ⟨r.val, by omega⟩ ≠ π (Fin.last (m + 1)) :=
          π.injective.ne (Fin.ne_of_val_ne (by simp; omega))
        rw [hm_eq] at h1
        have h1v := Fin.val_ne_of_ne h1
        have h2v := Fin.val_ne_of_ne h2
        rw [hlast_val] at h2v
        simp only [Fin.val_last] at h1v
        have := (π ⟨r.val, by omega⟩).isLt
        omega
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective
        (fun r : Fin m ↦ ⟨(π ⟨r.val, by omega⟩).val, hlt_lt r⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦ by
          have hv : (π ⟨r₁.val, by omega⟩).val = (π ⟨r₂.val, by omega⟩).val := by
            simpa [Fin.ext_iff] using h
          have hp : π ⟨r₁.val, by omega⟩ = π ⟨r₂.val, by omega⟩ := Fin.ext hv
          have hidx := congrArg Fin.val (π.injective hp)
          exact Fin.ext (by simpa using hidx), rfl⟩)
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩, ?_⟩
      · simpa [σ] using hπb' ⟨r.val, by omega⟩
      · ext r
        by_cases hr : r.val < m
        · rw [bandOne_lift2_lt σ r hr]
          rfl
        · by_cases hrm : r.val = m
          · have hrm_fin : r = ⟨m, by omega⟩ := Fin.ext hrm
            rw [hrm_fin, bandOne_lift2_m, hm_eq]
          · have hrl : r = Fin.last (m + 1) := Fin.ext (by simp; omega)
            rw [hrl, bandOne_lift2_last]
            simpa using hlast_val.symm
    · rw [bandOne_perm_weight (l1BandDist σ) rfl, bandOne_perm_weight (l1BandDist σ + 2)]
      · rw [Nat.cast_add, Nat.cast_ofNat, mul_add, neg_mul, Real.exp_add]
        ring_nf
      · rw [l1BandDist, l1BandDist, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hsum_m : ∑ r : Fin m, Int.natAbs ((bandOne_lift2 σ r.castSucc.castSucc : ℤ) -
            (r.castSucc.castSucc : ℤ)) = ∑ r : Fin m, Int.natAbs ((σ r : ℤ) - (r : ℤ)) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [bandOne_lift2_lt σ r.castSucc.castSucc r.isLt]
            rfl
        have h1 : Int.natAbs ((bandOne_lift2 σ (Fin.last m).castSucc : ℤ) -
            ((Fin.last m).castSucc : ℤ)) = 1 := by
          have hcast : (Fin.last m : Fin (m + 1)).castSucc = ⟨m, by omega⟩ := rfl
          rw [hcast, bandOne_lift2_m]
          simp only [Fin.val_last]
          omega
        have h2 : Int.natAbs ((bandOne_lift2 σ (Fin.last (m + 1)) : ℤ) -
            ((Fin.last (m + 1)) : ℤ)) = 1 := by
          rw [bandOne_lift2_last]
          simp only [Fin.val_last]
          omega
        rw [hsum_m, h1, h2]
  rw [hsplit, hfix, hswap]

private lemma permanent_truncated_fin8_one (β : ℝ) :
    (truncatedMallowsMatrix 8 (1 : ℝ) 1 β).permanent =
      1 + 7 * Real.exp (-2 * β) + 15 * Real.exp (-4 * β) + 10 * Real.exp (-6 * β) +
        Real.exp (-8 * β) := by
  classical
  have hperm_eq : (truncatedMallowsMatrix 8 (1 : ℝ) 1 β).permanent = bandOneWeightSum 8 β := by
    rw [Matrix.permanent, bandOneWeightSum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Equiv.Perm (Fin 8)))
      (fun π ↦ ∀ i : Fin 8, coordAbsDiff (π i) i ≤ (1 : ℝ))
      (fun π ↦ ∏ i : Fin 8, truncatedMallowsMatrix 8 1 1 β (π i) i)).symm
    rw [hsplit]
    have hzero : ∑ π ∈ Finset.univ.filter
        (fun π : Equiv.Perm (Fin 8) ↦ ¬∀ i : Fin 8, coordAbsDiff (π i) i ≤ (1 : ℝ)),
        ∏ i : Fin 8, truncatedMallowsMatrix 8 1 1 β (π i) i = 0 := by
      refine Finset.sum_eq_zero fun π hπ ↦ ?_
      have hnot := (Finset.mem_filter.mp hπ).2
      simp only [prod_truncatedMallowsMatrix_eq, hnot, ↓reduceIte]
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin 8) ↦
        ∀ i : Fin 8, coordAbsDiff (π i) i ≤ (1 : ℝ)) = bandOneMatchings 8 := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bandOneMatchings]
      constructor
      · intro h i
        have hi := h i
        rw [coordAbsDiff_def, abs_sub_le_iff] at hi
        have h₁ : (((π i : ℤ) - (i : ℤ) : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; exact hi.1
        have h₂ : (((i : ℤ) - (π i : ℤ) : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; exact hi.2
        have hi₁ := Int.cast_le.mp h₁
        have hi₂ := Int.cast_le.mp h₂
        omega
      · intro h i
        have hi := h i
        have h₁ : ((π i : ℤ) - (i : ℤ) : ℝ) ≤ (1 : ℝ) := by
          exact_mod_cast (by omega : (π i : ℤ) - (i : ℤ) ≤ (1 : ℤ))
        have h₂ : ((i : ℤ) - (π i : ℤ) : ℝ) ≤ (1 : ℝ) := by
          exact_mod_cast (by omega : (i : ℤ) - (π i : ℤ) ≤ (1 : ℤ))
        push_cast at h₁ h₂
        rw [coordAbsDiff_def, abs_sub_le_iff]
        exact ⟨h₁, h₂⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hband : ∀ i : Fin 8, coordAbsDiff (π i) i ≤ (1 : ℝ) := by
      intro i
      have hi := (Finset.mem_filter.mp hπ).2 i
      have h₁ : ((π i : ℤ) - (i : ℤ) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast (by omega : (π i : ℤ) - (i : ℤ) ≤ (1 : ℤ))
      have h₂ : ((i : ℤ) - (π i : ℤ) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast (by omega : (i : ℤ) - (π i : ℤ) ≤ (1 : ℤ))
      push_cast at h₁ h₂
      rw [coordAbsDiff_def, abs_sub_le_iff]
      exact ⟨h₁, h₂⟩
    rw [prod_truncatedMallowsMatrix_eq]
    split_ifs
    rfl
  rw [hperm_eq]
  set q := Real.exp (-2 * β) with hq
  have hb0 : bandOneWeightSum 0 β = 1 := bandOneWeightSum_zero β
  have hb1 : bandOneWeightSum 1 β = 1 := bandOneWeightSum_one β
  have hb2 : bandOneWeightSum 2 β = 1 + q := by
    rw [bandOneWeightSum_succ_succ 0, hb1, hb0, mul_one]
  have hb3 : bandOneWeightSum 3 β = 1 + 2 * q := by
    rw [bandOneWeightSum_succ_succ 1, hb2, hb1, mul_one]; ring
  have hb4 : bandOneWeightSum 4 β = 1 + 3 * q + q ^ 2 := by
    rw [bandOneWeightSum_succ_succ 2, hb3, hb2]; ring
  have hb5 : bandOneWeightSum 5 β = 1 + 4 * q + 3 * q ^ 2 := by
    rw [bandOneWeightSum_succ_succ 3, hb4, hb3]; ring
  have hb6 : bandOneWeightSum 6 β = 1 + 5 * q + 6 * q ^ 2 + q ^ 3 := by
    rw [bandOneWeightSum_succ_succ 4, hb5, hb4]; ring
  have hb7 : bandOneWeightSum 7 β = 1 + 6 * q + 10 * q ^ 2 + 4 * q ^ 3 := by
    rw [bandOneWeightSum_succ_succ 5, hb6, hb5]; ring
  have hb8 : bandOneWeightSum 8 β = 1 + 7 * q + 15 * q ^ 2 + 10 * q ^ 3 + q ^ 4 := by
    rw [bandOneWeightSum_succ_succ 6, hb7, hb6]; ring
  have hq2 : Real.exp (-4 * β) = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hq3 : Real.exp (-6 * β) = q ^ 3 := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hq4 : Real.exp (-8 * β) = q ^ 4 := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  rw [hb8, hq2, hq3, hq4]

private def witnessOutPermFin8 (p : Fin 6 × Fin 3) : Equiv.Perm (Fin 8) :=
  let a : Fin 8 := ⟨p.1.val, by omega⟩
  let b : Fin 8 := ⟨p.1.val + 1, by omega⟩
  let c : Fin 8 := ⟨p.1.val + 2, by omega⟩
  match p.2 with
  | 0 => Equiv.swap a c
  | 1 => Equiv.swap a b * Equiv.swap b c
  | 2 => Equiv.swap b c * Equiv.swap a b

private lemma witnessOutPermFin8_apply_lt {p : Fin 6 × Fin 3} {x : Fin 8} (hx : x.val < p.1.val) :
    witnessOutPermFin8 p x = x := by
  have hxa : x ≠ ⟨p.1.val, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  have hxb : x ≠ ⟨p.1.val + 1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  have hxc : x ≠ ⟨p.1.val + 2, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  rcases p with ⟨a₀, k₀⟩
  fin_cases k₀ <;>
    simp [witnessOutPermFin8, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      hxa, hxb, hxc]

private lemma witnessOutPermFin8_apply_fst_gt (a₀ : Fin 6) (k₀ : Fin 3) :
    a₀.val < (witnessOutPermFin8 (a₀, k₀) ⟨a₀.val, by omega⟩).val := by
  have hab : (⟨a₀.val, by omega⟩ : Fin 8) ≠ ⟨a₀.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hac : (⟨a₀.val, by omega⟩ : Fin 8) ≠ ⟨a₀.val + 2, by omega⟩ := by simp [Fin.ext_iff]
  fin_cases k₀ <;>
    simp [witnessOutPermFin8, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac]

private lemma witnessOutPermFin8_injective : Function.Injective witnessOutPermFin8 := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have h1 := witnessOutPermFin8_apply_fst_gt a₁ k₁
      have h2 := witnessOutPermFin8_apply_lt (p := (a₂, k₂)) (x := ⟨a₁.val, by omega⟩) hlt
      have hev := congrArg (fun f : Equiv.Perm (Fin 8) ↦ (f ⟨a₁.val, by omega⟩).val) h
      simp only [h2] at hev
      omega
    · rfl
    · have h1 := witnessOutPermFin8_apply_fst_gt a₂ k₂
      have h2 := witnessOutPermFin8_apply_lt (p := (a₁, k₁)) (x := ⟨a₂.val, by omega⟩) hgt
      have hev := congrArg (fun f : Equiv.Perm (Fin 8) ↦ (f ⟨a₂.val, by omega⟩).val) h
      simp only [h2] at hev
      omega
  subst ha
  have hab : (⟨a₁.val, by omega⟩ : Fin 8) ≠ ⟨a₁.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hac : (⟨a₁.val, by omega⟩ : Fin 8) ≠ ⟨a₁.val + 2, by omega⟩ := by simp [Fin.ext_iff]
  have hbc : (⟨a₁.val + 1, by omega⟩ : Fin 8) ≠ ⟨a₁.val + 2, by omega⟩ := by
    simp [Fin.ext_iff]
  have hevA := congrArg (fun f : Equiv.Perm (Fin 8) ↦ (f ⟨a₁.val, by omega⟩).val) h
  have hevB := congrArg (fun f : Equiv.Perm (Fin 8) ↦ (f ⟨a₁.val + 1, by omega⟩).val) h
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [witnessOutPermFin8, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
      hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hevA hevB <;>
    rfl

private lemma witnessOutPermFin8_mem (p : Fin 6 × Fin 3) :
    witnessOutPermFin8 p ∈ outOfBandFinset 8 (1 : ℝ) ∧ l1BandDist (witnessOutPermFin8 p) = 4 := by
  have h1 : ∀ q : Fin 6 × Fin 3,
      (∃ i : Fin 8, 1 < Int.natAbs (((witnessOutPermFin8 q i : Fin 8) : ℤ) - (i : ℤ))) ∧
        l1BandDist (witnessOutPermFin8 q) = 4 := by decide
  obtain ⟨⟨i, hi⟩, hd⟩ := h1 p
  refine ⟨mem_outOfBandFinset.mpr ⟨i, ?_⟩, hd⟩
  have hcast : ((1 : ℤ) : ℝ) < ((Int.natAbs ((witnessOutPermFin8 p i : ℤ) - (i : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast hi
  rw [coordAbsDiff_def]
  rcases le_total i.val (witnessOutPermFin8 p i).val with h | h
  · have hnat : Int.natAbs ((witnessOutPermFin8 p i : ℤ) - (i : ℤ)) =
        (witnessOutPermFin8 p i).val - i.val := by omega
    rw [hnat] at hcast
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    push_cast [Nat.cast_sub h] at hcast ⊢
    exact hcast
  · have hnat : Int.natAbs ((witnessOutPermFin8 p i : ℤ) - (i : ℤ)) =
        i.val - (witnessOutPermFin8 p i).val := by omega
    rw [hnat] at hcast
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    push_cast [Nat.cast_sub h] at hcast ⊢
    exact hcast

/-- Counterexample showing that the unshifted logarithmic bandwidth
$k_{\mathrm{raw}} = \log(n / \varepsilon) / \log\bigl(\frac{1 + e^{-2\beta}}{2
e^{-2\beta}}\bigr)$ fails at $n = 8, \alpha = 1, \beta = 2, \varepsilon = 13/1250$: it
satisfies $1 < k_{\mathrm{raw}} < 2$, yet for integer bandwidth $k = \lfloor k_{\mathrm{raw}}
\rfloor = 1$, $\mathrm{tvDist}(\mathbb{P}_{1, 2}, \mathbb{P}_{1, 2}^{(1)}) > \varepsilon$. -/
theorem counterexample_lemma33_unshifted_bandwidth :
    let n : ℕ := 8
    let β : ℝ := 2
    let ε : ℝ := 13 / 1250
    let k_raw : ℝ :=
      Real.log ((n : ℝ) / ε) / Real.log ((1 + Real.exp (-2 * β)) / (2 * Real.exp (-2 * β)))
    1 < k_raw ∧ k_raw < 2 ∧
      ε < MeasureTheory.tvDist (mallowsMeasure n 1 β 1)
        (truncatedMallowsMeasure n (Nat.floor k_raw : ℝ) 1 β (Nat.cast_nonneg _)) := by
  classical
  dsimp only
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he4_eq : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he4_lo : (2.7182818283 : ℝ) ^ 4 < Real.exp 4 := by
    rw [he4_eq]; exact pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
  have he4_hi : Real.exp 4 < (2.7182818286 : ℝ) ^ 4 := by
    rw [he4_eq]; exact pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
  have hr_eq : (1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ))) =
      (Real.exp 4 + 1) / 2 := by
    have h4 : Real.exp (-2 * (2 : ℝ)) = (Real.exp 4)⁻¹ := by rw [← Real.exp_neg]; norm_num
    rw [h4]
    field_simp [(Real.exp_pos 4).ne']
  have hdenom_pos :
      0 < Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ)))) := by
    rw [hr_eq]
    exact Real.log_pos (by linarith)
  have hk_gt_one : 1 < Real.log ((8 : ℝ) / (13 / 1250)) /
      Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ)))) := by
    rw [one_lt_div hdenom_pos, hr_eq]
    refine Real.log_lt_log (by positivity) ?_
    norm_num at he4_hi ⊢
    linarith
  have hk_lt_two : Real.log ((8 : ℝ) / (13 / 1250)) /
      Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ)))) < 2 := by
    rw [div_lt_iff₀ hdenom_pos, hr_eq, mul_comm (2 : ℝ),
      show Real.log ((Real.exp 4 + 1) / 2) * 2 = ((2 : ℕ) : ℝ) * Real.log ((Real.exp 4 + 1) / 2)
        by norm_num; ring,
      ← Real.log_pow]
    refine Real.log_lt_log (by norm_num) ?_
    norm_num at he4_lo ⊢
    nlinarith [sq_nonneg (Real.exp 4 - 54)]
  have hfloor : Nat.floor (Real.log (((8 : ℕ) : ℝ) / (13 / 1250)) /
      Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ))))) = 1 := by
    rw [Nat.floor_eq_iff (by norm_num at hk_gt_one ⊢; linarith)]
    norm_num at hk_gt_one hk_lt_two ⊢
    exact ⟨hk_gt_one.le, hk_lt_two⟩
  refine ⟨hk_gt_one, hk_lt_two, ?_⟩
  have hfloor_val : (Nat.floor (Real.log (((8 : ℕ) : ℝ) / (13 / 1250)) /
      Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ))))) : ℝ) = 1 := by
    exact_mod_cast hfloor
  have hmeas_eq : truncatedMallowsMeasure 8
      (Nat.floor (Real.log (((8 : ℕ) : ℝ) / (13 / 1250)) /
        Real.log ((1 + Real.exp (-2 * (2 : ℝ))) / (2 * Real.exp (-2 * (2 : ℝ))))) : ℝ)
      1 2 (Nat.cast_nonneg _) =
      truncatedMallowsMeasure 8 (1 : ℝ) 1 2 zero_le_one := by
    congr 1
  rw [hmeas_eq, tvDist_mallowsMeasure_truncatedMallowsMeasure,
    mallowsMeasure_real_outOfBandSet, setMallowsWeight_def]
  have hZ_split : mallowsPartition 8 1 2 1 =
      (truncatedMallowsMatrix 8 (1 : ℝ) 1 2).permanent +
        ∑ π ∈ outOfBandFinset 8 (1 : ℝ), mallowsWeight 1 2 π 1 := by
    rw [← permanent_mallowsMatrix]
    have hsub := permanent_mallowsMatrix_sub_truncated 8 (1 : ℝ) 1 2
    linarith
  have hOut18_sub : Finset.univ.image witnessOutPermFin8 ⊆ outOfBandFinset 8 (1 : ℝ) := by
    intro π hπ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hπ
    exact (witnessOutPermFin8_mem p).1
  have hOut18_card : (Finset.univ.image witnessOutPermFin8).card = 18 := by
    rw [Finset.card_image_of_injective _ witnessOutPermFin8_injective, Finset.card_univ]
    simp [Fintype.card_prod]
  have hW_out_ge : 18 * Real.exp (-8) ≤ ∑ π ∈ outOfBandFinset 8 (1 : ℝ), mallowsWeight 1 2 π 1 := by
    have hsum_ge : ∑ π ∈ Finset.univ.image witnessOutPermFin8, mallowsWeight 1 2 π 1 ≤
        ∑ π ∈ outOfBandFinset 8 (1 : ℝ), mallowsWeight 1 2 π 1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hOut18_sub fun π _ _ ↦ mallowsWeight_nonneg 1 2 π 1
    have hOut18_eq : ∑ π ∈ Finset.univ.image witnessOutPermFin8, mallowsWeight 1 2 π 1 =
        ((Finset.univ.image witnessOutPermFin8).card : ℝ) * Real.exp (-8) := by
      have hcongr : ∀ π ∈ Finset.univ.image witnessOutPermFin8,
          mallowsWeight 1 2 π 1 = Real.exp (-8) := by
        intro π hπ
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hπ
        rw [bandOne_perm_weight 4 (witnessOutPermFin8_mem p).2]
        norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hOut18_eq, hOut18_card] at hsum_ge
    simpa using hsum_ge
  have hW_in_eq : (truncatedMallowsMatrix 8 (1 : ℝ) 1 2).permanent =
      1 + 7 * Real.exp (-4) + 15 * Real.exp (-8) + 10 * Real.exp (-12) + Real.exp (-16) := by
    rw [permanent_truncated_fin8_one 2]
    norm_num
  have hW_in_pos : 0 < (truncatedMallowsMatrix 8 (1 : ℝ) 1 2).permanent :=
    permanent_truncatedMallowsMatrix_pos 8 zero_le_one 1 2
  have hZ_pos : 0 < mallowsPartition 8 1 2 1 := mallowsPartition_pos 8 1 2 1
  set W_in := (truncatedMallowsMatrix 8 (1 : ℝ) 1 2).permanent
  set W_out := ∑ π ∈ outOfBandFinset 8 (1 : ℝ), mallowsWeight 1 2 π 1
  have hfrac_ge : 2 * (18 * Real.exp (-8)) / (W_in + 18 * Real.exp (-8)) ≤
      2 * (W_out / mallowsPartition 8 1 2 1) := by
    have h18_pos : (0 : ℝ) ≤ 18 * Real.exp (-8) := by positivity
    have hdiv_ge : 18 * Real.exp (-8) / (W_in + 18 * Real.exp (-8)) ≤
        W_out / (W_in + W_out) := by
      have hd1 : 0 < W_in + 18 * Real.exp (-8) := add_pos_of_pos_of_nonneg hW_in_pos h18_pos
      have hd2 : 0 < W_in + W_out := by rw [← hZ_split]; exact hZ_pos
      rw [div_le_div_iff₀ hd1 hd2]
      have hmul : 18 * Real.exp (-8) * W_in ≤ W_out * W_in :=
        mul_le_mul_of_nonneg_right hW_out_ge hW_in_pos.le
      linarith
    rw [hZ_split]
    calc
      2 * (18 * Real.exp (-8)) / (W_in + 18 * Real.exp (-8))
        = 2 * (18 * Real.exp (-8) / (W_in + 18 * Real.exp (-8))) := mul_div_assoc _ _ _
      _ ≤ 2 * (W_out / (W_in + W_out)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (show (0 : ℝ) ≤ 2 by norm_num)
  refine lt_of_lt_of_le ?_ hfrac_ge
  rw [hW_in_eq]
  set e4 := Real.exp 4 with he4_def
  have he4_pos : 0 < e4 := Real.exp_pos 4
  have he4_gt54 : (54 : ℝ) < e4 := by norm_num at he4_lo; linarith
  have he4_lt55 : e4 < (54.6 : ℝ) := by norm_num at he4_hi; linarith
  have he_n4 : Real.exp (-4) = e4⁻¹ := by rw [he4_def, ← Real.exp_neg]
  have he_n8 : Real.exp (-8) = (e4 ^ 2)⁻¹ := by
    rw [he4_def, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have he_n12 : Real.exp (-12) = (e4 ^ 3)⁻¹ := by
    rw [he4_def, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have he_n16 : Real.exp (-16) = (e4 ^ 4)⁻¹ := by
    rw [he4_def, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  have he_n4_lt : Real.exp (-4) < 1 / 54 := by
    rw [he_n4, one_div, inv_lt_inv₀ he4_pos (by norm_num)]
    exact he4_gt54
  have he_n8_lt : Real.exp (-8) < 1 / 54 ^ 2 := by
    rw [he_n8, one_div, inv_lt_inv₀ (pow_pos he4_pos 2) (by norm_num)]
    exact pow_lt_pow_left₀ (n := 2) he4_gt54 (by norm_num) (by norm_num)
  have he_n8_gt : (1 : ℝ) / 54.6 ^ 2 < Real.exp (-8) := by
    rw [he_n8, one_div, inv_lt_inv₀ (by norm_num) (pow_pos he4_pos 2)]
    exact pow_lt_pow_left₀ (n := 2) he4_lt55 he4_pos.le (by norm_num)
  have he_n12_lt : Real.exp (-12) < 1 / 54 ^ 3 := by
    rw [he_n12, one_div, inv_lt_inv₀ (pow_pos he4_pos 3) (by norm_num)]
    exact pow_lt_pow_left₀ (n := 3) he4_gt54 (by norm_num) (by norm_num)
  have he_n16_lt : Real.exp (-16) < 1 / 54 ^ 4 := by
    rw [he_n16, one_div, inv_lt_inv₀ (pow_pos he4_pos 4) (by norm_num)]
    exact pow_lt_pow_left₀ (n := 4) he4_gt54 (by norm_num) (by norm_num)
  have hden_pos : 0 < 1 + 7 * Real.exp (-4) + 15 * Real.exp (-8) + 10 * Real.exp (-12) +
      Real.exp (-16) + 18 * Real.exp (-8) := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hden_lt : 1 + 7 * Real.exp (-4) + 15 * Real.exp (-8) + 10 * Real.exp (-12) +
      Real.exp (-16) + 18 * Real.exp (-8) < 1 + 7 * (1 / 54) + 33 * (1 / 54 ^ 2) +
      10 * (1 / 54 ^ 3) + 1 / 54 ^ 4 := by
    linarith
  have hnum_gt : (13 / 1250 : ℝ) * (1 + 7 * (1 / 54) + 33 * (1 / 54 ^ 2) +
      10 * (1 / 54 ^ 3) + 1 / 54 ^ 4) < 2 * (18 * (1 / 54.6 ^ 2)) := by
    norm_num
  have h1 : (13 / 1250 : ℝ) * (1 + 7 * Real.exp (-4) + 15 * Real.exp (-8) + 10 * Real.exp (-12) +
      Real.exp (-16) + 18 * Real.exp (-8)) <
      (13 / 1250 : ℝ) * (1 + 7 * (1 / 54) + 33 * (1 / 54 ^ 2) + 10 * (1 / 54 ^ 3) +
        1 / 54 ^ 4) := by
    linarith
  have h2 : 2 * (18 * (1 / 54.6 ^ 2)) < 2 * (18 * Real.exp (-8)) := by
    linarith
  linarith

end Papers.arxiv_2507_08108

end
