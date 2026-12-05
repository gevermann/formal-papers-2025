module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSFT

import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Complexity Gap, Pin-Sequence Space, and Greedy Pin Lift for One-Sided Subshifts

This module develops the complexity gap `oneSidedKappa` (Remark 5.4), the pin-sequence subshift
`PinSpace`, and the Krylov--Bogoliubov shift-invariant pin lift underlying Section 5.2 of
Chazottes--Kucherenko--Quas (`arXiv:2504.20881`).

## Source correspondence

* Section 5.2, Remark 5.4 and the pin-sequence construction in the proof of Theorem 5.3
  (`thm:super-pins`) of `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Complexity Gap `oneSidedKappa` and Remark 5.4 -/

section ComplexityGap

variable {A : Type*}

/-- Complexity gap `κ_i = log |L_{2^i}(X0p)| / 2^i - h_top(X0p)` (Theorem 5.3). -/
def oneSidedKappa [TopologicalSpace A] (X0p : Subshift A ℕ) (i : ℕ) : ℝ :=
  Real.log (oneSidedLanguageCard X0p (2 ^ i)) / (2 ^ i : ℝ) - oneSidedTopEntropy X0p

lemma oneSidedKappa_def [TopologicalSpace A] (X0p : Subshift A ℕ) (i : ℕ) :
    oneSidedKappa X0p i =
      Real.log (oneSidedLanguageCard X0p (2 ^ i)) / (2 ^ i : ℝ) - oneSidedTopEntropy X0p := by
  rfl

lemma oneSidedLanguageCard_add_le [Finite A] [TopologicalSpace A] (X0p : Subshift A ℕ)
    (m n : ℕ) :
    oneSidedLanguageCard X0p (m + n) ≤
      oneSidedLanguageCard X0p m * oneSidedLanguageCard X0p n := by
  classical
  let f : (Fin (m + n) → A) → (Fin m → A) × (Fin n → A) := fun w ↦
    (fun i ↦ w ⟨i.1, by omega⟩, fun j ↦ w ⟨m + j.1, by omega⟩)
  have hinj : Function.Injective f := fun w₁ w₂ heq ↦ funext fun ⟨k, hk⟩ ↦ by
    by_cases hlt : k < m
    · exact congrFun (congrArg Prod.fst heq) ⟨k, hlt⟩
    · have hj : k - m < n := by omega
      simpa [f, Nat.add_sub_of_le (not_lt.mp hlt)] using
        congrFun (congrArg Prod.snd heq) ⟨k - m, hj⟩
  have hsub : f '' oneSidedWords X0p.carrier (m + n) ⊆
      oneSidedWords X0p.carrier m ×ˢ oneSidedWords X0p.carrier n := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
    refine ⟨mem_oneSidedWords.mpr ⟨x, hx, fun i ↦ hxw ⟨i.1, by omega⟩⟩,
      mem_oneSidedWords.mpr ⟨shift m x, X0p.mapsTo m hx, fun j ↦ ?_⟩⟩
    simpa [shift_apply] using hxw ⟨m + j.1, by omega⟩
  rw [oneSidedLanguageCard_def, oneSidedLanguageCard_def, oneSidedLanguageCard_def]
  calc Nat.card (oneSidedWords X0p.carrier (m + n))
      = Nat.card (f '' oneSidedWords X0p.carrier (m + n)) :=
        (Nat.card_image_of_injective hinj _).symm
    _ ≤ Nat.card (oneSidedWords X0p.carrier m ×ˢ oneSidedWords X0p.carrier n) :=
        Nat.card_mono (Set.toFinite _) hsub
    _ = Nat.card (oneSidedWords X0p.carrier m) * Nat.card (oneSidedWords X0p.carrier n) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (Equiv.Set.prod _ _)

lemma oneSidedLanguageCard_le_card_pow [Fintype A] [TopologicalSpace A]
    (X0p : Subshift A ℕ) (n : ℕ) :
    oneSidedLanguageCard X0p n ≤ Fintype.card A ^ n := by
  rw [oneSidedLanguageCard_def]
  calc Nat.card (oneSidedWords X0p.carrier n)
      ≤ Nat.card (Set.univ : Set (Fin n → A)) :=
        Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
    _ = Fintype.card A ^ n := by simp

lemma oneSidedKappa_nonneg [Finite A] [TopologicalSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) (i : ℕ) : 0 ≤ oneSidedKappa X0p i := by
  rw [oneSidedKappa_def, sub_nonneg]
  have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simpa using oneSidedTopEntropy_le_div hX₀ hpow

lemma oneSidedKappa_antitone [Finite A] [TopologicalSpace A] {X0p : Subshift A ℕ}
    (hX₀ : X0p.carrier.Nonempty) : Antitone (oneSidedKappa X0p) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [oneSidedKappa_def, oneSidedKappa_def, sub_le_sub_iff_right]
  have hcard : oneSidedLanguageCard X0p (2 ^ (i + 1)) ≤
      oneSidedLanguageCard X0p (2 ^ i) * oneSidedLanguageCard X0p (2 ^ i) := by
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring]
    exact oneSidedLanguageCard_add_le X0p (2 ^ i) (2 ^ i)
  have hpos1 : (0 : ℝ) < oneSidedLanguageCard X0p (2 ^ (i + 1)) :=
    Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ _)
  have hpos2 : (0 : ℝ) < oneSidedLanguageCard X0p (2 ^ i) :=
    Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ _)
  have hlog : Real.log (oneSidedLanguageCard X0p (2 ^ (i + 1))) ≤
      2 * Real.log (oneSidedLanguageCard X0p (2 ^ i)) := by
    calc Real.log (oneSidedLanguageCard X0p (2 ^ (i + 1)))
        ≤ Real.log ((oneSidedLanguageCard X0p (2 ^ i) : ℝ) *
            (oneSidedLanguageCard X0p (2 ^ i) : ℝ)) :=
          Real.log_le_log hpos1 (by exact_mod_cast hcard)
      _ = 2 * Real.log (oneSidedLanguageCard X0p (2 ^ i)) := by
          rw [Real.log_mul hpos2.ne' hpos2.ne']; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  calc Real.log (oneSidedLanguageCard X0p (2 ^ (i + 1))) / (2 : ℝ) ^ (i + 1)
      = Real.log (oneSidedLanguageCard X0p (2 ^ (i + 1))) / (2 * (2 : ℝ) ^ i) := by
        congr 1; rw [pow_succ']
    _ ≤ (2 * Real.log (oneSidedLanguageCard X0p (2 ^ i))) / (2 * (2 : ℝ) ^ i) :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = Real.log (oneSidedLanguageCard X0p (2 ^ i)) / (2 : ℝ) ^ i := by
        rw [mul_div_mul_left _ _ (by norm_num)]

lemma oneSidedKappa_le_log_card [Fintype A] [TopologicalSpace A]
    [DiscreteTopology A] {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) (i : ℕ) :
    oneSidedKappa X0p i ≤ Real.log (Fintype.card A) := by
  rw [oneSidedKappa_def]
  have htop_nn : 0 ≤ oneSidedTopEntropy X0p := by
    rw [← zdTopEntropy_twoSidedOfOneSidedSubshift hX₀]
    exact zdTopEntropy_nonneg (twoSidedOfOneSidedSubshift_nonempty hX₀)
  have hlog_le : Real.log (oneSidedLanguageCard X0p (2 ^ i)) ≤
      (2 ^ i : ℝ) * Real.log (Fintype.card A) := by
    have h1 : (oneSidedLanguageCard X0p (2 ^ i) : ℝ) ≤ (Fintype.card A : ℝ) ^ (2 ^ i) := by
      exact_mod_cast oneSidedLanguageCard_le_card_pow X0p (2 ^ i)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ _)) h1
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hdiv : Real.log (oneSidedLanguageCard X0p (2 ^ i)) / (2 : ℝ) ^ i ≤
      Real.log (Fintype.card A) := by
    rw [div_le_iff₀ h2pos]
    simpa [mul_comm] using hlog_le
  linarith

lemma tendsto_log_oneSidedLanguageCard_div [Finite A] [TopologicalSpace A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    Tendsto (fun n : ℕ ↦ Real.log (oneSidedLanguageCard X0p n) / (n : ℝ))
      atTop (𝓝 (oneSidedTopEntropy X0p)) := by
  let u : ℕ → ℝ := fun n ↦ Real.log (oneSidedLanguageCard X0p n)
  have hu_sub : Subadditive u := fun m n ↦ by
    dsimp [u]
    have hpos_m : (0 : ℝ) < oneSidedLanguageCard X0p m :=
      Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ m)
    have hpos_n : (0 : ℝ) < oneSidedLanguageCard X0p n :=
      Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ n)
    have hpos_mn : (0 : ℝ) < oneSidedLanguageCard X0p (m + n) :=
      Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ (m + n))
    calc Real.log (oneSidedLanguageCard X0p (m + n))
        ≤ Real.log ((oneSidedLanguageCard X0p m : ℝ) * (oneSidedLanguageCard X0p n : ℝ)) :=
          Real.log_le_log hpos_mn (by exact_mod_cast oneSidedLanguageCard_add_le X0p m n)
      _ = Real.log (oneSidedLanguageCard X0p m) + Real.log (oneSidedLanguageCard X0p n) :=
          Real.log_mul hpos_m.ne' hpos_n.ne'
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_oneSidedLanguageCard hX₀ n))
      (Nat.cast_nonneg n)⟩
  have hlim_eq : hu_sub.lim = oneSidedTopEntropy X0p := by
    refine le_antisymm ?_ ?_
    · rw [oneSidedTopEntropy_def]
      refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨n, hn, rfl⟩
      have hn' : 1 ≤ n := Set.mem_Ici.mp hn
      exact hu_sub.lim_le_div hbdd (by omega)
    · exact ge_of_tendsto (hu_sub.tendsto_lim hbdd)
        (eventually_atTop.mpr ⟨1, fun n hn ↦ oneSidedTopEntropy_le_div hX₀ hn⟩)
  rw [← hlim_eq]
  exact hu_sub.tendsto_lim hbdd

lemma tendsto_oneSidedKappa_zero [Finite A] [TopologicalSpace A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    Tendsto (oneSidedKappa X0p) atTop (𝓝 0) := by
  have hpow : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun i hi ↦ le_trans hi Nat.lt_two_pow_self.le⟩
  have h1 := ((tendsto_log_oneSidedLanguageCard_div hX₀).comp hpow).sub_const
    (oneSidedTopEntropy X0p)
  have hfun : oneSidedKappa X0p = fun i ↦
      Real.log (oneSidedLanguageCard X0p (2 ^ i)) / (2 ^ i : ℝ) - oneSidedTopEntropy X0p :=
    funext (oneSidedKappa_def X0p)
  rw [hfun]
  simpa [Function.comp_def] using h1

/-- **Remark 5.4**: The lower bound on `a (3 * j)` in Theorem 5.3 converges to `0` as `j → ∞`. -/
theorem rem_super_pins_tendsto_zero [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A]
    {X0p : Subshift A ℕ} (hX₀ : X0p.carrier.Nonempty) :
    Tendsto (fun j : ℕ ↦
      (2 * Real.log (j : ℝ)) / (j : ℝ) +
        (1 / (j : ℝ)) * (∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i) +
        1 / (j : ℝ)) atTop (𝓝 0) := by
  have := Fintype.ofFinite A
  have hlog_div : Tendsto (fun j : ℕ ↦ (2 * Real.log (j : ℝ)) / (j : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul 2
    simpa [Function.comp_def, mul_div_assoc] using h2
  have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_tendsto : Tendsto (fun j : ℕ ↦
      (1 / (j : ℝ)) * (∑ i ∈ Finset.range (Nat.log 2 j + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i))
      atTop (𝓝 0) := by
    let g : ℕ → ℝ := fun j ↦
      (2 * Real.log (Fintype.card A)) / Real.sqrt (j : ℝ) +
        4 * oneSidedKappa X0p (Nat.log 2 (Nat.sqrt j))
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun j : ℕ ↦ Real.sqrt (j : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun j : ℕ ↦ (2 * Real.log (Fintype.card A)) / Real.sqrt (j : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt_top
      have hnatsqrt_top : Tendsto (fun j : ℕ ↦ Nat.sqrt j) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b * b, fun j hj ↦ ?_⟩
        exact Nat.le_sqrt.mpr hj
      have hlog_top : Tendsto (fun j : ℕ ↦ Nat.log 2 (Nat.sqrt j)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnatsqrt_top (2 ^ b)
        refine ⟨N, fun j hj ↦ ?_⟩
        exact Nat.le_log_of_pow_le (by norm_num) (hN j hj)
      have h2 : Tendsto (fun j : ℕ ↦ 4 * oneSidedKappa X0p (Nat.log 2 (Nat.sqrt j)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((tendsto_oneSidedKappa_zero hX₀).comp hlog_top).const_mul 4
      simpa [g] using h1.add h2
    refine squeeze_zero' ?_ ?_ hg_tendsto
    · exact Eventually.of_forall fun j ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (oneSidedKappa_nonneg hX₀ i))
    · filter_upwards [eventually_ge_atTop 4] with j hj
      set k : ℕ := Nat.log 2 (Nat.sqrt j)
      set m : ℕ := Nat.log 2 j
      have hsqrt_le : Nat.sqrt j ≤ j := Nat.sqrt_le_self j
      have hk_le_m : k ≤ m := Nat.log_mono_right hsqrt_le
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have h2k_le : (2 ^ k : ℝ) ≤ Real.sqrt (j : ℝ) := by
        have h1 : 2 ^ k ≤ Nat.sqrt j :=
          Nat.pow_log_le_self 2 (Nat.sqrt_pos.mpr (by omega)).ne'
        have h2 : (Nat.sqrt j : ℝ) ≤ Real.sqrt (j : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le j
        exact (by exact_mod_cast h1 : (2 ^ k : ℝ) ≤ (Nat.sqrt j : ℝ)).trans h2
      have h2m_le : (2 ^ m : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hsplit : ∑ i ∈ Finset.range (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i =
          (∑ i ∈ Finset.range k, (2 ^ i : ℝ) * oneSidedKappa X0p i) +
          (∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ m + 1)]
      have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = (2 : ℝ) ^ n - 1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have hpart1 : ∑ i ∈ Finset.range k, (2 ^ i : ℝ) * oneSidedKappa X0p i ≤
          Real.sqrt (j : ℝ) * Real.log (Fintype.card A) := by
        have h1 : ∑ i ∈ Finset.range k, (2 ^ i : ℝ) * oneSidedKappa X0p i ≤
            ∑ i ∈ Finset.range k, (2 ^ i : ℝ) * Real.log (Fintype.card A) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (oneSidedKappa_le_log_card hX₀ i) (by positivity)
        rw [← Finset.sum_mul, hgeom] at h1
        have hlogA : 0 ≤ Real.log (Fintype.card A) :=
          Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
        nlinarith
      have hpart2 : ∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i ≤
          2 * (j : ℝ) * oneSidedKappa X0p k := by
        have h1 : ∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i ≤
            ∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p k :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (oneSidedKappa_antitone hX₀ (Finset.mem_Ico.mp hi).1) (by positivity)
        rw [← Finset.sum_mul] at h1
        have hsum_le : ∑ i ∈ Finset.Ico k (m + 1), (2 : ℝ) ^ i ≤ 2 * (j : ℝ) := by
          have hsub : ∑ i ∈ Finset.Ico k (m + 1), (2 : ℝ) ^ i ≤
              ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
              (fun _ _ _ ↦ by positivity)
          rw [hgeom, pow_succ] at hsub
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hsum_le (oneSidedKappa_nonneg hX₀ k))
      have htotal : (1 / (j : ℝ)) *
          (∑ i ∈ Finset.range (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i) ≤
          Real.sqrt (j : ℝ) * Real.log (Fintype.card A) / (j : ℝ) + 2 * oneSidedKappa X0p k := by
        rw [hsplit, mul_add]
        have h1 : (1 / (j : ℝ)) * (∑ i ∈ Finset.range k, (2 ^ i : ℝ) * oneSidedKappa X0p i) ≤
            Real.sqrt (j : ℝ) * Real.log (Fintype.card A) / (j : ℝ) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hpart1 hj_pos.le
        have h2 : (1 / (j : ℝ)) * (∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i) ≤
            2 * oneSidedKappa X0p k := by
          calc (1 / (j : ℝ)) * (∑ i ∈ Finset.Ico k (m + 1), (2 ^ i : ℝ) * oneSidedKappa X0p i)
              ≤ (1 / (j : ℝ)) * (2 * (j : ℝ) * oneSidedKappa X0p k) :=
                mul_le_mul_of_nonneg_left hpart2 (by positivity)
            _ = 2 * oneSidedKappa X0p k := by field_simp [hj_pos.ne']
        linarith
      have hsqrt_div : Real.sqrt (j : ℝ) * Real.log (Fintype.card A) / (j : ℝ) =
          Real.log (Fintype.card A) / Real.sqrt (j : ℝ) := by
        have hsq : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hj_pos.le
        have hsp : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
        calc Real.sqrt (j : ℝ) * Real.log (Fintype.card A) / (j : ℝ)
            = Real.sqrt (j : ℝ) * Real.log (Fintype.card A) /
                (Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ)) := by rw [hsq]
          _ = Real.log (Fintype.card A) / Real.sqrt (j : ℝ) := by
                rw [mul_div_mul_left _ _ hsp.ne']
      have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
      have hkap_nn : 0 ≤ oneSidedKappa X0p k := oneSidedKappa_nonneg hX₀ k
      have hsp_nn : 0 ≤ Real.sqrt (j : ℝ) := Real.sqrt_nonneg _
      have hdiv_le : Real.log (Fintype.card A) / Real.sqrt (j : ℝ) ≤
          2 * Real.log (Fintype.card A) / Real.sqrt (j : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hsp_nn
      dsimp only [g]
      linarith
  simpa using (hlog_div.add hsum_tendsto).add hinv

end ComplexityGap

/-! ### 2. Pin-Sequence Subshift and Krylov--Bogoliubov Shift-Invariant Pin Lift -/

section PinSpaceConstruction

variable {A : Type*}

/-- The pin-sequence subshift `PinSpace X0p ⊆ (A × Bool)^(Fin 1 → ℤ)` (Section 5.2):
(P1) whenever `z_k = false` for all `i < k ≤ j`, the word `x_i ... x_j` of length `j - i + 1` is
admissible in `X0p`;
(P2) whenever `z_i = true`, `z_j = true` (`i < j`), and `z_k = false` for `i < k < j`, the gap
`j - i` is a power of `2` and the word `x_i ... x_{2j - i - 1}` of length `2(j - i)` is NOT
admissible in `X0p`. -/
def PinSpace [TopologicalSpace A] (X0p : Subshift A ℕ) : Set ((Fin 1 → ℤ) → A × Bool) :=
  {p |
    (∀ i j : ℤ, i < j → (∀ k : ℤ, i < k → k ≤ j → (p (intToInt1 k)).2 = false) →
      (fun r : Fin (j - i + 1).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∈
        oneSidedWords X0p.carrier (j - i + 1).toNat) ∧
    (∀ i j : ℤ, i < j → (p (intToInt1 i)).2 = true → (p (intToInt1 j)).2 = true →
      (∀ k : ℤ, i < k → k < j → (p (intToInt1 k)).2 = false) →
      (∃ r : ℕ, j - i = (2 ^ r : ℤ)) ∧
      (fun r : Fin (2 * (j - i)).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∉
        oneSidedWords X0p.carrier (2 * (j - i)).toNat)}

lemma mem_pinSpace_iff [TopologicalSpace A] {X0p : Subshift A ℕ}
    {p : (Fin 1 → ℤ) → A × Bool} :
    p ∈ PinSpace X0p ↔
      (∀ i j : ℤ, i < j → (∀ k : ℤ, i < k → k ≤ j → (p (intToInt1 k)).2 = false) →
        (fun r : Fin (j - i + 1).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∈
          oneSidedWords X0p.carrier (j - i + 1).toNat) ∧
      (∀ i j : ℤ, i < j → (p (intToInt1 i)).2 = true → (p (intToInt1 j)).2 = true →
        (∀ k : ℤ, i < k → k < j → (p (intToInt1 k)).2 = false) →
        (∃ r : ℕ, j - i = (2 ^ r : ℤ)) ∧
        (fun r : Fin (2 * (j - i)).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∉
          oneSidedWords X0p.carrier (2 * (j - i)).toNat) := by
  exact Iff.rfl

/-- Finite-window approximation `PinWindow X0p M` enforcing (P1) and (P2) for `i, j ∈ [-M, M]`
(with the length-`2(j - i)` block inside `[-3M, 3M]`). -/
def PinWindow [TopologicalSpace A] (X0p : Subshift A ℕ) (M : ℕ) :
    Set ((Fin 1 → ℤ) → A × Bool) :=
  {p |
    (∀ i j : ℤ, -(M : ℤ) ≤ i → i < j → j ≤ (M : ℤ) →
      (∀ k : ℤ, i < k → k ≤ j → (p (intToInt1 k)).2 = false) →
      (fun r : Fin (j - i + 1).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∈
        oneSidedWords X0p.carrier (j - i + 1).toNat) ∧
    (∀ i j : ℤ, -(M : ℤ) ≤ i → i < j → j ≤ (M : ℤ) →
      (p (intToInt1 i)).2 = true → (p (intToInt1 j)).2 = true →
      (∀ k : ℤ, i < k → k < j → (p (intToInt1 k)).2 = false) →
      (∃ r : ℕ, j - i = (2 ^ r : ℤ)) ∧
      (fun r : Fin (2 * (j - i)).toNat ↦ (p (intToInt1 (i + (r.1 : ℤ)))).1) ∉
        oneSidedWords X0p.carrier (2 * (j - i)).toNat)}

lemma pinSpace_eq_iInter_pinWindow [TopologicalSpace A] (X0p : Subshift A ℕ) :
    PinSpace X0p = ⋂ M : ℕ, PinWindow X0p M := by
  ext p
  simp only [mem_pinSpace_iff, Set.mem_iInter, PinWindow, Set.mem_ofPred]
  constructor
  · rintro ⟨h1, h2⟩ M
    exact ⟨fun i j _ hij _ hno ↦ h1 i j hij hno,
      fun i j _ hij _ hi hj hno ↦ h2 i j hij hi hj hno⟩
  · intro hall
    refine ⟨fun i j hij hno ↦ ?_, fun i j hij hi hj hno ↦ ?_⟩
    · let M : ℕ := max i.natAbs j.natAbs
      exact (hall M).1 i j (by omega) hij (by omega) hno
    · let M : ℕ := max i.natAbs j.natAbs
      exact (hall M).2 i j (by omega) hij (by omega) hi hj hno

lemma isClopen_pinWindow [TopologicalSpace A] [DiscreteTopology A]
    (X0p : Subshift A ℕ) (M : ℕ) : IsClopen (PinWindow X0p M) := by
  let Λ : Finset (Fin 1 → ℤ) := statBox 1 (3 * M)
  have hdep : ∀ p q : (Fin 1 → ℤ) → A × Bool,
      (∀ v ∈ Λ, p v = q v) → (p ∈ PinWindow X0p M ↔ q ∈ PinWindow X0p M) := by
    intro p q heq
    have hpt : ∀ t : ℤ, -(3 * M : ℤ) ≤ t → t ≤ (3 * M : ℤ) →
        p (intToInt1 t) = q (intToInt1 t) := fun t h1 h2 ↦
      heq (intToInt1 t) (mem_statBox.mpr fun j ↦ by fin_cases j; simp [intToInt1_apply]; omega)
    have hside : ∀ p₁ p₂ : (Fin 1 → ℤ) → A × Bool,
        (∀ t : ℤ, -(3 * M : ℤ) ≤ t → t ≤ (3 * M : ℤ) → p₁ (intToInt1 t) = p₂ (intToInt1 t)) →
        p₁ ∈ PinWindow X0p M → p₂ ∈ PinWindow X0p M := by
      intro p₁ p₂ h12 hp₁
      refine ⟨fun i j hiM hij hjM hno ↦ ?_, fun i j hiM hij hjM hi hj hno ↦ ?_⟩
      · have hno₁ : ∀ k : ℤ, i < k → k ≤ j → (p₁ (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
          rw [h12 k (by omega) (by omega)]; exact hno k hk1 hk2
        have hw := hp₁.1 i j hiM hij hjM hno₁
        rwa [show (fun r : Fin (j - i + 1).toNat ↦ (p₁ (intToInt1 (i + (r.1 : ℤ)))).1) =
            fun r ↦ (p₂ (intToInt1 (i + (r.1 : ℤ)))).1 from funext fun r ↦ by
              rw [h12 (i + (r.1 : ℤ)) (by omega) (by omega)]] at hw
      · have hi₁ : (p₁ (intToInt1 i)).2 = true := by rw [h12 i (by omega) (by omega)]; exact hi
        have hj₁ : (p₁ (intToInt1 j)).2 = true := by rw [h12 j (by omega) (by omega)]; exact hj
        have hno₁ : ∀ k : ℤ, i < k → k < j → (p₁ (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
          rw [h12 k (by omega) (by omega)]; exact hno k hk1 hk2
        have hw := hp₁.2 i j hiM hij hjM hi₁ hj₁ hno₁
        rwa [show (fun r : Fin (2 * (j - i)).toNat ↦ (p₁ (intToInt1 (i + (r.1 : ℤ)))).1) =
            fun r ↦ (p₂ (intToInt1 (i + (r.1 : ℤ)))).1 from funext fun r ↦ by
              rw [h12 (i + (r.1 : ℤ)) (by omega) (by omega)]] at hw
    exact ⟨hside p q hpt, hside q p fun t h1 h2 ↦ (hpt t h1 h2).symm⟩
  let restrictΛ : ((Fin 1 → ℤ) → A × Bool) → (Λ → A × Bool) := fun p v ↦ p v.1
  have hcont : Continuous restrictΛ := continuous_pi fun v ↦ continuous_apply v.1
  let S : Set (Λ → A × Bool) := restrictΛ '' PinWindow X0p M
  have hpre : PinWindow X0p M = restrictΛ ⁻¹' S := by
    ext p; constructor
    · exact fun hp ↦ ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, heq⟩
      exact (hdep q p fun v hv ↦ congrFun heq ⟨v, hv⟩).mp hq
  rw [hpre]
  exact (isClopen_discrete S).preimage hcont

lemma isClosed_pinSpace [TopologicalSpace A] [DiscreteTopology A] (X0p : Subshift A ℕ) :
    IsClosed (PinSpace X0p) := by
  rw [pinSpace_eq_iInter_pinWindow]
  exact isClosed_iInter fun M ↦ (isClopen_pinWindow X0p M).isClosed

lemma measurableSet_pinSpace [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X0p : Subshift A ℕ) :
    MeasurableSet (PinSpace X0p) :=
  (isClosed_pinSpace X0p).measurableSet

lemma intToInt1_zero : intToInt1 0 = 0 := by
  ext i; fin_cases i; simp [intToInt1_apply]

lemma intToInt1_add (k₁ k₂ : ℤ) : intToInt1 k₁ + intToInt1 k₂ = intToInt1 (k₁ + k₂) := by
  ext i; fin_cases i; simp [intToInt1_apply]

lemma natToInt1_eq_intToInt1 (n : ℕ) : natToInt1 n = intToInt1 (n : ℤ) := by
  ext i; fin_cases i; simp [natToInt1_apply, intToInt1_apply]

lemma shift_int1_add {B : Type*} (k₁ k₂ : ℤ) (x : (Fin 1 → ℤ) → B) :
    shift (intToInt1 k₁) (shift (intToInt1 k₂) x) = shift (intToInt1 (k₁ + k₂)) x := by
  ext v
  simp only [shift_apply]
  congr 1; ext i; fin_cases i; simp [intToInt1_apply]; ring

lemma pinSpace_shift_invariant [TopologicalSpace A] (X0p : Subshift A ℕ)
    (v : Fin 1 → ℤ) {p : (Fin 1 → ℤ) → A × Bool} (hp : p ∈ PinSpace X0p) :
    shift v p ∈ PinSpace X0p := by
  rw [← intToInt1_eq_self v]
  set s : ℤ := v 0
  have hshift_pt : ∀ t : ℤ,
      shift (intToInt1 s) p (intToInt1 t) = p (intToInt1 (s + t)) := fun t ↦ by
    simp only [shift_apply, intToInt1_add]
  rw [mem_pinSpace_iff] at hp ⊢
  refine ⟨fun i j hij hno ↦ ?_, fun i j hij hi hj hno ↦ ?_⟩
  · have hno' : ∀ k : ℤ, s + i < k → k ≤ s + j → (p (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
      have := hno (k - s) (by omega) (by omega)
      rwa [hshift_pt, show s + (k - s) = k by omega] at this
    have hw := hp.1 (s + i) (s + j) (by omega) hno'
    have hlen : ((s + j) - (s + i) + 1).toNat = (j - i + 1).toNat := by omega
    refine mem_oneSidedWords.mpr ?_
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hw
    refine ⟨y, hyX, fun r ↦ ?_⟩
    have hr := hyw ⟨r.1, hlen.symm ▸ r.2⟩
    simpa [shift_apply, intToInt1_add, add_assoc] using hr
  · have hi' : (p (intToInt1 (s + i))).2 = true := by rwa [← hshift_pt]
    have hj' : (p (intToInt1 (s + j))).2 = true := by rwa [← hshift_pt]
    have hno' : ∀ k : ℤ, s + i < k → k < s + j → (p (intToInt1 k)).2 = false := fun k hk1 hk2 ↦ by
      have := hno (k - s) (by omega) (by omega)
      rwa [hshift_pt, show s + (k - s) = k by omega] at this
    obtain ⟨⟨r, hr⟩, hnot⟩ := hp.2 (s + i) (s + j) (by omega) hi' hj' hno'
    refine ⟨⟨r, by omega⟩, fun hmem ↦ hnot ?_⟩
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hmem
    have hlen : (2 * ((s + j) - (s + i))).toNat = (2 * (j - i)).toNat := by omega
    refine mem_oneSidedWords.mpr ⟨y, hyX, fun t ↦ ?_⟩
    have ht := hyw ⟨t.1, hlen ▸ t.2⟩
    simpa [shift_apply, intToInt1_add, add_assoc] using ht

/-- First coordinate projection `((Fin 1 → ℤ) → A × Bool) → ((Fin 1 → ℤ) → A)`. -/
def pinFst (p : (Fin 1 → ℤ) → A × Bool) : (Fin 1 → ℤ) → A := fun v ↦ (p v).1

/-- Second coordinate projection `((Fin 1 → ℤ) → A × Bool) → ((Fin 1 → ℤ) → Bool)`. -/
def pinSnd (p : (Fin 1 → ℤ) → A × Bool) : (Fin 1 → ℤ) → Bool := fun v ↦ (p v).2

@[simp] lemma pinFst_apply (p : (Fin 1 → ℤ) → A × Bool) (v : Fin 1 → ℤ) :
    pinFst p v = (p v).1 := by rfl

@[simp] lemma pinSnd_apply (p : (Fin 1 → ℤ) → A × Bool) (v : Fin 1 → ℤ) :
    pinSnd p v = (p v).2 := by rfl

lemma continuous_pinFst [TopologicalSpace A] : Continuous (pinFst (A := A)) :=
  continuous_pi fun v ↦ continuous_fst.comp (continuous_apply v)

lemma measurable_pinFst [MeasurableSpace A] : Measurable (pinFst (A := A)) :=
  Measurable.of_eval fun v ↦ measurable_fst.comp (measurable_pi_apply v)

lemma pinFst_shift (v : Fin 1 → ℤ) (p : (Fin 1 → ℤ) → A × Bool) :
    pinFst (shift v p) = shift v (pinFst p) := by
  ext w; simp [pinFst, shift_apply]

/-- A configuration `x : (Fin 1 → ℤ) → A` is forward-bad if every nonnegative start `n : ℕ` has
some length `2 ^ (r + 1)` word starting at `n` that is inadmissible in `X0p`. -/
private def IsForwardBad [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) : Prop :=
  ∀ n : ℕ, ∃ r : ℕ,
    (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
      oneSidedWords X0p.carrier (2 ^ (r + 1))

lemma poincare_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ (E \ ⋃ m : ℕ, T^[m + 1] ⁻¹' E) = 0 := by
  let N : Set Ω := E \ ⋃ m : ℕ, T^[m + 1] ⁻¹' E
  have hN_meas : MeasurableSet N :=
    hE.diff (MeasurableSet.iUnion fun m ↦ (hT.iterate (m + 1)).measurable hE)
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ T^[n] ⁻¹' N) := by
    intro m n hne
    wlog hlt : m < n generalizing m n
    · exact (this hne.symm (by omega)).symm
    refine Set.disjoint_left.mpr fun x hm hn ↦ ?_
    have h1 : T^[m] x ∈ N := hm
    have h2 : T^[n] x ∈ E := hn.1
    have hstep : T^[n - m] (T^[m] x) = T^[n] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    refine h1.2 (Set.mem_iUnion.mpr ⟨n - m - 1, ?_⟩)
    simpa [show n - m - 1 + 1 = n - m by omega, hstep] using h2
  have htsum : ∑' n : ℕ, μ N ≤ 1 := by
    calc ∑' n : ℕ, μ N = ∑' n : ℕ, μ (T^[n] ⁻¹' N) := by
          congr 1; ext n
          exact ((hT.iterate n).measure_preimage hN_meas.nullMeasurableSet).symm
      _ = μ (⋃ n : ℕ, T^[n] ⁻¹' N) :=
          (measure_iUnion hdisj fun n ↦ (hT.iterate n).measurable hN_meas).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne0
  have hinf : ∑' _ : ℕ, μ N = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne0
  rw [hinf] at htsum
  exact ENNReal.one_ne_top (top_le_iff.mp htsum)

/-- If `μ ∈ zdInvariantProb A 1` gives measure `0` to `twoSidedOfOneSidedSubshift X0p`, then
`μ`-a.e. `x` satisfies `IsForwardBad X0p x`. -/
private lemma ae_isForwardBad [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    {μ : Measure ((Fin 1 → ℤ) → A)} [IsProbabilityMeasure μ]
    (hinv : IsZdShiftInvariant μ)
    (hμX0 : μ (twoSidedOfOneSidedSubshift X0p).carrier = 0) :
    ∀ᵐ x ∂μ, IsForwardBad X0p x := by
  let X₀ := twoSidedOfOneSidedSubshift X0p
  have hmp : ∀ v : Fin 1 → ℤ, MeasurePreserving (shift (A := A) v) μ μ :=
    isZdShiftInvariant_iff.mp hinv
  let E_bad : Set ((Fin 1 → ℤ) → A) := oneSidedProj ⁻¹' X0p.carrierᶜ
  have hE_meas : MeasurableSet E_bad := measurable_oneSidedProj X0p.isClosed.measurableSet.compl
  let T1 : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A) := shift (intToInt1 1)
  have hT1_iter : ∀ m : ℕ, T1^[m] = shift (intToInt1 (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => ext x v; simp [intToInt1_zero, shift_apply]
    | succ m ih =>
      funext x
      rw [Function.iterate_succ_apply', ih]
      change shift (intToInt1 1) (shift (intToInt1 (m : ℤ)) x) = _
      rw [shift_int1_add]; congr 2; omega
  let Nfwd : Set ((Fin 1 → ℤ) → A) := E_bad \ ⋃ m : ℕ, T1^[m + 1] ⁻¹' E_bad
  have hNfwd_null : μ Nfwd = 0 := poincare_null (hmp (intToInt1 1)) hE_meas
  have hNfwd_meas : MeasurableSet Nfwd :=
    hE_meas.diff (MeasurableSet.iUnion fun m ↦ by
      rw [hT1_iter]; exact (measurable_zdShift _) hE_meas)
  let Nall : Set ((Fin 1 → ℤ) → A) :=
    X₀.carrier ∪ ⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nfwd
  have hNall_null : μ Nall = 0 := by
    refine measure_union_null hμX0 (measure_iUnion_null fun k ↦ ?_)
    rw [(hmp (intToInt1 k)).measure_preimage hNfwd_meas.nullMeasurableSet, hNfwd_null]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNall_null] with x hxN
  have hxX0 : x ∉ X₀.carrier := fun h ↦ hxN (Or.inl h)
  have hxfwd : ∀ k : ℤ, shift (intToInt1 k) x ∉ Nfwd := fun k h ↦
    hxN (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, shift (intToInt1 k₀) x ∈ E_bad := by
    by_contra hall; push Not at hall
    exact hxX0 ((mem_twoSidedOfOneSidedSubshift_iff).mpr fun k ↦ by
      have := hall k; simpa [E_bad] using this)
  have hfwd_step : ∀ m : ℕ, ∃ k : ℤ, k₀ + (m : ℤ) ≤ k ∧ shift (intToInt1 k) x ∈ E_bad := by
    intro m; induction m with
    | zero => exact ⟨k₀, by omega, hk₀⟩
    | succ m ih =>
      obtain ⟨k, hk, hkE⟩ := ih
      have hret : shift (intToInt1 k) x ∈ ⋃ r : ℕ, T1^[r + 1] ⁻¹' E_bad :=
        by_contra fun hnot ↦ hxfwd k ⟨hkE, hnot⟩
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hret
      rw [Set.mem_preimage, hT1_iter, shift_int1_add] at hr
      exact ⟨((r + 1 : ℕ) : ℤ) + k, by omega, hr⟩
  intro n
  obtain ⟨k, hk_ge, hkE⟩ := hfwd_step ((n : ℤ) - k₀).toNat
  have hkn : (n : ℤ) ≤ k := by omega
  have hnot_mem : oneSidedProj (shift (intToInt1 k) x) ∉ X0p.carrier := hkE
  obtain ⟨L, hLnot⟩ := exists_prefix_not_mem_oneSidedWords hnot_mem
  let d : ℕ := (k - (n : ℤ)).toNat
  let r : ℕ := d + L + 1
  have hlen_lt : d + (L + 1) ≤ 2 ^ (r + 1) := by
    have h1 : d + L + 1 < 2 ^ (d + L + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + L + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨r, fun hmem ↦ hLnot ?_⟩
  obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hmem
  refine mem_oneSidedWords.mpr ⟨shift d y, X0p.mapsTo d hyX, fun i ↦ ?_⟩
  have hi := hyx ⟨d + i.1, by omega⟩
  simp only [shift_apply, oneSidedProj_apply] at hi ⊢
  rw [hi]
  congr 1; ext j; fin_cases j; simp [natToInt1_apply, intToInt1_apply]; omega

/-- Greedy dyadic exponent at position `n : ℕ` for configuration `x : (Fin 1 → ℤ) → A`:
the least `r : ℕ` such that the length-`2 ^ (r + 1)` word starting at `n` is NOT admissible in `X0p`
(returning `0` if all powers of `2` are admissible). -/
private def greedyExp [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) (n : ℕ) : ℕ :=
  sInf {r : ℕ |
    (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
      oneSidedWords X0p.carrier (2 ^ (r + 1))}

/-- Greedy pin positions `greedyPin X0p x : ℕ → ℕ` starting at `0`. -/
private def greedyPin [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) : ℕ → ℕ
  | 0 => 0
  | m + 1 => greedyPin X0p x m + 2 ^ greedyExp X0p x (greedyPin X0p x m)

private lemma greedyPin_strictMono [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) : StrictMono (greedyPin X0p x) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [greedyPin]
    have hpos : 0 < 2 ^ greedyExp X0p x (greedyPin X0p x m) := Nat.two_pow_pos _
    omega

private lemma le_greedyPin [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) (m : ℕ) : m ≤ greedyPin X0p x m :=
  (greedyPin_strictMono X0p x).id_le m

private lemma measurable_greedyExp [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X0p : Subshift A ℕ) (n : ℕ) :
    Measurable (fun x : (Fin 1 → ℤ) → A ↦ greedyExp X0p x n) := by
  have hbad_meas : ∀ r : ℕ, MeasurableSet
      {x : (Fin 1 → ℤ) → A |
        (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
          oneSidedWords X0p.carrier (2 ^ (r + 1))} := fun r ↦ by
    let proj : ((Fin 1 → ℤ) → A) → (Fin (2 ^ (r + 1)) → A) :=
      fun x t ↦ x (natToInt1 (n + t.1))
    have hproj : Measurable proj := Measurable.of_eval fun t ↦ measurable_pi_apply _
    exact hproj (isOpen_discrete (oneSidedWords X0p.carrier (2 ^ (r + 1)))ᶜ).measurableSet
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · have heq : (fun x ↦ greedyExp X0p x n) ⁻¹' {0} =
        {x | (fun t : Fin 2 ↦ x (natToInt1 (n + t.1))) ∉ oneSidedWords X0p.carrier 2} ∪
        ⋂ r : ℕ, {x | (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
          oneSidedWords X0p.carrier (2 ^ (r + 1))}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred, greedyExp]
      by_cases hne : {r : ℕ | (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
          oneSidedWords X0p.carrier (2 ^ (r + 1))}.Nonempty
      · constructor
        · intro h0
          left
          have hmem := Nat.sInf_mem hne
          rw [h0] at hmem
          simpa using hmem
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa using h0))
          · obtain ⟨r, hr⟩ := hne
            exact absurd hr (hall r)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty]
        refine iff_of_true rfl (Or.inr fun r hr ↦ ?_)
        have : r ∈ (∅ : Set ℕ) := hne ▸ hr
        exact this
    rw [heq]
    exact (hbad_meas 0).union (MeasurableSet.iInter fun r ↦ (hbad_meas r).compl)
  · have heq : (fun x ↦ greedyExp X0p x n) ⁻¹' {k + 1} =
        {x | (fun t : Fin (2 ^ (k + 2)) ↦ x (natToInt1 (n + t.1))) ∉
          oneSidedWords X0p.carrier (2 ^ (k + 2))} ∩
        ⋂ r ∈ Finset.range (k + 1),
          {x | (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
            oneSidedWords X0p.carrier (2 ^ (r + 1))}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred, greedyExp]
      set S : Set ℕ := {r : ℕ | (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
        oneSidedWords X0p.carrier (2 ^ (r + 1))}
      constructor
      · intro h
        have hne : S.Nonempty := by_contra fun hem ↦ by
          rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at h; omega
        have hmem : k + 1 ∈ S := h ▸ Nat.sInf_mem hne
        refine ⟨hmem, fun r hr hrm ↦ ?_⟩
        have : k + 1 ≤ r := h ▸ Nat.sInf_le hrm
        omega
      · rintro ⟨hk, hlt⟩
        refine le_antisymm (Nat.sInf_le hk) ?_
        by_contra hlt'
        push Not at hlt'
        exact hlt (sInf S) hlt' (Nat.sInf_mem (s := S) ⟨k + 1, hk⟩)
    rw [heq]
    exact (hbad_meas (k + 1)).inter
      (Finset.measurableSet_biInter _ fun r _ ↦ (hbad_meas r).compl)

private lemma measurable_greedyPin [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X0p : Subshift A ℕ) (m : ℕ) :
    Measurable (fun x : (Fin 1 → ℤ) → A ↦ greedyPin X0p x m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hstep : Measurable (fun x : (Fin 1 → ℤ) → A ↦
        greedyExp X0p x (greedyPin X0p x m)) := by
      refine measurable_to_countable' fun r ↦ ?_
      have heq : (fun x ↦ greedyExp X0p x (greedyPin X0p x m)) ⁻¹' {r} =
          ⋃ n : ℕ, ((fun x ↦ greedyPin X0p x m) ⁻¹' {n} ∩
            (fun x ↦ greedyExp X0p x n) ⁻¹' {r}) := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨greedyPin X0p x m, rfl, h⟩, fun ⟨n, hn, hr⟩ ↦ hn ▸ hr⟩
      rw [heq]
      exact MeasurableSet.iUnion fun n ↦
        (ih MeasurableSet.of_discrete).inter (measurable_greedyExp X0p n MeasurableSet.of_discrete)
    exact ih.add (measurable_const.pow hstep)

/-- Paired configuration `(x, pinFromZero X0p x)` placing pins at `greedyPin X0p x m` (`m : ℕ`). -/
private def pairGreedyPin [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) : (Fin 1 → ℤ) → A × Bool := by
  classical
  exact fun v ↦
    (x v, decide (0 ≤ v 0 ∧ ∃ m ≤ (v 0).toNat, greedyPin X0p x m = (v 0).toNat))

private lemma measurable_pairGreedyPin [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (X0p : Subshift A ℕ) :
    Measurable (pairGreedyPin X0p) := by
  classical
  refine Measurable.of_eval fun v ↦ ?_
  refine (measurable_pi_apply v).prodMk ?_
  by_cases hv : 0 ≤ v 0
  · let n : ℕ := (v 0).toNat
    have hset : {x : (Fin 1 → ℤ) → A | ∃ m ≤ n, greedyPin X0p x m = n} =
        ⋃ m ∈ Finset.range (n + 1), (fun x ↦ greedyPin X0p x m) ⁻¹' {n} := by
      ext x; simp
    have hmeas : MeasurableSet {x : (Fin 1 → ℤ) → A | ∃ m ≤ n, greedyPin X0p x m = n} := by
      rw [hset]
      exact Finset.measurableSet_biUnion _ fun m _ ↦
        (measurable_greedyPin X0p m) MeasurableSet.of_discrete
    refine measurable_to_countable' fun b ↦ ?_
    cases b with
    | true =>
      have heq : (fun x : (Fin 1 → ℤ) → A ↦
          decide (0 ≤ v 0 ∧ ∃ m ≤ (v 0).toNat, greedyPin X0p x m = (v 0).toNat)) ⁻¹' {true} =
          {x | ∃ m ≤ n, greedyPin X0p x m = n} := by
        ext x; simp [hv, n]
      rw [heq]; exact hmeas
    | false =>
      have heq : (fun x : (Fin 1 → ℤ) → A ↦
          decide (0 ≤ v 0 ∧ ∃ m ≤ (v 0).toNat, greedyPin X0p x m = (v 0).toNat)) ⁻¹' {false} =
          {x | ∃ m ≤ n, greedyPin X0p x m = n}ᶜ := by
        ext x; simp [hv, n]
      rw [heq]; exact hmeas.compl
  · have hconst : (fun x : (Fin 1 → ℤ) → A ↦
        decide (0 ≤ v 0 ∧ ∃ m ≤ (v 0).toNat, greedyPin X0p x m = (v 0).toNat)) = fun _ ↦ false := by
      ext x; simp [hv]
    rw [hconst]; exact measurable_const

private lemma pairGreedyPin_snd_true_iff [TopologicalSpace A] (X0p : Subshift A ℕ)
    (x : (Fin 1 → ℤ) → A) (t : ℤ) :
    (pairGreedyPin X0p x (intToInt1 t)).2 = true ↔ ∃ m : ℕ, (greedyPin X0p x m : ℤ) = t := by
  classical
  simp only [pairGreedyPin, intToInt1_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, m, _, hm⟩; exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Int.natCast_nonneg _, m, by simpa using le_greedyPin X0p x m, by simp⟩

/-- If `x` is forward-bad and `k ≥ M`, then `shift (natToInt1 k) (pairGreedyPin X0p x)` lies in
`PinWindow X0p M`. -/
private lemma shift_pairGreedyPin_mem_pinWindow [TopologicalSpace A] {X0p : Subshift A ℕ}
    {x : (Fin 1 → ℤ) → A} (hbad : IsForwardBad X0p x) {M k : ℕ} (hk : M ≤ k) :
    shift (natToInt1 k) (pairGreedyPin X0p x) ∈ PinWindow X0p M := by
  have hshift_pt : ∀ t : ℤ,
      shift (natToInt1 k) (pairGreedyPin X0p x) (intToInt1 t) =
        pairGreedyPin X0p x (intToInt1 ((k : ℤ) + t)) := fun t ↦ by
    simp only [shift_apply]; congr 1; ext j; fin_cases j; simp [natToInt1_apply, intToInt1_apply]
  have hfst_pt : ∀ t : ℤ,
      (shift (natToInt1 k) (pairGreedyPin X0p x) (intToInt1 t)).1 =
        x (intToInt1 ((k : ℤ) + t)) := fun t ↦ by
    rw [hshift_pt]; rfl
  have hsnd_true : ∀ t : ℤ,
      (shift (natToInt1 k) (pairGreedyPin X0p x) (intToInt1 t)).2 = true ↔
        ∃ m : ℕ, (greedyPin X0p x m : ℤ) = (k : ℤ) + t := fun t ↦ by
    rw [hshift_pt, pairGreedyPin_snd_true_iff]
  have hsnd_false : ∀ t : ℤ,
      (shift (natToInt1 k) (pairGreedyPin X0p x) (intToInt1 t)).2 = false ↔
        ∀ m : ℕ, (greedyPin X0p x m : ℤ) ≠ (k : ℤ) + t := fun t ↦ by
    rw [Bool.eq_false_iff, ne_eq, hsnd_true]; push Not; rfl
  -- Helper: if `n = greedyPin X0p x m` and `r = greedyExp X0p x n`, then the length-`2^r` word
  -- starting at `n` is admissible (when `r ≥ 1`), and the length-`2^(r+1)` word is inadmissible.
  have hgood_block : ∀ m : ℕ,
      let n := greedyPin X0p x m
      let r := greedyExp X0p x n
      (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
        oneSidedWords X0p.carrier (2 ^ (r + 1)) ∧
      (1 ≤ r → (fun t : Fin (2 ^ r) ↦ x (natToInt1 (n + t.1))) ∈
        oneSidedWords X0p.carrier (2 ^ r)) := fun m ↦ by
    dsimp only
    set n := greedyPin X0p x m
    set S : Set ℕ := {r : ℕ | (fun t : Fin (2 ^ (r + 1)) ↦ x (natToInt1 (n + t.1))) ∉
      oneSidedWords X0p.carrier (2 ^ (r + 1))}
    have hne : S.Nonempty := hbad n
    refine ⟨Nat.sInf_mem hne, fun hr1 ↦ by_contra fun hnot ↦ ?_⟩
    have hmem : greedyExp X0p x n - 1 ∈ S := by
      have hsub : greedyExp X0p x n - 1 + 1 = greedyExp X0p x n := Nat.sub_add_cancel hr1
      intro hword
      apply hnot
      obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hword
      exact mem_oneSidedWords.mpr ⟨y, hyX, fun t ↦ hyx ⟨t.1, hsub.symm ▸ t.2⟩⟩
    have hle : greedyExp X0p x n ≤ greedyExp X0p x n - 1 := Nat.sInf_le hmem
    omega
  -- Every nonnegative `a : ℕ` lies in `[greedyPin m, greedyPin (m + 1))` for some `m`
  have hex_bracket : ∀ a : ℕ, ∃ m : ℕ, greedyPin X0p x m ≤ a ∧ a < greedyPin X0p x (m + 1) := by
    intro a
    let S : Set ℕ := {m : ℕ | a < greedyPin X0p x (m + 1)}
    have hne : S.Nonempty := ⟨a, lt_of_le_of_lt (le_greedyPin X0p x a)
      (greedyPin_strictMono X0p x (Nat.lt_succ_self a))⟩
    refine ⟨sInf S, ?_, Nat.sInf_mem hne⟩
    cases hm : sInf S with
    | zero => simp [greedyPin]
    | succ m' =>
      by_contra hlt
      push Not at hlt
      have hle : m' + 1 ≤ m' := hm ▸ Nat.sInf_le (show a < greedyPin X0p x (m' + 1) from hlt)
      omega
  refine ⟨fun i j hiM hij hjM hno ↦ ?_, fun i j hiM hij hjM hi hj hno ↦ ?_⟩
  · -- (P1): `i < j`, `-(M:ℤ) ≤ i`, `j ≤ M`, no pins in `(i, j]`
    have ha_nn : 0 ≤ (k : ℤ) + i := by omega
    have hb_nn : 0 ≤ (k : ℤ) + j := by omega
    let a : ℕ := ((k : ℤ) + i).toNat
    let b : ℕ := ((k : ℤ) + j).toNat
    have hab : a < b := by omega
    obtain ⟨m, hma, hmb⟩ := hex_bracket a
    have hb_lt : b < greedyPin X0p x (m + 1) := by
      by_contra hge
      push Not at hge
      have hnot := (hsnd_false ((greedyPin X0p x (m + 1) : ℤ) - (k : ℤ))).mp
        (hno ((greedyPin X0p x (m + 1) : ℤ) - (k : ℤ)) (by omega) (by omega)) (m + 1)
      omega
    set n := greedyPin X0p x m
    set r := greedyExp X0p x n
    have hr1 : 1 ≤ r := by
      have hdiff : b - a < 2 ^ r := by
        have : greedyPin X0p x (m + 1) = n + 2 ^ r := rfl
        omega
      by_contra hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero] at hdiff
      simp at hdiff; omega
    have hword := (hgood_block m).2 hr1
    obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hword
    let off : ℕ := a - n
    refine mem_oneSidedWords.mpr ⟨shift off y, X0p.mapsTo off hyX, fun t ↦ ?_⟩
    have hbound : off + t.1 < 2 ^ r := by
      have : greedyPin X0p x (m + 1) = n + 2 ^ r := rfl
      omega
    have ht := hyx ⟨off + t.1, hbound⟩
    rw [hfst_pt]
    simp only [shift_apply] at ht ⊢
    rw [ht]
    congr 1; ext u; fin_cases u; simp [natToInt1_apply, intToInt1_apply]; omega
  · -- (P2): consecutive pins at `i < j`
    obtain ⟨m₁, hm₁⟩ := (hsnd_true i).mp hi
    obtain ⟨m₂, hm₂⟩ := (hsnd_true j).mp hj
    have hm12 : m₁ < m₂ := (greedyPin_strictMono X0p x).lt_iff_lt.mp (by omega)
    have hm2_eq : m₂ = m₁ + 1 := by
      by_contra hne
      have hlt : m₁ + 1 < m₂ := by omega
      have h1 : greedyPin X0p x m₁ < greedyPin X0p x (m₁ + 1) :=
        greedyPin_strictMono X0p x (Nat.lt_succ_self m₁)
      have h2 : greedyPin X0p x (m₁ + 1) < greedyPin X0p x m₂ :=
        greedyPin_strictMono X0p x hlt
      have hnot := (hsnd_false ((greedyPin X0p x (m₁ + 1) : ℤ) - (k : ℤ))).mp
        (hno ((greedyPin X0p x (m₁ + 1) : ℤ) - (k : ℤ)) (by omega) (by omega)) (m₁ + 1)
      omega
    subst hm2_eq
    set n := greedyPin X0p x m₁
    set r := greedyExp X0p x n
    have hgap : j - i = (2 ^ r : ℤ) := by
      have hsucc : greedyPin X0p x (m₁ + 1) = n + 2 ^ r := rfl
      have hpow : ((2 ^ r : ℕ) : ℤ) = (2 ^ r : ℤ) := by push_cast; rfl
      omega
    refine ⟨⟨r, hgap⟩, fun hmem ↦ (hgood_block m₁).1 ?_⟩
    obtain ⟨y, hyX, hyw⟩ := mem_oneSidedWords.mp hmem
    have hlen : 2 ^ (r + 1) = (2 * (j - i)).toNat := by
      have hpow : ((2 ^ r : ℕ) : ℤ) = (2 ^ r : ℤ) := by push_cast; rfl
      rw [hgap, ← hpow, pow_succ]; omega
    refine mem_oneSidedWords.mpr ⟨y, hyX, fun t ↦ ?_⟩
    have ht := hyw ⟨t.1, hlen ▸ t.2⟩
    simp only [hfst_pt] at ht
    rw [ht]
    congr 1; ext u; fin_cases u; simp [natToInt1_apply, intToInt1_apply]; omega

/-- **Existence of a shift-invariant pin-sequence lift**: for any `μ ∈ zdInvariantProb A 1` with
`μ (twoSidedOfOneSidedSubshift X0p) = 0`, there exists a shift-invariant probability measure
`ρ ∈ zdInvariantProb (A × Bool) 1` supported on `PinSpace X0p` whose first-coordinate marginal
equals `μ`. -/
theorem exists_pinSpace_invariant_lift [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)} (hμ : μ ∈ zdInvariantProb A 1)
    (hμX0 : (μ : Measure ((Fin 1 → ℤ) → A)) (twoSidedOfOneSidedSubshift X0p).carrier = 0) :
    ∃ ρ ∈ zdInvariantProb (A × Bool) 1,
      (ρ : Measure ((Fin 1 → ℤ) → A × Bool)).map pinFst = (μ : Measure _) ∧
      (ρ : Measure ((Fin 1 → ℤ) → A × Bool)) (PinSpace X0p)ᶜ = 0 := by
  have hinv : IsZdShiftInvariant (μ : Measure ((Fin 1 → ℤ) → A)) := mem_zdInvariantProb_iff.mp hμ
  have hae_bad : ∀ᵐ x ∂(μ : Measure _), IsForwardBad X0p x := ae_isForwardBad hinv hμX0
  let ν : ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) :=
    ⟨(μ : Measure _).map (pairGreedyPin X0p), ⟨by
      rw [Measure.map_apply (measurable_pairGreedyPin X0p) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  let seq : ℕ → ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) := fun n ↦ zdBoxAvgMeasure ν n
  obtain ⟨ρ, -, hclust⟩ := isCompact_univ.exists_clusterPt (f := Filter.map seq atTop) (by simp)
  have hclust' : MapClusterPt ρ atTop seq := hclust
  have hρ_inv : ρ ∈ zdInvariantProb (A × Bool) 1 :=
    mem_zdInvariantProb_of_mapClusterPt_zdBoxAvgMeasure hclust'
  -- First marginal of `seq n` equals `μ` for all `n ≥ 1`
  let mapFst : ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) →
      ProbabilityMeasure ((Fin 1 → ℤ) → A) := fun σ ↦ σ.map pinFst
  have hseq_fst : ∀ n : ℕ, 1 ≤ n → mapFst (seq n) = μ := fun n hn ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    change ((zdBoxAvgMeasure ν n).toMeasure).map pinFst = μ.toMeasure
    ext E hE
    rw [Measure.map_apply measurable_pinFst hE,
      zdBoxAvgMeasure_apply ν hn (measurable_pinFst hE), pow_one]
    have hterm : ∀ v ∈ ergBox 1 n,
        ν.toMeasure (shift v ⁻¹' (pinFst ⁻¹' E)) = μ.toMeasure E := fun v _ ↦ by
      have hpre : shift v ⁻¹' (pinFst ⁻¹' E) = pinFst ⁻¹' (shift v ⁻¹' E) := by
        ext p; simp [pinFst_shift]
      rw [hpre]
      change (μ.toMeasure.map (pairGreedyPin X0p)) (pinFst ⁻¹' (shift v ⁻¹' E)) = _
      rw [Measure.map_apply (measurable_pairGreedyPin X0p)
        (measurable_pinFst ((measurable_zdShift v) hE))]
      have hcomp : pairGreedyPin X0p ⁻¹' (pinFst ⁻¹' (shift v ⁻¹' E)) = shift v ⁻¹' E := by
        ext x
        have hpf : pinFst (pairGreedyPin X0p x) = x := funext fun _ ↦ rfl
        simp only [Set.mem_preimage, hpf]
      rw [hcomp, (isZdShiftInvariant_iff.mp hinv v).measure_preimage hE.nullMeasurableSet]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ergBox, pow_one, nsmul_eq_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top n), one_mul]
  have hρ_fst : ρ.toMeasure.map pinFst = μ.toMeasure := by
    have hcont : Continuous mapFst := ProbabilityMeasure.continuous_map continuous_pinFst
    have hcl_fst : ClusterPt (mapFst ρ) (Filter.map (fun n ↦ mapFst (seq n)) atTop) := by
      simpa [Filter.map_map, Function.comp_def] using hclust.map hcont.continuousAt tendsto_map
    have htend_const : Tendsto (fun n ↦ mapFst (seq n)) atTop (𝓝 μ) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hseq_fst n hn).symm⟩)
    exact congrArg ProbabilityMeasure.toMeasure (eq_of_nhds_neBot (hcl_fst.mono htend_const))
  -- For every `M`, `(seq n) (PinWindow X0p M) → 1`, hence `ρ (PinWindow X0p M) = 1`
  have hρ_win : ∀ M : ℕ, (ρ : Measure _) (PinWindow X0p M)ᶜ = 0 := fun M ↦ by
    have hclopen : IsClopen (PinWindow X0p M) := isClopen_pinWindow X0p M
    have hmeas_c : MeasurableSet (PinWindow X0p M)ᶜ := hclopen.compl.isClosed.measurableSet
    have hcont_ind : Continuous (fun σ : ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) ↦
        (σ : Measure _).real (PinWindow X0p M)ᶜ) := by
      let ind : ((Fin 1 → ℤ) → A × Bool) → ℝ :=
        Set.indicator (PinWindow X0p M)ᶜ (fun _ ↦ (1 : ℝ))
      have hind_cont : Continuous ind := by
        rw [continuous_iff_continuousAt]
        intro p
        by_cases hp : p ∈ (PinWindow X0p M)ᶜ
        · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
          filter_upwards [hclopen.compl.isOpen.mem_nhds hp] with q hq
          simp [ind, hq]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          have hp' : p ∈ PinWindow X0p M := by simpa using hp
          filter_upwards [hclopen.isOpen.mem_nhds hp'] with q hq
          simp [ind, hq]
      let f : BoundedContinuousFunction ((Fin 1 → ℤ) → A × Bool) ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨ind, hind_cont⟩
      have heq : (fun σ : ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) ↦
          (σ : Measure _).real (PinWindow X0p M)ᶜ) =
          fun σ : ProbabilityMeasure ((Fin 1 → ℤ) → A × Bool) ↦
            ∫ p, f p ∂(σ : Measure _) := funext fun σ ↦ by
        change (σ : Measure _).real (PinWindow X0p M)ᶜ =
          ∫ p, Set.indicator (PinWindow X0p M)ᶜ (fun _ ↦ (1 : ℝ)) p ∂(σ : Measure _)
        rw [integral_indicator hmeas_c, setIntegral_const, smul_eq_mul, mul_one]
      rw [heq]
      exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hseq_compl_le : ∀ n : ℕ, M + 1 ≤ n →
        ((seq n : Measure _).real (PinWindow X0p M)ᶜ) ≤ (M : ℝ) / (n : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := by omega
      have hval := zdBoxAvgMeasure_apply ν hn1 hmeas_c
      rw [pow_one] at hval
      have hzero_ge : ∀ v ∈ ergBox 1 n, (M : ℤ) ≤ v 0 →
          (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ) = 0 := fun v hv hvM ↦ by
        change ((μ : Measure _).map (pairGreedyPin X0p)) (shift v ⁻¹' (PinWindow X0p M)ᶜ) = 0
        rw [Measure.map_apply (measurable_pairGreedyPin X0p) ((measurable_zdShift v) hmeas_c)]
        refine measure_mono_null (t := {x : (Fin 1 → ℤ) → A | ¬ IsForwardBad X0p x})
          (fun x hx hbad ↦ ?_) (measure_eq_zero_iff_ae_notMem.mpr (by simpa using hae_bad))
        have hv_eq : v = natToInt1 (v 0).toNat := by
          have hv0 := (mem_ergBox.mp hv) 0
          ext j; fin_cases j; simp [natToInt1_apply]; omega
        rw [Set.mem_preimage, Set.mem_preimage, Set.mem_compl_iff, hv_eq] at hx
        exact hx (shift_pairGreedyPin_mem_pinWindow hbad (by omega))
      have hsum_le : ∑ v ∈ ergBox 1 n, (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ) ≤
          (M : ℝ≥0∞) := by
        let badV : Finset (Fin 1 → ℤ) := (ergBox 1 n).filter fun v ↦ v 0 < (M : ℤ)
        have hsum_eq : ∑ v ∈ ergBox 1 n, (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ) =
            ∑ v ∈ badV, (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ) := by
          rw [← Finset.sum_filter_add_sum_filter_not (ergBox 1 n) (fun v ↦ v 0 < (M : ℤ))]
          have h2 : ∑ v ∈ (ergBox 1 n).filter (fun v ↦ ¬ v 0 < (M : ℤ)),
              (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              have hfv := Finset.mem_filter.mp hv
              exact hzero_ge v hfv.1 (not_lt.mp hfv.2)
          rw [h2, add_zero]
        have hbad_card : badV.card ≤ M := by
          have hsub : badV ⊆ ergBox 1 M := fun v hv ↦ by
            have hfv := Finset.mem_filter.mp hv
            have hv0 := (mem_ergBox.mp hfv.1) 0
            exact mem_ergBox.mpr fun j ↦ by fin_cases j; exact ⟨hv0.1, hfv.2⟩
          exact (Finset.card_le_card hsub).trans_eq (by simp [card_ergBox])
        rw [hsum_eq]
        calc ∑ v ∈ badV, (ν : Measure _) (shift v ⁻¹' (PinWindow X0p M)ᶜ)
            ≤ ∑ _v ∈ badV, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ prob_le_one
          _ = (badV.card : ℝ≥0∞) := by simp
          _ ≤ (M : ℝ≥0∞) := Nat.cast_le.mpr hbad_card
      have henn : (seq n).toMeasure (PinWindow X0p M)ᶜ ≤ (n : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := by
        change (zdBoxAvgMeasure ν n).toMeasure (PinWindow X0p M)ᶜ ≤ _
        rw [hval]
        exact mul_le_mul_right hsum_le _
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
        (Nat.cast_ne_zero.mpr (by omega))) (ENNReal.natCast_ne_top M)) henn
      rw [measureReal_def]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul] using hreal
    have htend0 : Tendsto (fun n : ℕ ↦ ((seq n : Measure _).real (PinWindow X0p M)ᶜ))
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (eventually_atTop.mpr ⟨M + 1, hseq_compl_le⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hcl0 : ClusterPt ((ρ : Measure _).real (PinWindow X0p M)ᶜ)
        (Filter.map (fun n ↦ (seq n : Measure _).real (PinWindow X0p M)ᶜ) atTop) := by
      simpa [Filter.map_map, Function.comp_def] using hclust.map hcont_ind.continuousAt tendsto_map
    have hreal0 : (ρ : Measure _).real (PinWindow X0p M)ᶜ = 0 :=
      eq_of_nhds_neBot (hcl0.mono htend0)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
  refine ⟨ρ, hρ_inv, hρ_fst, ?_⟩
  rw [pinSpace_eq_iInter_pinWindow, Set.compl_iInter]
  exact measure_iUnion_null hρ_win

end PinSpaceConstruction

end Papers.arxiv_2504_20881
