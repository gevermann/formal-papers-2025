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

public import Papers.arxiv_2504_20881.OneDimSFTComponents

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 5.1 (`thm:one_sided_SFT`): Freezing Phase Transitions for One-Sided SFTs

This module proves Theorem 5.1 (`thm:one_sided_SFT`) of Chazottes–Kucherenko–Quas
(`arXiv:2504.20881`), building on `OneDimSFTMatrix` and `OneDimSFTComponents`:

1. **First-return tiling and strict entropy-plus-potential inequality**:
   via `zdMeasureEntropy_le_tiling_bound` and `tsum_negMulLog_lt_one_add`, for any proper
   nonempty one-step SFT `X0p` and decreasing `a : ℕ → ℝ` converging to `0` with `a j ≥ 1 / j`
   (`j ≥ 1`), there exists `β₀ > 0` such that `h(μ) + β₀ ∫ (φp ∘ p) dμ < h_top(X₀)` for every
   shift-invariant probability measure `μ` with `μ(X₀) = 0`.
2. **Theorem 5.1 (`thm_one_sided_SFT`)**:
   extends the strict inequality to all invariant probability measures with `μ(X₀ᶜ) > 0` by convex
   splitting, proves that `φp` has a freezing phase transition with
   `oneSidedZTA φp = oneSidedMME X0p`, and combines this with
   `isSmallestOneSidedSubshiftContainingSupports_mme_of_equal_entropy_components` for the repaired
   equal-entropy transitive-components criterion.

## Source correspondence

* Section 5, Theorem 5.1 (`thm:one_sided_SFT`), eqs. (`eq:def_one_sided_phi`),
  (`eq:entropy_first_return_partition`), (`eq:entropy_estimate`), and (`eq:integral_estimate`)
  of `arXiv:2504.20881`.

## Formalization Notes

* The final sentence of Theorem 5.1 (freezing on `X₀⁺` when all transitive components have the
  same entropy) requires `X₀⁺` to be the union of its transitive components; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2504_20881

/-! ### 1. First-Return Tiling and Strict Entropy-Plus-Potential Inequality -/

section FirstReturnTiling

private lemma harmonic_ge_quarter_add_log_succ (j : ℕ) (hj : 1 ≤ j) :
    (1 : ℝ) / 4 + Real.log ((j + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range j, ((k + 1 : ℕ) : ℝ)⁻¹ := by
  induction j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [Finset.sum_range_one, Nat.cast_one, inv_one, Nat.reduceAdd, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    · rw [Finset.sum_range_succ]
      have ihm := ih (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hm1_pos.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
        push_cast; field_simp [hne]; ring
      linarith

private lemma shift_int1_add {A : Type*} (k₁ k₂ : ℤ) (x : (Fin 1 → ℤ) → A) :
    shift (intToInt1 k₁) (shift (intToInt1 k₂) x) = shift (intToInt1 (k₁ + k₂)) x := by
  ext v
  simp only [shift_apply]
  congr 1; ext i; fin_cases i; simp; ring

private lemma poincare_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ r < n, Integrable (f r) μ) :
    Integrable (fun x ↦ ∑ r ∈ Finset.range n, f r x) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hadd : (fun x ↦ ∑ r ∈ Finset.range (k + 1), f r x) =
        (fun x ↦ ∑ r ∈ Finset.range k, f r x) + f k :=
      funext fun x ↦ Finset.sum_range_succ (fun r ↦ f r x) k
    rw [hadd]
    exact (ih fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ r < n, Integrable (f r) μ) :
    ∫ x, (∑ r ∈ Finset.range n, f r x) ∂μ = ∑ r ∈ Finset.range n, ∫ x, f r x ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range k fun r hr ↦ hf r (Nat.lt_succ_of_lt hr))
      (hf k (Nat.lt_succ_self k)), ih fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)]

private lemma strict_entropy_add_potential_lt_of_measure_zero
    {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p) (hX₀ : X0p.carrier.Nonempty)
    {a : ℕ → ℝ} (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0))
    (hge : ∀ j : ℕ, 1 ≤ j → (j : ℝ)⁻¹ ≤ a j) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ μ ∈ zdInvariantProb A 1,
        (μ : Measure ((Fin 1 → ℤ) → A)) (twoSidedOfOneSidedSubshift X0p).carrier = 0 →
        zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
          β₀ * ∫ x, oneSidedPotentialOfSeq X0p a (oneSidedProj x)
            ∂(μ : Measure ((Fin 1 → ℤ) → A)) <
          zdTopEntropy (twoSidedOfOneSidedSubshift X0p) := by
  classical
  let M := essentialMatrix X0p
  let X₀ := twoSidedOfOneSidedSubshift X0p
  let φp : (ℕ → A) → ℝ := oneSidedPotentialOfSeq X0p a
  let φ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ φp (oneSidedProj x)
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    rcases j with _ | j
    · exact le_trans (by positivity) ((hge 1 le_rfl).trans (hanti (Nat.zero_le 1)))
    · exact le_trans (by positivity) (hge (j + 1) (Nat.succ_pos j))
  have hφp_cont : Continuous φp := continuous_oneSidedPotentialOfSeq hanti ha_nonneg htend
  have hφ_cont : Continuous φ := hφp_cont.comp continuous_oneSidedProj
  have htop_eq : zdTopEntropy X₀ = oneSidedTopEntropy X0p :=
    zdTopEntropy_twoSidedOfOneSidedSubshift hX₀
  obtain ⟨K, hK1, hKbd⟩ := oneSidedLanguageCard_le_poly_mul_exp_entropy hSFT hX₀
  let C_log : ℝ := Real.log ((Fintype.card A : ℝ) * K)
  have hAK1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) * K :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos (α := A)) hK1
  have hClog_nn : 0 ≤ C_log := Real.log_nonneg hAK1
  let β₀ : ℝ := 4 * (C_log + (Fintype.card A : ℝ) + 3)
  have hβ₀_pos : 0 < β₀ := by dsimp [β₀]; linarith
  refine ⟨β₀, hβ₀_pos, fun μ hμ_inv hμX0 ↦ ?_⟩
  let m : Measure ((Fin 1 → ℤ) → A) := (μ : Measure ((Fin 1 → ℤ) → A))
  have hinv : MeasureTheory.IsFamilyMeasurePreserving (shift (A := A) (G := Fin 1 → ℤ)) m :=
    isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)
  -- Defect set `E₀` and first-return sets `E_tile i` (return time `j = i + 1`)
  let E₀ : Set ((Fin 1 → ℤ) → A) := {x | M (x (intToInt1 0)) (x (intToInt1 1)) ≠ 1}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋃ p ∈ (Finset.univ.filter fun p : A × A ↦ M p.1 p.2 ≠ 1),
        ((fun x : (Fin 1 → ℤ) → A ↦ x (intToInt1 0)) ⁻¹' {p.1} ∩
          (fun x : (Fin 1 → ℤ) → A ↦ x (intToInt1 1)) ⁻¹' {p.2}) := by
      ext x; simp [E₀]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun p _ ↦
      ((measurable_pi_apply _ MeasurableSet.of_discrete).inter
        (measurable_pi_apply _ MeasurableSet.of_discrete))
  have hX0_iff : ∀ x, x ∈ X₀.carrier ↔ ∀ k : ℤ, shift (intToInt1 k) x ∉ E₀ := fun x ↦ by
    simp only [X₀, mem_twoSidedOfOneSidedSubshift_iff, mem_carrier_iff_essentialMatrix hSFT,
      E₀, Set.mem_ofPred, not_not, oneSidedProj_apply, shift_apply]
    constructor
    · intro h k
      have hk := h k 0
      have h0 : intToInt1 k + natToInt1 0 = intToInt1 k + intToInt1 0 := by
        ext i; fin_cases i; simp
      have h1 : intToInt1 k + natToInt1 1 = intToInt1 k + intToInt1 1 := by
        ext i; fin_cases i; simp
      simpa [M, h0, h1] using hk
    · intro h k n
      have hkn := h (k + (n : ℤ))
      have heq1 : intToInt1 k + natToInt1 n = intToInt1 (k + (n : ℤ)) + intToInt1 0 := by
        ext i; fin_cases i; simp
      have heq2 : intToInt1 k + natToInt1 (n + 1) = intToInt1 (k + (n : ℤ)) + intToInt1 1 := by
        ext i; fin_cases i; simp; ring
      simpa [M, heq1, heq2] using hkn
  let E_tile : ℕ → Set ((Fin 1 → ℤ) → A) := fun i ↦
    {x | x ∈ E₀ ∧ (∀ r : ℕ, 1 ≤ r → r < i + 1 → shift (intToInt1 r) x ∉ E₀) ∧
      shift (intToInt1 (i + 1 : ℕ)) x ∈ E₀}
  have hE_meas : ∀ i, MeasurableSet (E_tile i) := fun i ↦ by
    have heq : E_tile i = E₀ ∩
        (⋂ r ∈ Finset.Ico 1 (i + 1), shift (intToInt1 r) ⁻¹' E₀ᶜ) ∩
        shift (intToInt1 (i + 1 : ℕ)) ⁻¹' E₀ := by
      ext x
      simp only [E_tile, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        Set.mem_preimage, Set.mem_compl_iff, and_imp]
      tauto
    rw [heq]
    exact (hE₀_meas.inter (Finset.measurableSet_biInter _ fun r _ ↦
      (measurable_zdShift _) hE₀_meas.compl)).inter ((measurable_zdShift _) hE₀_meas)
  have htile_disj : ∀ i₁ i₂ (v₁ : ergBox 1 (i₁ + 1)) (v₂ : ergBox 1 (i₂ + 1)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) →
      Disjoint (shift (-v₁.1) ⁻¹' E_tile i₁) (shift (-v₂.1) ⁻¹' E_tile i₂) := by
    intro i₁ i₂ v₁ v₂ hne
    refine Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne ?_
    have hv₁ := (mem_ergBox.mp v₁.2) 0
    have hv₂ := (mem_ergBox.mp v₂.2) 0
    have hv₁_eq : -v₁.1 = intToInt1 (-v₁.1 0) := by
      ext j; fin_cases j; simp
    have hv₂_eq : -v₂.1 = intToInt1 (-v₂.1 0) := by
      ext j; fin_cases j; simp
    rw [Set.mem_preimage, hv₁_eq] at h₁
    rw [Set.mem_preimage, hv₂_eq] at h₂
    have ha_eq : v₁.1 0 = v₂.1 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hr1 : 1 ≤ (v₂.1 0 - v₁.1 0).toNat := by omega
        have hr2 : (v₂.1 0 - v₁.1 0).toNat < i₂ + 1 := by omega
        have hnot := h₂.2.1 _ hr1 hr2
        rw [shift_int1_add, show (((v₂.1 0 - v₁.1 0).toNat : ℕ) : ℤ) + (-v₂.1 0) =
          -v₁.1 0 by omega] at hnot
        exact hnot h₁.1
      · have hr1 : 1 ≤ (v₁.1 0 - v₂.1 0).toNat := by omega
        have hr2 : (v₁.1 0 - v₂.1 0).toNat < i₁ + 1 := by omega
        have hnot := h₁.2.1 _ hr1 hr2
        rw [shift_int1_add, show (((v₁.1 0 - v₂.1 0).toNat : ℕ) : ℤ) + (-v₁.1 0) =
          -v₂.1 0 by omega] at hnot
        exact hnot h₂.1
    have hv_eq : v₁.1 = v₂.1 := by ext j; fin_cases j; exact ha_eq
    have hi_eq : i₁ = i₂ := by
      by_contra hnei
      rcases lt_or_gt_of_ne hnei with hlt | hgt
      · have hnot := h₂.2.1 (i₁ + 1) (Nat.succ_pos i₁) (by omega)
        rw [shift_int1_add, ← ha_eq] at hnot
        have hmem := h₁.2.2; rw [shift_int1_add] at hmem
        exact hnot hmem
      · have hnot := h₁.2.1 (i₂ + 1) (Nat.succ_pos i₂) (by omega)
        rw [shift_int1_add, ha_eq] at hnot
        have hmem := h₂.2.2; rw [shift_int1_add] at hmem
        exact hnot hmem
    exact Prod.ext hi_eq hv_eq
  -- Almost-sure tiling cover via forward and backward Poincaré recurrence
  have htile_cover : m (⋃ i : ℕ, ⋃ v ∈ ergBox 1 (i + 1), shift (-v) ⁻¹' E_tile i)ᶜ = 0 := by
    let T1 : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A) := shift (intToInt1 1)
    let Tm1 : ((Fin 1 → ℤ) → A) → ((Fin 1 → ℤ) → A) := shift (intToInt1 (-1))
    have hT1_iter : ∀ n : ℕ, T1^[n] = shift (intToInt1 (n : ℤ)) := fun n ↦ by
      induction n with
      | zero =>
        ext x v
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, shift_apply]
        congr 1; ext i; fin_cases i; simp
      | succ n ih =>
        ext x v
        rw [Function.iterate_succ_apply', ih]
        dsimp only [T1]
        rw [shift_int1_add]
        congr 2; push_cast; ring
    have hTm1_iter : ∀ n : ℕ, Tm1^[n] = shift (intToInt1 (-(n : ℤ))) := fun n ↦ by
      induction n with
      | zero =>
        ext x v
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, shift_apply]
        congr 1; ext i; fin_cases i; simp
      | succ n ih =>
        ext x v
        rw [Function.iterate_succ_apply', ih]
        dsimp only [Tm1]
        rw [shift_int1_add]
        congr 2; push_cast; ring
    let Nfwd : Set ((Fin 1 → ℤ) → A) := E₀ \ ⋃ r : ℕ, T1^[r + 1] ⁻¹' E₀
    let Nbwd : Set ((Fin 1 → ℤ) → A) := E₀ \ ⋃ r : ℕ, Tm1^[r + 1] ⁻¹' E₀
    have hNfwd_null : m Nfwd = 0 := poincare_null (hinv (intToInt1 1)) hE₀_meas
    have hNbwd_null : m Nbwd = 0 := poincare_null (hinv (intToInt1 (-1))) hE₀_meas
    have hNfwd_meas : MeasurableSet Nfwd :=
      hE₀_meas.diff (MeasurableSet.iUnion fun r ↦ by
        rw [hT1_iter]; exact (measurable_zdShift _) hE₀_meas)
    have hNbwd_meas : MeasurableSet Nbwd :=
      hE₀_meas.diff (MeasurableSet.iUnion fun r ↦ by
        rw [hTm1_iter]; exact (measurable_zdShift _) hE₀_meas)
    let Nall : Set ((Fin 1 → ℤ) → A) :=
      X₀.carrier ∪ (⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nfwd) ∪
        (⋃ k : ℤ, shift (intToInt1 k) ⁻¹' Nbwd)
    have hNall_null : m Nall = 0 := by
      refine measure_union_null (measure_union_null hμX0 ?_) ?_
      · exact measure_iUnion_null fun k ↦ by
          rw [(hinv (intToInt1 k)).measure_preimage hNfwd_meas.nullMeasurableSet, hNfwd_null]
      · exact measure_iUnion_null fun k ↦ by
          rw [(hinv (intToInt1 k)).measure_preimage hNbwd_meas.nullMeasurableSet, hNbwd_null]
    refine measure_mono_null (fun x hx ↦ by_contra fun hxN ↦ hx ?_) hNall_null
    have hxX0 : x ∉ X₀.carrier := fun h ↦ hxN (Or.inl (Or.inl h))
    have hxfwd : ∀ k : ℤ, shift (intToInt1 k) x ∉ Nfwd := fun k h ↦
      hxN (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩)))
    have hxbwd : ∀ k : ℤ, shift (intToInt1 k) x ∉ Nbwd := fun k h ↦
      hxN (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, shift (intToInt1 k₀) x ∈ E₀ := by
      by_contra hall; push Not at hall; exact hxX0 ((hX0_iff x).mpr hall)
    have hfwd_step : ∀ n : ℕ, ∃ k : ℤ, k₀ + (n : ℤ) ≤ k ∧ shift (intToInt1 k) x ∈ E₀ := by
      intro n; induction n with
      | zero => exact ⟨k₀, by omega, hk₀⟩
      | succ n ihn =>
        obtain ⟨k, hk, hkE⟩ := ihn
        have hret : shift (intToInt1 k) x ∈ ⋃ r : ℕ, T1^[r + 1] ⁻¹' E₀ :=
          by_contra fun hnot ↦ hxfwd k ⟨hkE, hnot⟩
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hret
        rw [Set.mem_preimage, hT1_iter, shift_int1_add] at hr
        exact ⟨((r + 1 : ℕ) : ℤ) + k, by omega, hr⟩
    have hbwd_step : ∀ n : ℕ, ∃ k : ℤ, k ≤ k₀ - (n : ℤ) ∧ shift (intToInt1 k) x ∈ E₀ := by
      intro n; induction n with
      | zero => exact ⟨k₀, by omega, hk₀⟩
      | succ n ihn =>
        obtain ⟨k, hk, hkE⟩ := ihn
        have hret : shift (intToInt1 k) x ∈ ⋃ r : ℕ, Tm1^[r + 1] ⁻¹' E₀ :=
          by_contra fun hnot ↦ hxbwd k ⟨hkE, hnot⟩
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hret
        rw [Set.mem_preimage, hTm1_iter, shift_int1_add] at hr
        exact ⟨-((r + 1 : ℕ) : ℤ) + k, by omega, hr⟩
    obtain ⟨kpos, hkpos_ge, hkpos_E⟩ := hfwd_step (max 0 (-k₀) + 1).toNat
    obtain ⟨kneg, hkneg_le, hkneg_E⟩ := hbwd_step (max 0 k₀).toNat
    have hA_ne : {a : ℕ | shift (intToInt1 (-(a : ℤ))) x ∈ E₀}.Nonempty := by
      refine ⟨(-kneg).toNat, ?_⟩
      have hkeq : -((-kneg).toNat : ℤ) = kneg := by omega
      rw [Set.mem_ofPred_eq, hkeq]
      exact hkneg_E
    have hB_ne : {b : ℕ | 1 ≤ b ∧ shift (intToInt1 (b : ℤ)) x ∈ E₀}.Nonempty := by
      refine ⟨kpos.toNat, ?_⟩
      have hkeq : (kpos.toNat : ℤ) = kpos := by omega
      exact ⟨by omega, by rw [hkeq]; exact hkpos_E⟩
    let a0 : ℕ := sInf {a : ℕ | shift (intToInt1 (-(a : ℤ))) x ∈ E₀}
    let b0 : ℕ := sInf {b : ℕ | 1 ≤ b ∧ shift (intToInt1 (b : ℤ)) x ∈ E₀}
    have ha0_mem : shift (intToInt1 (-(a0 : ℤ))) x ∈ E₀ := Nat.sInf_mem hA_ne
    have hb0_mem : 1 ≤ b0 ∧ shift (intToInt1 (b0 : ℤ)) x ∈ E₀ := Nat.sInf_mem hB_ne
    refine Set.mem_iUnion.mpr ⟨a0 + b0 - 1, Set.mem_iUnion.mpr ⟨natToInt1 a0,
      Set.mem_iUnion.mpr ⟨mem_ergBox.mpr fun j ↦ by fin_cases j; simp; omega, ?_⟩⟩⟩
    have hneg_v : -natToInt1 a0 = intToInt1 (-(a0 : ℤ)) := by
      ext j; fin_cases j; simp
    rw [Set.mem_preimage, hneg_v]
    refine ⟨ha0_mem, fun r hr1 hrl ↦ ?_, ?_⟩
    · rw [shift_int1_add]
      by_cases hra : r ≤ a0
      · intro hmem
        have hle : a0 - r ≥ a0 := Nat.sInf_le (by
          simpa [show -((a0 - r : ℕ) : ℤ) = (r : ℤ) + -(a0 : ℤ) by omega] using hmem)
        omega
      · intro hmem
        have hle : r - a0 ≥ b0 := Nat.sInf_le ⟨by omega, by
          simpa [show ((r - a0 : ℕ) : ℤ) = (r : ℤ) + -(a0 : ℤ) by omega] using hmem⟩
        omega
    · rw [shift_int1_add, show ((a0 + b0 - 1 + 1 : ℕ) : ℤ) + -(a0 : ℤ) = (b0 : ℤ) by omega]
      exact hb0_mem.2
  -- Pattern bound on `E_tile i`: at most `|A| * oneSidedLanguageCard X0p (i + 1)` patterns
  let M_bd : ℕ → ℕ := fun i ↦ Fintype.card A * oneSidedLanguageCard X0p (i + 1)
  have hM_pos : ∀ i, 1 ≤ M_bd i := fun i ↦
    Nat.mul_pos Fintype.card_pos (one_le_oneSidedLanguageCard hX₀ (i + 1))
  have hpat : ∀ i, ∃ W : Finset (ergBox 1 (i + 1) → A),
      W.card ≤ M_bd i ∧ ∀ᵐ z ∂(m.restrict (E_tile i)),
        (fun w : ergBox 1 (i + 1) ↦ z w.1) ∈ W := by
    intro i
    let W : Finset (ergBox 1 (i + 1) → A) := Finset.univ.filter fun pat ↦
      i = 0 ∨ (fun r : Fin i ↦ pat ⟨natToInt1 (r.1 + 1),
        mem_ergBox.mpr fun j ↦ by fin_cases j; simp; omega⟩) ∈
        oneSidedWords X0p.carrier i
    refine ⟨W, ?_, ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi0
      · calc W.card ≤ Fintype.card (ergBox 1 1 → A) := Finset.card_le_univ W
          _ = Fintype.card A := by simp [card_ergBox]
          _ ≤ Fintype.card A * oneSidedLanguageCard X0p 1 :=
              Nat.le_mul_of_pos_right _ (one_le_oneSidedLanguageCard hX₀ 1)
      · let f : (ergBox 1 (i + 1) → A) → A × (Fin i → A) := fun pat ↦
          (pat ⟨natToInt1 0, mem_ergBox.mpr fun j ↦ by fin_cases j; simp⟩,
           fun r : Fin i ↦ pat ⟨natToInt1 (r.1 + 1),
             mem_ergBox.mpr fun j ↦ by fin_cases j; simp; omega⟩)
        have hinj : Function.Injective f := fun p₁ p₂ heq ↦ funext fun v ↦ by
          have hv := (mem_ergBox.mp v.2) 0
          rcases eq_or_ne (v.1 0) 0 with hv0 | hv0
          · have hv_eq : v = ⟨natToInt1 0, mem_ergBox.mpr fun j ↦ by
                fin_cases j; simp⟩ := Subtype.ext (funext fun j ↦ by
              fin_cases j; simp [hv0])
            rw [hv_eq]; exact congrArg Prod.fst heq
          · have hv_eq : v = ⟨natToInt1 ((v.1 0 - 1).toNat + 1), mem_ergBox.mpr fun j ↦ by
                fin_cases j; simp; omega⟩ := Subtype.ext (funext fun j ↦ by
              fin_cases j; simp; omega)
            rw [hv_eq]
            exact congrFun (congrArg Prod.snd heq) ⟨(v.1 0 - 1).toNat, by omega⟩
        let S : Finset (Fin i → A) := (Set.toFinite (oneSidedWords X0p.carrier i)).toFinset
        have hsub : W.image f ⊆ (Finset.univ : Finset A) ×ˢ S := by
          intro p hp
          obtain ⟨pat, hpat, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
            (Set.Finite.mem_toFinset _).mpr ((Finset.mem_filter.mp hpat).2.resolve_left hi0)⟩
        have hScard : S.card = oneSidedLanguageCard X0p i := by
          rw [oneSidedLanguageCard_def, Nat.card_coe_set_eq,
            ← Set.Finite.coe_toFinset (Set.toFinite (oneSidedWords X0p.carrier i)),
            Set.ncard_coe_finset]
        calc W.card = (W.image f).card := (Finset.card_image_of_injective W hinj).symm
          _ ≤ ((Finset.univ : Finset A) ×ˢ S).card := Finset.card_le_card hsub
          _ = Fintype.card A * S.card := by rw [Finset.card_product, Finset.card_univ]
          _ = Fintype.card A * oneSidedLanguageCard X0p i := by rw [hScard]
          _ ≤ Fintype.card A * oneSidedLanguageCard X0p (i + 1) :=
              Nat.mul_le_mul_left _ (oneSidedLanguageCard_mono X0p (Nat.le_succ i))
    · rw [ae_restrict_iff' (hE_meas i)]
      refine Filter.Eventually.of_forall fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · exact Or.inl rfl
      · right
        have hword : (fun r : Fin (i + 1) ↦ z (natToInt1 (r.1 + 1))) ∈
            oneSidedWords X0p.carrier (i + 1) := by
          rw [mem_oneSidedWords_succ_iff_essentialMatrix hSFT (by omega)]
          intro r
          have hnot := hz.2.1 (r.1 + 1) (Nat.succ_pos r.1) (by omega)
          simp only [E₀, Set.mem_ofPred, not_not, shift_apply] at hnot
          have heq1 : intToInt1 (r.1 + 1 : ℕ) + intToInt1 0 = natToInt1 (r.1 + 1) := by
            ext j; fin_cases j; simp
          have heq2 : intToInt1 (r.1 + 1 : ℕ) + intToInt1 1 = natToInt1 (r.1 + 1 + 1) := by
            ext j; fin_cases j; simp
          rw [heq1, heq2] at hnot
          exact hnot
        obtain ⟨y, hyX, hyz⟩ := mem_oneSidedWords.mp hword
        exact mem_oneSidedWords.mpr ⟨y, hyX, fun r ↦ hyz r.castSucc⟩
  -- Apply `tiling_kac_identity` and `tsum_negMulLog_lt_one_add`
  have hT_zero : ∀ z : (Fin 1 → ℤ) → A, shift (0 : Fin 1 → ℤ) z = z := shift_zero
  have hT_add : ∀ u v (z : (Fin 1 → ℤ) → A), shift (u + v) z = shift u (shift v z) :=
    fun u v z ↦ by ext w; simp only [shift_apply]; congr 1; abel
  obtain ⟨hc_pos, hKac, hc_sum, hp_sum⟩ :=
    tiling_kac_identity hT_zero hinv hE_meas (fun i ↦ Nat.succ_pos i) htile_disj htile_cover
  set c : ℝ := m.real (⋃ i, E_tile i)
  let p : ℕ → ℝ := fun i ↦ m.real (E_tile i) / c
  let q : ℕ → ℝ := fun j ↦ match j with | 0 => 0 | i + 1 => p i
  have hKac1 : HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * m.real (E_tile i)) 1 := by
    simpa [pow_one] using hKac
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ i => exact div_nonneg measureReal_nonneg hc_pos.le
  have hq_sum : HasSum q 1 := (hasSum_nat_add_iff' 1).mp (by simpa [q] using hp_sum)
  have hlog_sum : Summable fun j : ℕ ↦ q j * Real.log j := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (div_nonneg measureReal_nonneg hc_pos.le)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)))
      (fun i ↦ ?_) (hKac1.summable.div_const c)
    have hlog_le : Real.log ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (div_nonneg (measureReal_nonneg (μ := m) (s := E_tile i)) hc_pos.le)
    simpa [q, p, mul_comm, mul_div_assoc] using hmul
  obtain ⟨hq_nml_sum, hq_nml_lt⟩ := tsum_negMulLog_lt_one_add rfl hq_nonneg hq_sum hlog_sum
  have hp_nml_sum : Summable fun i ↦ Real.negMulLog (p i) :=
    (summable_nat_add_iff 1).mpr hq_nml_sum
  have hE_nml_sum : Summable fun i ↦ Real.negMulLog (m.real (E_tile i)) :=
    (summable_negMulLog_div_iff hc_pos.ne' hc_sum).mp hp_nml_sum
  have hM_log_sum : Summable fun i ↦ m.real (E_tile i) * Real.log (M_bd i) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg measureReal_nonneg
        (Real.log_nonneg (by exact_mod_cast hM_pos i)))
      (fun i ↦ ?_) (hKac1.summable.mul_left (2 * Real.log (Fintype.card A)))
    have hM_le : (M_bd i : ℝ) ≤ (Fintype.card A : ℝ) ^ (i + 2) := by
      have hcard : oneSidedLanguageCard X0p (i + 1) ≤ Fintype.card A ^ (i + 1) := by
        rw [oneSidedLanguageCard_def]
        calc Nat.card (oneSidedWords X0p.carrier (i + 1))
            ≤ Nat.card (Set.univ : Set (Fin (i + 1) → A)) :=
              Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
          _ = Fintype.card A ^ (i + 1) := by simp
      have h1 : M_bd i ≤ Fintype.card A ^ (i + 2) := by
        calc M_bd i = Fintype.card A * oneSidedLanguageCard X0p (i + 1) := rfl
          _ ≤ Fintype.card A * Fintype.card A ^ (i + 1) := Nat.mul_le_mul_left _ hcard
          _ = Fintype.card A ^ (i + 2) := by rw [← pow_succ']
      exact_mod_cast h1
    have hlogM : Real.log (M_bd i) ≤ 2 * Real.log (Fintype.card A) * ((i + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (hM_pos i)) hM_le
      rw [Real.log_pow] at h1
      have h2 : ((i + 2 : ℕ) : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 2 ≤ 2 * (i + 1))
      have hlogA : 0 ≤ Real.log (Fintype.card A) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
      nlinarith
    calc m.real (E_tile i) * Real.log (M_bd i)
        ≤ m.real (E_tile i) * (2 * Real.log (Fintype.card A) * ((i + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogM measureReal_nonneg
      _ = 2 * Real.log (Fintype.card A) * (((i + 1 : ℕ) : ℝ) * m.real (E_tile i)) := by ring
  obtain ⟨_, _, _, hent_le⟩ := zdMeasureEntropy_le_tiling_bound hT_zero hT_add hinv measurable_id
    (fun _ _ ↦ rfl) hE_meas (fun i ↦ Nat.succ_pos i) htile_disj htile_cover hM_pos hpat
    hE_nml_sum hM_log_sum
  rw [Measure.map_id] at hent_le
  -- Decompose `∫ x, φ x ∂m` over the tiling and bound each tile sum
  have hφ_int : Integrable φ m := integrable_of_continuous_zd hφ_cont m
  let B_tile : ℕ → Set ((Fin 1 → ℤ) → A) := fun i ↦
    ⋃ v ∈ ergBox 1 (i + 1), shift (-v) ⁻¹' E_tile i
  have hB_meas : ∀ i, MeasurableSet (B_tile i) := fun i ↦
    Finset.measurableSet_biUnion _ fun v _ ↦ (measurable_zdShift (-v)) (hE_meas i)
  have hB_disj : Pairwise (Disjoint on B_tile) := fun i₁ i₂ hne ↦
    Set.disjoint_iUnion_left.mpr fun v₁ ↦ Set.disjoint_iUnion_left.mpr fun hv₁ ↦
      Set.disjoint_iUnion_right.mpr fun v₂ ↦ Set.disjoint_iUnion_right.mpr fun hv₂ ↦
        htile_disj i₁ i₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ fun h ↦ hne (congrArg Prod.fst h)
  have hB_int : ∀ i : ℕ, ∫ x in B_tile i, φ x ∂m =
      ∫ x in E_tile i, (∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x)) ∂m := fun i ↦ by
    have hfin_disj : Set.PairwiseDisjoint (ergBox 1 (i + 1) : Set (Fin 1 → ℤ))
        (fun v ↦ shift (-v) ⁻¹' E_tile i) := fun v₁ hv₁ v₂ hv₂ hne ↦
      htile_disj i i ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ fun h ↦ hne (congrArg Prod.snd h)
    rw [integral_biUnion_finset (ergBox 1 (i + 1)) (fun v _ ↦ (measurable_zdShift (-v)) (hE_meas i))
      hfin_disj (fun _ _ ↦ hφ_int.integrableOn),
      integral_sum_range (f := fun r x ↦ φ (shift (natToInt1 r) x)) (i + 1) fun r _ ↦
        (integrable_of_continuous_zd
          (hφ_cont.comp (continuous_zdShift (natToInt1 r))) m).integrableOn]
    refine Finset.sum_bij (fun v _ ↦ (v 0).toNat)
      (fun v hv ↦ Finset.mem_range.mpr (by have := (mem_ergBox.mp hv) 0; omega))
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 := (mem_ergBox.mp hv₁) 0; have h2 := (mem_ergBox.mp hv₂) 0
        ext j; fin_cases j; dsimp at h1 h2 ⊢; omega)
      (fun r hr ↦ ⟨natToInt1 r, mem_ergBox.mpr fun j ↦ by
          fin_cases j; simp; have := Finset.mem_range.mp hr; omega,
        by simp⟩)
      (fun v hv ↦ ?_)
    have hv_eq : natToInt1 (v 0).toNat = v := by
      have := (mem_ergBox.mp hv) 0; ext j; fin_cases j; simp; omega
    rw [hv_eq]
    let e : ((Fin 1 → ℤ) → A) ≃ᵐ ((Fin 1 → ℤ) → A) :=
      { toFun := shift (-v)
        invFun := shift v
        left_inv := fun x ↦ by rw [← hT_add, add_neg_cancel, hT_zero]
        right_inv := fun x ↦ by rw [← hT_add, neg_add_cancel, hT_zero]
        measurable_toFun := measurable_zdShift (-v)
        measurable_invFun := measurable_zdShift v }
    have hmp : MeasurePreserving e m m := hinv (-v)
    have hpre := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun y ↦ φ (shift v y)) (E_tile i)
    simpa [e, ← hT_add, add_neg_cancel, hT_zero] using hpre
  have hint_decomp : ∫ x, φ x ∂m =
      ∑' i : ℕ, ∫ x in E_tile i, (∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x)) ∂m := by
    have hcov : ∫ x, φ x ∂m = ∫ x in ⋃ i : ℕ, B_tile i, φ x ∂m := by
      rw [← setIntegral_univ, ← Measure.restrict_congr_set (ae_eq_univ.mpr htile_cover)]
    rw [hcov, integral_iUnion hB_meas hB_disj hφ_int.integrableOn]
    exact tsum_congr hB_int
  -- Pointwise potential bound on `E_tile i`
  have htile_pot : ∀ i : ℕ, ∀ x ∈ E_tile i,
      ∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x) ≤
        - ∑ k ∈ Finset.range (i + 1), a (k + 1) := by
    intro i x hx
    have h0 : φ (shift (natToInt1 0) x) ≤ -a 1 := by
      have hnot : (fun l : Fin 2 ↦ oneSidedProj (shift (natToInt1 0) x) l.1) ∉
          oneSidedWords X0p.carrier 2 := by
        intro hmem
        obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hmem
        apply hx.1
        refine essentialMatrix_eq_one_iff.mpr ⟨y, hyX, ?_, ?_⟩
        · have heq : natToInt1 0 + natToInt1 0 = intToInt1 0 := by ext j; fin_cases j; simp
          simpa [shift_apply, heq] using hyx 0
        · have heq : natToInt1 0 + natToInt1 1 = intToInt1 1 := by ext j; fin_cases j; simp
          simpa [shift_apply, heq] using hyx 1
      exact oneSidedPotentialOfSeq_le_neg_of_not_mem_words hanti hnot
    have hpos_r : ∀ r : ℕ, 1 ≤ r → r ≤ i →
        φ (shift (natToInt1 r) x) ≤ -a (i + 2 - r) := by
      intro r hr1 hri
      have hnot : (fun l : Fin (i + 2 - r + 1) ↦ oneSidedProj (shift (natToInt1 r) x) l.1) ∉
          oneSidedWords X0p.carrier (i + 2 - r + 1) := by
        intro hmem
        obtain ⟨y, hyX, hyx⟩ := mem_oneSidedWords.mp hmem
        apply hx.2.2
        have hstep := (mem_carrier_iff_essentialMatrix hSFT).mp hyX (i + 1 - r)
        have h1 : y (i + 1 - r) = shift (intToInt1 (i + 1 : ℕ)) x (intToInt1 0) := by
          have := hyx ⟨i + 1 - r, by omega⟩
          simp only [oneSidedProj_apply, shift_apply] at this ⊢
          rw [this]; congr 1; ext j; fin_cases j; simp; omega
        have h2 : y (i + 1 - r + 1) = shift (intToInt1 (i + 1 : ℕ)) x (intToInt1 1) := by
          have := hyx ⟨i + 1 - r + 1, by omega⟩
          simp only [oneSidedProj_apply, shift_apply] at this ⊢
          rw [this]; congr 1; ext j; fin_cases j; simp; omega
        simpa [E₀, h1, h2] using hstep
      exact oneSidedPotentialOfSeq_le_neg_of_not_mem_words hanti hnot
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ r ∈ Finset.range i, φ (shift (natToInt1 (r + 1)) x) ≤
        - ∑ k ∈ Finset.range i, a (k + 2) := by
      have hrev : ∑ k ∈ Finset.range i, a (k + 2) =
          ∑ r ∈ Finset.range i, a (i + 2 - (r + 1)) := by
        refine Finset.sum_bij (fun k _ ↦ i - 1 - k)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
          (fun r hr ↦ ⟨i - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
            by have := Finset.mem_range.mp hr; omega⟩)
          (fun k hk ↦ by congr 1; have := Finset.mem_range.mp hk; omega)
      rw [hrev, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun r hr ↦
        hpos_r (r + 1) (Nat.succ_pos r) (by have := Finset.mem_range.mp hr; omega)
    linarith
  have hpot_int_le : ∀ i : ℕ,
      ∫ x in E_tile i, (∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x)) ∂m ≤
        -(m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ))) := fun i ↦ by
    have hH : (1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (i + 1), a (k + 1) :=
      (harmonic_ge_quarter_add_log_succ (i + 1) (Nat.succ_pos i)).trans
        (Finset.sum_le_sum fun k _ ↦ hge (k + 1) (Nat.succ_pos k))
    calc ∫ x in E_tile i, (∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x)) ∂m
        ≤ ∫ _x in E_tile i, (- ∑ k ∈ Finset.range (i + 1), a (k + 1)) ∂m :=
          setIntegral_mono_on
            (integrable_sum_range (i + 1) fun r _ ↦
              (integrable_of_continuous_zd
                (hφ_cont.comp (continuous_pi fun w ↦ continuous_apply (natToInt1 r + w)))
                m).integrableOn)
            (integrableOn_const (measure_ne_top _ _)) (hE_meas i) (htile_pot i)
      _ = m.real (E_tile i) * (- ∑ k ∈ Finset.range (i + 1), a (k + 1)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ -(m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ))) := by
          nlinarith [measureReal_nonneg (μ := m) (s := E_tile i)]
  -- Combine entropy and integral bounds term-by-term
  have hlog2_sum : Summable fun i : ℕ ↦
      m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg measureReal_nonneg (by
        have : 0 ≤ Real.log ((i + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i + 2))
        linarith))
      (fun i ↦ ?_) (hKac1.summable.mul_left 3)
    have h1 : (1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ) ≤ 3 * ((i + 1 : ℕ) : ℝ) := by
      have hlog : Real.log ((i + 2 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((i + 2 : ℕ) : ℝ) by positivity)]
      have h2 : ((i + 2 : ℕ) : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 2 ≤ 2 * (i + 1))
      have h3 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      linarith
    calc m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ))
        ≤ m.real (E_tile i) * (3 * ((i + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 measureReal_nonneg
      _ = 3 * (((i + 1 : ℕ) : ℝ) * m.real (E_tile i)) := by ring
  have hpot_summable : Summable fun i : ℕ ↦
      ∫ x in E_tile i, (∑ r ∈ Finset.range (i + 1), φ (shift (natToInt1 r) x)) ∂m := by
    have h1 : HasSum (fun i : ℕ ↦ ∫ x in B_tile i, φ x ∂m) (∫ x in ⋃ i, B_tile i, φ x ∂m) :=
      hasSum_integral_iUnion hB_meas hB_disj hφ_int.integrableOn
    exact h1.summable.congr hB_int
  have hint_ub : ∫ x, φ x ∂m ≤
      - ∑' i : ℕ, m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ)) := by
    rw [hint_decomp, ← tsum_neg]
    exact hpot_summable.tsum_le_tsum hpot_int_le hlog2_sum.neg
  have htsum_q_eq : ∑' i : ℕ, Real.negMulLog (p i) = ∑' j : ℕ, Real.negMulLog (q j) := by
    rw [← hq_nml_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp [q]
  have htsum_log_eq : c * ∑' j : ℕ, 2 * q j * Real.log j =
      ∑' i : ℕ, 2 * m.real (E_tile i) * Real.log ((i + 1 : ℕ) : ℝ) := by
    have h1 : Summable fun j : ℕ ↦ 2 * q j * Real.log j := by
      simpa [mul_assoc] using hlog_sum.mul_left 2
    rw [← h1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [q, mul_zero, zero_mul, zero_add, ← tsum_mul_left]
    congr 1; ext i; simp only [p]; field_simp [hc_pos.ne']
  have hlog_E_sum : Summable fun i : ℕ ↦ 2 * m.real (E_tile i) * Real.log ((i + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos i)))
      (fun i ↦ ?_) (hKac1.summable.mul_left 2)
    have hlog : Real.log ((i + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (measureReal_nonneg (μ := m) (s := E_tile i)))
    linarith
  have hent_lt : zdMeasureEntropy m <
      c + (∑' i : ℕ, 2 * m.real (E_tile i) * Real.log ((i + 1 : ℕ) : ℝ)) +
        ∑' i : ℕ, m.real (E_tile i) * Real.log (M_bd i) := by
    have h1 := mul_lt_mul_of_pos_left hq_nml_lt hc_pos
    rw [mul_add, mul_one, htsum_log_eq, ← htsum_q_eq] at h1
    linarith
  have hterm_le : ∀ i : ℕ,
      m.real (E_tile i) + 2 * m.real (E_tile i) * Real.log ((i + 1 : ℕ) : ℝ) +
        m.real (E_tile i) * Real.log (M_bd i) -
        β₀ * (m.real (E_tile i) * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ))) ≤
      ((i + 1 : ℕ) : ℝ) * m.real (E_tile i) * oneSidedTopEntropy X0p := by
    intro i
    have hM_le : (M_bd i : ℝ) ≤
        ((Fintype.card A : ℝ) * K) * ((i + 2 : ℕ) : ℝ) ^ Fintype.card A *
          Real.exp (((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p) := by
      have h1 := hKbd (i + 1) (Nat.succ_pos i)
      calc (M_bd i : ℝ) = (Fintype.card A : ℝ) * (oneSidedLanguageCard X0p (i + 1) : ℝ) := by
            simp [M_bd]
        _ ≤ (Fintype.card A : ℝ) *
              (K * ((i + 2 : ℕ) : ℝ) ^ Fintype.card A *
                Real.exp (((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = ((Fintype.card A : ℝ) * K) * ((i + 2 : ℕ) : ℝ) ^ Fintype.card A *
              Real.exp (((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p) := by ring
    have hlogM : Real.log (M_bd i) ≤
        C_log + (Fintype.card A : ℝ) * Real.log ((i + 2 : ℕ) : ℝ) +
          ((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (hM_pos i)) hM_le
      have hi2_pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) := by positivity
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (pow_pos hi2_pos _).ne',
        Real.log_pow, Real.log_exp] at h1
      exact h1
    have hlog_mono : Real.log ((i + 1 : ℕ) : ℝ) ≤ Real.log ((i + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (i + 1))
    have hlog2_nn : 0 ≤ Real.log ((i + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i + 2))
    have hbracket : 1 + 2 * Real.log ((i + 1 : ℕ) : ℝ) + Real.log (M_bd i) -
        β₀ * ((1 : ℝ) / 4 + Real.log ((i + 2 : ℕ) : ℝ)) ≤
        ((i + 1 : ℕ) : ℝ) * oneSidedTopEntropy X0p := by
      dsimp [β₀]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbracket (measureReal_nonneg (μ := m) (s := E_tile i))
    linarith
  have hsum_lhs := ((hc_sum.summable.add hlog_E_sum).add hM_log_sum).sub (hlog2_sum.mul_left β₀)
  have hsum_rhs : Summable fun i : ℕ ↦
      ((i + 1 : ℕ) : ℝ) * m.real (E_tile i) * oneSidedTopEntropy X0p :=
    hKac1.summable.mul_right (oneSidedTopEntropy X0p)
  have htsum_le := hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
  rw [((hc_sum.summable.add hlog_E_sum).add hM_log_sum).tsum_sub (hlog2_sum.mul_left β₀),
    (hc_sum.summable.add hlog_E_sum).tsum_add hM_log_sum,
    hc_sum.summable.tsum_add hlog_E_sum, hc_sum.tsum_eq, tsum_mul_left, tsum_mul_right,
    hKac1.tsum_eq, one_mul] at htsum_le
  have hint_scaled := mul_le_mul_of_nonneg_left hint_ub hβ₀_pos.le
  rw [htop_eq]
  linarith

end FirstReturnTiling

/-! ### 2. Theorem 5.1 (`thm:one_sided_SFT`) -/

section MainTheorem

variable {A : Type*}

/-- **Theorem 5.1 (`thm:one_sided_SFT`)**: Let `X0p ⊆ A^ℕ` be a proper nonempty one-step subshift
of finite type and let `a : ℕ → ℝ` be a decreasing sequence converging to `0` such that
`a j ≥ 1 / j` for all `j ≥ 1`. Then the distance-based potential
`φp := oneSidedPotentialOfSeq X0p a` satisfies:
1. There exists `βc > 0` such that `φp` has a freezing phase transition at `βc` and
   `oneSidedZTA φp = oneSidedMME X0p`.
2. (Repaired final sentence) If `X0p` is the union of its transitive components
   (`sftClassSubshift X0p J` over communicating classes `J` of `essentialMatrix X0p`) and all
   transitive components have the same topological entropy, then `φp` freezes on `X0p`. -/
theorem thm_one_sided_SFT [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hSFT : IsOneStepSFT X0p) (hX₀ : X0p.carrier.Nonempty) (hproper : X0p.carrier ≠ Set.univ)
    {a : ℕ → ℝ} (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0))
    (hge : ∀ j : ℕ, 1 ≤ j → (j : ℝ)⁻¹ ≤ a j) :
    let φp := oneSidedPotentialOfSeq X0p a
    (∃ βc : ℝ, 0 < βc ∧
      HasFreezingPhaseTransitionOneSided φp βc ∧
      oneSidedZTA φp = oneSidedMME X0p) ∧
    ((∀ x ∈ X0p.carrier, ∃ J : Set A,
        Matrix.IsCommunicatingClass (essentialMatrix X0p) J ∧
        x ∈ (sftClassSubshift X0p J).carrier) →
      (∀ J₁ J₂ : Set A,
        Matrix.IsCommunicatingClass (essentialMatrix X0p) J₁ →
        Matrix.IsCommunicatingClass (essentialMatrix X0p) J₂ →
        oneSidedTopEntropy (sftClassSubshift X0p J₁) =
          oneSidedTopEntropy (sftClassSubshift X0p J₂)) →
      FreezesOnOneSided X0p φp) := by
  intro φp
  let X₀ := twoSidedOfOneSidedSubshift X0p
  let φ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ φp (oneSidedProj x)
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    rcases j with _ | j
    · exact le_trans (by positivity) ((hge 1 le_rfl).trans (hanti (Nat.zero_le 1)))
    · exact le_trans (by positivity) (hge (j + 1) (Nat.succ_pos j))
  have hφp_cont : Continuous φp := continuous_oneSidedPotentialOfSeq hanti ha_nonneg htend
  have hφ_cont : Continuous φ := hφp_cont.comp continuous_oneSidedProj
  have hX₀_2 : X₀.carrier.Nonempty := twoSidedOfOneSidedSubshift_nonempty hX₀
  obtain ⟨β₀, hβ₀_pos, hstrict0⟩ := strict_entropy_add_potential_lt_of_measure_zero hSFT hX₀
    hanti htend hge
  -- Extend strict inequality to ALL invariant measures `μ` with `μ X₀ᶜ > 0` via convex splitting
  have hstrict_all : ∀ μ ∈ zdInvariantProb A 1,
      (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrierᶜ ≠ 0 →
      zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
        β₀ * ∫ x, φ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) < zdTopEntropy X₀ := by
    intro μ hμ_inv hcompl_ne
    by_cases hX0_zero : (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrier = 0
    · exact hstrict0 μ hμ_inv hX0_zero
    · have hmeas_X0 : MeasurableSet X₀.carrier := X₀.isClosed.measurableSet
      let t : ℝ := ((μ : Measure _) X₀.carrier).toReal
      have ht_pos : 0 < t := ENNReal.toReal_pos hX0_zero (measure_ne_top _ _)
      have hsum_e : (μ : Measure _) X₀.carrier + (μ : Measure _) X₀.carrierᶜ = 1 := by
        rw [measure_add_measure_compl hmeas_X0, measure_univ]
      have hsum_r : t + ((μ : Measure _) X₀.carrierᶜ).toReal = 1 := by
        have := congrArg ENNReal.toReal hsum_e
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at this
      have hs_pos : 0 < 1 - t := by
        have : 0 < ((μ : Measure _) X₀.carrierᶜ).toReal :=
          ENNReal.toReal_pos hcompl_ne (measure_ne_top _ _)
        linarith
      have ht_coe : ENNReal.ofReal t = (μ : Measure _) X₀.carrier :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      have hs_coe : ENNReal.ofReal (1 - t) = (μ : Measure _) X₀.carrierᶜ := by
        rw [show 1 - t = ((μ : Measure _) X₀.carrierᶜ).toReal by linarith]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      let m₁ : Measure ((Fin 1 → ℤ) → A) :=
        (ENNReal.ofReal t)⁻¹ • (μ : Measure _).restrict X₀.carrier
      let m₂ : Measure ((Fin 1 → ℤ) → A) :=
        (ENNReal.ofReal (1 - t))⁻¹ • (μ : Measure _).restrict X₀.carrierᶜ
      have hm₁_prob : IsProbabilityMeasure m₁ := ⟨by
        simp only [m₁, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← ht_coe]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_ne_top⟩
      have hm₂_prob : IsProbabilityMeasure m₂ := ⟨by
        simp only [m₂, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← hs_coe]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top⟩
      have hshift_pre : ∀ v : Fin 1 → ℤ, shift (A := A) v ⁻¹' X₀.carrier = X₀.carrier := fun v ↦ by
        ext x; simp only [Set.mem_preimage]
        refine ⟨fun h ↦ ?_, fun h ↦ X₀.mapsTo v h⟩
        have hback := X₀.mapsTo (-v) h
        have hcancel : shift (-v) (shift v x) = x := by ext k; simp [shift_apply]
        rwa [hcancel] at hback
      have hm₁_inv : IsZdShiftInvariant m₁ := isZdShiftInvariant_iff.mpr fun v ↦ by
        have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
        refine ⟨hv.measurable, ?_⟩
        ext E hE
        rw [Measure.map_apply hv.measurable hE]
        simp only [m₁, smul_apply, Measure.restrict_apply hE,
          Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
        congr 1
        rw [show shift (A := A) v ⁻¹' E ∩ X₀.carrier = shift (A := A) v ⁻¹' (E ∩ X₀.carrier) by
          rw [Set.preimage_inter, hshift_pre v]]
        exact hv.measure_preimage (hE.inter hmeas_X0).nullMeasurableSet
      have hm₂_inv : IsZdShiftInvariant m₂ := isZdShiftInvariant_iff.mpr fun v ↦ by
        have hv := (isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hμ_inv)) v
        refine ⟨hv.measurable, ?_⟩
        ext E hE
        rw [Measure.map_apply hv.measurable hE]
        simp only [m₂, smul_apply, Measure.restrict_apply hE,
          Measure.restrict_apply (hv.measurable hE), smul_eq_mul]
        congr 1
        rw [show shift (A := A) v ⁻¹' E ∩ X₀.carrierᶜ = shift (A := A) v ⁻¹' (E ∩ X₀.carrierᶜ) by
          rw [Set.preimage_inter, Set.preimage_compl, hshift_pre v]]
        exact hv.measure_preimage (hE.inter hmeas_X0.compl).nullMeasurableSet
      have hcomb : (μ : Measure ((Fin 1 → ℤ) → A)) =
          ENNReal.ofReal t • m₁ + ENNReal.ofReal (1 - t) • m₂ := by
        ext E hE
        simp only [add_apply, m₁, m₂, smul_apply, smul_eq_mul, Measure.restrict_apply hE]
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne'
            ENNReal.ofReal_ne_top, one_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top,
          one_mul, ← Set.sdiff_eq, measure_inter_add_sdiff E hmeas_X0]
      have hent_comb : zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) =
          t * zdMeasureEntropy m₁ + (1 - t) * zdMeasureEntropy m₂ := by
        rw [hcomb]
        exact zdMeasureEntropy_convex_comb (by omega : 0 < 1) hm₁_inv hm₂_inv ht_pos.le
          (by linarith)
      have hint_comb : ∫ x, φ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) =
          t * ∫ x, φ x ∂m₁ + (1 - t) * ∫ x, φ x ∂m₂ := by
        have h1 : Integrable φ (ENNReal.ofReal t • m₁) :=
          (integrable_of_continuous_zd hφ_cont m₁).smul_measure ENNReal.ofReal_ne_top
        have h2 : Integrable φ (ENNReal.ofReal (1 - t) • m₂) :=
          (integrable_of_continuous_zd hφ_cont m₂).smul_measure ENNReal.ofReal_ne_top
        rw [hcomb, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
        simp [ENNReal.toReal_ofReal ht_pos.le, ENNReal.toReal_ofReal hs_pos.le]
      have hm₁_supp : m₁ X₀.carrierᶜ = 0 := by simp [m₁, Measure.restrict_apply hmeas_X0.compl]
      have hm₁_int : ∫ x, φ x ∂m₁ = 0 := by
        rw [integral_congr_ae (show φ =ᵐ[m₁] fun _ ↦ (0 : ℝ) by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hm₁_supp] with x hx
          exact oneSidedPotentialOfSeq_eq_zero_of_mem
            (oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift (not_not.mp hx))), integral_zero]
      have hm₁_le : zdMeasureEntropy m₁ + β₀ * ∫ x, φ x ∂m₁ ≤ zdTopEntropy X₀ := by
        rw [hm₁_int, mul_zero, add_zero]
        exact zdMeasureEntropy_le_zdTopEntropy hX₀_2 hm₁_inv hm₁_supp
      have hm₂_zero : m₂ X₀.carrier = 0 := by simp [m₂, Measure.restrict_apply hmeas_X0]
      have hm₂_lt : zdMeasureEntropy m₂ + β₀ * ∫ x, φ x ∂m₂ < zdTopEntropy X₀ :=
        hstrict0 ⟨m₂, hm₂_prob⟩ (mem_zdInvariantProb_iff.mpr hm₂_inv) hm₂_zero
      rw [hent_comb, hint_comb]
      nlinarith
  -- Apply `prop_special_class_oneSided` to the rescaled potential `ψp = β₀ * φp`
  let ψp : (ℕ → A) → ℝ := fun x ↦ β₀ * φp x
  let ψ : ((Fin 1 → ℤ) → A) → ℝ := fun x ↦ ψp (oneSidedProj x)
  have hψp_cont : Continuous ψp := continuous_const.mul hφp_cont
  have hψ_cont : Continuous ψ := hψp_cont.comp continuous_oneSidedProj
  have hint_zero_on : ∀ {μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)},
      (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrierᶜ = 0 →
        ∫ x, ψ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) = 0 := fun hsupp ↦ by
    rw [integral_congr_ae (show ψ =ᵐ[_] fun _ ↦ (0 : ℝ) by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
      simp [ψ, ψp, φp, oneSidedPotentialOfSeq_eq_zero_of_mem
        (oneSidedProj_mem_of_mem_twoSidedOfOneSidedSubshift (not_not.mp hx))]), integral_zero]
  have hval_le : ∀ μ ∈ zdInvariantProb A 1,
      zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
        ∫ x, ψ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) ≤ zdTopEntropy X₀ := by
    intro μ hμ
    by_cases hsupp : (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrierᶜ = 0
    · rw [hint_zero_on hsupp, add_zero]
      exact zdMeasureEntropy_le_zdTopEntropy hX₀_2 (mem_zdInvariantProb_iff.mp hμ) hsupp
    · have hlt := hstrict_all μ hμ hsupp
      simpa [ψ, ψp, integral_const_mul] using hlt.le
  obtain ⟨μ₀, hμ₀_mme⟩ := zdMME_nonempty hX₀_2
  have hp1 : zdPressureFn ψ 1 = zdTopEntropy X₀ := by
    rw [zdPressureFn_def, show (fun x ↦ (1 : ℝ) * ψ x) = ψ from funext fun _ ↦ one_mul _]
    refine le_antisymm ?_ ?_
    · rw [zdPressure_def]
      refine csSup_le
        ⟨_, ⟨μ₀, (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).1, rfl⟩⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact hval_le μ hμ
    · have h := le_zdPressure hψ_cont
        (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).1
      rwa [hint_zero_on (mem_zdInvariantProbOn_iff.mp (mem_zdMME_iff.mp hμ₀_mme).1).2,
        add_zero, (mem_zdMME_iff.mp hμ₀_mme).2] at h
  have hp1' : zdPressure ψ = zdTopEntropy X₀ := by
    simpa [zdPressureFn_def] using hp1
  have hes1 : zdEquilibriumStates ψ = zdMME X₀ := by
    ext μ; rw [mem_zdEquilibriumStates_iff, mem_zdMME_iff, mem_zdInvariantProbOn_iff, hp1']
    constructor
    · rintro ⟨hμ, heq⟩
      have hsupp : (μ : Measure ((Fin 1 → ℤ) → A)) X₀.carrierᶜ = 0 := by
        by_contra hne
        have hlt := hstrict_all μ hμ hne
        have heq' : zdMeasureEntropy (μ : Measure ((Fin 1 → ℤ) → A)) +
            β₀ * ∫ x, φ x ∂(μ : Measure ((Fin 1 → ℤ) → A)) =
            zdTopEntropy X₀ := by simpa [ψ, ψp, integral_const_mul] using heq
        linarith
      rw [hint_zero_on hsupp, add_zero] at heq
      exact ⟨⟨hμ, hsupp⟩, heq⟩
    · rintro ⟨⟨hμ, hsupp⟩, hent⟩
      exact ⟨hμ, by rw [hint_zero_on hsupp, add_zero, hent]⟩
  obtain ⟨βc', hβc'_mem, hfreeze_ψp, hzta_ψp⟩ := prop_special_class_oneSided hX₀ hproper hψp_cont
    (fun x hx ↦ by simp [ψp, φp, oneSidedPotentialOfSeq_eq_zero_of_mem hx])
    (fun x ↦ mul_nonpos_of_nonneg_of_nonpos hβ₀_pos.le
      (oneSidedPotentialOfSeq_nonpos ha_nonneg x))
    hp1 hes1
  have hfreeze_φp : HasFreezingPhaseTransitionOneSided φp (β₀ * βc') := by
    rw [hasFreezingPhaseTransitionOneSided_iff_zd hφp_cont]
    exact (hasFreezingPhaseTransition_smul hβ₀_pos).mp
      ((hasFreezingPhaseTransitionOneSided_iff_zd hψp_cont βc').mp hfreeze_ψp)
  have hzta_φp : oneSidedZTA φp = oneSidedMME X0p := by
    rw [oneSidedZTA_eq_image hφp_cont, ← zdZeroTempAccum_smul hβ₀_pos,
      ← oneSidedZTA_eq_image hψp_cont, hzta_ψp]
  refine ⟨⟨β₀ * βc', mul_pos hβ₀_pos hβc'_mem.1, hfreeze_φp, hzta_φp⟩, fun hcover hequal ↦ ?_⟩
  refine freezesOnOneSided_iff.mpr ⟨β₀ * βc', freezesOnAtOneSided_iff.mpr ⟨hfreeze_φp, ?_⟩⟩
  rw [hzta_φp]
  exact isSmallestOneSidedSubshiftContainingSupports_mme_of_equal_entropy_components
    hSFT hX₀ hcover hequal

end MainTheorem

end Papers.arxiv_2504_20881
