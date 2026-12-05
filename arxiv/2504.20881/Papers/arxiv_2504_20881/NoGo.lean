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

public import Papers.arxiv_2504_20881.Folklore

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Full Support of Equilibrium States for Summable-Variation Potentials (Section 4.1)

This module formalizes Theorem 4.1 (`nogo-thm`) from Section 4.1 of Chazottes--Kucherenko--Quas
(`arXiv:2504.20881`), together with the Bernoulli thinning, box-editing entropy lower bound,
potential perturbation estimate, and ergodic-box integration helpers shared with
`NoGoTheoremB.lean`.

## Main declarations

* `sum_ite_shiftVar_le`: bounds the weighted variation sum by `var_0(φ) + ∑' k, k^{d-1} var_k(φ)`.
* `tendsto_sub_div_one`: limit `((N - c : ℕ) : ℝ) / N → 1` as `N → ∞`.
* `integral_sum_shift_ergBox`: Birkhoff-sum integral identity over `ergBox d N` for shift-invariant
  probability measures.
* `hasFullSupport_of_mem_zdEquilibriumStates`: Theorem 4.1 (`nogo-thm`) — if a continuous potential
  `φ : A^(ℤ^d) → ℝ` (`d ≥ 1`) satisfies `∑ n^{d-1} var_n(φ) < ∞`, then every equilibrium state
  `μ ∈ ES(φ)` has full support.

## Source correspondence

* Theorem 4.1 (`nogo-thm`) in Section 4.1 of `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Finite Fiber-Partition and Elementary Helpers -/

section Helpers

private def nogoFiber {Z ι : Type*} [Fintype ι] (f : Z → ι) : Finset (Set Z) :=
  @Finset.image ι (Set Z) (Classical.decEq _) (fun a ↦ f ⁻¹' {a}) Finset.univ

private lemma mem_nogoFiber {Z ι : Type*} [Fintype ι] {f : Z → ι} {C : Set Z} :
    C ∈ nogoFiber f ↔ ∃ a : ι, f ⁻¹' {a} = C := by classical simp [nogoFiber]

private lemma isMeasurablePartition_nogoFiber {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {f : Z → ι} (hf : ∀ a : ι, MeasurableSet (f ⁻¹' {a})) :
    IsMeasurablePartition (nogoFiber f) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_nogoFiber.mp hC; exact hf a
  · obtain ⟨a₁, rfl⟩ := mem_nogoFiber.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨a₂, rfl⟩ := mem_nogoFiber.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]; intro z h₁ h₂
    exact hne (congrArg (fun a ↦ f ⁻¹' {a}) (h₁.symm.trans h₂))
  · ext z; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true, mem_nogoFiber]
    exact ⟨f ⁻¹' {f z}, ⟨f z, rfl⟩, rfl⟩

private lemma sum_nogoFiber {Z ι : Type*} [Fintype ι] (f : Z → ι) {g : Set Z → ℝ}
    (hg0 : g ∅ = 0) : ∑ C ∈ nogoFiber f, g C = ∑ a : ι, g (f ⁻¹' {a}) := by
  classical
  rw [show nogoFiber f = Finset.univ.image (fun a ↦ f ⁻¹' {a}) by ext C; simp [mem_nogoFiber]]
  refine (Finset.sum_congr rfl fun C hC ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem _ ha) _)
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC
  by_cases huniq : ∀ a : ι, f ⁻¹' {a} = f ⁻¹' {a₀} → a = a₀
  · rw [show Finset.univ.filter (fun a : ι ↦ f ⁻¹' {a} = f ⁻¹' {a₀}) = {a₀} by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq a, fun h ↦ h ▸ rfl⟩, Finset.sum_singleton]
  · push Not at huniq; obtain ⟨a₁, hpre, hne⟩ := huniq
    have hemp : f ⁻¹' {a₀} = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hz; have h1 : z ∈ f ⁻¹' {a₁} := hpre.symm ▸ hz
      exact hne ((Set.mem_singleton_iff.mp h1).symm.trans hz)
    rw [hemp, hg0, Finset.sum_eq_zero]; intro a ha; rw [(Finset.mem_filter.mp ha).2, hg0]

private lemma partitionJoin_nogoFiber {Z ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : Z → κ) (f : Z → ι) :
    partitionJoin (nogoFiber g) (nogoFiber f) = nogoFiber (fun z ↦ (g z, f z)) := by
  ext C; simp only [mem_partitionJoin, mem_nogoFiber, Prod.exists]; constructor
  · rintro ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, rfl⟩; exact ⟨b, a, by ext z; simp [Prod.ext_iff]⟩
  · rintro ⟨b, a, rfl⟩
    exact ⟨g ⁻¹' {b}, ⟨b, rfl⟩, f ⁻¹' {a}, ⟨a, rfl⟩, by ext z; simp [Prod.ext_iff]⟩

private lemma isPartitionRefinement_nogoFiber_comp {Z ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Z → ι) (h : ι → κ) :
    IsPartitionRefinement (nogoFiber f) (nogoFiber (fun z ↦ h (f z))) := by
  intro C hC; obtain ⟨a, rfl⟩ := mem_nogoFiber.mp hC
  exact ⟨_, mem_nogoFiber.mpr ⟨h a, rfl⟩, fun z hz ↦ by simpa using congrArg h hz⟩

private lemma condSetFamilyEntropy_nogoFiber_pi_le {Z α κ : Type*} [MeasurableSpace Z]
    [DecidableEq α] [Fintype κ] (ρ : Measure Z) [IsFiniteMeasure ρ]
    (f : α → Z → κ) {Q : Finset (Set Z)} (hQ : IsMeasurablePartition Q)
    {S : Finset α} (hf : ∀ u ∈ S, ∀ b, MeasurableSet (f u ⁻¹' {b})) :
    condSetFamilyEntropy ρ (nogoFiber (fun z (u : S) ↦ f u.1 z)) Q ≤
      ∑ u ∈ S, condSetFamilyEntropy ρ (nogoFiber (f u)) Q := by
  have hmPi : ∀ {T : Finset α}, (∀ u ∈ T, ∀ b, MeasurableSet (f u ⁻¹' {b})) →
      ∀ w : T → κ, MeasurableSet ((fun z (u : T) ↦ f u.1 z) ⁻¹' {w}) := fun hT w ↦ by
    rw [show (fun z (u : _) ↦ f u.1 z) ⁻¹' {w} = ⋂ u : _, f u.1 ⁻¹' {w u} by
      ext z; simp [funext_iff]]
    exact MeasurableSet.iInter fun u ↦ hT u.1 u.2 (w u)
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, condSetFamilyEntropy_eq_zero_of_isPartitionRefinement ρ
      (isMeasurablePartition_nogoFiber (hmPi hf))]
    exact fun B _ ↦ ⟨Set.univ, mem_nogoFiber.mpr ⟨fun u ↦ absurd u.2 (Finset.notMem_empty u.1),
      by ext z; simp [funext_iff]⟩, Set.subset_univ B⟩
  | insert a s ha ih =>
    have hins : nogoFiber (fun z (u : ↥(insert a s)) ↦ f u.1 z) =
        partitionJoin (nogoFiber (f a)) (nogoFiber (fun z (u : s) ↦ f u.1 z)) := by
      ext C; simp only [mem_nogoFiber, mem_partitionJoin]; constructor
      · rintro ⟨w, rfl⟩
        refine ⟨f a ⁻¹' {w ⟨a, Finset.mem_insert_self a s⟩}, ⟨_, rfl⟩,
          (fun z (u : s) ↦ f u.1 z) ⁻¹' {fun u ↦ w ⟨u.1, Finset.mem_insert_of_mem u.2⟩},
          ⟨_, rfl⟩, ?_⟩
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        exact ⟨fun ⟨h1, h2⟩ ⟨u, hu⟩ ↦
          (Finset.mem_insert.mp hu).elim (· ▸ h1) fun hus ↦ h2 ⟨u, hus⟩,
          fun h ↦ ⟨h ⟨a, Finset.mem_insert_self a s⟩,
            fun u ↦ h ⟨u.1, Finset.mem_insert_of_mem u.2⟩⟩⟩
      · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
        let w : ↥(insert a s) → κ := fun u ↦
          if h : u.1 = a then x else y ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
        refine ⟨w, ?_⟩; ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff]
        refine ⟨fun h ↦ ⟨by simpa [w] using h ⟨a, Finset.mem_insert_self a s⟩, fun u ↦ by
          have hne : u.1 ≠ a := fun heq ↦ ha (heq ▸ u.2)
          simpa [w, hne] using h ⟨u.1, Finset.mem_insert_of_mem u.2⟩⟩, fun ⟨h1, h2⟩ ⟨u, hu⟩ ↦ by
          by_cases hua : u = a
          · subst hua; simpa [w] using h1
          · simpa [w, hua] using h2 ⟨u, (Finset.mem_insert.mp hu).resolve_left hua⟩⟩
    rw [Finset.sum_insert ha, hins]
    have hPa := isMeasurablePartition_nogoFiber (hf a (Finset.mem_insert_self a s))
    have hfs : ∀ u ∈ s, ∀ b, MeasurableSet (f u ⁻¹' {b}) :=
      fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)
    have hPs := isMeasurablePartition_nogoFiber (hmPi hfs)
    have h1 := setFamilyEntropy_join ρ (hPa.partitionJoin hPs) hQ
    have h2 := setFamilyEntropy_join ρ hPa (hPs.partitionJoin hQ)
    have h3 := setFamilyEntropy_join ρ hPs hQ
    rw [partitionJoin_assoc] at h1
    have h4 := condSetFamilyEntropy_anti_right ρ hPa hQ (hPs.partitionJoin hQ)
      (isPartitionRefinement_partitionJoin_right _ _)
    linarith [ih hfs]

private lemma condSetFamilyEntropy_nogoFiber_le_of_option {Z ι κ : Type*} [MeasurableSpace Z]
    [Fintype ι] [Fintype κ] [Nonempty κ] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {g : Z → κ} (hg : ∀ b, MeasurableSet (g ⁻¹' {b}))
    {f : Z → ι} (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    (h : ι → Option κ) (hdet : ∀ z b, h (f z) = some b → g z = b) :
    condSetFamilyEntropy ρ (nogoFiber g) (nogoFiber f) ≤
      ρ.real {z | h (f z) = none} * Real.log (Fintype.card κ) := by
  classical
  have hPg := isMeasurablePartition_nogoFiber hg
  have hhf : ∀ o : Option κ, MeasurableSet ((fun z ↦ h (f z)) ⁻¹' {o}) := fun o ↦ by
    rw [show (fun z ↦ h (f z)) ⁻¹' {o} =
        ⋃ a ∈ Finset.univ.filter (fun a : ι ↦ h a = o), f ⁻¹' {a} by ext z; simp]
    exact Finset.measurableSet_biUnion _ fun a _ ↦ hf a
  refine (condSetFamilyEntropy_anti_right ρ hPg (isMeasurablePartition_nogoFiber hhf)
    (isMeasurablePartition_nogoFiber hf) (isPartitionRefinement_nogoFiber_comp f h)).trans ?_
  rw [condSetFamilyEntropy_def, sum_nogoFiber (fun z ↦ h (f z)) (by simp)]
  have hinner : ∀ o : Option κ, (∑ C ∈ nogoFiber g, Real.negMulLog
        (ρ.real (C ∩ (fun z ↦ h (f z)) ⁻¹' {o}) / ρ.real ((fun z ↦ h (f z)) ⁻¹' {o}))) =
      ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ (fun z ↦ h (f z)) ⁻¹' {o}) /
        ρ.real ((fun z ↦ h (f z)) ⁻¹' {o})) := fun _ ↦ sum_nogoFiber g (by simp)
  rw [Finset.sum_congr rfl fun o _ ↦ congrArg (ρ.real _ * ·) (hinner o), Fintype.sum_option]
  have hsome : ∑ a : κ, ρ.real ((fun z ↦ h (f z)) ⁻¹' {some a}) *
      ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ (fun z ↦ h (f z)) ⁻¹' {some a}) /
        ρ.real ((fun z ↦ h (f z)) ⁻¹' {some a})) = 0 := Finset.sum_eq_zero fun a _ ↦ by
    by_cases h0 : ρ.real ((fun z ↦ h (f z)) ⁻¹' {some a}) = 0
    · simp [h0]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
      by_cases hab : b = a
      · subst hab
        rw [Set.inter_eq_right.mpr fun z hz ↦ hdet z b hz, div_self h0, Real.negMulLog_one]
      · have hemp : g ⁻¹' {b} ∩ (fun z ↦ h (f z)) ⁻¹' {some a} = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 ↦ hab (h1.symm.trans (hdet z a h2))
        simp [hemp]
  rw [hsome, add_zero]
  set B := (fun z ↦ h (f z)) ⁻¹' {none}
  change ρ.real B * _ ≤ ρ.real B * Real.log (Fintype.card κ)
  by_cases hB0 : ρ.real B = 0
  · simp [hB0]
  · have hBpos : 0 < ρ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
    refine mul_le_mul_of_nonneg_left ?_ hBpos.le
    have hpart : ∑ b : κ, ρ.real (g ⁻¹' {b} ∩ B) = ρ.real B := by
      rw [← sum_nogoFiber g (g := fun C ↦ ρ.real (C ∩ B)) (by simp)]
      exact hPg.sum_measureReal_inter_eq ρ (hhf none)
    have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)
      (p := fun b ↦ ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B) (fun _ _ ↦ inv_nonneg.mpr hc.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (div_nonneg measureReal_nonneg hBpos.le))
    have hsum1 : ∑ b : κ, ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B = 1 := by
      rw [← Finset.sum_div, hpart, div_self hB0]
    have hrhs : Real.negMulLog ((Fintype.card κ : ℝ)⁻¹) =
        (Fintype.card κ : ℝ)⁻¹ * Real.log (Fintype.card κ) := by
      simp only [Real.negMulLog_def, Real.log_inv]; ring
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one, hrhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne',
      one_mul] at hmul

private lemma negMulLog_le_inv_exp' {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ (Real.exp 1)⁻¹ := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.negMulLog_le_one_sub_self (mul_nonneg hexp.le hx)
  rw [Real.negMulLog_mul, show Real.negMulLog (Real.exp 1) = -Real.exp 1 by
    simp [Real.negMulLog_def]] at h1
  rw [← one_div, le_div_iff₀' hexp]; linarith

private lemma nat_pow_sub_pow_le {a b d : ℕ} (hd : 0 < d) (hab : a ≤ b) :
    b ^ d - a ^ d ≤ (b - a) * d * b ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : b ^ (k + 1) - a ^ (k + 1) =
      (b - a) * ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) := by
    zify [hab, Nat.pow_le_pow_left hab (k + 1)]; rw [mul_comm, ← geom_sum₂_mul]; simp
  rw [hsub, Nat.add_sub_cancel]
  have hsum : ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) ≤ (k + 1) * b ^ k :=
    (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)).trans_eq <| by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))],
        Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact (Nat.mul_le_mul_left _ hsum).trans_eq (by ring)

/-- Bounds the truncated weighted variation sum by `var_0(φ) + ∑' k, k^{d-1} var_k(φ)`. -/
lemma sum_ite_shiftVar_le {A : Type*} [Nonempty A] {d : ℕ} {φ : ((Fin d → ℤ) → A) → ℝ}
    (hvar : Summable fun k : ℕ ↦ (k : ℝ) ^ (d - 1) * shiftVar φ k) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (if k = 0 then shiftVar φ 0 else (k : ℝ) ^ (d - 1) * shiftVar φ k) ≤
      shiftVar φ 0 + ∑' k : ℕ, (k : ℝ) ^ (d - 1) * shiftVar φ k := by
  by_cases h0K : 0 ∈ Finset.range K
  · rw [← Finset.add_sum_erase _ _ h0K]; simp only [↓reduceIte]
    have heq : ∑ k ∈ (Finset.range K).erase 0,
        (if k = 0 then shiftVar φ 0 else (k : ℝ) ^ (d - 1) * shiftVar φ k) =
        ∑ k ∈ (Finset.range K).erase 0, (k : ℝ) ^ (d - 1) * shiftVar φ k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [heq]; linarith [hvar.sum_le_tsum ((Finset.range K).erase 0) fun k _ ↦
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (shiftVar_nonneg φ k)]
  · have hK0 : K = 0 := by simpa using h0K
    subst hK0; simp only [Finset.range_zero, Finset.sum_empty]
    have hts : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (d - 1) * shiftVar φ k :=
      tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (shiftVar_nonneg φ k)
    linarith [shiftVar_nonneg φ 0]

/-- Limit `((N - c : ℕ) : ℝ) / N → 1` as `N → ∞`. -/
lemma tendsto_sub_div_one (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N - c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (c : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine h1.congr' (eventually_ge_atTop (c + 1) |>.mono fun N hN ↦ ?_); dsimp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega), sub_div, div_self hN0]

private lemma tendsto_add_div_one (c : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N + c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (c : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine h1.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_); dsimp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_add, add_div, div_self hN0]

/-- Birkhoff-sum integral identity over `ergBox d N` for shift-invariant probability measures. -/
lemma integral_sum_shift_ergBox {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {d : ℕ}
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    {ν : ProbabilityMeasure ((Fin d → ℤ) → A)} (hν : ν ∈ zdInvariantProb A d) (N : ℕ) :
    ∫ x, (∑ j ∈ ergBox d N, φ (shift j x)) ∂(ν : Measure _) =
      (N ^ d : ℝ) * ∫ x, φ x ∂(ν : Measure _) := by
  rw [MeasureTheory.integral_finsetSum (f := fun j x ↦ φ (shift j x)) _ fun j _ ↦
      integrable_of_continuous_zd (hφ.comp (continuous_zdShift j)) _]
  have hterm : ∀ j ∈ ergBox d N,
      ∫ x, φ (shift j x) ∂(ν : Measure _) = ∫ x, φ x ∂(ν : Measure _) := fun j _ ↦ by
    rw [← integral_map (measurable_zdShift j).aemeasurable hφ.measurable.aestronglyMeasurable,
      ((isZdShiftInvariant_iff.mp (mem_zdInvariantProb_iff.mp hν)) j).map_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow]

end Helpers

/-! ### 2. Bernoulli Editing Construction and Theorem 4.1 (`nogo-thm`) -/

section Theorem41

private def bernMeasure (δ : ℝ) : Measure Bool :=
  ENNReal.ofReal δ • Measure.dirac true + ENNReal.ofReal (1 - δ) • Measure.dirac false

private lemma isProbabilityMeasure_bernMeasure {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsProbabilityMeasure (bernMeasure δ) := ⟨by
  simp only [bernMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Product Bernoulli(`δ`) measure on `(Fin d → ℤ) → Bool`. -/
def zdBernMeasure (d : ℕ) (δ : ℝ) : Measure ((Fin d → ℤ) → Bool) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ bernMeasure δ

lemma isProbabilityMeasure_zdBernMeasure {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsProbabilityMeasure (zdBernMeasure d δ) := by
  have := isProbabilityMeasure_bernMeasure h0 h1; unfold zdBernMeasure; infer_instance

private lemma zdBernMeasure_boxCylinder {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (Λ : Finset (Fin d → ℤ)) (w : Λ → Bool) :
    zdBernMeasure d δ (boxCylinder Λ w) =
      ∏ j : Λ, if w j then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ) := by
  have := isProbabilityMeasure_bernMeasure h0 h1
  rw [zdBernMeasure, boxCylinder_eq_set_pi, Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
    ← Finset.prod_coe_sort Λ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [j.2, ↓reduceDIte]
  cases w j <;> simp [bernMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma isZdShiftInvariant_zdBernMeasure {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsZdShiftInvariant (zdBernMeasure d δ) := by
  have := isProbabilityMeasure_bernMeasure h0 h1
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0 h1
  rw [isZdShiftInvariant_iff]; intro v
  refine ⟨measurable_zdShift v, ext_of_generate_finite
    (MeasureTheory.measurableCylinders fun _ : Fin d → ℤ ↦ Bool)
    (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : Fin d → ℤ ↦ Bool)).symm
    MeasureTheory.isPiSystem_measurableCylinders (fun s hs ↦ ?_)
    (by simp [Measure.map_apply (measurable_zdShift v) MeasurableSet.univ])⟩
  obtain ⟨Λ, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders _).mp hs
  have hcm : MeasurableSet (MeasureTheory.cylinder (α := fun _ : Fin d → ℤ ↦ Bool) Λ S) :=
    hS.preimage (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  rw [Measure.map_apply (measurable_zdShift v) hcm]
  let idx : Λ ≃ Λ.image (· + v) :=
    { toFun := fun j ↦ ⟨j.1 + v, Finset.mem_image_of_mem (· + v) j.2⟩
      invFun := fun k ↦ ⟨k.1 - v, by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.2
        rwa [show k.1 - v = j by rw [← hjk, add_sub_cancel_right]]⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }
  let g : (Λ.image (· + v) → Bool) → (Λ → Bool) := fun f j ↦ f (idx j)
  have hpre : shift v ⁻¹' MeasureTheory.cylinder Λ S =
      MeasureTheory.cylinder (Λ.image (· + v)) (g ⁻¹' S) := by
    ext x; simp only [Set.mem_preimage, MeasureTheory.mem_cylinder]
    refine iff_of_eq (congrArg (· ∈ S) ?_)
    ext j; simp [Finset.restrict, shift_apply, g, idx, add_comm]
  have hS' : MeasurableSet (g ⁻¹' S) :=
    hS.preimage (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  rw [hpre, zdBernMeasure, Measure.infinitePi_cylinder (fun _ ↦ bernMeasure δ) hS',
    Measure.infinitePi_cylinder (fun _ ↦ bernMeasure δ) hS]
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Λ ↦ bernMeasure δ) idx.symm
  rw [show g = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Λ ↦ Bool) idx.symm) by
    ext f j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, g, idx]]
  exact hmp.measure_preimage hS.nullMeasurableSet

private lemma setFamilyEntropy_zdBernMeasure_eq {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (Λ : Finset (Fin d → ℤ)) :
    setFamilyEntropy (zdBernMeasure d δ) (boxPartition Bool d Λ) =
      (Λ.card : ℝ) * (Real.negMulLog δ + Real.negMulLog (1 - δ)) := by
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0 h1
  induction Λ using Finset.induction with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, setFamilyEntropy_boxPartition]
    have : Unique ((∅ : Finset (Fin d → ℤ)) → Bool) :=
      ⟨⟨fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)⟩,
        fun f ↦ funext fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)⟩
    rw [Fintype.sum_unique, measureReal_def, zdBernMeasure_boxCylinder h0 h1]; simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      setFamilyEntropy_boxPartition]
    let e : (↥(insert a s) → Bool) ≃ Bool × (s → Bool) :=
      { toFun := fun w ↦ (w ⟨a, Finset.mem_insert_self a s⟩,
          fun j ↦ w ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p j ↦
          if h : j.1 = a then p.1 else p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
        left_inv := fun w ↦ funext fun ⟨j, hj⟩ ↦ by
          by_cases h : j = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨b, w⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          simp [show j ≠ a from fun h ↦ ha (h ▸ hj)]) }
    rw [Fintype.sum_equiv e _ (fun p ↦ Real.negMulLog ((if p.1 then δ else 1 - δ) *
        (zdBernMeasure d δ).real (boxCylinder s p.2)))]
    · rw [Fintype.sum_prod_type]
      have hterm : ∀ b : Bool, ∑ w : s → Bool, Real.negMulLog ((if b then δ else 1 - δ) *
            (zdBernMeasure d δ).real (boxCylinder s w)) =
          Real.negMulLog (if b then δ else 1 - δ) +
            (if b then δ else 1 - δ) *
              setFamilyEntropy (zdBernMeasure d δ) (boxPartition Bool d s) := fun b ↦ by
          simp_rw [Real.negMulLog_mul]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_measureReal_boxCylinder, one_mul, setFamilyEntropy_boxPartition]
      simp_rw [hterm]; rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ih]; ring
    · intro w; congr 1
      rw [measureReal_def, measureReal_def, zdBernMeasure_boxCylinder h0 h1,
        zdBernMeasure_boxCylinder h0 h1]
      let f : (Fin d → ℤ) → ℝ≥0∞ := fun u ↦
        if hu : u ∈ insert a s then
          (if w ⟨u, hu⟩ then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ)) else 1
      have hL : (∏ j : ↥(insert a s),
          if w j then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ)) = ∏ u ∈ insert a s, f u := by
        rw [← Finset.prod_coe_sort (insert a s) f]
        exact Finset.prod_congr rfl fun j _ ↦ by simp only [f, j.2, ↓reduceDIte]
      have hR : (∏ j : s,
          if (e w).2 j then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ)) = ∏ u ∈ s, f u := by
        rw [← Finset.prod_coe_sort s f]
        exact Finset.prod_congr rfl fun j _ ↦ by
          simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte]; rfl
      rw [hL, Finset.prod_insert ha, ← hR, ENNReal.toReal_mul]; congr 1
      simp only [f, e, Finset.mem_insert_self, ↓reduceDIte]
      cases hwa : w ⟨a, Finset.mem_insert_self a s⟩ <;>
        simp [hwa, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

private lemma zdBernMeasure_single_true {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (v : Fin d → ℤ) : (zdBernMeasure d δ) {y | y v = true} = ENNReal.ofReal δ := by
  rw [show {y : (Fin d → ℤ) → Bool | y v = true} = boxCylinder {v} (fun _ ↦ true) by
    ext y; simp [mem_boxCylinder], zdBernMeasure_boxCylinder h0 h1]; simp

lemma zdBernMeasure_exists_true_le {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (S : Finset (Fin d → ℤ)) :
    (zdBernMeasure d δ) {y | ∃ u ∈ S, y u = true} ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal δ := by
  have hsub : {y : (Fin d → ℤ) → Bool | ∃ u ∈ S, y u = true} ⊆ ⋃ u ∈ S, {y | y u = true} :=
    fun y ⟨u, hu, hy⟩ ↦ Set.mem_biUnion hu hy
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_eq ?_
  rw [Finset.sum_congr rfl fun u _ ↦ zdBernMeasure_single_true h0 h1 u,
    Finset.sum_const, nsmul_eq_mul]

private lemma zdBernMeasure_pair_true {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {u v : Fin d → ℤ} (hne : u ≠ v) :
    (zdBernMeasure d δ) {y | y u = true ∧ y v = true} = ENNReal.ofReal (δ ^ 2) := by
  have heq : {y : (Fin d → ℤ) → Bool | y u = true ∧ y v = true} =
      boxCylinder ({u, v} : Finset (Fin d → ℤ)) (fun _ ↦ true) := by
    ext y; simp only [Set.mem_ofPred_eq, mem_boxCylinder, Subtype.forall, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hu, hv⟩ j hj ↦ hj.elim (· ▸ hu) (· ▸ hv), fun h ↦ ⟨h u (.inl rfl), h v (.inr rfl)⟩⟩
  rw [heq, zdBernMeasure_boxCylinder h0 h1]
  simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_pair hne, sq, ENNReal.ofReal_mul h0]

/-- Thinning map `Ψ`: keeps `1`s isolated at `ℓ_∞`-distance at least `n`. -/
def thinBool {d : ℕ} (n : ℕ) (y : (Fin d → ℤ) → Bool) : (Fin d → ℤ) → Bool :=
  fun v ↦ by
    classical exact decide (y v = true ∧ ∀ u ∈ statBox d (n - 1), u ≠ 0 → y (v + u) = false)

lemma thinBool_eq_true_iff {d : ℕ} {n : ℕ} {y : (Fin d → ℤ) → Bool} {v : Fin d → ℤ} :
    thinBool n y v = true ↔
      y v = true ∧ ∀ u ∈ statBox d (n - 1), u ≠ 0 → y (v + u) = false := by
  classical simp [thinBool]

private lemma thinBool_shift {d : ℕ} (n : ℕ) (w : Fin d → ℤ) (y : (Fin d → ℤ) → Bool) :
    thinBool n (shift w y) = shift w (thinBool n y) := by
  ext v; refine Bool.eq_iff_iff.mpr ?_; simp only [shift_apply, thinBool_eq_true_iff, add_assoc]

private lemma measurable_thinBool_apply {d : ℕ} (n : ℕ) (v : Fin d → ℤ) :
    Measurable fun y : (Fin d → ℤ) → Bool ↦ thinBool n y v := by
  refine measurable_to_countable' fun b ↦ ?_
  have hmt : MeasurableSet ((fun y ↦ thinBool n y v) ⁻¹' {true}) := by
    rw [show (fun y ↦ thinBool n y v) ⁻¹' {true} =
        (fun y : (Fin d → ℤ) → Bool ↦ y v) ⁻¹' {true} ∩
          ⋂ u ∈ (statBox d (n - 1)).erase 0, (fun y ↦ y (v + u)) ⁻¹' {false} by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, thinBool_eq_true_iff,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u hu ↦ h2 u hu.2 hu.1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun u hu hu0 ↦ h2 u ⟨hu0, hu⟩⟩⟩]
    exact ((measurable_pi_apply v) .of_discrete).inter
      (Finset.measurableSet_biInter _ fun u _ ↦ (measurable_pi_apply (v + u)) .of_discrete)
  cases b
  · rw [show (fun y ↦ thinBool n y v) ⁻¹' {false} = ((fun y ↦ thinBool n y v) ⁻¹' {true})ᶜ by
      ext y; simp]; exact hmt.compl
  · exact hmt

private lemma measurable_thinBool {d : ℕ} (n : ℕ) : Measurable (thinBool (d := d) n) :=
  Measurable.of_eval fun v ↦ measurable_thinBool_apply n v

private lemma thinBool_unique_ergBox {d : ℕ} {n : ℕ} {y : (Fin d → ℤ) → Bool}
    {v : Fin d → ℤ} {j₁ j₂ : ergBox d n}
    (h1 : thinBool n y (v - j₁.1) = true) (h2 : thinBool n y (v - j₂.1) = true) :
    j₁ = j₂ := by
  have hdiff : (v - j₂.1) - (v - j₁.1) ∈ statBox d (n - 1) := mem_statBox.mpr fun i ↦ by
    have := (mem_ergBox.mp j₁.2) i; have := (mem_ergBox.mp j₂.2) i; simp only [Pi.sub_apply]; omega
  have heq : v - j₁.1 = v - j₂.1 := by
    by_contra hne
    have hf := (thinBool_eq_true_iff.mp h1).2 _ hdiff (sub_ne_zero.mpr (Ne.symm hne))
    rw [add_sub_cancel] at hf; simp [(thinBool_eq_true_iff.mp h2).1] at hf
  apply Subtype.ext; ext i; have := congrFun heq i; simp only [Pi.sub_apply] at this; omega

private lemma setFamilyEntropy_thinBool_ge {d n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1) (N : ℕ) :
    let K : ℝ := ((2 * n : ℕ) ^ d : ℝ)
    (N ^ d : ℝ) * ((1 - K * δ) * Real.negMulLog δ - ((Real.exp 1)⁻¹ + K) * δ) ≤
      setFamilyEntropy ((zdBernMeasure d δ).map (thinBool n))
        (boxPartition Bool d (ergBox d N)) := by
  intro K
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0.le h1
  set ν₀ := zdBernMeasure d δ
  let P₀ := boxPartition Bool d (ergBox d N)
  let P₁ := partitionPreimage (thinBool n) P₀
  have hP₀ : IsMeasurablePartition P₀ := isMeasurablePartition_boxPartition d (ergBox d N)
  have hP₁ : IsMeasurablePartition P₁ := hP₀.partitionPreimage (measurable_thinBool n)
  have hP₁_ent : setFamilyEntropy ν₀ P₁ = setFamilyEntropy (ν₀.map (thinBool n)) P₀ :=
    setFamilyEntropy_preimage ⟨measurable_thinBool n, rfl⟩ hP₀
  have hchain :
      setFamilyEntropy ν₀ P₀ ≤ setFamilyEntropy ν₀ P₁ + condSetFamilyEntropy ν₀ P₀ P₁ := by
    rw [← setFamilyEntropy_join ν₀ hP₀ hP₁]
    exact setFamilyEntropy_mono_of_isPartitionRefinement ν₀ (hP₀.partitionJoin hP₁) hP₀
      (isPartitionRefinement_partitionJoin_left P₀ P₁)
  have hP₀_eq : P₀ = nogoFiber (fun y (v : ergBox d N) ↦ y v.1) := by
    ext C; simp only [P₀, mem_boxPartition, mem_nogoFiber]
    exact exists_congr fun w ↦ by
      rw [show (fun (x : (Fin d → ℤ) → Bool) (j : ergBox d N) ↦ x j.1) ⁻¹' {w} =
        boxCylinder (ergBox d N) w by ext x; simp [funext_iff, mem_boxCylinder], eq_comm]
  have hP₁_eq : P₁ = nogoFiber (fun y (v : ergBox d N) ↦ thinBool n y v.1) := by
    ext C; simp only [P₁, mem_partitionPreimage, P₀, mem_boxPartition, mem_nogoFiber]; constructor
    · rintro ⟨D, ⟨w, hD⟩, rfl⟩
      exact ⟨w, by rw [← hD]; ext y; simp [funext_iff, mem_boxCylinder]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨boxCylinder (ergBox d N) w, ⟨w, rfl⟩, by ext y; simp [funext_iff, mem_boxCylinder]⟩
  have hsite : ∀ v ∈ ergBox d N,
      condSetFamilyEntropy ν₀ (nogoFiber fun y ↦ y v) (nogoFiber fun y ↦ thinBool n y v) ≤
        K * δ * Real.negMulLog δ + ((Real.exp 1)⁻¹ + K) * δ := by
    intro v _
    let D : ((Fin d → ℤ) → Bool) → Bool := fun y ↦ decide (y v ≠ thinBool n y v)
    have hD_true : D ⁻¹' {true} = {y | y v ≠ thinBool n y v} := by ext y; simp [D]
    have hD_meas : ∀ b : Bool, MeasurableSet (D ⁻¹' {b}) := fun b ↦ by
      have hm : MeasurableSet {y : (Fin d → ℤ) → Bool | y v ≠ thinBool n y v} :=
        (measurableSet_eq_fun (measurable_pi_apply v) (measurable_thinBool_apply n v)).compl
      cases b
      · rw [show D ⁻¹' {false} = (D ⁻¹' {true})ᶜ by ext y; simp, hD_true]; exact hm.compl
      · rw [hD_true]; exact hm
    have hPv := isMeasurablePartition_nogoFiber (f := fun y : (Fin d → ℤ) → Bool ↦ y v)
      fun _ ↦ (measurable_pi_apply v) .of_discrete
    have hQv := isMeasurablePartition_nogoFiber (f := fun y : (Fin d → ℤ) → Bool ↦ thinBool n y v)
      fun _ ↦ (measurable_thinBool_apply n v) .of_discrete
    have hDv := isMeasurablePartition_nogoFiber hD_meas
    have href : IsPartitionRefinement
        (partitionJoin (nogoFiber D) (nogoFiber fun y ↦ thinBool n y v))
        (nogoFiber fun y ↦ y v) := by
      intro C hC; obtain ⟨_, ⟨bD, rfl⟩, _, ⟨bT, rfl⟩, rfl⟩ := by
        simpa only [mem_partitionJoin, mem_nogoFiber] using hC
      refine ⟨(fun y ↦ y v) ⁻¹' {xor bT bD}, mem_nogoFiber.mpr ⟨_, rfl⟩, fun y hy ↦ ?_⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, D] at hy ⊢
      cases hbT : thinBool n y v <;> cases bD <;> cases hyv : y v <;> simp_all
    have hle_D : condSetFamilyEntropy ν₀ (nogoFiber fun y ↦ y v)
        (nogoFiber fun y ↦ thinBool n y v) ≤ setFamilyEntropy ν₀ (nogoFiber D) := by
      have h1 := setFamilyEntropy_join ν₀ hPv hQv
      have h3 := setFamilyEntropy_join ν₀ hPv (hDv.partitionJoin hQv)
      have h4 := setFamilyEntropy_join ν₀ hDv hQv
      have h5 := setFamilyEntropy_mono_of_isPartitionRefinement ν₀
        ((hPv.partitionJoin hDv).partitionJoin hQv) (hPv.partitionJoin hQv)
        (by rw [partitionJoin_assoc, partitionJoin_comm (nogoFiber D), ← partitionJoin_assoc]
            exact isPartitionRefinement_partitionJoin_left _ _)
      have h6 := condSetFamilyEntropy_eq_zero_of_isPartitionRefinement ν₀ hPv href
      have h7 := condSetFamilyEntropy_le_setFamilyEntropy ν₀ hDv hQv
      rw [partitionJoin_assoc] at h5; linarith
    set q : ℝ := ν₀.real (D ⁻¹' {true})
    have hq_le : q ≤ K * δ ^ 2 := by
      have hsub : {y : (Fin d → ℤ) → Bool | y v ≠ thinBool n y v} ⊆
          ⋃ u ∈ (statBox d (n - 1)).erase 0, {y | y v = true ∧ y (v + u) = true} := by
        intro y hy; simp only [Set.mem_ofPred_eq] at hy
        by_cases hyv : y v = true
        · have hnt : ¬ thinBool n y v = true := fun ht ↦ hy (hyv.trans ht.symm)
          rw [thinBool_eq_true_iff] at hnt; push Not at hnt
          obtain ⟨u, hu, hu0, hyu⟩ := hnt hyv
          refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hu0, hu⟩) ⟨hyv, ?_⟩
          cases h : y (v + u) <;> simp_all
        · exact absurd ((Bool.eq_false_iff.mpr hyv).trans (Bool.eq_false_iff.mpr fun ht ↦
            hyv (thinBool_eq_true_iff.mp ht).1).symm) hy
      have hm : ν₀ (D ⁻¹' {true}) ≤
          (((statBox d (n - 1)).erase 0).card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2) := by
        rw [hD_true]
        refine ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_eq ?_
        rw [Finset.sum_congr rfl fun u hu ↦ zdBernMeasure_pair_true h0.le h1 fun heq ↦
            (Finset.mem_erase.mp hu).1 (by have := congrArg (· - v) heq.symm; simpa using this),
          Finset.sum_const, nsmul_eq_mul]
      have hr := ENNReal.toReal_mono (by finiteness) hm
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg δ)] at hr
      refine hr.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ))
      dsimp only [K]; exact_mod_cast Finset.card_erase_le.trans <| by
        rw [card_statBox]; exact Nat.pow_le_pow_left (by omega) d
    have hq1 : q ≤ 1 := by simp [q]
    have hD_false : ν₀.real (D ⁻¹' {false}) = 1 - q := by
      have hsum := hDv.sum_measureReal_eq_one ν₀
      rw [sum_nogoFiber D (by simp), Fintype.sum_bool] at hsum; linarith
    have hH_D : setFamilyEntropy ν₀ (nogoFiber D) = Real.negMulLog q + Real.negMulLog (1 - q) := by
      rw [setFamilyEntropy_def, sum_nogoFiber D (by simp), Fintype.sum_bool, hD_false]
    have hq_nml : Real.negMulLog q ≤ K * δ * Real.negMulLog δ + (Real.exp 1)⁻¹ * δ := by
      conv_lhs => rw [show q = δ * (q / δ) from (mul_div_cancel₀ q h0.ne').symm]
      rw [Real.negMulLog_mul]
      have h1' := mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).mpr (by nlinarith : q ≤ (K * δ) * δ))
        (Real.negMulLog_nonneg h0.le h1)
      have hq0 : 0 ≤ q := measureReal_nonneg
      have h2' := mul_le_mul_of_nonneg_left
        (negMulLog_le_inv_exp' (div_nonneg hq0 h0.le)) h0.le
      linarith
    have h1q_nml : Real.negMulLog (1 - q) ≤ K * δ :=
      (by simpa using Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hq1) :
        Real.negMulLog (1 - q) ≤ q).trans
        (hq_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
    linarith
  have hcond : condSetFamilyEntropy ν₀ P₀ P₁ ≤
      (N ^ d : ℝ) * (K * δ * Real.negMulLog δ + ((Real.exp 1)⁻¹ + K) * δ) := by
    rw [hP₀_eq]
    refine (condSetFamilyEntropy_nogoFiber_pi_le ν₀ (fun v y ↦ y v) hP₁
      (fun v _ _ ↦ (measurable_pi_apply v) .of_discrete)).trans ?_
    refine (Finset.sum_le_sum fun v hv ↦ ?_).trans_eq (by
      rw [Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow])
    rw [hP₁_eq]
    exact (condSetFamilyEntropy_anti_right ν₀
      (isMeasurablePartition_nogoFiber fun _ ↦ (measurable_pi_apply v) .of_discrete)
      (isMeasurablePartition_nogoFiber fun _ ↦ (measurable_thinBool_apply n v) .of_discrete)
      (hP₁_eq ▸ hP₁)
      (isPartitionRefinement_nogoFiber_comp (fun y (u : ergBox d N) ↦ thinBool n y u.1)
        fun w ↦ w ⟨v, hv⟩)).trans (hsite v hv)
  have hP₀_ent : setFamilyEntropy ν₀ P₀ =
      (N ^ d : ℝ) * (Real.negMulLog δ + Real.negMulLog (1 - δ)) := by
    simpa [P₀, card_ergBox, Nat.cast_pow] using
      setFamilyEntropy_zdBernMeasure_eq (d := d) h0.le h1 (ergBox d N)
  have h1δ : 0 ≤ Real.negMulLog (1 - δ) := Real.negMulLog_nonneg (sub_nonneg.mpr h1) (by linarith)
  have hNd : (0 : ℝ) ≤ (N ^ d : ℝ) := by positivity
  rw [← hP₁_ent]; nlinarith

/-- Editing map `Ξ₀`: overwrites `x` with `W` at every isolated `1` of `thinBool n y`. -/
def editConfig {A : Type*} {d n : ℕ} (W : ergBox d n → A)
    (p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) : (Fin d → ℤ) → A :=
  fun v ↦ if h : ∃ j : ergBox d n, thinBool n p.2 (v - j.1) = true then W h.choose else p.1 v

private lemma editConfig_eq_W {A : Type*} {d n : ℕ} {W : ergBox d n → A}
    {x : (Fin d → ℤ) → A} {y : (Fin d → ℤ) → Bool} {v : Fin d → ℤ} {j : ergBox d n}
    (hj : thinBool n y (v - j.1) = true) : editConfig W (x, y) v = W j := by
  have hex : ∃ k : ergBox d n, thinBool n y (v - k.1) = true := ⟨j, hj⟩
  simp only [editConfig, hex, ↓reduceDIte]
  exact congrArg W (thinBool_unique_ergBox hex.choose_spec hj)

lemma editConfig_eq_orig {A : Type*} {d n : ℕ} {W : ergBox d n → A}
    {x : (Fin d → ℤ) → A} {y : (Fin d → ℤ) → Bool} {v : Fin d → ℤ}
    (hnone : ∀ j : ergBox d n, thinBool n y (v - j.1) = false) :
    editConfig W (x, y) v = x v := by
  have hnot : ¬ ∃ j : ergBox d n, thinBool n y (v - j.1) = true := by
    rintro ⟨j, hj⟩; rw [hnone j] at hj; cases hj
  simp [editConfig, hnot]

private lemma editConfig_shift {A : Type*} {d n : ℕ} (W : ergBox d n → A)
    (w : Fin d → ℤ) (x : (Fin d → ℤ) → A) (y : (Fin d → ℤ) → Bool) :
    editConfig W (shift w x, shift w y) = shift w (editConfig W (x, y)) := by
  ext v; simp only [shift_apply]
  by_cases h : ∃ j : ergBox d n, thinBool n y (w + v - j.1) = true
  · obtain ⟨j, hj⟩ := h
    rw [editConfig_eq_W (by rw [thinBool_shift, shift_apply, ← add_sub_assoc]; exact hj),
      editConfig_eq_W hj]
  · push Not at h
    have h1 : ∀ j : ergBox d n, thinBool n y (w + v - j.1) = false := fun j ↦
      Bool.eq_false_iff.mpr (h j)
    rw [editConfig_eq_orig (fun j ↦ by
      rw [thinBool_shift, shift_apply, ← add_sub_assoc]; exact h1 j),
      editConfig_eq_orig h1, shift_apply]

lemma measurable_editConfig {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {d n : ℕ} (W : ergBox d n → A) :
    Measurable (editConfig W) := by
  classical
  refine Measurable.of_eval fun v ↦ measurable_to_countable' fun a ↦ ?_
  let Ej : ergBox d n → Set (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) :=
    fun j ↦ (fun p ↦ thinBool n p.2 (v - j.1)) ⁻¹' {true}
  have hEj : ∀ j : ergBox d n, MeasurableSet (Ej j) := fun j ↦
    ((measurable_thinBool_apply n (v - j.1)).comp measurable_snd) .of_discrete
  have hpre : (fun p ↦ editConfig W p v) ⁻¹' {a} =
      (⋃ j : ergBox d n, if W j = a then Ej j else ∅) ∪
        ((⋃ j : ergBox d n, Ej j)ᶜ ∩ ((fun p ↦ p.1 v) ⁻¹' {a})) := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Ej]
    by_cases h : ∃ j : ergBox d n, thinBool n y (v - j.1) = true
    · obtain ⟨j, hj⟩ := h; rw [editConfig_eq_W hj]
      refine ⟨fun hWa ↦ Or.inl ⟨j, by simp [hWa, hj]⟩, ?_⟩
      rintro (⟨k, hk⟩ | ⟨hno, _⟩)
      · by_cases hWk : W k = a
        · simp only [hWk, ↓reduceIte] at hk; rw [thinBool_unique_ergBox hj hk, hWk]
        · simp [hWk] at hk
      · exact absurd ⟨j, hj⟩ hno
    · push Not at h
      rw [editConfig_eq_orig fun j ↦ Bool.eq_false_iff.mpr (h j)]
      refine ⟨fun hxa ↦ Or.inr ⟨by push Not; exact h, hxa⟩, ?_⟩
      rintro (⟨k, hk⟩ | ⟨_, hxa⟩)
      · by_cases hWk : W k = a
        · simp only [hWk, ↓reduceIte] at hk; exact absurd hk (h k)
        · simp [hWk] at hk
      · exact hxa
  rw [hpre]
  exact (MeasurableSet.iUnion fun j ↦ by
      split_ifs
      · exact hEj j
      · exact .empty).union
    ((MeasurableSet.iUnion hEj).compl.inter
      (((measurable_pi_apply v).comp measurable_fst) .of_discrete))

lemma zdMeasureEntropy_edit_ge {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ] (hμ : IsZdShiftInvariant μ)
    {W : ergBox d n → A} (hW : μ (boxCylinder (ergBox d n) W) = 0)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    let K : ℝ := ((2 * n : ℕ) ^ d : ℝ)
    let μt : Measure ((Fin d → ℤ) → A) := (μ.prod (zdBernMeasure d δ)).map (editConfig W)
    IsProbabilityMeasure μt ∧ IsZdShiftInvariant μt ∧
      zdMeasureEntropy μ + (1 - K * δ) * Real.negMulLog δ -
          (((Real.exp 1)⁻¹ + K) + K * Real.log 2 +
            (n ^ d : ℝ) * Real.log (Fintype.card A)) * δ ≤
        zdMeasureEntropy μt := by
  intro K μt
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0.le h1
  set ν₀ := zdBernMeasure d δ; set ρ := μ.prod ν₀
  have hprob_μt : IsProbabilityMeasure μt :=
    (Measure.isProbabilityMeasure_map_iff (measurable_editConfig W).aemeasurable).mpr inferInstance
  have hinv_μt : IsZdShiftInvariant μt := by
    rw [isZdShiftInvariant_iff]; intro w
    have hmp := ((isZdShiftInvariant_iff.mp hμ) w).prod
      ((isZdShiftInvariant_iff.mp (isZdShiftInvariant_zdBernMeasure h0.le h1)) w)
    refine ⟨measurable_zdShift w, ?_⟩
    rw [Measure.map_map (measurable_zdShift w) (measurable_editConfig W),
      show shift w ∘ editConfig W = editConfig W ∘ Prod.map (shift w) (shift w) from
        funext fun ⟨x, y⟩ ↦ (editConfig_shift W w x y).symm,
      ← Measure.map_map (measurable_editConfig W) hmp.measurable, hmp.map_eq]
  refine ⟨hprob_μt, hinv_μt, ?_⟩
  let C : ℝ := ((Real.exp 1)⁻¹ + K) + K * Real.log 2 + (n ^ d : ℝ) * Real.log (Fintype.card A)
  have hbox : ∀ N ≥ n,
      setFamilyEntropy μ (boxPartition A d (ergBox d N)) / (N ^ d : ℝ) +
          (1 - K * δ) * Real.negMulLog δ - C * δ -
          (1 - (((N - (n - 1) : ℕ) : ℝ) / (N : ℝ)) ^ d) * Real.log (Fintype.card A) ≤
        (((N + n : ℕ) : ℝ) / (N : ℝ)) ^ d *
          (setFamilyEntropy μt (boxPartition A d (ergBox d (N + n))) /
            (((N + n : ℕ) ^ d : ℝ))) := by
    intro N hN
    set M := N + n
    have hNd_pos : (0 : ℝ) < (N ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hMd_pos : (0 : ℝ) < ((M : ℕ) ^ d : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) d
    let fX : (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) → (ergBox d N → A) := fun p v ↦ p.1 v.1
    let fY : (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) → (ergBox d N → Bool) :=
      fun p v ↦ thinBool n p.2 v.1
    let fZ : (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) → (ergBox d M → A) :=
      fun p v ↦ editConfig W p v.1
    let PX := nogoFiber fX; let PY := nogoFiber fY; let PZ := nogoFiber fZ
    have hfX_m : ∀ w, MeasurableSet (fX ⁻¹' {w}) := fun w ↦ by
      rw [show fX ⁻¹' {w} = boxCylinder (ergBox d N) w ×ˢ Set.univ by
        ext ⟨x, y⟩; simp [fX, funext_iff, mem_boxCylinder]]
      exact (measurableSet_boxCylinder _ _).prod .univ
    have hfY_m : ∀ w, MeasurableSet (fY ⁻¹' {w}) := fun w ↦ by
      rw [show fY ⁻¹' {w} = Set.univ ×ˢ (thinBool n ⁻¹' boxCylinder (ergBox d N) w) by
        ext ⟨x, y⟩; simp [fY, funext_iff, mem_boxCylinder]]
      exact MeasurableSet.univ.prod
        ((measurableSet_boxCylinder _ _).preimage (measurable_thinBool n))
    have hfZ_m : ∀ w, MeasurableSet (fZ ⁻¹' {w}) := fun w ↦ by
      rw [show fZ ⁻¹' {w} = editConfig W ⁻¹' boxCylinder (ergBox d M) w by
        ext p; simp [fZ, funext_iff, mem_boxCylinder]]
      exact (measurableSet_boxCylinder _ _).preimage (measurable_editConfig W)
    have hPX := isMeasurablePartition_nogoFiber hfX_m
    have hPY := isMeasurablePartition_nogoFiber hfY_m
    have hPZ := isMeasurablePartition_nogoFiber hfZ_m
    have hPZ_ent : setFamilyEntropy ρ PZ = setFamilyEntropy μt (boxPartition A d (ergBox d M)) := by
      have hpre : PZ = partitionPreimage (editConfig W) (boxPartition A d (ergBox d M)) := by
        ext S; simp only [PZ, mem_nogoFiber, mem_partitionPreimage, mem_boxPartition]; constructor
        · rintro ⟨w, rfl⟩
          exact ⟨boxCylinder (ergBox d M) w, ⟨w, rfl⟩,
            by ext p; simp [fZ, funext_iff, mem_boxCylinder]⟩
        · rintro ⟨D, ⟨w, hD⟩, rfl⟩
          exact ⟨w, by rw [← hD]; ext p; simp [fZ, funext_iff, mem_boxCylinder]⟩
      rw [hpre, setFamilyEntropy_preimage ⟨measurable_editConfig W, rfl⟩
        (isMeasurablePartition_boxPartition d (ergBox d M))]
    have hprod : setFamilyEntropy ρ (partitionJoin PX PY) =
        setFamilyEntropy μ (boxPartition A d (ergBox d N)) +
          setFamilyEntropy (ν₀.map (thinBool n)) (boxPartition Bool d (ergBox d N)) := by
      have : IsProbabilityMeasure (ν₀.map (thinBool n)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_thinBool n).aemeasurable).mpr
          inferInstance
      rw [partitionJoin_nogoFiber, setFamilyEntropy_def, sum_nogoFiber _ (by simp),
        Fintype.sum_prod_type]
      have hmp : ∀ (wX : ergBox d N → A) (wY : ergBox d N → Bool),
          ρ.real ((fun p ↦ (fX p, fY p)) ⁻¹' {(wX, wY)}) =
            μ.real (boxCylinder (ergBox d N) wX) *
              (ν₀.map (thinBool n)).real (boxCylinder (ergBox d N) wY) := fun wX wY ↦ by
        rw [show (fun p ↦ (fX p, fY p)) ⁻¹' {(wX, wY)} =
            boxCylinder (ergBox d N) wX ×ˢ (thinBool n ⁻¹' boxCylinder (ergBox d N) wY) by
          ext ⟨x, y⟩; simp [fX, fY, Prod.ext_iff, funext_iff, mem_boxCylinder],
          measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
          ENNReal.toReal_mul,
          Measure.map_apply (measurable_thinBool n) (measurableSet_boxCylinder _ _)]
      simp_rw [hmp, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_measureReal_boxCylinder, one_mul, setFamilyEntropy_boxPartition]
      rw [← Finset.sum_mul, sum_measureReal_boxCylinder, one_mul]
    have hchain : setFamilyEntropy ρ (partitionJoin PX PY) ≤
        setFamilyEntropy ρ PZ + condSetFamilyEntropy ρ PY PZ +
          condSetFamilyEntropy ρ PX (partitionJoin PY PZ) := by
      have h1 := setFamilyEntropy_mono_of_isPartitionRefinement ρ
        ((hPX.partitionJoin hPY).partitionJoin hPZ) (hPX.partitionJoin hPY)
        (isPartitionRefinement_partitionJoin_left _ _)
      have h3 := setFamilyEntropy_join ρ hPX (hPY.partitionJoin hPZ)
      have h4 := setFamilyEntropy_join ρ hPY hPZ
      rw [partitionJoin_assoc] at h1; linarith
    have hPY_cond : condSetFamilyEntropy ρ PY PZ ≤ (N ^ d : ℝ) * (K * δ * Real.log 2) := by
      refine (condSetFamilyEntropy_nogoFiber_pi_le ρ (fun v p ↦ thinBool n p.2 v) hPZ
        (fun v _ _ ↦ ((measurable_thinBool_apply n v).comp measurable_snd) .of_discrete)).trans ?_
      refine (Finset.sum_le_sum fun v hv ↦ ?_).trans_eq (by
        rw [Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow])
      have hvj : ∀ j : ergBox d n, v + j.1 ∈ ergBox d M := fun j ↦ mem_ergBox.mpr fun i ↦ by
        have := (mem_ergBox.mp hv) i; have := (mem_ergBox.mp j.2) i
        simp only [Pi.add_apply, M]; omega
      let gZ : (ergBox d M → A) → Option Bool := fun z ↦
        by classical exact if ∀ j : ergBox d n, z ⟨v + j.1, hvj j⟩ = W j then none else some false
      have hle1 := condSetFamilyEntropy_nogoFiber_le_of_option ρ
        (fun _ ↦ ((measurable_thinBool_apply n v).comp measurable_snd) .of_discrete)
        hfZ_m gZ fun p b hb ↦ by
          classical dsimp only [gZ, fZ] at hb
          by_cases hall : ∀ j : ergBox d n, editConfig W p (v + j.1) = W j
          · simp [hall] at hb
          · simp only [hall, ↓reduceIte, Option.some.injEq] at hb; subst hb
            exact Bool.eq_false_iff.mpr fun ht ↦ hall fun j ↦
              editConfig_eq_W (by rwa [add_sub_cancel_right])
      rw [Fintype.card_bool, Nat.cast_ofNat] at hle1
      have hsub : {p | gZ (fZ p) = none} ⊆
          ((shift v ⁻¹' boxCylinder (ergBox d n) W) ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {y | ∃ u ∈ (statBox d (n - 1)).image (v + ·), y u = true}) := by
        intro ⟨x, y⟩ hxy
        have hall : ∀ j : ergBox d n, editConfig W (x, y) (v + j.1) = W j := by
          classical
          dsimp only [Set.mem_ofPred_eq, gZ, fZ] at hxy
          by_contra hnot; simp only [hnot, ↓reduceIte, reduceCtorEq] at hxy
        by_cases h1' : ∃ u ∈ statBox d (n - 1), y (v + u) = true
        · obtain ⟨u, hu, hyu⟩ := h1'
          exact Or.inr ⟨trivial, v + u, Finset.mem_image_of_mem _ hu, hyu⟩
        · push Not at h1'; refine Or.inl ⟨mem_boxCylinder.mpr fun j ↦ ?_, trivial⟩
          have hW_eq := hall j
          have hno : ∀ k : ergBox d n, thinBool n y (v + j.1 - k.1) = false := fun k ↦ by
            have hjk : j.1 - k.1 ∈ statBox d (n - 1) := mem_statBox.mpr fun i ↦ by
              have := (mem_ergBox.mp j.2) i; have := (mem_ergBox.mp k.2) i
              simp only [Pi.sub_apply]; omega
            exact Bool.eq_false_iff.mpr fun ht ↦ h1' _ hjk (by
              rw [show v + (j.1 - k.1) = v + j.1 - k.1 by abel]
              exact (thinBool_eq_true_iff.mp ht).1)
          rw [editConfig_eq_orig hno] at hW_eq; simpa [shift_apply] using hW_eq
      have hρ_le : ρ {p | gZ (fZ p) = none} ≤
          ((statBox d (n - 1)).card : ℝ≥0∞) * ENNReal.ofReal δ := by
        have hnull : ρ ((shift v ⁻¹' boxCylinder (ergBox d n) W) ×ˢ Set.univ) = 0 := by
          rw [Measure.prod_prod, ((isZdShiftInvariant_iff.mp hμ) v).measure_preimage
            (measurableSet_boxCylinder _ _).nullMeasurableSet, hW, zero_mul]
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [hnull, zero_add, Measure.prod_prod, measure_univ, one_mul]
        exact (zdBernMeasure_exists_true_le h0.le h1 _).trans_eq (by
          rw [Finset.card_image_of_injective _ (add_right_injective v)])
      have hρ_real : ρ.real {p | gZ (fZ p) = none} ≤ K * δ := by
        have hr := ENNReal.toReal_mono (by finiteness) hρ_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0.le] at hr
        refine hr.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
        rw [card_statBox]; dsimp only [K]; exact_mod_cast Nat.pow_le_pow_left (by omega) d
      exact hle1.trans (mul_le_mul_of_nonneg_right hρ_real (Real.log_nonneg (by norm_num)))
    have hPX_cond : condSetFamilyEntropy ρ PX (partitionJoin PY PZ) ≤
        (N ^ d : ℝ) * ((n ^ d : ℝ) * δ * Real.log (Fintype.card A)) +
          ((N ^ d - (N - (n - 1)) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) := by
      refine (condSetFamilyEntropy_nogoFiber_pi_le ρ (fun v p ↦ p.1 v) (hPY.partitionJoin hPZ)
        (fun v _ _ ↦ ((measurable_pi_apply v).comp measurable_fst) .of_discrete)).trans ?_
      let inner : Finset (Fin d → ℤ) :=
        (ergBox d (N - (n - 1))).image (· + fun _ ↦ ((n - 1 : ℕ) : ℤ))
      have hinner_sub : inner ⊆ ergBox d N := fun v hv ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact mem_ergBox.mpr fun i ↦ by
          have := (mem_ergBox.mp hu) i; simp only [Pi.add_apply]; omega
      rw [← Finset.sum_sdiff hinner_sub, add_comm]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_sum
            (g := fun _ ↦ (n ^ d : ℝ) * δ * Real.log (Fintype.card A)) fun v hv ↦ ?_).trans ?_
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          set v' : Fin d → ℤ := u + fun _ ↦ ((n - 1 : ℕ) : ℤ)
          have hv'_M : v' ∈ ergBox d M :=
            ergBox_mono (by omega) (hinner_sub (Finset.mem_image_of_mem _ hu))
          have hv'_sub : ∀ j : ergBox d n, v' - j.1 ∈ ergBox d N := fun j ↦
            mem_ergBox.mpr fun i ↦ by
              have := (mem_ergBox.mp hu) i; have := (mem_ergBox.mp j.2) i
              simp only [v', Pi.sub_apply, Pi.add_apply]; omega
          let gYZ : (ergBox d N → Bool) × (ergBox d M → A) → Option A := fun q ↦ by
            classical
            exact if ∃ j : ergBox d n, q.1 ⟨v' - j.1, hv'_sub j⟩ = true then none
              else some (q.2 ⟨v', hv'_M⟩)
          have hfYZ_m : ∀ q, MeasurableSet ((fun p ↦ (fY p, fZ p)) ⁻¹' {q}) := fun ⟨q1, q2⟩ ↦ by
            rw [show (fun p ↦ (fY p, fZ p)) ⁻¹' {(q1, q2)} = (fY ⁻¹' {q1}) ∩ (fZ ⁻¹' {q2}) by
              ext p; simp [Prod.ext_iff]]
            exact (hfY_m q1).inter (hfZ_m q2)
          rw [partitionJoin_nogoFiber]
          have hle1 := condSetFamilyEntropy_nogoFiber_le_of_option ρ
            (fun _ ↦ ((measurable_pi_apply v').comp measurable_fst) .of_discrete)
            hfYZ_m gYZ fun p a ha ↦ by
              classical dsimp only [gYZ, fY, fZ] at ha
              by_cases hex : ∃ j : ergBox d n, thinBool n p.2 (v' - j.1) = true
              · simp [hex] at ha
              · simp only [hex, ↓reduceIte, Option.some.injEq] at ha; subst ha; push Not at hex
                exact (editConfig_eq_orig fun j ↦ Bool.eq_false_iff.mpr (hex j)).symm
          have hsub : {p | gYZ (fY p, fZ p) = none} ⊆
              Set.univ ×ˢ {y | ∃ u ∈ (ergBox d n).image (v' - ·), y u = true} := by
            intro ⟨x, y⟩ hxy; classical dsimp only [Set.mem_ofPred_eq, gYZ, fY] at hxy
            have hex : ∃ j : ergBox d n, thinBool n y (v' - j.1) = true := by
              by_contra hnot; simp only [hnot, ↓reduceIte, reduceCtorEq] at hxy
            obtain ⟨j, hj⟩ := hex
            exact ⟨trivial, v' - j.1, Finset.mem_image_of_mem _ j.2,
              (thinBool_eq_true_iff.mp hj).1⟩
          have hρ_le : ρ {p | gYZ (fY p, fZ p) = none} ≤ (n ^ d : ℝ≥0∞) * ENNReal.ofReal δ := by
            refine (measure_mono hsub).trans ?_
            rw [Measure.prod_prod, measure_univ, one_mul]
            exact (zdBernMeasure_exists_true_le h0.le h1 _).trans_eq (by
              rw [Finset.card_image_of_injective _ sub_right_injective, card_ergBox, Nat.cast_pow])
          have hr : ρ.real {p | gYZ (fY p, fZ p) = none} ≤ (n ^ d : ℝ) * δ := by
            have := ENNReal.toReal_mono (by finiteness) hρ_le
            rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
              ENNReal.toReal_ofReal h0.le] at this
          exact hle1.trans (mul_le_mul_of_nonneg_right hr
            (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)))
        · rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)))
          exact_mod_cast (Finset.card_le_card hinner_sub).trans_eq (card_ergBox d N)
      · refine (Finset.sum_le_sum
            (g := fun _ ↦ Real.log (Fintype.card A)) fun v _ ↦ ?_).trans_eq ?_
        · have hPxv := isMeasurablePartition_nogoFiber
            (f := fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦ p.1 v)
            fun _ ↦ ((measurable_pi_apply v).comp measurable_fst) .of_discrete
          refine (condSetFamilyEntropy_le_setFamilyEntropy ρ hPxv (hPY.partitionJoin hPZ)).trans
            ((setFamilyEntropy_le_log_card ρ hPxv).trans (Real.log_le_log
              (Nat.cast_pos.mpr hPxv.nonempty.card_pos) ?_))
          classical exact_mod_cast (show (nogoFiber
              fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦ p.1 v).card ≤ Fintype.card A from
            Finset.card_image_le.trans_eq Finset.card_univ)
        · rw [Finset.sum_const, Finset.card_sdiff_of_subset hinner_sub, card_ergBox,
            Finset.card_image_of_injective _ (add_left_injective _), card_ergBox, nsmul_eq_mul]
    have hthin := setFamilyEntropy_thinBool_ge (d := d) hn h0 h1 N
    have hcomb : setFamilyEntropy μ (boxPartition A d (ergBox d N)) +
        (N ^ d : ℝ) * ((1 - K * δ) * Real.negMulLog δ - C * δ) -
        ((N ^ d - (N - (n - 1)) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) ≤
        setFamilyEntropy μt (boxPartition A d (ergBox d M)) := by
      dsimp only [C, K] at hthin hPY_cond hPX_cond ⊢; linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hNd_pos.le
    have hrem : ((N ^ d - (N - (n - 1)) ^ d : ℕ) : ℝ) * Real.log (Fintype.card A) / (N ^ d : ℝ) =
        (1 - (((N - (n - 1) : ℕ) : ℝ) / (N : ℝ)) ^ d) * Real.log (Fintype.card A) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) d), Nat.cast_pow, Nat.cast_pow,
        div_pow]; field_simp [hNd_pos.ne']
    have hrhs : setFamilyEntropy μt (boxPartition A d (ergBox d M)) / (N ^ d : ℝ) =
        (((M : ℕ) : ℝ) / (N : ℝ)) ^ d *
          (setFamilyEntropy μt (boxPartition A d (ergBox d M)) / ((M : ℕ) ^ d : ℝ)) := by
      rw [div_pow]; field_simp [hNd_pos.ne', hMd_pos.ne']
    rw [sub_div, add_div, hrem, mul_div_cancel_left₀ _ hNd_pos.ne', hrhs] at hdiv; linarith
  have hL : Tendsto (fun N : ℕ ↦
      setFamilyEntropy μ (boxPartition A d (ergBox d N)) / (N ^ d : ℝ) +
          (1 - K * δ) * Real.negMulLog δ - C * δ -
          (1 - (((N - (n - 1) : ℕ) : ℝ) / (N : ℝ)) ^ d) * Real.log (Fintype.card A))
      atTop (𝓝 (zdMeasureEntropy μ + (1 - K * δ) * Real.negMulLog δ - C * δ)) := by
    simpa using (((tendsto_boxEntropy_div_zdMeasureEntropy hμ).add_const _).sub_const _).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_sub_div_one (n - 1)).pow d)).mul_const _)
  have hR : Tendsto (fun N : ℕ ↦ (((N + n : ℕ) : ℝ) / (N : ℝ)) ^ d *
        (setFamilyEntropy μt (boxPartition A d (ergBox d (N + n))) / (((N + n : ℕ) ^ d : ℝ))))
      atTop (𝓝 (zdMeasureEntropy μt)) := by
    simpa using ((tendsto_add_div_one n).pow d).mul
      ((tendsto_boxEntropy_div_zdMeasureEntropy hinv_μt).comp (tendsto_add_atTop_nat n))
  exact le_of_tendsto_of_tendsto hL hR (eventually_ge_atTop n |>.mono hbox)

private lemma abs_integral_edit_sub_le {A : Type*} [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun k : ℕ ↦ (k : ℝ) ^ (d - 1) * shiftVar φ k)
    (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ]
    (W : ergBox d n → A) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    let Mφ : ℝ := ‖BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩‖
    let Cφ : ℝ := 2 * Mφ * ((2 * n : ℕ) ^ d : ℝ) +
      2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) *
        (shiftVar φ 0 + ∑' k : ℕ, (k : ℝ) ^ (d - 1) * shiftVar φ k)
    |∫ x, φ x ∂((μ.prod (zdBernMeasure d δ)).map (editConfig W)) - ∫ x, φ x ∂μ| ≤ Cφ * δ := by
  intro Mφ Cφ
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0 h1
  set ν₀ := zdBernMeasure d δ; set ρ := μ.prod ν₀
  have hφ_bdd : ∀ x, |φ x| ≤ Mφ := fun x ↦ by
    simpa [Mφ, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩) x
  have hint_Z : Integrable (fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦
      φ (editConfig W p)) ρ :=
    Integrable.of_bound (hφ.measurable.comp (measurable_editConfig W)).aestronglyMeasurable Mφ
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd _)
  have hint_X : Integrable (fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦ φ p.1) ρ :=
    Integrable.of_bound (hφ.measurable.comp measurable_fst).aestronglyMeasurable Mφ
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd _)
  have habs_int : |∫ x, φ x ∂(ρ.map (editConfig W)) - ∫ x, φ x ∂μ| ≤
      ∫ p, |φ (editConfig W p) - φ p.1| ∂ρ := by
    rw [integral_map (measurable_editConfig W).aemeasurable hφ.measurable.aestronglyMeasurable,
      show ∫ x, φ x ∂μ = ∫ p, φ p.1 ∂ρ by
        rw [← integral_map measurable_fst.aemeasurable hφ.measurable.aestronglyMeasurable,
          MeasureTheory.measurePreserving_fst.map_eq],
      ← integral_sub hint_Z hint_X]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun p ↦ φ (editConfig W p) - φ p.1)
  let B : ℕ → Set ((Fin d → ℤ) → Bool) := fun k ↦ {y | ∃ u ∈ statBox d (k + (n - 1)), y u = true}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    rw [show B k = ⋃ u ∈ statBox d (k + (n - 1)),
      (fun y : (Fin d → ℤ) → Bool ↦ y u) ⁻¹' {true} by ext y; simp [B]]
    exact Finset.measurableSet_biUnion _ fun u _ ↦ (measurable_pi_apply u) .of_discrete
  have hnotB : ∀ k (x : (Fin d → ℤ) → A) (y : (Fin d → ℤ) → Bool),
      y ∉ B k → |φ (editConfig W (x, y)) - φ x| ≤ shiftVar φ k := fun k x y hy ↦
    abs_sub_le_shiftVar hφ fun v hv ↦ editConfig_eq_orig fun j ↦
      Bool.eq_false_iff.mpr fun ht ↦ hy ⟨v - j.1, mem_statBox.mpr fun i ↦ by
        have := (mem_statBox.mp hv) i; have := (mem_ergBox.mp j.2) i
        simp only [Pi.sub_apply]; omega, (thinBool_eq_true_iff.mp ht).1⟩
  have hB0_real : ν₀.real (B 0) ≤ ((2 * n : ℕ) ^ d : ℝ) * δ := by
    have hm : ν₀ (B 0) ≤ ((statBox d (n - 1)).card : ℝ≥0∞) * ENNReal.ofReal δ := by
      simpa [B] using zdBernMeasure_exists_true_le h0 h1 (statBox d (n - 1))
    have hr := ENNReal.toReal_mono (by finiteness) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0] at hr
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ h0)
    rw [card_statBox]; exact_mod_cast Nat.pow_le_pow_left (by omega) d
  have hBdiff : ∀ k : ℕ, ν₀.real (B (k + 1) \ B k) ≤
      (2 * (d : ℝ) * ((2 * (k + n) + 1 : ℕ) ^ (d - 1) : ℝ)) * δ := fun k ↦ by
    have hsub : B (k + 1) \ B k ⊆
        {y | ∃ u ∈ statBox d (k + n) \ statBox d (k + (n - 1)), y u = true} := by
      rintro y ⟨⟨u, hu, hy⟩, hnot⟩
      exact ⟨u, Finset.mem_sdiff.mpr
        ⟨by rwa [show k + 1 + (n - 1) = k + n by omega] at hu, fun hm ↦ hnot ⟨u, hm, hy⟩⟩, hy⟩
    have hr := ENNReal.toReal_mono (by finiteness)
      ((measure_mono hsub).trans (zdBernMeasure_exists_true_le h0 h1 _))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0] at hr
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ h0)
    rw [Finset.card_sdiff_of_subset (statBox_mono (by omega)), card_statBox, card_statBox]
    exact_mod_cast (by
      simpa [show 2 * (k + n) + 1 - (2 * (k + (n - 1)) + 1) = 2 by omega] using
        nat_pow_sub_pow_le hd (a := 2 * (k + (n - 1)) + 1) (b := 2 * (k + n) + 1) (by omega) :
      (2 * (k + n) + 1) ^ d - (2 * (k + (n - 1)) + 1) ^ d ≤ 2 * d * (2 * (k + n) + 1) ^ (d - 1))
  have htrunc : ∀ K : ℕ, ∫ p, |φ (editConfig W p) - φ p.1| ∂ρ ≤ Cφ * δ + shiftVar φ K := by
    intro K
    let indS (S : Set ((Fin d → ℤ) → Bool)) (c : ℝ) :
        (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) → ℝ :=
      (Set.univ ×ˢ S).indicator (fun _ ↦ c)
    have hpt : ∀ p, |φ (editConfig W p) - φ p.1| ≤
        indS (B 0) (2 * Mφ) p + (∑ k ∈ Finset.range K, indS (B (k + 1) \ B k) (shiftVar φ k) p) +
          indS (B K)ᶜ (shiftVar φ K) p := fun ⟨x, y⟩ ↦ by
      have hnn : ∀ S c, 0 ≤ c → 0 ≤ indS S c (x, y) := fun S c hc ↦
        Set.indicator_nonneg (fun _ _ ↦ hc) _
      have hs_nn : 0 ≤ ∑ k ∈ Finset.range K, indS (B (k + 1) \ B k) (shiftVar φ k) (x, y) :=
        Finset.sum_nonneg fun k _ ↦ hnn _ _ (shiftVar_nonneg φ k)
      by_cases hy0 : y ∈ B 0
      · have h1' : indS (B 0) (2 * Mφ) (x, y) = 2 * Mφ :=
          Set.indicator_of_mem (Set.mk_mem_prod trivial hy0) _
        have h2M : |φ (editConfig W (x, y)) - φ x| ≤ 2 * Mφ := by
          linarith [abs_sub (φ (editConfig W (x, y))) (φ x), hφ_bdd (editConfig W (x, y)), hφ_bdd x]
        linarith [hnn (B K)ᶜ (shiftVar φ K) (shiftVar_nonneg φ K)]
      · by_cases hyK : y ∈ B K
        · have hex : ∃ m, y ∈ B m := ⟨K, hyK⟩
          set m := Nat.find hex
          have hm_spec : y ∈ B m := Nat.find_spec hex
          have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hy0 (hm0 ▸ hm_spec)
          have hk_lt : m - 1 < K := by have := Nat.find_min' hex hyK; omega
          have hy_nk : y ∉ B (m - 1) := Nat.find_min hex (by omega)
          have hy_k1 : y ∈ B (m - 1 + 1) := by rwa [Nat.sub_add_cancel hm_pos]
          have hterm := Finset.single_le_sum (fun j _ ↦ hnn (B (j + 1) \ B j) (shiftVar φ j)
            (shiftVar_nonneg φ j)) (Finset.mem_range.mpr hk_lt)
          have hmem : (x, y) ∈ Set.univ ×ˢ (B (m - 1 + 1) \ B (m - 1)) := ⟨trivial, hy_k1, hy_nk⟩
          rw [show indS (B (m - 1 + 1) \ B (m - 1)) (shiftVar φ (m - 1)) (x, y) =
              shiftVar φ (m - 1) from Set.indicator_of_mem hmem _] at hterm
          linarith [hnotB (m - 1) x y hy_nk, hnn (B 0) (2 * Mφ) (by positivity),
            hnn (B K)ᶜ (shiftVar φ K) (shiftVar_nonneg φ K)]
        · have h1' : indS (B K)ᶜ (shiftVar φ K) (x, y) = shiftVar φ K :=
            Set.indicator_of_mem (Set.mk_mem_prod trivial hyK) _
          linarith [hnotB K x y hyK, hnn (B 0) (2 * Mφ) (by positivity)]
    have hind : ∀ S (hS : MeasurableSet S) c, Integrable (indS S c) ρ ∧
        ∫ p, indS S c p ∂ρ = ν₀.real S * c := fun S hS c ↦
      ⟨(integrable_const c).indicator (MeasurableSet.univ.prod hS), by
        rw [integral_indicator_const c (MeasurableSet.univ.prod hS), smul_eq_mul, measureReal_def,
          Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]⟩
    have hsum_i : Integrable (fun p ↦
        ∑ k ∈ Finset.range K, indS (B (k + 1) \ B k) (shiftVar φ k) p) ρ :=
      integrable_finsetSum _ fun k _ ↦ (hind _ ((hB_meas (k + 1)).diff (hB_meas k)) _).1
    have hadd1 : Integrable (fun p ↦ indS (B 0) (2 * Mφ) p +
        ∑ k ∈ Finset.range K, indS (B (k + 1) \ B k) (shiftVar φ k) p) ρ :=
      (hind _ (hB_meas 0) _).1.add hsum_i
    have hmono := integral_mono (f := fun p ↦ |φ (editConfig W p) - φ p.1|)
      (g := fun p ↦ (indS (B 0) (2 * Mφ) p +
        ∑ k ∈ Finset.range K, indS (B (k + 1) \ B k) (shiftVar φ k) p) +
        indS (B K)ᶜ (shiftVar φ K) p)
      (hint_Z.sub hint_X).abs (hadd1.add (hind _ (hB_meas K).compl _).1) hpt
    rw [integral_add hadd1 (hind _ (hB_meas K).compl _).1,
      integral_add (hind _ (hB_meas 0) _).1 hsum_i,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        (hind _ ((hB_meas (k + 1)).diff (hB_meas k)) _).1,
      (hind _ (hB_meas 0) _).2, (hind _ (hB_meas K).compl _).2,
      Finset.sum_congr rfl fun k _ ↦ (hind _ ((hB_meas (k + 1)).diff (hB_meas k)) _).2] at hmono
    have htail : ∑ k ∈ Finset.range K, ν₀.real (B (k + 1) \ B k) * shiftVar φ k ≤
        2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) *
          (shiftVar φ 0 + ∑' k : ℕ, (k : ℝ) ^ (d - 1) * shiftVar φ k) * δ := by
      have hterm : ∀ k ∈ Finset.range K, ν₀.real (B (k + 1) \ B k) * shiftVar φ k ≤
          (2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) * δ) *
            (if k = 0 then shiftVar φ 0 else (k : ℝ) ^ (d - 1) * shiftVar φ k) := fun k _ ↦ by
        have h1' := mul_le_mul_of_nonneg_right (hBdiff k) (shiftVar_nonneg φ k)
        rcases k with _ | m
        · simp only [↓reduceIte, zero_add] at h1' ⊢
          have hp : ((2 * n + 1 : ℕ) ^ (d - 1) : ℝ) ≤ ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_left (by omega) (d - 1)
          have hnn : 0 ≤ 2 * (d : ℝ) * δ * shiftVar φ 0 :=
            mul_nonneg (mul_nonneg (by positivity) h0) (shiftVar_nonneg φ 0)
          nlinarith
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hp : ((2 * (m + 1 + n) + 1 : ℕ) ^ (d - 1) : ℝ) ≤
              ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
            have := Nat.pow_le_pow_left (show 2 * (m + 1 + n) + 1 ≤ (2 * n + 3) * (m + 1) by
              nlinarith) (d - 1)
            rw [Nat.mul_pow] at this; exact_mod_cast this
          have hnn : 0 ≤ 2 * (d : ℝ) * δ * shiftVar φ (m + 1) :=
            mul_nonneg (mul_nonneg (by positivity) h0) (shiftVar_nonneg φ (m + 1))
          nlinarith
      calc ∑ k ∈ Finset.range K, ν₀.real (B (k + 1) \ B k) * shiftVar φ k
          ≤ (2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) * δ) * ∑ k ∈ Finset.range K,
              (if k = 0 then shiftVar φ 0 else (k : ℝ) ^ (d - 1) * shiftVar φ k) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left (sum_ite_shiftVar_le hvar K) (by positivity :
              0 ≤ 2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) * δ)
            linarith
    have hBK : ν₀.real (B K)ᶜ * shiftVar φ K ≤ shiftVar φ K := by
      have h1' : ν₀.real (B K)ᶜ ≤ 1 := by simp
      nlinarith [shiftVar_nonneg φ K]
    have hB0' : ν₀.real (B 0) * (2 * Mφ) ≤ 2 * Mφ * ((2 * n : ℕ) ^ d : ℝ) * δ := by
      have hM0 : 0 ≤ 2 * Mφ := by positivity
      nlinarith
    dsimp only [Cφ]; linarith
  have hvar_zero : Tendsto (fun K : ℕ ↦ shiftVar φ K) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k ↦ shiftVar_nonneg φ k)
      (eventually_ge_atTop 1 |>.mono fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hk)
        nlinarith [shiftVar_nonneg φ k]) hvar.tendsto_atTop_zero
  have hlim := (tendsto_const_nhds (x := Cφ * δ)).add hvar_zero
  rw [add_zero] at hlim
  exact habs_int.trans (ge_of_tendsto hlim (Eventually.of_forall htrunc))

/-- **Theorem 4.1 (`nogo-thm`)**: if `d ≥ 1` and `φ : A^(ℤ^d) → ℝ` is continuous with
`∑ n^{d-1} var_n(φ) < ∞`, then every equilibrium state `μ ∈ ES(φ)` has full support. -/
theorem hasFullSupport_of_mem_zdEquilibriumStates {A : Type*} [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} (hd : 0 < d) {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ)
    (hvar : Summable fun n : ℕ ↦ (n : ℝ) ^ (d - 1) * shiftVar φ n)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)} (hμ : μ ∈ zdEquilibriumStates φ) :
    HasFullSupport (μ : Measure ((Fin d → ℤ) → A)) := by
  have hμ_inv : IsZdShiftInvariant (μ : Measure ((Fin d → ℤ) → A)) :=
    mem_zdInvariantProb_iff.mp (mem_zdEquilibriumStates_iff.mp hμ).1
  rw [hasFullSupport_iff]; intro Λ w; by_contra hnotpos
  have hzero : (μ : Measure _) (boxCylinder Λ w) = 0 := le_antisymm (le_of_not_gt hnotpos) zero_le
  let M : ℕ := max 1 (Λ.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs)
  let n : ℕ := 2 * M + 1; have hn : 1 ≤ n := by omega
  let sVec : Fin d → ℤ := fun _ ↦ (M : ℤ)
  have hΛ_sub : ∀ v ∈ Λ, v + sVec ∈ ergBox d n := fun v hv ↦ mem_ergBox.mpr fun i ↦ by
    have h1 : (v i).natAbs ≤ M :=
      ((Finset.le_sup (f := fun j : Fin d ↦ (v j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun u ↦ Finset.univ.sup fun j : Fin d ↦ (u j).natAbs) hv)).trans
        (le_max_right _ _)
    have habs : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
    simp only [sVec, Pi.add_apply, n]; omega
  classical
  let W : ergBox d n → A := fun j ↦
    if h : j.1 - sVec ∈ Λ then w ⟨j.1 - sVec, h⟩ else Classical.arbitrary A
  have hW_null : (μ : Measure _) (boxCylinder (ergBox d n) W) = 0 := by
    have hpre : shift (-sVec) ⁻¹' boxCylinder (ergBox d n) W ⊆ boxCylinder Λ w := fun x hx ↦
      mem_boxCylinder.mpr fun v ↦ by
        have h1 := mem_boxCylinder.mp hx ⟨v.1 + sVec, hΛ_sub v.1 v.2⟩
        simp only [shift_apply, show (-sVec) + (v.1 + sVec) = v.1 by abel, W,
          add_sub_cancel_right, v.2, ↓reduceDIte] at h1; exact h1
    rw [← ((isZdShiftInvariant_iff.mp hμ_inv) (-sVec)).measure_preimage
      (measurableSet_boxCylinder (ergBox d n) W).nullMeasurableSet]
    exact measure_mono_null hpre hzero
  let K : ℝ := ((2 * n : ℕ) ^ d : ℝ); have hK0 : 0 ≤ K := by positivity
  let Mφ : ℝ := ‖BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩‖
  let C_ent : ℝ := ((Real.exp 1)⁻¹ + K) + K * Real.log 2 + (n ^ d : ℝ) * Real.log (Fintype.card A)
  let C_pot : ℝ := 2 * Mφ * K + 2 * (d : ℝ) * ((2 * n + 3 : ℕ) ^ (d - 1) : ℝ) *
    (shiftVar φ 0 + ∑' k : ℕ, (k : ℝ) ^ (d - 1) * shiftVar φ k)
  let C_tot : ℝ := max 0 (C_ent + C_pot)
  let δ : ℝ := min (1 / (2 * K + 2)) (Real.exp (-(2 * C_tot + 2)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.exp_pos _)
  have hδ_half : K * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0).trans
    (by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  have hlog_δ : 2 * C_tot + 2 ≤ -Real.log δ := by
    have := Real.log_le_log hδ_pos (min_le_right _ _); rw [Real.log_exp] at this; linarith
  obtain ⟨hprob_μt, hinv_μt, hent_ge⟩ := zdMeasureEntropy_edit_ge hn hμ_inv hW_null hδ_pos hδ_one
  have hpot_le := abs_integral_edit_sub_le hd hn hφ hvar (μ : Measure _) W hδ_pos.le hδ_one
  let μt : ProbabilityMeasure ((Fin d → ℤ) → A) :=
    ⟨((μ : Measure _).prod (zdBernMeasure d δ)).map (editConfig W), hprob_μt⟩
  have hμt_mem : μt ∈ zdInvariantProb A d := mem_zdInvariantProb_iff.mpr hinv_μt
  have hle_P := le_zdPressure hφ hμt_mem
  have heq_P := (mem_zdEquilibriumStates_iff.mp hμ).2
  have hnml_ge : (1 / 2 : ℝ) * (δ * (2 * C_tot + 2)) ≤ (1 - K * δ) * Real.negMulLog δ := by
    have h1 : δ * (2 * C_tot + 2) ≤ Real.negMulLog δ := by rw [Real.negMulLog_def]; nlinarith
    nlinarith [Real.negMulLog_nonneg hδ_pos.le hδ_one]
  have hpot_ge : ∫ x, φ x ∂(μ : Measure _) - C_pot * δ ≤ ∫ x, φ x ∂(μt : Measure _) := by
    have h1 := (abs_le.mp hpot_le).1
    simp only [C_pot, Mφ, K, μt, ProbabilityMeasure.coe_mk] at h1 ⊢; linarith
  have hC_le : C_ent + C_pot ≤ C_tot := le_max_right _ _
  simp only [C_ent, K, μt, ProbabilityMeasure.coe_mk] at hent_ge hC_le hle_P hpot_ge ⊢; nlinarith

end Theorem41

end Papers.arxiv_2504_20881
