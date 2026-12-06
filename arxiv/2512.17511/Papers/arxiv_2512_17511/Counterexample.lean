module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.Sufficiency

import Mathlib.Tactic.FinCases

/-!
# Counterexample to Theorem 4.3(2) and Proposition 4.5 Equality

This module constructs an explicit 3-state (`Fin 3`), 2-action (`Fin 2`), 2-criterion (`d = 2`)
uniformly `Δ`-absorbing Markov decision process `ceMDP` satisfying every standing and local
hypothesis of Dufour–Prieto-Rumeau 2025 (`arXiv:2512.17511`, `New-arXiv2.tex`), and proves:
1. `isUniformlyAbsorbing_ceMDP`: `ceMDP` is uniformly `Δ`-absorbing (`Δ = {2}`, absorption occurs
   almost surely within at most 2 steps under every policy `π ∈ Π`);
2. `not_finite_face_equivalence_part2`: the order-2 mixture
   `μ = (1/2) μ_{φ₀} + (1/2) μ_{φ₁} ∈ 𝒪_{𝔽₂}` generates a face `ℱ(μ)` of dimension `2 > 1`,
   refuting Theorem 4.3, item 2;
3. `not_optimal_order_equality`: for target reward vector `α = (1/2, 1/2) ∈ ℛ(Π)`, the constrained
   occupancy set `𝒪(r, α)` is the singleton `{μ}` with `p* = min_{ν ∈ 𝒪(r, α)} dim 𝒱(ν) = 2`
   (`p* + 1 = 3`), yet `μ ∈ 𝔽₂` achieves `ℛ(μ) = α` with mixture order `2 < 3`, refuting the
   equality in Proposition 4.5.

## Main declarations

- `Papers.arxiv_2512_17511.ceMDP`: 3-state, 2-action, 2-criterion uniformly `Δ`-absorbing MDP.
- `Papers.arxiv_2512_17511.isUniformlyAbsorbing_ceMDP`: proof that `ceMDP` is uniformly
  `Δ`-absorbing (and non-vacuous).
- `Papers.arxiv_2512_17511.not_finite_face_equivalence_part2`: formal refutation of
  Theorem 4.3(2).
- `Papers.arxiv_2512_17511.not_optimal_order_equality`: formal refutation of Proposition 4.5
  equality.

## Source correspondence

- Section 4 (Theorem 4.3(2) and Proposition 4.5): counterexample documented in
  `## Formalization Notes` of `README.md`.
-/

public section

open AffineSubspace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_17511

section CounterexampleModel

/-- Transition law `Q(· | x, a)` on `Fin 3` for the 3-state counterexample (`0, 1` transient,
`2` absorbing). -/
noncomputable def ceTransFun (p : Fin 3 × Fin 2) : Measure (Fin 3) :=
  match p.1 with
  | 0 => (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  | 1 => Measure.dirac 2
  | 2 => Measure.dirac 2

/-- Transition Markov kernel `Q` for `ceMDP`. -/
noncomputable def ceTransKernel : Kernel (Fin 3 × Fin 2) (Fin 3) :=
  Kernel.ofFunOfCountable ceTransFun

lemma isMarkovKernel_ceTransKernel : IsMarkovKernel ceTransKernel := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rcases p with ⟨x, a⟩
  fin_cases x <;>
    simp [ceTransKernel, Kernel.ofFunOfCountable, Kernel.coe_mk, ceTransFun, add_apply,
      smul_apply, smul_eq_mul, one_div, ENNReal.inv_two_add_inv_two]

/-- Bounded `2`-dimensional reward function `r : Fin 3 × Fin 2 → ℝ²` with
`r(0, a) = (a, 0)`, `r(1, a) = (0, 2a)`, and `r(2, a) = (0, 0)`. -/
def ceReward (p : Fin 3 × Fin 2) : Fin 2 → ℝ :=
  ![if p.1 = 0 ∧ p.2 = 1 then 1 else 0, if p.1 = 1 ∧ p.2 = 1 then 2 else 0]

/-- The 3-state, 2-action, 2-criterion uniformly `Δ`-absorbing control model `ceMDP`. -/
noncomputable def ceMDP : AbsorbingMDP (Fin 3) (Fin 2) 2 where
  admissible := Set.univ
  measurableSet_admissible := MeasurableSet.univ
  exists_measurable_selector := ⟨fun _ ↦ 0, measurable_const, fun _ ↦ mem_univ _⟩
  transition := ceTransKernel
  isMarkovKernel_transition := isMarkovKernel_ceTransKernel
  initial := Measure.dirac 0
  isProbabilityMeasure_initial := inferInstance
  reward := ceReward
  measurable_reward := Measurable.of_discrete
  bounded_reward := ⟨2, fun p ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rcases p with ⟨x, a⟩
    fin_cases x <;> fin_cases a <;> fin_cases i <;> simp [ceReward]⟩
  absorbingSet := {2}
  measurableSet_absorbingSet := measurableSet_singleton 2
  transition_absorbingSet_of_mem x hx a := by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [ceTransKernel, Kernel.ofFunOfCountable, Kernel.coe_mk, ceTransFun]
  reward_of_mem_absorbingSet x hx a := by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    ext i
    fin_cases i <;> simp [ceReward]

lemma strategicMeasure_ceMDP_two_ne_two (π : Policy ceMDP) :
    strategicMeasure ceMDP π {ω : ℕ → Fin 3 × Fin 2 | (ω 2).1 ≠ 2} = 0 := by
  have hcomp : {ω : ℕ → Fin 3 × Fin 2 | (ω 2).1 ≠ 2} =
      (fun ω : ℕ → Fin 3 × Fin 2 ↦ (frestrictLe 1 ω, ω 2)) ⁻¹'
        (Set.univ ×ˢ {p : Fin 3 × Fin 2 | p.1 ≠ 2}) := by
    ext ω; simp
  rw [hcomp, ← Measure.map_apply (by fun_prop)
      (MeasurableSet.univ.prod (MeasurableSet.of_discrete)),
    strategicMeasure_map_frestrictLe_succ,
    Measure.compProd_apply (MeasurableSet.univ.prod (MeasurableSet.of_discrete))]
  have hstep : ∀ w : (i : Finset.Iic 1) → Fin 3 × Fin 2,
      stepKernel ceMDP π 1 w (Prod.mk w ⁻¹' (Set.univ ×ˢ {p : Fin 3 × Fin 2 | p.1 ≠ 2})) =
        if (w ⟨1, Finset.mem_Iic.mpr le_rfl⟩).1 = 0 then (1 / 2 : ℝ≥0∞) else 0 := by
    intro w
    have hpre : Prod.mk w ⁻¹' (Set.univ ×ˢ {p : Fin 3 × Fin 2 | p.1 ≠ 2}) =
        {p : Fin 3 × Fin 2 | p.1 ≠ 2} := by ext p; simp
    rw [hpre, stepKernel_def, Kernel.compProd_apply MeasurableSet.of_discrete]
    have hslice : ∀ x' : Fin 3,
        (((π.kernel 2).comap (fun p : ((i : Finset.Iic 1) → Fin 3 × Fin 2) × Fin 3 ↦
            prefixToHistory 1 p.1 p.2) (measurable_prefixToHistory 1)) (w, x'))
          (Prod.mk x' ⁻¹' {p : Fin 3 × Fin 2 | p.1 ≠ 2}) =
          if x' = 2 then 0 else 1 := by
      intro x'
      fin_cases x'
      · have hpre0 : Prod.mk (0 : Fin 3) ⁻¹' {p : Fin 3 × Fin 2 | p.1 ≠ 2} = Set.univ := by
          ext a; simp
        simp [hpre0, measure_univ]
      · have hpre1 : Prod.mk (1 : Fin 3) ⁻¹' {p : Fin 3 × Fin 2 | p.1 ≠ 2} = Set.univ := by
          ext a; simp
        simp [hpre1, measure_univ]
      · have hpre2 : Prod.mk (2 : Fin 3) ⁻¹' {p : Fin 3 × Fin 2 | p.1 ≠ 2} = ∅ := by
          ext a; simp
        simp [hpre2]
    simp_rw [hslice]
    simp only [Kernel.comap_apply, ceMDP, ceTransKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
    rcases hlast : w ⟨1, Finset.mem_Iic.mpr le_rfl⟩ with ⟨x₁, a₁⟩
    fin_cases x₁
    · simp [ceTransFun, lintegral_add_measure, lintegral_smul_measure, one_div]
    · simp [ceTransFun]
    · simp [ceTransFun]
  simp_rw [hstep]
  have h1_null :
      ((strategicMeasure ceMDP π).map (frestrictLe 1))
        {w : (i : Finset.Iic 1) → Fin 3 × Fin 2 |
          (w ⟨1, Finset.mem_Iic.mpr le_rfl⟩).1 = 0} = 0 := by
    rw [Measure.map_apply (measurable_frestrictLe 1) MeasurableSet.of_discrete]
    have hcomp1 : (frestrictLe 1) ⁻¹'
          {w : (i : Finset.Iic 1) → Fin 3 × Fin 2 |
            (w ⟨1, Finset.mem_Iic.mpr le_rfl⟩).1 = 0} =
        (fun ω : ℕ → Fin 3 × Fin 2 ↦ (frestrictLe 0 ω, ω 1)) ⁻¹'
          (Set.univ ×ˢ {p : Fin 3 × Fin 2 | p.1 = 0}) := by
      ext ω; simp [frestrictLe_apply]
    rw [hcomp1, ← Measure.map_apply (by fun_prop)
        (MeasurableSet.univ.prod MeasurableSet.of_discrete),
      strategicMeasure_map_frestrictLe_succ,
      Measure.compProd_apply (MeasurableSet.univ.prod MeasurableSet.of_discrete)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hpre_w : Prod.mk w ⁻¹' (Set.univ ×ˢ {p : Fin 3 × Fin 2 | p.1 = 0}) =
        {p : Fin 3 × Fin 2 | p.1 = 0} := by ext p; simp
    rw [hpre_w, stepKernel_def, Kernel.compProd_apply MeasurableSet.of_discrete,
      lintegral_fintype, Fin.sum_univ_three]
    have hpre1 : Prod.mk (1 : Fin 3) ⁻¹' {p : Fin 3 × Fin 2 | p.1 = 0} = ∅ := by ext a; simp
    have hpre2 : Prod.mk (2 : Fin 3) ⁻¹' {p : Fin 3 × Fin 2 | p.1 = 0} = ∅ := by ext a; simp
    simp only [hpre1, hpre2, measure_empty, zero_mul, add_zero]
    rcases h0 : w ⟨0, Finset.mem_Iic.mpr le_rfl⟩ with ⟨x₀, a₀⟩
    fin_cases x₀ <;>
      simp [h0, ceMDP, ceTransKernel, Kernel.ofFunOfCountable, Kernel.coe_mk, ceTransFun]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  change ∀ᵐ w ∂((strategicMeasure ceMDP π).map (frestrictLe 1)),
    (if (w ⟨1, Finset.mem_Iic.mpr le_rfl⟩).1 = 0 then (1 / 2 : ℝ≥0∞) else 0) = 0
  rw [ae_iff]
  convert h1_null using 2
  ext w
  simp only [mem_ofPred_eq, ite_eq_right_iff, Classical.not_imp]
  exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, by simp⟩⟩

lemma strategicMeasure_ceMDP_absorbingTime_gt_ge_two (π : Policy ceMDP) {t : ℕ} (ht : 2 ≤ t) :
    strategicMeasure ceMDP π {ω : ℕ → Fin 3 × Fin 2 | (t : ℕ∞) < absorbingTime ceMDP ω} = 0 := by
  have hsub : {ω : ℕ → Fin 3 × Fin 2 | (t : ℕ∞) < absorbingTime ceMDP ω} ⊆
      {ω : ℕ → Fin 3 × Fin 2 | (ω 2).1 ≠ 2} := by
    intro ω hω
    rw [mem_ofPred_eq, natCast_lt_absorbingTime_iff] at hω
    have h2 := hω 2 ht
    simpa [ceMDP] using h2
  exact le_antisymm ((measure_mono hsub).trans (strategicMeasure_ceMDP_two_ne_two π).le) bot_le

/-- `ceMDP` is uniformly `Δ`-absorbing: every trajectory hits `Δ = {2}` by time `2` almost
surely under every policy `π ∈ Π`. -/
theorem isUniformlyAbsorbing_ceMDP : IsUniformlyAbsorbing ceMDP := by
  refine ⟨fun π ↦ ?_, ?_⟩
  · have hsplit : (∑' t : ℕ, strategicMeasure ceMDP π
        {ω | (t : ℕ∞) < absorbingTime ceMDP ω}) =
        (∑ t ∈ Finset.range 2, strategicMeasure ceMDP π
          {ω | (t : ℕ∞) < absorbingTime ceMDP ω}) +
        (∑' t : ℕ, strategicMeasure ceMDP π
          {ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω}) := by
      simp_rw [Nat.add_comm 2]
      exact (Summable.sum_add_tsum_nat_add' (k := 2) CompleteLattice.summable).symm
    rw [hsplit]
    have htail : (∑' t : ℕ, strategicMeasure ceMDP π
        {ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω}) = 0 := by
      rw [tsum_eq_zero_iff]
      intro t
      exact strategicMeasure_ceMDP_absorbingTime_gt_ge_two π (Nat.le_add_right 2 t)
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩
  · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    have hzero : (⨆ π : Policy ceMDP,
        ∑' t : ℕ, strategicMeasure ceMDP π {ω | ((n + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω}) =
        0 := by
      refine le_antisymm (iSup_le fun π ↦ ?_) bot_le
      rw [nonpos_iff_eq_zero, tsum_eq_zero_iff]
      intro t
      exact strategicMeasure_ceMDP_absorbingTime_gt_ge_two π (le_trans hn (Nat.le_add_right n t))
    exact hzero

end CounterexampleModel

section CounterexampleProofs

private lemma signedMeasure_fintype_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ξ : SignedMeasure α) (s : Set α) :
    ξ s = ∑ x : α, s.indicator (fun y ↦ ξ {y}) x := by
  classical
  let F : Finset α := Finset.univ.filter (fun x : α ↦ x ∈ s)
  have hFs : (F : Set α) = s := by ext x; simp [F]
  have hsum : (∑ x : α, s.indicator (fun y ↦ ξ {y}) x) = ∑ x ∈ F, ξ {x} := by
    simp only [indicator, F]
    rw [← Finset.sum_filter]
  rw [hsum, ← hFs]
  change ξ (F : Set α) = ∑ x ∈ F, ξ {x}
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      ξ.of_union (Set.disjoint_singleton_left.mpr ha) (measurableSet_singleton a) F.measurableSet,
      Finset.sum_insert ha, ih]

private lemma signedIntegral_sub_helper {α : Type*} [MeasurableSpace α] (ν₁ ν₂ : SignedMeasure α)
    {f : α → ℝ} (hf : ∀ (μ : Measure α) [IsFiniteMeasure μ], Integrable f μ) :
    signedIntegral (ν₁ - ν₂) f = signedIntegral ν₁ f - signedIntegral ν₂ f := by
  rw [sub_eq_add_neg, signedIntegral_add _ _ hf, show -ν₂ = (-1 : ℝ) • ν₂ by module,
    signedIntegral_smul]
  ring

private lemma signedIntegral_toSignedMeasure_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    signedIntegral μ.toSignedMeasure f = ∑ x : α, (μ {x}).toReal * f x := by
  rw [signedIntegral_def]
  have hnn : (0 : SignedMeasure α) ≤ μ.toSignedMeasure := by
    rw [VectorMeasure.le_iff]
    intro s hs
    simp only [zero_apply, Measure.toSignedMeasure_apply, hs, ↓reduceIte, Measure.real_def]
    exact ENNReal.toReal_nonneg
  rw [toSignedMeasure_posPart_eq_measure, jordan_negPart_eq_zero_of_nonneg hnn,
    integral_zero_measure, sub_zero, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Measure.real_def, smul_eq_mul]

/-- Constant deterministic stationary policy `φ_a(x) = a` for `ceMDP`. -/
def ceDetPolicy (a : Fin 2) : DeterministicPolicy ceMDP where
  selector := fun _ ↦ a
  measurable := measurable_const
  admissible := fun _ ↦ mem_univ _

lemma occupancyMeasure_ceMDP_apply (π : Policy ceMDP) (Γ : Set (Fin 3 × Fin 2)) :
    occupancyMeasure ceMDP π Γ =
      strategicMeasure ceMDP π
        ({ω | ((0 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω 0) ⁻¹' Γ) +
      strategicMeasure ceMDP π
        ({ω | ((1 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω 1) ⁻¹' Γ) := by
  rw [occupancyMeasure_apply ceMDP π MeasurableSet.of_discrete]
  have hsplit : (∑' t : ℕ, strategicMeasure ceMDP π
      ({ω | (t : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ)) =
      (∑ t ∈ Finset.range 2, strategicMeasure ceMDP π
        ({ω | (t : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω t) ⁻¹' Γ)) +
      (∑' t : ℕ, strategicMeasure ceMDP π
        ({ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω (2 + t)) ⁻¹' Γ)) := by
    simp_rw [Nat.add_comm 2]
    exact (Summable.sum_add_tsum_nat_add' (k := 2) CompleteLattice.summable).symm
  rw [hsplit]
  have htail : (∑' t : ℕ, strategicMeasure ceMDP π
      ({ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω (2 + t)) ⁻¹' Γ)) = 0 := by
    rw [tsum_eq_zero_iff]
    intro t
    have hle : strategicMeasure ceMDP π
        ({ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω (2 + t)) ⁻¹' Γ) ≤
        strategicMeasure ceMDP π {ω | ((2 + t : ℕ) : ℕ∞) < absorbingTime ceMDP ω} :=
      measure_mono inter_subset_left
    exact le_antisymm
      (hle.trans (strategicMeasure_ceMDP_absorbingTime_gt_ge_two π (Nat.le_add_right 2 t)).le)
      bot_le
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]

lemma occupancyMeasure_ceMDP_det_singleton (a b : Fin 2) (x : Fin 3) :
    occupancyMeasure ceMDP (ceDetPolicy a).toPolicy {(x, b)} =
      if b = a then (if x = 0 then 1 else if x = 1 then 1 / 2 else 0) else 0 := by
  rw [occupancyMeasure_ceMDP_apply]
  have hce_abs : ceMDP.absorbingSet = {2} := rfl
  have ht0 : strategicMeasure ceMDP (ceDetPolicy a).toPolicy
      ({ω | ((0 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω 0) ⁻¹' {(x, b)}) =
      if x = 0 ∧ b = a then 1 else 0 := by
    have hev : {ω : ℕ → Fin 3 × Fin 2 | ((0 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩
          (fun ω ↦ ω 0) ⁻¹' {(x, b)} =
        (fun ω : ℕ → Fin 3 × Fin 2 ↦ ω 0) ⁻¹' ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, natCast_lt_absorbingTime_iff, hce_abs,
        Set.mem_singleton_iff, mem_preimage, Nat.le_zero, forall_eq]
    rw [hev, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      strategicMeasure_map_zero, initStateAction_def,
      Measure.compProd_apply MeasurableSet.of_discrete]
    simp only [ceMDP, lintegral_dirac, Kernel.comap_apply, ceDetPolicy,
      DeterministicPolicy.toPolicy_def, DeterministicPolicy.toStationaryPolicy_def,
      StationaryPolicy.toPolicy_def, Kernel.deterministic_apply]
    fin_cases x <;> fin_cases b <;> fin_cases a <;> simp
  have ht1 : strategicMeasure ceMDP (ceDetPolicy a).toPolicy
      ({ω | ((1 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩ (fun ω ↦ ω 1) ⁻¹' {(x, b)}) =
      if x = 1 ∧ b = a then 1 / 2 else 0 := by
    have hev : {ω : ℕ → Fin 3 × Fin 2 | ((1 : ℕ) : ℕ∞) < absorbingTime ceMDP ω} ∩
          (fun ω ↦ ω 1) ⁻¹' {(x, b)} =
        (fun ω : ℕ → Fin 3 × Fin 2 ↦ (frestrictLe 0 ω, ω 1)) ⁻¹'
          ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
            ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)})) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, natCast_lt_absorbingTime_iff, hce_abs,
        Set.mem_singleton_iff, mem_preimage, Set.mem_prod, frestrictLe_apply]
      constructor
      · rintro ⟨hall, h1⟩
        exact ⟨hall 0 (Nat.zero_le 1), hall 1 le_rfl, h1⟩
      · rintro ⟨h0, h1, heq⟩
        refine ⟨fun j hj ↦ ?_, heq⟩
        interval_cases j <;> assumption
    rw [hev, ← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
      strategicMeasure_map_frestrictLe_succ, strategicMeasure_map_frestrictLe_zero,
      Measure.compProd_apply MeasurableSet.of_discrete]
    let e0 := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin 3 × Fin 2)).symm
    rw [lintegral_map Measurable.of_discrete (MeasurableEquiv.measurable _), lintegral_fintype]
    have hstep0 : ∀ p : Fin 3 × Fin 2,
        stepKernel ceMDP (ceDetPolicy a).toPolicy 0 (e0 p)
          (Prod.mk (e0 p) ⁻¹' ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
            (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
            ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}))) =
        if p.1 = 0 ∧ x = 1 ∧ b = a then (1 / 2 : ℝ≥0∞) else 0 := by
      intro ⟨x₀, a₀⟩
      fin_cases x₀
      · change stepKernel ceMDP (ceDetPolicy a).toPolicy 0 (e0 (0, a₀))
            (Prod.mk (e0 (0, a₀)) ⁻¹' ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}))) =
          if (0 : Fin 3) = 0 ∧ x = 1 ∧ b = a then (1 / 2 : ℝ≥0∞) else 0
        have hpre0 : Prod.mk (e0 (0, a₀)) ⁻¹'
            ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)})) =
            {p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)} := by
          ext q; simp [e0]
        rw [hpre0, stepKernel_def, Kernel.compProd_apply MeasurableSet.of_discrete,
          lintegral_fintype]
        dsimp [e0]
        simp only [Fin.sum_univ_three, Kernel.comap_apply, ceDetPolicy,
          DeterministicPolicy.toPolicy_def, DeterministicPolicy.toStationaryPolicy_def,
          StationaryPolicy.toPolicy_def, Kernel.deterministic_apply, ceMDP, ceTransKernel,
          Kernel.ofFunOfCountable, Kernel.coe_mk]
        fin_cases x <;> fin_cases b <;> fin_cases a <;>
          simp [ceTransFun, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ MeasurableSet.of_discrete, one_div, Fin.isValue]
      · change stepKernel ceMDP (ceDetPolicy a).toPolicy 0 (e0 (1, a₀))
            (Prod.mk (e0 (1, a₀)) ⁻¹' ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}))) =
          if (1 : Fin 3) = 0 ∧ x = 1 ∧ b = a then (1 / 2 : ℝ≥0∞) else 0
        have hpre1 : Prod.mk (e0 (1, a₀)) ⁻¹'
            ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)})) =
            {p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)} := by
          ext q; simp [e0]
        rw [hpre1, stepKernel_def, Kernel.compProd_apply MeasurableSet.of_discrete,
          lintegral_fintype]
        dsimp [e0]
        simp only [Fin.sum_univ_three, Kernel.comap_apply, ceDetPolicy,
          DeterministicPolicy.toPolicy_def, DeterministicPolicy.toStationaryPolicy_def,
          StationaryPolicy.toPolicy_def, Kernel.deterministic_apply, ceMDP, ceTransKernel,
          Kernel.ofFunOfCountable, Kernel.coe_mk]
        fin_cases x <;> fin_cases b <;> fin_cases a <;>
          simp [ceTransFun, Measure.dirac_apply' _ MeasurableSet.of_discrete, Fin.isValue]
      · change stepKernel ceMDP (ceDetPolicy a).toPolicy 0 (e0 (2, a₀))
            (Prod.mk (e0 (2, a₀)) ⁻¹' ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}))) =
          if (2 : Fin 3) = 0 ∧ x = 1 ∧ b = a then (1 / 2 : ℝ≥0∞) else 0
        have hpre2 : Prod.mk (e0 (2, a₀)) ⁻¹'
            ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)})) = ∅ := by
          ext q; simp [e0]
        rw [hpre2, measure_empty]
        simp [Fin.isValue]
    have hsum_eq :
        ∑ p : Fin 3 × Fin 2,
          stepKernel ceMDP (ceDetPolicy a).toPolicy 0 (e0 p)
            (Prod.mk (e0 p) ⁻¹' ({w : (i : Finset.Iic 0) → Fin 3 × Fin 2 |
              (w ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 ≠ 2} ×ˢ
              ({p : Fin 3 × Fin 2 | p.1 ≠ 2} ∩ {(x, b)}))) *
            initStateAction ceMDP (ceDetPolicy a).toPolicy {p} =
        ∑ p : Fin 3 × Fin 2,
          (if p.1 = 0 ∧ x = 1 ∧ b = a then (1 / 2 : ℝ≥0∞) else 0) *
            initStateAction ceMDP (ceDetPolicy a).toPolicy {p} :=
      Finset.sum_congr rfl fun p _ ↦ by rw [hstep0 p]
    rw [hsum_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, initStateAction_def,
      ceMDP, Measure.compProd_apply MeasurableSet.of_discrete, lintegral_dirac, Kernel.comap_apply,
      ceDetPolicy, DeterministicPolicy.toPolicy_def, DeterministicPolicy.toStationaryPolicy_def,
      StationaryPolicy.toPolicy_def, Kernel.deterministic_apply]
    fin_cases x <;> fin_cases b <;> fin_cases a <;> simp
  rw [ht0, ht1]
  fin_cases x <;> fin_cases b <;> fin_cases a <;> simp

/-- Equal-weight order-2 mixture `μ* = (1/2) μ_{φ₀} + (1/2) μ_{φ₁}` of the two constant
deterministic stationary policies `φ₀` and `φ₁` in `ceMDP`. -/
noncomputable def ceMixtureOccupancy : SignedMeasure (Fin 3 × Fin 2) :=
  (1 / 2 : ℝ) • signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 0).toPolicy +
    (1 / 2 : ℝ) • signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 1).toPolicy

lemma ceMixtureOccupancy_mem_order_two :
    ceMixtureOccupancy ∈ signedFiniteMixtureOfOrderOccupancySet isUniformlyAbsorbing_ceMDP.1 2 := by
  have hconv := convex_signedOccupancySet isUniformlyAbsorbing_ceMDP.1
  have h0 : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 0).toPolicy ∈
      signedOccupancySet isUniformlyAbsorbing_ceMDP.1 := ⟨(ceDetPolicy 0).toPolicy, rfl⟩
  have h1 : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 1).toPolicy ∈
      signedOccupancySet isUniformlyAbsorbing_ceMDP.1 := ⟨(ceDetPolicy 1).toPolicy, rfl⟩
  have hmem_conv : ceMixtureOccupancy ∈ signedOccupancySet isUniformlyAbsorbing_ceMDP.1 :=
    hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨π, hπ⟩ := hmem_conv
  obtain ⟨_, ⟨γ, rfl⟩, hγ_eq⟩ :=
    (occupancySet_eq_stationary isUniformlyAbsorbing_ceMDP.1).symm.subset ⟨π, rfl⟩
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP γ.toPolicy) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 γ.toPolicy
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP π) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 π
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let φ : Fin 2 → DeterministicPolicy ceMDP := ![ceDetPolicy 0, ceDetPolicy 1]
  have hw : IsSimplexWeight w :=
    ⟨fun i ↦ by fin_cases i <;> dsimp [w] <;> norm_num, by simp [w]; norm_num⟩
  have hγ_eq_ce : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 γ.toPolicy =
      ceMixtureOccupancy := by
    have h1' : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 γ.toPolicy =
        signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 π := by
      simp only [signedOccupancyOf_def, hγ_eq]
    have hπ' : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 π = ceMixtureOccupancy := hπ
    rw [h1', hπ']
  have hγ_signed : signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 γ.toPolicy =
      ∑ j : Fin 2, w j • signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 (φ j).toPolicy := by
    rw [hγ_eq_ce, Fin.sum_univ_two]
    rfl
  exact ⟨γ, ⟨w, φ, hw, hγ_signed⟩, hγ_eq_ce⟩

lemma ceMixtureOccupancy_mem_signedOccupancySet :
    ceMixtureOccupancy ∈ signedOccupancySet isUniformlyAbsorbing_ceMDP.1 := by
  obtain ⟨γ, _, hγ⟩ := ceMixtureOccupancy_mem_order_two
  exact ⟨γ.toPolicy, hγ⟩

lemma ceMixtureOccupancy_singleton (x : Fin 3) (a : Fin 2) :
    ceMixtureOccupancy {(x, a)} = if x = 0 then 1 / 2 else if x = 1 then 1 / 4 else 0 := by
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP (ceDetPolicy 0).toPolicy) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 0).toPolicy
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP (ceDetPolicy 1).toPolicy) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 1).toPolicy
  simp only [ceMixtureOccupancy, signedOccupancyOf_def, add_apply, smul_apply, smul_eq_mul,
    Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
    occupancyMeasure_ceMDP_det_singleton]
  fin_cases x <;> fin_cases a <;> norm_num

/-- Perturbation direction `ν₁ = (1/2) δ_{(0, 0)} - (1/2) δ_{(0, 1)} ∈ 𝒱(μ*)`. -/
noncomputable def ceDirOne : SignedMeasure (Fin 3 × Fin 2) :=
  (1 / 2 : ℝ) • (Measure.dirac ((0 : Fin 3), (0 : Fin 2))).toSignedMeasure -
    (1 / 2 : ℝ) • (Measure.dirac ((0 : Fin 3), (1 : Fin 2))).toSignedMeasure

/-- Perturbation direction `ν₂ = (1/4) δ_{(1, 0)} - (1/4) δ_{(1, 1)} ∈ 𝒱(μ*)`. -/
noncomputable def ceDirTwo : SignedMeasure (Fin 3 × Fin 2) :=
  (1 / 4 : ℝ) • (Measure.dirac ((1 : Fin 3), (0 : Fin 2))).toSignedMeasure -
    (1 / 4 : ℝ) • (Measure.dirac ((1 : Fin 3), (1 : Fin 2))).toSignedMeasure

lemma ceDirOne_mem_parallelSubspace :
    ceDirOne ∈ parallelSubspace (signedOccupancySet isUniformlyAbsorbing_ceMDP.1)
      ceMixtureOccupancy := by
  obtain ⟨_, _, _, hpar⟩ :=
    elementary_face isUniformlyAbsorbing_ceMDP.1 ceMixtureOccupancy_mem_signedOccupancySet
  rw [hpar]
  refine ⟨?_, 1, zero_lt_one, ?_, ?_⟩
  · ext B _
    have h0 : ∀ x : Fin 3, ceDirOne.map Prod.fst {x} =
        (signedKernelComp ceMDP.transition ceDirOne).restrict ceMDP.absorbingSetᶜ {x} := by
      intro x
      simp only [VectorMeasure.map_apply _ measurable_fst MeasurableSet.of_discrete,
        VectorMeasure.restrict_apply _ ceMDP.measurableSet_absorbingSet.compl
          MeasurableSet.of_discrete,
        signedKernelComp_apply_eq_signedIntegral _ _ MeasurableSet.of_discrete,
        ceDirOne, signedIntegral_sub_helper _ _ (fun _ _ ↦ Integrable.of_finite),
        signedIntegral_smul, sub_apply, smul_apply, smul_eq_mul,
        signedIntegral_toSignedMeasure_fintype]
      fin_cases x <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
          Measure.toSignedMeasure_apply, ceMDP, ceTransKernel,
          Kernel.ofFunOfCountable, ceTransFun]
    rw [signedMeasure_fintype_apply (ceDirOne.map Prod.fst) B,
      signedMeasure_fintype_apply
        ((signedKernelComp ceMDP.transition ceDirOne).restrict ceMDP.absorbingSetᶜ) B]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmem : x ∈ B <;> simp [hmem, h0]
  · rw [VectorMeasure.le_iff]
    intro s _
    rw [smul_apply, smul_eq_mul, signedMeasure_fintype_apply ceMixtureOccupancy s,
      signedMeasure_fintype_apply ceDirOne s, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, a⟩ _ ↦ ?_
    by_cases hmem : (x, a) ∈ s
    · simp only [hmem, indicator_of_mem, ceDirOne, sub_apply, smul_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
        ceMixtureOccupancy_singleton]
      fin_cases x <;> fin_cases a <;> norm_num
    · simp [hmem]
  · rw [VectorMeasure.le_iff]
    intro s _
    rw [smul_apply, smul_eq_mul, signedMeasure_fintype_apply ceMixtureOccupancy s,
      signedMeasure_fintype_apply ceDirOne s, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, a⟩ _ ↦ ?_
    by_cases hmem : (x, a) ∈ s
    · simp only [hmem, indicator_of_mem, ceDirOne, sub_apply, smul_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
        ceMixtureOccupancy_singleton]
      fin_cases x <;> fin_cases a <;> norm_num
    · simp [hmem]

lemma ceDirTwo_mem_parallelSubspace :
    ceDirTwo ∈ parallelSubspace (signedOccupancySet isUniformlyAbsorbing_ceMDP.1)
      ceMixtureOccupancy := by
  obtain ⟨_, _, _, hpar⟩ :=
    elementary_face isUniformlyAbsorbing_ceMDP.1 ceMixtureOccupancy_mem_signedOccupancySet
  rw [hpar]
  refine ⟨?_, 1, zero_lt_one, ?_, ?_⟩
  · ext B _
    have h0 : ∀ x : Fin 3, ceDirTwo.map Prod.fst {x} =
        (signedKernelComp ceMDP.transition ceDirTwo).restrict ceMDP.absorbingSetᶜ {x} := by
      intro x
      simp only [VectorMeasure.map_apply _ measurable_fst MeasurableSet.of_discrete,
        VectorMeasure.restrict_apply _ ceMDP.measurableSet_absorbingSet.compl
          MeasurableSet.of_discrete,
        signedKernelComp_apply_eq_signedIntegral _ _ MeasurableSet.of_discrete,
        ceDirTwo, signedIntegral_sub_helper _ _ (fun _ _ ↦ Integrable.of_finite),
        signedIntegral_smul, sub_apply, smul_apply, smul_eq_mul,
        signedIntegral_toSignedMeasure_fintype]
      fin_cases x <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
          Measure.toSignedMeasure_apply, ceMDP, ceTransKernel,
          Kernel.ofFunOfCountable, ceTransFun]
    rw [signedMeasure_fintype_apply (ceDirTwo.map Prod.fst) B,
      signedMeasure_fintype_apply
        ((signedKernelComp ceMDP.transition ceDirTwo).restrict ceMDP.absorbingSetᶜ) B]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmem : x ∈ B <;> simp [hmem, h0]
  · rw [VectorMeasure.le_iff]
    intro s _
    rw [smul_apply, smul_eq_mul, signedMeasure_fintype_apply ceMixtureOccupancy s,
      signedMeasure_fintype_apply ceDirTwo s, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, a⟩ _ ↦ ?_
    by_cases hmem : (x, a) ∈ s
    · simp only [hmem, indicator_of_mem, ceDirTwo, sub_apply, smul_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
        ceMixtureOccupancy_singleton]
      fin_cases x <;> fin_cases a <;> norm_num
    · simp [hmem]
  · rw [VectorMeasure.le_iff]
    intro s _
    rw [smul_apply, smul_eq_mul, signedMeasure_fintype_apply ceMixtureOccupancy s,
      signedMeasure_fintype_apply ceDirTwo s, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, a⟩ _ ↦ ?_
    by_cases hmem : (x, a) ∈ s
    · simp only [hmem, indicator_of_mem, ceDirTwo, sub_apply, smul_apply, smul_eq_mul,
        Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
        ceMixtureOccupancy_singleton]
      fin_cases x <;> fin_cases a <;> norm_num
    · simp [hmem]

lemma two_le_finrank_ceParallelSubspace :
    2 ≤ Module.finrank ℝ
      (parallelSubspace (signedOccupancySet isUniformlyAbsorbing_ceMDP.1) ceMixtureOccupancy) := by
  let evalMap : SignedMeasure (Fin 3 × Fin 2) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
    { toFun := fun ξ p ↦ ξ {p}
      map_add' := fun ξ₁ ξ₂ ↦ by ext p; simp
      map_smul' := fun c ξ ↦ by ext p; simp }
  have hinj_eval : Function.Injective evalMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ
    have hp : ∀ p : Fin 3 × Fin 2, ξ {p} = 0 := fun p ↦ congrFun hξ p
    refine VectorMeasure.ext fun s _ ↦ ?_
    rw [signedMeasure_fintype_apply ξ s, zero_apply]
    simp [hp]
  have _ : Module.Finite ℝ (SignedMeasure (Fin 3 × Fin 2)) :=
    Module.Finite.of_injective evalMap hinj_eval
  let V := parallelSubspace (signedOccupancySet isUniformlyAbsorbing_ceMDP.1) ceMixtureOccupancy
  let v : Fin 2 → V := ![⟨ceDirOne, ceDirOne_mem_parallelSubspace⟩,
    ⟨ceDirTwo, ceDirTwo_mem_parallelSubspace⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg
      (fun u : V ↦ (u : SignedMeasure (Fin 3 × Fin 2)) {((0 : Fin 3), (0 : Fin 2))}) hg
    have h1 := congrArg
      (fun u : V ↦ (u : SignedMeasure (Fin 3 × Fin 2)) {((1 : Fin 3), (0 : Fin 2))}) hg
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      add_apply, smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, zero_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, ceDirOne, ceDirTwo, sub_apply,
      Measure.toSignedMeasure_apply, MeasurableSet.of_discrete, ↓reduceIte, Measure.real_def,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h0 h1
    have hd01 : (Measure.dirac ((0 : Fin 3), (1 : Fin 2))) {((0 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    have hd10_00 : (Measure.dirac ((1 : Fin 3), (0 : Fin 2))) {((0 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    have hd11_00 : (Measure.dirac ((1 : Fin 3), (1 : Fin 2))) {((0 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    have hd00_10 : (Measure.dirac ((0 : Fin 3), (0 : Fin 2))) {((1 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    have hd01_10 : (Measure.dirac ((0 : Fin 3), (1 : Fin 2))) {((1 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    have hd11_10 : (Measure.dirac ((1 : Fin 3), (1 : Fin 2))) {((1 : Fin 3), (0 : Fin 2))} = 0 := by
      simp
    rw [hd01, hd10_00, hd11_00] at h0
    rw [hd00_10, hd01_10, hd11_10] at h1
    norm_num at h0 h1
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  simpa using hli.fintype_card_le_finrank

/-- **Counterexample to Theorem 4.3, Item 2 (`New-arXiv2.tex:734`)**:
for `p = 1` (`p + 1 = 2`), `ceMixtureOccupancy ∈ 𝒪_{𝔽₂}` is a finite mixture of `2` deterministic
stationary policies, yet `dim ℱ(ceMixtureOccupancy) ≥ 2 > 1 = p`. -/
theorem not_finite_face_equivalence_part2 :
    ¬ (∀ {X A : Type} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
        [BorelSpace A] [CompactSpace A] [StandardBorelSpace A] {d : ℕ}
        {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M)
        {μ : SignedMeasure (X × A)} {p : ℕ},
        0 < p →
        μ ∈ signedFiniteMixtureOfOrderOccupancySet hM.1 (p + 1) →
        Module.finrank ℝ (parallelSubspace (signedOccupancySet hM.1) μ) ≤ p) := by
  intro hclaim
  have hle := hclaim isUniformlyAbsorbing_ceMDP (p := 1) zero_lt_one
    ceMixtureOccupancy_mem_order_two
  have hge := two_le_finrank_ceParallelSubspace
  omega

/-- Target reward vector `α* = (1/2, 1/2) ∈ ℝ²` in the counterexample to Proposition 4.5. -/
noncomputable def ceTargetAlpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma ceMixtureOccupancy_reward : rewardLinearMap ceMDP ceMixtureOccupancy = ceTargetAlpha := by
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP (ceDetPolicy 0).toPolicy) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 0).toPolicy
  let _ : IsFiniteMeasure (occupancyMeasure ceMDP (ceDetPolicy 1).toPolicy) :=
    isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 (ceDetPolicy 1).toPolicy
  ext i
  rw [rewardLinearMap_apply]
  simp only [ceMixtureOccupancy, signedOccupancyOf_def,
    signedIntegral_add _ _ (fun _ _ ↦ Integrable.of_finite),
    signedIntegral_smul, signedIntegral_toSignedMeasure_fintype]
  have hce_rew : ceMDP.reward = ceReward := rfl
  rw [hce_rew]
  fin_cases i <;>
    simp [ceReward, ceTargetAlpha, Fintype.sum_prod_type, Fin.sum_univ_two,
      occupancyMeasure_ceMDP_det_singleton]

lemma constrainedOccupancySet_ceTargetAlpha_eq_singleton :
    constrainedOccupancySet isUniformlyAbsorbing_ceMDP.1 ceTargetAlpha = {ceMixtureOccupancy} := by
  ext ν
  refine ⟨fun hν ↦ ?_, fun hν ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    obtain ⟨⟨π, rfl⟩, hrew⟩ := hν
    let _ : IsFiniteMeasure (occupancyMeasure ceMDP π) :=
      isFiniteMeasure_occupancyMeasure isUniformlyAbsorbing_ceMDP.1 π
    have hchar := occupancyMeasure_mem_characteristicSet isUniformlyAbsorbing_ceMDP.1 π
    have hrew0 := congrFun hrew 0
    have hrew1 := congrFun hrew 1
    have hce_rew : ceMDP.reward = ceReward := rfl
    have hce_abs : ceMDP.absorbingSet = {2} := rfl
    have hce_init : ceMDP.initial = Measure.dirac 0 := rfl
    have hce_trans : ceMDP.transition = ceTransKernel := rfl
    simp only [rewardLinearMap_apply,
      signedIntegral_toSignedMeasure_fintype, ceTargetAlpha,
      Matrix.cons_val_zero, Matrix.cons_val_one, hce_rew] at hrew0 hrew1
    have hpos0 : (occupancyMeasure ceMDP π {((0 : Fin 3), (1 : Fin 2))}).toReal = 1 / 2 := by
      simp [ceReward, Fintype.sum_prod_type, Fin.sum_univ_two] at hrew0
      linarith
    have hpos1 : (occupancyMeasure ceMDP π {((1 : Fin 3), (1 : Fin 2))}).toReal = 1 / 4 := by
      simp [ceReward, Fintype.sum_prod_type, Fin.sum_univ_two] at hrew1
      linarith
    have hfst0 := congrArg (fun ξ : SignedMeasure (Fin 3) ↦ ξ {0}) hchar.2.2
    have hfst1 := congrArg (fun ξ : SignedMeasure (Fin 3) ↦ ξ {1}) hchar.2.2
    have hfst2 := congrArg (fun ξ : SignedMeasure (Fin 3) ↦ ξ {2}) hchar.2.2
    simp only [VectorMeasure.map_apply, VectorMeasure.restrict_apply,
      measurable_fst, MeasurableSet.of_discrete,
      add_apply, Measure.toSignedMeasure_apply, ↓reduceIte,
      Measure.real_def, signedKernelComp_toSignedMeasure,
      Measure.bind_apply MeasurableSet.of_discrete (Kernel.measurable _).aemeasurable,
      hce_abs, hce_init, hce_trans] at hfst0 hfst1 hfst2
    have hm_fst : ∀ x : Fin 3,
        (occupancyMeasure ceMDP π (Prod.fst ⁻¹' {x})).toReal =
          (occupancyMeasure ceMDP π {(x, 0)}).toReal +
            (occupancyMeasure ceMDP π {(x, 1)}).toReal := by
      intro x
      have heq : occupancyMeasure ceMDP π (Prod.fst ⁻¹' {x}) =
          occupancyMeasure ceMDP π {(x, 0)} + occupancyMeasure ceMDP π {(x, 1)} := by
        have hset : (Prod.fst ⁻¹' ({x} : Set (Fin 3)) : Set (Fin 3 × Fin 2)) =
            {(x, 0)} ∪ {(x, 1)} := by
          ext ⟨y, a⟩
          fin_cases x <;> fin_cases y <;> fin_cases a <;> simp
        rw [hset, measure_union (by simp) MeasurableSet.of_discrete]
      rw [heq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hm00 : (occupancyMeasure ceMDP π {((0 : Fin 3), (0 : Fin 2))}).toReal = 1 / 2 := by
      rw [hm_fst 0] at hfst0
      have hq0 : (∫⁻ p : Fin 3 × Fin 2, ceTransKernel p ({0} ∩ {2}ᶜ)
          ∂occupancyMeasure ceMDP π) = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ⟨x, a⟩ ↦ ?_)
        fin_cases x <;> fin_cases a <;>
          simp [ceTransKernel, Kernel.ofFunOfCountable, ceTransFun]
      rw [hq0] at hfst0
      simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        mem_inter_iff, Set.mem_singleton_iff, mem_compl_iff, true_and,
        Fin.reduceEq, not_false_eq_true, indicator_of_mem, Pi.one_apply,
        ENNReal.toReal_one, ENNReal.toReal_zero, add_zero] at hfst0
      linarith
    have hm10 : (occupancyMeasure ceMDP π {((1 : Fin 3), (0 : Fin 2))}).toReal = 1 / 4 := by
      rw [hm_fst 1] at hfst1
      have hq1 : (∫⁻ p : Fin 3 × Fin 2, ceTransKernel p ({1} ∩ {2}ᶜ)
          ∂occupancyMeasure ceMDP π) =
          (1 / 2 : ℝ≥0∞) * occupancyMeasure ceMDP π {((0 : Fin 3), (0 : Fin 2))} +
            (1 / 2 : ℝ≥0∞) * occupancyMeasure ceMDP π {((0 : Fin 3), (1 : Fin 2))} := by
        rw [lintegral_fintype]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ceTransKernel,
          Kernel.ofFunOfCountable, ceTransFun, Kernel.coe_mk, mem_inter_iff,
          Set.mem_singleton_iff, mem_compl_iff, true_and, Fin.reduceEq,
          not_false_eq_true, false_and, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_mem,
          indicator_of_notMem, Pi.one_apply, mul_one, mul_zero, add_zero, zero_mul]
      rw [hq1] at hfst1
      simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        mem_inter_iff, Set.mem_singleton_iff, mem_compl_iff, Fin.reduceEq, false_and,
        indicator_of_notMem, not_false_eq_true, ENNReal.toReal_zero, zero_add] at hfst1
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at hfst1
      norm_num [hm00, hpos0] at hfst1
      linarith
    have hm2 : ∀ a : Fin 2,
        (occupancyMeasure ceMDP π {((2 : Fin 3), a)}).toReal = 0 := by
      rw [hm_fst 2] at hfst2
      simp only [inter_compl_self, measure_empty, lintegral_zero, ENNReal.toReal_zero,
        add_zero] at hfst2
      have hnn0 : 0 ≤ (occupancyMeasure ceMDP π {((2 : Fin 3), 0)}).toReal := ENNReal.toReal_nonneg
      have hnn1 : 0 ≤ (occupancyMeasure ceMDP π {((2 : Fin 3), 1)}).toReal := ENNReal.toReal_nonneg
      intro a
      fin_cases a
      · dsimp only [Fin.zero_eta]; linarith
      · dsimp only [Fin.mk_one]; linarith
    refine VectorMeasure.ext fun s _ ↦ ?_
    rw [signedMeasure_fintype_apply _ s, signedMeasure_fintype_apply ceMixtureOccupancy s]
    refine Finset.sum_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    by_cases hmem : (x, a) ∈ s
    · simp only [hmem, indicator_of_mem, Measure.toSignedMeasure_apply, MeasurableSet.of_discrete,
        ↓reduceIte, Measure.real_def, ceMixtureOccupancy_singleton]
      fin_cases x <;> fin_cases a
      · exact hm00
      · exact hpos0
      · exact hm10
      · exact hpos1
      · exact hm2 0
      · exact hm2 1
    · simp [hmem]
  · rw [Set.mem_singleton_iff] at hν
    subst hν
    exact ⟨ceMixtureOccupancy_mem_signedOccupancySet, ceMixtureOccupancy_reward⟩

/-- **Counterexample to Proposition 4.5 equality (`New-arXiv2.tex:768-774`)**:
for `ceMDP` and target `α* = (1/2, 1/2) ∈ ℛ(Π)`, every `ν ∈ 𝒪(r, α*)` equals `ceMixtureOccupancy`
and satisfies `dim(𝒱(ν)) ≥ 2` (so `p* + 1 ≥ 3`), while `ceMixtureOccupancy ∈ 𝔽₂` achieves
`ℛ(ceMixtureOccupancy) = α*` with mixture order `2 < p* + 1`. -/
theorem not_optimal_order_equality :
    ceTargetAlpha ∈ Set.range (performanceVec isUniformlyAbsorbing_ceMDP.1) ∧
      (∃ γ : StationaryPolicy ceMDP,
        IsFiniteMixtureOfOrder isUniformlyAbsorbing_ceMDP.1 2 γ ∧
        performanceVec isUniformlyAbsorbing_ceMDP.1 γ.toPolicy = ceTargetAlpha) ∧
      ∀ ν ∈ constrainedOccupancySet isUniformlyAbsorbing_ceMDP.1 ceTargetAlpha,
        3 ≤ Module.finrank ℝ
          (parallelSubspace (signedOccupancySet isUniformlyAbsorbing_ceMDP.1) ν) + 1 := by
  obtain ⟨γ, hγ_order, hγ_occ⟩ := ceMixtureOccupancy_mem_order_two
  have hγ_perf : performanceVec isUniformlyAbsorbing_ceMDP.1 γ.toPolicy = ceTargetAlpha := by
    rw [performanceVec_eq_rewardLinearMap]
    change rewardLinearMap ceMDP (signedOccupancyOf isUniformlyAbsorbing_ceMDP.1 γ.toPolicy) =
      ceTargetAlpha
    rw [hγ_occ]
    exact ceMixtureOccupancy_reward
  refine ⟨⟨γ.toPolicy, hγ_perf⟩, ⟨γ, hγ_order, hγ_perf⟩, fun ν hν ↦ ?_⟩
  rw [constrainedOccupancySet_ceTargetAlpha_eq_singleton, Set.mem_singleton_iff] at hν
  subst hν
  have hge := two_le_finrank_ceParallelSubspace
  omega

/-- Universal negation form of `not_optimal_order_equality`: Proposition 4.5's minimal-order
equality (`min_n {γ ∈ 𝔽_n : ℛ(γ) = α} = min_{ν ∈ 𝒪(r, α)} dim 𝒱(ν) + 1`) fails in general
under `[StandardBorelSpace A]` and `IsUniformlyAbsorbing M`. -/
theorem not_optimal_order_equality_universal :
    ¬ (∀ {X A : Type} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
        [BorelSpace A] [CompactSpace A] [StandardBorelSpace A] {d : ℕ}
        {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) {α : Fin d → ℝ},
        α ∈ Set.range (performanceVec hM.1) →
        ∀ (n : ℕ),
          (∃ γ : StationaryPolicy M,
            IsFiniteMixtureOfOrder hM.1 n γ ∧ performanceVec hM.1 γ.toPolicy = α) →
          ∃ ν ∈ constrainedOccupancySet hM.1 α,
            Module.finrank ℝ (parallelSubspace (signedOccupancySet hM.1) ν) + 1 ≤ n) := by
  intro h
  obtain ⟨hα, ⟨γ, hγ_ord, hγ_perf⟩, hmin⟩ := not_optimal_order_equality
  obtain ⟨ν, hν, hle⟩ := h isUniformlyAbsorbing_ceMDP hα 2 ⟨γ, hγ_ord, hγ_perf⟩
  have hge := hmin ν hν
  omega

end CounterexampleProofs

end Papers.arxiv_2512_17511
