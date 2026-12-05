module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import Papers.arxiv_2508_05469.EmpiricalType
public import Papers.arxiv_2508_05469.TailPartition
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Product Coupling Cases for Worst-Case Lower Bounds

This module formalizes the three tail-mass product-coupling cases for the distribution-free
finite-sample $f$-mutual information worst-case lower bound from
`Lets_Measure.tex` (`arXiv:2508.05469v4`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2508_05469.wclb_case_zero`: zero-mass tail case for `P.fst`.
* `Papers.arxiv_2508_05469.wclb_case_small_tail`: small-tail collapse case (`≤ 1 / (k * N)`).
* `Papers.arxiv_2508_05469.wclb_case_large_tail`: large-tail uniform-redistribution coupling
  case (`> 1 / (k * N)`).
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-- **Zero-tail case of the worst-case lower bound**: when `P.fst` assigns zero total mass to
light atoms `0 < P.fst.real {x} < 1 / (2 * k * N ^ 2)`, every positive atom of `P.fst` has mass at
least `1 / (2 * k * N ^ 2)`, yielding the finite-sample lower-bound ceiling directly. -/
theorem wclb_case_zero {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hT0 : P.fst.real {x : α | 0 < P.fst.real {x} ∧
      P.fst.real {x} < (1 : ℝ) / (2 * k * N ^ 2 : ℕ)} = 0) :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤
        (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
          (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0} := by
  let M : ℕ := 2 * k * N ^ 2
  have hM_one : 1 ≤ M := by
    have : 1 ≤ N := le_trans (by decide) hN
    dsimp [M]
    nlinarith
  have hT_zero : P.fst {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} = 0 := by
    have hT0' : P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} = 0 := by
      simpa [M] using hT0
    rw [← ofReal_measureReal (μ := P.fst), hT0', ENNReal.ofReal_zero]
  have hmin : ∀ x : α, P.fst {x} ≠ 0 → (1 : ℝ) / M ≤ P.fst.real {x} := by
    intro x hx0
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < P.fst.real {x} := ENNReal.toReal_pos hx0 (measure_ne_top _ _)
    have hxT : x ∈ {y : α | 0 < P.fst.real {y} ∧ P.fst.real {y} < (1 : ℝ) / M} := ⟨hpos, hlt⟩
    exact hx0 (measure_mono_null (Set.singleton_subset_iff.mpr hxT) hT_zero)
  have hcompl := compl_small_le_of_fst_min hf hf1 hcont0 B hM_one hB P hmin
  have hprob : (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤
        (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0}ᶜ ≤ δ := hcompl
  rw [probReal_compl_eq_one_sub (measurableSet_of_countable _)] at hprob
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hinv_nn : 0 ≤ 1 / (k : ℝ) := one_div_nonneg.mpr hk_pos.le
  have hcast : (M : ℝ) = (2 * k * N ^ 2 : ℝ) := by
    dsimp [M]
    push_cast
    rfl
  rw [hcast] at hprob
  linarith

/-- **Small-tail case of the worst-case lower bound**: when the total mass of light
first-coordinate atoms `0 < P.fst.real {x} < 1 / (2 * k * N ^ 2)` is at most `1 / (k * N)`,
collapsing all light first coordinates into a heavy atom yields a surrogate law `P_tilde` whose
`N`-fold product agrees with `P^N` outside an event of probability at most `1 / k`. -/
theorem wclb_case_small_tail {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hT_le : P.fst.real {x : α | 0 < P.fst.real {x} ∧
      P.fst.real {x} < (1 : ℝ) / (2 * k * N ^ 2 : ℕ)} ≤ 1 / ((k : ℝ) * N)) :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤
        (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
          (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0} := by
  let M : ℕ := 2 * k * N ^ 2
  have hM_one : 1 ≤ M := by
    have : 1 ≤ N := le_trans (by decide) hN
    dsimp [M]
    nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hN)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_one)
  let H : Set α := {x : α | (1 : ℝ) / M ≤ P.fst.real {x}}
  let T : Set α := {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}
  obtain ⟨_, hreal_Hc, hreal_H⟩ := measureReal_compl_partition P ((1 : ℝ) / M)
  have hT_eq : P.fst.real T = P.fst.real {x : α | 0 < P.fst.real {x} ∧
      P.fst.real {x} < (1 : ℝ) / (2 * k * N ^ 2 : ℕ)} := rfl
  have hkN_ge : (2 : ℝ) ≤ (k : ℝ) * N := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hμ_le_half : P.fst.real T ≤ 1 / 2 := by
    have h1 : 1 / ((k : ℝ) * N) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hkN_ge
    linarith
  have hH_pos : 0 < P.fst.real H := by linarith
  have hH_ne : H.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    simp [hE] at hH_pos
  obtain ⟨x₀, hx₀⟩ := hH_ne
  let collapse : α × β → α × β := fun p ↦ (if p.1 ∈ H then p.1 else x₀, p.2)
  let P_tilde : Measure (α × β) := P.map collapse
  have hP_tilde_prob : IsProbabilityMeasure P_tilde := inferInstance
  have hmin_tilde : ∀ x : α, P_tilde.fst {x} ≠ 0 → (1 : ℝ) / M ≤ P_tilde.fst.real {x} := by
    intro x hx0
    have hfst_eq : P_tilde.fst {x} = P (collapse ⁻¹' (Prod.fst ⁻¹' {x})) := by
      rw [Measure.fst_apply (measurableSet_singleton x),
        Measure.map_apply (measurable_of_countable collapse)
          (measurableSet_of_countable (Prod.fst ⁻¹' {x}))]
    by_cases hxH : x ∈ H
    · have hsub : Prod.fst ⁻¹' ({x} : Set α) ⊆ collapse ⁻¹' (Prod.fst ⁻¹' {x}) := by
        intro p hp
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        simp only [Set.mem_preimage, Set.mem_singleton_iff, collapse, hp, hxH, ↓reduceIte]
      have hle : P.fst {x} ≤ P_tilde.fst {x} := by
        rw [hfst_eq, Measure.fst_apply (measurableSet_singleton x)]
        exact measure_mono hsub
      have hreal_le : P.fst.real {x} ≤ P_tilde.fst.real {x} :=
        ENNReal.toReal_mono (measure_ne_top _ _) hle
      exact le_trans hxH hreal_le
    · exfalso
      have hemp : collapse ⁻¹' (Prod.fst ⁻¹' {x}) = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          collapse]
        split_ifs with hp
        · exact fun h ↦ hxH (h ▸ hp)
        · exact fun h ↦ hxH (h ▸ hx₀)
      rw [hfst_eq, hemp, measure_empty] at hx0
      exact hx0 rfl
  let C : ℝ := (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0
  let Small : Set (Fin N → α × β) := {S | B (empiricalJointType S) δ ≤ C}
  have htilde_compl := compl_small_le_of_fst_min hf hf1 hcont0 B hM_one hB P_tilde hmin_tilde
  let μpi : Measure (Fin N → α × β) := Measure.pi fun _ : Fin N ↦ P
  let π₂ : (Fin N → α × β) → (Fin N → α × β) := fun S r ↦ collapse (S r)
  have hmap_π₂ : μpi.map π₂ = Measure.pi fun _ : Fin N ↦ P_tilde := by
    dsimp [μpi, π₂, P_tilde]
    rw [Measure.pi_map_pi fun _ ↦ (measurable_of_countable collapse).aemeasurable]
  let Bad : Set (Fin N → α × β) := {S | ∃ r : Fin N, (S r).1 ∉ H}
  have hcover : Smallᶜ ⊆ Bad ∪ (π₂ ⁻¹' Smallᶜ) := by
    intro S hS
    by_cases hbad : S ∈ Bad
    · exact Or.inl hbad
    · refine Or.inr ?_
      have hall : ∀ r : Fin N, (S r).1 ∈ H := fun r ↦ by
        by_contra hnot
        exact hbad ⟨r, hnot⟩
      have heq : π₂ S = S := by
        funext r
        exact Prod.ext (ite_eq_left (hall r)) rfl
      simpa [Set.mem_preimage, heq] using hS
  have hBad_eq : Bad = ⋃ r : Fin N, Function.eval r ⁻¹' (Prod.fst ⁻¹' Hᶜ) := by
    ext S
    simp [Bad]
  have heval_eq : ∀ r : Fin N,
      μpi.real (Function.eval r ⁻¹' (Prod.fst ⁻¹' Hᶜ)) = P.fst.real T := by
    intro r
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ P) r
    have hmeq : μpi (Function.eval r ⁻¹' (Prod.fst ⁻¹' Hᶜ)) = P (Prod.fst ⁻¹' Hᶜ) :=
      hmp.measure_preimage (measurableSet_of_countable _).nullMeasurableSet
    have hfst_eq : P (Prod.fst ⁻¹' Hᶜ) = P.fst Hᶜ :=
      (Measure.fst_apply (measurableSet_of_countable Hᶜ)).symm
    rw [measureReal_def, hmeq, hfst_eq, ← measureReal_def, hreal_Hc]
  have hBad_le : μpi.real Bad ≤ 1 / (k : ℝ) := by
    rw [hBad_eq]
    calc
      μpi.real (⋃ r : Fin N, Function.eval r ⁻¹' (Prod.fst ⁻¹' Hᶜ))
          ≤ ∑ r : Fin N, μpi.real (Function.eval r ⁻¹' (Prod.fst ⁻¹' Hᶜ)) :=
            measureReal_iUnion_fintype_le _
      _ = ∑ _ : Fin N, P.fst.real T := Finset.sum_congr rfl fun r _ ↦ heval_eq r
      _ = (N : ℝ) * P.fst.real T := by simp
      _ ≤ (N : ℝ) * (1 / ((k : ℝ) * N)) := mul_le_mul_of_nonneg_left hT_le hN_pos.le
      _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne', hN_pos.ne']
  have hπ₂_le : μpi.real (π₂ ⁻¹' Smallᶜ) ≤ δ := by
    rw [measureReal_def, ← Measure.map_apply (measurable_of_countable π₂)
      (measurableSet_of_countable Smallᶜ), hmap_π₂, ← measureReal_def]
    exact htilde_compl
  have htot : μpi.real Smallᶜ ≤ 1 / (k : ℝ) + δ :=
    (measureReal_mono hcover (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hBad_le hπ₂_le))
  rw [probReal_compl_eq_one_sub (measurableSet_of_countable Small)] at htot
  have hcast : (M : ℝ) = (2 * k * N ^ 2 : ℝ) := by
    dsimp [M]
    push_cast
    rfl
  change 1 - δ - 1 / (k : ℝ) ≤ μpi.real {S | B (empiricalJointType S) δ ≤
    (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) + (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0}
  rw [← hcast]
  change 1 - δ - 1 / (k : ℝ) ≤ μpi.real Small
  linarith

private lemma exists_fin_embedding_tail {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (P : Measure (α × β)) [IsProbabilityMeasure P]
    {M : ℕ} (hM_pos : 0 < M)
    {T : Set α} (hT_def : T = {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M})
    (hT_pos : 0 < P.fst.real T)
    {B_T : ℕ} (hB_T_le : (B_T : ℝ) ≤ (M : ℝ) * P.fst.real T) :
    Nonempty (Fin B_T ↪ T) := by
  classical
  subst hT_def
  by_cases hfin : {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}.Finite
  · let F := hfin.toFinset
    have hF_mem : ∀ x, x ∈ F ↔
        x ∈ {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} := fun x ↦
      hfin.mem_toFinset
    have hF_set : (F : Set α) = {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} := by
      ext x
      exact hF_mem x
    have hF_ne : F.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hT_emp : {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} = ∅ := by
        rw [← hF_set, hE, Finset.coe_empty]
      rw [hT_emp, measureReal_empty] at hT_pos
      exact lt_irrefl 0 hT_pos
    have hsum_T : P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} =
        ∑ x ∈ F, P.fst.real {x} := by
      rw [← hF_set, measureReal_def]
      have hbi : (F : Set α) = ⋃ x ∈ F, ({x} : Set α) := by
        ext a
        simp
      have hdisj : Set.PairwiseDisjoint (F : Set α) fun x : α ↦ ({x} : Set α) := by
        intro a _ b _ hab
        exact Set.disjoint_singleton.mpr hab
      rw [hbi, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    have hlt_sum : P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M} <
        ∑ _ ∈ F, ((1 : ℝ) / M) := by
      rw [hsum_T]
      exact Finset.sum_lt_sum_of_nonempty hF_ne fun x hx ↦ (hF_mem x).mp hx |>.2
    have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hlt_card : (M : ℝ) * P.fst.real {x : α | 0 < P.fst.real {x} ∧
        P.fst.real {x} < (1 : ℝ) / M} < (F.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, lt_div_iff₀ hMR_pos] at hlt_sum
      linarith
    have hB_lt : B_T < F.card := Nat.cast_lt.mp (lt_of_le_of_lt hB_T_le hlt_card)
    let eFin := F.equivFin
    refine ⟨⟨fun j ↦ ⟨(eFin.symm (Fin.castLE hB_lt.le j)).1,
      (hF_mem _).mp (eFin.symm (Fin.castLE hB_lt.le j)).2⟩, fun j₁ j₂ hj ↦ ?_⟩⟩
    dsimp only at hj
    have hj' : eFin.symm (Fin.castLE hB_lt.le j₁) = eFin.symm (Fin.castLE hB_lt.le j₂) :=
      Subtype.ext (Subtype.mk.inj hj)
    exact Fin.castLE_injective _ (eFin.symm.injective hj')
  · have hinf : {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}.Infinite := hfin
    exact ⟨(Fin.valEmbedding).trans hinf.natEmbedding⟩

private lemma large_tail_surrogate_props {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    {M B_T : ℕ} (hM_pos : 0 < M) (hB_T_pos : 0 < B_T)
    (e : Fin B_T ↪ {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M})
    (hB_T_le : (B_T : ℝ) ≤ (M : ℝ) *
      P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}) :
    let H : Set α := {x : α | (1 : ℝ) / M ≤ P.fst.real {x}}
    let μ : ℝ := P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}
    let ν : Measure (Fin B_T) := uniformOn Set.univ
    let g : (α × β) × Fin B_T → α × β := fun (p, j) ↦ (if p.1 ∈ H then p.1 else (e j).1, p.2)
    let P_tilde : Measure (α × β) := (P.prod ν).map g
    (∀ a : α, P_tilde.fst {a} ≠ 0 → (1 : ℝ) / M ≤ P_tilde.fst.real {a}) ∧
      (∀ a ∉ H, P_tilde.fst.real {a} ≤ μ / (B_T : ℝ)) ∧
      P_tilde.fst.real Hᶜ = μ := by
  let H : Set α := {x : α | (1 : ℝ) / M ≤ P.fst.real {x}}
  let μ : ℝ := P.fst.real {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}
  have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hB_TR_pos : (0 : ℝ) < B_T := Nat.cast_pos.mpr hB_T_pos
  have hμ_nn : 0 ≤ μ := measureReal_nonneg
  obtain ⟨_, hreal_Hc, _⟩ := measureReal_compl_partition P ((1 : ℝ) / M)
  have hNT : ∀ j : Fin B_T, (e j).1 ∉ H := fun j hxH ↦ by
    have hxT := (e j).2
    change (1 : ℝ) / M ≤ P.fst.real {(e j).1} at hxH
    change 0 < P.fst.real {(e j).1} ∧ P.fst.real {(e j).1} < (1 : ℝ) / M at hxT
    linarith
  have : Nonempty (Fin B_T) := ⟨⟨0, hB_T_pos⟩⟩
  let ν : Measure (Fin B_T) := uniformOn Set.univ
  let g : (α × β) × Fin B_T → α × β := fun (p, j) ↦ (if p.1 ∈ H then p.1 else (e j).1, p.2)
  let P_tilde : Measure (α × β) := (P.prod ν).map g
  have hν_sing : ∀ j : Fin B_T, ν.real {j} = 1 / (B_T : ℝ) := fun j ↦ by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hP_tilde_fst_H : ∀ a ∈ H, P_tilde.fst {a} = P.fst {a} := fun a ha ↦ by
    rw [Measure.fst_apply (measurableSet_singleton a),
      Measure.map_apply (measurable_of_countable g) (measurableSet_of_countable _)]
    have hpre : g ⁻¹' (Prod.fst ⁻¹' {a}) = (Prod.fst ⁻¹' {a}) ×ˢ (Set.univ : Set (Fin B_T)) := by
      ext ⟨p, j⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true, g]
      split_ifs with hp
      · rfl
      · constructor
        · intro heq
          exact False.elim (hNT j (heq ▸ ha))
        · intro heq
          exact False.elim (hp (heq ▸ ha))
    rw [hpre, Measure.prod_prod, measure_univ, mul_one,
      Measure.fst_apply (measurableSet_singleton a)]
  have hP_tilde_fst_range : ∀ j₀ : Fin B_T,
      P_tilde.fst {(e j₀).1} = P.fst Hᶜ * ν {j₀} := fun j₀ ↦ by
    rw [Measure.fst_apply (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable g) (measurableSet_of_countable _)]
    have hpre : g ⁻¹' (Prod.fst ⁻¹' {(e j₀).1}) =
        (Prod.fst ⁻¹' Hᶜ) ×ˢ ({j₀} : Set (Fin B_T)) := by
      ext ⟨p, j⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_compl_iff, g]
      split_ifs with hp
      · constructor
        · intro heq
          exact False.elim (hNT j₀ (heq ▸ hp))
        · rintro ⟨hnot, _⟩
          exact False.elim (hnot hp)
      · constructor
        · intro heq
          exact ⟨hp, e.injective (Subtype.ext heq)⟩
        · rintro ⟨_, rfl⟩
          rfl
    rw [hpre, Measure.prod_prod, Measure.fst_apply (measurableSet_of_countable Hᶜ)]
  have hP_tilde_fst_out : ∀ a ∉ H, (∀ j : Fin B_T, (e j).1 ≠ a) → P_tilde.fst {a} = 0 := by
    intro a haH hno
    rw [Measure.fst_apply (measurableSet_singleton a),
      Measure.map_apply (measurable_of_countable g) (measurableSet_of_countable _)]
    have hemp : g ⁻¹' (Prod.fst ⁻¹' {a}) = ∅ := by
      ext ⟨p, j⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, g]
      split_ifs with hp
      · exact fun h ↦ haH (h ▸ hp)
      · exact hno j
    rw [hemp, measure_empty]
  have hP_tilde_Hc : P_tilde.fst.real Hᶜ = μ := by
    rw [measureReal_def, Measure.fst_apply (measurableSet_of_countable Hᶜ),
      Measure.map_apply (measurable_of_countable g) (measurableSet_of_countable _)]
    have hpre : g ⁻¹' (Prod.fst ⁻¹' Hᶜ) = (Prod.fst ⁻¹' Hᶜ) ×ˢ (Set.univ : Set (Fin B_T)) := by
      ext ⟨p, j⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, g]
      split_ifs with hp
      · simp [hp]
      · simp [hp, hNT j]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.fst_apply (measurableSet_of_countable Hᶜ), ← measureReal_def, hreal_Hc]
  have hmin_tilde : ∀ a : α, P_tilde.fst {a} ≠ 0 → (1 : ℝ) / M ≤ P_tilde.fst.real {a} := by
    intro a ha0
    by_cases haH : a ∈ H
    · rw [measureReal_def, hP_tilde_fst_H a haH]
      exact haH
    · by_cases hrange : ∃ j₀ : Fin B_T, (e j₀).1 = a
      · rcases hrange with ⟨j₀, rfl⟩
        rw [measureReal_def, hP_tilde_fst_range j₀, ENNReal.toReal_mul, ← measureReal_def,
          ← measureReal_def, hreal_Hc, hν_sing j₀, mul_one_div, le_div_iff₀ hB_TR_pos]
        have h1 : (1 : ℝ) / (M : ℝ) * (B_T : ℝ) ≤ (1 / (M : ℝ)) * ((M : ℝ) * μ) :=
          mul_le_mul_of_nonneg_left hB_T_le (one_div_nonneg.mpr hMR_pos.le)
        rwa [← mul_assoc, one_div_mul_cancel hMR_pos.ne', one_mul] at h1
      · push Not at hrange
        exact False.elim (ha0 (hP_tilde_fst_out a haH hrange))
  have hmax_tilde : ∀ a ∉ H, P_tilde.fst.real {a} ≤ μ / (B_T : ℝ) := by
    intro a haH
    by_cases hrange : ∃ j₀ : Fin B_T, (e j₀).1 = a
    · rcases hrange with ⟨j₀, rfl⟩
      rw [measureReal_def, hP_tilde_fst_range j₀, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hreal_Hc, hν_sing j₀, mul_one_div]
    · push Not at hrange
      rw [measureReal_def, hP_tilde_fst_out a haH hrange, ENNReal.toReal_zero]
      exact div_nonneg hμ_nn hB_TR_pos.le
  exact ⟨hmin_tilde, hmax_tilde, hP_tilde_Hc⟩

/-- **Large-tail case of the worst-case lower bound**: when the total mass `μ` of light
first-coordinate atoms `0 < P.fst.real {x} < 1 / (2 * k * N ^ 2)` exceeds `1 / (k * N)`,
redistributing the tail mass uniformly over `B_T = ⌊2 * k * N ^ 2 * μ⌋` distinct tail atoms yields
a surrogate law `P_tilde` and product coupling preserving `empiricalJointType` outside an event
of probability at most `1 / k`. -/
theorem wclb_case_large_tail {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {k N : ℕ}
    (hk : 1 ≤ k) (hN : 2 ≤ N)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q})
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hT_gt : 1 / ((k : ℝ) * N) < P.fst.real {x : α | 0 < P.fst.real {x} ∧
      P.fst.real {x} < (1 : ℝ) / (2 * k * N ^ 2 : ℕ)}) :
    1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {S | B (empiricalJointType S) δ ≤
        (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) +
          (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0} := by
  let M : ℕ := 2 * k * N ^ 2
  have hM_one : 1 ≤ M := by
    have : 1 ≤ N := le_trans (by decide) hN
    dsimp [M]
    nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hN)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_one)
  let H : Set α := {x : α | (1 : ℝ) / M ≤ P.fst.real {x}}
  let T : Set α := {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < (1 : ℝ) / M}
  obtain ⟨_, hreal_Hc, _⟩ := measureReal_compl_partition P ((1 : ℝ) / M)
  let μ : ℝ := P.fst.real T
  have hμ_pos : 0 < μ := lt_trans (one_div_pos.mpr (mul_pos hk_pos hN_pos)) hT_gt
  have hμ_le_one : μ ≤ 1 := by simp [μ]
  have hM_cast : (M : ℝ) = 2 * (k : ℝ) * (N : ℝ) ^ 2 := by
    dsimp [M]
    push_cast
    rfl
  let x : ℝ := (M : ℝ) * μ
  have hx_gt : 4 < x := by
    have h1 : 2 * (N : ℝ) = (M : ℝ) * (1 / ((k : ℝ) * N)) := by
      rw [hM_cast]
      field_simp [hk_pos.ne', hN_pos.ne']
    have h2 : (M : ℝ) * (1 / ((k : ℝ) * N)) < x := mul_lt_mul_of_pos_left hT_gt hM_pos
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let B_T : ℕ := Nat.floor x
  have hB_T_ge : 4 ≤ B_T := Nat.le_floor (by norm_num; linarith)
  have hB_T_pos : 0 < B_T := lt_of_lt_of_le (by decide) hB_T_ge
  have hB_TR_pos : (0 : ℝ) < B_T := Nat.cast_pos.mpr hB_T_pos
  have hB_T_le : (B_T : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hB_T_gt : (3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ < (B_T : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    change x < (B_T : ℝ) + 1 at hlt
    have h34 : (3 / 4 : ℝ) * x < (B_T : ℝ) := by linarith
    have hid : (3 / 4 : ℝ) * x = (3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ := by
      dsimp [x]
      rw [hM_cast]
      ring
    linarith
  obtain ⟨e⟩ :=
    exists_fin_embedding_tail P (lt_of_lt_of_le Nat.zero_lt_one hM_one) rfl hμ_pos hB_T_le
  have hNT : ∀ j : Fin B_T, (e j).1 ∉ H := fun j hxH ↦ by
    have hxT := (e j).2
    change (1 : ℝ) / M ≤ P.fst.real {(e j).1} at hxH
    change 0 < P.fst.real {(e j).1} ∧ P.fst.real {(e j).1} < (1 : ℝ) / M at hxT
    linarith
  have : Nonempty (Fin B_T) := ⟨⟨0, hB_T_pos⟩⟩
  let ν : Measure (Fin B_T) := uniformOn Set.univ
  let g : (α × β) × Fin B_T → α × β := fun (p, j) ↦ (if p.1 ∈ H then p.1 else (e j).1, p.2)
  let P_tilde : Measure (α × β) := (P.prod ν).map g
  have : IsProbabilityMeasure P_tilde := inferInstance
  obtain ⟨hmin_tilde, hmax_tilde, hP_tilde_Hc⟩ := large_tail_surrogate_props P
    (lt_of_lt_of_le Nat.zero_lt_one hM_one) hB_T_pos e hB_T_le
  let C : ℝ := (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0
  let Small : Set (Fin N → α × β) := {S | B (empiricalJointType S) δ ≤ C}
  have htilde_compl := compl_small_le_of_fst_min hf hf1 hcont0 B hM_one hB P_tilde hmin_tilde
  have hmax_P : ∀ a ∉ H, P.fst.real {a} ≤ (1 : ℝ) / M := fun a haH ↦ by
    change ¬ (1 : ℝ) / M ≤ P.fst.real {a} at haH
    exact le_of_not_ge haH
  have hPure_P : (Measure.pi fun _ : Fin N ↦ P).real {S | ¬ PureSample H S} ≤
      1 / (4 * (k : ℝ)) := by
    have hbd := pi_not_pureSample_le P H N (one_div_nonneg.mpr hM_pos.le) hmax_P
    rw [hreal_Hc] at hbd
    have hstep : ((N : ℝ) ^ 2 / 2) * ((1 / (M : ℝ)) * μ) ≤ 1 / (4 * (k : ℝ)) := by
      have h1 : (1 / (M : ℝ)) * μ ≤ 1 / (M : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hμ_le_one (one_div_nonneg.mpr hM_pos.le)
      have h2 : ((N : ℝ) ^ 2 / 2) * ((1 / (M : ℝ)) * μ) ≤ ((N : ℝ) ^ 2 / 2) * (1 / (M : ℝ)) := by
        nlinarith
      refine h2.trans_eq ?_
      rw [hM_cast]
      field_simp [hk_pos.ne', hN_pos.ne']
      ring
    exact hbd.trans hstep
  have hPure_tilde : (Measure.pi fun _ : Fin N ↦ P_tilde).real {S | ¬ PureSample H S} ≤
      1 / (3 * (k : ℝ)) := by
    have hbd := pi_not_pureSample_le P_tilde H N (div_nonneg hμ_pos.le hB_TR_pos.le) hmax_tilde
    rw [hP_tilde_Hc] at hbd
    have hdenom_pos : 0 < (3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ := by positivity
    have hinv : μ / (B_T : ℝ) ≤ μ / ((3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ) :=
      div_le_div_of_nonneg_left hμ_pos.le hdenom_pos hB_T_gt.le
    have hstep : ((N : ℝ) ^ 2 / 2) * ((μ / (B_T : ℝ)) * μ) ≤ 1 / (3 * (k : ℝ)) := by
      have h1 : (μ / (B_T : ℝ)) * μ ≤ (μ / ((3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ)) * 1 :=
        mul_le_mul hinv hμ_le_one hμ_pos.le (div_nonneg hμ_pos.le hdenom_pos.le)
      have h2 : ((N : ℝ) ^ 2 / 2) * ((μ / (B_T : ℝ)) * μ) ≤
          ((N : ℝ) ^ 2 / 2) * (μ / ((3 / 2 : ℝ) * (k : ℝ) * (N : ℝ) ^ 2 * μ)) := by
        nlinarith
      refine h2.trans_eq ?_
      field_simp [hk_pos.ne', hN_pos.ne', hμ_pos.ne']
    exact hbd.trans hstep
  let Q_cpl : Measure (Fin N → (α × β) × Fin B_T) := Measure.pi fun _ : Fin N ↦ P.prod ν
  let π₁ : (Fin N → (α × β) × Fin B_T) → (Fin N → α × β) := fun ω r ↦ (ω r).1
  let π₂ : (Fin N → (α × β) × Fin B_T) → (Fin N → α × β) := fun ω r ↦ g (ω r)
  have hmap₁ : Q_cpl.map π₁ = Measure.pi fun _ : Fin N ↦ P := by
    dsimp [Q_cpl, π₁]
    rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ Measure.fst_prod)
  have hmap₂ : Q_cpl.map π₂ = Measure.pi fun _ : Fin N ↦ P_tilde := by
    dsimp [Q_cpl, π₂, P_tilde]
    rw [Measure.pi_map_pi fun _ ↦ (measurable_of_countable g).aemeasurable]
  have hcover : π₁ ⁻¹' Smallᶜ ⊆
      (π₁ ⁻¹' {S | ¬ PureSample H S}) ∪ (π₂ ⁻¹' {S | ¬ PureSample H S}) ∪ (π₂ ⁻¹' Smallᶜ) := by
    intro ω hω
    by_cases h1 : PureSample H (π₁ ω)
    · by_cases h2 : PureSample H (π₂ ω)
      · refine Or.inr ?_
        have hT_map : ∀ r : Fin N, (π₁ ω r).1 ∉ H → (π₂ ω r).1 ∉ H := fun r hr ↦ by
          dsimp [π₂, g]
          rw [ite_eq_right hr]
          exact hNT (ω r).2
        have htype : empiricalJointType (π₁ ω) = empiricalJointType (π₂ ω) :=
          empiricalJointType_eq_of_agree_or_disjoint_inj (π₁ ω) (π₂ ω)
            (fun _ ↦ rfl)
            (fun r hr ↦ ite_eq_left hr)
            hT_map
            (fun r₁ r₂ hr₁ hr₂ heq ↦ pureSample_inj h1 hr₁ hr₂ heq)
            (fun r₁ r₂ hr₁ hr₂ heq ↦ pureSample_inj h2 (hT_map r₁ hr₁) (hT_map r₂ hr₂) heq)
        simpa [Set.mem_preimage, Set.mem_compl_iff, Small, htype] using hω
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have hb1 : Q_cpl.real (π₁ ⁻¹' {S | ¬ PureSample H S}) ≤ 1 / (4 * (k : ℝ)) := by
    rw [measureReal_def, ← Measure.map_apply (measurable_of_countable π₁)
      (measurableSet_of_countable _), hmap₁, ← measureReal_def]
    exact hPure_P
  have hb2 : Q_cpl.real (π₂ ⁻¹' {S | ¬ PureSample H S}) ≤ 1 / (3 * (k : ℝ)) := by
    rw [measureReal_def, ← Measure.map_apply (measurable_of_countable π₂)
      (measurableSet_of_countable _), hmap₂, ← measureReal_def]
    exact hPure_tilde
  have hb3 : Q_cpl.real (π₂ ⁻¹' Smallᶜ) ≤ δ := by
    rw [measureReal_def, ← Measure.map_apply (measurable_of_countable π₂)
      (measurableSet_of_countable _), hmap₂, ← measureReal_def]
    exact htilde_compl
  have hQ_le : Q_cpl.real (π₁ ⁻¹' Smallᶜ) ≤ 1 / (4 * (k : ℝ)) + 1 / (3 * (k : ℝ)) + δ := by
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add hb1 hb2)) hb3
  have hP_le : (Measure.pi fun _ : Fin N ↦ P).real Smallᶜ ≤ δ + 1 / (k : ℝ) := by
    rw [measureReal_def, ← hmap₁, Measure.map_apply (measurable_of_countable π₁)
      (measurableSet_of_countable _), ← measureReal_def]
    have h712 : 1 / (4 * (k : ℝ)) + 1 / (3 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have hpos : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
      linarith [show 1 / (4 * (k : ℝ)) + 1 / (3 * (k : ℝ)) = (7 / 12 : ℝ) * (1 / (k : ℝ)) by ring]
    linarith
  rw [probReal_compl_eq_one_sub (measurableSet_of_countable Small)] at hP_le
  have hcast : (M : ℝ) = (2 * k * N ^ 2 : ℝ) := by
    dsimp [M]
    push_cast
    rfl
  change 1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
    {S | B (empiricalJointType S) δ ≤
      (1 / (2 * k * N ^ 2 : ℝ)) * f (2 * k * N ^ 2) + (1 - 1 / (2 * k * N ^ 2 : ℝ)) * f 0}
  rw [← hcast]
  change 1 - δ - 1 / (k : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real Small
  linarith

end Papers.arxiv_2508_05469
