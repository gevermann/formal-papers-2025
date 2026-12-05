module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Expected Cost of Greedy Online Facility Assignment on Regular Polygons
   (v3)", arXiv:2512.00506, https://arxiv.org/abs/2512.00506. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_00506.Model
public import Papers.arxiv_2512_00506.Piecewise
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Online Assignment Process, Value Function, and Main Recurrence

This module formalizes the random-arrival online facility assignment process of Section 3.3
(`sec:model_rule`), the value function `V(S)` of Section 4.1 (`sec:value_function`), Theorem 1
(`thm:recurrence`, `eq:Vrec`) of Section 4.2, and the unbiasedness of the direct Monte Carlo
estimator of Section 6.2 (`sec:alg_large`) from Riad, Rahat, and Hasan,
*Expected Cost of Greedy Online Facility Assignment on Regular Polygons* (`arXiv:2512.00506`).

Rather than defining `V(S)` circularly via the recurrence, we construct the genuine product
probability space `processMeasure n k` of `k` independent random arrivals `(edge, pos, tieBreak)`
— uniform edge in `Fin n`, Lebesgue-uniform position in `[0, 1]`, and uniform tie-breaking
permutation in `Equiv.Perm (Fin n)` — define the realized trajectory cost `totalCost S ω`, and
define `valueFn S` as its Bochner expectation under `processMeasure n (n - S.card)`. Theorem 1
(`expected_cost_recurrence`) is then proved by conditioning on the first arrival via Fubini's
theorem.

## Main definitions

- `ArrivalSample`, `ArrivalSeq`: sample spaces for single and `k`-step random arrivals.
- `arrivalMeasure`, `processMeasure`: genuine probability measures for single and `k`-step i.i.d.
  arrivals.
- `permMin`, `nextState`, `stateAfter`, `arrivalCost`, `totalCost`: the greedy online assignment
  dynamics and realized assignment costs.
- `valueFn`: expected remaining total assignment cost `V(S)`.
- `mcSampleMean`: the `R`-run Monte Carlo sample mean estimator `μ̂` (`sec:alg_large`).

## Main results

- `arrivalMeasure_apply_rect`: exact product-law characterization of `arrivalMeasure`.
- `valueFn_univ`: boundary condition `V(V) = 0`.
- `expected_cost_recurrence`: Theorem 1 (`thm:recurrence`, `eq:Vrec`).
- `expected_cost_recurrence_exact`: exact half-interval evaluation combining Theorem 1 with the
  piecewise-linear analysis of `Piecewise.lean`.
- `mcSampleMean_unbiased`: unbiasedness `𝔼[μ̂] = V(∅)` of the Monte Carlo estimator.
-/

public section

namespace Papers.arxiv_2512_00506

open Finset MeasureTheory

/-! ### Helper measure-transport lemmas -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} {f : β → ℝ}
    (hmp : MeasurePreserving φ μ ν) (hf : Integrable f ν) : Integrable (f ∘ φ) μ := by
  rw [← hmp.map_eq] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hmp.measurable.aemeasurable).mp hf

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} {f : β → ℝ}
    (hmp : MeasurePreserving φ μ ν) (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq] at hf ⊢
  exact (integral_map hmp.measurable.aemeasurable hf).symm

/-! ### Arrival sample space and probability measures -/

/-- A single random arrival sample on the regular `n`-gon: an edge `e ∈ Fin n`, a position
`t ∈ ℝ`, and a vertex permutation `π ∈ Equiv.Perm (Fin n)` used for uniform tie-breaking. -/
@[ext]
structure ArrivalSample (n : ℕ) where
  /-- The arrival edge index `i`, representing `(i, (i + 1) mod n)`. -/
  edge : Fin n
  /-- The arrival position along the edge (`0` at start, `1` at end). -/
  pos : ℝ
  /-- The vertex permutation resolving distance ties uniformly at random. -/
  tieBreak : Equiv.Perm (Fin n)

/-- Product σ-algebra on `ArrivalSample n`: discrete on `(edge, tieBreak)` and Borel on `pos`. -/
instance instMeasurableSpaceArrivalSample (n : ℕ) : MeasurableSpace (ArrivalSample n) :=
  MeasurableSpace.comap (fun a : ArrivalSample n ↦ (a.edge, a.tieBreak)) ⊤ ⊔
    MeasurableSpace.comap ArrivalSample.pos (inferInstance : MeasurableSpace ℝ)

/-- A sequence of `k` random arrivals on the regular `n`-gon. -/
abbrev ArrivalSeq (n k : ℕ) : Type := Fin k → ArrivalSample n

private lemma measurableSet_edge_tieBreak_eq {n : ℕ} (p : Fin n × Equiv.Perm (Fin n)) :
    MeasurableSet {a : ArrivalSample n | (a.edge, a.tieBreak) = p} :=
  (le_sup_left : MeasurableSpace.comap (fun a : ArrivalSample n ↦ (a.edge, a.tieBreak)) ⊤ ≤
    instMeasurableSpaceArrivalSample n) _ ⟨{p}, trivial, rfl⟩

private lemma measurableSet_pos_preimage {n : ℕ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (ArrivalSample.pos (n := n) ⁻¹' B) :=
  (le_sup_right : MeasurableSpace.comap ArrivalSample.pos (inferInstance : MeasurableSpace ℝ) ≤
    instMeasurableSpaceArrivalSample n) _ ⟨B, hB, rfl⟩

/-- Embedding `t ↦ ⟨e, t, π⟩` is measurable. -/
@[fun_prop]
theorem measurable_mkArrivalSample {n : ℕ} (e : Fin n) (π : Equiv.Perm (Fin n)) :
    Measurable (fun t : ℝ ↦ (⟨e, t, π⟩ : ArrivalSample n)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun t : ℝ ↦ (⟨e, t, π⟩ : ArrivalSample n))
      (MeasurableSpace.comap (fun a : ArrivalSample n ↦ (a.edge, a.tieBreak)) ⊤ ⊔
        MeasurableSpace.comap ArrivalSample.pos (inferInstance : MeasurableSpace ℝ)) ≤
      (inferInstance : MeasurableSpace ℝ)
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  refine sup_le ?_ ?_
  · have hconst : ((fun a : ArrivalSample n ↦ (a.edge, a.tieBreak)) ∘
        fun t : ℝ ↦ (⟨e, t, π⟩ : ArrivalSample n)) = fun _ ↦ (e, π) := rfl
    rw [hconst]
    exact fun s hs ↦ by
      rcases hs with ⟨u, _, rfl⟩
      by_cases h : (e, π) ∈ u
      · have : (fun _ : ℝ ↦ (e, π)) ⁻¹' u = Set.univ := by ext; simp [h]
        rw [this]; exact MeasurableSet.univ
      · have : (fun _ : ℝ ↦ (e, π)) ⁻¹' u = ∅ := by ext; simp [h]
        rw [this]; exact MeasurableSet.empty
  · have hid : (ArrivalSample.pos ∘ fun t : ℝ ↦ (⟨e, t, π⟩ : ArrivalSample n)) = id := rfl
    rw [hid, MeasurableSpace.comap_id]

/-- Measurability criterion on `ArrivalSample n`: a function is measurable whenever every
`(edge, tieBreak)`-slice `t ↦ f ⟨e, t, π⟩` is measurable. -/
theorem measurable_of_arrivalSample {n : ℕ} {β : Type*} [MeasurableSpace β]
    {f : ArrivalSample n → β}
    (hf : ∀ (e : Fin n) (π : Equiv.Perm (Fin n)), Measurable fun t : ℝ ↦ f ⟨e, t, π⟩) :
    Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s =
      ⋃ p : Fin n × Equiv.Perm (Fin n),
        ({a : ArrivalSample n | (a.edge, a.tieBreak) = p} ∩
          ArrivalSample.pos ⁻¹' ((fun t : ℝ ↦ f ⟨p.1, t, p.2⟩) ⁻¹' s)) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ha
      refine ⟨(a.edge, a.tieBreak), rfl, ?_⟩
      simpa using ha
    · rintro ⟨p, hp, hmem⟩
      have h1 : a.edge = p.1 := congrArg Prod.fst hp
      have h2 : a.tieBreak = p.2 := congrArg Prod.snd hp
      have haEq : a = ⟨p.1, a.pos, p.2⟩ := by
        cases a; simp_all
      rw [haEq]
      exact hmem
  rw [hEq]
  refine MeasurableSet.iUnion fun p ↦ MeasurableSet.inter (measurableSet_edge_tieBreak_eq p) ?_
  exact measurableSet_pos_preimage (hf p.1 p.2 hs)

/-- The single-arrival probability measure: uniform over `e ∈ Fin n`, Lebesgue-uniform over
`t ∈ [0, 1]`, and uniform over tie-breaking permutations `π ∈ Equiv.Perm (Fin n)`. -/
noncomputable def arrivalMeasure (n : ℕ) : Measure (ArrivalSample n) :=
  (((n * Nat.factorial n : ℕ) : ENNReal)⁻¹) •
    ∑ p : Fin n × Equiv.Perm (Fin n),
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ (⟨p.1, t, p.2⟩ : ArrivalSample n))

/-- Product-law characterization of `arrivalMeasure n` on measurable rectangles. -/
theorem arrivalMeasure_apply_rect {n : ℕ} (A : Finset (Fin n)) {B : Set ℝ}
    (hB : MeasurableSet B) (C : Finset (Equiv.Perm (Fin n))) :
    arrivalMeasure n {a : ArrivalSample n | a.edge ∈ A ∧ a.pos ∈ B ∧ a.tieBreak ∈ C} =
      (((A.card * C.card : ℕ) : ENNReal) / ((n * Nat.factorial n : ℕ) : ENNReal)) *
        volume (B ∩ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ArrivalSample n) := {a | a.edge ∈ A ∧ a.pos ∈ B ∧ a.tieBreak ∈ C}
  have hS : MeasurableSet S := by
    have hEq : S = ⋃ p : Fin n × Equiv.Perm (Fin n),
        if p.1 ∈ A ∧ p.2 ∈ C then
          ({a : ArrivalSample n | (a.edge, a.tieBreak) = p} ∩ ArrivalSample.pos ⁻¹' B)
        else ∅ := by
      ext a
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨haA, haB, haC⟩
        refine ⟨(a.edge, a.tieBreak), ?_⟩
        simp [haA, haB, haC]
      · rintro ⟨p, hp⟩
        by_cases hAC : p.1 ∈ A ∧ p.2 ∈ C
        · simp only [hAC] at hp
          rcases hp with ⟨hpeq, haB⟩
          have h1 : a.edge = p.1 := congrArg Prod.fst hpeq
          have h2 : a.tieBreak = p.2 := congrArg Prod.snd hpeq
          exact ⟨h1 ▸ hAC.1, haB, h2 ▸ hAC.2⟩
        · simp [hAC] at hp
    rw [hEq]
    refine MeasurableSet.iUnion fun p ↦ ?_
    split_ifs
    · exact MeasurableSet.inter (measurableSet_edge_tieBreak_eq p) (measurableSet_pos_preimage hB)
    · exact MeasurableSet.empty
  unfold arrivalMeasure
  rw [smul_apply, finset_sum_measure_apply]
  have hterm : ∀ p : Fin n × Equiv.Perm (Fin n),
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ (⟨p.1, t, p.2⟩ : ArrivalSample n)))
          S =
        if p.1 ∈ A ∧ p.2 ∈ C then volume (B ∩ Set.Icc (0 : ℝ) 1) else 0 := by
    intro p
    rw [Measure.map_apply (measurable_mkArrivalSample p.1 p.2) hS]
    split_ifs with hAC
    · have hpre : (fun t : ℝ ↦ (⟨p.1, t, p.2⟩ : ArrivalSample n)) ⁻¹' S = B := by
        ext t; simp [S, hAC.1, hAC.2]
      rw [hpre, Measure.restrict_apply hB]
    · have hpre : (fun t : ℝ ↦ (⟨p.1, t, p.2⟩ : ArrivalSample n)) ⁻¹' S = ∅ := by
        ext t
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _, h2⟩
        exact hAC ⟨h1, h2⟩
      rw [hpre, measure_empty]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin n) ↦ p.1 ∈ A ∧ p.2 ∈ C).card =
      A.card * C.card := by
    have hEq : (Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin n) ↦ p.1 ∈ A ∧ p.2 ∈ C) =
        A ×ˢ C := by
      ext p; simp
    rw [hEq, Finset.card_product]
  rw [hcard, smul_eq_mul, div_eq_mul_inv]
  ring

/-- `arrivalMeasure n` is a probability measure whenever `NeZero n`. -/
instance instIsProbabilityMeasureArrivalMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (arrivalMeasure n) := by
  constructor
  have huniv : (Set.univ : Set (ArrivalSample n)) =
      {a : ArrivalSample n |
        a.edge ∈ Finset.univ ∧ a.pos ∈ Set.univ ∧ a.tieBreak ∈ Finset.univ} := by
    ext a; simp
  rw [huniv, arrivalMeasure_apply_rect Finset.univ MeasurableSet.univ Finset.univ]
  have hcard : (Finset.univ : Finset (Fin n)).card *
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n * Nat.factorial n := by
    simp [Fintype.card_perm]
  have hpos : 0 < n * Nat.factorial n := Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)
  have hne0 : ((n * Nat.factorial n : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnetop : ((n * Nat.factorial n : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard, ENNReal.div_self hne0 hnetop, one_mul, Set.univ_inter, Real.volume_Icc]
  norm_num

/-- Product probability measure for `k` independent random arrivals on the regular `n`-gon. -/
noncomputable def processMeasure (n k : ℕ) : Measure (ArrivalSeq n k) :=
  Measure.pi (fun _ : Fin k ↦ arrivalMeasure n)

/-- `processMeasure n k` is a probability measure whenever `NeZero n`. -/
instance instIsProbabilityMeasureProcessMeasure (n k : ℕ) [NeZero n] :
    IsProbabilityMeasure (processMeasure n k) := by
  unfold processMeasure
  infer_instance

/-- Integrability criterion for `arrivalMeasure n`. -/
theorem integrable_arrivalMeasure_iff {n : ℕ} [NeZero n] {f : ArrivalSample n → ℝ}
    (hf : Measurable f) :
    Integrable f (arrivalMeasure n) ↔
      ∀ (e : Fin n) (π : Equiv.Perm (Fin n)),
        IntegrableOn (fun t : ℝ ↦ f ⟨e, t, π⟩) (Set.Icc (0 : ℝ) 1) volume := by
  unfold arrivalMeasure
  have hpos : 0 < n * Nat.factorial n := Nat.mul_pos (NeZero.pos n) (Nat.factorial_pos n)
  have hne0 : (((n * Nat.factorial n : ℕ) : ENNReal)⁻¹) ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ENNReal.natCast_ne_top _
  have hnetop : (((n * Nat.factorial n : ℕ) : ENNReal)⁻¹) ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast hpos.ne'
  rw [integrable_smul_measure hne0 hnetop, integrable_finsetSum_measure]
  constructor
  · intro h e π
    have hmap := h (e, π) (Finset.mem_univ _)
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_mkArrivalSample e π).aemeasurable).mp hmap
  · intro h p _
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_mkArrivalSample p.1 p.2).aemeasurable).mpr (h p.1 p.2)

/-- Exact integral formula for `arrivalMeasure n` in terms of finite sums and `[0, 1]`
interval integrals. -/
theorem integral_arrivalMeasure {n : ℕ} [NeZero n] {f : ArrivalSample n → ℝ}
    (hf : Measurable f) (hint : Integrable f (arrivalMeasure n)) :
    ∫ a, f a ∂(arrivalMeasure n) =
      ((n : ℝ)⁻¹ * ((Nat.factorial n : ℝ)⁻¹)) *
        ∑ e : Fin n, ∑ π : Equiv.Perm (Fin n), ∫ t in (0 : ℝ)..1, f ⟨e, t, π⟩ := by
  have hint_slice := (integrable_arrivalMeasure_iff hf).mp hint
  unfold arrivalMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · have hterm : ∀ p : Fin n × Equiv.Perm (Fin n),
        ∫ a, f a ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).map
            (fun t : ℝ ↦ (⟨p.1, t, p.2⟩ : ArrivalSample n))) =
          ∫ t in (0 : ℝ)..1, f ⟨p.1, t, p.2⟩ := by
      intro p
      rw [integral_map (measurable_mkArrivalSample p.1 p.2).aemeasurable hf.aestronglyMeasurable,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_mul, mul_inv]
  · intro p _
    exact (integrable_map_measure hf.aestronglyMeasurable
      (measurable_mkArrivalSample p.1 p.2).aemeasurable).mpr (hint_slice p.1 p.2)

/-! ### Uniform permutation tie-breaking -/

/-- The unique vertex in a nonempty finite set `M ⊆ Fin n` minimizing `π v`. -/
def permMin {n : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty) (π : Equiv.Perm (Fin n)) : Fin n :=
  π.symm ((M.image π).min' (hM.image π))

/-- `permMin M hM π` belongs to `M`. -/
theorem permMin_mem {n : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty) (π : Equiv.Perm (Fin n)) :
    permMin M hM π ∈ M := by
  unfold permMin
  obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hM.image π))
  rw [← hveq, Equiv.symm_apply_apply]
  exact hv

/-- Characterization of `permMin M hM π = v`: `v ∈ M` and `π v ≤ π u` for all `u ∈ M`. -/
theorem permMin_eq_iff {n : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty) (π : Equiv.Perm (Fin n))
    (v : Fin n) : permMin M hM π = v ↔ v ∈ M ∧ ∀ u ∈ M, π v ≤ π u := by
  constructor
  · rintro rfl
    refine ⟨permMin_mem M hM π, fun u hu ↦ ?_⟩
    unfold permMin
    rw [Equiv.apply_symm_apply]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hu)
  · rintro ⟨hv, hmin⟩
    unfold permMin
    rw [Equiv.symm_apply_eq]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem π hv)
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact hmin u hu

/-- By `S_n` symmetry, every vertex `v ∈ M` wins uniform permutation tie-breaking for exactly
`n! / |M|` permutations. -/
theorem card_filter_permMin_eq {n : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty)
    {v : Fin n} (hv : v ∈ M) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card * M.card =
      Nat.factorial n := by
  have heq : ∀ u ∈ M,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = u).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card := by
    intro u hu
    refine Finset.card_bij (fun π _ ↦ π * Equiv.swap u v) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, (permMin_eq_iff M hM _ v).mpr ⟨hv, fun w hw ↦ ?_⟩⟩
      have hπmin := ((permMin_eq_iff M hM π u).mp hπ.2).2
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      by_cases hwu : w = u
      · rw [hwu, Equiv.swap_apply_left]; exact hπmin v hv
      · by_cases hwv : w = v
        · rw [hwv, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact hπmin w hw
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * Equiv.swap u v, ?_, by simp [mul_assoc]⟩
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, (permMin_eq_iff M hM _ u).mpr ⟨hu, fun w hw ↦ ?_⟩⟩
      have hσmin := ((permMin_eq_iff M hM σ v).mp hσ.2).2
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      by_cases hwu : w = u
      · rw [hwu, Equiv.swap_apply_left]
      · by_cases hwv : w = v
        · rw [hwv, Equiv.swap_apply_right]; exact hσmin u hu
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; exact hσmin w hw
  have hsum : ∑ u ∈ M,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = u).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun π _ ↦ permMin_mem M hM π)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin] at hsum
  linarith

/-- Averaging any function `g (permMin M hM π)` over all `π ∈ Equiv.Perm (Fin n)` equals the
uniform average over `v ∈ M`. -/
theorem avg_permMin {n : ℕ} (M : Finset (Fin n)) (hM : M.Nonempty) (g : Fin n → ℝ) :
    ((Nat.factorial n : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n), g (permMin M hM π) =
      ∑ v ∈ M, ((M.card : ℝ)⁻¹) * g v := by
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hMpos : (M.card : ℝ) ≠ 0 := by exact_mod_cast hM.card_pos.ne'
  have hfib : ∑ π : Equiv.Perm (Fin n), g (permMin M hM π) =
      ∑ v ∈ M, ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ) *
        g v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π ↦ permMin M hM π)
      (fun π _ ↦ permMin_mem M hM π)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    calc
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v),
          g (permMin M hM π)
        = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v), g v := by
            refine Finset.sum_congr rfl fun π hπ ↦ ?_
            rw [(Finset.mem_filter.mp hπ).2]
      _ = ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ) *
            g v := by simp
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hcard : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ) *
      (M.card : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast card_filter_permMin_eq M hM hv
  have hratio : (Nat.factorial n : ℝ)⁻¹ *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ) =
      (M.card : ℝ)⁻¹ := by
    apply mul_left_cancel₀ hMpos
    calc
      (M.card : ℝ) * ((Nat.factorial n : ℝ)⁻¹ *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ))
        = (Nat.factorial n : ℝ)⁻¹ *
            (((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permMin M hM π = v).card : ℝ) *
              (M.card : ℝ)) := by ring
      _ = (Nat.factorial n : ℝ)⁻¹ * (Nat.factorial n : ℝ) := by rw [hcard]
      _ = 1 := inv_mul_cancel₀ hfact
      _ = (M.card : ℝ) * (M.card : ℝ)⁻¹ := (mul_inv_cancel₀ hMpos).symm
  rw [← mul_assoc, hratio]

/-! ### Greedy online assignment dynamics and value function -/

/-- One step of the greedy online assignment rule: given occupancy state `S` and arrival sample
`a`, mark the tie-broken nearest free facility occupied (leaving `S` unchanged if `S = V`). -/
noncomputable def nextState {n : ℕ} (S : Finset (Fin n)) (a : ArrivalSample n) : Finset (Fin n) :=
  if h : (argminVertices S a.edge a.pos).Nonempty then
    insert (permMin (argminVertices S a.edge a.pos) h a.tieBreak) S
  else
    S

/-- When `S.card < n`, `nextState S a` adds one free vertex, increasing cardinality by `1`. -/
theorem card_nextState {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) (a : ArrivalSample n) :
    (nextState S a).card = S.card + 1 := by
  have hne := argminVertices_nonempty hS a.edge a.pos
  unfold nextState
  simp only [hne, ↓reduceDIte]
  have hv : permMin (argminVertices S a.edge a.pos) hne a.tieBreak ∉ S :=
    Finset.mem_compl.mp (argminVertices_subset_compl S a.edge a.pos (permMin_mem _ hne _))
  exact Finset.card_insert_of_notMem hv

/-- Averaging any state-continuation function over tie-breaking permutations yields the
`assignProb`-weighted sum over `v ∈ Sᶜ`. -/
theorem avg_nextState_tieBreak {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    (e : Fin n) (t : ℝ) (f : Finset (Fin n) → ℝ) :
    ((Nat.factorial n : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n), f (nextState S ⟨e, t, π⟩) =
      ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S) := by
  have hne := argminVertices_nonempty hS e t
  have hnext : ∀ π : Equiv.Perm (Fin n),
      f (nextState S ⟨e, t, π⟩) =
        f (insert (permMin (argminVertices S e t) hne π) S) := by
    intro π
    unfold nextState
    simp only [hne, ↓reduceDIte]
  simp_rw [hnext]
  rw [avg_permMin (argminVertices S e t) hne (fun v ↦ f (insert v S))]
  classical
  have hflt : Sᶜ.filter (fun v ↦ v ∈ argminVertices S e t) = argminVertices S e t := by
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv ↦ argminVertices_subset_compl S e t hv
  calc
    ∑ v ∈ argminVertices S e t, ((argminVertices S e t).card : ℝ)⁻¹ * f (insert v S)
      = ∑ v ∈ Sᶜ.filter (fun v ↦ v ∈ argminVertices S e t),
          ((argminVertices S e t).card : ℝ)⁻¹ * f (insert v S) := by rw [hflt]
    _ = ∑ v ∈ Sᶜ, if v ∈ argminVertices S e t
          then ((argminVertices S e t).card : ℝ)⁻¹ * f (insert v S) else 0 := by
          rw [← Finset.sum_filter]
    _ = ∑ v ∈ Sᶜ, assignProb S e t v * f (insert v S) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : v ∈ argminVertices S e t
          · simp [hv, assignProb_of_mem_argmin hv]
          · simp [hv, assignProb_of_not_mem_argmin hv]

/-- Occupancy state after `j` arrivals from sequence `ω`, starting at state `S`. -/
noncomputable def stateAfter {n : ℕ} (S : Finset (Fin n)) :
    ∀ {k : ℕ}, ArrivalSeq n k → ℕ → Finset (Fin n)
  | _, _, 0 => S
  | k, ω, j + 1 =>
    if hj : j < k then nextState (stateAfter S ω j) (ω ⟨j, hj⟩)
    else stateAfter S ω j

/-- Shifting a `(k + 1)`-arrival sequence by one step matches `stateAfter` from `nextState`. -/
theorem stateAfter_succ_tail {n k : ℕ} (S : Finset (Fin n)) (ω : ArrivalSeq n (k + 1)) (j : ℕ) :
    stateAfter S ω (j + 1) = stateAfter (nextState S (ω 0)) (Fin.tail ω) j := by
  induction j with
  | zero =>
    simp [stateAfter]
  | succ j ih =>
    unfold stateAfter
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj1, ↓reduceDIte]
      rw [ih]
      rfl
    · have hj1 : ¬ j + 1 < k + 1 := fun h ↦ hj (Nat.lt_of_succ_lt_succ h)
      simp only [hj, hj1, ↓reduceDIte]
      exact ih

/-- The immediate travel distance paid by arrival `j` (0-indexed) along sequence `ω` starting from
occupancy state `S`. -/
noncomputable def arrivalCost {n : ℕ} (S : Finset (Fin n)) {k : ℕ}
    (ω : ArrivalSeq n k) (j : Fin k) : ℝ :=
  immediateCost (stateAfter S ω j.val) (ω j).edge (ω j).pos

/-- The first arrival pays `immediateCost S (ω 0).edge (ω 0).pos`. -/
theorem arrivalCost_zero {n k : ℕ} (S : Finset (Fin n)) (ω : ArrivalSeq n (k + 1)) :
    arrivalCost S ω 0 = immediateCost S (ω 0).edge (ω 0).pos := by
  unfold arrivalCost stateAfter
  rfl

/-- Arrival `j.succ` along `ω` equals arrival `j` along `Fin.tail ω` starting from
`nextState S (ω 0)`. -/
theorem arrivalCost_succ {n k : ℕ} (S : Finset (Fin n)) (ω : ArrivalSeq n (k + 1)) (j : Fin k) :
    arrivalCost S ω j.succ = arrivalCost (nextState S (ω 0)) (Fin.tail ω) j := by
  unfold arrivalCost
  rw [Fin.val_succ, stateAfter_succ_tail]
  rfl

/-- The total assignment cost incurred over all `k` arrivals of `ω` starting from state `S`. -/
noncomputable def totalCost {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (ω : ArrivalSeq n k) : ℝ :=
  ∑ j : Fin k, arrivalCost S ω j

/-- `totalCost` for `0` arrivals is `0`. -/
@[simp]
theorem totalCost_zero {n : ℕ} (S : Finset (Fin n)) (ω : ArrivalSeq n 0) :
    totalCost S ω = 0 := by
  unfold totalCost
  simp

/-- One-step additive decomposition of `totalCost` on a `(k + 1)`-arrival sequence. -/
theorem totalCost_succ {n k : ℕ} (S : Finset (Fin n)) (ω : ArrivalSeq n (k + 1)) :
    totalCost S ω =
      immediateCost S (ω 0).edge (ω 0).pos + totalCost (nextState S (ω 0)) (Fin.tail ω) := by
  unfold totalCost
  rw [Fin.sum_univ_succ, arrivalCost_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ arrivalCost_succ S ω j

/-- The value function `V(S)`: the expected remaining total assignment cost starting from
occupancy state `S` until all `n` facilities are occupied (`sec:value_function`). -/
noncomputable def valueFn {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  ∫ ω, totalCost S ω ∂(processMeasure n (n - S.card))

/-- Boundary condition (`thm:recurrence`): when all facilities are occupied (`S = V`),
`V(V) = 0`. -/
@[simp]
theorem valueFn_univ {n : ℕ} : valueFn (Finset.univ : Finset (Fin n)) = 0 := by
  unfold valueFn
  have hcard : n - (Finset.univ : Finset (Fin n)).card = 0 := by simp
  rw [hcard]
  simp

/-! ### Measurability, integrability, and one-step conditioning -/

private lemma measurableSet_argminVertices_eq {n : ℕ} (S : Finset (Fin n)) (e : Fin n)
    (M : Finset (Fin n)) : MeasurableSet {t : ℝ | argminVertices S e t = M} := by
  by_cases hsub : M ⊆ Sᶜ
  · have hEq : {t : ℝ | argminVertices S e t = M} =
        (⋂ v ∈ M, {t : ℝ | edgeWalkDist e t v = immediateCost S e t}) ∩
        (⋂ v ∈ Sᶜ \ M, {t : ℝ | edgeWalkDist e t v ≠ immediateCost S e t}) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
      constructor
      · intro h
        refine ⟨fun v hv ↦ ?_, fun v ⟨hv, hvM⟩ ↦ ?_⟩
        · exact (mem_argminVertices_iff.mp (h ▸ hv)).2
        · intro heq
          exact hvM (h ▸ mem_argminVertices_iff.mpr ⟨hv, heq⟩)
      · rintro ⟨h1, h2⟩
        ext v
        rw [mem_argminVertices_iff]
        constructor
        · rintro ⟨hv, heq⟩
          by_contra hvM
          exact h2 v ⟨hv, hvM⟩ heq
        · intro hvM
          exact ⟨hsub hvM, h1 v hvM⟩
    rw [hEq]
    refine MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter M fun v _ ↦ ?_
      exact measurableSet_eq_fun (continuous_edgeWalkDist e v).measurable
        (continuous_immediateCost S e).measurable
    · refine Finset.measurableSet_biInter (Sᶜ \ M) fun v _ ↦ ?_
      exact (measurableSet_eq_fun (continuous_edgeWalkDist e v).measurable
        (continuous_immediateCost S e).measurable).compl
  · have hemp : {t : ℝ | argminVertices S e t = M} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hsub (h ▸ argminVertices_subset_compl S e t)
    rw [hemp]
    exact MeasurableSet.empty

private lemma measurableSet_nextState_eq {n : ℕ} (S T : Finset (Fin n)) :
    MeasurableSet {a : ArrivalSample n | nextState S a = T} := by
  have hmeas : Measurable (fun a : ArrivalSample n ↦ if nextState S a = T then (1 : ℝ) else 0) := by
    refine measurable_of_arrivalSample fun e π ↦ ?_
    have hset : MeasurableSet {t : ℝ | nextState S ⟨e, t, π⟩ = T} := by
      have hEq : {t : ℝ | nextState S ⟨e, t, π⟩ = T} =
          ⋃ M ∈ (Finset.univ.filter fun M : Finset (Fin n) ↦
            (if h : M.Nonempty then insert (permMin M h π) S else S) = T),
            {t : ℝ | argminVertices S e t = M} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨argminVertices S e t, ?_, rfl⟩
          simpa [nextState] using h
        · rintro ⟨M, hM, htM⟩
          unfold nextState
          simpa [htM] using hM
      rw [hEq]
      exact Finset.measurableSet_biUnion _ fun M _ ↦ measurableSet_argminVertices_eq S e M
    exact measurable_const.ite hset measurable_const
  have hpre : {a : ArrivalSample n | nextState S a = T} =
      (fun a : ArrivalSample n ↦ if nextState S a = T then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext a; simp
  rw [hpre]
  exact hmeas (measurableSet_singleton 1)

/-- `a ↦ immediateCost S a.edge a.pos` is measurable on `ArrivalSample n`. -/
@[fun_prop]
theorem measurable_immediateCost_sample {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun a : ArrivalSample n ↦ immediateCost S a.edge a.pos) :=
  measurable_of_arrivalSample fun e _ ↦ (continuous_immediateCost S e).measurable

/-- `a ↦ immediateCost S a.edge a.pos` is integrable under `arrivalMeasure n`. -/
theorem integrable_immediateCost_sample {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    Integrable (fun a : ArrivalSample n ↦ immediateCost S a.edge a.pos) (arrivalMeasure n) := by
  rw [integrable_arrivalMeasure_iff (measurable_immediateCost_sample S)]
  intro e _
  exact (continuous_immediateCost S e).continuousOn.integrableOn_Icc

/-- Measurability of `arrivalCost S · j` on `ArrivalSeq n k`. -/
@[fun_prop]
theorem measurable_arrivalCost {n k : ℕ} (S : Finset (Fin n)) (j : Fin k) :
    Measurable (fun ω : ArrivalSeq n k ↦ arrivalCost S ω j) := by
  induction k generalizing S with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · have hEq : (fun ω : ArrivalSeq n (k + 1) ↦ arrivalCost S ω 0) =
          (fun a : ArrivalSample n ↦ immediateCost S a.edge a.pos) ∘ (fun ω ↦ ω 0) := by
        ext ω; exact arrivalCost_zero S ω
      rw [hEq]
      exact (measurable_immediateCost_sample S).comp (measurable_pi_apply 0)
    · intro j'
      have hEq : (fun ω : ArrivalSeq n (k + 1) ↦ arrivalCost S ω j'.succ) =
          fun ω ↦ ∑ T : Finset (Fin n),
            (if nextState S (ω 0) = T then (1 : ℝ) else 0) * arrivalCost T (Fin.tail ω) j' := by
        ext ω
        rw [arrivalCost_succ]
        rw [Finset.sum_eq_single (nextState S (ω 0))]
        · simp
        · intro T _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEq]
      refine Finset.measurable_sum Finset.univ fun T _ ↦ Measurable.mul ?_ ?_
      · have hset : MeasurableSet {ω : ArrivalSeq n (k + 1) | nextState S (ω 0) = T} := by
          change MeasurableSet ((fun ω : ArrivalSeq n (k + 1) ↦ ω 0) ⁻¹' {a | nextState S a = T})
          exact (measurable_pi_apply (0 : Fin (k + 1))) (measurableSet_nextState_eq S T)
        exact measurable_const.ite hset measurable_const
      · have htail : Measurable (fun ω : ArrivalSeq n (k + 1) ↦ Fin.tail ω) :=
          Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.succ
        exact (ih T j').comp htail

/-- Measurability of `totalCost S` on `ArrivalSeq n k`. -/
@[fun_prop]
theorem measurable_totalCost {n k : ℕ} (S : Finset (Fin n)) :
    Measurable (fun ω : ArrivalSeq n k ↦ totalCost S ω) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_arrivalCost S j

private lemma integrable_comp_nextState {n k : ℕ} [NeZero n] (S : Finset (Fin n))
    {F : Finset (Fin n) → ArrivalSeq n k → ℝ}
    (hF_meas : ∀ T, Measurable (F T))
    (hF_int : ∀ T, Integrable (F T) (processMeasure n k)) :
    Integrable (fun p : ArrivalSample n × ArrivalSeq n k ↦ F (nextState S p.1) p.2)
      ((arrivalMeasure n).prod (processMeasure n k)) := by
  have hmeas : Measurable (fun p : ArrivalSample n × ArrivalSeq n k ↦ F (nextState S p.1) p.2) := by
    have hEq : (fun p : ArrivalSample n × ArrivalSeq n k ↦ F (nextState S p.1) p.2) =
        fun p ↦ ∑ T : Finset (Fin n),
          (if nextState S p.1 = T then (1 : ℝ) else 0) * F T p.2 := by
      ext p
      rw [Finset.sum_eq_single (nextState S p.1)]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq]
    refine Finset.measurable_sum Finset.univ fun T _ ↦ Measurable.mul ?_ ?_
    · exact measurable_const.ite (measurable_fst (measurableSet_nextState_eq S T)) measurable_const
    · exact (hF_meas T).comp measurable_snd
  have hdom : Integrable
      (fun p : ArrivalSample n × ArrivalSeq n k ↦ ∑ T : Finset (Fin n), ‖F T p.2‖)
      ((arrivalMeasure n).prod (processMeasure n k)) := by
    have hsum : Integrable (fun ω' : ArrivalSeq n k ↦ ∑ T : Finset (Fin n), ‖F T ω'‖)
        (processMeasure n k) :=
      integrable_finsetSum Finset.univ fun T _ ↦ (hF_int T).norm
    exact hsum.comp_snd (arrivalMeasure n)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  exact Finset.single_le_sum (fun T _ ↦ norm_nonneg (F T p.2)) (Finset.mem_univ (nextState S p.1))

/-- Integrability of `arrivalCost S · j` under `processMeasure n k`. -/
theorem integrable_arrivalCost {n k : ℕ} [NeZero n] (S : Finset (Fin n)) (j : Fin k) :
    Integrable (fun ω : ArrivalSeq n k ↦ arrivalCost S ω j) (processMeasure n k) := by
  induction k generalizing S with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · have hEq : (fun ω : ArrivalSeq n (k + 1) ↦ arrivalCost S ω 0) =
          (fun a : ArrivalSample n ↦ immediateCost S a.edge a.pos) ∘ (fun ω ↦ ω 0) := by
        ext ω; exact arrivalCost_zero S ω
      rw [hEq]
      have hmp : MeasurePreserving (Function.eval (0 : Fin (k + 1)))
          (processMeasure n (k + 1)) (arrivalMeasure n) :=
        measurePreserving_eval (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
      exact integrable_comp_mp hmp (integrable_immediateCost_sample S)
    · intro j'
      have hmp : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ArrivalSample n) 0)
          (processMeasure n (k + 1))
          ((arrivalMeasure n).prod (processMeasure n k)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
      have hint_prod := integrable_comp_nextState S (F := fun T ω' ↦ arrivalCost T ω' j')
        (fun T ↦ measurable_arrivalCost T j') (fun T ↦ ih T j')
      have hEq : (fun ω : ArrivalSeq n (k + 1) ↦ arrivalCost S ω j'.succ) =
          (fun p : ArrivalSample n × ArrivalSeq n k ↦ arrivalCost (nextState S p.1) p.2 j') ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ArrivalSample n) 0) := by
        ext ω
        exact arrivalCost_succ S ω j'
      rw [hEq]
      exact integrable_comp_mp hmp hint_prod

/-- Integrability of `totalCost S` under `processMeasure n k`. -/
theorem integrable_totalCost {n k : ℕ} [NeZero n] (S : Finset (Fin n)) :
    Integrable (fun ω : ArrivalSeq n k ↦ totalCost S ω) (processMeasure n k) :=
  integrable_finsetSum Finset.univ fun j _ ↦ integrable_arrivalCost S j

/-- Additive decomposition of `valueFn S` into the sum of expected per-arrival costs
`∑ k, 𝔼[C_{k+1}]`. -/
theorem valueFn_eq_sum_expected_arrivalCost {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    valueFn S =
      ∑ j : Fin (n - S.card), ∫ ω, arrivalCost S ω j ∂(processMeasure n (n - S.card)) := by
  unfold valueFn totalCost
  exact integral_finsetSum Finset.univ fun j _ ↦ integrable_arrivalCost S j

/-- When exactly one facility remains free (`S.card + 1 = n`), `V(S)` equals the expected cost of
a single arrival from `S`. -/
theorem valueFn_eq_expected_single_arrival {n : ℕ} (S : Finset (Fin n))
    (hS : S.card + 1 = n) :
    valueFn S = ∫ ω, arrivalCost S ω 0 ∂(processMeasure n 1) := by
  have hcard : n - S.card = 1 := by omega
  unfold valueFn
  rw [hcard]
  congr 1
  ext ω
  unfold totalCost
  simp

/-- Unified one-step conditioning identity: conditioning any integrable trajectory functional
`F (nextState S (ω 0)) (Fin.tail ω)` on the first arrival `(E, T)` and tie-breaking yields
the edge-averaged `[0, 1]` integral weighted by `assignProb`. -/
theorem integral_step_cond {n k : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.card < n)
    {F : Finset (Fin n) → ArrivalSeq n k → ℝ}
    (hF_meas : ∀ T, Measurable (F T))
    (hF_int : ∀ T, Integrable (F T) (processMeasure n k)) :
    ∫ ω, F (nextState S (ω 0)) (Fin.tail ω) ∂(processMeasure n (k + 1)) =
      (n : ℝ)⁻¹ * ∑ e : Fin n, ∫ t in (0 : ℝ)..1,
        ∑ v ∈ Sᶜ, assignProb S e t v * ∫ ω', F (insert v S) ω' ∂(processMeasure n k) := by
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ArrivalSample n) 0
  have hmp : MeasurePreserving eSplit (processMeasure n (k + 1))
      ((arrivalMeasure n).prod (processMeasure n k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
  have hint_prod := integrable_comp_nextState S hF_meas hF_int
  let g : ArrivalSample n → ℝ :=
    fun a ↦ ∫ ω', F (nextState S a) ω' ∂(processMeasure n k)
  have hg_meas : Measurable g := by
    have hEq : g = fun a ↦ ∑ T : Finset (Fin n),
        (if nextState S a = T then (1 : ℝ) else 0) * ∫ ω', F T ω' ∂(processMeasure n k) := by
      ext a
      dsimp [g]
      rw [Finset.sum_eq_single (nextState S a)]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq]
    refine Finset.measurable_sum Finset.univ fun T _ ↦ Measurable.mul ?_ measurable_const
    exact measurable_const.ite (measurableSet_nextState_eq S T) measurable_const
  have hg_int : Integrable g (arrivalMeasure n) := hint_prod.integral_prod_left
  have hg_slice : ∀ (e : Fin n) (π : Equiv.Perm (Fin n)),
      IntegrableOn (fun t : ℝ ↦ g ⟨e, t, π⟩) (Set.Ioc (0 : ℝ) 1) volume := by
    intro e π
    exact ((integrable_arrivalMeasure_iff hg_meas).mp hg_int e π).mono_set Set.Ioc_subset_Icc_self
  have hstep1 : ∫ ω, F (nextState S (ω 0)) (Fin.tail ω) ∂(processMeasure n (k + 1)) =
      ∫ p, F (nextState S p.1) p.2 ∂((arrivalMeasure n).prod (processMeasure n k)) := by
    exact integral_comp_mp hmp hint_prod.aestronglyMeasurable
  rw [hstep1, integral_prod _ hint_prod, integral_arrivalMeasure hg_meas hg_int]
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsum_int : ∑ π : Equiv.Perm (Fin n), ∫ t in (0 : ℝ)..1, g ⟨e, t, π⟩ =
      ∫ t in (0 : ℝ)..1, ∑ π : Equiv.Perm (Fin n), g ⟨e, t, π⟩ := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (integral_finsetSum Finset.univ fun π _ ↦ hg_slice e π).symm
  rw [hsum_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simpa [g] using avg_nextState_tieBreak hS e t (fun T ↦ ∫ ω', F T ω' ∂(processMeasure n k))

/-- Expected immediate cost of the first arrival starting from state `S`. -/
theorem integral_immediateCost_first {n k : ℕ} [NeZero n] (S : Finset (Fin n)) :
    ∫ ω, immediateCost S (ω 0).edge (ω 0).pos ∂(processMeasure n (k + 1)) =
      (n : ℝ)⁻¹ * ∑ e : Fin n, ∫ t in (0 : ℝ)..1, immediateCost S e t := by
  have hmp : MeasurePreserving (Function.eval (0 : Fin (k + 1)))
      (processMeasure n (k + 1)) (arrivalMeasure n) :=
    measurePreserving_eval (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
  have h1 : ∫ ω, immediateCost S (ω 0).edge (ω 0).pos ∂(processMeasure n (k + 1)) =
      ∫ a, immediateCost S a.edge a.pos ∂(arrivalMeasure n) :=
    integral_comp_mp hmp (measurable_immediateCost_sample S).aestronglyMeasurable
  rw [h1, integral_arrivalMeasure (measurable_immediateCost_sample S)
    (integrable_immediateCost_sample S)]
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hsum : ∀ e : Fin n,
      ∑ _π : Equiv.Perm (Fin n), ∫ t in (0 : ℝ)..1, immediateCost S e t =
        (Nat.factorial n : ℝ) * ∫ t in (0 : ℝ)..1, immediateCost S e t := by
    intro e
    simp [Fintype.card_perm]
  simp_rw [hsum, ← Finset.mul_sum]
  rw [mul_assoc, ← mul_assoc (Nat.factorial n : ℝ)⁻¹, inv_mul_cancel₀ hfact, one_mul]

/-- Conditioning recursion for the expected cost of arrival `j.succ` (`C_{j+2}`). -/
theorem integral_arrivalCost_succ {n k : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.card < n)
    (j : Fin k) :
    ∫ ω, arrivalCost S ω j.succ ∂(processMeasure n (k + 1)) =
      (n : ℝ)⁻¹ * ∑ e : Fin n, ∫ t in (0 : ℝ)..1,
        ∑ v ∈ Sᶜ, assignProb S e t v *
          ∫ ω', arrivalCost (insert v S) ω' j ∂(processMeasure n k) := by
  have hEq : (fun ω : ArrivalSeq n (k + 1) ↦ arrivalCost S ω j.succ) =
      fun ω ↦ arrivalCost (nextState S (ω 0)) (Fin.tail ω) j := by
    ext ω; exact arrivalCost_succ S ω j
  rw [hEq]
  exact integral_step_cond S hS (fun T ↦ measurable_arrivalCost T j)
    (fun T ↦ integrable_arrivalCost T j)

/-! ### Theorem 1 (`thm:recurrence`, `eq:Vrec`) -/

/-- **Theorem 1 (`thm:recurrence`, `eq:Vrec`)**: For any polygon size `3 ≤ n` and any occupancy
state `S ⊆ V` with `|S| < n`, the expected remaining total assignment cost `V(S)` satisfies
\[
  V(S) = \frac{1}{n} \sum_{e \in E} \int_0^1 \left(
    C_{S,e}(t) + \sum_{v \in V \setminus S} P_{v \mid S,e}(t)\, V(S \cup \{v\})
  \right)\, dt,
\]
with boundary condition `V(V) = 0` (`valueFn_univ`). -/
theorem expected_cost_recurrence {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.card < n) :
    valueFn S =
      (n : ℝ)⁻¹ * ∑ e : Fin n, ∫ t in (0 : ℝ)..1,
        (immediateCost S e t + ∑ v ∈ Sᶜ, assignProb S e t v * valueFn (insert v S)) := by
  have : NeZero n := ⟨by omega⟩
  set k : ℕ := n - S.card - 1
  have hk : n - S.card = k + 1 := by omega
  have hV : valueFn S = ∫ ω, totalCost S ω ∂(processMeasure n (k + 1)) := by
    unfold valueFn
    rw [hk]
  have hsplit : (fun ω : ArrivalSeq n (k + 1) ↦ totalCost S ω) =
      fun ω ↦
        immediateCost S (ω 0).edge (ω 0).pos + totalCost (nextState S (ω 0)) (Fin.tail ω) := by
    ext ω; exact totalCost_succ S ω
  have hmp0 : MeasurePreserving (Function.eval (0 : Fin (k + 1)))
      (processMeasure n (k + 1)) (arrivalMeasure n) :=
    measurePreserving_eval (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
  have hint1 : Integrable (fun ω : ArrivalSeq n (k + 1) ↦ immediateCost S (ω 0).edge (ω 0).pos)
      (processMeasure n (k + 1)) :=
    integrable_comp_mp hmp0 (integrable_immediateCost_sample S)
  have hmpSplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ArrivalSample n) 0)
      (processMeasure n (k + 1))
      ((arrivalMeasure n).prod (processMeasure n k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ arrivalMeasure n) 0
  have hint2 : Integrable
      (fun ω : ArrivalSeq n (k + 1) ↦ totalCost (nextState S (ω 0)) (Fin.tail ω))
      (processMeasure n (k + 1)) := by
    have hcomp : (fun ω : ArrivalSeq n (k + 1) ↦ totalCost (nextState S (ω 0)) (Fin.tail ω)) =
        (fun p : ArrivalSample n × ArrivalSeq n k ↦ totalCost (nextState S p.1) p.2) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ArrivalSample n) 0) := by
      ext ω; rfl
    rw [hcomp]
    exact integrable_comp_mp hmpSplit
      (integrable_comp_nextState S (F := fun T ω' ↦ totalCost T ω')
        (fun T ↦ measurable_totalCost T) (fun T ↦ integrable_totalCost T))
  rw [hV, hsplit, integral_add hint1 hint2, integral_immediateCost_first S,
    integral_step_cond S hS (fun T ↦ measurable_totalCost T) (fun T ↦ integrable_totalCost T)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hVins : ∀ v ∈ Sᶜ, ∫ ω', totalCost (insert v S) ω' ∂(processMeasure n k) =
      valueFn (insert v S) := by
    intro v hv
    have hvnot : v ∉ S := Finset.mem_compl.mp hv
    have hcard : n - (insert v S).card = k := by
      rw [Finset.card_insert_of_notMem hvnot]; omega
    unfold valueFn
    rw [hcard]
  have hcongr : (fun t : ℝ ↦ ∑ v ∈ Sᶜ, assignProb S e t v *
        ∫ ω', totalCost (insert v S) ω' ∂(processMeasure n k)) =
      fun t : ℝ ↦ ∑ v ∈ Sᶜ, assignProb S e t v * valueFn (insert v S) := by
    ext t
    refine Finset.sum_congr rfl fun v hv ↦ by rw [hVins v hv]
  rw [hcongr, ← intervalIntegral.integral_add
    ((continuous_immediateCost S e).intervalIntegrable 0 1)
    (intervalIntegrable_assignProb_sum hn S e hS valueFn)]

/-- Exact half-interval form of Theorem 1 obtained by combining `expected_cost_recurrence` with
deterministic integration over `[0, 1/2]` and `[1/2, 1]` (`sec:alg_small`). -/
theorem expected_cost_recurrence_exact {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.card < n) :
    valueFn S =
      (n : ℝ)⁻¹ * ∑ e : Fin n,
        ((1 / 2 : ℝ) *
            (edgeWalkDist e (1 / 4) (leftWinner S e hS) + valueFn (insert (leftWinner S e hS) S)) +
         (1 / 2 : ℝ) *
            (edgeWalkDist e (3 / 4) (rightWinner S e hS) +
              valueFn (insert (rightWinner S e hS) S))) := by
  rw [expected_cost_recurrence hn S hS]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦
    intervalIntegral_recurrenceIntegrand hn S e hS valueFn

/-! ### Monte Carlo sample-mean estimator (`sec:alg_large`) -/

/-- Sample mean `μ̂ = (1 / R) ∑_{r=1}^R X_r` of `R` independent simulation runs starting from
the empty polygon (`sec:alg_large`). -/
noncomputable def mcSampleMean (n R : ℕ) (runs : Fin R → ArrivalSeq n n) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, totalCost (∅ : Finset (Fin n)) (runs r)

/-- Unbiasedness of the direct Monte Carlo estimator (`sec:alg_large`): for `3 ≤ n` and `0 < R`,
the expectation of `μ̂` over `R` i.i.d. runs equals `V(∅)`. -/
theorem mcSampleMean_unbiased {n R : ℕ} (hn : 3 ≤ n) (hR : 0 < R) :
    ∫ runs, mcSampleMean n R runs ∂(Measure.pi fun _ : Fin R ↦ processMeasure n n) =
      valueFn (∅ : Finset (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hint_r : ∀ r : Fin R,
      Integrable (fun runs : Fin R → ArrivalSeq n n ↦ totalCost (∅ : Finset (Fin n)) (runs r))
        (Measure.pi fun _ : Fin R ↦ processMeasure n n) := by
    intro r
    have hmp := measurePreserving_eval (fun _ : Fin R ↦ processMeasure n n) r
    exact integrable_comp_mp hmp (f := fun ω ↦ totalCost (∅ : Finset (Fin n)) ω)
      (integrable_totalCost (∅ : Finset (Fin n)))
  unfold mcSampleMean
  rw [integral_const_mul, integral_finsetSum _ (fun r _ ↦ hint_r r)]
  have hterm : ∀ r : Fin R,
      ∫ runs, totalCost (∅ : Finset (Fin n)) (runs r)
          ∂(Measure.pi fun _ : Fin R ↦ processMeasure n n) =
        valueFn (∅ : Finset (Fin n)) := by
    intro r
    have hmp := measurePreserving_eval (fun _ : Fin R ↦ processMeasure n n) r
    have h1 : ∫ runs, totalCost (∅ : Finset (Fin n)) (runs r)
        ∂(Measure.pi fun _ : Fin R ↦ processMeasure n n) =
        ∫ ω, totalCost (∅ : Finset (Fin n)) ω ∂(processMeasure n n) :=
      integral_comp_mp hmp (measurable_totalCost (∅ : Finset (Fin n))).aestronglyMeasurable
    rw [h1]
    unfold valueFn
    rw [Finset.card_empty, Nat.sub_zero]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hRne, one_mul]

end Papers.arxiv_2512_00506
