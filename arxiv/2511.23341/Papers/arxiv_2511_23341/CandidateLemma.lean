module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.ModelProps

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Candidate Link Lemma for `Γ(r, n, D)` (`arXiv:2511.23341`)

This module formalizes **Lemma 5.1** (`lem:cand_for_some`, `main.tex:406-497`) of Allen, Böttcher,
and Katz, *Bounds for Hypergraph Universality* (`arXiv:2511.23341`):

- `edgeProb_eq_one_of_mem_first_block` and `edgeProb_eq_one_of_mem_first_block_eventually`: any
  subset containing a vertex in the first block `W_1` has edge probability `1` for `n ≥ 16`.
- `lem_cand_for_some`: for `D, r ≥ 2`, sufficiently large `n`, `1 ≤ t ≤ n`, any well-behaved
  multi-set `ℬ` of size `t`, any block `k`, and any vertex `v ∈ W_k \ V(ℬ)`, the probability that
  `link Γ v` contains some `ℬ i` is at least
  `min (1 / 2) (t * (log2 n)^2 * (log2 (log2 n))^D * n^(D^(-k) - 1))`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Elementary product, sum-integral, and `log2` helpers -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma integrable_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    rcases ih fun i hi => hf i (mem_insert_of_mem hi) with ⟨hint, heq⟩
    have hfa := hf a (mem_insert_self a s)
    have hfn : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω => Finset.sum_insert ha
    rw [hfn]
    exact ⟨hfa.add hint, by rw [integral_add hfa hint, heq, Finset.sum_insert ha]⟩

private lemma log2_ge_four_of_ge_16 {n : ℕ} (hn : 16 ≤ n) : (4 : ℝ) ≤ log2 (n : ℝ) := by
  have hcast : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  simpa [log2_def] using hle

private lemma log2_log2_ge_two_of_ge_16 {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ log2 (log2 (n : ℝ)) := by
  have hcast : (2 : ℝ) ^ (2 : ℕ) ≤ log2 (n : ℝ) := by norm_num; linarith [log2_ge_four_of_ge_16 hn]
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  simpa [log2_def] using hle

/-! ### First-block edge probability helpers -/

/-- For `r, D ≥ 2` and `n ≥ 16`, any vertex subset `s` containing a vertex from `W_1` has
`(edgeProb r n D s : ℝ) = 1`. -/
lemma edgeProb_eq_one_of_mem_first_block {r n D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) (hn : 16 ≤ n)
    {s : Finset (BlockVertex r n D)} {u : BlockVertex r n D} (hu : u ∈ s) (hu0 : u.1.1 = 0) :
    (edgeProb r n D s : ℝ) = 1 := by
  classical
  rw [edgeProb_coe hr (by omega) hD, edgeProbReal_eq_min_prod]
  refine min_eq_left ?_
  rw [← Finset.mul_prod_erase s (fun w => delta n D (w.1.1 + 1)) hu, hu0, Nat.zero_add, ← mul_assoc]
  have hd1_pos : 0 < delta n D 1 := delta_pos (by omega) (by omega) 1
  have hp1 : 1 ≤ pStar r n D * delta n D 1 := by
    rw [pStar_def, div_mul_cancel₀ _ hd1_pos.ne']
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) := by
      refine Real.one_le_rpow ?_ (by positivity)
      have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      nlinarith
    have h3 : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ (2 / (D : ℝ)) :=
      Real.one_le_rpow (by linarith [log2_ge_four_of_ge_16 hn]) (by positivity)
    have h4 : (1 : ℝ) ≤ (log2 (log2 (n : ℝ))) ^ (r + 1) :=
      one_le_pow₀ (by linarith [log2_log2_ge_two_of_ge_16 hn])
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  exact one_le_mul_of_one_le_of_one_le hp1
    (one_le_prod_real _ _ fun w _ => one_le_delta (by omega) (by omega) _)

/-- Eventually in `n`, every `r`-subset containing a vertex in the first block `W_1` has
edge probability `1`. -/
theorem edgeProb_eq_one_of_mem_first_block_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset (BlockVertex r n D)), s.card = r →
      (∃ u ∈ s, u.1.1 = 0) → (edgeProb r n D s : ℝ) = 1 := by
  filter_upwards [eventually_ge_atTop 16] with n hn s _ ⟨u, hu, hu0⟩
  exact edgeProb_eq_one_of_mem_first_block hr hD hn hu hu0

/-! ### Link-containment events, trimming, and Paley-Zygmund -/

private lemma measurableSet_subset_link {r n D : ℕ} (v : BlockVertex r n D)
    {B : Finset (Finset (BlockVertex r n D))} (hv : ∀ b ∈ B, v ∉ b) :
    MeasurableSet {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | B ⊆ link Γ v} := by
  have hEq : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | B ⊆ link Γ v} =
      ⋂ b ∈ B, {Γ | insert v b ∈ Γ.edges} := by
    ext Γ
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, mem_link_iff, Set.mem_iInter]
    exact ⟨fun h b hb => (h hb).2, fun h b hb => ⟨hv b hb, h b hb⟩⟩
  rw [hEq]
  exact MeasurableSet.biInter B.countable_toSet fun b _ => measurableSet_mem_edges (insert v b)

private lemma randomBlockMeasure_real_subset_link {r n D : ℕ} (hr : 2 ≤ r) (v : BlockVertex r n D)
    {B : Finset (Finset (BlockVertex r n D))} (hB : ∀ b ∈ B, v ∉ b ∧ b.card = r - 1) :
    (randomBlockMeasure r n D).real {Γ | B ⊆ link Γ v} =
      ∏ b ∈ B, (edgeProb r n D (insert v b) : ℝ) := by
  classical
  have hset : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | B ⊆ link Γ v} =
      {Γ | B.image (insert v) ⊆ Γ.edges} := by
    ext Γ
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, mem_link_iff, mem_image]
    exact ⟨fun h e ⟨b, hb, he⟩ => he ▸ (h hb).2, fun h b hb => ⟨(hB b hb).1, h ⟨b, hb, rfl⟩⟩⟩
  have hcard : ∀ e ∈ B.image (insert v), e.card = r := by
    intro e he
    rcases mem_image.mp he with ⟨b, hb, rfl⟩
    rw [card_insert_of_notMem (hB b hb).1, (hB b hb).2]; omega
  rw [hset, randomBlockMeasure_def, inhomRandomMeasure_real_subset _ hcard]
  refine Finset.prod_image fun b₁ hb₁ b₂ hb₂ hEq => ?_
  rw [← erase_insert (hB b₁ hb₁).1, ← erase_insert (hB b₂ hb₂).1, hEq]

private lemma randomBlockMeasure_real_trimmed_eq {r n D t : ℕ} (hr : 2 ≤ r)
    (v : BlockVertex r n D) (ℬ : Fin t → Finset (Finset (BlockVertex r n D)))
    (hv : ∀ i : Fin t, ∀ b ∈ ℬ i, v ∉ b ∧ b.card = r - 1) :
    let ℬ' : Fin t → Finset (Finset (BlockVertex r n D)) := fun i =>
      (ℬ i).filter fun b => (edgeProb r n D (insert v b) : ℝ) < 1
    (randomBlockMeasure r n D).real {Γ | ∃ i : Fin t, ℬ' i ⊆ link Γ v} =
      (randomBlockMeasure r n D).real {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ v} := by
  classical
  intro ℬ'
  set μ := randomBlockMeasure r n D
  set E : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
    {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ v}
  set E' : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
    {Γ | ∃ i : Fin t, ℬ' i ⊆ link Γ v}
  have hsub : E ⊆ E' := fun Γ ⟨i, hi⟩ => ⟨i, (filter_subset _ _).trans hi⟩
  have hdiff_sub : E' \ E ⊆
      ⋃ i : Fin t, ⋃ b ∈ (ℬ i) \ (ℬ' i),
        {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | insert v b ∉ Γ.edges} := by
    intro Γ ⟨⟨i, hi'⟩, hnot⟩
    have hnoti : ¬(ℬ i ⊆ link Γ v) := fun h => hnot ⟨i, h⟩
    rcases Finset.not_subset.mp hnoti with ⟨b, hb, hblink⟩
    have hbnot' : b ∉ ℬ' i := fun hb' => hblink (hi' hb')
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨b, mem_sdiff.mpr ⟨hb, hbnot'⟩, ?_⟩⟩
    exact fun hins => hblink (mem_link_iff.mpr ⟨(hv i b hb).1, hins⟩)
  have hnull : μ (E' \ E) = 0 := by
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun i => ?_)
    refine (measure_biUnion_null_iff ((ℬ i \ ℬ' i).countable_toSet)).mpr fun b hb => ?_
    have hb1 : b ∈ ℬ i := (mem_sdiff.mp hb).1
    have hp1 : (edgeProb r n D (insert v b) : ℝ) = 1 :=
      le_antisymm (edgeProb r n D (insert v b)).2.2
        (not_lt.mp fun hlt => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hb1, hlt⟩))
    have hcard : (insert v b).card = r := by
      rw [card_insert_of_notMem (hv i b hb1).1, (hv i b hb1).2]; omega
    have hmem1 : μ {Γ | insert v b ∈ Γ.edges} = 1 := by
      rw [show μ = randomBlockMeasure r n D from rfl, randomBlockMeasure_def,
        inhomRandomMeasure_mem_edge _ hcard, hp1, ENNReal.ofReal_one]
    have hcompl : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | insert v b ∉ Γ.edges} =
        {Γ | insert v b ∈ Γ.edges}ᶜ := rfl
    rw [hcompl, measure_compl (measurableSet_mem_edges _) (measure_ne_top _ _), measure_univ, hmem1]
    simp
  have hle : μ E' ≤ μ E := by
    calc
      μ E' ≤ μ (E ∪ (E' \ E)) := measure_mono fun x hx => by by_cases h : x ∈ E <;> simp [h, hx]
      _ ≤ μ E + μ (E' \ E) := measure_union_le _ _
      _ = μ E := by rw [hnull, add_zero]
  rw [Measure.real, Measure.real, le_antisymm hle (measure_mono hsub)]

private lemma paley_zygmund_sum_indicator {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    let U : Set Ω := ⋃ i ∈ I, E i
    let X : Ω → ℝ := fun ω => ∑ i ∈ I, (E i).indicator (fun _ => (1 : ℝ)) ω
    (∫ ω, X ω ∂μ) ^ 2 ≤ μ.real U * ∫ ω, (X ω) ^ 2 ∂μ := by
  intro U X
  have hU_meas : MeasurableSet U := MeasurableSet.biUnion I.countable_toSet hE
  have hEi_int : ∀ i ∈ I, Integrable ((E i).indicator (fun _ => (1 : ℝ))) μ := fun i hi =>
    (integrable_const (1 : ℝ)).indicator (hE i hi)
  have hX_sum := integrable_sum_real I hEi_int
  have hX_int : Integrable X μ := hX_sum.1
  have hU_int : Integrable (U.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hU_meas
  have hXsq_eq : (fun ω => (X ω) ^ 2) =
      fun ω => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) ω := by
    ext ω; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [Set.indicator, hi, hj]
  have hXsq_int : Integrable (fun ω => (X ω) ^ 2) μ := by
    rw [hXsq_eq]
    exact (integrable_sum_real I fun i hi => (integrable_sum_real I fun j hj =>
      (integrable_const (1 : ℝ)).indicator ((hE i hi).inter (hE j hj))).1).1
  set p := μ.real U
  set m := ∫ ω, X ω ∂μ
  set s := ∫ ω, (X ω) ^ 2 ∂μ
  by_cases hp : p = 0
  · have hμU : μ U = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ U)]
      change ENNReal.ofReal p = 0; rw [hp, ENNReal.ofReal_zero]
    have hm0 : m = 0 := by
      rw [hX_sum.2]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [integral_indicator_const _ (hE i hi), smul_eq_mul, mul_one, Measure.real,
        measure_mono_null (Set.subset_biUnion_of_mem hi) hμU, ENNReal.toReal_zero]
    rw [hp, hm0]; norm_num
  · have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    set c := m / p
    have hpt : ∀ ω, (X ω - c * U.indicator (fun _ => (1 : ℝ)) ω) ^ 2 =
        (X ω) ^ 2 - 2 * c * X ω + c ^ 2 * U.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
      by_cases hω : ω ∈ U
      · simp [Set.indicator, hω]; ring
      · have hX0 : X ω = 0 := Finset.sum_eq_zero fun i hi => by
          have hnot : ω ∉ E i := fun h => hω (Set.mem_biUnion hi h)
          simp [Set.indicator, hnot]
        simp [Set.indicator, hω, hX0]
    have hnn : 0 ≤ ∫ ω, ((X ω) ^ 2 - 2 * c * X ω + c ^ 2 * U.indicator (fun _ => (1 : ℝ)) ω) ∂μ :=
      integral_nonneg fun ω => by rw [← hpt ω]; exact sq_nonneg _
    have h1 := integral_add (f := fun ω => (X ω) ^ 2 - 2 * c * X ω)
      (g := fun ω => c ^ 2 * U.indicator (fun _ => (1 : ℝ)) ω)
      (hXsq_int.sub (hX_int.const_mul (2 * c))) (hU_int.const_mul (c ^ 2))
    have h2 := integral_sub (f := fun ω => (X ω) ^ 2) (g := fun ω => 2 * c * X ω)
      hXsq_int (hX_int.const_mul (2 * c))
    rw [h1, h2, integral_const_mul, integral_const_mul,
      integral_indicator_const _ hU_meas, smul_eq_mul, mul_one] at hnn
    have hquad : s - 2 * c * m + c ^ 2 * p = s - m ^ 2 / p := by
      dsimp only [c]; field_simp [hp_pos.ne']; ring
    exact (div_le_iff₀ hp_pos).mp (by linarith) |>.trans_eq (mul_comm s p)

/-! ### Block intersection patterns and counting -/

private noncomputable def blockPattern {r n D : ℕ}
    (B : Finset (Finset (BlockVertex r n D))) (m : Fin (numBlocks n D)) : ℕ :=
  ∑ b ∈ B, interPattern b m

private lemma sum_blockPattern {r n D : ℕ} {B : Finset (Finset (BlockVertex r n D))}
    (hcard : ∀ b ∈ B, b.card = r - 1) :
    ∑ m : Fin (numBlocks n D), blockPattern B m = B.card * (r - 1) := by
  classical
  unfold blockPattern
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ B, ∑ m : Fin (numBlocks n D), interPattern b m = r - 1 := fun b hb => by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun u : BlockVertex r n D => u.1)
      (s := b) (t := (univ : Finset (Fin (numBlocks n D)))) (fun _ _ => mem_univ _)
    simp_rw [interPattern_def]
    rw [← hcard b hb]
    exact hfib.symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

private lemma card_filter_linkVertices_le_blockPattern {r n D : ℕ}
    (B : Finset (Finset (BlockVertex r n D))) (m : Fin (numBlocks n D)) :
    ((linkVertices B).filter fun u => u.1 = m).card ≤ blockPattern B m := by
  classical
  have hEq : (linkVertices B).filter (fun u => u.1 = m) =
      B.biUnion (fun b => b.filter fun u => u.1 = m) := by
    ext u; simp only [mem_filter, mem_linkVertices_iff, mem_biUnion]
    exact ⟨fun ⟨⟨b, hb, hub⟩, hum⟩ => ⟨b, hb, hub, hum⟩,
      fun ⟨b, hb, hub, hum⟩ => ⟨⟨b, hb, hub⟩, hum⟩⟩
  rw [hEq, blockPattern]
  simp_rw [interPattern_def]
  exact Finset.card_biUnion_le

private lemma prod_edgeProb_eq_of_lt_one {r n D : ℕ} (hr : 2 ≤ r) (hn : 4 ≤ n) (hD : 2 ≤ D)
    (v : BlockVertex r n D) {B : Finset (Finset (BlockVertex r n D))}
    (hB : ∀ b ∈ B, v ∉ b ∧ (edgeProb r n D (insert v b) : ℝ) < 1) :
    ∏ b ∈ B, (edgeProb r n D (insert v b) : ℝ) =
      (pStar r n D * delta n D (v.1.1 + 1)) ^ B.card *
        ∏ m : Fin (numBlocks n D), delta n D (m.1 + 1) ^ blockPattern B m := by
  have hterm : ∀ b ∈ B, (edgeProb r n D (insert v b) : ℝ) =
      (pStar r n D * delta n D (v.1.1 + 1)) *
        ∏ m : Fin (numBlocks n D), delta n D (m.1 + 1) ^ interPattern b m := fun b hb => by
    have hlt := (hB b hb).2
    rw [edgeProb_coe hr hn hD, edgeProbReal_eq_min_prod] at hlt ⊢
    rw [min_eq_right (le_of_lt ((min_lt_iff.mp hlt).resolve_left (lt_irrefl 1))),
      Finset.prod_insert (hB b hb).1, ← prod_delta_interPattern_eq_prod_mem b]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [blockPattern, Finset.prod_pow_eq_pow_sum]

private lemma card_image_blockPattern_le {r n D t : ℕ}
    {ℬ : Fin t → Finset (Finset (BlockVertex r n D))}
    (hcard : ∀ i : Fin t, ∀ b ∈ ℬ i, b.card = r - 1)
    (hD_le : ∀ i : Fin t, (ℬ i).card ≤ D) :
    ((univ : Finset (Fin t)).image fun i => blockPattern (ℬ i)).card ≤
      (numBlocks n D + 1) ^ ((r - 1) * D) := by
  classical
  let N := numBlocks n D
  let fromMat : (Fin D × Fin (r - 1) → Option (Fin N)) → (Fin N → ℕ) :=
    fun M m => (univ.filter fun p : Fin D × Fin (r - 1) => M p = some m).card
  have hsub : ((univ : Finset (Fin t)).image fun i => blockPattern (ℬ i)) ⊆
      (univ : Finset (Fin D × Fin (r - 1) → Option (Fin N))).image fromMat := by
    intro ω hω
    rcases mem_image.mp hω with ⟨i, _, rfl⟩
    let eB := (ℬ i).equivFin
    let M : Fin D × Fin (r - 1) → Option (Fin N) := fun p =>
      if hd : p.1.1 < (ℬ i).card then
        let b := eB.symm ⟨p.1.1, hd⟩
        some ((b.1.equivFinOfCardEq (hcard i b.1 b.2)).symm p.2).1.1
      else none
    refine mem_image.mpr ⟨M, mem_univ _, funext fun m => ?_⟩
    dsimp only [fromMat]
    have hsplit : (univ.filter fun p : Fin D × Fin (r - 1) => M p = some m).card =
        ∑ d : Fin D, (univ.filter fun j : Fin (r - 1) => M (d, j) = some m).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    have hsum_filt : ∑ d : Fin D, (univ.filter fun j : Fin (r - 1) => M (d, j) = some m).card =
        ∑ d ∈ univ.filter (fun d : Fin D => d.1 < (ℬ i).card),
          (univ.filter fun j : Fin (r - 1) => M (d, j) = some m).card := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun d _ hdnot => ?_
      have hnotlt : ¬(d.1 < (ℬ i).card) := fun h => hdnot (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hempty : (univ.filter fun j : Fin (r - 1) => M (d, j) = some m) = ∅ := by
        ext j; simp [M, hnotlt]
      rw [hempty, card_empty]
    rw [hsplit, hsum_filt, blockPattern]
    refine Finset.sum_bij (fun d hd => (eB.symm ⟨d.1, (mem_filter.mp hd).2⟩).1)
      (fun d hd => (eB.symm ⟨d.1, (mem_filter.mp hd).2⟩).2) ?_ ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ hEq
      have hfin : (⟨d₁.1, (mem_filter.mp hd₁).2⟩ : Fin (ℬ i).card) =
          ⟨d₂.1, (mem_filter.mp hd₂).2⟩ := eB.symm.injective (Subtype.ext hEq)
      have hval : d₁.1 = d₂.1 := congrArg (fun x : Fin (ℬ i).card => x.1) hfin
      exact Fin.ext hval
    · intro b hb
      let idx := eB ⟨b, hb⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 (hD_le i)⟩, mem_filter.mpr ⟨mem_univ _, idx.2⟩, ?_⟩
      change (eB.symm idx).1 = b; simp [idx]
    · intro d hd
      have hdlt : d.1 < (ℬ i).card := (mem_filter.mp hd).2
      set b := eB.symm ⟨d.1, hdlt⟩
      set eb := b.1.equivFinOfCardEq (hcard i b.1 b.2)
      rw [interPattern_def]
      refine Finset.card_bij (fun j _ => (eb.symm j).1) ?_
        (fun _ _ _ _ hEq => eb.symm.injective (Subtype.ext hEq)) ?_
      · intro j hj
        have hMj := (mem_filter.mp hj).2
        simp only [M, hdlt, ↓reduceDIte, Option.some.injEq] at hMj
        exact mem_filter.mpr ⟨(eb.symm j).2, hMj⟩
      · intro u hu
        rcases mem_filter.mp hu with ⟨hub, hum⟩
        refine ⟨eb ⟨u, hub⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simp only [M, hdlt, ↓reduceDIte, Option.some.injEq]
          change ((eb.symm (eb ⟨u, hub⟩)).1).1 = m; simpa using hum
        · simp
  calc
    ((univ : Finset (Fin t)).image fun i => blockPattern (ℬ i)).card
        ≤ ((univ : Finset (Fin D × Fin (r - 1) → Option (Fin N))).image fromMat).card :=
      Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin D × Fin (r - 1) → Option (Fin N))).card := Finset.card_image_le
    _ = (N + 1) ^ ((r - 1) * D) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm D (r - 1)]

/-! ### Max-block index and algebraic simplification -/

private noncomputable def maxBlockOf {r n D : ℕ}
    (B : Finset (Finset (BlockVertex r n D))) : Fin (numBlocks n D) := by
  classical
  exact if h : (linkVertices B).Nonempty then
    ((linkVertices B).image (fun u => u.1)).max' (h.image _)
  else ⟨0, one_le_numBlocks n D⟩

private lemma exists_mem_linkVertices_maxBlockOf {r n D : ℕ}
    {B : Finset (Finset (BlockVertex r n D))} (hB : (linkVertices B).Nonempty) :
    ∃ u ∈ linkVertices B, u.1 = maxBlockOf B := by
  classical
  simp only [maxBlockOf, hB, ↓reduceDIte]
  exact mem_image.mp (Finset.max'_mem ((linkVertices B).image (fun u => u.1)) (hB.image _))

private lemma le_maxBlockOf {r n D : ℕ} {B : Finset (Finset (BlockVertex r n D))}
    {u : BlockVertex r n D} (hu : u ∈ linkVertices B) : u.1 ≤ maxBlockOf B := by
  classical
  have hne : (linkVertices B).Nonempty := ⟨u, hu⟩
  simp only [maxBlockOf, hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (mem_image_of_mem _ hu)

private lemma pStar_pow_D_mul_delta {r n D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) (hn : 16 ≤ n)
    {k ℓ : Fin (numBlocks n D)} (hk : 1 ≤ k.1) (hℓ : 1 ≤ ℓ.1) :
    (pStar r n D * delta n D (k.1 + 1) * delta n D (ℓ.1 + 1)) ^ D /
        (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * delta n D ℓ.1) =
      (2 : ℝ) ^ ((r - 1) * D) * (log2 (n : ℝ)) ^ 2 *
        (log2 (log2 (n : ℝ))) ^ ((r + 1) * D) *
        (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < log2 (n : ℝ) := by linarith [log2_ge_four_of_ge_16 hn]
  have hdℓ_pos : 0 < delta n D ℓ.1 := delta_pos (by omega) (by omega) ℓ.1
  have hdk : (delta n D (k.1 + 1)) ^ D = (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ))) := by
    rw [delta_pow_D_eq_pred (by omega) (by omega) (by omega), Nat.add_sub_cancel,
      delta_of_ne_zero (by omega)]
  have hdℓ : (delta n D (ℓ.1 + 1)) ^ D = delta n D ℓ.1 := by
    rw [delta_pow_D_eq_pred (by omega) (by omega) (by omega), Nat.add_sub_cancel]
  have hpD : (pStar r n D) ^ D =
      (2 : ℝ) ^ ((r - 1) * D) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) *
        (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ ((r + 1) * D) / (n : ℝ) := by
    rw [pStar_def, div_pow, mul_pow, mul_pow, mul_pow, delta_one_pow_D (by omega) (by omega),
      ← pow_mul, ← pow_mul]
    have h1 : ((2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ))) ^ D =
        2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hD_pos.ne', Real.rpow_one]
    have h2 : ((log2 (n : ℝ)) ^ (2 / (D : ℝ))) ^ D = (log2 (n : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le,
        div_mul_cancel₀ _ hD_pos.ne', Real.rpow_two]
    rw [h1, h2]
  have hnrpow : (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ))) / (n : ℝ) =
      (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  rw [mul_pow, mul_pow, hpD, hdk, hdℓ, ← hnrpow]
  field_simp [hD_pos.ne', hr1_pos.ne', hdℓ_pos.ne', hn_pos.ne']

/-! ### Main theorem: Lemma 5.1 (`lem:cand_for_some`) -/

/-- **Lemma 5.1** (`lem:cand_for_some`, `main.tex:406-411`): for `D, r ≥ 2`, sufficiently large `n`,
`1 ≤ t ≤ n`, any well-behaved multi-set `ℬ` of size `t`, any block `k : Fin (numBlocks n D)`, and
any vertex `v ∈ W_k \ V(ℬ)`, the probability that `link Γ v` contains some `ℬ i` is at least
`min (1 / 2) (t * (log2 n)^2 * (log2 (log2 n))^D * n^(D^(-k) - 1))`. -/
theorem lem_cand_for_some {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (t : ℕ), 1 ≤ t → t ≤ n →
        ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
          ∀ (k : Fin (numBlocks n D)) (v : BlockVertex r n D),
            v.1 = k → v ∉ familyVertices ℬ →
              min (1 / 2 : ℝ)
                ((t : ℝ) * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
                  (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) ≤
                (randomBlockMeasure r n D).real {Γ | ∃ i : Fin t, ℬ i ⊆ link Γ v} := by
  classical
  filter_upwards [modelprops_a hD, eventually_ge_atTop 16] with n ⟨_, hNub, _, _⟩ hn16
  intro t ht1 _htn ℬ hℬ k v hvk hv_notMem
  set μ := randomBlockMeasure r n D
  have hlogn4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_four_of_ge_16 hn16
  have hll2 : (2 : ℝ) ≤ log2 (log2 (n : ℝ)) := log2_log2_ge_two_of_ge_16 hn16
  have hℬ_card : ∀ i : Fin t, ∀ b ∈ ℬ i, b.card = r - 1 :=
    (isWellBehaved_def r n D ℬ ▸ hℬ).1
  have hv_all : ∀ i : Fin t, ∀ b ∈ ℬ i, v ∉ b ∧ b.card = r - 1 := fun i b hb =>
    ⟨fun hvb => hv_notMem (mem_familyVertices_iff.mpr ⟨i, mem_linkVertices_iff.mpr ⟨b, hb, hvb⟩⟩),
      hℬ_card i b hb⟩
  -- Step 1: Trim sets of probability 1 from each `ℬ i`.
  let ℬ' : Fin t → Finset (Finset (BlockVertex r n D)) := fun i =>
    (ℬ i).filter fun b => (edgeProb r n D (insert v b) : ℝ) < 1
  have hℬ'_wb : IsWellBehaved r n D ℬ' := isWellBehaved_of_subset hℬ fun _ => filter_subset _ _
  rw [isWellBehaved_def] at hℬ'_wb
  rcases hℬ'_wb with ⟨hcard', hwb1', hwb2', _⟩
  have hv_all' : ∀ i : Fin t, ∀ b ∈ ℬ' i, v ∉ b ∧ b.card = r - 1 := fun i b hb =>
    hv_all i b (filter_subset _ _ hb)
  rw [← randomBlockMeasure_real_trimmed_eq hr v ℬ hv_all]
  by_cases hempty : ∃ i : Fin t, ℬ' i = ∅
  · rcases hempty with ⟨i₀, hi₀⟩
    have huniv : {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) |
        ∃ i : Fin t, ℬ' i ⊆ link Γ v} = Set.univ := by
      ext Γ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨i₀, by rw [hi₀]; exact empty_subset _⟩
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    exact (min_le_left _ _).trans (by norm_num)
  push Not at hempty
  have hlt1 : ∀ i : Fin t, ∀ b ∈ ℬ' i, (edgeProb r n D (insert v b) : ℝ) < 1 := fun i b hb =>
    (mem_filter.mp hb).2
  have hpos_ep : ∀ i : Fin t, ∀ b ∈ ℬ' i, 0 < (edgeProb r n D (insert v b) : ℝ) := fun i b hb => by
    rw [edgeProb_coe hr (by omega) hD, edgeProbReal_eq_min_prod]
    exact lt_min zero_lt_one (mul_pos (pStar_pos hr (by omega) hD)
      (Finset.prod_pos fun w _ => delta_pos (by omega) (by omega) _))
  have hno0 : ∀ i : Fin t, ∀ b ∈ ℬ' i, ∀ w ∈ insert v b, w.1.1 ≠ 0 := fun i b hb w hw hw0 => by
    linarith [edgeProb_eq_one_of_mem_first_block hr hD hn16 hw hw0, hlt1 i b hb]
  have hk1 : 1 ≤ k.1 := by
    rcases hempty ⟨0, by omega⟩ with ⟨b0, hb0⟩
    have hv0 := hno0 ⟨0, by omega⟩ b0 hb0 v (mem_insert_self v b0)
    rw [hvk] at hv0; omega
  -- Step 2: Pigeonhole on block intersection patterns.
  let P := (univ : Finset (Fin t)).image fun i => blockPattern (ℬ' i)
  have hP_ne : P.Nonempty := ⟨blockPattern (ℬ' ⟨0, by omega⟩), mem_image_of_mem _ (mem_univ _)⟩
  rcases Finset.exists_max_image P
      (fun ω => (univ.filter fun i : Fin t => blockPattern (ℬ' i) = ω).card) hP_ne with
    ⟨ω', hω'P, hω'max⟩
  let I : Finset (Fin t) := univ.filter fun i : Fin t => blockPattern (ℬ' i) = ω'
  have hI_ne : I.Nonempty := by
    rcases mem_image.mp hω'P with ⟨i, _, hi⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have ht_le_I : (t : ℝ) / (2 * log2 (log2 (n : ℝ))) ^ ((r - 1) * D) ≤ (I.card : ℝ) := by
    have hP_le : (P.card : ℝ) ≤ (2 * log2 (log2 (n : ℝ))) ^ ((r - 1) * D) := by
      have hnat : (P.card : ℝ) ≤ ((numBlocks n D + 1 : ℕ) : ℝ) ^ ((r - 1) * D) := by
        exact_mod_cast card_image_blockPattern_le hcard' hwb1'
      refine hnat.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      push_cast; linarith
    have hsum_t : t = ∑ ω ∈ P, (univ.filter fun i : Fin t => blockPattern (ℬ' i) = ω).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin t => blockPattern (ℬ' i))
        (s := (univ : Finset (Fin t))) (t := P) (fun i hi => mem_image_of_mem _ hi)
      simpa [Finset.card_univ, Fintype.card_fin] using hfib
    have hmul_nat : t ≤ P.card * I.card := by
      calc
        t = ∑ ω ∈ P, (univ.filter fun i : Fin t => blockPattern (ℬ' i) = ω).card := hsum_t
        _ ≤ ∑ _ω ∈ P, I.card := Finset.sum_le_sum fun ω hω => hω'max ω hω
        _ = P.card * I.card := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : (t : ℝ) ≤ (2 * log2 (log2 (n : ℝ))) ^ ((r - 1) * D) * (I.card : ℝ) :=
      (show (t : ℝ) ≤ (P.card : ℝ) * (I.card : ℝ) by exact_mod_cast hmul_nat).trans
        (mul_le_mul_of_nonneg_right hP_le (Nat.cast_nonneg _))
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  -- Step 3: Paley-Zygmund on `I`.
  let Plink : Finset (Finset (BlockVertex r n D)) → ℝ := fun B =>
    ∏ b ∈ B, (edgeProb r n D (insert v b) : ℝ)
  have hPlink_eq_const : ∀ i ∈ I, ∀ j ∈ I, Plink (ℬ' i) = Plink (ℬ' j) := fun i hi j hj => by
    have hpat : blockPattern (ℬ' i) = blockPattern (ℬ' j) :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hcard_eq : (ℬ' i).card = (ℬ' j).card := by
      have h1 := sum_blockPattern (hcard' i)
      have h2 := sum_blockPattern (hcard' j)
      rw [hpat] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) (h1.symm.trans h2)
    dsimp only [Plink]
    rw [prod_edgeProb_eq_of_lt_one hr (by omega) hD v
        (fun b hb => ⟨(hv_all' i b hb).1, hlt1 i b hb⟩),
      prod_edgeProb_eq_of_lt_one hr (by omega) hD v
        (fun b hb => ⟨(hv_all' j b hb).1, hlt1 j b hb⟩),
      hcard_eq, hpat]
  let E : Fin t → Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) :=
    fun i => {Γ | ℬ' i ⊆ link Γ v}
  have hE_meas : ∀ i : Fin t, MeasurableSet (E i) := fun i =>
    measurableSet_subset_link v fun b hb => (hv_all' i b hb).1
  let U : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) := ⋃ i ∈ I, E i
  have hU_le : μ.real U ≤ μ.real {Γ | ∃ i : Fin t, ℬ' i ⊆ link Γ v} :=
    measureReal_mono fun Γ hΓ => by
      rcases Set.mem_iUnion₂.mp hΓ with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  let X : TauCeti.UniformHypergraph r (BlockVertex r n D) → ℝ :=
    fun Γ => ∑ i ∈ I, (E i).indicator (fun _ => (1 : ℝ)) Γ
  have hPZ : (∫ Γ, X Γ ∂μ) ^ 2 ≤ μ.real U * ∫ Γ, (X Γ) ^ 2 ∂μ :=
    paley_zygmund_sum_indicator μ I E fun i _ => hE_meas i
  have hEX : ∫ Γ, X Γ ∂μ = ∑ i ∈ I, Plink (ℬ' i) := by
    rw [(integrable_sum_real I fun i _ => (integrable_const (1 : ℝ)).indicator (hE_meas i)).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hE_meas i), smul_eq_mul, mul_one]
    exact randomBlockMeasure_real_subset_link hr v (hv_all' i)
  have hEX_pos : 0 < ∫ Γ, X Γ ∂μ := by
    rw [hEX]; exact Finset.sum_pos (fun i _ => Finset.prod_pos fun b hb => hpos_ep i b hb) hI_ne
  have hEX2 : ∫ Γ, (X Γ) ^ 2 ∂μ =
      ∑ i ∈ I, Plink (ℬ' i) * ∑ j ∈ I, Plink (ℬ' j \ ℬ' i) := by
    have hsq : (fun Γ => (X Γ) ^ 2) =
        fun Γ => ∑ i ∈ I, ∑ j ∈ I, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) Γ := by
      ext Γ; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : Γ ∈ E i <;> by_cases hj : Γ ∈ E j <;> simp [Set.indicator, hi, hj]
    have hinner_int : ∀ i ∈ I, Integrable
        (fun Γ => ∑ j ∈ I, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) Γ) μ ∧
        ∫ Γ, (∑ j ∈ I, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) Γ) ∂μ =
          ∑ j ∈ I, ∫ Γ, (E i ∩ E j).indicator (fun _ => (1 : ℝ)) Γ ∂μ := fun i _ =>
      integrable_sum_real I fun j _ =>
        (integrable_const (1 : ℝ)).indicator ((hE_meas i).inter (hE_meas j))
    rw [hsq, (integrable_sum_real I fun i hi => (hinner_int i hi).1).2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hinner_int i hi).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ ((hE_meas i).inter (hE_meas j)), smul_eq_mul, mul_one]
    have hinter : E i ∩ E j = {Γ | ℬ' i ∪ ℬ' j ⊆ link Γ v} := by
      ext Γ; simp [E, Finset.union_subset_iff]
    rw [hinter, randomBlockMeasure_real_subset_link hr v fun b hb => by
      rcases mem_union.mp hb with hb' | hb'
      · exact hv_all' i b hb'
      · exact hv_all' j b hb']
    rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union disjoint_sdiff]
  -- Step 4: Maximize over intersecting pairs `(i, j) ∈ I × I`.
  let Pairs : Finset (Fin t × Fin t) := (I ×ˢ I).filter fun p => (ℬ' p.2 ∩ ℬ' p.1).Nonempty
  have hPairs_ne : Pairs.Nonempty := by
    rcases hI_ne with ⟨i₀, hi₀⟩
    refine ⟨(i₀, i₀), mem_filter.mpr ⟨mem_product.mpr ⟨hi₀, hi₀⟩, ?_⟩⟩
    simpa [inter_self] using hempty i₀
  let pairVal : Fin t × Fin t → ℝ := fun p =>
    delta n D (maxBlockOf (ℬ' p.2 ∩ ℬ' p.1)).1 * Plink (ℬ' p.2 \ ℬ' p.1)
  rcases Finset.exists_max_image Pairs pairVal hPairs_ne with ⟨⟨iStar, jStar⟩, hStar_mem, hStar_max⟩
  have hjStar : jStar ∈ I := (mem_product.mp (mem_filter.mp hStar_mem).1).2
  have hinterStar : (ℬ' jStar ∩ ℬ' iStar).Nonempty := (mem_filter.mp hStar_mem).2
  set ℓStar := maxBlockOf (ℬ' jStar ∩ ℬ' iStar)
  set M := delta n D ℓStar.1 * Plink (ℬ' jStar \ ℬ' iStar)
  have hPlink_sdiff_pos : 0 < Plink (ℬ' jStar \ ℬ' iStar) :=
    Finset.prod_pos fun b hb => hpos_ep jStar b (mem_sdiff.mp hb).1
  have hM_pos : 0 < M := mul_pos (delta_pos (by omega) (by omega) _) hPlink_sdiff_pos
  have hinner_ub : ∀ i ∈ I,
      ∑ j ∈ I, Plink (ℬ' j \ ℬ' i) ≤ ∫ Γ, X Γ ∂μ + ((r - 1 : ℕ) : ℝ) * (D : ℝ) * M := by
    intro i hi
    let Idisj := I.filter fun j => Disjoint (ℬ' j) (ℬ' i)
    let Iinter := I.filter fun j => (ℬ' j ∩ ℬ' i).Nonempty
    have hpart : ∑ j ∈ I, Plink (ℬ' j \ ℬ' i) =
        ∑ j ∈ Idisj, Plink (ℬ' j \ ℬ' i) + ∑ j ∈ Iinter, Plink (ℬ' j \ ℬ' i) := by
      have hdisj : Disjoint Idisj Iinter := Finset.disjoint_left.mpr fun j hj1 hj2 => by
        have := (Finset.disjoint_iff_inter_eq_empty.mp (mem_filter.mp hj1).2) ▸
          (mem_filter.mp hj2).2
        exact Finset.not_nonempty_empty this
      have hunion : Idisj ∪ Iinter = I := by
        ext j; simp only [Idisj, Iinter, mem_union, mem_filter]
        refine ⟨fun h => h.elim And.left And.left, fun hj => ?_⟩
        by_cases h : (ℬ' j ∩ ℬ' i).Nonempty
        · exact Or.inr ⟨hj, h⟩
        · exact Or.inl ⟨hj, Finset.disjoint_iff_inter_eq_empty.mpr
            (not_nonempty_iff_eq_empty.mp h)⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hdisj_le : ∑ j ∈ Idisj, Plink (ℬ' j \ ℬ' i) ≤ ∫ Γ, X Γ ∂μ := by
      rw [hEX, Finset.sum_congr rfl fun j hj => by
        rw [Disjoint.sdiff_eq_left (mem_filter.mp hj).2]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        Finset.prod_nonneg fun b hb => le_of_lt (hpos_ep j b hb)
    have hinter_le : ∑ j ∈ Iinter, Plink (ℬ' j \ ℬ' i) ≤ ((r - 1 : ℕ) : ℝ) * (D : ℝ) * M := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => maxBlockOf (ℬ' j ∩ ℬ' i))
        (t := (univ : Finset (Fin (numBlocks n D)))) (fun _ _ => mem_univ _)]
      have hterm_m : ∀ m : Fin (numBlocks n D),
          ∑ j ∈ Iinter.filter (fun j => maxBlockOf (ℬ' j ∩ ℬ' i) = m), Plink (ℬ' j \ ℬ' i) ≤
            (ω' m : ℝ) * M := fun m => by
        set Jm := Iinter.filter fun j => maxBlockOf (ℬ' j ∩ ℬ' i) = m
        have hdm_pos : 0 < delta n D m.1 := delta_pos (by omega) (by omega) m.1
        have hsum_le : ∑ j ∈ Jm, Plink (ℬ' j \ ℬ' i) ≤ (Jm.card : ℝ) * (M / delta n D m.1) := by
          calc
            ∑ j ∈ Jm, Plink (ℬ' j \ ℬ' i) ≤ ∑ _j ∈ Jm, (M / delta n D m.1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 := mem_filter.mp (mem_filter.mp hj).1
              have hle := hStar_max (i, j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj1.1⟩, hj1.2⟩)
              dsimp only [pairVal] at hle
              rw [(mem_filter.mp hj).2] at hle
              exact (le_div_iff₀ hdm_pos).mpr (by linarith)
            _ = (Jm.card : ℝ) * (M / delta n D m.1) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hJm_sub : Jm ⊆ ((linkVertices (ℬ' i)).filter fun u => u.1 = m).biUnion
            fun u => univ.filter fun j : Fin t => u ∈ linkVertices (ℬ' j) := fun j hj => by
          have hjne : (ℬ' j ∩ ℬ' i).Nonempty := (mem_filter.mp (mem_filter.mp hj).1).2
          have hlv_ne : (linkVertices (ℬ' j ∩ ℬ' i)).Nonempty := by
            rcases hjne with ⟨b, hb⟩
            have hb_card : b.card = r - 1 := hcard' j b (mem_inter.mp hb).1
            rcases Finset.card_pos.mp (by omega : 0 < b.card) with ⟨u, hu⟩
            exact ⟨u, mem_linkVertices_iff.mpr ⟨b, hb, hu⟩⟩
          rcases exists_mem_linkVertices_maxBlockOf hlv_ne with ⟨u, hu, hum⟩
          rw [(mem_filter.mp hj).2] at hum
          rcases mem_linkVertices_iff.mp hu with ⟨b, hb, hub⟩
          exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_linkVertices_iff.mpr
            ⟨b, (mem_inter.mp hb).2, hub⟩, hum⟩,
            mem_filter.mpr ⟨mem_univ _, mem_linkVertices_iff.mpr ⟨b, (mem_inter.mp hb).1, hub⟩⟩⟩
        have hJm_card : (Jm.card : ℝ) ≤ (ω' m : ℝ) * delta n D m.1 := by
          have h1 : (Jm.card : ℝ) ≤ ∑ u ∈ (linkVertices (ℬ' i)).filter (fun u => u.1 = m),
              ((univ.filter fun j : Fin t => u ∈ linkVertices (ℬ' j)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hJm_sub).trans Finset.card_biUnion_le
          have h2 : ∑ u ∈ (linkVertices (ℬ' i)).filter (fun u => u.1 = m),
              ((univ.filter fun j : Fin t => u ∈ linkVertices (ℬ' j)).card : ℝ) ≤
              (((linkVertices (ℬ' i)).filter (fun u => u.1 = m)).card : ℝ) * delta n D m.1 := by
            calc
              _ ≤ ∑ _u ∈ (linkVertices (ℬ' i)).filter (fun u => u.1 = m), delta n D m.1 :=
                Finset.sum_le_sum fun u hu => hwb2' m u (mem_filter.mp hu).2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have h3 : (((linkVertices (ℬ' i)).filter (fun u => u.1 = m)).card : ℝ) ≤ (ω' m : ℝ) := by
            rw [← (mem_filter.mp hi).2]
            exact_mod_cast card_filter_linkVertices_le_blockPattern (ℬ' i) m
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hdm_pos.le))
        calc
          ∑ j ∈ Jm, Plink (ℬ' j \ ℬ' i) ≤ (Jm.card : ℝ) * (M / delta n D m.1) := hsum_le
          _ ≤ ((ω' m : ℝ) * delta n D m.1) * (M / delta n D m.1) :=
            mul_le_mul_of_nonneg_right hJm_card (div_nonneg hM_pos.le hdm_pos.le)
          _ = (ω' m : ℝ) * M := by field_simp [hdm_pos.ne']
      calc
        _ ≤ ∑ m : Fin (numBlocks n D), (ω' m : ℝ) * M := Finset.sum_le_sum fun m _ => hterm_m m
        _ = (∑ m : Fin (numBlocks n D), (ω' m : ℝ)) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ ((r - 1 : ℕ) : ℝ) * (D : ℝ) * M := by
          gcongr
          have hsum_ω : ∑ m : Fin (numBlocks n D), ω' m ≤ (r - 1) * D := by
            rw [← (mem_filter.mp hi).2, sum_blockPattern (hcard' i), mul_comm]
            exact Nat.mul_le_mul_left (r - 1) (hwb1' i)
          exact_mod_cast hsum_ω
    linarith
  -- Step 5: Combine `hPZ` and `hinner_ub`, then case split on `K ≤ 𝔼[X]`.
  set K := ((r - 1 : ℕ) : ℝ) * (D : ℝ) * M
  have hK_pos : 0 < K := by
    have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD0 : (0 : ℝ) < (D : ℝ) := by positivity
    positivity
  have hEX2_le : ∫ Γ, (X Γ) ^ 2 ∂μ ≤ (∫ Γ, X Γ ∂μ) * (∫ Γ, X Γ ∂μ + K) := by
    rw [hEX2]
    calc
      ∑ i ∈ I, Plink (ℬ' i) * ∑ j ∈ I, Plink (ℬ' j \ ℬ' i)
          ≤ ∑ i ∈ I, Plink (ℬ' i) * (∫ Γ, X Γ ∂μ + K) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinner_ub i hi)
          (Finset.prod_nonneg fun b hb => le_of_lt (hpos_ep i b hb))
      _ = (∫ Γ, X Γ ∂μ) * (∫ Γ, X Γ ∂μ + K) := by rw [← Finset.sum_mul, hEX]
  have hEX_le : ∫ Γ, X Γ ∂μ ≤ μ.real U * (∫ Γ, X Γ ∂μ + K) := by
    have h1 := hPZ.trans (mul_le_mul_of_nonneg_left hEX2_le ENNReal.toReal_nonneg)
    exact le_of_mul_le_mul_left (by linarith [sq (∫ Γ, X Γ ∂μ)]) hEX_pos
  by_cases hcase : K ≤ ∫ Γ, X Γ ∂μ
  · have h1 : ∫ Γ, X Γ ∂μ ≤ μ.real U * (2 * ∫ Γ, X Γ ∂μ) :=
      hEX_le.trans (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg)
    exact (min_le_left _ _).trans ((show (1 / 2 : ℝ) ≤ μ.real U by nlinarith).trans hU_le)
  · push Not at hcase
    have hU_lb : (∫ Γ, X Γ ∂μ) / (2 * K) ≤ μ.real U := (div_le_iff₀ (by positivity)).mpr
      (hEX_le.trans (mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg))
    -- Step 6: Cancel `Plink (ℬ' jStar \ ℬ' iStar)` and minimize over `b ∈ ℬ' jStar ∩ ℬ' iStar`.
    have hEX_const : ∫ Γ, X Γ ∂μ = (I.card : ℝ) * Plink (ℬ' jStar) := by
      rw [hEX, Finset.sum_congr rfl fun i hi => hPlink_eq_const i hi jStar hjStar,
        Finset.sum_const, nsmul_eq_mul]
    have hsplit_j : Plink (ℬ' jStar) =
        Plink (ℬ' jStar \ ℬ' iStar) * Plink (ℬ' jStar ∩ ℬ' iStar) := by
      dsimp only [Plink]
      rw [← Finset.prod_union (disjoint_sdiff_inter (ℬ' jStar) (ℬ' iStar)),
        Finset.sdiff_union_inter]
    have hcancel : (∫ Γ, X Γ ∂μ) / (2 * K) =
        (I.card : ℝ) * Plink (ℬ' jStar ∩ ℬ' iStar) /
          (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * delta n D ℓStar.1) := by
      rw [hEX_const, hsplit_j]
      dsimp only [K, M]
      have hd_ne : delta n D ℓStar.1 ≠ 0 := (delta_pos (by omega) (by omega) _).ne'
      have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < r - 1)).ne'
      have hD_ne : (D : ℝ) ≠ 0 := by positivity
      field_simp [hPlink_sdiff_pos.ne', hd_ne, hr1_ne, hD_ne]
    rcases Finset.exists_min_image (ℬ' jStar ∩ ℬ' iStar)
        (fun b => (edgeProb r n D (insert v b) : ℝ)) hinterStar with ⟨bStar, hbStar_mem, hbStar_min⟩
    have hbStar_j : bStar ∈ ℬ' jStar := (mem_inter.mp hbStar_mem).1
    have hℓStar_pos : 1 ≤ ℓStar.1 := by
      have hlv_ne : (linkVertices (ℬ' jStar ∩ ℬ' iStar)).Nonempty := by
        have hb_card : bStar.card = r - 1 := hcard' jStar bStar hbStar_j
        rcases Finset.card_pos.mp (by omega : 0 < bStar.card) with ⟨u, hu⟩
        exact ⟨u, mem_linkVertices_iff.mpr ⟨bStar, hbStar_mem, hu⟩⟩
      rcases exists_mem_linkVertices_maxBlockOf hlv_ne with ⟨u, hu, huℓ⟩
      rcases mem_linkVertices_iff.mp hu with ⟨b, hb, hub⟩
      have hu0 := hno0 jStar b (mem_inter.mp hb).1 u (mem_insert_of_mem hub)
      rw [huℓ] at hu0; omega
    have hpStar_lb : pStar r n D * delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1) ≤
        (edgeProb r n D (insert v bStar) : ℝ) := by
      have hlt := hlt1 jStar bStar hbStar_j
      rw [edgeProb_coe hr (by omega) hD, edgeProbReal_eq_min_prod] at hlt ⊢
      rw [min_eq_right (le_of_lt ((min_lt_iff.mp hlt).resolve_left (lt_irrefl 1)))]
      have hb_card : bStar.card = r - 1 := hcard' jStar bStar hbStar_j
      rcases Finset.card_pos.mp (by omega : 0 < bStar.card) with ⟨u, hu⟩
      have hd_le : delta n D (ℓStar.1 + 1) ≤ delta n D (u.1.1 + 1) :=
        delta_antitone (by omega) (by omega) (Nat.succ_pos _)
          (Nat.succ_le_succ (le_maxBlockOf (mem_linkVertices_iff.mpr ⟨bStar, hbStar_mem, hu⟩)))
      have hprod_ge : delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1) ≤
          ∏ w ∈ insert v bStar, delta n D (w.1.1 + 1) := by
        rw [Finset.prod_insert (hv_all' jStar bStar hbStar_j).1, hvk,
          ← Finset.mul_prod_erase bStar (fun w => delta n D (w.1.1 + 1)) hu]
        have hrest : 1 ≤ ∏ w ∈ bStar.erase u, delta n D (w.1.1 + 1) :=
          one_le_prod_real _ _ fun w _ => one_le_delta (by omega) (by omega) _
        have hdu : delta n D (ℓStar.1 + 1) ≤
            delta n D (u.1.1 + 1) * ∏ w ∈ bStar.erase u, delta n D (w.1.1 + 1) :=
          hd_le.trans ((mul_one _).symm.trans_le
            (mul_le_mul_of_nonneg_left hrest (delta_pos (by omega) (by omega) _).le))
        exact mul_le_mul_of_nonneg_left hdu (delta_pos (by omega) (by omega) _).le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_ge (pStar_pos hr (by omega) hD).le
    have hPlink_inter_ge :
        (pStar r n D * delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1)) ^ D ≤
          Plink (ℬ' jStar ∩ ℬ' iStar) := by
      have hp_nn : 0 ≤ pStar r n D * delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1) :=
        mul_nonneg (mul_nonneg (pStar_pos hr (by omega) hD).le
          (delta_pos (by omega) (by omega) _).le) (delta_pos (by omega) (by omega) _).le
      have hcard_le : (ℬ' jStar ∩ ℬ' iStar).card ≤ D :=
        (Finset.card_le_card inter_subset_left).trans (hwb1' jStar)
      calc
        (pStar r n D * delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1)) ^ D
            ≤ (edgeProb r n D (insert v bStar) : ℝ) ^ D := pow_le_pow_left₀ hp_nn hpStar_lb D
        _ ≤ (edgeProb r n D (insert v bStar) : ℝ) ^ (ℬ' jStar ∩ ℬ' iStar).card :=
          pow_le_pow_of_le_one (hpos_ep jStar bStar hbStar_j).le
            (le_of_lt (hlt1 jStar bStar hbStar_j)) hcard_le
        _ = ∏ _b ∈ ℬ' jStar ∩ ℬ' iStar, (edgeProb r n D (insert v bStar) : ℝ) :=
          (Finset.prod_const _).symm
        _ ≤ Plink (ℬ' jStar ∩ ℬ' iStar) :=
          prod_le_prod_real _ (fun _ _ => (hpos_ep jStar bStar hbStar_j).le)
            (fun b hb => hbStar_min b hb)
    have hdenom_pos : 0 < 2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * delta n D ℓStar.1 := by
      have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hD0 : (0 : ℝ) < (D : ℝ) := by positivity
      have hd0 : 0 < delta n D ℓStar.1 := delta_pos (by omega) (by omega) _
      positivity
    have hfinal : (t : ℝ) * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
        (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) ≤ μ.real U := by
      calc
        (t : ℝ) * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
            (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)
            ≤ (t : ℝ) * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ (2 * D) *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) := by
              have hpow_le : (log2 (log2 (n : ℝ))) ^ D ≤ (log2 (log2 (n : ℝ))) ^ (2 * D) :=
                pow_le_pow_right₀ (by linarith) (by omega)
              have hn_nn : 0 ≤ (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) :=
                Real.rpow_nonneg (Nat.cast_nonneg n) _
              gcongr
        _ = ((t : ℝ) / (2 * log2 (log2 (n : ℝ))) ^ ((r - 1) * D)) *
              ((2 : ℝ) ^ ((r - 1) * D) * (log2 (n : ℝ)) ^ 2 *
                (log2 (log2 (n : ℝ))) ^ ((r + 1) * D) *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) := by
              have hexp : (r + 1) * D = (r - 1) * D + 2 * D := by
                rw [show r + 1 = (r - 1) + 2 by omega, add_mul]
              rw [mul_pow, hexp, pow_add]
              have h2ne : (2 : ℝ) ^ ((r - 1) * D) ≠ 0 := by positivity
              have hllne : (log2 (log2 (n : ℝ))) ^ ((r - 1) * D) ≠ 0 :=
                pow_ne_zero _ (by linarith)
              field_simp [h2ne, hllne]
        _ ≤ (I.card : ℝ) *
              ((2 : ℝ) ^ ((r - 1) * D) * (log2 (n : ℝ)) ^ 2 *
                (log2 (log2 (n : ℝ))) ^ ((r + 1) * D) *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) := by
              refine mul_le_mul_of_nonneg_right ht_le_I ?_
              have hll_nn : 0 ≤ (log2 (log2 (n : ℝ))) ^ ((r + 1) * D) :=
                pow_nonneg (by linarith) _
              have hn_nn : 0 ≤ (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1) :=
                Real.rpow_nonneg (Nat.cast_nonneg n) _
              positivity
        _ = (I.card : ℝ) * (pStar r n D * delta n D (k.1 + 1) * delta n D (ℓStar.1 + 1)) ^ D /
              (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * delta n D ℓStar.1) := by
              rw [← pStar_pow_D_mul_delta hr hD hn16 hk1 hℓStar_pos, mul_div_assoc]
        _ ≤ (I.card : ℝ) * Plink (ℬ' jStar ∩ ℬ' iStar) /
              (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) * delta n D ℓStar.1) := by gcongr
        _ = (∫ Γ, X Γ ∂μ) / (2 * K) := hcancel.symm
        _ ≤ μ.real U := hU_lb
    exact (min_le_right _ _).trans (hfinal.trans hU_le)

end Papers.arxiv_2511_23341
