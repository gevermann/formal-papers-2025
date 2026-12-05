/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.FireworkProcess
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.ENat

/-!
# Percolation Criteria for Firework and Bi-Directional Firework Processes

This module proves Lemma 2.1 (`\label{lem:fire_bifire}`, lines 254–316 of
`beta-ressubmissao_SPA-02Out.tex`), establishing renewal
criteria for positive percolation probability in the uni-directional firework process
$\mathrm{FW}(I)$ and extinction / survival criteria in the bi-directional firework process
$\mathrm{BFW}(I)$ via the mirrored coupling $\mathrm{BFW}^*(I^*)$.

## Main declarations

- `iIndepFun_slices`: independence of measurable functions evaluated on pairwise disjoint finite
  slices of an `iIndepFun` family.
- `fw_percolates_pos_iff_summable`: Lemma 2.1(i), `P(FW(I) percolates) > 0` iff
  `∑ n, ∏ i ≤ n, P(I ≤ i)` converges.
- `bfw_percolates_pos_of_summable`: Lemma 2.1(ii), summability implies `P(BFW(I) percolates) > 0`.
- `bfw_percolates_zero_of_not_summable_sq`: Lemma 2.1(iii), divergence of
  `∑ n, ∏ i ≤ n, P(I ≤ i)^2` implies `P(BFW(I) percolates) = 0`.

## Source correspondence

- Lemma 2.1 (`\label{lem:fire_bifire}`, `beta-ressubmissao_SPA-02Out.tex`, lines 254–316):
  `fw_percolates_pos_iff_summable`, `bfw_percolates_pos_of_summable`,
  `bfw_percolates_zero_of_not_summable_sq`.
-/

public section

namespace Papers.arxiv_2503_09766

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Percolation criteria for `FW(I)` and `BFW(I)` (Lemma 2.1) -/

private noncomputable def nonnegExt (J : ℕ → ℕ∞) (z : ℤ) : ℕ∞ :=
  if 0 ≤ z then J z.toNat else 0

private theorem not_fwPercolates_nonnegExt_iff (J : ℕ → ℕ∞) :
    ¬ FwPercolates (nonnegExt J) ↔
      ∃ m : ℕ, ∀ u ∈ Finset.Iic m, J u ≤ ((m - u : ℕ) : ℕ∞) := by
  rw [not_fwPercolates_iff]; simp [nonnegExt]

/-- Measurable functions applied to pairwise disjoint finite index slices of an `iIndepFun`
family remain mutually independent. -/
theorem iIndepFun_slices {Ω ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
    {P : Measure Ω} {Y : Ω → ι → κ} (hY_meas : ∀ p : ι, Measurable (fun ω ↦ Y ω p))
    (hY_indep : iIndepFun (fun p : ι ↦ fun ω ↦ Y ω p) P)
    {α β : Type*} [MeasurableSpace β]
    {S : α → Finset ι} (hS_disj : Pairwise (Function.onFun Disjoint S))
    {f : ∀ a : α, (S a → κ) → β} (hf_meas : ∀ a : α, Measurable (f a)) :
    iIndepFun (fun a : α ↦ fun ω ↦ f a fun p : S a ↦ Y ω p.1) P := by
  classical
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  have hproj : iIndepFun (fun a : α ↦ fun ω (p : S a) ↦ Y ω p.1) P := by
    rw [iIndepFun_iff]; intro U G hG; induction U using Finset.induction_on with
    | empty => simp
    | @insert a U' haU ih =>
        have hinter_ins : (⋂ i ∈ insert a U', G i) = G a ∩ ⋂ i ∈ U', G i := by ext ω; simp
        rw [hinter_ins, Finset.prod_insert haU]
        have hind := hY_indep.indepFun_finset (S a) (U'.biUnion S)
          (Finset.disjoint_left.mpr fun p hpA hpB ↦ by
            obtain ⟨b, hb, hp⟩ := Finset.mem_biUnion.mp hpB
            exact Finset.disjoint_left.mp (hS_disj (by rintro rfl; exact haU hb)) hpA hp)
          hY_meas
        have hm_right : MeasurableSet[MeasurableSpace.comap
            (fun ω (p : U'.biUnion S) ↦ Y ω p.1) inferInstance] (⋂ b ∈ U', G b) := by
          refine Finset.measurableSet_biInter U' fun b hb ↦ ?_
          obtain ⟨A, hA, hA_eq⟩ := hG b (Finset.mem_insert_of_mem hb); rw [← hA_eq]
          exact ⟨(fun x : U'.biUnion S → κ ↦ fun p : S b ↦
              x ⟨p.1, Finset.mem_biUnion.mpr ⟨b, hb, p.2⟩⟩) ⁻¹' A,
            (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hA, rfl⟩
        rw [hind.meas_inter (hG a (Finset.mem_insert_self a U')) hm_right,
          ih fun b hb ↦ hG b (Finset.mem_insert_of_mem hb)]
  have hcomp := hproj.comp f hf_meas
  rw [iIndepFun_iff]; intro U E hE; exact (iIndepFun_iff _ _ _).mp hcomp U hE

private theorem fw_renewal_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {J : Ω → ℕ → ℕ∞} (hJ_meas : ∀ u : ℕ, Measurable (fun ω ↦ J ω u))
    (hJ_indep : iIndepFun (fun u : ℕ ↦ fun ω ↦ J ω u) P)
    {q : ℕ → ℝ} (hq_nonneg : ∀ i : ℕ, 0 ≤ q i) (hq0_pos : 0 < q 0)
    (hq_ge : ∀ u i : ℕ, q i ≤ P.real {ω | J ω u ≤ (i : ℕ∞)})
    (hq_eq : ∀ u : ℕ, 1 ≤ u → ∀ i : ℕ, P.real {ω | J ω u ≤ (i : ℕ∞)} = q i) :
    (¬ Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i) →
      P {ω | FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)} = 0) ∧
    ((∀ i : ℕ, P.real {ω | J ω 0 ≤ (i : ℕ∞)} = q i) →
      Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), q i) →
      0 < P {ω | FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)}) := by
  have : IsProbabilityMeasure P := hJ_indep.isProbabilityMeasure
  let E (m : ℕ) : Set Ω := ⋂ u ∈ Finset.Iic m, {ω | J ω u ≤ ((m - u : ℕ) : ℕ∞)}
  let a (n : ℕ) : ℝ := ∏ i ∈ Finset.range (n + 1), q i
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ Finset.measurableSet_biInter _ fun u _ ↦
    hJ_meas u (MeasurableSet.of_discrete (s := Set.Iic ((m - u : ℕ) : ℕ∞)))
  have hF_meas : ∀ j : ℕ, MeasurableSet (disjointed E j) := MeasurableSet.disjointed hE_meas
  have hnot_perc : {ω | ¬ FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)} = ⋃ m, E m := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, E]
    exact not_fwPercolates_nonnegExt_iff (J ω)
  have hE_prod : ∀ m : ℕ,
      P.real (E m) = ∏ u ∈ Finset.Iic m, P.real {ω | J ω u ≤ ((m - u : ℕ) : ℕ∞)} := fun m ↦ by
    have hm := hJ_indep.meas_biInter (S := Finset.Iic m)
      (s := fun u ↦ {ω | J ω u ≤ ((m - u : ℕ) : ℕ∞)})
      fun u _ ↦ ⟨Set.Iic ((m - u : ℕ) : ℕ∞), MeasurableSet.of_discrete, rfl⟩
    dsimp only [E]
    rw [Measure.real, hm, ENNReal.toReal_prod]
    rfl
  have ha_Iic : ∀ m : ℕ, a m = ∏ u ∈ Finset.Iic m, q (m - u) := fun m ↦ by
    rw [← Nat.range_succ_eq_Iic]; exact (Finset.prod_range_reflect q (m + 1)).symm
  have ha_le_E : ∀ m : ℕ, a m ≤ P.real (E m) := fun m ↦ by
    rw [hE_prod, ha_Iic]
    exact Finset.prod_le_prod₀ (fun u _ ↦ hq_nonneg (m - u)) (fun u _ ↦ hq_ge u (m - u))
  have ha_eq_E : (∀ i : ℕ, P.real {ω | J ω 0 ≤ (i : ℕ∞)} = q i) →
      ∀ m : ℕ, P.real (E m) = a m := fun hq0 m ↦ by
    rw [hE_prod, ha_Iic]; refine Finset.prod_congr rfl fun u _ ↦ ?_
    rcases Nat.eq_zero_or_pos u with rfl | hu; exacts [hq0 m, hq_eq u hu (m - u)]
  have hEm_decomp : ∀ m : ℕ,
      E m = disjointed E m ∪ ⋃ j ∈ Finset.range m, (E m ∩ disjointed E j) := fun m ↦ by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff]
    refine ⟨fun hm ↦ ?_,
      fun h ↦ by rcases h with hm | ⟨_, _, hm, _⟩; exacts [disjointed_subset E m hm, hm]⟩
    classical
    have hex : ∃ k : ℕ, ω ∈ E k := ⟨m, hm⟩
    have hj_mem : ω ∈ disjointed E (Nat.find hex) := by
      rw [disjointed, Finset.sup_eq_iSup]; simp_rw [Set.iSup_eq_iUnion]
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_Iio, not_exists]
      exact ⟨Nat.find_spec hex, fun i hi hmem ↦ Nat.find_min hex hi hmem⟩
    rcases Nat.eq_or_lt_of_le (Nat.find_min' hex hm) with hEq | hlt
    exacts [hEq ▸ Or.inl hj_mem, Or.inr ⟨Nat.find hex, hlt, hm, hj_mem⟩]
  have hEm_inter : ∀ j m : ℕ, j < m →
      P.real (E m ∩ disjointed E j) = P.real (disjointed E j) * a (m - j - 1) := by
    intro j m hjm; let R_jm : Set Ω := ⋂ u ∈ Finset.Ioc j m, {ω | J ω u ≤ ((m - u : ℕ) : ℕ∞)}
    have hinter_eq : E m ∩ disjointed E j = disjointed E j ∩ R_jm := by
      ext ω; simp only [R_jm, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioc, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hm, hj⟩ ↦ ⟨hj, fun u hu ↦ ?_⟩, fun ⟨hj, hr⟩ ↦ ⟨?_, hj⟩⟩
      · simp only [E, Set.mem_iInter, Finset.mem_Iic, Set.mem_ofPred_eq] at hm; exact hm u hu.2
      · simp only [E, Set.mem_iInter, Finset.mem_Iic, Set.mem_ofPred_eq]; intro u hum
        by_cases huj : u ≤ j
        · have hjE := disjointed_subset E j hj
          simp only [E, Set.mem_iInter, Finset.mem_Iic, Set.mem_ofPred_eq] at hjE
          exact (hjE u huj).trans (ENat.natCast_le_natCast.mpr (by omega))
        · exact hr u ⟨by omega, hum⟩
    have hindep_meas : P (disjointed E j ∩ R_jm) = P (disjointed E j) * P R_jm := by
      have hind := hJ_indep.indepFun_finset (Finset.Iic j) (Finset.Ioc j m)
        (Finset.Iic_disjoint_Ioc le_rfl) hJ_meas
      have hm1 : MeasurableSet[MeasurableSpace.comap (fun ω (u : Finset.Iic j) ↦ J ω u.1)
          inferInstance] (disjointed E j) := by
        rw [disjointed, Finset.sup_eq_iSup]; simp_rw [Set.iSup_eq_iUnion]
        refine MeasurableSet.diff
          ⟨Set.univ.pi fun u : Finset.Iic j ↦ Set.Iic ((j - u.1 : ℕ) : ℕ∞),
            MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete, by ext ω; simp [E, Pi.le_def]⟩
          (Finset.measurableSet_biUnion (Finset.Iio j) fun i hi ↦ ?_)
        rw [Finset.mem_Iio] at hi
        refine ⟨⋂ u : Finset.Iic j, ⋂ (_ : u.1 ≤ i),
            (fun x : Finset.Iic j → ℕ∞ ↦ x u) ⁻¹' Set.Iic ((i - u.1 : ℕ) : ℕ∞),
          MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦
            (measurable_pi_apply u) MeasurableSet.of_discrete, ?_⟩
        ext ω; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall,
          Finset.mem_Iic, Set.mem_iInter]
        exact ⟨fun h u hui ↦ h u (by omega) hui, fun h u huj hui ↦ h u hui⟩
      exact hind.meas_inter hm1 ⟨Set.univ.pi fun u : Finset.Ioc j m ↦ Set.Iic ((m - u.1 : ℕ) : ℕ∞),
        MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete, by ext ω; simp [R_jm, Pi.le_def]⟩
    have hR_prod : P.real R_jm = a (m - j - 1) := by
      have hm := hJ_indep.meas_biInter (S := Finset.Ioc j m)
        (s := fun u ↦ {ω | J ω u ≤ ((m - u : ℕ) : ℕ∞)})
        fun u _ ↦ ⟨Set.Iic ((m - u : ℕ) : ℕ∞), MeasurableSet.of_discrete, rfl⟩
      simp only [Measure.real, R_jm, hm, ENNReal.toReal_prod, a]
      rw [show m - j - 1 + 1 = m - j by omega]
      refine Finset.prod_bij (fun u _ ↦ m - u)
        (fun u hu ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hu; omega))
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          have := Finset.mem_Ioc.mp hu₁; have := Finset.mem_Ioc.mp hu₂; omega)
        (fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          exact ⟨m - i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun u hu ↦ hq_eq u (by have := Finset.mem_Ioc.mp hu; omega) (m - u))
    rw [hinter_eq]; simp only [Measure.real, hindep_meas, ENNReal.toReal_mul]
    rw [← Measure.real, ← Measure.real, hR_prod]
  have hEm_real : ∀ m : ℕ,
      P.real (E m) = P.real (disjointed E m) +
        ∑ j ∈ Finset.range m, P.real (disjointed E j) * a (m - j - 1) := fun m ↦ by
    have hmeas_eq : P (E m) =
        P (disjointed E m) + ∑ j ∈ Finset.range m, P (E m ∩ disjointed E j) := by
      conv_lhs => rw [hEm_decomp m]
      rw [measure_union (Set.disjoint_iUnion₂_right.mpr fun j hj ↦
          ((disjoint_disjointed E) (Finset.mem_range.mp hj).ne').mono_right Set.inter_subset_right)
          (Finset.measurableSet_biUnion _ fun j _ ↦ (hE_meas m).inter (hF_meas j)),
        measure_biUnion_finset (fun _ _ _ _ hij ↦
          ((disjoint_disjointed E) hij).mono Set.inter_subset_right Set.inter_subset_right)
          fun j _ ↦ (hE_meas m).inter (hF_meas j)]
    simp only [Measure.real, hmeas_eq,
      ENNReal.toReal_add (measure_ne_top P _) (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _),
      ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ hEm_inter j m (Finset.mem_range.mp hj))
  have hsum_id : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), P.real (E m) =
      ∑ j ∈ Finset.range (N + 1),
        P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N - j), a k) := fun N ↦ by
    simp_rw [hEm_real, mul_add, mul_one, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_sigma' (Finset.range (N + 1)) Finset.range
        (fun m j ↦ P.real (disjointed E j) * a (m - j - 1)),
      show (∑ j ∈ Finset.range (N + 1),
          P.real (disjointed E j) * ∑ k ∈ Finset.range (N - j), a k) =
        ∑ q ∈ (Finset.range (N + 1)).sigma (fun j ↦ Finset.range (N - j)),
          P.real (disjointed E q.1) * a q.2 by
        simp_rw [Finset.mul_sum]; exact Finset.sum_sigma' (Finset.range (N + 1)) _ _]
    refine Finset.sum_bij
      (fun (p : (m : ℕ) × ℕ) _ ↦ (⟨p.2, p.1 - p.2 - 1⟩ : (j : ℕ) × ℕ))
      (fun p hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢; dsimp; omega)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have hsnd : p₁.1 - p₁.2 - 1 = p₂.1 - p₂.2 - 1 := congrArg Sigma.snd h
        exact Sigma.ext (by omega) (heq_of_eq (by omega)))
      (fun q hq ↦ by
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
        refine ⟨⟨q.1 + q.2 + 1, q.1⟩, ?_, Sigma.ext rfl (heq_of_eq (by dsimp; omega))⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp; omega)
      (fun _ _ ↦ rfl)
  have hF_sum_le : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), P.real (disjointed E j) ≤
      P.real (⋃ m, E m) := fun M ↦ by
    have hle := measure_mono (μ := P) (Set.iUnion₂_subset fun j (_ : j ∈ Finset.range (M + 1)) ↦
      (disjointed_subset E j).trans (Set.subset_iUnion E j))
    rw [measure_biUnion_finset ((disjoint_disjointed E).set_pairwise _) fun j _ ↦ hF_meas j] at hle
    have hle' := ENNReal.toReal_mono (measure_ne_top P _) hle
    rwa [ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _] at hle'
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ Finset.prod_nonneg fun i _ ↦ hq_nonneg i
  have hcompl : {ω | FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)} = (⋃ m, E m)ᶜ := by
    rw [← hnot_perc]; ext ω; simp
  refine ⟨fun hnsum ↦ ?_, fun hq0 hsum ↦ ?_⟩
  · have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), a m) atTop atTop :=
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nn).mp hnsum).comp (tendsto_add_atTop_nat 1)
    have hge1 : 1 ≤ P.real (⋃ m, E m) := by
      refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ))
        (f := fun N ↦ (∑ m ∈ Finset.range (N + 1), a m) / (1 + ∑ m ∈ Finset.range (N + 1), a m))
        (g := fun _ ↦ P.real (⋃ m, E m)) ?_ tendsto_const_nhds ?_
      · have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / (1 + x)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
        rw [sub_zero] at h1
        have h1' : Tendsto (fun x : ℝ ↦ x / (1 + x)) atTop (𝓝 1) :=
          h1.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hne : 1 + x ≠ 0 := by linarith
            field_simp [hne]; ring)
        exact h1'.comp htend
      · filter_upwards [htend.eventually (eventually_gt_atTop (0 : ℝ))] with N hAN
        refine (div_le_iff₀ (by linarith)).mpr ?_
        calc ∑ m ∈ Finset.range (N + 1), a m
            ≤ ∑ m ∈ Finset.range (N + 1), P.real (E m) := Finset.sum_le_sum fun m _ ↦ ha_le_E m
          _ = ∑ j ∈ Finset.range (N + 1),
                P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N - j), a k) := hsum_id N
          _ ≤ ∑ j ∈ Finset.range (N + 1),
                P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N + 1), a k) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (by
                linarith [Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by have := Finset.mem_range.mp hj; omega : N - j ≤ N + 1))
                  (fun i _ _ ↦ ha_nn i)]) ENNReal.toReal_nonneg
          _ = (∑ j ∈ Finset.range (N + 1), P.real (disjointed E j)) *
                (1 + ∑ k ∈ Finset.range (N + 1), a k) := (Finset.sum_mul _ _ _).symm
          _ ≤ P.real (⋃ m, E m) * (1 + ∑ k ∈ Finset.range (N + 1), a k) :=
              mul_le_mul_of_nonneg_right (hF_sum_le N) (by linarith)
    have h1 : P (⋃ m, E m) = 1 := le_antisymm prob_le_one
      (ENNReal.ofReal_one ▸ (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr hge1)
    rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.iUnion hE_meas), h1, tsub_self]
  · have hle_tsum : ∀ J₀ : ℕ,
        (∑ j ∈ Finset.range (J₀ + 1), P.real (disjointed E j)) * (1 + ∑' k, a k) ≤ ∑' m, a m := by
      intro J₀; rw [Finset.sum_mul]
      have htend_s : ∀ s : Finset ℕ, Tendsto (fun N : ℕ ↦ ∑ j ∈ s,
          P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N - j), a k)) atTop
          (nhds (∑ j ∈ s, P.real (disjointed E j) * (1 + ∑' k, a k))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
            simpa only [Finset.sum_insert hj, Function.comp_apply, a] using (tendsto_const_nhds.mul
              (tendsto_const_nhds.add (hsum.tendsto_sum_tsum_nat.comp
                (tendsto_sub_atTop_nat j)))).add ih
      refine le_of_tendsto (htend_s (Finset.range (J₀ + 1))) ?_
      · filter_upwards [eventually_ge_atTop J₀] with N hNJ
        calc ∑ j ∈ Finset.range (J₀ + 1),
                P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N - j), a k)
            ≤ ∑ j ∈ Finset.range (N + 1),
                P.real (disjointed E j) * (1 + ∑ k ∈ Finset.range (N - j), a k) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ ↦
                mul_nonneg ENNReal.toReal_nonneg
                  (by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N - j)) ↦ ha_nn k])
          _ = ∑ m ∈ Finset.range (N + 1), P.real (E m) := (hsum_id N).symm
          _ = ∑ m ∈ Finset.range (N + 1), a m := Finset.sum_congr rfl fun m _ ↦ ha_eq_E hq0 m
          _ ≤ ∑' m, a m := hsum.sum_le_tsum _ fun m _ ↦ ha_nn m
    have hF_summable : Summable (fun j : ℕ ↦ P.real (disjointed E j)) :=
      summable_of_sum_range_le (c := (1 : ℝ)) (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ by
        cases n with
        | zero => simp
        | succ n =>
            exact (hF_sum_le n).trans
              (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hprod_le : P.real (⋃ m, E m) * (1 + ∑' k, a k) ≤ ∑' m, a m := by
      rw [show P.real (⋃ m, E m) = ∑' j, P.real (disjointed E j) by
        rw [← iUnion_disjointed, Measure.real, measure_iUnion (disjoint_disjointed E) hF_meas,
          ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top P _]; rfl]
      exact le_of_tendsto
        ((hF_summable.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds)
        (Eventually.of_forall hle_tsum)
    have ha0_pos : 0 < a 0 := by simp [a, hq0_pos]
    have htsum_pos : 0 < ∑' k, a k := ha0_pos.trans_le (hsum.le_tsum 0 fun r _ ↦ ha_nn r)
    have hlt1 : P.real (⋃ m, E m) < 1 := by nlinarith
    rw [hcompl, prob_compl_eq_one_sub (MeasurableSet.iUnion hE_meas)]
    exact tsub_pos_of_lt
      (ENNReal.ofReal_one ▸ (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top P _)).mpr hlt1)

/-- Lemma 2.1(i) (`\label{lem:fire_bifire}`): `P(FW(I) percolates) > 0` iff
`∑_{n=0}^∞ ∏_{i=0}^n P(I ≤ i) < ∞`. -/
theorem fw_percolates_pos_iff_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I : Ω → ℤ → ℕ∞} (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_pos : 0 < P.real {ω | I ω 0 = 0}) (_h0_lt : P.real {ω | I ω 0 = 0} < 1) :
    0 < P {ω | FwPercolates (I ω)} ↔
      Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), P.real {ω | I ω 0 ≤ (i : ℕ∞)}) := by
  let J : Ω → ℕ → ℕ∞ := fun ω u ↦ I ω (u : ℤ)
  have hJ_ident : ∀ u i : ℕ,
      P.real {ω | J ω u ≤ (i : ℕ∞)} = P.real {ω | I ω 0 ≤ (i : ℕ∞)} := fun u i ↦ by
    have h1 := (hI_ident (u : ℤ)).measure_mem_eq (MeasurableSet.of_discrete (s := Set.Iic (i : ℕ∞)))
    simpa [Measure.real, J, Set.preimage] using congrArg ENNReal.toReal h1
  have hq0_pos : 0 < P.real {ω | I ω 0 ≤ (0 : ℕ∞)} := by simpa [nonpos_iff_eq_zero] using h0_pos
  have hren := fw_renewal_bounds P (q := fun i : ℕ ↦ P.real {ω | I ω 0 ≤ (i : ℕ∞)})
    (fun u ↦ hI_meas (u : ℤ)) (hI_indep.precomp Nat.cast_injective)
    (fun _ ↦ ENNReal.toReal_nonneg) hq0_pos (fun u i ↦ (hJ_ident u i).ge) (fun u _ i ↦ hJ_ident u i)
  have hev : {ω | FwPercolates (I ω)} =
      {ω | FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)} := by
    ext ω; rw [← not_iff_not]
    exact (not_fwPercolates_iff (I ω)).trans (not_fwPercolates_nonnegExt_iff (J ω)).symm
  rw [hev]; refine ⟨fun hpos ↦ ?_, hren.2 (fun i ↦ hJ_ident 0 i)⟩
  by_contra hnsum; exact hpos.ne' (hren.1 hnsum)

/-- Lemma 2.1(ii) (`\label{lem:fire_bifire}`): if `∑_{n=0}^∞ ∏_{i=0}^n P(I ≤ i) < ∞`, then
`P(BFW(I) percolates) > 0`. -/
theorem bfw_percolates_pos_of_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I : Ω → ℤ → ℕ∞} (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_pos : 0 < P.real {ω | I ω 0 = 0}) (h0_lt : P.real {ω | I ω 0 = 0} < 1)
    (hsum : Summable (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), P.real {ω | I ω 0 ≤ (i : ℕ∞)})) :
    0 < P {ω | BfwPercolates (I ω)} :=
  ((fw_percolates_pos_iff_summable P hI_meas hI_indep hI_ident h0_pos h0_lt).mpr hsum).trans_le
    (measure_mono fun ω h ↦ fwPercolates_imp_bfwPercolates (I ω) h)

/-- Lemma 2.1(iii) (`\label{lem:fire_bifire}`): if `∑_{n=0}^∞ ∏_{i=0}^n P(I ≤ i)^2 = ∞`, then
`P(BFW(I) percolates) = 0`. -/
theorem bfw_percolates_zero_of_not_summable_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I : Ω → ℤ → ℕ∞} (hI_meas : ∀ z : ℤ, Measurable (fun ω ↦ I ω z))
    (hI_indep : iIndepFun (fun z : ℤ ↦ fun ω ↦ I ω z) P)
    (hI_ident : ∀ z : ℤ, IdentDistrib (fun ω ↦ I ω z) (fun ω ↦ I ω 0) P P)
    (h0_pos : 0 < P.real {ω | I ω 0 = 0}) (_h0_lt : P.real {ω | I ω 0 = 0} < 1)
    (hnsum : ¬ Summable
      (fun n : ℕ ↦ ∏ i ∈ Finset.range (n + 1), (P.real {ω | I ω 0 ≤ (i : ℕ∞)}) ^ 2)) :
    P {ω | BfwPercolates (I ω)} = 0 := by
  have : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  let J : Ω → ℕ → ℕ∞ := fun ω u ↦ coupledMirrorRadius (I ω) (u : ℤ)
  let q : ℕ → ℝ := fun i ↦ (P.real {ω | I ω 0 ≤ (i : ℕ∞)}) ^ 2
  have hJ_pos : ∀ u : ℕ, 1 ≤ u → ∀ i : ℕ, P.real {ω | J ω u ≤ (i : ℕ∞)} = q i := fun u hu i ↦ by
    have hm := (hI_indep.indepFun (by omega : (u : ℤ) ≠ -(u : ℤ))).measure_inter_preimage_eq_mul
      (s := Set.Iic (i : ℕ∞)) (t := Set.Iic (i : ℕ∞))
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    have hid1 :=
      (hI_ident (u : ℤ)).measure_mem_eq (MeasurableSet.of_discrete (s := Set.Iic (i : ℕ∞)))
    have hid2 :=
      (hI_ident (-(u : ℤ))).measure_mem_eq (MeasurableSet.of_discrete (s := Set.Iic (i : ℕ∞)))
    have hset : {ω | J ω u ≤ (i : ℕ∞)} =
        {ω | I ω (u : ℤ) ≤ (i : ℕ∞)} ∩ {ω | I ω (-(u : ℤ)) ≤ (i : ℕ∞)} := by
      ext ω; simp [J, coupledMirrorRadius_apply, Int.natAbs_natCast]
    rw [hset]; simp only [Measure.real, Set.preimage, Set.mem_Iic] at hm hid1 hid2 ⊢
    dsimp [q]; rw [hm, hid1, hid2, ENNReal.toReal_mul, sq]; rfl
  have hq_ge : ∀ u i : ℕ, q i ≤ P.real {ω | J ω u ≤ (i : ℕ∞)} := fun u i ↦ by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rw [show {ω | J ω 0 ≤ (i : ℕ∞)} = {ω | I ω 0 ≤ (i : ℕ∞)} by
        ext ω; simp [J, coupledMirrorRadius_apply]]
      have hle1 : P.real {ω | I ω 0 ≤ (i : ℕ∞)} ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have hnn : 0 ≤ P.real {ω | I ω 0 ≤ (i : ℕ∞)} := ENNReal.toReal_nonneg; dsimp [q]; nlinarith
    · exact (hJ_pos u hu i).ge
  have hJ_meas : ∀ u : ℕ, Measurable (fun ω ↦ J ω u) := fun u ↦ by
    have hfun : (fun ω ↦ J ω u) = fun ω ↦ max (I ω (u : ℤ)) (I ω (-(u : ℤ))) := by
      funext ω; simp [J, coupledMirrorRadius_apply]
    rw [hfun]
    exact (measurable_of_countable (fun p : ℕ∞ × ℕ∞ ↦ max p.1 p.2)).comp
      ((hI_meas _).prodMk (hI_meas _))
  have hJ_indep : iIndepFun (fun u : ℕ ↦ fun ω ↦ J ω u) P := by
    have hraw := iIndepFun_slices (β := ℕ∞) hI_meas hI_indep
      (S := fun u : ℕ ↦ ({(u : ℤ), -(u : ℤ)} : Finset ℤ))
      (f := fun u : ℕ ↦ fun g ↦ max (g ⟨(u : ℤ), by simp⟩) (g ⟨-(u : ℤ), by simp⟩))
      (fun u v huv ↦ Finset.disjoint_left.mpr fun z hzu hzv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzu hzv; omega)
      (fun _ ↦ measurable_of_countable _)
    have hfun : (fun u : ℕ ↦ fun ω ↦ max (I ω (u : ℤ)) (I ω (-(u : ℤ))) : ℕ → Ω → ℕ∞) =
        fun u : ℕ ↦ fun ω ↦ J ω u := by
      funext u ω; simp [J, coupledMirrorRadius_apply]
    rwa [hfun] at hraw
  have hfw_zero : P {ω | FwPercolates (fun z ↦ if 0 ≤ z then J ω z.toNat else 0)} = 0 :=
    (fw_renewal_bounds P (q := q) hJ_meas hJ_indep
      (fun _ ↦ sq_nonneg _) (sq_pos_of_pos (by simpa [nonpos_iff_eq_zero] using h0_pos))
      hq_ge hJ_pos).1 hnsum
  refine le_antisymm ((measure_mono fun ω hbfw ↦ ?_).trans hfw_zero.le) bot_le
  have hstar : FwPercolates (coupledMirrorRadius (I ω)) :=
    (bfwStarPercolates_iff_fwPercolates _).mp (bfwPercolates_imp_bfwStarPercolates (I ω) hbfw)
  by_contra hnot
  exact (not_fwPercolates_iff (coupledMirrorRadius (I ω))).mpr
    ((not_fwPercolates_nonnegExt_iff (J ω)).mp hnot) hstar

end Papers.arxiv_2503_09766
