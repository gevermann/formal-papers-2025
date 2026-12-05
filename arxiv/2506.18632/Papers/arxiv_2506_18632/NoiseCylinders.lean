module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.Defs
public import Papers.arxiv_2506_18632.WeakConvergence

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Open Cylinder Events, Partition Integration, and Geometric Tail Helpers

Reusable `NoiseLayer` cylinder events (`firstOpenSet`, `noOpenSet`, `cylOfList`,
`avoidOpenPrefixFrom`), partition integration bounds, geometric series identities, and
product-measurability helpers shared between the `n = 2` and `n = 3` right-padded Markov
boundary analyses of Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`). Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section CylinderTools

/-- Cylinder event where `a + 1 + k` is the first site strictly to the right of `a` with
noise `.openSite`. -/
def firstOpenSet (a : ℤ) (k : ℕ) : Set NoiseLayer :=
  {u | (∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) ∧ u (a + 1 + (k : ℤ)) = .openSite}

theorem firstOpenSet_def (a : ℤ) (k : ℕ) :
    firstOpenSet a k =
      {u | (∀ m < k, u (a + 1 + (m : ℤ)) ≠ .openSite) ∧ u (a + 1 + (k : ℤ)) = .openSite} := by
  exact rfl

/-- Null event where no site strictly to the right of `a` has noise `.openSite`. -/
def noOpenSet (a : ℤ) : Set NoiseLayer :=
  {u | ∀ k : ℕ, u (a + 1 + (k : ℤ)) ≠ .openSite}

theorem noOpenSet_def (a : ℤ) :
    noOpenSet a = {u | ∀ k : ℕ, u (a + 1 + (k : ℤ)) ≠ .openSite} := by
  exact rfl

theorem measurableSet_coord_eq (i : ℤ) (x : LocalNoise) :
    MeasurableSet {u : NoiseLayer | u i = x} :=
  (measurableSet_singleton x).preimage (measurable_pi_apply i)

theorem measurableSet_coord_ne (i : ℤ) (x : LocalNoise) :
    MeasurableSet {u : NoiseLayer | u i ≠ x} :=
  (measurableSet_coord_eq i x).compl

theorem measurableSet_firstOpenSet (a : ℤ) (k : ℕ) : MeasurableSet (firstOpenSet a k) := by
  have heq : firstOpenSet a k =
      (⋂ m ∈ Finset.range k, {u : NoiseLayer | u (a + 1 + (m : ℤ)) ≠ .openSite}) ∩
        {u : NoiseLayer | u (a + 1 + (k : ℤ)) = .openSite} := by
    ext u; simp [firstOpenSet_def, Finset.mem_range]
  rw [heq]
  exact (Finset.measurableSet_biInter (Finset.range k) fun m _ ↦
    measurableSet_coord_ne _ .openSite).inter (measurableSet_coord_eq _ .openSite)

theorem measurableSet_noOpenSet (a : ℤ) : MeasurableSet (noOpenSet a) := by
  have heq : noOpenSet a = ⋂ k : ℕ, {u : NoiseLayer | u (a + 1 + (k : ℤ)) ≠ .openSite} := by
    ext u; simp [noOpenSet_def]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ measurableSet_coord_ne _ .openSite

theorem pairwise_disjoint_firstOpenSet (a : ℤ) :
    Pairwise (Function.onFun Disjoint (firstOpenSet a)) := by
  intro j k hjk
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro u ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hk1 j hlt hj2
  · exact hj1 k hgt hk2

theorem iUnion_firstOpenSet_eq_compl_noOpenSet (a : ℤ) :
    (⋃ k : ℕ, firstOpenSet a k) = (noOpenSet a)ᶜ := by
  ext u
  simp only [Set.mem_iUnion, firstOpenSet_def, Set.mem_ofPred_eq, Set.mem_compl_iff, noOpenSet_def,
    not_forall, not_not]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hex : ∃ m : ℕ, u (a + 1 + (m : ℤ)) = .openSite := ⟨k, hk⟩
  exact ⟨Nat.find hex, fun m hm ↦ Nat.find_min hex hm, Nat.find_spec hex⟩

theorem pmf_toMeasure_real_singleton {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (x : LocalNoise) :
    (noisePMF ε₀ ε₁ h).toMeasure.real {x} =
      match x with | .forceZero => ε₀ | .forceOne => ε₁ | .openSite => rParam ε₀ ε₁ := by
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    noisePMF_apply]
  cases x
  · exact ENNReal.toReal_ofReal hε0
  · exact ENNReal.toReal_ofReal hε1
  · exact ENNReal.toReal_ofReal (rParam_nonneg h)

theorem pmf_toMeasure_real_compl_singleton {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (x : LocalNoise) :
    (noisePMF ε₀ ε₁ h).toMeasure.real {y | y ≠ x} =
      1 - (noisePMF ε₀ ε₁ h).toMeasure.real {x} := by
  have hcompl : {y : LocalNoise | y ≠ x} = ({x} : Set LocalNoise)ᶜ := by ext y; simp
  rw [hcompl, measureReal_compl (measurableSet_singleton x), probReal_univ]

theorem noiseLayerMeasure_noOpenSet_eq_zero {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (a : ℤ) :
    noiseLayerMeasure ε₀ ε₁ h (noOpenSet a) = 0 := by
  let q : ℝ := 1 - rParam ε₀ ε₁
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [rParam_le_one h]
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hle : ∀ N : ℕ, (noiseLayerMeasure ε₀ ε₁ h).real (noOpenSet a) ≤ q ^ N := by
    intro N
    let S : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ a + 1 + (k : ℤ))
    have hsub : noOpenSet a ⊆ (S : Set ℤ).pi (fun _ ↦ {y : LocalNoise | y ≠ .openSite}) := by
      intro u hu i hi
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hi) with ⟨k, _, rfl⟩
      exact hu k
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injective _ (fun j k hjk ↦ by omega), Finset.card_range]
    calc (noiseLayerMeasure ε₀ ε₁ h).real (noOpenSet a)
        ≤ (noiseLayerMeasure ε₀ ε₁ h).real
            ((S : Set ℤ).pi (fun _ ↦ {y : LocalNoise | y ≠ .openSite})) :=
          measureReal_mono hsub
      _ = ∏ _i ∈ S, (noisePMF ε₀ ε₁ h).toMeasure.real {y : LocalNoise | y ≠ .openSite} := by
          rw [Measure.real_def, noiseLayerMeasure_def,
            Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
          rfl
      _ = q ^ N := by
          rw [pmf_toMeasure_real_compl_singleton h .openSite,
            pmf_toMeasure_real_singleton h .openSite]
          simp [q, hcard]
  have hzero_real : (noiseLayerMeasure ε₀ ε₁ h).real (noOpenSet a) = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) hle)
      measureReal_nonneg
  rw [Measure.real_def] at hzero_real
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right (measure_ne_top _ _)

theorem noiseLayerMeasure_firstOpenSet_real {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (a : ℤ) (k : ℕ) :
    (noiseLayerMeasure ε₀ ε₁ h).real (firstOpenSet a k) =
      (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
  let S : Finset ℤ := (Finset.range (k + 1)).image (fun m : ℕ ↦ a + 1 + (m : ℤ))
  let B : ℤ → Set LocalNoise := fun i ↦
    if i = a + 1 + (k : ℤ) then {.openSite} else {y | y ≠ .openSite}
  have heq : firstOpenSet a k = (S : Set ℤ).pi B := by
    ext u
    simp only [firstOpenSet_def, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, B, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨hprev, hk⟩ m hm
      split_ifs with hmk
      · have : m = k := by omega
        subst this; exact hk
      · exact hprev m (by omega)
    · intro hpi
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · have h1 := hpi m (by omega); rw [ite_eq_right (by omega)] at h1; exact h1
      · have h1 := hpi k (by omega); rw [ite_eq_left rfl] at h1; exact h1
  let S₀ : Finset ℤ := (Finset.range k).image (fun m : ℕ ↦ a + 1 + (m : ℤ))
  have hS_eq : S = insert (a + 1 + (k : ℤ)) S₀ := by
    ext i
    simp only [S, S₀, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩
      by_cases hmk : m = k
      · left; subst hmk; rfl
      · right; exact ⟨m, by omega, rfl⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨m, by omega, rfl⟩
  have hnotmem : a + 1 + (k : ℤ) ∉ S₀ := by
    simp only [S₀, Finset.mem_image, Finset.mem_range]; rintro ⟨m, hm, hmk⟩; omega
  have hcard : S₀.card = k := by
    rw [Finset.card_image_of_injective _ (fun j m hjm ↦ by omega), Finset.card_range]
  rw [heq, Measure.real_def, noiseLayerMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod, hS_eq,
    Finset.prod_insert hnotmem]
  have hhead : ((noisePMF ε₀ ε₁ h).toMeasure (B (a + 1 + (k : ℤ)))).toReal = rParam ε₀ ε₁ := by
    change (noisePMF ε₀ ε₁ h).toMeasure.real (B (a + 1 + (k : ℤ))) = rParam ε₀ ε₁
    simp only [B, ↓reduceIte, pmf_toMeasure_real_singleton]
  have htail : ∏ i ∈ S₀, ((noisePMF ε₀ ε₁ h).toMeasure (B i)).toReal =
      (1 - rParam ε₀ ε₁) ^ k := by
    have hterm : ∀ i ∈ S₀,
        ((noisePMF ε₀ ε₁ h).toMeasure (B i)).toReal = 1 - rParam ε₀ ε₁ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm
      change (noisePMF ε₀ ε₁ h).toMeasure.real (B (a + 1 + (m : ℤ))) = 1 - rParam ε₀ ε₁
      simp only [B, show a + 1 + (m : ℤ) ≠ a + 1 + (k : ℤ) by omega, ↓reduceIte,
        pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
  rw [hhead, htail, mul_comm]

/-- Finite list-specified coordinate cylinder on `NoiseLayer`. -/
def cylOfList : List (ℤ × Set LocalNoise) → Set NoiseLayer
  | [] => Set.univ
  | (i, s) :: cs => {u | u i ∈ s} ∩ cylOfList cs

@[simp] theorem cylOfList_nil : cylOfList [] = Set.univ := by exact rfl

@[simp] theorem cylOfList_cons (i : ℤ) (s : Set LocalNoise) (cs : List (ℤ × Set LocalNoise)) :
    cylOfList ((i, s) :: cs) = {u | u i ∈ s} ∩ cylOfList cs := by exact rfl

theorem measurableSet_cylOfList : ∀ cs : List (ℤ × Set LocalNoise),
    MeasurableSet (cylOfList cs)
  | [] => MeasurableSet.univ
  | (i, _s) :: cs => ((measurable_pi_apply i) MeasurableSet.of_discrete).inter
      (measurableSet_cylOfList cs)

theorem mem_cylOfList_iff (u : NoiseLayer) :
    ∀ cs : List (ℤ × Set LocalNoise), u ∈ cylOfList cs ↔ ∀ p ∈ cs, u p.1 ∈ p.2
  | [] => by simp [cylOfList]
  | (i, s) :: cs => by
      simp only [cylOfList, Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons,
        forall_eq_or_imp]
      exact and_congr_right fun _ ↦ mem_cylOfList_iff u cs

theorem noiseLayerMeasure_cylOfList_real {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (cs : List (ℤ × Set LocalNoise)) (hnodup : (cs.map Prod.fst).Nodup) :
    (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList cs) =
      (cs.map fun p ↦ (noisePMF ε₀ ε₁ h).toMeasure.real p.2).prod := by
  let S : Finset ℤ := (cs.map Prod.fst).toFinset
  let B : ℤ → Set LocalNoise := fun i ↦
    match cs.find? (fun p ↦ decide (p.1 = i)) with
    | some p => p.2
    | none => Set.univ
  have hfind : ∀ p ∈ cs, cs.find? (fun q ↦ decide (q.1 = p.1)) = some p := by
    intro p hp
    induction cs with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have hne : decide (q.1 = p.1) = false :=
          decide_eq_false_iff_not.mpr fun heq ↦ hnodup.1 ⟨p, hp', heq.symm⟩
        rw [hne]; exact ih hnodup.2 hp'
  have heq : cylOfList cs = (S : Set ℤ).pi B := by
    ext u
    rw [mem_cylOfList_iff]
    simp only [Set.mem_pi, Finset.mem_coe, S, List.mem_toFinset, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun hcs p hp ↦ ?_, fun hpi p hp ↦ ?_⟩
    · have := hcs p hp; simpa only [B, hfind p hp] using this
    · have := hpi p hp; simpa only [B, hfind p hp] using this
  rw [heq, Measure.real_def, noiseLayerMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  have hmap : cs.map (fun p ↦ (noisePMF ε₀ ε₁ h).toMeasure.real p.2) =
      (cs.map Prod.fst).map (fun i ↦ ((noisePMF ε₀ ε₁ h).toMeasure (B i)).toReal) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    change (noisePMF ε₀ ε₁ h).toMeasure.real p.2 = (noisePMF ε₀ ε₁ h).toMeasure.real (B p.1)
    simp only [B, hfind p hp]
  rw [hmap, List.prod_toFinset _ hnodup]

/-- Prefix of `m` sites `s, s + 1, ..., s + m - 1` avoiding `.openSite`. -/
def avoidOpenPrefixFrom (s : ℤ) : ℕ → List (ℤ × Set LocalNoise)
  | 0 => []
  | m + 1 => (s + (m : ℤ), {y : LocalNoise | y ≠ .openSite}) :: avoidOpenPrefixFrom s m

theorem avoidOpenPrefixFrom_zero (s : ℤ) : avoidOpenPrefixFrom s 0 = [] := by exact rfl

theorem avoidOpenPrefixFrom_succ (s : ℤ) (m : ℕ) :
    avoidOpenPrefixFrom s (m + 1) =
      (s + (m : ℤ), {y : LocalNoise | y ≠ .openSite}) :: avoidOpenPrefixFrom s m := by
  exact rfl

theorem mem_avoidOpenPrefixFrom_bounds (s : ℤ) : ∀ (m : ℕ) (p : ℤ × Set LocalNoise),
    p ∈ avoidOpenPrefixFrom s m → s ≤ p.1 ∧ p.1 < s + (m : ℤ)
  | 0, _, hp => by cases hp
  | m + 1, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only; omega
      · have := mem_avoidOpenPrefixFrom_bounds s m p hp'; omega

theorem nodup_avoidOpenPrefixFrom_fst (s : ℤ) :
    ∀ m : ℕ, ((avoidOpenPrefixFrom s m).map Prod.fst).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
      simp only [avoidOpenPrefixFrom, List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, nodup_avoidOpenPrefixFrom_fst s m⟩
      rintro ⟨p, hp, heq⟩
      have := mem_avoidOpenPrefixFrom_bounds s m p hp; omega

theorem mem_cylOfList_avoidOpenPrefixFrom_iff (s : ℤ) (u : NoiseLayer) :
    ∀ m : ℕ, u ∈ cylOfList (avoidOpenPrefixFrom s m) ↔ ∀ j < m, u (s + (j : ℤ)) ≠ .openSite
  | 0 => by simp [avoidOpenPrefixFrom]
  | m + 1 => by
      simp only [avoidOpenPrefixFrom, cylOfList, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [mem_cylOfList_avoidOpenPrefixFrom_iff s u m]
      refine ⟨?_, fun hall ↦ ⟨hall m (by omega), fun j hj ↦ hall j (by omega)⟩⟩
      rintro ⟨hm, hprev⟩ j hj
      by_cases hjm : j = m
      · subst hjm; exact hm
      · exact hprev j (by omega)

theorem prod_avoidOpenPrefixFrom_real {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (s : ℤ) :
    ∀ m : ℕ,
      ((avoidOpenPrefixFrom s m).map fun p ↦ (noisePMF ε₀ ε₁ h).toMeasure.real p.2).prod =
        (1 - rParam ε₀ ε₁) ^ m
  | 0 => by simp [avoidOpenPrefixFrom]
  | m + 1 => by
      simp only [avoidOpenPrefixFrom, List.map_cons, List.prod_cons,
        prod_avoidOpenPrefixFrom_real h s m,
        pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton, pow_succ']

theorem setIntegral_of_partition {μ : Measure NoiseLayer} {g : NoiseLayer → ℝ}
    {S : Set NoiseLayer} (hg : IntegrableOn g S μ) :
    ∀ pieces : List (Set NoiseLayer),
      (∀ C ∈ pieces, MeasurableSet C) →
      pieces.Pairwise Disjoint →
      (⋃ C ∈ pieces, C) = S →
      ∫ u in S, g u ∂μ = (pieces.map fun C ↦ ∫ u in C, g u ∂μ).sum
  | [], _, _, hcov => by
      have hS : S = ∅ := by simpa using hcov.symm
      subst hS; simp
  | C :: cs, hm, hdisj, hcov => by
      have hcs_meas : ∀ D ∈ cs, MeasurableSet D := fun D hD ↦ hm D (List.mem_cons_of_mem _ hD)
      rw [List.pairwise_cons] at hdisj
      have hU_eq : (⋃ D ∈ cs, D) = ⋃ D ∈ cs.toFinset, D := by ext u; simp
      have hU_meas : MeasurableSet (⋃ D ∈ cs, D) := by
        rw [hU_eq]
        exact Finset.measurableSet_biUnion cs.toFinset fun D hD ↦
          hcs_meas D (List.mem_toFinset.mp hD)
      have hCU_disj : Disjoint C (⋃ D ∈ cs, D) := by
        rw [Set.disjoint_iUnion_right]; intro D
        rw [Set.disjoint_iUnion_right]; intro hD
        exact hdisj.1 D hD
      have hS_eq : S = C ∪ ⋃ D ∈ cs, D := by rw [← hcov]; ext u; simp
      rw [hS_eq] at hg
      have hC_int : IntegrableOn g C μ := hg.mono_set Set.subset_union_left
      have hU_int : IntegrableOn g (⋃ D ∈ cs, D) μ := hg.mono_set Set.subset_union_right
      have hsub : ∫ u in C ∪ ⋃ D ∈ cs, D, g u ∂μ =
          (∫ u in C, g u ∂μ) + ∫ u in ⋃ D ∈ cs, D, g u ∂μ :=
        setIntegral_union hCU_disj hU_meas hC_int hU_int
      rw [hS_eq, hsub, List.map_cons, List.sum_cons,
        setIntegral_of_partition hU_int cs hcs_meas hdisj.2 rfl]

theorem sum_le_setIntegral_of_partition {μ : Measure NoiseLayer} [IsFiniteMeasure μ]
    {g : NoiseLayer → ℝ} {S : Set NoiseLayer} (hg : IntegrableOn g S μ)
    (pieces : List (Set NoiseLayer × ℝ))
    (hm : ∀ p ∈ pieces, MeasurableSet p.1)
    (hdisj : (pieces.map Prod.fst).Pairwise Disjoint)
    (hcov : (⋃ p ∈ pieces, p.1) = S)
    (hlb : ∀ p ∈ pieces, ∀ u ∈ p.1, p.2 ≤ g u) :
    (pieces.map fun p ↦ p.2 * μ.real p.1).sum ≤ ∫ u in S, g u ∂μ := by
  have hcov' : (⋃ C ∈ pieces.map Prod.fst, C) = S := by rw [← hcov]; ext u; simp
  rw [setIntegral_of_partition hg (pieces.map Prod.fst)
    (by intro C hC; rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩; exact hm p hp) hdisj hcov',
    List.map_map]
  refine List.Forall₂.sum_le_sum ?_
  rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff]
  refine List.forall₂_same.mpr fun p hp ↦ ?_
  have hS_sub : p.1 ⊆ S := by
    rw [← hcov]; intro u hu; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
  calc p.2 * μ.real p.1 = ∫ _u in p.1, p.2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ u in p.1, g u ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ p.1))
          (hg.mono_set hS_sub) (hm p hp) (hlb p hp)

theorem eq_setIntegral_of_partition {μ : Measure NoiseLayer} [IsFiniteMeasure μ]
    {g : NoiseLayer → ℝ} {S : Set NoiseLayer} (hg : IntegrableOn g S μ)
    (pieces : List (Set NoiseLayer × ℝ))
    (hm : ∀ p ∈ pieces, MeasurableSet p.1)
    (hdisj : (pieces.map Prod.fst).Pairwise Disjoint)
    (hcov : (⋃ p ∈ pieces, p.1) = S)
    (heq : ∀ p ∈ pieces, ∀ u ∈ p.1, g u = p.2) :
    ∫ u in S, g u ∂μ = (pieces.map fun p ↦ p.2 * μ.real p.1).sum := by
  refine le_antisymm ?_
    (sum_le_setIntegral_of_partition hg pieces hm hdisj hcov
      fun p hp u hu ↦ by linarith [heq p hp u hu])
  have hneg :
      ((pieces.map fun p ↦ (p.1, -p.2)).map fun p ↦ p.2 * μ.real p.1).sum ≤
        ∫ u in S, (-g u) ∂μ := by
    change _ ≤ ∫ u in S, (-g) u ∂μ
    refine sum_le_setIntegral_of_partition hg.neg (pieces.map fun p ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hm p hp
    · rw [List.map_map]
      have hfst : (Prod.fst ∘ fun p : Set NoiseLayer × ℝ ↦ (p.1, -p.2)) = Prod.fst := rfl
      rw [hfst]
      exact hdisj
    · rw [← hcov]; ext u; simp
    · intro q hq u hu
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      simp only [Pi.neg_apply, heq p hp u hu, le_rfl]
  rw [integral_neg, List.map_map] at hneg
  have hsum : (pieces.map ((fun p : Set NoiseLayer × ℝ ↦ p.2 * μ.real p.1) ∘
      fun p ↦ (p.1, -p.2))).sum = -(pieces.map fun p ↦ p.2 * μ.real p.1).sum := by
    have haux : ∀ L : List (Set NoiseLayer × ℝ),
        (L.map ((fun p : Set NoiseLayer × ℝ ↦ p.2 * μ.real p.1) ∘
          fun p ↦ (p.1, -p.2))).sum = -(L.map fun p ↦ p.2 * μ.real p.1).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]; ring
    exact haux pieces
  linarith

theorem tsum_geom_mul_r {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (hr : 0 < rParam ε₀ ε₁) :
    ∑' m : ℕ, (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ = 1 := by
  have hq0 : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
  have hq1 : 1 - rParam ε₀ ε₁ < 1 := by linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have : 1 - (1 - rParam ε₀ ε₁) = rParam ε₀ ε₁ := by ring
  rw [this, inv_mul_cancel₀ hr.ne']

theorem tsum_nat_mul_geom_mul_r {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) :
    ∑' m : ℕ, (m : ℝ) * (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ =
      (1 - rParam ε₀ ε₁) / rParam ε₀ ε₁ := by
  have hq0 : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
  have hq1 : 1 - rParam ε₀ ε₁ < 1 := by linarith
  have hnorm : ‖1 - rParam ε₀ ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  rw [tsum_mul_right, (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq]
  have : 1 - (1 - rParam ε₀ ε₁) = rParam ε₀ ε₁ := by ring
  rw [this, sq]
  field_simp [hr.ne']

theorem summable_quad_geom_mul_r {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {K : ℝ} (hK : 0 < K) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
  let q : ℝ := 1 - rParam ε₀ ε₁
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [rParam_le_one h]
  have hq1 : q < 1 := by dsimp [q]; linarith
  by_cases hqz : q = 0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [q, hqz, hk]
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    refine summable_of_ratio_test_tendsto_lt_one (l := q) hq1
      (Filter.Eventually.of_forall fun k ↦ by positivity) ?_
    have hrat : ∀ k : ℕ,
        ‖(((k + 1 : ℕ) : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ (k + 1) * rParam ε₀ ε₁‖ /
          ‖((k : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁‖ =
        (((k : ℝ) + (K + 1)) / ((k : ℝ) + K)) ^ 2 * q := by
      intro k
      have h1 : 0 < (((k + 1 : ℕ) : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ (k + 1) *
          rParam ε₀ ε₁ := by positivity
      have h2 : 0 < ((k : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by positivity
      rw [Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h2.le, Nat.cast_add, Nat.cast_one,
        pow_succ]
      have hk_ne : (k : ℝ) + K ≠ 0 := by positivity
      have hq_ne : 1 - rParam ε₀ ε₁ ≠ 0 := hqpos.ne'
      dsimp only [q]
      field_simp [hk_ne, hq_ne, hr.ne']
      ring
    simp_rw [hrat]
    have hlim1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (K + 1)) / ((k : ℝ) + K)) atTop (𝓝 1) := by
      have heq : ∀ k : ℕ, ((k : ℝ) + (K + 1)) / ((k : ℝ) + K) =
          1 + 1 / ((k : ℝ) + K) := fun k ↦ by
        have hk_ne : (k : ℝ) + K ≠ 0 := by positivity
        field_simp [hk_ne]; ring
      simp_rw [heq]
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + K)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hinv
    simpa using (hlim1.pow 2).mul_const q

theorem summable_firstOpen_of_bound {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (a₀ : ℤ) {g : NoiseLayer → ℝ}
    (hg : Integrable g (noiseLayerMeasure ε₀ ε₁ h))
    (K C : ℝ) (hK : 0 < K) (_hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet a₀ k, |g u| ≤ ((k : ℝ) + K) ^ 2 + C) :
    Summable (fun k : ℕ ↦ ∫ u in firstOpenSet a₀ k, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  let bound : ℕ → ℝ := fun k ↦
    (((k : ℝ) + K) ^ 2 + C) * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁
  have hbound_sum : Summable bound := by
    have hrew : bound = fun k : ℕ ↦
        ((k : ℝ) + K) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ +
          C * ((1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := funext fun k ↦ by dsimp [bound]; ring
    rw [hrew]
    have hq0 : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
    have hq1 : 1 - rParam ε₀ ε₁ < 1 := by linarith
    exact (summable_quad_geom_mul_r h hr hK).add
      (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_left _)
  refine Summable.of_norm_bounded hbound_sum fun k ↦ ?_
  have hconst : IntegrableOn (fun _ : NoiseLayer ↦ ((k : ℝ) + K) ^ 2 + C)
      (firstOpenSet a₀ k) P := integrableOn_const (hs := measure_ne_top P _)
  calc ‖∫ u in firstOpenSet a₀ k, g u ∂P‖
      ≤ ∫ u in firstOpenSet a₀ k, ‖g u‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _u in firstOpenSet a₀ k, (((k : ℝ) + K) ^ 2 + C) ∂P :=
        setIntegral_mono_on hg.norm.integrableOn hconst (measurableSet_firstOpenSet a₀ k)
          (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hbound k u hu)
    _ = bound k := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, noiseLayerMeasure_firstOpenSet_real h a₀ k]
        dsimp [bound]; ring

theorem measurable_of_countable_fst {D : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] {f : D × NoiseLayer → ℝ}
    (hf : ∀ d : D, Measurable (fun u : NoiseLayer ↦ f (d, u))) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ d : D, ({d} : Set D) ×ˢ ((fun u ↦ f (d, u)) ⁻¹' s) := by
    ext ⟨d, u⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod (hf d hs)

end CylinderTools

end Papers.arxiv_2506_18632
