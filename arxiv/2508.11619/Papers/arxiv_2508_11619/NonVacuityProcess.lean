module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.NonVacuityHelpers

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Stationary Product Process, S-Vine Realization, and Error Moment Helpers (`arxiv-2508.11619`)

This module supplies infinite-product independence lemmas, stationarity and exponential
`β`-mixing for two-sided i.i.d. product processes, a generic independent Markovian S-vine model
constructor, and shared Rademacher (`boolRad`) idiosyncratic-error moment bounds for `NonVacuityK1`
and `NonVacuityK2`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Infinite-Product Independence, Stationarity, and Markovian S-Vine Helpers -/

lemma infinitePi_prod_map_zip {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)] :
    (Measure.infinitePi (fun i ↦ (μ₁ i).prod (μ₂ i))).map
        (fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂) := by
  classical
  let P : Measure (Π i, α i × β i) := Measure.infinitePi (fun i ↦ (μ₁ i).prod (μ₂ i))
  let π₁ : (Π i, α i × β i) → (Π i, α i) := fun f i ↦ (f i).1
  let π₂ : (Π i, α i × β i) → (Π i, β i) := fun f i ↦ (f i).2
  have hπ₁_meas : Measurable π₁ := by fun_prop
  have hπ₂_meas : Measurable π₂ := by fun_prop
  have hmap₁ : P.map π₁ = Measure.infinitePi μ₁ := by
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_fst)]; simp
  have hmap₂ : P.map π₂ = Measure.infinitePi μ₂ := by
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_snd)]; simp
  have hind : IndepFun π₁ π₂ P := by
    let p₁ : Set (Set (Π i, α i × β i)) :=
      {s | ∃ t ∈ squareCylinders (fun i ↦ {u : Set (α i) | MeasurableSet u}), π₁ ⁻¹' t = s}
    let p₂ : Set (Set (Π i, α i × β i)) :=
      {s | ∃ t ∈ squareCylinders (fun i ↦ {u : Set (β i) | MeasurableSet u}), π₂ ⁻¹' t = s}
    have hp₁ : IsPiSystem p₁ :=
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (by simp)).comap _
    have hp₂ : IsPiSystem p₂ :=
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (by simp)).comap _
    have hg₁ : MeasurableSpace.pi.comap π₁ = MeasurableSpace.generateFrom p₁ := by
      rw [generateFrom_squareCylinders.symm, MeasurableSpace.comap_generateFrom]; rfl
    have hg₂ : MeasurableSpace.pi.comap π₂ = MeasurableSpace.generateFrom p₂ := by
      rw [generateFrom_squareCylinders.symm, MeasurableSpace.comap_generateFrom]; rfl
    refine IndepSets.indep hπ₁_meas.comap_le hπ₂_meas.comap_le hp₁ hp₂ hg₁ hg₂ ?_
    rintro _ _ ⟨_, ⟨I, A, hA, rfl⟩, rfl⟩ ⟨_, ⟨J, B, hB, rfl⟩, rfl⟩
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    dsimp only [Kernel.const_apply]
    have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ hA i (Set.mem_univ i)
    have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
    let A' : ∀ i, Set (α i) := fun i ↦ if i ∈ I then A i else Set.univ
    let B' : ∀ i, Set (β i) := fun i ↦ if i ∈ J then B i else Set.univ
    have hA' : ∀ i, MeasurableSet (A' i) := fun i ↦ by by_cases hi : i ∈ I <;> simp [A', hi, hAm]
    have hB' : ∀ i, MeasurableSet (B' i) := fun i ↦ by by_cases hi : i ∈ J <;> simp [B', hi, hBm]
    have hinter : π₁ ⁻¹' ((I : Set ι).pi A) ∩ π₂ ⁻¹' ((J : Set ι).pi B) =
        ((I ∪ J : Finset ι) : Set ι).pi (fun i ↦ A' i ×ˢ B' i) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        Finset.mem_union, Set.mem_prod, A', B', π₁, π₂]
      exact ⟨fun ⟨h1, h2⟩ i _ ↦
          ⟨if hi : i ∈ I then by simpa [hi] using h1 i hi else by simp [hi],
           if hj : i ∈ J then by simpa [hj] using h2 i hj else by simp [hj]⟩,
        fun h ↦ ⟨fun i hi ↦ by simpa [hi] using (h i (Or.inl hi)).1,
          fun i hi ↦ by simpa [hi] using (h i (Or.inr hi)).2⟩⟩
    have hpre₁ : π₁ ⁻¹' ((I : Set ι).pi A) =
        ((I : Set ι).pi (fun i ↦ A i ×ˢ (Set.univ : Set (β i)))) := by ext f; simp [π₁]
    have hpre₂ : π₂ ⁻¹' ((J : Set ι).pi B) =
        ((J : Set ι).pi (fun i ↦ (Set.univ : Set (α i)) ×ˢ B i)) := by ext f; simp [π₂]
    rw [hinter, hpre₁, hpre₂,
      Measure.infinitePi_pi _ (fun i _ ↦ (hA' i).prod (hB' i)),
      Measure.infinitePi_pi _ (fun i _ ↦ (hAm i).prod .univ),
      Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.univ.prod (hBm i))]
    simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]
    have hp1 : (∏ i ∈ I ∪ J, μ₁ i (A' i)) = ∏ i ∈ I, μ₁ i (A i) := by
      rw [← Finset.prod_subset Finset.subset_union_left (fun i _ hi ↦ by simp [A', hi])]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [A', hi]
    have hp2 : (∏ i ∈ I ∪ J, μ₂ i (B' i)) = ∏ i ∈ J, μ₂ i (B i) := by
      rw [← Finset.prod_subset Finset.subset_union_right (fun i _ hi ↦ by simp [B', hi])]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [B', hi]
    rw [hp1, hp2]; simp
  rw [hind.map_prod_eq_prod_map_map hπ₁_meas.aemeasurable hπ₂_meas.aemeasurable, hmap₁, hmap₂]

lemma iIndepFun_prod_infinitePi_eval {ι α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    iIndepFun (fun (i : ι) (p : (ι → α) × (ι → α)) ↦ (p.1 i, p.2 i))
      ((Measure.infinitePi (fun _ : ι ↦ ν)).prod (Measure.infinitePi (fun _ : ι ↦ ν))) := by
  let P : Measure (ι → α × α) := Measure.infinitePi (fun _ : ι ↦ ν.prod ν)
  let Q := (Measure.infinitePi (fun _ : ι ↦ ν)).prod (Measure.infinitePi (fun _ : ι ↦ ν))
  have hto : Measurable (fun f : ι → α × α ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) := by fun_prop
  have hinv : Measurable (fun (p : (ι → α) × (ι → α)) i ↦ (p.1 i, p.2 i)) := by fun_prop
  have hL : Q.map (fun (p : (ι → α) × (ι → α)) i ↦ (p.1 i, p.2 i)) = P := by
    dsimp only [Q]
    rw [← infinitePi_prod_map_zip (fun _ ↦ ν) (fun _ ↦ ν), Measure.map_map hinv hto]
    have hid : (fun (p : (ι → α) × (ι → α)) i ↦ (p.1 i, p.2 i)) ∘
        (fun f : ι → α × α ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) = id := by ext f i <;> rfl
    rw [hid, Measure.map_id]
  have hR (i : ι) : Q.map (fun p : (ι → α) × (ι → α) ↦ (p.1 i, p.2 i)) = ν.prod ν := by
    have hcomp : (fun p : (ι → α) × (ι → α) ↦ (p.1 i, p.2 i)) =
        Prod.map (fun f : ι → α ↦ f i) (fun f : ι → α ↦ f i) := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
      Measure.infinitePi_map_eval (fun _ : ι ↦ ν) i]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), hL]
  congrm Measure.infinitePi fun i ↦ ?_
  exact (hR i).symm

lemma stationary_and_betaMixing_of_infinitePi {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (φ : α → β) (hφ : Measurable φ) :
    let μ : Measure (ℤ → α) := Measure.infinitePi (fun _ : ℤ ↦ μ₀)
    let Z : ℕ → (ℤ → α) → β := fun n ω ↦ φ (ω ((n : ℤ) + 1))
    IsStationaryProcess Z μ ∧
      ∃ (rho betaConst : ℝ), 0 < rho ∧ rho < 1 ∧ 0 ≤ betaConst ∧
        ∀ l : ℕ, natProcessBetaMixing Z μ l ≤ betaConst * rho ^ l := by
  intro μ Z
  have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦ hφ.comp (measurable_pi_apply _)
  have hind_Z : iIndepFun Z μ :=
    (iIndepFun_infinitePi (P := fun _ : ℤ ↦ μ₀) (fun _ ↦ hφ)).precomp (fun m n h ↦ by omega)
  have hmap_Z (n : ℕ) : μ.map (Z n) = μ₀.map φ := by
    change μ.map (φ ∘ fun ω ↦ ω ((n : ℤ) + 1)) = _
    rw [← Measure.map_map hφ (measurable_pi_apply _), Measure.infinitePi_map_eval]
  have hident_Z (n : ℕ) : IdentDistrib (Z n) (Z 0) μ μ :=
    ⟨(hZ_meas n).aemeasurable, (hZ_meas 0).aemeasurable, by rw [hmap_Z n, hmap_Z 0]⟩
  refine ⟨(isErgodicProcess_of_iIndepFun_identDistrib hind_Z hident_Z).isStationaryProcess,
    1 / 2, 1, by norm_num, by norm_num, by norm_num, fun l ↦ ?_⟩
  rcases l with _ | l
  · simpa using natProcessBetaMixing_le_one Z μ 0
  · rw [natProcessBetaMixing_eq_zero_of_iIndepFun hZ_meas hind_Z (by omega)]; positivity

lemma condDistrib_ae_eq_const_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ) :
    ∀ᵐ y ∂(μ.map Y), condDistrib X Y μ y = μ.map X := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (κ := Kernel.const β (μ.map X)) hY hX <| by
      rw [Measure.compProd_const (μ := μ.map Y) (ν := μ.map X)]
      exact hXY.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  filter_upwards [hcd] with y hy
  rw [hy, Kernel.const_apply]

lemma isMarkovianSVineModel_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K p : ℕ) (F : ℤ → Ω → Fin K → ℝ)
    (hF_meas : ∀ t j, Measurable (fun ω ↦ F t ω j))
    (hF_indep : iIndepFun (fun (v : ℤ × Fin K) ω ↦ F v.1 ω v.2) μ)
    (hF_atomless : ∀ t j, NullSingletonClass (μ.map (fun ω ↦ F t ω j)))
    (S : SVine K p) :
    IsMarkovianSVineModel μ K p F S
      ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩ := by
  let C : VineCopulaFamily (ℤ × Fin K) S.vine :=
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩
  have hC_ti : C.IsTranslationInvariant :=
    (vineCopulaFamily_isTranslationInvariant_def C).mpr fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl
  refine ⟨hC_ti, fun t₀ ↦ ?_, fun t ↦ ?_⟩
  · let X : Ω → (ℤ × Fin K) → ℝ := fun ω v ↦ F (t₀ + v.1) ω v.2
    have hX_meas : ∀ v, Measurable (fun ω ↦ X ω v) := fun v ↦ hF_meas (t₀ + v.1) v.2
    have hX_ind : iIndepFun (fun v ω ↦ X ω v) μ :=
      hF_indep.precomp (f := fun v ω ↦ F v.1 ω v.2)
        (g := fun v : ℤ × Fin K ↦ (t₀ + v.1, v.2)) fun u v h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
    refine ⟨fun v _ ↦ hX_meas v, fun v _ ↦ hF_atomless (t₀ + v.1) v.2, ?_, ?_⟩
    · intro _ _ _ u v _ _ _ huv x y
      rw [(hX_ind.indepFun huv).map_prod_eq_prod_map_map (hX_meas u).aemeasurable
        (hX_meas v).aemeasurable, jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit]
    · intro k _ e _ u v hcond huv; dsimp only
      let D := conditioningSet k.1 e
      let ZD : Ω → (↥D → ℝ) := fun ω d ↦ X ω d.1
      have huD : u ∉ D := by
        have hmem : u ∈ conditionedVerts k.1 e := by rw [hcond]; simp
        rw [conditionedVerts_def, Finset.mem_sdiff] at hmem; exact hmem.2
      have hvD : v ∉ D := by
        have hmem : v ∈ conditionedVerts k.1 e := by rw [hcond]; simp
        rw [conditionedVerts_def, Finset.mem_sdiff] at hmem; exact hmem.2
      have hdisj : Disjoint ({u, v} : Finset (ℤ × Fin K)) D := by
        rw [Finset.disjoint_left]; intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hZD_ind : IndepFun (fun ω ↦ (X ω u, X ω v)) ZD μ := by
        simpa [Function.comp_def, ZD] using
          (hX_ind.indepFun_finset {u, v} D hdisj hX_meas).comp
            ((measurable_pi_apply ⟨u, by simp⟩).prodMk (measurable_pi_apply ⟨v, by simp⟩))
            measurable_id
      have hZD_meas : Measurable ZD := measurable_pi_iff.mpr fun d ↦ hX_meas d.1
      have huv_meas : Measurable (fun ω ↦ (X ω u, X ω v)) := (hX_meas u).prodMk (hX_meas v)
      have hcd := condDistrib_ae_eq_const_of_indepFun huv_meas hZD_meas hZD_ind
      have huv_prod := (hX_ind.indepFun huv).map_prod_eq_prod_map_map
        (hX_meas u).aemeasurable (hX_meas v).aemeasurable
      filter_upwards [hcd] with xD hxD
      rw [hxD, huv_prod, Measure.fst_prod, Measure.snd_prod]
      refine ⟨hF_atomless _ _, hF_atomless _ _, fun x y ↦ ?_⟩
      rw [jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit]
  · dsimp only
    let past : Ω → ({s : ℤ // s < t} → Fin K → ℝ) := fun ω s ↦ F s.1 ω
    let recent : Ω → (Fin p → Fin K → ℝ) := fun ω j ↦ F (t - ((j.1 : ℤ) + 1)) ω
    let π : ({s : ℤ // s < t} → Fin K → ℝ) → (Fin p → Fin K → ℝ) :=
      fun x j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩
    have hFt_meas : Measurable (fun ω ↦ F t ω) := measurable_pi_iff.mpr fun j ↦ hF_meas t j
    have hpast_meas : Measurable past :=
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ hF_meas s.1 j
    have hrec_meas : Measurable recent :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ hF_meas _ k
    have hFt_ind_past : IndepFun (fun ω ↦ F t ω) past μ := by
      have hdisj : Disjoint ({t} ×ˢ (Set.univ : Set (Fin K)))
          ({s : ℤ | s < t} ×ˢ (Set.univ : Set (Fin K))) := by
        rw [Set.disjoint_left]; rintro ⟨s, j⟩ ⟨hs1, _⟩ ⟨hs2, _⟩
        simp only [Set.mem_singleton_iff] at hs1; change s < t at hs2; omega
      have h1 : Measurable (fun (x : ↥({t} ×ˢ (Set.univ : Set (Fin K))) → ℝ) k ↦
          x ⟨(t, k), by simp⟩) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have h2 : Measurable (fun (x : ↥({s : ℤ | s < t} ×ˢ (Set.univ : Set (Fin K))) → ℝ)
          (s : {s : ℤ // s < t}) k ↦ x ⟨(s.1, k), by simp⟩) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      exact (hF_indep.indepFun_set _ _ hdisj fun v ↦ hF_meas v.1 v.2).comp h1 h2
    have hFt_ind_rec : IndepFun (fun ω ↦ F t ω) recent μ := by
      have hdisj : Disjoint ({t} ×ˢ (Set.univ : Set (Fin K)))
          ((Set.range fun j : Fin p ↦ t - ((j.1 : ℤ) + 1)) ×ˢ (Set.univ : Set (Fin K))) := by
        rw [Set.disjoint_left]; rintro ⟨s, k⟩ ⟨hs1, _⟩ ⟨⟨j, hj⟩, _⟩
        simp only [Set.mem_singleton_iff] at hs1; dsimp at hj; omega
      have h1 : Measurable (fun (x : ↥({t} ×ˢ (Set.univ : Set (Fin K))) → ℝ) k ↦
          x ⟨(t, k), by simp⟩) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have h2 : Measurable (fun (x : ↥((Set.range fun j : Fin p ↦ t - ((j.1 : ℤ) + 1)) ×ˢ
          (Set.univ : Set (Fin K))) → ℝ) (j : Fin p) k ↦
            x ⟨(t - ((j.1 : ℤ) + 1), k), by simp⟩) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      exact (hF_indep.indepFun_set _ _ hdisj fun v ↦ hF_meas v.1 v.2).comp h1 h2
    have hcd_past := condDistrib_ae_eq_const_of_indepFun hFt_meas hpast_meas hFt_ind_past
    have hcd_rec := condDistrib_ae_eq_const_of_indepFun hFt_meas hrec_meas hFt_ind_rec
    have hπ_meas : Measurable π := by fun_prop
    have hqmp : QuasiMeasurePreserving π (μ.map past) (μ.map recent) :=
      ⟨hπ_meas.aemeasurable, (by rw [Measure.map_map hπ_meas hpast_meas]; rfl :
        (μ.map past).map π = μ.map recent).le.absolutelyContinuous⟩
    filter_upwards [hcd_past, hqmp.ae hcd_rec] with x hxp hxr
    rw [hxp, hxr]

/-! ### 2. Shared Rademacher Error Process and Moment Bounds -/

/-- Infinite product of fair `Bool` coin flips on `ℕ`. -/
def nuBoolSeq : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure)

theorem nuBoolSeq_def :
    nuBoolSeq = Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) := (rfl)

lemma isProbabilityMeasure_nuBoolSeq : IsProbabilityMeasure nuBoolSeq := by
  dsimp [nuBoolSeq]; infer_instance

/-- Symmetric `±1` Rademacher random variable encoded on `Bool`. -/
def boolRad (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
lemma boolRad_apply (b : Bool) : boolRad b = if b then 1 else -1 := (rfl)

lemma measurable_boolRad : Measurable boolRad := measurable_of_finite _

lemma measurable_boolRad_coord {FType : Type*} [MeasurableSpace FType] (t : ℤ) (i : ℕ) :
    Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ boolRad ((ω t).2 i)) :=
  measurable_boolRad.comp
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t)))

/-- Two-sided stationary product probability measure `⊗_{t ∈ ℤ} (ν_F ⊗ nuBoolSeq)`. -/
def omegaProdMeasure {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) : Measure (ℤ → FType × (ℕ → Bool)) :=
  Measure.infinitePi (fun _ : ℤ ↦ νF.prod nuBoolSeq)

theorem omegaProdMeasure_def {FType : Type*} [MeasurableSpace FType] (νF : Measure FType) :
    omegaProdMeasure νF = Measure.infinitePi (fun _ : ℤ ↦ νF.prod nuBoolSeq) := (rfl)

lemma isProbabilityMeasure_omegaProdMeasure {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] :
    IsProbabilityMeasure (omegaProdMeasure νF) := by
  have := isProbabilityMeasure_nuBoolSeq; dsimp [omegaProdMeasure]; infer_instance

lemma omegaProd_map_eps_eval {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] (t : ℤ) :
    (omegaProdMeasure νF).map (fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω t).2) = nuBoolSeq := by
  have := isProbabilityMeasure_nuBoolSeq
  dsimp only [omegaProdMeasure]
  change (Measure.infinitePi (fun _ : ℤ ↦ νF.prod nuBoolSeq)).map (Prod.snd ∘ fun ω ↦ ω t) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply t), Measure.infinitePi_map_eval]
  simp

lemma iIndepFun_comp_of_map_eq {Ω α β ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (φ : Ω → α) (hφ : Measurable φ) (hmap : μ.map φ = ν)
    (g : ι → α → β) (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g ν) :
    iIndepFun (fun i ω ↦ g i (φ ω)) μ := by
  have hg_comp : ∀ i, Measurable (fun ω ↦ g i (φ ω)) := fun i ↦ (hg i).comp hφ
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hg_comp]
  have hpi : (fun ω i ↦ g i (φ ω)) = (fun a i ↦ g i a) ∘ φ := rfl
  rw [hpi, ← Measure.map_map (measurable_pi_iff.mpr hg) hφ, hmap,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hg).mp hind]
  congrm Measure.infinitePi fun i ↦ ?_
  rw [show (fun ω ↦ g i (φ ω)) = g i ∘ φ from rfl, ← Measure.map_map (hg i) hφ, hmap]

lemma boolRad_mean_zero {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] (t : ℤ) (i : ℕ) :
    ∫ ω : ℤ → FType × (ℕ → Bool), boolRad ((ω t).2 i) ∂omegaProdMeasure νF = 0 := by
  have := isProbabilityMeasure_omegaProdMeasure νF
  have := isProbabilityMeasure_nuBoolSeq
  have hm1 : Measurable (fun b : ℕ → Bool ↦ boolRad (b i)) :=
    measurable_boolRad.comp (measurable_pi_apply i)
  have hm2 : Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω t).2) :=
    measurable_snd.comp (measurable_pi_apply t)
  change ∫ ω, (fun b : ℕ → Bool ↦ boolRad (b i)) ((fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω t).2) ω)
    ∂omegaProdMeasure νF = 0
  rw [← integral_map hm2.aemeasurable hm1.aestronglyMeasurable, omegaProd_map_eps_eval νF t]
  change ∫ b : ℕ → Bool, boolRad ((fun x : ℕ → Bool ↦ x i) b) ∂nuBoolSeq = 0
  rw [← integral_map (measurable_pi_apply i).aemeasurable measurable_boolRad.aestronglyMeasurable]
  dsimp only [nuBoolSeq]
  rw [Measure.infinitePi_map_eval, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [boolRad, measureReal_uniformBoolMeasure_singleton]

lemma boolRad_F_uncorr {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] (g : FType → ℝ) (hg : Measurable g)
    (hg_int : Integrable g νF) (t : ℤ) (i : ℕ) :
    ∫ ω : ℤ → FType × (ℕ → Bool),
      boolRad ((ω t).2 i) * g (ω t).1 ∂omegaProdMeasure νF = 0 := by
  have := isProbabilityMeasure_omegaProdMeasure νF
  have := isProbabilityMeasure_nuBoolSeq
  let μ₀ := νF.prod nuBoolSeq
  have hbm : Measurable (fun b : ℕ → Bool ↦ boolRad (b i)) :=
    measurable_boolRad.comp (measurable_pi_apply i)
  have h1m : Measurable (fun p : FType × (ℕ → Bool) ↦ boolRad (p.2 i)) := hbm.comp measurable_snd
  have h2m : Measurable (fun p : FType × (ℕ → Bool) ↦ g p.1) := hg.comp measurable_fst
  have hind_pair : IndepFun (fun p : FType × (ℕ → Bool) ↦ boolRad (p.2 i))
      (fun p : FType × (ℕ → Bool) ↦ g p.1) μ₀ := (indepFun_prod hg hbm).symm
  have hω1m := measurable_boolRad_coord (FType := FType) t i
  have hω2m : Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ g (ω t).1) :=
    hg.comp (measurable_fst.comp (measurable_pi_apply t))
  have hω1_int : Integrable (fun ω : ℤ → FType × (ℕ → Bool) ↦ boolRad ((ω t).2 i))
      (omegaProdMeasure νF) :=
    (integrable_const 1).mono' hω1m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by cases (ω t).2 i <;> simp [boolRad])
  have hmap_fst :
      (omegaProdMeasure νF).map (fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω t).1) = νF := by
    dsimp only [omegaProdMeasure]
    change (Measure.infinitePi (fun _ : ℤ ↦ νF.prod nuBoolSeq)).map
      (Prod.fst ∘ fun ω ↦ ω t) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval]
    simp
  have hω2_int : Integrable (fun ω : ℤ → FType × (ℕ → Bool) ↦ g (ω t).1)
      (omegaProdMeasure νF) := by
    have hf : Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω t).1) :=
      measurable_fst.comp (measurable_pi_apply t)
    exact (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp
      (by rw [hmap_fst]; exact hg_int)
  have hind_t : IndepFun (fun ω : ℤ → FType × (ℕ → Bool) ↦ boolRad ((ω t).2 i))
      (fun ω : ℤ → FType × (ℕ → Bool) ↦ g (ω t).1) (omegaProdMeasure νF) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hω1m.aemeasurable hω2m.aemeasurable]
    change (omegaProdMeasure νF).map
        ((fun p : FType × (ℕ → Bool) ↦ (boolRad (p.2 i), g p.1)) ∘ (fun ω ↦ ω t)) =
      ((omegaProdMeasure νF).map
        ((fun p : FType × (ℕ → Bool) ↦ boolRad (p.2 i)) ∘ (fun ω ↦ ω t))).prod
        ((omegaProdMeasure νF).map ((fun p : FType × (ℕ → Bool) ↦ g p.1) ∘ (fun ω ↦ ω t)))
    rw [← Measure.map_map (h1m.prodMk h2m) (measurable_pi_apply t),
      ← Measure.map_map h1m (measurable_pi_apply t),
      ← Measure.map_map h2m (measurable_pi_apply t)]
    dsimp only [omegaProdMeasure]; rw [Measure.infinitePi_map_eval]
    exact (indepFun_iff_map_prod_eq_prod_map_map h1m.aemeasurable h2m.aemeasurable).mp hind_pair
  rw [hind_t.integral_fun_mul_eq_mul_integral hω1_int.aestronglyMeasurable
      hω2_int.aestronglyMeasurable, boolRad_mean_zero νF t i, zero_mul]

lemma boolRad_lam_eps_moment {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] {K : ℕ} (loadings : ℕ → Fin K → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hL : ∀ i k, |loadings i k| ≤ B) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ (N T : ℕ) (t : Fin T),
      Integrable (fun ω : ℤ → FType × (ℕ → Bool) ↦
        (vecNorm (fun k : Fin K ↦
          ∑ i : Fin N, loadings i.1 k * boolRad ((ω ((t.1 : ℤ) + 1)).2 i.1))) ^ (4 : ℝ))
        (omegaProdMeasure νF) ∧
      ∫ ω : ℤ → FType × (ℕ → Bool),
        (vecNorm (fun k : Fin K ↦
          ∑ i : Fin N, loadings i.1 k * boolRad ((ω ((t.1 : ℤ) + 1)).2 i.1))) ^ (4 : ℝ)
        ∂omegaProdMeasure νF ≤ c2 * (N : ℝ) ^ ((4 : ℝ) / 2) := by
  have := isProbabilityMeasure_omegaProdMeasure νF
  have := isProbabilityMeasure_nuBoolSeq
  refine ⟨3 * ((K : ℝ) + 1) ^ 2 * (B + 1) ^ 4, by positivity, fun N T t ↦ ?_⟩
  let tz : ℤ := (t.1 : ℤ) + 1
  let μ := omegaProdMeasure νF
  have hY_meas (k : Fin K) (i : ℕ) :
      Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ loadings i k * boolRad ((ω tz).2 i)) :=
    measurable_const.mul (measurable_boolRad_coord tz i)
  have hY_k (k : Fin K) :
      ∫ ω, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4 ∂μ ≤
        3 * B ^ 4 * (N : ℝ) ^ 2 := by
    let Y : ℕ → (ℤ → FType × (ℕ → Bool)) → ℝ := fun i ω ↦ loadings i k * boolRad ((ω tz).2 i)
    have hY_ind : iIndepFun Y μ :=
      iIndepFun_comp_of_map_eq (α := ℕ → Bool) (β := ℝ)
        (fun ω : ℤ → FType × (ℕ → Bool) ↦ (ω tz).2)
        (measurable_snd.comp (measurable_pi_apply tz)) (omegaProd_map_eps_eval νF tz)
        (fun i (b : ℕ → Bool) ↦ loadings i k * boolRad (b i))
        (fun i ↦ measurable_const.mul (measurable_boolRad.comp (measurable_pi_apply i)))
        (iIndepFun_infinitePi (X := fun i (b : Bool) ↦ loadings i k * boolRad b)
          fun _ ↦ measurable_const.mul measurable_boolRad)
    have hbound (i : ℕ) (ω : ℤ → FType × (ℕ → Bool)) : |Y i ω| ≤ B := by
      dsimp [Y]; cases (ω tz).2 i <;> simp [boolRad, hL i k]
    have hmean (i : ℕ) : ∫ ω, Y i ω ∂μ = 0 := by
      dsimp [Y]; rw [integral_const_mul, boolRad_mean_zero νF tz i, mul_zero]
    exact (integral_sum_pow_two_and_four_of_iIndepFun (hY_meas k) hY_ind hB0 hbound hmean N).2
  have hSk_meas (k : Fin K) :
      Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦
        ∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) :=
    Finset.measurable_sum _ fun i _ ↦ hY_meas k i.1
  have hS_int (k : Fin K) :
      Integrable (fun ω ↦ (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4) μ := by
    refine (integrable_const (((N : ℝ) * B) ^ 4)).mono'
      ((hSk_meas k).pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsum : |∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)| ≤ (N : ℝ) * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ show |loadings i.1 k * boolRad ((ω tz).2 i.1)| ≤ B by
          cases (ω tz).2 i.1 <;> simp [boolRad, hL i.1 k]).trans_eq (by simp)
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hsum 4
  have heq : (fun ω : ℤ → FType × (ℕ → Bool) ↦ (vecNorm (fun k : Fin K ↦
      ∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1))) ^ (4 : ℝ)) =
      fun ω ↦ (∑ k : Fin K, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2) ^ 2 := by
    ext ω; simp only [vecNorm_apply, vecSqNorm_apply]
    rw [show (4 : ℝ) = (2 * 2 : ℕ) by norm_num, Real.rpow_natCast, pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hpt (ω : ℤ → FType × (ℕ → Bool)) :
      (∑ k : Fin K, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K,
          (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2)
    simpa [← pow_mul] using h
  have hlhs_meas : Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦
      (∑ k : Fin K, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2) ^ 2) :=
    (Finset.measurable_sum _ fun k _ ↦ (hSk_meas k).pow_const 2).pow_const 2
  have hsum_int : Integrable (fun ω ↦ (K : ℝ) * ∑ k : Fin K,
      (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4) μ :=
    (integrable_finsetSum _ fun k _ ↦ hS_int k).const_mul _
  have hlhs_int : Integrable (fun ω ↦
      (∑ k : Fin K, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2) ^ 2) μ := by
    refine hsum_int.mono' hlhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  rw [heq]; refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, (∑ k : Fin K, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 2) ^ 2 ∂μ
        ≤ ∫ ω, (K : ℝ) * ∑ k : Fin K,
            (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4 ∂μ :=
          integral_mono hlhs_int hsum_int hpt
      _ = (K : ℝ) * ∑ k : Fin K,
            ∫ ω, (∑ i : Fin N, loadings i.1 k * boolRad ((ω tz).2 i.1)) ^ 4 ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hS_int k]
      _ ≤ (K : ℝ) * ∑ _ : Fin K, (3 * B ^ 4 * (N : ℝ) ^ 2) := by gcongr with k _; exact hY_k k
      _ = (3 * (K : ℝ) ^ 2 * B ^ 4) * (N : ℝ) ^ 2 := by simp; ring
      _ ≤ (3 * ((K : ℝ) + 1) ^ 2 * (B + 1) ^ 4) * (N : ℝ) ^ ((4 : ℝ) / 2) := by
          rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; gcongr <;> linarith

lemma boolRad_quad_moment {FType : Type*} [MeasurableSpace FType]
    (νF : Measure FType) [IsProbabilityMeasure νF] :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ (N T : ℕ) (s t : Fin T),
      Integrable (fun ω : ℤ → FType × (ℕ → Bool) ↦
        |∑ i : Fin N, (boolRad ((ω ((s.1 : ℤ) + 1)).2 i.1) *
            boolRad ((ω ((t.1 : ℤ) + 1)).2 i.1) -
          ∫ ω', boolRad ((ω' ((s.1 : ℤ) + 1)).2 i.1) *
            boolRad ((ω' ((t.1 : ℤ) + 1)).2 i.1) ∂omegaProdMeasure νF)| ^ (4 : ℝ))
        (omegaProdMeasure νF) ∧
      ∫ ω : ℤ → FType × (ℕ → Bool),
        |∑ i : Fin N, (boolRad ((ω ((s.1 : ℤ) + 1)).2 i.1) *
            boolRad ((ω ((t.1 : ℤ) + 1)).2 i.1) -
          ∫ ω', boolRad ((ω' ((s.1 : ℤ) + 1)).2 i.1) *
            boolRad ((ω' ((t.1 : ℤ) + 1)).2 i.1) ∂omegaProdMeasure νF)| ^ (4 : ℝ)
        ∂omegaProdMeasure νF ≤ c2 * (N : ℝ) ^ ((4 : ℝ) / 2) := by
  have := isProbabilityMeasure_omegaProdMeasure νF
  have := isProbabilityMeasure_nuBoolSeq
  let μ := omegaProdMeasure νF
  refine ⟨3, by norm_num, fun N T s t ↦ ?_⟩
  let sz : ℤ := (s.1 : ℤ) + 1
  let tz : ℤ := (t.1 : ℤ) + 1
  by_cases hst : sz = tz
  · have hsq (ω : ℤ → FType × (ℕ → Bool)) (i : ℕ) :
        boolRad ((ω sz).2 i) * boolRad ((ω tz).2 i) = 1 := by
      rw [hst]; cases (ω tz).2 i <;> norm_num [boolRad]
    have h0 (ω : ℤ → FType × (ℕ → Bool)) (i : Fin N) :
        boolRad ((ω sz).2 i.1) * boolRad ((ω tz).2 i.1) -
          ∫ ω', boolRad ((ω' sz).2 i.1) * boolRad ((ω' tz).2 i.1) ∂μ = 0 := by
      rw [hsq ω i.1, show (fun ω' ↦ boolRad ((ω' sz).2 i.1) * boolRad ((ω' tz).2 i.1)) =
        fun _ ↦ (1 : ℝ) from funext fun ω' ↦ hsq ω' i.1, integral_const]
      simp
    have hzero : (fun ω : ℤ → FType × (ℕ → Bool) ↦
        |∑ i : Fin N, (boolRad ((ω sz).2 i.1) * boolRad ((ω tz).2 i.1) -
          ∫ ω', boolRad ((ω' sz).2 i.1) * boolRad ((ω' tz).2 i.1) ∂μ)| ^ (4 : ℝ)) =
        fun _ ↦ (0 : ℝ) := by ext ω; simp_rw [h0 ω]; simp
    rw [hzero]; refine ⟨integrable_const 0, ?_⟩; rw [integral_zero]; positivity
  · let Y : ℕ → (ℤ → FType × (ℕ → Bool)) → ℝ :=
      fun i ω ↦ boolRad ((ω sz).2 i) * boolRad ((ω tz).2 i)
    have hY_meas (i : ℕ) : Measurable (Y i) :=
      (measurable_boolRad_coord sz i).mul (measurable_boolRad_coord tz i)
    have hm_pair : Measurable (fun ω : ℤ → FType × (ℕ → Bool) ↦ ((ω sz).2, (ω tz).2)) :=
      (measurable_snd.comp (measurable_pi_apply sz)).prodMk
        (measurable_snd.comp (measurable_pi_apply tz))
    have hmap_pair : μ.map (fun ω : ℤ → FType × (ℕ → Bool) ↦ ((ω sz).2, (ω tz).2)) =
        nuBoolSeq.prod nuBoolSeq := by
      dsimp only [μ, omegaProdMeasure]
      have hf : Measurable (fun p : (FType × (ℕ → Bool)) × (FType × (ℕ → Bool)) ↦
          (p.1.2, p.2.2)) := measurable_snd.prodMap measurable_snd
      rw [show (fun ω : ℤ → FType × (ℕ → Bool) ↦ ((ω sz).2, (ω tz).2)) =
          (fun p : (FType × (ℕ → Bool)) × (FType × (ℕ → Bool)) ↦ (p.1.2, p.2.2)) ∘
            fun ω ↦ (ω sz, ω tz) from rfl,
        ← Measure.map_map hf ((measurable_pi_apply sz).prodMk (measurable_pi_apply tz)),
        Measure.infinitePi_map_eval_prod hst]
      change (Measure.prod (νF.prod nuBoolSeq) (νF.prod nuBoolSeq)).map
        (Prod.map Prod.snd Prod.snd) = _
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd]
      simp [nuBoolSeq]
    have hm_p (i : ℕ) : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
        boolRad (p.1 i) * boolRad (p.2 i)) :=
      (measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        (measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_snd))
    have hY_ind : iIndepFun Y μ :=
      iIndepFun_comp_of_map_eq (α := (ℕ → Bool) × (ℕ → Bool)) (β := ℝ)
        (fun ω : ℤ → FType × (ℕ → Bool) ↦ ((ω sz).2, (ω tz).2)) hm_pair hmap_pair
        (fun i p ↦ boolRad (p.1 i) * boolRad (p.2 i)) hm_p
        ((iIndepFun_prod_infinitePi_eval (ι := ℕ) uniformBoolMeasure).comp
          (fun (i : ℕ) (b : Bool × Bool) ↦ boolRad b.1 * boolRad b.2)
          fun _ ↦ (measurable_boolRad.comp measurable_fst).mul
            (measurable_boolRad.comp measurable_snd))
    have hmean (i : ℕ) : ∫ ω, Y i ω ∂μ = 0 := by
      have hind_st : IndepFun (fun ω ↦ boolRad ((ω sz).2 i))
          (fun ω ↦ boolRad ((ω tz).2 i)) μ :=
        (iIndepFun_infinitePi (P := fun _ : ℤ ↦ νF.prod nuBoolSeq)
          (X := fun _ (p : FType × (ℕ → Bool)) ↦ boolRad (p.2 i))
          (fun _ ↦ measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_snd))).indepFun
          hst
      exact (hind_st.integral_fun_mul_eq_mul_integral
        (measurable_boolRad_coord sz i).aestronglyMeasurable
        (measurable_boolRad_coord tz i).aestronglyMeasurable).trans
        (by rw [boolRad_mean_zero νF sz i, zero_mul])
    have hbound (i : ℕ) (ω : ℤ → FType × (ℕ → Bool)) : |Y i ω| ≤ 1 := by
      dsimp [Y]; cases (ω sz).2 i <;> cases (ω tz).2 i <;> norm_num [boolRad]
    have h4 := (integral_sum_pow_two_and_four_of_iIndepFun hY_meas hY_ind
      (by norm_num) hbound hmean N).2
    have heq : (fun ω ↦ |∑ i : Fin N, (boolRad ((ω sz).2 i.1) * boolRad ((ω tz).2 i.1) -
        ∫ ω', boolRad ((ω' sz).2 i.1) * boolRad ((ω' tz).2 i.1) ∂μ)| ^ (4 : ℝ)) =
        fun ω ↦ (∑ i : Fin N, Y i.1 ω) ^ 4 := by
      ext ω
      have hm0 (i : Fin N) : ∫ ω', boolRad ((ω' sz).2 i.1) * boolRad ((ω' tz).2 i.1) ∂μ = 0 :=
        hmean i.1
      simp_rw [hm0, sub_zero]
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show |∑ i : Fin N, Y i.1 ω| ^ 4 = (|∑ i : Fin N, Y i.1 ω| ^ 2) ^ 2 by ring, sq_abs]
      ring
    have hint : Integrable (fun ω ↦ (∑ i : Fin N, Y i.1 ω) ^ 4) μ := by
      refine (integrable_const ((N : ℝ) ^ 4)).mono'
        ((Finset.measurable_sum _ fun i _ ↦ hY_meas i.1).pow_const 4).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hsum : |∑ i : Fin N, Y i.1 ω| ≤ (N : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hbound i.1 ω).trans_eq (by simp)
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hsum 4
    rw [heq]; refine ⟨hint, ?_⟩
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; simpa using h4

/-! ### 3. Shared Window & Time-Shift Helpers for S-Vine Witnesses -/

lemma timeShiftNode_zero_lag {K : ℕ} :
    ∀ (k : ℕ) (e : VNode (ℤ × Fin K) k), timeShiftNode (K := K) 0 e = e
  | 0, ⟨_, _⟩ => by rw [timeShiftNode_zero, shiftVertex_apply, add_zero]
  | k + 1, e => by
    induction e using Sym2.ind with
    | _ a b => rw [timeShiftNode_succ, timeShiftNode_zero_lag k a, timeShiftNode_zero_lag k b]

lemma completeUnion_timeShiftNode {K : ℕ} (τ : ℤ) :
    ∀ (k : ℕ) (e : VNode (ℤ × Fin K) k),
      completeUnion k (timeShiftNode τ e) = (completeUnion k e).image (shiftVertex τ)
  | 0, _ => by
    rw [timeShiftNode_zero, completeUnion_zero, completeUnion_zero, Finset.image_singleton]
  | k + 1, e => by
    induction e using Sym2.ind with
    | _ a b =>
      rw [timeShiftNode_succ, completeUnion_succ, completeUnion_succ, Finset.image_union,
        completeUnion_timeShiftNode τ k a, completeUnion_timeShiftNode τ k b]

lemma shiftVertex_mem_completeUnion_shift {K : ℕ} {τ : ℤ} {k : ℕ}
    {e : VNode (ℤ × Fin K) k} {v : ℤ × Fin K} (hv : v ∈ completeUnion k e) :
    shiftVertex τ v ∈ completeUnion k (timeShiftNode τ e) := by
  rw [completeUnion_timeShiftNode]; exact Finset.mem_image_of_mem _ hv

lemma mem_windowVerts_one_iff {K : ℕ} (v : ℤ × Fin K) :
    v ∈ windowVerts K 1 ↔ v.1 = 0 ∨ v.1 = 1 := by
  rw [windowVerts_def, Finset.mem_product, Finset.mem_Icc]
  simp only [Finset.mem_univ, and_true]; omega

end Papers.arxiv_2508_11619

