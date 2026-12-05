module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21887.NermanMartingale

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Equivalence of Nerman Martingale Representations and Redundancy of (A1)

This module establishes the first half of Section 4 (lines 950–983) of Kolesko, Meiners, and
Tomic (`arXiv:2507.21887v1`) on the full infinite Ulam–Harris tree:

1. **Redundancy of (A1) under maximal (A2)**:
   `hasSubcriticalInstantOffspring_of_isMalthusianParameter` derives **(A1)** directly from
   **(A2)** (`IsMalthusianParameter`).
2. **Offspring integral finiteness & coming-generation unconditional summability**:
   `ae_lintegral_offspringPointProcess_lt_top` and `hasSum_nermanComingSum_of_finite`.
3. **Full-tree $P$-a.s. equivalence of (2.15), (2.17), and (4.2)**:
   `nermanMartingale_eq_of_finite`, `nermanMartingale_ae_eq_nermanComingSum`,
   `nermanComingSum_ae_eq_nermanInnovationSum`, and `nermanMartingale_ae_eq_nermanInnovationSum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Private Matrix, Point-Process, and Tree-Sum Helpers -/

private lemma continuous_expMatrix_neg_apply (k : ℕ) (lam : ℂ) (l m : Fin k) :
    Continuous (fun s : ℝ ↦ expMatrix k lam (-s) l m) :=
  (Continuous.matrix_elem continuous_id l m).comp (continuous_expMatrix_neg k lam)

private lemma measurable_expMatrix_sub (k : ℕ) (lam : ℂ) (l m : Fin k) :
    Measurable (fun q : ℝ × ℝ ↦ expMatrix k lam (q.1 - q.2) l m) := by
  have hsub : (fun q : ℝ × ℝ ↦ expMatrix k lam (q.1 - q.2) l m) =
      fun q : ℝ × ℝ ↦ expMatrix k lam (-(q.2 - q.1)) l m := by
    ext q; congr 2; ring
  rw [hsub]
  exact ((continuous_expMatrix_neg_apply k lam l m).comp
    (continuous_snd.sub continuous_fst)).measurable

private lemma hasSum_matrix_iff {ι : Type*} {k p : ℕ}
    {f : ι → Matrix (Fin k) (Fin p) ℂ} {M : Matrix (Fin k) (Fin p) ℂ} :
    HasSum f M ↔ ∀ i j, HasSum (fun c ↦ f c i j) (M i j) := by
  constructor
  · intro hf i j
    exact hf.map (AddMonoidHom.mk' (fun A : Matrix (Fin k) (Fin p) ℂ ↦ A i j) fun _ _ ↦ rfl)
      (Continuous.matrix_elem continuous_id i j)
  · intro hf
    have hf' : (fun c ↦ ∑ i : Fin k, ∑ j : Fin p, (f c i j) • Matrix.single i j (1 : ℂ)) =
        f := by
      ext c i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb; exact (hb (Finset.mem_univ j)).elim
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro ha; exact (ha (Finset.mem_univ i)).elim
    have hM' : (∑ i : Fin k, ∑ j : Fin p, (M i j) • Matrix.single i j (1 : ℂ)) = M := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb; exact (hb (Finset.mem_univ j)).elim
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro ha; exact (ha (Finset.mem_univ i)).elim
    rw [← hf', ← hM']
    exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦
      (hf i j).smul_const (Matrix.single i j (1 : ℂ))

private def pointProcessOfSlice {p : ℕ} (arr : ℕ → ℝ≥0∞ × Fin p) (j : Fin p) : Measure ℝ :=
  Measure.sum fun c : ℕ ↦
    {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j}.indicator
      (fun c' ↦ Measure.dirac (arr c').1.toReal) c

private lemma lintegral_pointProcessOfSlice {p : ℕ} (arr : ℕ → ℝ≥0∞ × Fin p) (j : Fin p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(pointProcessOfSlice arr j) =
      ∑' c : ℕ, {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j}.indicator
        (fun c' ↦ g (arr c').1.toReal) c := by
  rw [pointProcessOfSlice, lintegral_sum_measure]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : (arr c).1 < ⊤ ∧ (arr c).2 = j
  · have hmem : c ∈ {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j} := hc
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, lintegral_dirac' _ hg]
  · have hnot : c ∉ {c' : ℕ | (arr c').1 < ⊤ ∧ (arr c').2 = j} := hc
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, lintegral_zero_measure]

private lemma injective_snocPair (F : Finset (List ℕ)) :
    Function.Injective (fun q : F × ℕ ↦ q.1.1 ++ [q.2]) := by
  rintro ⟨u, c⟩ ⟨v, d⟩ heq
  have hdrop : (u.1 ++ [c]).dropLast = (v.1 ++ [d]).dropLast := congrArg List.dropLast heq
  rw [List.dropLast_concat, List.dropLast_concat] at hdrop
  have huv : u = v := Subtype.ext hdrop
  have hcd : c = d := by
    rw [huv] at heq
    exact List.singleton_inj.mp (List.append_cancel_left heq)
  ext <;> simp [huv, hcd]

private lemma hasSum_snocPair {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (F : Finset (List ℕ)) (f : List ℕ → E) (H : List ℕ → E)
    (hnode : ∀ u ∈ F, HasSum (fun c : ℕ ↦ f (u ++ [c])) (H u)) :
    HasSum (fun q : F × ℕ ↦ f (q.1.1 ++ [q.2])) (∑ u ∈ F, H u) := by
  classical
  let g : List ℕ → (F × ℕ) → E := fun u q ↦ if q.1.1 = u then f (q.1.1 ++ [q.2]) else 0
  have hgu : ∀ u : F, HasSum (g u.1) (H u.1) := fun u ↦ by
    have hinj : Function.Injective (Prod.mk u : ℕ → F × ℕ) := fun _ _ h ↦ (Prod.mk.inj h).2
    have h0 : ∀ q : F × ℕ, q ∉ Set.range (Prod.mk u) → g u.1 q = 0 := by
      intro q hq
      have hne : q.1 ≠ u := fun h ↦ hq ⟨q.2, Prod.ext h.symm rfl⟩
      have hne' : q.1.1 ≠ u.1 := fun h ↦ hne (Subtype.ext h)
      simp [g, hne']
    rw [← hinj.hasSum_iff h0]
    simpa [g, Function.comp_def] using hnode u.1 u.2
  have hsum : HasSum (fun q : F × ℕ ↦ Finset.univ.sum fun u : F ↦ g u.1 q)
      (Finset.univ.sum fun u : F ↦ H u.1) :=
    hasSum_sum (s := Finset.univ) fun (u : F) _ ↦ hgu u
  have hfn : (fun q : F × ℕ ↦ Finset.univ.sum fun u : F ↦ g u.1 q) =
      fun q : F × ℕ ↦ f (q.1.1 ++ [q.2]) := by
    ext q
    rw [Finset.sum_eq_single q.1]
    · simp [g]
    · intro u _ hu
      have hne : q.1.1 ≠ u.1 := fun h ↦ hu (Subtype.ext h).symm
      simp [g, hne]
    · intro hmem; exact (hmem (Finset.mem_univ q.1)).elim
  have hsumR : (Finset.univ.sum fun u : F ↦ H u.1) = ∑ u ∈ F, H u := Finset.sum_coe_sort F H
  rw [hfn, hsumR] at hsum
  exact hsum

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-! ### 1. Redundancy of (A1) under maximal (A2) -/

/-- Standing Assumption **(A1)** (`B.HasSubcriticalInstantOffspring P`) follows from Standing
Assumption **(A2)** (`B.IsMalthusianParameter P α`), since $\boldsymbol{\mu}(0) \le
\mathcal{L}\boldsymbol{\mu}(\alpha + 1)$ entrywise and $\rho(\mathcal{L}\boldsymbol{\mu}(\alpha
+ 1)) < 1$. -/
theorem hasSubcriticalInstantOffspring_of_isMalthusianParameter {P : Measure Ω} {α : ℝ}
    (hA2 : B.IsMalthusianParameter P α) :
    B.HasSubcriticalInstantOffspring P := by
  obtain ⟨_, hα_dom, _, hρ_gt⟩ := (B.isMalthusianParameter_def P α).mp hA2
  let θ : ℝ := α + 1
  have hθ_dom : (θ : ℂ) ∈ B.laplaceDomain P := B.laplaceDomain_upward hα_dom (by simp [θ])
  have hρ_lt : (B.laplaceRealMatrix P θ).perronRoot < 1 := hρ_gt θ (by simp [θ])
  have hentry : ∀ i j : Fin p, B.atomZeroMatrix P i j ≤ B.laplaceRealMatrix P θ i j := by
    intro i j
    have hlt : B.laplaceIntensityENNReal P i j θ < ⊤ := by
      simpa using B.mem_laplaceDomain_iff.mp hθ_dom i j
    have heq : B.intensityMeasure P i j {(0 : ℝ)} =
        ∫⁻ x in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-θ * x))
          ∂(B.intensityMeasure P i j) := by
      have hcon : Set.EqOn (fun _ : ℝ ↦ (1 : ℝ≥0∞))
          (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * x))) {(0 : ℝ)} := fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; simp
      rw [← setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) hcon,
        setLIntegral_const, one_mul]
    have hle : B.intensityMeasure P i j {(0 : ℝ)} ≤ B.laplaceIntensityENNReal P i j θ := by
      rw [heq, laplaceIntensityENNReal_def]
      exact lintegral_mono_set (Set.singleton_subset_iff.mpr Set.self_mem_Ici)
    rw [atomZeroMatrix_apply, laplaceRealMatrix_apply]
    exact ENNReal.toReal_mono hlt.ne hle
  have hnn : ∀ i j : Fin p, 0 ≤ B.atomZeroMatrix P i j := fun i j ↦ by
    rw [atomZeroMatrix_apply]; exact ENNReal.toReal_nonneg
  rw [hasSubcriticalInstantOffspring_def]
  exact lt_of_le_of_lt (Matrix.perronRoot_le_of_entrywise_le hnn hentry) hρ_lt

/-! ### 2. Full-Tree `P`-a.s. Equivalence of (2.15), (2.17), and (4.2) (Section 4, lines 950–983) -/

private lemma restrict_Ici_offspringPointProcess (u : List ℕ) (i j : Fin p) (ω : Ω) :
    (B.offspringPointProcess u i j ω).restrict (Set.Ici (0 : ℝ)) =
      B.offspringPointProcess u i j ω := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simp only [Set.mem_Ici, not_le]
  exact B.offspringPointProcess_Iio_zero u i j ω

private lemma offspringPointProcess_eq_pointProcessOfSlice (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringPointProcess u i j ω =
      pointProcessOfSlice (fun c ↦ (B.birthDelay u i c ω, B.childType u i c ω)) j := by
  rw [offspringPointProcess_def, pointProcessOfSlice]

/-- Almost-sure finiteness of offspring integrals of $\exp(\lambda, -s)$ across all nodes. -/
theorem ae_lintegral_offspringPointProcess_lt_top {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) (k : ℕ) {lam : ℂ}
    (hlam : lam ∈ interior (B.laplaceDomain P)) :
    ∀ᵐ ω ∂P, ∀ (u : List ℕ) (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤ := by
  simp only [ae_all_iff]
  intro u i j l m
  have hg_meas : Measurable (fun s : ℝ ↦ ‖expMatrix k lam (-s) l m‖ₑ) :=
    (continuous_expMatrix_neg_apply k lam l m).measurable.eNorm
  have hm_pp : Measurable (fun ω : Ω ↦
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω)) := by
    have hEq : (fun ω : Ω ↦ ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω)) = fun ω : Ω ↦
        ∑' c : ℕ, {ω' : Ω | B.birthDelay u i c ω' < ⊤ ∧ B.childType u i c ω' = j}.indicator
          (fun ω' ↦ ‖expMatrix k lam (-(B.birthDelay u i c ω').toReal) l m‖ₑ) ω := by
      ext ω
      rw [B.restrict_Ici_offspringPointProcess, B.offspringPointProcess_eq_pointProcessOfSlice,
        lintegral_pointProcessOfSlice _ j hg_meas]
      refine tsum_congr fun c ↦ ?_
      by_cases hc : B.birthDelay u i c ω < ⊤ ∧ B.childType u i c ω = j
      · have hc₁ : c ∈ {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j} := hc
        have hc₂ : ω ∈ {ω' : Ω | B.birthDelay u i c ω' < ⊤ ∧ B.childType u i c ω' = j} := hc
        rw [Set.indicator_of_mem hc₁, Set.indicator_of_mem hc₂]
      · have hc₁ : c ∉ {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j} := hc
        have hc₂ : ω ∉ {ω' : Ω | B.birthDelay u i c ω' < ⊤ ∧ B.childType u i c ω' = j} := hc
        rw [Set.indicator_of_notMem hc₁, Set.indicator_of_notMem hc₂]
    rw [hEq]
    refine Measurable.tsum fun c ↦ ?_
    have hE : MeasurableSet {ω' : Ω | B.birthDelay u i c ω' < ⊤ ∧ B.childType u i c ω' = j} :=
      ((B.measurable_birthDelay u i c) measurableSet_Iio).inter
        ((B.measurable_childType u i c) (measurableSet_singleton j))
    exact (hg_meas.comp (ENNReal.measurable_toReal.comp
      (B.measurable_birthDelay u i c))).indicator hE
  refine ae_lt_top hm_pp ?_
  have h_eq : (∫⁻ ω, ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) ∂P) =
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ ∂(B.intensityMeasure P i j) := by
    simp_rw [B.restrict_Ici_offspringPointProcess]
    rw [← B.lintegral_intensityMeasure_eq hLaw u i j hg_meas]
    have hrestr : (B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ)) =
        B.intensityMeasure P i j := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      simp only [Set.mem_Ici, not_le]
      exact B.intensityMeasure_Iio_zero P i j
    rw [hrestr]
  rw [h_eq]
  exact (B.lintegral_enorm_expMatrix_neg_intensityMeasure_lt_top k hlam l m i j).ne

private lemma hasSum_nodeExpIntegral_of_integrable {k : ℕ} (lam : ℂ) (x : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (u : List ℕ) (ω : Ω) (i j : Fin p) (l m : Fin k)
    (hint : Integrable (S.indicator fun s : ℝ ↦ expMatrix k lam (x - s) l m)
      (B.offspringPointProcess u i j ω)) :
    HasSum
      (fun c : ℕ ↦
        {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
            (B.birthDelay u i c' ω).toReal ∈ S}.indicator
          (fun c' ↦ expMatrix k lam (x - (B.birthDelay u i c' ω).toReal) l m) c)
      (B.nodeExpIntegral k lam x S u ω (l, i) (m, j)) := by
  classical
  let f : ℝ → ℂ := S.indicator fun s ↦ expMatrix k lam (x - s) l m
  have hf_meas : Measurable f :=
    ((measurable_expMatrix_sub k lam l m).comp
      (measurable_const.prodMk measurable_id)).indicator hS
  have hint' : Integrable f (Measure.sum fun c : ℕ ↦
      {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j}.indicator
        (fun c' ↦ Measure.dirac (B.birthDelay u i c' ω).toReal) c) := by
    simpa [f, offspringPointProcess_def] using hint
  have hs := hasSum_integral_measure hint'
  have heq_sum : (fun c : ℕ ↦
      {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
          (B.birthDelay u i c' ω).toReal ∈ S}.indicator
        (fun c' ↦ expMatrix k lam (x - (B.birthDelay u i c' ω).toReal) l m) c) =
      fun c : ℕ ↦ ∫ s, f s
        ∂({c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j}.indicator
          (fun c' ↦ Measure.dirac (B.birthDelay u i c' ω).toReal) c) := by
    ext c
    by_cases hc : B.birthDelay u i c ω < ⊤ ∧ B.childType u i c ω = j
    · rw [Set.indicator_of_mem (show c ∈ {c' | B.birthDelay u i c' ω < ⊤ ∧
          B.childType u i c' ω = j} from hc),
        integral_dirac' _ _ hf_meas.stronglyMeasurable]
      by_cases hmemS : (B.birthDelay u i c ω).toReal ∈ S
      · have h1 : c ∈ {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
            (B.birthDelay u i c' ω).toReal ∈ S} := ⟨hc.1, hc.2, hmemS⟩
        rw [Set.indicator_of_mem h1]
        dsimp [f]
        rw [Set.indicator_of_mem hmemS]
      · have h1 : c ∉ {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
            (B.birthDelay u i c' ω).toReal ∈ S} := fun h ↦ hmemS h.2.2
        rw [Set.indicator_of_notMem h1]
        dsimp [f]
        rw [Set.indicator_of_notMem hmemS]
    · rw [Set.indicator_of_notMem (show c ∉ {c' | B.birthDelay u i c' ω < ⊤ ∧
          B.childType u i c' ω = j} from hc), integral_zero_measure]
      have h1 : c ∉ {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
          (B.birthDelay u i c' ω).toReal ∈ S} := fun h ↦ hc ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem h1]
  rw [heq_sum]
  simpa [nodeExpIntegral_apply, offspringPointProcess_def, f, integral_indicator hS] using hs

private lemma hasSum_nodeExpIntegral_Ici {k : ℕ} (lam : ℂ) (u : List ℕ) (ω : Ω)
    (hlint : ∀ (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤)
    (i j : Fin p) (l m : Fin k) :
    HasSum
      (fun c : ℕ ↦
        {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
            (B.birthDelay u i c' ω).toReal ∈ Set.Ici (0 : ℝ)}.indicator
          (fun c' ↦ expMatrix k lam (0 - (B.birthDelay u i c' ω).toReal) l m) c)
      (B.nodeExpIntegral k lam 0 (Set.Ici 0) u ω (l, i) (m, j)) := by
  refine B.hasSum_nodeExpIntegral_of_integrable lam 0 measurableSet_Ici u ω i j l m ?_
  let f : ℝ → ℂ := (Set.Ici (0 : ℝ)).indicator fun s : ℝ ↦ expMatrix k lam (0 - s) l m
  have hm : Measurable f :=
    ((measurable_expMatrix_sub k lam l m).comp
      (measurable_const.prodMk measurable_id)).indicator measurableSet_Ici
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h_enorm : (fun s : ℝ ↦ ‖f s‖ₑ) =
      (Set.Ici (0 : ℝ)).indicator (fun s : ℝ ↦ ‖expMatrix k lam (-s) l m‖ₑ) := by
    ext s
    by_cases hs : s ∈ Set.Ici (0 : ℝ)
    · dsimp [f]; rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, zero_sub]
    · dsimp [f]; rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, eNorm_zero]
  rw [HasFiniteIntegral, h_enorm, lintegral_indicator measurableSet_Ici]
  exact hlint i j l m

private lemma hasSum_nodeExpIntegral_Ioi {k : ℕ} (lam : ℂ) (u : List ℕ) (ω : Ω)
    (hlint : ∀ (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤)
    (x : ℝ) (i j : Fin p) (l m : Fin k) :
    HasSum
      (fun c : ℕ ↦
        {c' : ℕ | B.birthDelay u i c' ω < ⊤ ∧ B.childType u i c' ω = j ∧
            (B.birthDelay u i c' ω).toReal ∈ Set.Ioi x}.indicator
          (fun c' ↦ expMatrix k lam (x - (B.birthDelay u i c' ω).toReal) l m) c)
      (B.nodeExpIntegral k lam x (Set.Ioi x) u ω (l, i) (m, j)) := by
  refine B.hasSum_nodeExpIntegral_of_integrable lam x measurableSet_Ioi u ω i j l m ?_
  let f : ℝ → ℂ := (Set.Ioi x).indicator fun s : ℝ ↦ expMatrix k lam (x - s) l m
  have hf_meas : Measurable f :=
    ((measurable_expMatrix_sub k lam l m).comp
      (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioi
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hbound : ∀ s : ℝ, ‖f s‖ₑ ≤
      ∑ r : Fin k, ‖expMatrix k lam x l r‖ₑ * ‖expMatrix k lam (-s) r m‖ₑ := fun s ↦ by
    by_cases hs : s ∈ Set.Ioi x
    · have hfs : f s = expMatrix k lam (x - s) l m := by
        dsimp [f]; rw [Set.indicator_of_mem hs]
      have hmul : expMatrix k lam (x - s) l m =
          ∑ r : Fin k, expMatrix k lam x l r * expMatrix k lam (-s) r m := by
        rw [sub_eq_add_neg, ← expMatrix_mul, Matrix.mul_apply]
      rw [hfs, hmul]
      exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [eNorm_mul])
    · have hfs : f s = 0 := by dsimp [f]; rw [Set.indicator_of_notMem hs]
      rw [hfs, eNorm_zero]; exact bot_le
  have hle2 : ∫⁻ s, ∑ r : Fin k, ‖expMatrix k lam x l r‖ₑ * ‖expMatrix k lam (-s) r m‖ₑ
        ∂(B.offspringPointProcess u i j ω) =
      ∑ r : Fin k, ‖expMatrix k lam x l r‖ₑ *
        ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) r m‖ₑ
          ∂(B.offspringPointProcess u i j ω) := by
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [lintegral_const_mul _ (continuous_expMatrix_neg_apply k lam r m).measurable.eNorm,
        B.restrict_Ici_offspringPointProcess]
    · exact fun r _ ↦ (continuous_expMatrix_neg_apply k lam r m).measurable.eNorm.const_mul _
  exact lt_of_le_of_lt ((lintegral_mono hbound).trans_eq hle2)
    (ENNReal.sum_lt_top.mpr fun r _ ↦ ENNReal.mul_lt_top eNorm_lt_top (hlint i j r m))

private lemma hasSum_kroneckerRow_nodeExpIntegral_children {k : ℕ} (lam : ℂ)
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (ω : Ω)
    (E : Matrix (Fin k) (Fin k) ℂ) (x : ℝ) (S : Set ℝ)
    (hhas : ∀ (j : Fin p) (l m : Fin k), HasSum
      (fun c : ℕ ↦
        {c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
            B.childType u (B.nodeType u ω) c' ω = j ∧
            (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S}.indicator
          (fun c' ↦ expMatrix k lam (x - (B.birthDelay u (B.nodeType u ω) c' ω).toReal) l m) c)
      (B.nodeExpIntegral k lam x S u ω (l, B.nodeType u ω) (m, j))) :
    HasSum
      (fun c : ℕ ↦
        {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧ (B.actualDelay u c' ω).toReal ∈ S}.indicator
          (fun c' ↦ kroneckerRow (E * expMatrix k lam (x - (B.actualDelay u c' ω).toReal))
            (B.nodeType (u ++ [c']) ω) * stackPoleMatrices A) c)
      (kroneckerRow E (B.nodeType u ω) *
        (B.nodeExpIntegral k lam x S u ω * stackPoleMatrices A)) := by
  classical
  rw [hasSum_matrix_iff]
  intro r b
  have hterm : ∀ (l m : Fin k) (j : Fin p), HasSum
      (fun c : ℕ ↦
        E r l * ({c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
            B.childType u (B.nodeType u ω) c' ω = j ∧
            (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S}.indicator
          (fun c' ↦ expMatrix k lam (x - (B.birthDelay u (B.nodeType u ω) c' ω).toReal) l m) c) *
          A m j b)
      (E r l * B.nodeExpIntegral k lam x S u ω (l, B.nodeType u ω) (m, j) * A m j b) :=
    fun l m j ↦ ((hhas j l m).mul_left (E r l)).mul_right (A m j b)
  have hsum : HasSum
      (fun c : ℕ ↦ ∑ l : Fin k, ∑ m : Fin k, ∑ j : Fin p,
        E r l * ({c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
            B.childType u (B.nodeType u ω) c' ω = j ∧
            (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S}.indicator
          (fun c' ↦ expMatrix k lam (x - (B.birthDelay u (B.nodeType u ω) c' ω).toReal) l m) c) *
          A m j b)
      (∑ l : Fin k, ∑ m : Fin k, ∑ j : Fin p,
        E r l * B.nodeExpIntegral k lam x S u ω (l, B.nodeType u ω) (m, j) * A m j b) :=
    hasSum_sum (s := Finset.univ) fun l _ ↦
      hasSum_sum (s := Finset.univ) fun m _ ↦
        hasSum_sum (s := Finset.univ) fun j _ ↦ hterm l m j
  have hLHS : (fun c : ℕ ↦ ∑ l : Fin k, ∑ m : Fin k, ∑ j : Fin p,
      E r l * ({c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
          B.childType u (B.nodeType u ω) c' ω = j ∧
          (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S}.indicator
        (fun c' ↦ expMatrix k lam (x - (B.birthDelay u (B.nodeType u ω) c' ω).toReal) l m) c) *
        A m j b) = fun c : ℕ ↦
      ({c' : ℕ | B.actualDelay u c' ω < ⊤ ∧ (B.actualDelay u c' ω).toReal ∈ S}.indicator
        (fun c' ↦ kroneckerRow (E * expMatrix k lam (x - (B.actualDelay u c' ω).toReal))
          (B.nodeType (u ++ [c']) ω) * stackPoleMatrices A) c) r b := by
    ext c
    by_cases hc : B.actualDelay u c ω < ⊤ ∧ (B.actualDelay u c ω).toReal ∈ S
    · have hcmem : c ∈ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧ (B.actualDelay u c' ω).toReal ∈ S} :=
        hc
      rw [Set.indicator_of_mem hcmem, kroneckerRow_mul_apply, Finset.sum_comm]
      rw [actualDelay_def] at hc
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single (B.childType u (B.nodeType u ω) c ω)]
      · have hjmem : c ∈ {c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
            B.childType u (B.nodeType u ω) c' ω = B.childType u (B.nodeType u ω) c ω ∧
            (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S} := ⟨hc.1, rfl, hc.2⟩
        rw [Set.indicator_of_mem hjmem, stackPoleMatrices_apply, nodeType_snoc, actualDelay_def]
      · intro j _ hj
        have hjnot : c ∉ {c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
            B.childType u (B.nodeType u ω) c' ω = j ∧
            (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S} := fun h ↦ hj h.2.1.symm
        rw [Set.indicator_of_notMem hjnot, mul_zero, zero_mul]
      · intro hj; exact (hj (Finset.mem_univ _)).elim
    · have hcnot : c ∉ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧ (B.actualDelay u c' ω).toReal ∈ S} :=
        hc
      rw [Set.indicator_of_notMem hcnot, Matrix.zero_apply]
      rw [actualDelay_def] at hc
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      have hjnot : c ∉ {c' : ℕ | B.birthDelay u (B.nodeType u ω) c' ω < ⊤ ∧
          B.childType u (B.nodeType u ω) c' ω = j ∧
          (B.birthDelay u (B.nodeType u ω) c' ω).toReal ∈ S} := fun h ↦ hc ⟨h.1, h.2.2⟩
      rw [Set.indicator_of_notMem hjnot, mul_zero, zero_mul]
  have hRHS : (∑ l : Fin k, ∑ m : Fin k, ∑ j : Fin p,
      E r l * B.nodeExpIntegral k lam x S u ω (l, B.nodeType u ω) (m, j) * A m j b) =
      (kroneckerRow E (B.nodeType u ω) *
        (B.nodeExpIntegral k lam x S u ω * stackPoleMatrices A)) r b := by
    rw [kroneckerRow_mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stackPoleMatrices_apply, mul_assoc]
  rwa [hLHS, hRHS] at hsum

private lemma hasSum_comingTerm_snocPair (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (ht : 0 ≤ t) (ω : Ω)
    (hlint : ∀ (u : List ℕ) (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤)
    {F : Finset (List ℕ)}
    (hF : ∀ u : List ℕ, u ∈ F ↔ u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t) :
    HasSum (fun q : F × ℕ ↦
      (B.comingGeneration t ω).indicator
        (fun w ↦ kroneckerRow (expMatrix k lam (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
          stackPoleMatrices A) (q.1.1 ++ [q.2]))
      (B.nermanMartingale lam A t ω) := by
  classical
  let termM : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun u ↦
    (B.familyTree ω).indicator (fun v ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType v ω) *
        B.characteristicPhi lam A v (t - (B.birthTime v ω).toReal) ω) u
  have htsum_F : (∑' u : List ℕ, termM u) = ∑ u ∈ F, termM u := by
    refine tsum_eq_sum fun u hu ↦ ?_
    rw [hF] at hu
    by_cases hfam : u ∈ B.familyTree ω
    · have hgt : ENNReal.ofReal t < B.birthTime u ω := not_le.mp fun hle ↦ hu ⟨hfam, hle⟩
      have hfin : B.birthTime u ω < ⊤ := (B.mem_familyTree_iff).mp hfam
      have hlt_real : t < (B.birthTime u ω).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht hfin.ne).mp hgt
      have hnot0 : ¬ (0 ≤ t - (B.birthTime u ω).toReal) := by linarith
      dsimp [termM]
      rw [Set.indicator_of_mem hfam, characteristicPhi_def]
      simp only [hnot0, ↓reduceIte, Matrix.mul_zero]
    · dsimp [termM]; rw [Set.indicator_of_notMem hfam]
  have hM_eq : B.nermanMartingale lam A t ω = ∑ u ∈ F, expMatrix k lam (-t) * termM u := by
    rw [nermanMartingale_def]
    simp only [ht, ↓reduceIte]
    have hEq : (fun u : List ℕ ↦ {ω' : Ω | u ∈ B.familyTree ω'}.indicator
        (fun ω' ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.nodeType u ω') *
          B.characteristicPhi lam A u (t - (B.birthTime u ω').toReal) ω') ω) = termM := by
      ext u r j
      by_cases hfam : u ∈ B.familyTree ω
      · have h1 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := hfam
        dsimp [termM]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem hfam]
      · have h1 : ω ∉ {ω' : Ω | u ∈ B.familyTree ω'} := hfam
        dsimp [termM]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hfam]
    rw [hEq, htsum_F, Matrix.mul_sum]
  let comeTerm : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun w ↦
    (B.comingGeneration t ω).indicator
      (fun v ↦ kroneckerRow (expMatrix k lam (-(B.birthTime v ω).toReal)) (B.nodeType v ω) *
        stackPoleMatrices A) w
  have hnode : ∀ u ∈ F, HasSum (fun c : ℕ ↦ comeTerm (u ++ [c]))
      (expMatrix k lam (-t) * termM u) := by
    intro u huF
    obtain ⟨hfam, hle⟩ := (hF u).mp huF
    have hfin : B.birthTime u ω < ⊤ := (B.mem_familyTree_iff).mp hfam
    have hle_real : (B.birthTime u ω).toReal ≤ t := ENNReal.toReal_le_of_le_ofReal ht hle
    have hdiff0 : 0 ≤ t - (B.birthTime u ω).toReal := sub_nonneg.mpr hle_real
    have hRHS : expMatrix k lam (-t) * termM u =
        kroneckerRow (expMatrix k lam (-t)) (B.nodeType u ω) *
          (B.nodeExpIntegral k lam (t - (B.birthTime u ω).toReal)
            (Set.Ioi (t - (B.birthTime u ω).toReal)) u ω * stackPoleMatrices A) := by
      dsimp [termM]
      rw [Set.indicator_of_mem hfam, characteristicPhi_def]
      simp only [hdiff0, ↓reduceIte]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_kroneckerRow, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [hRHS]
    have hchild := B.hasSum_kroneckerRow_nodeExpIntegral_children lam A u ω
      (expMatrix k lam (-t)) (t - (B.birthTime u ω).toReal)
      (Set.Ioi (t - (B.birthTime u ω).toReal))
      (fun j l m ↦ B.hasSum_nodeExpIntegral_Ioi lam u ω (hlint u) _ (B.nodeType u ω) j l m)
    refine hchild.congr_fun fun c ↦ ?_
    have hiff : (B.actualDelay u c ω < ⊤ ∧
        (B.actualDelay u c ω).toReal ∈ Set.Ioi (t - (B.birthTime u ω).toReal)) ↔
        u ++ [c] ∈ B.comingGeneration t ω := by
      rw [mem_comingGeneration_snoc_iff, mem_familyTree_iff, birthTime_snoc, ENNReal.add_lt_top]
      constructor
      · rintro ⟨hc_fin, hc_gt⟩
        have huc_fin : B.birthTime u ω + B.actualDelay u c ω < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨hfin, hc_fin⟩
        have hsum_real : t < (B.birthTime u ω + B.actualDelay u c ω).toReal := by
          rw [ENNReal.toReal_add hfin.ne hc_fin.ne]
          linarith [Set.mem_Ioi.mp hc_gt]
        exact ⟨⟨hfin, hc_fin⟩, hle,
          (ENNReal.ofReal_lt_iff_lt_toReal ht huc_fin.ne).mpr hsum_real⟩
      · rintro ⟨⟨_, hc_fin⟩, _, hgt⟩
        have huc_fin : B.birthTime u ω + B.actualDelay u c ω < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨hfin, hc_fin⟩
        have hsum_real : t < (B.birthTime u ω + B.actualDelay u c ω).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal ht huc_fin.ne).mp hgt
        rw [ENNReal.toReal_add hfin.ne hc_fin.ne] at hsum_real
        exact ⟨hc_fin, Set.mem_Ioi.mpr (by linarith)⟩
    by_cases hcond : u ++ [c] ∈ B.comingGeneration t ω
    · have hc' : c ∈ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧
          (B.actualDelay u c' ω).toReal ∈ Set.Ioi (t - (B.birthTime u ω).toReal)} :=
        hiff.mpr hcond
      dsimp [comeTerm]
      rw [Set.indicator_of_mem hc', Set.indicator_of_mem hcond]
      have htoReal : (B.birthTime (u ++ [c]) ω).toReal =
          (B.birthTime u ω).toReal + (B.actualDelay u c ω).toReal := by
        rw [birthTime_snoc, ENNReal.toReal_add hfin.ne hc'.1.ne]
      rw [expMatrix_mul, htoReal,
        show -t + (t - (B.birthTime u ω).toReal - (B.actualDelay u c ω).toReal) =
          -((B.birthTime u ω).toReal + (B.actualDelay u c ω).toReal) by ring]
    · have hc' : c ∉ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧
          (B.actualDelay u c' ω).toReal ∈ Set.Ioi (t - (B.birthTime u ω).toReal)} :=
        fun h ↦ hcond (hiff.mp h)
      dsimp [comeTerm]
      rw [Set.indicator_of_notMem hc', Set.indicator_of_notMem hcond]
  rw [hM_eq]
  exact hasSum_snocPair F comeTerm (fun u ↦ expMatrix k lam (-t) * termM u) hnode

/-- Pointwise equivalence between (2.15) `B.nermanMartingale`, (2.17) `B.nermanComingSum`, and
(4.2) `B.nermanInnovationSum` at any $\omega \in \Omega$ satisfying local finiteness of birth
times up to $t$ and offspring-integral finiteness. -/
theorem nermanMartingale_eq_of_finite (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (ω : Ω)
    (hlint : ∀ (u : List ℕ) (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤)
    (hfin : Set.Finite {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t}) :
    B.nermanMartingale lam A t ω = B.nermanComingSum lam A t ω ∧
      B.nermanComingSum lam A t ω = B.nermanInnovationSum lam A t ω := by
  classical
  by_cases ht : 0 ≤ t
  · let F : Finset (List ℕ) := hfin.toFinset
    have hF : ∀ u : List ℕ, u ∈ F ↔ u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t :=
      fun u ↦ hfin.mem_toFinset
    let g : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun w ↦
      kroneckerRow (expMatrix k lam (-(B.birthTime w ω).toReal)) (B.nodeType w ω) *
        stackPoleMatrices A
    let comeTerm : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun w ↦
      (B.comingGeneration t ω).indicator g w
    have hcome_snoc := B.hasSum_comingTerm_snocPair lam A t ht ω hlint hF
    have hcome_all : HasSum comeTerm (B.nermanMartingale lam A t ω) := by
      have h0 : ∀ w : List ℕ, w ∉ Set.range (fun q : F × ℕ ↦ q.1.1 ++ [q.2]) →
          comeTerm w = 0 := by
        intro w hw
        by_contra hne
        have hw_come : w ∈ B.comingGeneration t ω := by
          by_contra hnot
          exact hne (by dsimp [comeTerm]; rw [Set.indicator_of_notMem hnot])
        rw [comingGeneration_def] at hw_come
        rcases hw_come with ⟨u, c, rfl, huc_fam, hu_le, _⟩
        have hu_fam : u ∈ B.familyTree ω := by
          rw [mem_familyTree_iff]
          exact lt_of_le_of_lt (B.birthTime_mono_of_prefix ⟨[c], rfl⟩ ω)
            ((B.mem_familyTree_iff).mp huc_fam)
        exact hw ⟨(⟨u, (hF u).mpr ⟨hu_fam, hu_le⟩⟩, c), rfl⟩
      exact ((injective_snocPair F).hasSum_iff h0).mp hcome_snoc
    have hMW : B.nermanMartingale lam A t ω = B.nermanComingSum lam A t ω := by
      rw [nermanComingSum_def]
      simp only [ht, ↓reduceIte]
      have hEq : comeTerm = fun w : List ℕ ↦
          {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime w ω').toReal))
              (B.nodeType w ω') * stackPoleMatrices A) ω := by
        ext w r j
        by_cases h : w ∈ B.comingGeneration t ω
        · have h2 : ω ∈ {ω' : Ω | w ∈ B.comingGeneration t ω'} := h
          dsimp [comeTerm, g]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
        · have h2 : ω ∉ {ω' : Ω | w ∈ B.comingGeneration t ω'} := h
          dsimp [comeTerm]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
      rw [← hEq]
      exact hcome_all.tsum_eq.symm
    have hZ_snoc : HasSum (fun q : F × ℕ ↦
        {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤}.indicator
          (fun q' ↦ g (q'.1.1 ++ [q'.2])) q)
        (∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodZ lam A u ω) := by
      have hsub := hasSum_snocPair F (fun w ↦ {v : List ℕ | B.birthTime v ω < ⊤}.indicator g w)
        (fun u ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodZ lam A u ω) fun u huF ↦ by
        obtain ⟨hfam, _⟩ := (hF u).mp huF
        have hfin_u : B.birthTime u ω < ⊤ := (B.mem_familyTree_iff).mp hfam
        have hchild := B.hasSum_kroneckerRow_nodeExpIntegral_children lam A u ω
          (expMatrix k lam (-(B.birthTime u ω).toReal)) 0 (Set.Ici (0 : ℝ))
          (fun j l m ↦ B.hasSum_nodeExpIntegral_Ici lam u ω (hlint u) (B.nodeType u ω) j l m)
        rw [reprodZ_def]
        refine hchild.congr_fun fun c ↦ ?_
        have hIci : (B.actualDelay u c ω).toReal ∈ Set.Ici (0 : ℝ) := ENNReal.toReal_nonneg
        have hiff : B.birthTime (u ++ [c]) ω < ⊤ ↔ B.actualDelay u c ω < ⊤ := by
          rw [birthTime_snoc, ENNReal.add_lt_top]; exact and_iff_right hfin_u
        by_cases hc : B.actualDelay u c ω < ⊤
        · have hc₁ : c ∈ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧
              (B.actualDelay u c' ω).toReal ∈ Set.Ici (0 : ℝ)} := ⟨hc, hIci⟩
          have hc₂ : u ++ [c] ∈ {v : List ℕ | B.birthTime v ω < ⊤} := hiff.mpr hc
          rw [Set.indicator_of_mem hc₁, Set.indicator_of_mem hc₂]
          dsimp [g]
          have htoReal : (B.birthTime (u ++ [c]) ω).toReal =
              (B.birthTime u ω).toReal + (B.actualDelay u c ω).toReal := by
            rw [birthTime_snoc, ENNReal.toReal_add hfin_u.ne hc.ne]
          rw [expMatrix_mul, htoReal,
            show -(B.birthTime u ω).toReal + (0 - (B.actualDelay u c ω).toReal) =
              -((B.birthTime u ω).toReal + (B.actualDelay u c ω).toReal) by ring]
        · have hc₁ : c ∉ {c' : ℕ | B.actualDelay u c' ω < ⊤ ∧
              (B.actualDelay u c' ω).toReal ∈ Set.Ici (0 : ℝ)} := fun h ↦ hc h.1
          have hc₂ : u ++ [c] ∉ {v : List ℕ | B.birthTime v ω < ⊤} := fun h ↦ hc (hiff.mp h)
          rw [Set.indicator_of_notMem hc₁, Set.indicator_of_notMem hc₂]
      refine hsub.congr_fun fun q ↦ ?_
      have hfin_u : B.birthTime q.1.1 ω < ⊤ :=
        (B.mem_familyTree_iff).mp ((hF q.1.1).mp q.1.2).1
      have hiff : B.birthTime (q.1.1 ++ [q.2]) ω < ⊤ ↔ B.actualDelay q.1.1 q.2 ω < ⊤ := by
        rw [birthTime_snoc, ENNReal.add_lt_top]; exact and_iff_right hfin_u
      by_cases hc : B.actualDelay q.1.1 q.2 ω < ⊤
      · have h1 : q.1.1 ++ [q.2] ∈ {v : List ℕ | B.birthTime v ω < ⊤} := hiff.mpr hc
        have h2 : q ∈ {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤} := hc
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : q.1.1 ++ [q.2] ∉ {v : List ℕ | B.birthTime v ω < ⊤} := fun h ↦ hc (hiff.mp h)
        have h2 : q ∉ {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤} := hc
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    let bornTerm : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun w ↦
      ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)).indicator g w
    have hborn_all : HasSum bornTerm (∑ w ∈ F.erase [], g w) := by
      have hsum_fin : HasSum (fun w : ↥(F.erase []) ↦ g w.1) (∑ w ∈ F.erase [], g w) := by
        convert (hasSum_fintype fun w : ↥(F.erase []) ↦ g w.1)
        exact (Finset.sum_attach (F.erase []) g).symm
      have hinj : Function.Injective (Subtype.val : ↥(F.erase []) → List ℕ) :=
        Subtype.val_injective
      have h0 : ∀ w : List ℕ, w ∉ Set.range (Subtype.val : ↥(F.erase []) → List ℕ) →
          bornTerm w = 0 := by
        intro w hw
        have hnot : w ∉ ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)) :=
          fun hmem ↦ hw ⟨⟨w, Finset.mem_coe.mp hmem⟩, rfl⟩
        dsimp [bornTerm]; rw [Set.indicator_of_notMem hnot]
      refine (hinj.hasSum_iff h0).mp (hsum_fin.congr_fun fun w ↦ ?_)
      have hmem : w.1 ∈ ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)) :=
        Finset.mem_coe.mpr w.2
      dsimp [bornTerm, Function.comp_def]; rw [Set.indicator_of_mem hmem]
    have hborn_snoc : HasSum (fun q : F × ℕ ↦
        {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F}.indicator (fun q' ↦ g (q'.1.1 ++ [q'.2])) q)
        (∑ w ∈ F.erase [], g w) := by
      have h0 : ∀ w : List ℕ, w ∉ Set.range (fun q : F × ℕ ↦ q.1.1 ++ [q.2]) →
          bornTerm w = 0 := by
        intro w hw
        by_contra hne
        have hw_mem : w ∈ F.erase [] := by
          by_contra hnot
          have hnot' : w ∉ ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)) :=
            fun h ↦ hnot (Finset.mem_coe.mp h)
          exact hne (by dsimp [bornTerm]; rw [Set.indicator_of_notMem hnot'])
        rcases Finset.mem_erase.mp hw_mem with ⟨hw_ne, hw_F⟩
        obtain ⟨hw_fam, hw_le⟩ := (hF w).mp hw_F
        let v := w.dropLast
        let c := w.getLast hw_ne
        have hv_pref : v <+: w := List.dropLast_prefix w
        have hv_eq : v ++ [c] = w := List.dropLast_concat_getLast hw_ne
        have hv_le : B.birthTime v ω ≤ ENNReal.ofReal t :=
          (B.birthTime_mono_of_prefix hv_pref ω).trans hw_le
        have hv_fam : v ∈ B.familyTree ω := by
          rw [mem_familyTree_iff]
          exact lt_of_le_of_lt (B.birthTime_mono_of_prefix hv_pref ω)
            ((B.mem_familyTree_iff).mp hw_fam)
        exact hw ⟨(⟨v, (hF v).mpr ⟨hv_fam, hv_le⟩⟩, c), hv_eq⟩
      refine ((injective_snocPair F).hasSum_iff h0).mpr hborn_all |>.congr_fun fun q ↦ ?_
      dsimp [bornTerm]
      by_cases hmem : q.1.1 ++ [q.2] ∈ F
      · have h1 : q.1.1 ++ [q.2] ∈ ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨by simp, hmem⟩)
        have h2 : q ∈ {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F} := hmem
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : q.1.1 ++ [q.2] ∉ ((F.erase [] : Finset (List ℕ)) : Set (List ℕ)) :=
          fun h ↦ hmem (Finset.mem_erase.mp (Finset.mem_coe.mp h)).2
        have h2 : q ∉ {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F} := hmem
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hsub := hZ_snoc.sub hborn_snoc
    have hsub_eq : (fun q : F × ℕ ↦
        {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤}.indicator
            (fun q' ↦ g (q'.1.1 ++ [q'.2])) q -
          {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F}.indicator (fun q' ↦ g (q'.1.1 ++ [q'.2])) q) =
        fun q : F × ℕ ↦ {w : List ℕ | w ∈ B.comingGeneration t ω}.indicator g
          (q.1.1 ++ [q.2]) := by
      ext ⟨u, c⟩
      obtain ⟨hu_fam, hu_le⟩ := (hF u.1).mp u.2
      have hfin_u : B.birthTime u.1 ω < ⊤ := (B.mem_familyTree_iff).mp hu_fam
      by_cases hc : B.actualDelay u.1 c ω < ⊤
      · have huc_fam : u.1 ++ [c] ∈ B.familyTree ω := by
          rw [mem_familyTree_iff, birthTime_snoc, ENNReal.add_lt_top]; exact ⟨hfin_u, hc⟩
        by_cases hle : B.birthTime (u.1 ++ [c]) ω ≤ ENNReal.ofReal t
        · have hnot : u.1 ++ [c] ∉ {w : List ℕ | w ∈ B.comingGeneration t ω} := by
            rw [Set.mem_ofPred_eq, mem_comingGeneration_snoc_iff]
            rintro ⟨_, _, hgt⟩; exact not_lt_of_ge hle hgt
          have h1 : (u, c) ∈ {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤} := hc
          have h2 : (u, c) ∈ {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F} := (hF _).mpr ⟨huc_fam, hle⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem hnot,
            sub_self]
        · have hgt : ENNReal.ofReal t < B.birthTime (u.1 ++ [c]) ω := not_le.mp hle
          have hmem : u.1 ++ [c] ∈ {w : List ℕ | w ∈ B.comingGeneration t ω} :=
            (B.mem_comingGeneration_snoc_iff t ω u.1 c).mpr ⟨huc_fam, hu_le, hgt⟩
          have h1 : (u, c) ∈ {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤} := hc
          have h2 : (u, c) ∉ {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F} :=
            fun h ↦ hle ((hF _).mp h).2
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hmem,
            sub_zero]
      · have hnot_fam : u.1 ++ [c] ∉ B.familyTree ω := by
          rw [mem_familyTree_iff, birthTime_snoc, ENNReal.add_lt_top]; rintro ⟨_, hc'⟩; exact hc hc'
        have hnot_come : u.1 ++ [c] ∉ {w : List ℕ | w ∈ B.comingGeneration t ω} := by
          rw [Set.mem_ofPred_eq, mem_comingGeneration_snoc_iff]
          rintro ⟨h, _⟩; exact hnot_fam h
        have h1 : (u, c) ∉ {q' : F × ℕ | B.actualDelay q'.1.1 q'.2 ω < ⊤} := hc
        have h2 : (u, c) ∉ {q' : F × ℕ | q'.1.1 ++ [q'.2] ∈ F} :=
          fun h ↦ hnot_fam ((hF _).mp h).1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem hnot_come, sub_zero]
    rw [hsub_eq] at hsub
    have huniq := hcome_snoc.unique hsub
    have hnil_F : [] ∈ F := (hF []).mpr ⟨by simp [mem_familyTree_iff, ENNReal.zero_lt_top], by simp⟩
    have hsplit_F : ∑ w ∈ F, g w = g [] + ∑ w ∈ F.erase [], g w :=
      (Finset.add_sum_erase F g hnil_F).symm
    have hY_sum : (∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
          (B.nodeType u ω) * B.reprodZ lam A u ω) - ∑ w ∈ F.erase [], g w =
        B.nermanInnovationSum lam A t ω := by
      have htsum_Y : (∑' u : List ℕ,
          {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
              (B.nodeType u ω') * B.reprodY lam A u ω') ω) =
          ∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
            (B.nodeType u ω) * B.reprodY lam A u ω := by
        calc (∑' u : List ℕ,
              {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
                (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
                  (B.nodeType u ω') * B.reprodY lam A u ω') ω)
            = ∑ u ∈ F,
                {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
                  (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
                    (B.nodeType u ω') * B.reprodY lam A u ω') ω := by
              refine tsum_eq_sum fun u hu ↦ ?_
              have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
                  B.birthTime u ω' ≤ ENNReal.ofReal t} := (hF u).not.mp hu
              rw [Set.indicator_of_notMem hnot]
          _ = ∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
                (B.nodeType u ω) * B.reprodY lam A u ω := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧
                  B.birthTime u ω' ≤ ENNReal.ofReal t} := (hF u).mp hu
              rw [Set.indicator_of_mem hmem]
      have hY_diff : ∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
            (B.nodeType u ω) * B.reprodY lam A u ω =
          (∑ u ∈ F, kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
            B.reprodZ lam A u ω) - ∑ w ∈ F, g w := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ext r j
        simp [g, reprodY_def, Matrix.mul_sub]
      rw [nermanInnovationSum_def]
      simp only [ht, ↓reduceIte]
      rw [htsum_Y, hY_diff, hsplit_F]
      have hg0 : g [] = kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A := by
        simp [g, B.birthTime_nil, B.nodeType_nil, expMatrix_zero]
      rw [hg0]
      abel
    exact ⟨hMW, by rw [← hMW, huniq, hY_sum]⟩
  · simp [nermanMartingale_def, nermanComingSum_def, nermanInnovationSum_def, ht]

/-- Unconditional summability of the coming-generation series `(2.17)` at any $\omega$ satisfying
finiteness of birth times up to $t \ge 0$ and offspring-integral finiteness. -/
theorem hasSum_nermanComingSum_of_finite (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (ht : 0 ≤ t) (ω : Ω)
    (hlint : ∀ (u : List ℕ) (i j : Fin p) (l m : Fin k),
      ∫⁻ s in Set.Ici (0 : ℝ), ‖expMatrix k lam (-s) l m‖ₑ
        ∂(B.offspringPointProcess u i j ω) < ⊤)
    (hfin : Set.Finite {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t}) :
    HasSum (fun w : List ℕ ↦
      {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime w ω').toReal))
          (B.nodeType w ω') * stackPoleMatrices A) ω)
      (B.nermanComingSum lam A t ω) := by
  have hF : ∀ u : List ℕ, u ∈ hfin.toFinset ↔
      u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t :=
    fun u ↦ hfin.mem_toFinset
  have hMW := (B.nermanMartingale_eq_of_finite lam A t ω hlint hfin).1
  have hcome_snoc := B.hasSum_comingTerm_snocPair lam A t ht ω hlint hF
  rw [hMW] at hcome_snoc
  let g : List ℕ → Matrix (Fin k) (Fin p) ℂ := fun u ↦
    (B.comingGeneration t ω).indicator
      (fun u' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u' ω).toReal))
        (B.nodeType u' ω) * stackPoleMatrices A) u
  have h0 : ∀ u : List ℕ, u ∉ Set.range (fun q : hfin.toFinset × ℕ ↦ q.1.1 ++ [q.2]) →
      g u = 0 := by
    intro u hu
    by_contra hne
    have hu_come : u ∈ B.comingGeneration t ω := by
      by_contra hnot
      exact hne (by dsimp [g]; rw [Set.indicator_of_notMem hnot])
    rw [comingGeneration_def] at hu_come
    rcases hu_come with ⟨v₀, c, rfl, hvc_fam, hv₀_le, _⟩
    have hv₀_fam : v₀ ∈ B.familyTree ω := by
      rw [mem_familyTree_iff]
      exact lt_of_le_of_lt (B.birthTime_mono_of_prefix ⟨[c], rfl⟩ ω)
        ((B.mem_familyTree_iff).mp hvc_fam)
    exact hu ⟨(⟨v₀, (hF v₀).mpr ⟨hv₀_fam, hv₀_le⟩⟩, c), rfl⟩
  have hg : g = fun u : List ℕ ↦
      {ω' : Ω | u ∈ B.comingGeneration t ω'}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
          (B.nodeType u ω') * stackPoleMatrices A) ω := by
    ext u r j
    by_cases h : u ∈ B.comingGeneration t ω
    · have h2 : ω ∈ {ω' : Ω | u ∈ B.comingGeneration t ω'} := h
      dsimp [g]; rw [Set.indicator_of_mem h, Set.indicator_of_mem h2]
    · have h2 : ω ∉ {ω' : Ω | u ∈ B.comingGeneration t ω'} := h
      dsimp [g]; rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
  rw [← hg]
  exact ((injective_snocPair hfin.toFinset).hasSum_iff h0).mp hcome_snoc

/-- **Full-tree $P$-a.s. equivalence of (2.15) and (2.17)** (`arXiv:2507.21887v1`, Theorem 2.1,
Eq. (2.17), line 700). -/
theorem nermanMartingale_ae_eq_nermanComingSum {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    B.nermanMartingale lam A t =ᵐ[P] B.nermanComingSum lam A t := by
  filter_upwards [B.ae_lintegral_offspringPointProcess_lt_top hLaw k hlam,
    B.ae_finite_birthTime_le hLaw hA2 t] with ω hlint hfin
  exact (B.nermanMartingale_eq_of_finite lam A t ω hlint hfin).1

/-- **Full-tree $P$-a.s. equivalence of (2.17) and (4.2)** (`arXiv:2507.21887v1`, Section 4,
Eq. (4.2), line 982). -/
theorem nermanComingSum_ae_eq_nermanInnovationSum {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    B.nermanComingSum lam A t =ᵐ[P] B.nermanInnovationSum lam A t := by
  filter_upwards [B.ae_lintegral_offspringPointProcess_lt_top hLaw k hlam,
    B.ae_finite_birthTime_le hLaw hA2 t] with ω hlint hfin
  exact (B.nermanMartingale_eq_of_finite lam A t ω hlint hfin).2

/-- **Full-tree $P$-a.s. equivalence of (2.15) and (4.2)** (`arXiv:2507.21887v1`, Section 4,
lines 962–983). -/
theorem nermanMartingale_ae_eq_nermanInnovationSum {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    B.nermanMartingale lam A t =ᵐ[P] B.nermanInnovationSum lam A t :=
  (B.nermanMartingale_ae_eq_nermanComingSum hLaw hA2 hlam A t).trans
    (B.nermanComingSum_ae_eq_nermanInnovationSum hLaw hA2 hlam A t)

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
