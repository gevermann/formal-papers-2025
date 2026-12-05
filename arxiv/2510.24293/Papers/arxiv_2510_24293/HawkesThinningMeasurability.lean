module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import PaperLib.Probability.PointProcess.ClarkOcone.Basic
public import Papers.arxiv_2510_24293.HawkesThinning

import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Giry Measurability and Left-Limit History Predictability for Thinned Hawkes Processes

Proves that the Picard thinning iterates `hawkesThinIter`, limit thinned point measure
`hawkesThinnedMeasureCfg`, and configuration-space intensity `hawkesIntensityCfg` are
Giry-measurable, that `hawkesIntensityCfg m f · u` is measurable with respect to the
strict-past history $\sigma$-algebra `productLeftHistory (𝒳 × ℝ) u`, and that any jointly
measurable integrand masked by the Hawkes acceptance subgraph is a predictable configuration
integrand (`IsPredictableConfigIntegrand`) (`arXiv:2510.24293v1`, Section 2.3).

## Main declarations

- `measurable_hawkesIntensityENNOfKernel`, `measurable_hawkesThinIter`,
  `measurable_hawkesThinnedMeasureCfg`, `measurable_hawkesIntensityCfg`:
  Giry and joint measurability of the Picard thinning construction.
- `measurable_productLeftHistory_hawkesIntensityCfg`: left-limit history predictability of
  `hawkesIntensityCfg`.
- `isPredictableConfigIntegrand_hawkesThinned`: predictability of subgraph-masked integrands.

## Source correspondence

`arXiv:2510.24293v1`, Section 2.3 `(2.7)`–`(2.9)`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section ThinningMeasurability

private lemma measurable_eval_finBoolSet {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Finite ι]
    (C : ι → Set (Measure α)) [∀ i, DecidablePred (· ∈ C i)]
    (hC : ∀ i, MeasurableSet (C i))
    (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (F : (ι → Set α) → Set α)
    (hF : ∀ g : ι → Set α, (∀ i, MeasurableSet (g i)) → MeasurableSet (F g)) :
    Measurable (fun μ : Measure α ↦
      μ (F fun i ↦ if μ ∈ C i then A i else ∅)) := by
  have : Fintype (ι → Bool) := Fintype.ofFinite (ι → Bool)
  have hpart (μ : Measure α) :
      μ (F fun i ↦ if μ ∈ C i then A i else ∅) =
        ∑ b : ι → Bool,
          ({ν : Measure α | ∀ i, (ν ∈ C i) ↔ b i = true}).indicator
            (fun ν ↦ ν (F fun i ↦ if b i = true then A i else ∅)) μ := by
    let b₀ : ι → Bool := fun i ↦ decide (μ ∈ C i)
    rw [Finset.sum_eq_single b₀]
    · have hmem : μ ∈ {ν : Measure α | ∀ i, (ν ∈ C i) ↔ b₀ i = true} := fun i ↦ by
        simp [b₀]
      rw [indicator_of_mem hmem]
      congr 2 with i
      simp [b₀]
    · intro b _ hb
      refine indicator_of_notMem
        (f := fun ν : Measure α ↦ ν (F fun i ↦ if b i = true then A i else ∅))
        fun hmem ↦ hb ?_
      ext i
      have hi := hmem i
      dsimp only [b₀]
      cases hb_eq : b i
      · simp only [hb_eq, Bool.false_eq_true, iff_false] at hi
        simp [hi]
      · simp only [hb_eq, iff_true] at hi
        simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ b₀))
  have heq : (fun μ : Measure α ↦ μ (F fun i ↦ if μ ∈ C i then A i else ∅)) =
      fun μ ↦ ∑ b : ι → Bool,
        ({ν : Measure α | ∀ i, (ν ∈ C i) ↔ b i = true}).indicator
          (fun ν ↦ ν (F fun i ↦ if b i = true then A i else ∅)) μ :=
    funext hpart
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  have hFb : MeasurableSet (F fun i ↦ if b i = true then A i else ∅) :=
    hF _ fun i ↦ by split_ifs <;> [exact hA i; exact MeasurableSet.empty]
  have hΩb : MeasurableSet {ν : Measure α | ∀ i, (ν ∈ C i) ↔ b i = true} := by
    have heqΩ : {ν : Measure α | ∀ i, (ν ∈ C i) ↔ b i = true} =
        ⋂ i : ι, if b i = true then C i else (C i)ᶜ := by
      ext ν
      simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun i ↦ ?_
      cases b i <;> simp
    rw [heqΩ]
    exact MeasurableSet.iInter fun i ↦ by cases b i <;> [exact (hC i).compl; exact hC i]
  exact (Measure.measurable_coe hFb).indicator hΩb

private lemma measurable_restrict_cfgDisjointCell {𝒳 : Type*} [MeasurableSpace 𝒳] (k : ℕ) :
    Measurable (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ.restrict (cfgDisjointCell 𝒳 k μ)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let Q_all : ℕ → ℚ := (exists_surjective_nat ℚ).choose
  have hQ_surj : Surjective Q_all := (exists_surjective_nat ℚ).choose_spec
  let box_n (N M n : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) : Set (ℝ × (𝒳 × ℝ)) :=
    ⋃ j ∈ Finset.range (n + 1),
      if (Q_all j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
          μ (Ioo 0 (Q_all j : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)
      then Ioo 0 (Q_all j : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))
      else ∅
  have hbox_measSet (N M n : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) :
      MeasurableSet (box_n N M n μ) := by
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    split_ifs
    · exact measurableSet_Ioo.prod (MeasurableSet.univ.prod measurableSet_Ioc)
    · exact MeasurableSet.empty
  have hbox_mono (N M : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) : Monotone (fun n ↦ box_n N M n μ) :=
    monotone_nat_of_le_succ fun n ↦
      biUnion_subset_biUnion_left (Finset.range_mono (Nat.le_succ (n + 1)))
  have hbox_union (N M : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) :
      (⋃ n : ℕ, box_n N M n μ) = cfgOpenSublevel 𝒳 N M μ := by
    ext p
    rw [cfgOpenSublevel_def]
    simp only [box_n, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨n, j, _, hp⟩
      split_ifs at hp with hq
      · exact ⟨hp.1.1, hp.1.2.le.trans hq.1, hp.2.2.1, hp.2.2.2, Q_all j, hp.1.2, hq.1, hq.2⟩
      · exact False.elim hp
    · rintro ⟨hp1, _, hp2, hp2N, q, hpq, hqN, hqM⟩
      obtain ⟨j, rfl⟩ := hQ_surj q
      refine ⟨j, j, Nat.lt_succ_self j, ?_⟩
      split_ifs with hnot
      · exact ⟨⟨hp1, hpq⟩, trivial, hp2, hp2N⟩
      · exact False.elim (hnot ⟨hqN, hqM⟩)
  have hbox_sub (N M n : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) :
      box_n N M n μ ⊆ cfgOpenSublevel 𝒳 N M μ :=
    (subset_iUnion (fun m ↦ box_n N M m μ) n).trans_eq (hbox_union N M μ)
  let D (n m : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) : Set (ℝ × (𝒳 × ℝ)) :=
    box_n (enumNatProd k).1 (enumNatProd k).2 n μ \
      ⋃ j ∈ Finset.range k, box_n (enumNatProd j).1 (enumNatProd j).2 m μ
  have hD_meas (n m : ℕ) : Measurable (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ (E ∩ D n m μ)) := by
    let ι := Fin (k + 1) × Fin (max n m + 1)
    let C : ι → Set (Measure (ℝ × (𝒳 × ℝ))) := fun ij ↦
      let N := (enumNatProd ij.1.1).1
      let M := (enumNatProd ij.1.1).2
      let q := Q_all ij.2.1
      {μ | (q : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ∧
        μ (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤ ((M : ℕ) : ℝ≥0∞)}
    have hC (ij : ι) : MeasurableSet (C ij) :=
      (MeasurableSet.const _).inter
        (measurableSet_le
          (Measure.measurable_coe
            (measurableSet_Ioo.prod (MeasurableSet.univ.prod measurableSet_Ioc)))
          measurable_const)
    let A : ι → Set (ℝ × (𝒳 × ℝ)) := fun ij ↦
      let N := (enumNatProd ij.1.1).1
      let q := Q_all ij.2.1
      Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))
    have hA (ij : ι) : MeasurableSet (A ij) :=
      measurableSet_Ioo.prod (MeasurableSet.univ.prod measurableSet_Ioc)
    let F : (ι → Set (ℝ × (𝒳 × ℝ))) → Set (ℝ × (𝒳 × ℝ)) := fun g ↦
      E ∩ ((⋃ s ∈ Finset.range (n + 1),
          if hs : s < max n m + 1 then g (⟨k, Nat.lt_succ_self k⟩, ⟨s, hs⟩) else ∅) \
        ⋃ j ∈ Finset.range k, ⋃ s ∈ Finset.range (m + 1),
          if hj : j < k + 1 then
            if hs : s < max n m + 1 then g (⟨j, hj⟩, ⟨s, hs⟩) else ∅
          else ∅)
    have hF (g : ι → Set (ℝ × (𝒳 × ℝ))) (hg : ∀ ij, MeasurableSet (g ij)) :
        MeasurableSet (F g) := by
      refine hE.inter ((Finset.measurableSet_biUnion _ fun s _ ↦ ?_).diff
        (Finset.measurableSet_biUnion _ fun j _ ↦ Finset.measurableSet_biUnion _ fun s _ ↦ ?_))
      · split_ifs with hs
        · exact hg _
        · exact MeasurableSet.empty
      · split_ifs with hj hs
        · exact hg _
        · exact MeasurableSet.empty
        · exact MeasurableSet.empty
    have heq : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ (E ∩ D n m μ)) =
        fun μ ↦ μ (F fun ij ↦ if μ ∈ C ij then A ij else ∅) := by
      ext μ
      congr 1
      have h_top : box_n (enumNatProd k).1 (enumNatProd k).2 n μ =
          ⋃ s ∈ Finset.range (n + 1),
            if hs : s < max n m + 1 then
              (if μ ∈ C (⟨k, Nat.lt_succ_self k⟩, ⟨s, hs⟩)
               then A (⟨k, Nat.lt_succ_self k⟩, ⟨s, hs⟩) else ∅)
            else ∅ := by
        refine iUnion₂_congr fun s hs ↦ ?_
        have hs' : s < max n m + 1 :=
          (Finset.mem_range.mp hs).trans_le (Nat.add_le_add_right (le_max_left n m) 1)
        rw [dite_eq_left hs']
        simp only [C, A, mem_ofPred_eq]
      have h_bot : (⋃ j ∈ Finset.range k, box_n (enumNatProd j).1 (enumNatProd j).2 m μ) =
          ⋃ j ∈ Finset.range k, ⋃ s ∈ Finset.range (m + 1),
            if hj : j < k + 1 then
              if hs : s < max n m + 1 then
                (if μ ∈ C (⟨j, hj⟩, ⟨s, hs⟩) then A (⟨j, hj⟩, ⟨s, hs⟩) else ∅)
              else ∅
            else ∅ := by
        refine iUnion₂_congr fun j hj ↦ iUnion₂_congr fun s hs ↦ ?_
        have hj' : j < k + 1 := (Finset.mem_range.mp hj).trans (Nat.lt_succ_self k)
        have hs' : s < max n m + 1 :=
          (Finset.mem_range.mp hs).trans_le (Nat.add_le_add_right (le_max_right n m) 1)
        rw [dite_eq_left hj', dite_eq_left hs']
        simp only [C, A, mem_ofPred_eq]
      dsimp only [D, F]
      rw [h_top, h_bot]
    rw [heq]
    exact measurable_eval_finBoolSet C hC A hA F hF
  let D_inf (n : ℕ) (μ : Measure (ℝ × (𝒳 × ℝ))) : Set (ℝ × (𝒳 × ℝ)) :=
    box_n (enumNatProd k).1 (enumNatProd k).2 n μ \
      ⋃ j ∈ Finset.range k, cfgOpenSublevel 𝒳 (enumNatProd j).1 (enumNatProd j).2 μ
  have hDinf_meas (n : ℕ) :
      Measurable (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ (E ∩ D_inf n μ)) := by
    have heq : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ (E ∩ D_inf n μ)) =
        fun μ ↦ ⨅ m : ℕ, μ (E ∩ D n m μ) := by
      ext μ
      have hinter_eq : E ∩ D_inf n μ = ⋂ m : ℕ, E ∩ D n m μ := by
        ext p
        simp only [D_inf, D, mem_inter_iff, Set.mem_sdiff, Finset.mem_range, mem_iInter]
        constructor
        · rintro ⟨hpE, hpk, hnot⟩ m
          refine ⟨hpE, hpk, fun hmem ↦ hnot ?_⟩
          rcases mem_iUnion₂.mp hmem with ⟨j, hjk, hpm⟩
          exact mem_iUnion₂.mpr ⟨j, hjk,
            hbox_sub (enumNatProd j).1 (enumNatProd j).2 m μ hpm⟩
        · rintro hall
          refine ⟨(hall 0).1, (hall 0).2.1, fun hmem ↦ ?_⟩
          rcases mem_iUnion₂.mp hmem with ⟨j, hjk, hpj⟩
          rw [← hbox_union] at hpj
          rcases mem_iUnion.mp hpj with ⟨m, hpm⟩
          exact (hall m).2.2 (mem_iUnion₂.mpr ⟨j, hjk, hpm⟩)
      have hanti : Antitone (fun m : ℕ ↦ E ∩ D n m μ) := fun m₁ m₂ hm ↦
        inter_subset_inter_right E (sdiff_subset_sdiff_right
          (iUnion₂_mono fun j _ ↦ hbox_mono _ _ μ hm))
      have hm_meas (m : ℕ) : NullMeasurableSet (E ∩ D n m μ) μ :=
        (hE.inter ((hbox_measSet _ _ n μ).diff
          (Finset.measurableSet_biUnion _ fun j _ ↦ hbox_measSet _ _ m μ))).nullMeasurableSet
      have hfin0 : μ (E ∩ D n 0 μ) ≠ ⊤ := by
        have hsub : E ∩ D n 0 μ ⊆ cfgOpenSublevel 𝒳 (enumNatProd k).1 (enumNatProd k).2 μ :=
          inter_subset_right.trans (sdiff_subset.trans (hbox_sub _ _ n μ))
        exact ((measure_mono hsub).trans (measure_cfgOpenSublevel_le 𝒳 _ _ μ)).trans_lt
          ENNReal.coe_lt_top |>.ne
      rw [hinter_eq, hanti.measure_iInter hm_meas ⟨0, hfin0⟩]
    rw [heq]
    exact Measurable.iInf fun m ↦ hD_meas n m
  have heq_final : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ.restrict (cfgDisjointCell 𝒳 k μ) E) =
      fun μ ↦ ⨆ n : ℕ, μ (E ∩ D_inf n μ) := by
    ext μ
    rw [Measure.restrict_apply hE]
    have hunion_eq : E ∩ cfgDisjointCell 𝒳 k μ = ⋃ n : ℕ, E ∩ D_inf n μ := by
      ext p
      rw [cfgDisjointCell_def]
      simp only [D_inf, mem_inter_iff, Set.mem_sdiff, mem_iUnion, Finset.mem_range]
      rw [← hbox_union]
      simp only [mem_iUnion]
      tauto
    have hmono : Monotone (fun n : ℕ ↦ E ∩ D_inf n μ) := fun n₁ n₂ hn ↦
      inter_subset_inter_right E (sdiff_subset_sdiff_left (hbox_mono _ _ μ hn))
    rw [hunion_eq, hmono.measure_iUnion]
  rw [heq_final]
  exact Measurable.iSup hDinf_meas

private def cfgDisjointCellKernel (𝒳 : Type*) [MeasurableSpace 𝒳] (k : ℕ) :
    Kernel (Measure (ℝ × (𝒳 × ℝ))) (ℝ × (𝒳 × ℝ)) where
  toFun μ := μ.restrict (cfgDisjointCell 𝒳 k μ)
  measurable' := measurable_restrict_cfgDisjointCell k

private instance isFiniteKernel_cfgDisjointCellKernel (𝒳 : Type*) [MeasurableSpace 𝒳] (k : ℕ) :
    IsFiniteKernel (cfgDisjointCellKernel 𝒳 k) := by
  refine ⟨⟨(((enumNatProd k).2 : ℕ) : ℝ≥0), ENNReal.coe_lt_top, fun μ ↦ ?_⟩⟩
  simp only [cfgDisjointCellKernel, Kernel.coe_mk, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact (measure_mono sdiff_subset).trans (measure_cfgOpenSublevel_le 𝒳 _ _ μ)

private def truncCfgKernel (𝒳 : Type*) [MeasurableSpace 𝒳] :
    Kernel (Measure (ℝ × (𝒳 × ℝ))) (ℝ × (𝒳 × ℝ)) :=
  Kernel.sum (cfgDisjointCellKernel 𝒳)

private lemma truncCfgKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure (ℝ × (𝒳 × ℝ))) :
    truncCfgKernel 𝒳 μ = truncCfg μ := rfl

private instance isSFiniteKernel_truncCfgKernel (𝒳 : Type*) [MeasurableSpace 𝒳] :
    IsSFiniteKernel (truncCfgKernel 𝒳) :=
  Kernel.isSFiniteKernel_sum

private lemma setIntegral_eq_toReal_setLIntegral_of_nonneg {α : Type*} [MeasurableSpace α]
    (η : Measure α) {s : Set α} (hs : MeasurableSet s) {g : α → ℝ} (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) :
    ∫ x in s, g x ∂η = (∫⁻ x in s, ENNReal.ofReal (g x) ∂η).toReal := by
  by_cases hi : IntegrableOn g s η
  · have h1 := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg₀)
    rw [← h1, ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hg₀ x)]
  · have htop : (∫⁻ x in s, ENNReal.ofReal (g x) ∂η) = ⊤ := by
      by_contra hne
      apply hi
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ x in s, ‖g x‖ₑ ∂η) = ∫⁻ x in s, ENNReal.ofReal (g x) ∂η :=
        setLIntegral_congr_fun hs fun x _ ↦ Real.eNorm_eq_ofReal (hg₀ x)
      rw [heq]
      exact lt_top_iff_ne_top.mpr hne
    rw [integral_undef hi, htop, ENNReal.toReal_top]

/-- Joint measurability of `(κ a, t) ↦ hawkesIntensityENN m f (κ a) t` for any s-finite
kernel `κ` and jointly measurable `f`. -/
theorem measurable_hawkesIntensityENNOfKernel {α 𝒳 : Type*} [MeasurableSpace α]
    [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (κ : Kernel α (ℝ × 𝒳)) [IsSFiniteKernel κ] :
    Measurable (fun q : α × ℝ ↦ hawkesIntensityENN m f (κ q.1) q.2) := by
  have hmeas_lt : MeasurableSet {q : α × ℝ | q.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  let H : (α × ℝ) → (ℝ × 𝒳) → ℝ≥0∞ := fun q p ↦
    if 0 < p.1 ∧ p.1 < q.2 then ENNReal.ofReal (f (q.2 - p.1, p.2)) else 0
  have hH : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {z : (α × ℝ) × (ℝ × 𝒳) | 0 < z.2.1 ∧ z.2.1 < z.1.2} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_fst))
    exact (ENNReal.measurable_ofReal.comp
      (hf.comp (((measurable_snd.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))).ite hset measurable_const
  have hlint : Measurable (fun q : α × ℝ ↦ ∫⁻ p, H q p ∂(κ q.1)) := by
    have h1 := Measurable.lintegral_kernel_prod_right (κ := Kernel.prodMkRight ℝ κ) hH
    simpa only [Kernel.prodMkRight_apply] using h1
  have heq : (fun q : α × ℝ ↦ hawkesIntensityENN m f (κ q.1) q.2) =
      fun q ↦ if q.2 < 0 then 0 else ENNReal.ofReal m + ∫⁻ p, H q p ∂(κ q.1) := by
    ext ⟨a, t⟩
    by_cases ht : t < 0
    · simp [ht]
    · simp only [hawkesIntensityENN_of_nonneg m f (κ a) (not_lt.mp ht), ht, ↓reduceIte]
      congr 1
      rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
        (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))]
      refine lintegral_congr fun p ↦ ?_
      dsimp only [H, mem_prod, mem_Ioo, mem_univ, and_true]
      by_cases hp : 0 < p.1 ∧ p.1 < t <;> simp [hp]
  rw [heq]
  exact measurable_const.ite hmeas_lt (measurable_const.add hlint)

private def hawkesThinStepKernel {α 𝒳 : Type*} [MeasurableSpace α] [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (G : Kernel α (ℝ × (𝒳 × ℝ))) [IsSFiniteKernel G]
    (ν : Kernel α (ℝ × 𝒳)) [IsSFiniteKernel ν] :
    Kernel α (ℝ × 𝒳) where
  toFun a := hawkesThinStep m f (G a) (ν a)
  measurable' := by
    classical
    have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    refine (Measure.measurable_map _ hproj).comp
      (Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_)
    let K : α → (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun a p ↦
      if p ∈ E ∧ 0 < p.1 ∧ 0 < p.2.2 ∧
        ENNReal.ofReal p.2.2 ≤ hawkesIntensityENN m f (ν a) p.1 then 1 else 0
    have hint_m : Measurable (fun z : α × (ℝ × (𝒳 × ℝ)) ↦
        hawkesIntensityENN m f (ν z.1) z.2.1) :=
      (measurable_hawkesIntensityENNOfKernel m hf ν).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hK : Measurable (Function.uncurry K) := by
      have hset : MeasurableSet {z : α × (ℝ × (𝒳 × ℝ)) | z.2 ∈ E ∧ 0 < z.2.1 ∧ 0 < z.2.2.2 ∧
          ENNReal.ofReal z.2.2.2 ≤ hawkesIntensityENN m f (ν z.1) z.2.1} :=
        (measurable_snd hE).inter
          ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
            ((measurableSet_lt measurable_const
                (measurable_snd.comp (measurable_snd.comp measurable_snd))).inter
              (measurableSet_le
                (ENNReal.measurable_ofReal.comp
                  (measurable_snd.comp (measurable_snd.comp measurable_snd))) hint_m)))
      exact measurable_const.ite hset measurable_const
    have heq : (fun a ↦ ((G a).restrict (hawkesAcceptSet m f (ν a))) E) =
        fun a ↦ ∫⁻ p, K a p ∂(G a) := by
      ext a
      rw [Measure.restrict_apply hE, ← lintegral_indicator_one (hE.inter _)]
      · refine lintegral_congr fun p ↦ ?_
        rw [hawkesAcceptSet_def]
        dsimp only [K, mem_inter_iff, mem_ofPred_eq]
        split_ifs <;> simp_all
      · exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
            (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
              ((measurable_hawkesIntensityENNOfKernel m hf ν).comp
                (measurable_const.prodMk measurable_fst))))
    rw [heq]
    exact Measurable.lintegral_kernel_prod_right hK

private instance isSFiniteKernel_hawkesThinStepKernel {α 𝒳 : Type*} [MeasurableSpace α]
    [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (G : Kernel α (ℝ × (𝒳 × ℝ))) [IsSFiniteKernel G]
    (ν : Kernel α (ℝ × 𝒳)) [IsSFiniteKernel ν] :
    IsSFiniteKernel (hawkesThinStepKernel m hf G ν) := by
  have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let pieceStep (n : ℕ) : Kernel α (ℝ × 𝒳) :=
    hawkesThinStepKernel m hf (Kernel.seq G n) ν
  have hfin_piece (n : ℕ) : IsFiniteKernel (pieceStep n) := by
    refine ⟨⟨(Kernel.seq G n).bound, (Kernel.seq G n).bound_lt_top, fun a ↦ ?_⟩⟩
    change hawkesThinStep m f ((Kernel.seq G n) a) (ν a) univ ≤ (Kernel.seq G n).bound
    rw [hawkesThinStep_def, Measure.map_apply hproj MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans ((Kernel.seq G n).measure_le_bound a univ)
  have hsum : hawkesThinStepKernel m hf G ν = Kernel.sum pieceStep := by
    ext a E hE
    rw [Kernel.sum_apply' _ a hE]
    change hawkesThinStep m f (G a) (ν a) E = ∑' n, hawkesThinStep m f ((Kernel.seq G n) a) (ν a) E
    rw [hawkesThinStep_def, Measure.map_apply hproj hE,
      Measure.restrict_apply (hproj hE),
      ← Kernel.measure_sum_seq G a,
      Measure.sum_apply _ ((hproj hE).inter _)]
    · refine tsum_congr fun n ↦ ?_
      rw [hawkesThinStep_def, Measure.map_apply hproj hE, Measure.restrict_apply (hproj hE)]
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
          (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
            ((measurable_hawkesIntensityENNOfKernel m hf ν).comp
              (measurable_const.prodMk measurable_fst))))
  rw [hsum]
  exact Kernel.isSFiniteKernel_sum

private def hawkesThinIterKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) :
    ℕ → {κ : Kernel (Measure (ℝ × (𝒳 × ℝ))) (ℝ × 𝒳) // IsSFiniteKernel κ}
  | 0 => ⟨0, inferInstance⟩
  | k + 1 =>
      let prev := hawkesThinIterKernel m hf k
      have := prev.2
      ⟨hawkesThinStepKernel m hf (truncCfgKernel 𝒳) prev.1, inferInstance⟩

private lemma hawkesThinIterKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) (μ : Measure (ℝ × (𝒳 × ℝ))) :
    ∀ k : ℕ, (hawkesThinIterKernel m hf k).1 μ = hawkesThinIter m f μ k
  | 0 => rfl
  | k + 1 => by
      change hawkesThinStep m f (truncCfgKernel 𝒳 μ) ((hawkesThinIterKernel m hf k).1 μ) =
        hawkesThinStep m f (truncCfg μ) (hawkesThinIter m f μ k)
      rw [hawkesThinIterKernel_apply m hf μ k, truncCfgKernel_apply]

/-- Every Picard thinning iterate `hawkesThinIter m f μ k` is `SFinite`. -/
theorem sFinite_hawkesThinIter {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) (μ : Measure (ℝ × (𝒳 × ℝ))) (k : ℕ) :
    SFinite (hawkesThinIter m f μ k) := by
  have := (hawkesThinIterKernel m hf k).2
  rw [← hawkesThinIterKernel_apply m hf μ k]
  infer_instance

/-- Joint measurability of `(μ, t) ↦ hawkesIntensityENN m f (hawkesThinIter m f μ k) t`. -/
theorem measurable_hawkesIntensityENN_hawkesThinIter {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (fun z : Measure (ℝ × (𝒳 × ℝ)) × ℝ ↦
      hawkesIntensityENN m f (hawkesThinIter m f z.1 k) z.2) := by
  have := (hawkesThinIterKernel m hf k).2
  have hm := measurable_hawkesIntensityENNOfKernel m hf (hawkesThinIterKernel m hf k).1
  simpa only [hawkesThinIterKernel_apply] using hm

/-- Giry measurability of each Picard thinning iterate `μ ↦ hawkesThinIter m f μ k`. -/
theorem measurable_hawkesThinIter {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) (k : ℕ) :
    Measurable (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ hawkesThinIter m f μ k) := by
  have heq : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ hawkesThinIter m f μ k) =
      (hawkesThinIterKernel m hf k).1 := by
    ext μ E hE
    exact congrArg (fun η : Measure (ℝ × 𝒳) ↦ η E) (hawkesThinIterKernel_apply m hf μ k).symm
  rw [heq]
  exact (hawkesThinIterKernel m hf k).1.measurable

/-- Giry measurability of `hawkesThinnedMeasureCfg m f`. -/
theorem measurable_hawkesThinnedMeasureCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) :
    Measurable (hawkesThinnedMeasureCfg m f) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heq : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ hawkesThinnedMeasureCfg m f μ E) =
      fun μ ↦ ⨆ k : ℕ, hawkesThinIter m f μ k E := by
    ext μ; exact hawkesThinnedMeasureCfg_apply m f μ hE
  rw [heq]
  exact Measurable.iSup fun k ↦
    (Measure.measurable_coe hE).comp (measurable_hawkesThinIter m hf k)

/-- Joint measurability of `(μ, t) ↦ hawkesIntensityCfg m f μ t`. -/
theorem measurable_hawkesIntensityCfg {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ}
    (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x)) :
    Measurable (fun q : Measure (ℝ × (𝒳 × ℝ)) × ℝ ↦ hawkesIntensityCfg m f q.1 q.2) := by
  have hmeas_lt : MeasurableSet {q : Measure (ℝ × (𝒳 × ℝ)) × ℝ | q.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  let stepTerm (k : ℕ) (q : Measure (ℝ × (𝒳 × ℝ)) × ℝ) : ℝ≥0∞ :=
    ∫⁻ p in Ioo 0 q.2 ×ˢ univ, ENNReal.ofReal (f (q.2 - p.1, p.2))
      ∂(hawkesThinIter m f q.1 k)
  have hstep_meas (k : ℕ) : Measurable (stepTerm k) := by
    have hk := (hawkesThinIterKernel m hf k).2
    have heq_k : stepTerm k = fun q ↦
        ∫⁻ p in Ioo 0 q.2 ×ˢ univ, ENNReal.ofReal (f (q.2 - p.1, p.2))
          ∂((hawkesThinIterKernel m hf k).1 q.1) := by
      ext q; simp only [stepTerm, hawkesThinIterKernel_apply]
    rw [heq_k]
    let G : (Measure (ℝ × (𝒳 × ℝ)) × ℝ) → (ℝ × 𝒳) → ℝ≥0∞ := fun q p ↦
      if 0 < p.1 ∧ p.1 < q.2 then ENNReal.ofReal (f (q.2 - p.1, p.2)) else 0
    have hG : Measurable (Function.uncurry G) := by
      have hset : MeasurableSet
          {z : (Measure (ℝ × (𝒳 × ℝ)) × ℝ) × (ℝ × 𝒳) | 0 < z.2.1 ∧ z.2.1 < z.1.2} :=
        (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_fst))
      exact (ENNReal.measurable_ofReal.comp
        (hf.comp (((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))).ite hset measurable_const
    have hcongr : (fun q ↦ ∫⁻ p in Ioo 0 q.2 ×ˢ univ, ENNReal.ofReal (f (q.2 - p.1, p.2))
          ∂((hawkesThinIterKernel m hf k).1 q.1)) =
        fun q ↦ ∫⁻ p, G q p ∂(Kernel.prodMkRight ℝ (hawkesThinIterKernel m hf k).1 q) := by
      ext ⟨μ, t⟩
      rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
        (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))]
      refine lintegral_congr fun p ↦ ?_
      dsimp only [G, Kernel.prodMkRight_apply, mem_prod, mem_Ioo, mem_univ, and_true]
      by_cases hp : 0 < p.1 ∧ p.1 < t <;> simp [hp]
    rw [hcongr]
    exact Measurable.lintegral_kernel_prod_right hG
  have heq : (fun q : Measure (ℝ × (𝒳 × ℝ)) × ℝ ↦ hawkesIntensityCfg m f q.1 q.2) =
      fun q ↦ if q.2 < 0 then 0 else m + (⨆ k : ℕ, stepTerm k q).toReal := by
    ext ⟨μ, t⟩
    by_cases ht : t < 0
    · simp [hawkesIntensityCfg_def, ht]
    · have ht0 : 0 ≤ t := not_lt.mp ht
      rw [hawkesIntensityCfg_def, hawkesIntensityOfMeasure_of_nonneg m f _ ht0]
      simp only [ht, ↓reduceIte]
      congr 1
      let g : ℝ × 𝒳 → ℝ≥0∞ :=
        (Ioo 0 t ×ˢ (univ : Set 𝒳)).indicator (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))
      have hg : Measurable g :=
        (ENNReal.measurable_ofReal.comp
          (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator
          (measurableSet_Ioo.prod MeasurableSet.univ)
      rw [setIntegral_eq_toReal_setLIntegral_of_nonneg (hawkesThinnedMeasureCfg m f μ)
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (by fun_prop : Measurable fun p : ℝ × 𝒳 ↦ f (t - p.1, p.2))
        (fun p ↦ hf₀ (t - p.1) p.2),
        ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
          (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))]
      change (∫⁻ p, g p ∂(hawkesThinnedMeasureCfg m f μ)).toReal =
        (⨆ k : ℕ, stepTerm k (μ, t)).toReal
      congr 1
      rw [lintegral_eq_iSup_eapprox_lintegral hg]
      have hterm_eapprox (k : ℕ) : stepTerm k (μ, t) =
          ⨆ n : ℕ, (SimpleFunc.eapprox g n).lintegral (hawkesThinIter m f μ k) := by
        dsimp only [stepTerm]
        rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
          (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))]
        exact lintegral_eq_iSup_eapprox_lintegral hg
      simp_rw [hterm_eapprox]
      rw [iSup_comm]
      refine iSup_congr fun n ↦ ?_
      simp only [SimpleFunc.lintegral, hawkesThinnedMeasureCfg_apply m f μ
        ((SimpleFunc.eapprox g n).measurableSet_preimage _), ENNReal.mul_iSup]
      have hsum_eq (a : ℝ≥0∞ → ℝ≥0∞) :
          (∑ c ∈ (SimpleFunc.eapprox g n).range, c * a c) =
            ∫⁻ c, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
              (fun c ↦ c * a c) c ∂Measure.count := by
        rw [lintegral_count, tsum_eq_sum (s := (SimpleFunc.eapprox g n).range)]
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [indicator_of_mem (Finset.mem_coe.mpr hc)]
        · intro c hc
          rw [indicator_of_notMem (by simpa using hc)]
      have hlhs : (∑ c ∈ (SimpleFunc.eapprox g n).range,
          ⨆ i, c * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) =
          ∑ c ∈ (SimpleFunc.eapprox g n).range,
            c * ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c}) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [ENNReal.mul_iSup]
      rw [hlhs, hsum_eq (fun c ↦ ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c}))]
      simp_rw [hsum_eq]
      have hcomm_ind :
          (∫⁻ c, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
            (fun c ↦ c * ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) c
            ∂Measure.count) =
          ∫⁻ c, ⨆ i, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
            (fun c ↦ c * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) c
            ∂Measure.count := by
        refine lintegral_congr fun c ↦ ?_
        by_cases hc : c ∈ ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞)
        · rw [indicator_of_mem hc, ENNReal.mul_iSup]
          exact iSup_congr fun i ↦ (indicator_of_mem hc
            (fun x ↦ x * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {x}))).symm
        · rw [indicator_of_notMem hc]
          symm
          simp only [ENNReal.iSup_eq_zero]
          intro i
          rw [indicator_of_notMem hc]
      rw [hcomm_ind]
      have hind_sum (i : ℕ) (c : ℝ≥0∞) :
          ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
            (fun x ↦ x * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {x})) c =
            ∑ d ∈ (SimpleFunc.eapprox g n).range,
              ({d} : Set ℝ≥0∞).indicator
                (fun _ ↦ d * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {d})) c := by
        by_cases hc : c ∈ ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞)
        · rw [indicator_of_mem hc, Finset.sum_eq_single c]
          · simp
          · intro d _ hdc
            rw [indicator_of_notMem (by simp [Ne.symm hdc])]
          · intro hnot
            exact False.elim (hnot (Finset.mem_coe.mp hc))
        · rw [indicator_of_notMem hc]
          symm
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          have hdc : c ≠ d := fun h ↦ hc (h ▸ Finset.mem_coe.mpr hd)
          rw [indicator_of_notMem (by simp [hdc])]
      simp_rw [hind_sum]
      refine lintegral_iSup
        (f := fun i c ↦ ∑ d ∈ (SimpleFunc.eapprox g n).range,
          ({d} : Set ℝ≥0∞).indicator
            (fun _ ↦ d * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {d})) c)
        (fun i ↦ Finset.measurable_sum _ fun d _ ↦
          measurable_const.indicator (measurableSet_singleton d))
        fun i j hij c ↦ Finset.sum_le_sum fun d _ ↦ ?_
      by_cases hcd : c = d
      · subst hcd
        simp only [mem_singleton_iff, indicator_of_mem]
        have hmon := monotone_hawkesThinIter m f μ hij ((SimpleFunc.eapprox g n) ⁻¹' {c})
        gcongr
      · simp [hcd]
  rw [heq]
  exact measurable_const.ite hmeas_lt
    (measurable_const.add (Measurable.iSup hstep_meas).ennreal_toReal)

private lemma cfgOpenSublevel_inter_Iic_congr {𝒳 : Type*} [MeasurableSpace 𝒳] (N M : ℕ)
    (μ : Measure (ℝ × (𝒳 × ℝ))) {r q₀ : ℝ} (hrq : r < q₀) :
    cfgOpenSublevel 𝒳 N M μ ∩ (Iic r ×ˢ univ) =
      cfgOpenSublevel 𝒳 N M (μ.restrict (Iic q₀ ×ˢ univ)) ∩ (Iic r ×ˢ univ) := by
  obtain ⟨q_mid, hr_qmid, hqmid_q₀⟩ := exists_rat_btwn hrq
  ext p
  rw [cfgOpenSublevel_def, cfgOpenSublevel_def]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Iic, mem_univ, and_true]
  constructor
  · rintro ⟨⟨hp1, hp1N, hp2, hp2N, q, hpq, hqN, hqM⟩, hpr⟩
    let q' : ℚ := min q q_mid
    have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast min_le_left q q_mid
    have hp_q' : p.1 < (q' : ℝ) := by
      dsimp only [q']
      push_cast
      exact lt_min hpq (hpr.trans_lt hr_qmid)
    have hq'_N : (q' : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := hq'_le_q.trans hqN
    have hq'_q₀ : (q' : ℝ) ≤ q₀ :=
      (by exact_mod_cast min_le_right q q_mid : (q' : ℝ) ≤ (q_mid : ℝ)).trans hqmid_q₀.le
    refine ⟨⟨hp1, hp1N, hp2, hp2N, q', hp_q', hq'_N, ?_⟩, hpr⟩
    have hsub : Ioo 0 (q' : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) ⊆
        (Iic q₀ ×ˢ (univ : Set (𝒳 × ℝ))) :=
      Set.prod_mono
        (Set.Subset.trans (fun _ hx ↦ le_of_lt hx.2) (Iic_subset_Iic.mpr hq'_q₀))
        (subset_univ _)
    rw [Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ),
      inter_eq_left.mpr hsub]
    exact (measure_mono (Set.prod_mono (Ioo_subset_Ioo_right hq'_le_q) Subset.rfl)).trans hqM
  · rintro ⟨⟨hp1, hp1N, hp2, hp2N, q, hpq, hqN, hqM⟩, hpr⟩
    let q' : ℚ := min q q_mid
    have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast min_le_left q q_mid
    have hp_q' : p.1 < (q' : ℝ) := by
      dsimp only [q']
      push_cast
      exact lt_min hpq (hpr.trans_lt hr_qmid)
    have hq'_N : (q' : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := hq'_le_q.trans hqN
    have hq'_q₀ : (q' : ℝ) ≤ q₀ :=
      (by exact_mod_cast min_le_right q q_mid : (q' : ℝ) ≤ (q_mid : ℝ)).trans hqmid_q₀.le
    refine ⟨⟨hp1, hp1N, hp2, hp2N, q', hp_q', hq'_N, ?_⟩, hpr⟩
    have hsub : Ioo 0 (q' : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ)) ⊆
        (Iic q₀ ×ˢ (univ : Set (𝒳 × ℝ))) :=
      Set.prod_mono
        (Set.Subset.trans (fun _ hx ↦ le_of_lt hx.2) (Iic_subset_Iic.mpr hq'_q₀))
        (subset_univ _)
    have hmono : (μ.restrict (Iic q₀ ×ˢ univ))
        (Ioo 0 (q' : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) ≤
        (μ.restrict (Iic q₀ ×ˢ univ))
        (Ioo 0 (q : ℝ) ×ˢ (univ ×ˢ Ioc 0 ((N + 1 : ℕ) : ℝ))) :=
      measure_mono (Set.prod_mono (Ioo_subset_Ioo_right hq'_le_q) Subset.rfl)
    rw [Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ),
      inter_eq_left.mpr hsub] at hmono
    exact hmono.trans hqM

private lemma truncCfg_restrict_Iic_of_lt {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure (ℝ × (𝒳 × ℝ))) {r q₀ : ℝ} (hrq : r < q₀) :
    (truncCfg μ).restrict (Iic r ×ˢ univ) =
      (truncCfg (μ.restrict (Iic q₀ ×ˢ univ))).restrict (Iic r ×ˢ univ) := by
  have hcell_inter (k : ℕ) :
      cfgDisjointCell 𝒳 k μ ∩ (Iic r ×ˢ univ) =
        cfgDisjointCell 𝒳 k (μ.restrict (Iic q₀ ×ˢ univ)) ∩ (Iic r ×ˢ univ) := by
    rw [cfgDisjointCell_def, cfgDisjointCell_def]
    have hbiU (ν : Measure (ℝ × (𝒳 × ℝ))) :
        (⋃ j ∈ Finset.range k, cfgOpenSublevel 𝒳 (enumNatProd j).1 (enumNatProd j).2 ν) ∩
            (Iic r ×ˢ univ) =
          ⋃ j ∈ Finset.range k,
            (cfgOpenSublevel 𝒳 (enumNatProd j).1 (enumNatProd j).2 ν ∩ (Iic r ×ˢ univ)) := by
      ext p
      simp only [mem_inter_iff, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨j, hj, hp⟩, hpr⟩ ↦ ⟨j, hj, hp, hpr⟩, fun ⟨j, hj, hp, hpr⟩ ↦ ⟨⟨j, hj, hp⟩, hpr⟩⟩
    have hdiff_inter (X Y I : Set (ℝ × (𝒳 × ℝ))) : (X ∩ I) \ Y = (X ∩ I) \ (Y ∩ I) := by
      ext p; simp; tauto
    rw [sdiff_inter_right_comm, sdiff_inter_right_comm,
      cfgOpenSublevel_inter_Iic_congr _ _ μ hrq]
    conv_lhs => rw [hdiff_inter]
    conv_rhs => rw [hdiff_inter]
    rw [hbiU, hbiU]
    refine congrArg (sdiff _) (iUnion₂_congr fun j _ ↦ ?_)
    exact cfgOpenSublevel_inter_Iic_congr _ _ μ hrq
  ext E hE
  have hEI : MeasurableSet (E ∩ (Iic r ×ˢ (univ : Set (𝒳 × ℝ)))) :=
    hE.inter (measurableSet_Iic.prod MeasurableSet.univ)
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE, truncCfg_def, truncCfg_def,
    Measure.sum_apply _ hEI, Measure.sum_apply _ hEI]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.restrict_apply hEI, Measure.restrict_apply hEI,
    Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ)]
  have hinter1 : E ∩ (Iic r ×ˢ univ) ∩ cfgDisjointCell 𝒳 k μ =
      E ∩ (cfgDisjointCell 𝒳 k μ ∩ (Iic r ×ˢ univ)) := by ext p; simp; tauto
  have hinter2 : E ∩ (Iic r ×ˢ univ) ∩
      cfgDisjointCell 𝒳 k (μ.restrict (Iic q₀ ×ˢ univ)) ∩ (Iic q₀ ×ˢ univ) =
      E ∩ (cfgDisjointCell 𝒳 k (μ.restrict (Iic q₀ ×ˢ univ)) ∩ (Iic r ×ˢ univ)) := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Iic, mem_univ, and_true]
    exact ⟨fun h ↦ ⟨h.1.1.1, h.1.2, h.1.1.2⟩, fun h ↦ ⟨⟨⟨h.1, h.2.2⟩, h.2.1⟩, h.2.2.trans hrq.le⟩⟩
  rw [hinter1, hinter2, hcell_inter k]

private lemma hawkesThinStep_restrict_Iic {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (μ : Measure (ℝ × (𝒳 × ℝ))) (ν : Measure (ℝ × 𝒳)) (r : ℝ) :
    (hawkesThinStep m f μ ν).restrict (Iic r ×ˢ univ) =
      (hawkesThinStep m f (μ.restrict (Iic r ×ˢ univ))
        (ν.restrict (Iic r ×ˢ univ))).restrict (Iic r ×ˢ univ) := by
  let proj : ℝ × (𝒳 × ℝ) → ℝ × 𝒳 := fun p ↦ (p.1, p.2.1)
  have hproj : Measurable proj := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpre : proj ⁻¹' (Iic r ×ˢ (univ : Set 𝒳)) = Iic r ×ˢ (univ : Set (𝒳 × ℝ)) := by
    ext p; simp [proj]
  ext E hE
  have hEI : MeasurableSet (E ∩ (Iic r ×ˢ (univ : Set 𝒳))) :=
    hE.inter (measurableSet_Iic.prod MeasurableSet.univ)
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
    hawkesThinStep_def, hawkesThinStep_def,
    Measure.map_apply hproj hEI, Measure.map_apply hproj hEI,
    Measure.restrict_apply (hproj hEI), Measure.restrict_apply (hproj hEI),
    Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ)]
  congr 1
  ext p
  rw [hawkesAcceptSet_def, hawkesAcceptSet_def]
  simp only [proj, preimage_inter, hpre, mem_inter_iff, mem_prod, mem_Iic, mem_univ, and_true,
    mem_ofPred_eq]
  refine ⟨fun ⟨⟨hpE, hpr⟩, hp0, hpz0, hpz⟩ ↦ ?_, fun ⟨⟨⟨hpE, hpr⟩, hp0, hpz0, hpz⟩, _⟩ ↦ ?_⟩
  · have hIoo : (ν.restrict (Iic r ×ˢ univ)).restrict (Ioo 0 p.1 ×ˢ univ) =
        ν.restrict (Ioo 0 p.1 ×ˢ univ) := by
      rw [Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, inter_univ,
        inter_eq_left.mpr ((show Ioo (0 : ℝ) p.1 ⊆ Iic p.1 from fun _ hx ↦ le_of_lt hx.2).trans
          (Iic_subset_Iic.mpr hpr))]
    rw [← hawkesIntensityENN_eq_of_restrict_Ioo m f hIoo] at hpz
    exact ⟨⟨⟨hpE, hpr⟩, hp0, hpz0, hpz⟩, hpr⟩
  · have hIoo : (ν.restrict (Iic r ×ˢ univ)).restrict (Ioo 0 p.1 ×ˢ univ) =
        ν.restrict (Ioo 0 p.1 ×ˢ univ) := by
      rw [Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.prod_inter_prod, inter_univ,
        inter_eq_left.mpr ((show Ioo (0 : ℝ) p.1 ⊆ Iic p.1 from fun _ hx ↦ le_of_lt hx.2).trans
          (Iic_subset_Iic.mpr hpr))]
    rw [hawkesIntensityENN_eq_of_restrict_Ioo m f hIoo] at hpz
    exact ⟨⟨hpE, hpr⟩, hp0, hpz0, hpz⟩

private lemma hawkesThinIter_restrict_Iic_of_lt {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (μ : Measure (ℝ × (𝒳 × ℝ))) {r q₀ : ℝ} (hrq : r < q₀) :
    ∀ k : ℕ, (hawkesThinIter m f μ k).restrict (Iic r ×ˢ univ) =
      (hawkesThinIter m f (μ.restrict (Iic q₀ ×ˢ univ)) k).restrict (Iic r ×ˢ univ)
  | 0 => by simp [hawkesThinIter]
  | k + 1 => by
      simp only [hawkesThinIter]
      rw [hawkesThinStep_restrict_Iic m f (truncCfg μ) (hawkesThinIter m f μ k) r,
        truncCfg_restrict_Iic_of_lt μ hrq,
        hawkesThinIter_restrict_Iic_of_lt m f μ hrq k,
        ← hawkesThinStep_restrict_Iic m f (truncCfg (μ.restrict (Iic q₀ ×ˢ univ)))
          (hawkesThinIter m f (μ.restrict (Iic q₀ ×ˢ univ)) k) r]

/-- Adding a configuration atom `p` at time `p.1` leaves the $k$-th Picard intensity
`hawkesIntensityENN m f (hawkesThinIter m f · k) p.1` at time `p.1` unchanged. -/
theorem hawkesIntensityENN_hawkesThinIter_add_dirac {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (μ : Measure (ℝ × (𝒳 × ℝ))) (p : ℝ × (𝒳 × ℝ)) (k : ℕ) :
    hawkesIntensityENN m f (hawkesThinIter m f (μ + Measure.dirac p) k) p.1 =
      hawkesIntensityENN m f (hawkesThinIter m f μ k) p.1 := by
  by_cases hp : p.1 ≤ 0
  · rcases lt_or_eq_of_le hp with hlt | heq
    · simp [hlt]
    · rw [heq]; simp
  · have hp_pos : 0 < p.1 := lt_of_not_ge hp
    let r : ℕ → ℝ := fun n ↦ p.1 - p.1 / ((n : ℝ) + 2)
    let q₀ : ℕ → ℝ := fun n ↦ p.1 - p.1 / ((n : ℝ) + 3)
    have hr_q₀ (n : ℕ) : r n < q₀ n := by
      dsimp only [r, q₀]
      have h1 : p.1 / ((n : ℝ) + 3) < p.1 / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_left hp_pos (by positivity) (by linarith)
      linarith
    have hq₀_lt (n : ℕ) : q₀ n < p.1 := by
      dsimp only [q₀]
      have : 0 < p.1 / ((n : ℝ) + 3) := by positivity
      linarith
    have hr_lt (n : ℕ) : r n < p.1 := (hr_q₀ n).trans (hq₀_lt n)
    have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
      dsimp only [r]
      have h1 : p.1 / ((n + 1 : ℕ) + 2 : ℝ) ≤ p.1 / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left hp_pos.le (by positivity) (by push_cast; linarith)
      linarith
    have hunion : Ioo 0 p.1 = ⋃ n : ℕ, Ioo 0 (r n) := by
      ext x
      simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨hx0, hxp⟩ ↦ ?_, fun ⟨n, hx0, hxr⟩ ↦ ⟨hx0, hxr.trans (hr_lt n)⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (p.1 / (p.1 - x))
      refine ⟨n, hx0, ?_⟩
      dsimp only [r]
      have hsub : 0 < p.1 - x := sub_pos.mpr hxp
      have h1 : p.1 / ((n : ℝ) + 2) < p.1 - x := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : p.1 < (n : ℝ) * (p.1 - x) := (div_lt_iff₀ hsub).mp hn
        nlinarith
      linarith
    have hrest_dirac (n : ℕ) :
        (μ + Measure.dirac p).restrict (Iic (q₀ n) ×ˢ univ) =
          μ.restrict (Iic (q₀ n) ×ˢ univ) := by
      rw [Measure.restrict_add]
      have h0 : (Measure.dirac p).restrict (Iic (q₀ n) ×ˢ univ) = 0 := by
        rw [Measure.restrict_eq_zero]
        have hnot : p ∉ Iic (q₀ n) ×ˢ (univ : Set (𝒳 × ℝ)) := fun h ↦
          not_le_of_gt (hq₀_lt n) h.1
        rw [Measure.dirac_apply' _ (measurableSet_Iic.prod MeasurableSet.univ),
          indicator_of_notMem hnot]
      rw [h0, add_zero]
    have hiter_eq (n : ℕ) :
        (hawkesThinIter m f (μ + Measure.dirac p) k).restrict (Ioo 0 (r n) ×ˢ univ) =
          (hawkesThinIter m f μ k).restrict (Ioo 0 (r n) ×ˢ univ) := by
      have hsub : Ioo 0 (r n) ×ˢ (univ : Set 𝒳) ⊆ Iic (r n) ×ˢ univ :=
        Set.prod_mono (fun _ hx ↦ le_of_lt hx.2) Subset.rfl
      rw [← Measure.restrict_restrict_of_subset hsub,
        hawkesThinIter_restrict_Iic_of_lt m f (μ + Measure.dirac p) (hr_q₀ n) k,
        hrest_dirac n,
        ← hawkesThinIter_restrict_Iic_of_lt m f μ (hr_q₀ n) k,
        Measure.restrict_restrict_of_subset hsub]
    have hstep (η : Measure (ℝ × 𝒳)) :
        (∫⁻ q in Ioo 0 p.1 ×ˢ univ, ENNReal.ofReal (f (p.1 - q.1, q.2)) ∂η) =
          ⨆ n : ℕ, ∫⁻ q in Ioo 0 (r n) ×ˢ univ, ENNReal.ofReal (f (p.1 - q.1, q.2)) ∂η := by
      have hprod_union : Ioo 0 p.1 ×ˢ (univ : Set 𝒳) = ⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳) := by
        rw [hunion, iUnion_prod_const]
      rw [hprod_union, ← lintegral_indicator (MeasurableSet.iUnion fun n ↦
        measurableSet_Ioo.prod MeasurableSet.univ) (fun q ↦ ENNReal.ofReal (f (p.1 - q.1, q.2)))]
      have hind_sup : (⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
          (fun q ↦ ENNReal.ofReal (f (p.1 - q.1, q.2))) =
          ⨆ n : ℕ, (Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
            (fun q ↦ ENNReal.ofReal (f (p.1 - q.1, q.2))) := by
        ext q
        simp only [iSup_apply]
        by_cases hq : q ∈ ⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳)
        · rw [indicator_of_mem hq]
          obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hq
          refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
          · exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
          · by_cases hqn : q ∈ Ioo 0 (r n) ×ˢ (univ : Set 𝒳)
            · rw [indicator_of_mem hqn]
            · rw [indicator_of_notMem hqn]; exact zero_le
        · rw [indicator_of_notMem hq]
          symm
          simp only [ENNReal.iSup_eq_zero]
          intro n
          have hqn : q ∉ Ioo 0 (r n) ×ˢ (univ : Set 𝒳) := fun h ↦ hq (mem_iUnion.mpr ⟨n, h⟩)
          rw [indicator_of_notMem hqn]
      rw [hind_sup]
      simp only [iSup_apply]
      rw [lintegral_iSup
        (f := fun n q ↦ (Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
          (fun z ↦ ENNReal.ofReal (f (p.1 - z.1, z.2))) q)
        (fun n ↦ (ENNReal.measurable_ofReal.comp
          (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator
          (measurableSet_Ioo.prod MeasurableSet.univ))
        (fun i j hij q ↦ indicator_le_indicator_of_subset
          (Set.prod_mono (Ioo_subset_Ioo_right (hr_mono hij)) Subset.rfl)
          (fun _ ↦ zero_le) q)]
      refine iSup_congr fun n ↦ ?_
      rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
        (fun q ↦ ENNReal.ofReal (f (p.1 - q.1, q.2)))]
    rw [hawkesIntensityENN_of_nonneg m f _ hp_pos.le, hawkesIntensityENN_of_nonneg m f _ hp_pos.le,
      hstep, hstep]
    congr 1
    refine iSup_congr fun n ↦ ?_
    rw [hiter_eq n]

private lemma hawkesThinnedMeasureCfg_restrict_Iic_of_lt {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    (f : ℝ × 𝒳 → ℝ) (μ : Measure (ℝ × (𝒳 × ℝ))) {r q₀ : ℝ} (hrq : r < q₀) :
    (hawkesThinnedMeasureCfg m f μ).restrict (Iic r ×ˢ univ) =
      (hawkesThinnedMeasureCfg m f (μ.restrict (Iic q₀ ×ˢ univ))).restrict (Iic r ×ˢ univ) := by
  ext E hE
  have hEI : MeasurableSet (E ∩ (Iic r ×ˢ (univ : Set 𝒳))) :=
    hE.inter (measurableSet_Iic.prod MeasurableSet.univ)
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
    hawkesThinnedMeasureCfg_apply m f μ hEI,
    hawkesThinnedMeasureCfg_apply m f (μ.restrict (Iic q₀ ×ˢ univ)) hEI]
  refine iSup_congr fun k ↦ ?_
  have hk := congrArg (fun η : Measure (ℝ × 𝒳) ↦ η E)
    (hawkesThinIter_restrict_Iic_of_lt m f μ hrq k)
  simpa only [Measure.restrict_apply hE] using hk

/-- Left-limit history predictability of `μ ↦ hawkesIntensityCfg m f μ u` at every time
$u \in \mathbb{R}$. -/
theorem measurable_productLeftHistory_hawkesIntensityCfg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x)) (u : ℝ) :
    Measurable[productLeftHistory (𝒳 × ℝ) u] (fun μ ↦ hawkesIntensityCfg m f μ u) := by
  by_cases hu : u ≤ 0
  · have hconst : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ hawkesIntensityCfg m f μ u) =
        fun _ ↦ if u < 0 then 0 else m := by
      ext μ
      rcases lt_or_eq_of_le hu with hlt | rfl
      · simp [hawkesIntensityCfg_def, hlt]
      · simp [hawkesIntensityCfg_def]
    rw [hconst]
    exact measurable_const
  · have hu_pos : 0 < u := lt_of_not_ge hu
    let r : ℕ → ℝ := fun n ↦ u - u / ((n : ℝ) + 2)
    let q₀ : ℕ → ℝ := fun n ↦ u - u / ((n : ℝ) + 3)
    have hr_q₀ (n : ℕ) : r n < q₀ n := by
      dsimp only [r, q₀]
      have h1 : u / ((n : ℝ) + 3) < u / ((n : ℝ) + 2) :=
        div_lt_div_of_pos_left hu_pos (by positivity) (by linarith)
      linarith
    have hq₀_lt (n : ℕ) : q₀ n < u := by
      dsimp only [q₀]
      have : 0 < u / ((n : ℝ) + 3) := by positivity
      linarith
    have hr_lt (n : ℕ) : r n < u := (hr_q₀ n).trans (hq₀_lt n)
    have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
      dsimp only [r]
      have h1 : u / ((n + 1 : ℕ) + 2 : ℝ) ≤ u / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left hu_pos.le (by positivity) (by push_cast; linarith)
      linarith
    have hunion : Ioo 0 u = ⋃ n : ℕ, Ioo 0 (r n) := by
      ext x
      simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨hx0, hxu⟩ ↦ ?_, fun ⟨n, hx0, hxr⟩ ↦ ⟨hx0, hxr.trans (hr_lt n)⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (u / (u - x))
      refine ⟨n, hx0, ?_⟩
      dsimp only [r]
      have hsub : 0 < u - x := sub_pos.mpr hxu
      have h1 : u / ((n : ℝ) + 2) < u - x := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : u < (n : ℝ) * (u - x) := (div_lt_iff₀ hsub).mp hn
        nlinarith
      linarith
    let term : ℕ → Measure (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun n μ ↦
      ∫⁻ q in Ioo 0 (r n) ×ˢ univ, ENNReal.ofReal (f (u - q.1, q.2))
        ∂(hawkesThinnedMeasureCfg m f (μ.restrict (Iic (q₀ n) ×ˢ univ)))
    have hterm_meas (n : ℕ) : Measurable[productLeftHistory (𝒳 × ℝ) u] (term n) := by
      let G : Measure (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun ν ↦
        ∫⁻ q, (Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
          (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2))) q ∂(hawkesThinnedMeasureCfg m f ν)
      have hG : Measurable G :=
        (Measure.measurable_lintegral
          ((ENNReal.measurable_ofReal.comp
            (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator
            (measurableSet_Ioo.prod MeasurableSet.univ))).comp
          (measurable_hawkesThinnedMeasureCfg m hf)
      have heq : term n =
          G ∘ fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ.restrict (Iic (q₀ n) ×ˢ univ) := by
        ext μ
        dsimp only [term, G, Function.comp_apply]
        rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
          (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2)))]
      rw [heq]
      have hrest_meas : Measurable[productHistoryFiltration (𝒳 × ℝ) (q₀ n)]
          (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ μ.restrict (Iic (q₀ n) ×ˢ univ)) := by
        rw [productHistoryFiltration_apply]
        exact comap_measurable _
      exact (hG.comp hrest_meas).mono (productHistoryFiltration_le_productLeftHistory (hq₀_lt n))
        le_rfl
    have hlim_eq : (fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ hawkesIntensityCfg m f μ u) =
        fun μ ↦ m + (⨆ n : ℕ, term n μ).toReal := by
      ext μ
      rw [hawkesIntensityCfg_def, hawkesIntensityOfMeasure_of_nonneg m f _ hu_pos.le,
        setIntegral_eq_toReal_setLIntegral_of_nonneg (hawkesThinnedMeasureCfg m f μ)
          (measurableSet_Ioo.prod MeasurableSet.univ) (by fun_prop)
          (fun p ↦ hf₀ (u - p.1) p.2)]
      congr 2
      have hprod_union : Ioo 0 u ×ˢ (univ : Set 𝒳) = ⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳) := by
        rw [hunion, iUnion_prod_const]
      rw [hprod_union, ← lintegral_indicator (MeasurableSet.iUnion fun n ↦
        measurableSet_Ioo.prod MeasurableSet.univ) (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2)))]
      have hind_sup : (⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
          (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2))) =
          ⨆ n : ℕ, (Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
            (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2))) := by
        ext p
        simp only [iSup_apply]
        by_cases hp : p ∈ ⋃ n : ℕ, Ioo 0 (r n) ×ˢ (univ : Set 𝒳)
        · rw [indicator_of_mem hp]
          obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hp
          refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
          · exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
          · by_cases hpn : p ∈ Ioo 0 (r n) ×ˢ (univ : Set 𝒳)
            · rw [indicator_of_mem hpn]
            · rw [indicator_of_notMem hpn]; exact zero_le
        · rw [indicator_of_notMem hp]
          symm
          simp only [ENNReal.iSup_eq_zero]
          intro n
          have hpn : p ∉ Ioo 0 (r n) ×ˢ (univ : Set 𝒳) := fun h ↦ hp (mem_iUnion.mpr ⟨n, h⟩)
          rw [indicator_of_notMem hpn]
      rw [hind_sup]
      simp only [iSup_apply]
      rw [lintegral_iSup
        (f := fun n p ↦ (Ioo 0 (r n) ×ˢ (univ : Set 𝒳)).indicator
          (fun q ↦ ENNReal.ofReal (f (u - q.1, q.2))) p)
        (fun n ↦ (ENNReal.measurable_ofReal.comp
          (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator
          (measurableSet_Ioo.prod MeasurableSet.univ))
        (fun i j hij p ↦ indicator_le_indicator_of_subset
          (Set.prod_mono (Ioo_subset_Ioo_right (hr_mono hij)) Subset.rfl)
          (fun _ ↦ zero_le) p)]
      refine iSup_congr fun n ↦ ?_
      dsimp only [term]
      rw [lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
        (fun p ↦ ENNReal.ofReal (f (u - p.1, p.2)))]
      have hrest : (hawkesThinnedMeasureCfg m f μ).restrict (Ioo 0 (r n) ×ˢ univ) =
          (hawkesThinnedMeasureCfg m f (μ.restrict (Iic (q₀ n) ×ˢ univ))).restrict
            (Ioo 0 (r n) ×ˢ univ) := by
        have hsub : Ioo 0 (r n) ×ˢ (univ : Set 𝒳) ⊆ Iic (r n) ×ˢ univ :=
          Set.prod_mono (fun _ hx ↦ le_of_lt hx.2) Subset.rfl
        rw [← Measure.restrict_restrict_of_subset hsub,
          hawkesThinnedMeasureCfg_restrict_Iic_of_lt m f μ (hr_q₀ n),
          Measure.restrict_restrict_of_subset hsub]
      rw [hrest]
    rw [hlim_eq]
    exact measurable_const.add (Measurable.iSup hterm_meas).ennreal_toReal

/-- Any jointly measurable integrand
$g : \mathbb{R} \times (\mathcal{X} \times \mathbb{R}) \to \mathbb{R}$ masked by the
configuration-space Hawkes subgraph $\{0 < s,\ 0 < z \le \lambda_{\mathrm{cfg}}(s)\}$ is a
predictable configuration integrand (`IsPredictableConfigIntegrand`). -/
theorem isPredictableConfigIntegrand_hawkesThinned {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {g : ℝ × (𝒳 × ℝ) → ℝ} (hg : Measurable g) :
    IsPredictableConfigIntegrand
      (fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦
        if 0 < q.1.1 ∧ 0 < q.1.2.2 ∧ q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1
        then g q.1 else 0) := by
  refine .mk ?_ ?_
  · have hset : MeasurableSet {q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) |
        0 < q.1.1 ∧ 0 < q.1.2.2 ∧ q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_lt measurable_const
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).inter
          (measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_fst))
            ((measurable_hawkesIntensityCfg m hf hf₀).comp
              (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))))
    exact (hg.comp measurable_fst).ite hset measurable_const
  · intro p
    have hset : MeasurableSet[productLeftHistory (𝒳 × ℝ) p.1]
        {μ : Measure (ℝ × (𝒳 × ℝ)) |
          0 < p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ hawkesIntensityCfg m f μ p.1} :=
      (MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le measurable_const
            (measurable_productLeftHistory_hawkesIntensityCfg m hf hf₀ p.1)))
    exact (measurable_const (a := g p)).ite hset (measurable_const (a := (0 : ℝ)))

/-- Measurability of the subgraph acceptance region `hawkesAcceptSet m f ν` for measurable $f$
and an $\sigma$-finite / s-finite measure $\nu$. -/
theorem measurableSet_hawkesAcceptSet {𝒳 : Type*} [MeasurableSpace 𝒳] (m : ℝ)
    {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (ν : Measure (ℝ × 𝒳)) [SFinite ν] :
    MeasurableSet (hawkesAcceptSet m f ν) := by
  have h1 : MeasurableSet {p : ℝ × (𝒳 × ℝ) | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × (𝒳 × ℝ) | 0 < p.2.2} :=
    measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
  let H : ℝ → (ℝ × 𝒳) → ℝ≥0∞ := fun t p ↦
    if 0 < p.1 ∧ p.1 < t then ENNReal.ofReal (f (t - p.1, p.2)) else 0
  have hH : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {z : ℝ × (ℝ × 𝒳) | 0 < z.2.1 ∧ z.2.1 < z.1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)
    exact (ENNReal.measurable_ofReal.comp
      (hf.comp ((measurable_fst.sub (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))).ite hset measurable_const
  have hlam : Measurable (fun t : ℝ ↦ hawkesIntensityENN m f ν t) := by
    have heq : (fun t : ℝ ↦ hawkesIntensityENN m f ν t) =
        fun t ↦ if t < 0 then 0 else ENNReal.ofReal m + ∫⁻ p, H t p ∂ν := by
      ext t
      by_cases ht : t < 0
      · simp [ht]
      · simp only [hawkesIntensityENN_of_nonneg m f ν (not_lt.mp ht), ht, ↓reduceIte]
        congr 1
        rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)
          (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))]
        refine lintegral_congr fun p ↦ ?_
        dsimp only [H, mem_prod, mem_Ioo, mem_univ, and_true]
        by_cases hp : 0 < p.1 ∧ p.1 < t <;> simp [hp]
    rw [heq]
    exact measurable_const.ite measurableSet_Iio
      (measurable_const.add (Measurable.lintegral_prod_right' hH))
  have h3 : MeasurableSet {p : ℝ × (𝒳 × ℝ) |
      ENNReal.ofReal p.2.2 ≤ hawkesIntensityENN m f ν p.1} :=
    measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
      (hlam.comp measurable_fst)
  exact h1.inter (h2.inter h3)

/-- Joint measurability of `(a, t) ↦ hawkesIntensityOfMeasure m f (κ a) t` for any s-finite
kernel `κ` and jointly measurable nonnegative `f`. -/
theorem measurable_hawkesIntensityOfKernel {α 𝒳 : Type*} [MeasurableSpace α]
    [MeasurableSpace 𝒳] (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (κ : Kernel α (ℝ × 𝒳)) [IsSFiniteKernel κ] :
    Measurable (fun q : α × ℝ ↦ hawkesIntensityOfMeasure m f (κ q.1) q.2) := by
  have heq : (fun q : α × ℝ ↦ hawkesIntensityOfMeasure m f (κ q.1) q.2) =
      fun q ↦ if q.2 < 0 then 0 else m + (hawkesIntensityENN 0 f (κ q.1) q.2).toReal := by
    ext ⟨a, t⟩
    by_cases ht : t < 0
    · simp [ht]
    · have ht0 : 0 ≤ t := not_lt.mp ht
      rw [hawkesIntensityOfMeasure_of_nonneg m f _ ht0,
        hawkesIntensityENN_of_nonneg 0 f _ ht0, ENNReal.ofReal_zero, zero_add]
      simp only [ht, ↓reduceIte]
      congr 1
      exact setIntegral_eq_toReal_setLIntegral_of_nonneg (κ a)
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
        fun p ↦ hf₀ (t - p.1) p.2
  rw [heq]
  exact measurable_const.ite (measurableSet_lt measurable_snd measurable_const)
    (measurable_const.add
      ((measurable_hawkesIntensityENNOfKernel 0 hf κ).ennreal_toReal))

end ThinningMeasurability

end Papers.arxiv_2510_24293
