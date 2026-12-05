/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2508_17641.ProblemFormulation

import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Continuous-to-Discrete Bridge for Approximate Martingale Optimal Transport

Formalizes Section 3 (`\label{sec: MOT approximate}`, line 228) of
Tang--Shavlovsky--Rahmanian--Xiao--Ying, *An efficient algorithm for entropic optimal transport
under martingale-type constraints* (`arXiv:2508.17641`,
`main.tex`): the Guo--Obłój (2019) $\varepsilon$-feasibility rule
and $\mathrm{Lip}(h)\varepsilon$ cost estimation error bound on $\ell_1$-normed $\mathbb{R}^\delta$
(`EuclideanL1 δ`).

## Main declarations
- `Papers.arxiv_2508_17641.EuclideanL1`: $\ell_1$-metric space `PiLp 1 (fun _ : δ ↦ ℝ)`.
- `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling`,
  `Papers.arxiv_2508_17641.isContinuousMartingaleCoupling_def`,
  `Papers.arxiv_2508_17641.isContinuousMartingaleCoupling_iff`,
  `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling.isCoupling`,
  `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling.fst_eq`,
  `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling.snd_eq`,
  `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling.setIntegral_sub_eq_zero`,
  `Papers.arxiv_2508_17641.IsContinuousMartingaleCoupling.isProbabilityMeasure`,
  `Papers.arxiv_2508_17641.isContinuousMartingaleCoupling_diagonalCoupling`,
  `Papers.arxiv_2508_17641.integral_comp_fst_mul_sub_eq_zero`.
- `Papers.arxiv_2508_17641.exists_mem_motApproxFeasible_and_cost_error`,
  `Papers.arxiv_2508_17641.sInf_motApproxFeasible_le_integral_add`,
  `Papers.arxiv_2508_17641.continuousBridge_fin_one_witness`.

## Source correspondence
- `arXiv:2508.17641` (`main.tex`), Section 3
  (`\label{sec: MOT approximate}`, line 228): `IsContinuousMartingaleCoupling`,
  `integral_comp_fst_mul_sub_eq_zero`, `exists_mem_motApproxFeasible_and_cost_error`,
  `sInf_motApproxFeasible_le_integral_add`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2508_17641

/-- The $\ell_1$-normed space $\mathbb{R}^\delta$ (`PiLp 1 (fun _ : δ ↦ ℝ)`), endowed with the
exact $\ell_1$ metric `dist x y = ∑ k, |x k - y k|`. -/
abbrev EuclideanL1 (δ : Type*) := PiLp 1 (fun _ : δ ↦ ℝ)

private lemma euclideanL1_dist_eq {δ : Type*} [Fintype δ] (x y : EuclideanL1 δ) :
    dist x y = ∑ k, |x k - y k| := by simp_rw [PiLp.dist_eq_of_L1, Real.dist_eq]

private lemma measurable_coord {δ : Type*} (k : δ) : Measurable fun x : EuclideanL1 δ ↦ x k :=
  (measurable_pi_apply k).comp (WithLp.measurable_ofLp 1 (δ → ℝ))

/-! ### 1. Continuous Martingale Couplings on `EuclideanL1 δ` -/

section MartingaleCoupling

/-- A measure `π` on `EuclideanL1 δ × EuclideanL1 δ` is a **continuous martingale coupling** of
`μ` and `ν` if `π` is a coupling of `μ` and `ν` (`TauCeti.IsCoupling π μ ν`) and for every
measurable set `s ⊆ EuclideanL1 δ` and coordinate `k : δ`, the cylinder set integral
`∫ p in s ×ˢ Set.univ, (p.2 k - p.1 k) ∂π` vanishes. -/
def IsContinuousMartingaleCoupling {δ : Type*}
    (π : Measure (EuclideanL1 δ × EuclideanL1 δ)) (μ ν : Measure (EuclideanL1 δ)) : Prop :=
  TauCeti.IsCoupling π μ ν ∧ ∀ s : Set (EuclideanL1 δ), MeasurableSet s → ∀ k : δ,
    ∫ p in s ×ˢ Set.univ, (p.2 k - p.1 k) ∂π = 0

/-- Definitional equation for `IsContinuousMartingaleCoupling`. -/
theorem isContinuousMartingaleCoupling_def {δ : Type*}
    (π : Measure (EuclideanL1 δ × EuclideanL1 δ)) (μ ν : Measure (EuclideanL1 δ)) :
    IsContinuousMartingaleCoupling π μ ν =
      (TauCeti.IsCoupling π μ ν ∧ ∀ s : Set (EuclideanL1 δ), MeasurableSet s → ∀ k : δ,
        ∫ p in s ×ˢ Set.univ, (p.2 k - p.1 k) ∂π = 0) := rfl

@[simp, grind =]
theorem isContinuousMartingaleCoupling_iff {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)} :
    IsContinuousMartingaleCoupling π μ ν ↔
      TauCeti.IsCoupling π μ ν ∧ ∀ s : Set (EuclideanL1 δ), MeasurableSet s → ∀ k : δ,
        ∫ p in s ×ˢ Set.univ, (p.2 k - p.1 k) ∂π = 0 := Iff.rfl

/-- A continuous martingale coupling is a coupling of its marginals. -/
theorem IsContinuousMartingaleCoupling.isCoupling {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    (hπ : IsContinuousMartingaleCoupling π μ ν) : TauCeti.IsCoupling π μ ν := hπ.1

/-- The first marginal of a continuous martingale coupling `π` of `μ` and `ν` equals `μ`. -/
theorem IsContinuousMartingaleCoupling.fst_eq {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    (hπ : IsContinuousMartingaleCoupling π μ ν) : π.fst = μ := hπ.1.fst_eq

/-- The second marginal of a continuous martingale coupling `π` of `μ` and `ν` equals `ν`. -/
theorem IsContinuousMartingaleCoupling.snd_eq {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    (hπ : IsContinuousMartingaleCoupling π μ ν) : π.snd = ν := hπ.1.snd_eq

/-- Under a continuous martingale coupling `π`, the cylinder set integral of `p.2 k - p.1 k`
over `s ×ˢ Set.univ` vanishes for every measurable set `s` and coordinate `k`. -/
theorem IsContinuousMartingaleCoupling.setIntegral_sub_eq_zero {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    (hπ : IsContinuousMartingaleCoupling π μ ν) {s : Set (EuclideanL1 δ)}
    (hs : MeasurableSet s) (k : δ) : ∫ p in s ×ˢ Set.univ, (p.2 k - p.1 k) ∂π = 0 := hπ.2 s hs k

/-- A continuous martingale coupling whose source marginal is a probability measure is a
probability measure. -/
theorem IsContinuousMartingaleCoupling.isProbabilityMeasure {δ : Type*}
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] (hπ : IsContinuousMartingaleCoupling π μ ν) :
    IsProbabilityMeasure π := hπ.1.isProbabilityMeasure

/-- The diagonal coupling `μ.diagonalCoupling` of any measure `μ` on `EuclideanL1 δ` is a
continuous martingale coupling of `μ` with itself. -/
theorem isContinuousMartingaleCoupling_diagonalCoupling {δ : Type*} (μ : Measure (EuclideanL1 δ)) :
    IsContinuousMartingaleCoupling μ.diagonalCoupling μ μ := by
  refine isContinuousMartingaleCoupling_iff.mpr ⟨μ.isCoupling_diagonalCoupling, fun s hs k ↦ ?_⟩
  have hdiag : Measurable fun x : EuclideanL1 δ ↦ (x, x) := measurable_id.prodMk measurable_id
  have hsub_m : Measurable fun p : EuclideanL1 δ × EuclideanL1 δ ↦ p.2 k - p.1 k :=
    ((measurable_coord k).comp measurable_snd).sub ((measurable_coord k).comp measurable_fst)
  rw [← μ.measurePreserving_diagonal.map_eq, Measure.restrict_map hdiag
    (hs.prod MeasurableSet.univ), integral_map hdiag.aemeasurable hsub_m.aestronglyMeasurable]
  simp

private lemma integrable_coord_sub {δ : Type*} [Fintype δ]
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) (hπ : TauCeti.IsCoupling π μ ν) (k : δ) :
    Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ p.2 k - p.1 k) π :=
  (PiLp.proj (𝕜 := ℝ) 1 (fun _ : δ ↦ ℝ) k).integrable_comp
    ((hπ.integrable_comp_snd (memLp_one_iff_integrable.mp hν.memLp_id)).sub
      (hπ.integrable_comp_fst (memLp_one_iff_integrable.mp hμ.memLp_id)))

private lemma integrable_comp_fst_mul_coord_sub {δ : Type*} [Fintype δ]
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) (hπ : TauCeti.IsCoupling π μ ν) (k : δ)
    {φ : EuclideanL1 δ → ℝ} (hφ_meas : Measurable φ) {B : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ B) :
    Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ p.1 * (p.2 k - p.1 k)) π := by
  have hg := integrable_coord_sub hμ hν hπ k
  have hsub_m := ((measurable_coord k).comp measurable_snd).sub
    ((measurable_coord k).comp measurable_fst)
  refine (hg.abs.const_mul (max B 0)).mono'
    (((hφ_meas.comp measurable_fst).mul hsub_m).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hφ_bdd p.1).trans (le_max_left B 0)) (abs_nonneg _)

/-- **Martingale orthogonality for bounded measurable test functions**: under a continuous
martingale coupling `π` of finite first-moment probability measures `μ` and `ν` on
`EuclideanL1 δ`, `∫ p, φ p.1 * (p.2 k - p.1 k) ∂π = 0` for every bounded measurable function
`φ : EuclideanL1 δ → ℝ` and every coordinate `k : δ`. -/
theorem integral_comp_fst_mul_sub_eq_zero {δ : Type*} [Fintype δ]
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) (hπ : IsContinuousMartingaleCoupling π μ ν) (k : δ)
    {φ : EuclideanL1 δ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ B, ∀ x, |φ x| ≤ B) :
    ∫ p, φ p.1 * (p.2 k - p.1 k) ∂π = 0 := by
  have hg := integrable_coord_sub hμ hν hπ.isCoupling k
  have hsub_m : Measurable fun p : EuclideanL1 δ × EuclideanL1 δ ↦ p.2 k - p.1 k :=
    ((measurable_coord k).comp measurable_snd).sub ((measurable_coord k).comp measurable_fst)
  have hsimp : ∀ ψ : SimpleFunc (EuclideanL1 δ) ℝ, ∫ p, ψ p.1 * (p.2 k - p.1 k) ∂π = 0 := by
    refine SimpleFunc.induction (fun c {s} hs ↦ ?_) (fun {ψ₁ ψ₂} _ h₁ h₂ ↦ ?_)
    · have hind : (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
          (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) p.1 *
            (p.2 k - p.1 k)) =
          (s ×ˢ (Set.univ : Set (EuclideanL1 δ))).indicator (fun p ↦ c * (p.2 k - p.1 k)) := by
        ext p; by_cases hp : p.1 ∈ s <;> simp [hp]
      rw [hind, integral_indicator (hs.prod MeasurableSet.univ), integral_const_mul,
        hπ.setIntegral_sub_eq_zero hs k, mul_zero]
    · obtain ⟨B₁, _, hB₁⟩ := ψ₁.range.exists_max_image (fun y ↦ |y|) ⟨ψ₁ 0, ψ₁.mem_range_self 0⟩
      obtain ⟨B₂, _, hB₂⟩ := ψ₂.range.exists_max_image (fun y ↦ |y|) ⟨ψ₂ 0, ψ₂.mem_range_self 0⟩
      have hi₁ := integrable_comp_fst_mul_coord_sub hμ hν hπ.isCoupling k ψ₁.measurable
        fun x ↦ hB₁ (ψ₁ x) (ψ₁.mem_range_self x)
      have hi₂ := integrable_comp_fst_mul_coord_sub hμ hν hπ.isCoupling k ψ₂.measurable
        fun x ↦ hB₂ (ψ₂ x) (ψ₂.mem_range_self x)
      simp_rw [FunLike.coe_add, Pi.add_apply, add_mul]; rw [integral_add hi₁ hi₂, h₁, h₂, add_zero]
  obtain ⟨B, hB⟩ := hφ_bdd
  let ψ := SimpleFunc.approxOn φ hφ_meas Set.univ 0 (Set.mem_univ 0)
  have hF_meas (n : ℕ) : AEStronglyMeasurable
      (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ ψ n p.1 * (p.2 k - p.1 k)) π :=
    (((ψ n).measurable.comp measurable_fst).mul hsub_m).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ p ∂π,
      ‖ψ n p.1 * (p.2 k - p.1 k)‖ ≤ (2 * max B 0) * |p.2 k - p.1 k| := .of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hle := SimpleFunc.norm_approxOn_zero_le hφ_meas (Set.mem_univ (0 : ℝ)) p.1 n
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hle
    exact mul_le_mul_of_nonneg_right (by linarith [(hB p.1).trans (le_max_left B 0)]) (abs_nonneg _)
  have ht := tendsto_integral_of_dominated_convergence (fun p ↦ (2 * max B 0) * |p.2 k - p.1 k|)
    hF_meas (hg.abs.const_mul (2 * max B 0)) hF_bound (.of_forall fun p ↦
      (SimpleFunc.tendsto_approxOn hφ_meas (Set.mem_univ 0) (by simp)).mul tendsto_const_nhds)
  simp_rw [hsimp] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end MartingaleCoupling

/-! ### 2. Guo--Obłój (2019) Feasibility Rule and Cost Estimation Error Bound -/

section GuoOblojBridge

private lemma exists_fiber_split_weights {ι α : Type*} [Fintype ι] [DecidableEq α]
    {r : ι → ℝ} (hr : MeasureTheory.IsWeightVec r) (w : ι → α) :
    let S : α → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), r i
    ∃ β : ι → ℝ, (∀ i, 0 ≤ β i) ∧
      (∀ a ∈ Finset.univ.image w, ∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), β i = 1) ∧
      (∀ i, β i * S (w i) = r i) := by
  intro S
  let cnt : α → ℕ := fun a ↦ (Finset.univ.filter (fun i ↦ w i = a)).card
  let β : ι → ℝ := fun i ↦ if S (w i) = 0 then (cnt (w i) : ℝ)⁻¹ else r i / S (w i)
  have hβ0 (i : ι) : 0 ≤ β i := by
    dsimp only [β]; split_ifs
    · positivity
    · exact div_nonneg (hr.nonneg i) (Finset.sum_nonneg fun _ _ ↦ hr.nonneg _)
  refine ⟨β, hβ0, fun a ha ↦ ?_, fun i ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun i hi ↦ show β i =
        if S a = 0 then (cnt a : ℝ)⁻¹ else r i / S a by simp only [β, (Finset.mem_filter.mp hi).2]]
    by_cases hSa : S a = 0
    · obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp ha
      have hpos : 0 < cnt a :=
        Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
      simp only [hSa, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
    · simp only [hSa, ↓reduceIte, ← Finset.sum_div]; exact div_self hSa
  · dsimp only [β]; by_cases hSi : S (w i) = 0
    · have hle : r i ≤ S (w i) := Finset.single_le_sum (fun j _ ↦ hr.nonneg j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      simp [hSi, le_antisymm (hSi ▸ hle) (hr.nonneg i)]
    · simp [hSi]

private lemma exists_partition_of_wassersteinEDist_one {ι δ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype δ] {r : ι → ℝ} (hr : MeasureTheory.IsWeightVec r) (w : ι → EuclideanL1 δ)
    {μ : Measure (EuclideanL1 δ)} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) :
    ∃ φ : ι → EuclideanL1 δ → ℝ,
      (∀ i, Measurable (φ i)) ∧ (∀ i x, 0 ≤ φ i x) ∧ (∀ x, ∑ i, φ i x = 1) ∧
      (∀ i, ∫ x, φ i x ∂μ = r i) ∧ ∫ x, ∑ i, φ i x * dist x (w i) ∂μ =
        (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r)).toReal := by
  classical
  let μHat := MeasureTheory.finiteProbMeasure w r
  have := isProbabilityMeasure_finiteProbMeasure w hr
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist μ μHat
  have := hγ.toIsCoupling.isProbabilityMeasure
  let κ := γ.condKernel; let img := Finset.univ.image w
  let S : EuclideanL1 δ → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), r i
  obtain ⟨α, hα0, hα_fib, hα_mul⟩ := exists_fiber_split_weights hr w
  let i₀ : ι := Classical.arbitrary ι; let q (a x : EuclideanL1 δ) : ℝ := (κ x {a}).toReal
  let res (x : EuclideanL1 δ) : ℝ := 1 - ∑ a ∈ img, q a x
  let φ (i : ι) (x : EuclideanL1 δ) : ℝ := α i * q (w i) x + (if i = i₀ then res x else 0)
  have hq_m (a : EuclideanL1 δ) : Measurable (q a) :=
    ENNReal.measurable_toReal.comp (κ.measurable_coe (measurableSet_singleton a))
  have hres_m : Measurable res := measurable_const.sub (Finset.measurable_sum img fun a _ ↦ hq_m a)
  have hφ_m (i : ι) : Measurable (φ i) :=
    (measurable_const.mul (hq_m (w i))).add (by split_ifs; exacts [hres_m, measurable_const])
  have hsum_κ (x : EuclideanL1 δ) : ∑ a ∈ img, κ x {a} = κ x (img : Set (EuclideanL1 δ)) := by
    have hdisj : PairwiseDisjoint (img : Set (EuclideanL1 δ)) (fun a ↦ ({a} : Set _)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]; congr 1; ext; simp
  have hres0 (x : EuclideanL1 δ) : 0 ≤ res x := sub_nonneg.mpr <| by
    have hle1 : ∑ a ∈ img, κ x {a} ≤ 1 :=
      (hsum_κ x).symm ▸ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [show ∑ a ∈ img, q a x = (∑ a ∈ img, κ x {a}).toReal from
      (ENNReal.toReal_sum fun a _ ↦ measure_ne_top (κ x) {a}).symm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  have hφ0 (i : ι) (x : EuclideanL1 δ) : 0 ≤ φ i x := add_nonneg
    (mul_nonneg (hα0 i) ENNReal.toReal_nonneg) (by split_ifs; exacts [hres0 x, le_rfl])
  have hφ_s (x : EuclideanL1 δ) : ∑ i, φ i x = 1 := by
    simp only [φ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfib : ∑ i : ι, α i * q (w i) x = ∑ a ∈ img, q a x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := img)
        fun i _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ i)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ht : ∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), α i * q (w i) x =
          (∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), α i) * q a x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [ht, hα_fib a ha, one_mul]
    rw [hfib]; dsimp only [res]; ring
  have hae_compl : ∀ᵐ x ∂μ, κ x (img : Set (EuclideanL1 δ))ᶜ = 0 := by
    have hset := Measure.setLIntegral_condKernel_eq_measure_prod
      (ρ := γ) MeasurableSet.univ img.measurableSet.compl
    simp only [Measure.restrict_univ] at hset
    exact hγ.toIsCoupling.fst_eq ▸
      (lintegral_eq_zero_iff (κ.measurable_coe img.measurableSet.compl)).mp
        ((hset.trans (hγ.toIsCoupling.measure_univ_prod img.measurableSet.compl)).trans
          (mem_ae_iff.mp (finiteProbMeasure_ae_mem_image w r)))
  have hae_res : ∀ᵐ x ∂μ, res x = 0 := hae_compl.mono fun x hx ↦ by
    have hq1 : ∑ a ∈ img, q a x = 1 := by
      rw [← ENNReal.toReal_sum fun a _ ↦ measure_ne_top (κ x) {a}, hsum_κ x,
        (prob_compl_eq_zero_iff img.measurableSet).mp hx]; simp
    simp [res, hq1]
  have hφ_int (i : ι) : ∫ x, φ i x ∂μ = r i := by
    rw [integral_congr_ae (hae_res.mono fun x hx ↦ show φ i x = α i * q (w i) x by simp [φ, hx]),
      integral_const_mul,
      integral_toReal (κ.measurable_coe (measurableSet_singleton (w i))).aemeasurable
        (.of_forall fun x ↦ measure_lt_top (κ x) {w i})]
    have hset := Measure.setLIntegral_condKernel_eq_measure_prod
      (ρ := γ) MeasurableSet.univ (measurableSet_singleton (w i))
    simp only [Measure.restrict_univ, hγ.toIsCoupling.fst_eq] at hset
    have hsing : μHat {w i} = ENNReal.ofReal (S (w i)) := by
      dsimp only [μHat, S]; rw [finiteProbMeasure_apply_of_measurableSingletonClass,
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hr.nonneg j, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : w j = w i <;> simp [h]
    rw [hset, hγ.toIsCoupling.measure_univ_prod (measurableSet_singleton (w i)),
      hsing, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ hr.nonneg _), hα_mul i]
  have hsub_γ := TauCeti.memLp_sub_of_hasFiniteMoment (hγ.toIsCoupling.fst_eq ▸ hμ)
    (hγ.toIsCoupling.snd_eq ▸ hr.hasFiniteMoment_finiteProbMeasure w 1)
  have hdist_int : Integrable (fun z : EuclideanL1 δ × EuclideanL1 δ ↦ dist z.1 z.2) γ :=
    (memLp_one_iff_integrable.mp hsub_γ).norm.congr
      (.of_forall fun z ↦ by dsimp only; rw [dist_comm, dist_eq_norm])
  have hγ_dist : ∫ z, dist z.1 z.2 ∂γ = (TauCeti.wassersteinEDist 1 μ μHat).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ dist_nonneg)
      hdist_int.aestronglyMeasurable, show (∫⁻ z, ENNReal.ofReal (dist z.1 z.2) ∂γ) =
      ∫⁻ z, edist z.1 z.2 ∂γ from lintegral_congr fun z ↦ (edist_dist z.1 z.2).symm,
      hγ.lintegral_eq, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  have hae_fib : ∀ᵐ x ∂μ, ∑ i, φ i x * dist x (w i) = ∫ y, dist x y ∂κ x := by
    filter_upwards [hae_compl, hae_res] with x hx hxres
    have hint_d : ∫ y, dist x y ∂κ x = ∑ a ∈ img, q a x * dist x a := by
      rw [Measure.ae_mem_finset_iff.mp (mem_ae_iff.mpr hx), integral_finsetSum_measure fun a _ ↦
        (integrable_dirac (eNorm_lt_top)).smul_measure (measure_ne_top (κ x) {a})]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [hint_d, ← Finset.sum_fiberwise_of_maps_to (g := w) (t := img)
      fun i _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ht : ∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), φ i x * dist x (w i) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ w i = a), α i) * q a x * dist x a := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [φ, hxres, (Finset.mem_filter.mp hi).2, mul_assoc]
    rw [ht, hα_fib a ha, one_mul]
  exact ⟨φ, hφ_m, hφ0, hφ_s, hφ_int, (integral_congr_ae hae_fib).trans
    ((hγ.toIsCoupling.fst_eq ▸ Measure.integral_condKernel (ρ := γ) hdist_int).trans hγ_dist)⟩

private lemma integrable_comp_mul_dist {δ : Type*} [Fintype δ]
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {proj : EuclideanL1 δ × EuclideanL1 δ → EuclideanL1 δ} (hmp : MeasurePreserving proj π μ)
    {f : EuclideanL1 δ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (x₀ : EuclideanL1 δ) :
    Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ f (proj p) * dist (proj p) x₀) π := by
  have hd : Integrable (fun x : EuclideanL1 δ ↦ dist x x₀) μ :=
    memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr
      (hμ.memLp (x := x₀) measurable_edist_right.aestronglyMeasurable))
  refine (hmp.integrable_comp_of_integrable hd).mono'
    (((hf.comp hmp.measurable).mul ((continuous_id.dist continuous_const).measurable.comp
      hmp.measurable)).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 _) dist_nonneg)]
  exact mul_le_of_le_one_left dist_nonneg (hf1 _)

private lemma integrable_lipschitz_cost {δ : Type*} [Fintype δ]
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} {μ ν : Measure (EuclideanL1 δ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hν : TauCeti.HasFiniteMoment 1 ν) (hπ : TauCeti.IsCoupling π μ ν) {Lip : ℝ} (hLip : 0 ≤ Lip)
    {h : EuclideanL1 δ → EuclideanL1 δ → ℝ}
    (hh : ∀ x₁ x₂ y₁ y₂, |h x₁ y₁ - h x₂ y₂| ≤ Lip * (dist x₁ x₂ + dist y₁ y₂)) :
    Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ h p.1 p.2) π := by
  have hcont : Continuous (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ h p.1 p.2) := by
    rw [Metric.continuous_iff]; intro p ε hε
    refine ⟨ε / (2 * (Lip + 1)), by positivity, fun q hq ↦ ?_⟩; rw [Real.dist_eq]
    have h1 := mul_le_mul_of_nonneg_right (show Lip ≤ Lip + 1 by linarith)
      (add_nonneg (dist_nonneg (x := q.1) (y := p.1)) (dist_nonneg (x := q.2) (y := p.2)))
    have h2 := mul_lt_mul_of_pos_left (add_lt_add ((le_max_left _ _).trans_lt hq)
      ((le_max_right _ _).trans_lt hq)) (show 0 < Lip + 1 by positivity)
    exact ((hh q.1 p.1 q.2 p.2).trans h1).trans_lt (h2.trans_eq (by field_simp; ring))
  have hd1 := hπ.integrable_comp_fst (memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr
    (hμ.memLp (x := 0) measurable_edist_right.aestronglyMeasurable)))
  have hd2 := hπ.integrable_comp_snd (memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr
    (hν.memLp (x := 0) measurable_edist_right.aestronglyMeasurable)))
  have := hπ.isProbabilityMeasure
  refine ((integrable_const |h 0 0|).add ((hd1.add hd2).const_mul Lip)).mono'
    hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  linarith [hh p.1 0 p.2 0, abs_sub_abs_le_abs_sub (h p.1 p.2) (h 0 0)]

/-- **Guo--Obłój (2019) $\varepsilon$-Feasibility and Cost Estimation Error Bound**
(`main.tex`, Section 3, line 228):
given discrete approximations `μHat = finiteProbMeasure w r` and `νHat = finiteProbMeasure v c`
on `EuclideanL1 δ` and a continuous martingale coupling `π` of finite first-moment Borel
probability measures `μ` and `ν`, any tolerance `ε ≥ W₁(μ, μHat) + W₁(ν, νHat)` yields a
coupling matrix `P ∈ motApproxFeasible r c V W ε` whose objective under any `Lip`-Lipschitz cost
`h` differs from `∫ p, h p.1 p.2 ∂π` by at most `Lip * δ_W ≤ Lip * ε`. -/
theorem exists_mem_motApproxFeasible_and_cost_error
    {ι κ δ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    {r : ι → ℝ} {c : κ → ℝ} (hr : MeasureTheory.IsWeightVec r) (hc : MeasureTheory.IsWeightVec c)
    (w : ι → EuclideanL1 δ) (v : κ → EuclideanL1 δ)
    {μ ν : Measure (EuclideanL1 δ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} (hπ : IsContinuousMartingaleCoupling π μ ν)
    {ε : ℝ} (hε : (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal ≤ ε) :
    let V : Matrix κ δ ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix ι δ ℝ := Matrix.of fun i k ↦ r i * w i k
    let δ_W : ℝ := (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal
    ∃ P ∈ motApproxFeasible r c V W ε,
      ∀ {Lip : ℝ}, 0 ≤ Lip → ∀ (h : EuclideanL1 δ → EuclideanL1 δ → ℝ),
        (∀ x₁ x₂ y₁ y₂, |h x₁ y₁ - h x₂ y₂| ≤ Lip * (dist x₁ x₂ + dist y₁ y₂)) →
        let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ h (w i) (v j)
        |matrixDot C P - ∫ p, h p.1 p.2 ∂π| ≤ Lip * δ_W ∧
          |matrixDot C P - ∫ p, h p.1 p.2 ∂π| ≤ Lip * ε := by
  intro V W δ_W; have := hπ.isProbabilityMeasure
  obtain ⟨φ, hφ_m, hφ0, hφ_s, hφ_int, hφ_W1⟩ := exists_partition_of_wassersteinEDist_one hr w hμ
  obtain ⟨ψ, hψ_m, hψ0, hψ_s, hψ_int, hψ_W1⟩ := exists_partition_of_wassersteinEDist_one hc v hν
  have hφ1 (i : ι) (x : EuclideanL1 δ) : φ i x ≤ 1 :=
    hφ_s x ▸ Finset.single_le_sum (fun i' _ ↦ hφ0 i' x) (Finset.mem_univ i)
  have hψ1 (j : κ) (y : EuclideanL1 δ) : ψ j y ≤ 1 :=
    hψ_s y ▸ Finset.single_le_sum (fun j' _ ↦ hψ0 j' y) (Finset.mem_univ j)
  have hδ_eq : δ_W =
      (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r)).toReal +
      (TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal := by
    have := isProbabilityMeasure_finiteProbMeasure w hr
    have := isProbabilityMeasure_finiteProbMeasure v hc
    exact ENNReal.toReal_add
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ).mp (hr.hasFiniteMoment_finiteProbMeasure w 1))
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hν).mp (hc.hasFiniteMoment_finiteProbMeasure v 1))
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ ∫ p, φ i p.1 * ψ j p.2 ∂π
  have hP_int (i : ι) (j : κ) :
      Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1 * ψ j p.2) π :=
    Integrable.of_bound (((hφ_m i).comp measurable_fst).mul
      ((hψ_m j).comp measurable_snd)).aestronglyMeasurable 1 (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 i p.1) (hψ0 j p.2))]
      exact (mul_le_of_le_one_left (hψ0 j p.2) (hφ1 i p.1)).trans (hψ1 j p.2))
  have hP_marg : Matrix.HasMarginals P r c := (Matrix.hasMarginals_def P r c).mpr ⟨fun i ↦ by
    simp only [P, Matrix.of_apply]; rw [← integral_finsetSum Finset.univ fun j _ ↦ hP_int i j]
    have hs : (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ ∑ j, φ i p.1 * ψ j p.2) = fun p ↦ φ i p.1 :=
      funext fun p ↦ by rw [← Finset.mul_sum, hψ_s p.2, mul_one]
    rw [hs, hπ.isCoupling.integral_comp_fst (hφ_m i).aestronglyMeasurable, hφ_int i], fun j ↦ by
    simp only [P, Matrix.of_apply]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hP_int i j]
    have hs : (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ ∑ i, φ i p.1 * ψ j p.2) = fun p ↦ ψ j p.2 :=
      funext fun p ↦ by rw [← Finset.sum_mul, hφ_s p.1, one_mul]
    rw [hs, hπ.isCoupling.integral_comp_snd (hψ_m j).aestronglyMeasurable, hψ_int j]⟩
  have hint_φ : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
      ∑ i, φ i p.1 * dist p.1 (w i)) π := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_comp_mul_dist hμ hπ.isCoupling.measurePreserving_fst (hφ_m i) (hφ0 i) (hφ1 i) (w i)
  have hint_ψ : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
      ∑ j, ψ j p.2 * dist p.2 (v j)) π := integrable_finsetSum Finset.univ fun j _ ↦
    integrable_comp_mul_dist hν hπ.isCoupling.measurePreserving_snd (hψ_m j) (hψ0 j) (hψ1 j) (v j)
  have hm_φ : Measurable (fun x : EuclideanL1 δ ↦ ∑ i, φ i x * dist x (w i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ_m i).mul (continuous_id.dist continuous_const).measurable
  have hm_ψ : Measurable (fun y : EuclideanL1 δ ↦ ∑ j, ψ j y * dist y (v j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hψ_m j).mul (continuous_id.dist continuous_const).measurable
  have hδ_sum :
      ∫ p, ((∑ j, ψ j p.2 * dist p.2 (v j)) + (∑ i, φ i p.1 * dist p.1 (w i))) ∂π = δ_W := by
    rw [integral_add hint_ψ hint_φ, hπ.isCoupling.integral_comp_snd hm_ψ.aestronglyMeasurable,
      hπ.isCoupling.integral_comp_fst hm_φ.aestronglyMeasurable, hψ_W1, hφ_W1, hδ_eq, add_comm]
  have hP_l1 : matrixL1Norm (P * V - W) ≤ ε := by
    have hc1 (k : δ) := (PiLp.proj (𝕜 := ℝ) 1 (fun _ : δ ↦ ℝ) k).integrable_comp
      (hπ.isCoupling.integrable_comp_fst (memLp_one_iff_integrable.mp hμ.memLp_id))
    have hc2 (k : δ) := (PiLp.proj (𝕜 := ℝ) 1 (fun _ : δ ↦ ℝ) k).integrable_comp
      (hπ.isCoupling.integrable_comp_snd (memLp_one_iff_integrable.mp hν.memLp_id))
    have hφ_c1 (i : ι) (k : δ) :
        Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1 * p.1 k) π :=
      (hc1 k).abs.mono' (((hφ_m i).comp measurable_fst).mul
        ((measurable_coord k).comp measurable_fst)).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 i p.1)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 i p.1))
    have hφ_c2 (i : ι) (k : δ) :
        Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1 * p.2 k) π :=
      (hc2 k).abs.mono' (((hφ_m i).comp measurable_fst).mul
        ((measurable_coord k).comp measurable_snd)).aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 i p.1)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 i p.1))
    have hφ_only (i : ι) : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1) π :=
      hπ.isCoupling.integrable_comp_fst (Integrable.of_bound (hφ_m i).aestronglyMeasurable 1
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 i x)]; exact hφ1 i x))
    have hPVW (i : ι) (k : δ) : (P * V - W) i k = ∫ p,
        (φ i p.1 * (∑ j, ψ j p.2 * (v j k - p.2 k)) + φ i p.1 * (p.1 k - w i k)) ∂π := by
      have hmart := integral_comp_fst_mul_sub_eq_zero hμ hν hπ k (hφ_m i)
        ⟨1, fun x ↦ by rw [abs_of_nonneg (hφ0 i x)]; exact hφ1 i x⟩
      have hPV_eq : (P * V) i k = ∫ p, φ i p.1 * (∑ j, ψ j p.2 * v j k) ∂π := by
        simp only [Matrix.mul_apply, P, V, Matrix.of_apply]
        have ht (j : κ) : (∫ p, φ i p.1 * ψ j p.2 ∂π) * v j k =
            ∫ p, φ i p.1 * (ψ j p.2 * v j k) ∂π := by
          rw [← integral_mul_const]; congr 1; ext; ring
        simp_rw [ht]; rw [← integral_finsetSum Finset.univ fun j _ ↦ by
          simpa only [mul_assoc] using (hP_int i j).mul_const (v j k)]
        congr 1; ext; rw [← Finset.mul_sum]
      have hW_eq : W i k = ∫ p, φ i p.1 * w i k ∂π := by
        simp only [W, Matrix.of_apply, ← hφ_int i,
          ← hπ.isCoupling.integral_comp_fst (hφ_m i).aestronglyMeasurable, integral_mul_const]
      have hA : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
          φ i p.1 * (∑ j, ψ j p.2 * v j k)) π := by
        simp_rw [Finset.mul_sum]; exact integrable_finsetSum Finset.univ fun j _ ↦ by
          simpa only [mul_assoc] using (hP_int i j).mul_const (v j k)
      have hB := (hφ_only i).mul_const (w i k)
      have hC : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1 * (p.2 k - p.1 k)) π :=
        by simp_rw [mul_sub]; exact (hφ_c2 i k).sub (hφ_c1 i k)
      have hAB : Integrable (fun a : EuclideanL1 δ × EuclideanL1 δ ↦
          φ i a.1 * (∑ j, ψ j a.2 * v j k) - φ i a.1 * w i k) π := hA.sub hB
      rw [Matrix.sub_apply, hPV_eq, hW_eq, ← sub_zero (_ - _), ← hmart,
        ← integral_sub hA hB, ← integral_sub hAB hC]
      refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
      have hsub : φ i p.1 * ((∑ j, ψ j p.2 * v j k) - p.2 k) =
          φ i p.1 * ∑ j, ψ j p.2 * (v j k - p.2 k) := by
        congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ_s p.2, one_mul]
      linarith [hsub]
    have hint_outer (i : ι) (k : δ) : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
        φ i p.1 * (∑ j, ψ j p.2 * |v j k - p.2 k|) + φ i p.1 * |p.1 k - w i k|) π := by
      have h1 : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
          φ i p.1 * ∑ j, ψ j p.2 * |v j k - p.2 k|) π := by
        simp_rw [Finset.mul_sum]; refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        have hm_abs : Measurable fun p : EuclideanL1 δ × EuclideanL1 δ ↦ |v j k - p.2 k| :=
          continuous_abs.measurable.comp (measurable_const.sub
            ((measurable_coord k).comp measurable_snd))
        refine (integrable_comp_mul_dist hν hπ.isCoupling.measurePreserving_snd (hψ_m j) (hψ0 j)
          (hψ1 j) (v j)).mono' ((((hφ_m i).comp measurable_fst).mul
          (((hψ_m j).comp measurable_snd).mul hm_abs)).aestronglyMeasurable)
          (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 i p.1)
          (mul_nonneg (hψ0 j p.2) (abs_nonneg _)))]
        calc φ i p.1 * (ψ j p.2 * |v j k - p.2 k|)
            ≤ ψ j p.2 * |p.2 k - v j k| := by
              rw [abs_sub_comm]
              exact mul_le_of_le_one_left (mul_nonneg (hψ0 j p.2) (abs_nonneg _)) (hφ1 i p.1)
          _ ≤ ψ j p.2 * dist p.2 (v j) := mul_le_mul_of_nonneg_left (by
              rw [euclideanL1_dist_eq]
              exact Finset.single_le_sum (f := fun k' ↦ |p.2 k' - v j k'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)) (hψ0 j p.2)
      have hm_abs2 : Measurable fun p : EuclideanL1 δ × EuclideanL1 δ ↦ |p.1 k - w i k| :=
        continuous_abs.measurable.comp (((measurable_coord k).comp measurable_fst).sub
          measurable_const)
      have h2 : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦ φ i p.1 * |p.1 k - w i k|) π :=
        (integrable_comp_mul_dist hμ hπ.isCoupling.measurePreserving_fst (hφ_m i)
          (hφ0 i) (hφ1 i) (w i)).mono' ((((hφ_m i).comp measurable_fst).mul
          hm_abs2).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
      · exact h1.add h2
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 i p.1) (abs_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (hφ0 i p.1); rw [euclideanL1_dist_eq]
        exact Finset.single_le_sum (f := fun k' ↦ |p.1 k' - w i k'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have hcell (i : ι) (k : δ) : |(P * V - W) i k| ≤ ∫ p,
        (φ i p.1 * (∑ j, ψ j p.2 * |v j k - p.2 k|) + φ i p.1 * |p.1 k - w i k|) ∂π := by
      rw [hPVW i k, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) (hint_outer i k) (.of_forall fun p ↦ ?_))
      dsimp only; rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_of_nonneg (hφ0 i p.1)]))
      rw [abs_mul, abs_of_nonneg (hφ0 i p.1)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (hφ0 i p.1)
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hψ0 j p.2)]
    rw [matrixL1Norm_def]
    have hsum_k (i : ι) := (integral_finsetSum Finset.univ fun k _ ↦ hint_outer i k).symm
    refine ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hcell i k).trans_eq ?_).trans
      (hδ_sum.trans_le hε)
    simp_rw [hsum_k]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_outer i k]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    · rw [← Finset.sum_mul, hφ_s p.1, one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, euclideanL1_dist_eq]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _)
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [euclideanL1_dist_eq]
  refine ⟨P, mem_motApproxFeasible_iff.mpr ⟨fun i j ↦ integral_nonneg fun p ↦
    mul_nonneg (hφ0 i p.1) (hψ0 j p.2), hP_marg, hP_l1⟩, ?_⟩
  intro Lip hLip h hh C
  have hh_int := integrable_lipschitz_cost hμ hν hπ.isCoupling hLip hh
  have hint1 : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
      ∑ i, ∑ j, φ i p.1 * ψ j p.2 * h (w i) (v j)) π := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hP_int i j).mul_const (h (w i) (v j))
  have hCP : ∫ p, ∑ i, ∑ j, φ i p.1 * ψ j p.2 * h (w i) (v j) ∂π = matrixDot C P := by
    rw [matrixDot_def, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hP_int i j).mul_const (h (w i) (v j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hP_int i j).mul_const (h (w i) (v j))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [C, P, Matrix.of_apply, integral_mul_const]; ring
  have hdiff : matrixDot C P - ∫ p, h p.1 p.2 ∂π =
      ∫ p, ∑ i, ∑ j, φ i p.1 * ψ j p.2 * (h (w i) (v j) - h p.1 p.2) ∂π := by
    rw [← hCP, ← integral_sub hint1 hh_int]
    refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
    have h1 : ∑ i, ∑ j, φ i p.1 * ψ j p.2 * h p.1 p.2 = h p.1 p.2 := by
      have : ∑ i, ∑ j, φ i p.1 * ψ j p.2 * h p.1 p.2 =
          (∑ i, φ i p.1) * (∑ j, ψ j p.2) * h p.1 p.2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [this, hφ_s p.1, hψ_s p.2, one_mul, one_mul]
    conv_lhs => rw [← h1]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have herr : |matrixDot C P - ∫ p, h p.1 p.2 ∂π| ≤ Lip * δ_W := by
    rw [hdiff, ← Real.norm_eq_abs]
    have hsum_int : Integrable (fun p : EuclideanL1 δ × EuclideanL1 δ ↦
        Lip * ((∑ j, ψ j p.2 * dist p.2 (v j)) + (∑ i, φ i p.1 * dist p.1 (w i)))) π :=
      (Integrable.add hint_ψ hint_φ).const_mul Lip
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hsum_int
      (.of_forall fun p ↦ ?_)).trans_eq (by rw [integral_const_mul, hδ_sum]))
    dsimp only; rw [Real.norm_eq_abs]
    calc |∑ i, ∑ j, φ i p.1 * ψ j p.2 * (h (w i) (v j) - h p.1 p.2)|
        ≤ ∑ i, ∑ j, φ i p.1 * ψ j p.2 * |h (w i) (v j) - h p.1 p.2| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hφ0 i p.1) (hψ0 j p.2))]))
      _ ≤ ∑ i, ∑ j, φ i p.1 * ψ j p.2 * (Lip * (dist (w i) p.1 + dist (v j) p.2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hh (w i) p.1 (v j) p.2) (mul_nonneg (hφ0 i p.1) (hψ0 j p.2))
      _ = Lip * ((∑ j, ψ j p.2 * dist p.2 (v j)) + (∑ i, φ i p.1 * dist p.1 (w i))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hL : ∑ i, ∑ j, φ i p.1 * ψ j p.2 * (Lip * dist (w i) p.1) =
              Lip * ∑ i, φ i p.1 * dist p.1 (w i) := by
            have ht (i : ι) : ∑ j, φ i p.1 * ψ j p.2 * (Lip * dist (w i) p.1) =
                Lip * (φ i p.1 * dist p.1 (w i)) := by
              rw [show ∑ j, φ i p.1 * ψ j p.2 * (Lip * dist (w i) p.1) =
                φ i p.1 * (∑ j, ψ j p.2) * (Lip * dist (w i) p.1) from by
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum], hψ_s p.2, mul_one, dist_comm]; ring
            simp_rw [ht, ← Finset.mul_sum]
          have hR : ∑ i, ∑ j, φ i p.1 * ψ j p.2 * (Lip * dist (v j) p.2) =
              Lip * ∑ j, ψ j p.2 * dist p.2 (v j) := by
            rw [Finset.sum_comm]
            have ht (j : κ) : ∑ i, φ i p.1 * ψ j p.2 * (Lip * dist (v j) p.2) =
                Lip * (ψ j p.2 * dist p.2 (v j)) := by
              rw [show ∑ i, φ i p.1 * ψ j p.2 * (Lip * dist (v j) p.2) =
                (∑ i, φ i p.1) * ψ j p.2 * (Lip * dist (v j) p.2) from by
                simp_rw [← Finset.sum_mul], hφ_s p.1, one_mul, dist_comm]; ring
            simp_rw [ht, ← Finset.mul_sum]
          rw [hL, hR]; ring
  exact ⟨herr, herr.trans (mul_le_mul_of_nonneg_left hε hLip)⟩

/-- Optimal-value upper bound corollary of `exists_mem_motApproxFeasible_and_cost_error`:
for any `Lip`-Lipschitz cost `h` and `ε ≥ W₁(μ, μHat) + W₁(ν, νHat)`, the LP minimum of
`motApproxFeasible r c V W ε` is bounded above by `∫ p, h p.1 p.2 ∂π + Lip * ε`. -/
theorem sInf_motApproxFeasible_le_integral_add
    {ι κ δ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    {r : ι → ℝ} {c : κ → ℝ} (hr : MeasureTheory.IsWeightVec r) (hc : MeasureTheory.IsWeightVec c)
    (w : ι → EuclideanL1 δ) (v : κ → EuclideanL1 δ)
    {μ ν : Measure (EuclideanL1 δ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} (hπ : IsContinuousMartingaleCoupling π μ ν)
    {ε : ℝ} (hε : (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal ≤ ε)
    {Lip : ℝ} (hLip : 0 ≤ Lip) (h : EuclideanL1 δ → EuclideanL1 δ → ℝ)
    (hh : ∀ x₁ x₂ y₁ y₂, |h x₁ y₁ - h x₂ y₂| ≤ Lip * (dist x₁ x₂ + dist y₁ y₂)) :
    let V : Matrix κ δ ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix ι δ ℝ := Matrix.of fun i k ↦ r i * w i k
    let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ h (w i) (v j)
    sInf (matrixDot C '' motApproxFeasible r c V W ε) ≤ ∫ p, h p.1 p.2 ∂π + Lip * ε := by
  intro V W C
  obtain ⟨P, hP_mem, hP_err⟩ :=
    exists_mem_motApproxFeasible_and_cost_error hr hc w v hμ hν hπ hε
  have hbdd : BddBelow (matrixDot C '' motApproxFeasible r c V W ε) :=
    ((isCompact_motApproxFeasible r c V W ε).image (by
      change Continuous fun Q : Matrix ι κ ℝ ↦ matrixDot C Q; simp_rw [funext (matrixDot_def C)]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop)).bddBelow
  exact (csInf_le hbdd ⟨P, hP_mem, rfl⟩).trans
    (sub_le_iff_le_add'.mp (abs_le.mp (hP_err hLip h hh).2).2)

end GuoOblojBridge

/-! ### 3. Concrete Non-Vacuity Witness on `EuclideanL1 (Fin 1)` -/

section Witness

/-- **Concrete Non-Vacuity Witness** on `EuclideanL1 (Fin 1)`:
takes `μ = ν = (1/2) δ_{-1} + (1/2) δ_1`, diagonal martingale coupling `π = μ.diagonalCoupling`,
`w = ![-9/10, 9/10]`, `v = ![-1, 1]`, `r = c = ![1/2, 1/2]`, `h x y = |x 0 - y 0|` (`Lip = 1`),
and verifies all hypotheses of `exists_mem_motApproxFeasible_and_cost_error` jointly together with
exact `δ_W = 1 / 10` and feasibility/error bounds at `ε = 1 / 10`. -/
theorem continuousBridge_fin_one_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → EuclideanL1 (Fin 1) :=
      ![WithLp.toLp 1 (fun _ ↦ (-1 + 1 / 10 : ℝ)), WithLp.toLp 1 (fun _ ↦ (1 - 1 / 10 : ℝ))]
    let v : Fin 2 → EuclideanL1 (Fin 1) :=
      ![WithLp.toLp 1 (fun _ ↦ (-1 : ℝ)), WithLp.toLp 1 (fun _ ↦ (1 : ℝ))]
    let μ : Measure (EuclideanL1 (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (v 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (v 1)
    let ν : Measure (EuclideanL1 (Fin 1)) := μ
    let π : Measure (EuclideanL1 (Fin 1) × EuclideanL1 (Fin 1)) := μ.diagonalCoupling
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i k ↦ r i * w i k
    let h : EuclideanL1 (Fin 1) → EuclideanL1 (Fin 1) → ℝ := fun x y ↦ |x 0 - y 0|
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ h (w i) (v j)
    let δ_W : ℝ := (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal
    MeasureTheory.IsWeightVec r ∧ MeasureTheory.IsWeightVec c ∧
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ ∧
      IsContinuousMartingaleCoupling π μ ν ∧ δ_W = 1 / 10 ∧
      ∃ P ∈ motApproxFeasible r c V W (1 / 10),
        |matrixDot C P - ∫ p, h p.1 p.2 ∂π| ≤ 1 / 10 := by
  intro r c w v μ ν π V W h C δ_W
  have hr : MeasureTheory.IsWeightVec r := (MeasureTheory.isWeightVec_iff r).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [r], by simp [r, Fin.sum_univ_two]; norm_num⟩
  have hμ_eq : μ = MeasureTheory.finiteProbMeasure v c := by
    rw [MeasureTheory.finiteProbMeasure_def, Fin.sum_univ_two]; simp [μ, c]
  have hμ_prob : IsProbabilityMeasure μ := hμ_eq ▸ isProbabilityMeasure_finiteProbMeasure v hr
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hμ_eq ▸ hr.hasFiniteMoment_finiteProbMeasure v 1
  have hπ := isContinuousMartingaleCoupling_diagonalCoupling μ
  have hWν : TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c) = 0 := by
    change TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure v c) = 0
    rw [← hμ_eq, TauCeti.wassersteinEDist_self]
  have hWμ_le : TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) ≤
      ENNReal.ofReal (1 / 10) := by
    classical
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top v w (MeasureTheory.isDiscreteCoupling_diag hr.nonneg)
    rw [ENNReal.toReal_one, ENNReal.rpow_one, ← hμ_eq] at hle
    refine hle.trans_eq ?_
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, ↓reduceIte, ENNReal.ofReal_zero,
      zero_mul, add_zero, one_ne_zero, zero_add, ENNReal.rpow_one, edist_dist,
      euclideanL1_dist_eq, Fin.sum_univ_one]
    simp only [v, w, r, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
    rw [show |(-1 : ℝ) - (-1 + 1 / 10)| = 1 / 10 by norm_num,
      show |(1 : ℝ) - (1 - 1 / 10)| = 1 / 10 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hWμ_ge : ENNReal.ofReal (1 / 10) ≤
      TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) := by
    refine TauCeti.le_wassersteinEDist fun σ hσ ↦ ?_
    have := hσ.isProbabilityMeasure
    have h1 : ∫⁻ z, edist z.1 z.2 ∂σ =
        eLpNorm (fun z : EuclideanL1 (Fin 1) × EuclideanL1 (Fin 1) ↦ edist z.1 z.2) 1 σ := by
      simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using (TauCeti.eLpNorm_rpow_eq_lintegral
        (μ := σ) (f := fun z : EuclideanL1 (Fin 1) × EuclideanL1 (Fin 1) ↦ edist z.1 z.2)
        one_ne_zero ENNReal.one_ne_top measurable_edist.aemeasurable).symm
    let f : EuclideanL1 (Fin 1) → ℝ := fun x ↦ |x 0|
    have hf_m : Measurable f := continuous_abs.measurable.comp (measurable_coord (0 : Fin 1))
    have hf1 : Integrable f μ := hμ_eq ▸ MeasureTheory.integrable_finiteProbMeasure v c f
    have hf2 := MeasureTheory.integrable_finiteProbMeasure w r f
    have hdiff : ∫ z, (f z.1 - f z.2) ∂σ = 1 / 10 := by
      rw [integral_sub (hσ.integrable_comp_fst hf1) (hσ.integrable_comp_snd hf2),
        hσ.integral_comp_fst hf_m.aestronglyMeasurable,
        hσ.integral_comp_snd hf_m.aestronglyMeasurable, hμ_eq,
        MeasureTheory.integral_finiteProbMeasure v hr.nonneg f,
        MeasureTheory.integral_finiteProbMeasure w hr.nonneg f]
      simp [f, v, w, r, Fin.sum_univ_two]; norm_num
    have hsub := TauCeti.memLp_sub_of_hasFiniteMoment (hσ.fst_eq ▸ hμ_mom)
      (hσ.snd_eq ▸ hr.hasFiniteMoment_finiteProbMeasure w 1)
    have hdist_σ :
        Integrable (fun z : EuclideanL1 (Fin 1) × EuclideanL1 (Fin 1) ↦ dist z.1 z.2) σ :=
      (memLp_one_iff_integrable.mp hsub).norm.congr
        (.of_forall fun z ↦ by dsimp only; rw [dist_comm, dist_eq_norm])
    have hle_real : 1 / 10 ≤ ∫ z, dist z.1 z.2 ∂σ := hdiff ▸ integral_mono
      ((hσ.integrable_comp_fst hf1).sub (hσ.integrable_comp_snd hf2)) hdist_σ fun z ↦ by
      dsimp only [f]; rw [euclideanL1_dist_eq, Fin.sum_univ_one]
      exact abs_sub_abs_le_abs_sub (z.1 0) (z.2 0)
    have hne : ∫⁻ z, edist z.1 z.2 ∂σ ≠ ⊤ := by
      rw [h1, eLpNorm_congr_eNorm_ae measurable_edist.aestronglyMeasurable
        (continuous_snd.sub continuous_fst).aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub, eNorm_sub_rev])]
      exact hsub.eLpNorm_ne_top
    rw [← h1, ← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal (hle_real.trans_eq ?_)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ dist_nonneg)
      (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun z ↦ (edist_dist z.1 z.2).symm
  have hδW_eq : δ_W = 1 / 10 := by
    simp only [δ_W, le_antisymm hWμ_le hWμ_ge, hWν, add_zero]; norm_num
  have hh_lip (x₁ x₂ y₁ y₂ : EuclideanL1 (Fin 1)) :
      |h x₁ y₁ - h x₂ y₂| ≤ 1 * (dist x₁ x₂ + dist y₁ y₂) := by
    rw [one_mul, euclideanL1_dist_eq, euclideanL1_dist_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      ((by ring_nf : |(x₁ 0 - y₁ 0) - (x₂ 0 - y₂ 0)| = |(x₁ 0 - x₂ 0) - (y₁ 0 - y₂ 0)|).trans_le
        (abs_sub _ _))
  have hc : MeasureTheory.IsWeightVec c := hr
  obtain ⟨P, hP_mem, hP_err⟩ :=
    exists_mem_motApproxFeasible_and_cost_error hr hc w v hμ_mom hμ_mom hπ hδW_eq.le
  exact ⟨hr, hc, hμ_prob, hμ_mom, hπ, hδW_eq, P, hP_mem,
    by simpa only [one_mul] using (hP_err zero_le_one h hh_lip).2⟩

end Witness

end Papers.arxiv_2508_17641
