module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2503_14447.LogLogisticIntegrals

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Borel-Measurable Compact-Domain MDPDEs and Restricted MDPDEs

This module constructs concrete Borel-measurable compact-domain empirical maximizers on
`EuclideanSpace ℝ (Fin 2)` and `ℝ` (`lexArgmaxOn`, `minArgmaxOn`) and defines the concrete joint,
univariate scale/shape, and composite-null restricted minimum density power divergence estimators
(`mdpdeJointOn`, `mdpdeAlphaOn`, `mdpdeBetaOn`, `rmdpdeOn`) with zero dependence on the unknown true
parameter, proving their Borel measurability and exact maximization on positive samples.

## Main declarations

- **Borel-measurable compact-domain argmax**: `lexArgmaxOn`, `isEmpiricalMaximizerOn_lexArgmaxOn`,
  `measurable_lexArgmaxOn`, `minArgmaxOn`, `isEmpiricalMaximizerOn_minArgmaxOn`,
  `measurable_minArgmaxOn`, `isCompact_inter_eq_on_compact`.
- **Concrete Borel-measurable MDPDEs & RMDPDE**: `mdpdeJointOn`, `mdpdeAlphaOn`, `mdpdeBetaOn`,
  `rmdpdeOn`, together with their `Measurable` and `IsEmpiricalMaximizerOn` theorems.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section 2, lines 153–215;
  Section 3, lines 444–531; Section 4.2, lines 902–915): unconstrained MDPDE
  $\hat{\theta}_{n,\tau}$, univariate MDPDEs $\hat{\alpha}_{n,\tau}, \hat{\beta}_{n,\tau}$, and
  restricted MDPDE $\tilde{\theta}_{n,\tau}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Borel-Measurable Lexicographic Argmax on Compact Subsets -/

/-- Lexicographically minimal maximizer of a real-valued function `g` on a nonempty compact subset
`K ⊆ EuclideanSpace ℝ (Fin 2)` (returning `0` outside that domain). -/
def lexArgmaxOn (K : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let M : ℝ := sSup (g '' K)
  let aStar : ℝ := sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' {θ ∈ K | g θ = M})
  let bStar : ℝ :=
    sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' {θ ∈ K | g θ = M ∧ θ 0 = aStar})
  !₂[aStar, bStar]

/-- Definitional unfolding of `lexArgmaxOn`. -/
theorem lexArgmaxOn_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lexArgmaxOn K g =
      let M : ℝ := sSup (g '' K)
      let aStar : ℝ := sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' {θ ∈ K | g θ = M})
      let bStar : ℝ :=
        sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' {θ ∈ K | g θ = M ∧ θ 0 = aStar})
      !₂[aStar, bStar] := by rfl

private lemma isCompact_eq_on_compact {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] {K : Set E} (hK : IsCompact K) {g : E → F} (hg : ContinuousOn g K) (c : F) :
    IsCompact {θ ∈ K | g θ = c} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hg' : Continuous (K.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hg
  have hcl : IsClosed {x : K | K.domRestrict g x = c} := isClosed_eq hg' continuous_const
  have heq : Subtype.val '' {x : K | K.domRestrict g x = c} = {θ ∈ K | g θ = c} := by
    ext θ; constructor
    · rintro ⟨⟨x, hxK⟩, hxeq, rfl⟩; exact ⟨hxK, hxeq⟩
    · rintro ⟨hθK, hθeq⟩; exact ⟨⟨θ, hθK⟩, hθeq, rfl⟩
  exact heq ▸ hcl.isCompact.image continuous_subtype_val

/-- For any compact `K` and `g` continuous on `K` into a Hausdorff space, `K ∩ {θ | g θ = c}` is
compact. -/
theorem isCompact_inter_eq_on_compact {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] {K : Set E} (hK : IsCompact K) {g : E → F} (hg : ContinuousOn g K) (c : F) :
    IsCompact (K ∩ {θ | g θ = c}) :=
  isCompact_eq_on_compact hK hg c

/-- When `K` is nonempty and compact and `g` is continuous on `K`, `lexArgmaxOn K g` is an exact
empirical maximizer of `g` on `K`. -/
theorem isEmpiricalMaximizerOn_lexArgmaxOn {K : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hKne : K.Nonempty) (hK : IsCompact K)
    (hg : ContinuousOn g K) :
    IsEmpiricalMaximizerOn K g (lexArgmaxOn K g) := by
  let M : ℝ := sSup (g '' K)
  have himg_comp : IsCompact (g '' K) := hK.image_of_continuousOn hg
  have hM_mem : M ∈ g '' K := himg_comp.sSup_mem (hKne.image g)
  have hM_ub : ∀ θ ∈ K, g θ ≤ M := fun θ hθ ↦ le_csSup himg_comp.bddAbove (mem_image_of_mem g hθ)
  let A₁ : Set (EuclideanSpace ℝ (Fin 2)) := {θ ∈ K | g θ = M}
  have hA₁_ne : A₁.Nonempty := by obtain ⟨θ, hθK, hθM⟩ := hM_mem; exact ⟨θ, hθK, hθM⟩
  have hA₁_comp : IsCompact A₁ := isCompact_eq_on_compact hK hg M
  let aStar : ℝ := sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' A₁)
  have ha_mem : aStar ∈ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' A₁ :=
    (hA₁_comp.image (PiLp.continuous_apply 2 _ 0)).sInf_mem (hA₁_ne.image _)
  let A₂ : Set (EuclideanSpace ℝ (Fin 2)) := {θ ∈ A₁ | θ 0 = aStar}
  have hA₂_ne : A₂.Nonempty := by obtain ⟨θ, hθA, hθ0⟩ := ha_mem; exact ⟨θ, hθA, hθ0⟩
  have hA₂_comp : IsCompact A₂ :=
    isCompact_eq_on_compact hA₁_comp (PiLp.continuous_apply 2 _ 0).continuousOn aStar
  let bStar : ℝ := sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' A₂)
  have hb_mem : bStar ∈ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' A₂ :=
    (hA₂_comp.image (PiLp.continuous_apply 2 _ 1)).sInf_mem (hA₂_ne.image _)
  obtain ⟨θStar, ⟨⟨hθK, hθM⟩, hθ0⟩, hθ1⟩ := hb_mem
  have heq : lexArgmaxOn K g = θStar := by
    rw [lexArgmaxOn_def]
    ext i; fin_cases i
    · simpa [M, A₁, aStar] using hθ0.symm
    · have hset : {θ ∈ K | g θ = M ∧ θ 0 = aStar} = A₂ := by
        ext θ; exact and_assoc.symm
      simpa [M, A₁, aStar, A₂, bStar, hset] using hθ1.symm
  rw [isEmpiricalMaximizerOn_iff, heq]
  exact ⟨hθK, fun θ hθ ↦ (hM_ub θ hθ).trans_eq hθM.symm⟩

private lemma exists_countable_nonempty_dense_of_compact {P : Type*} [PseudoMetricSpace P]
    {K : Set P} (hKne : K.Nonempty) (hK : IsCompact K) :
    ∃ D : Set P, D.Countable ∧ D.Nonempty ∧ D ⊆ K ∧ K ⊆ closure D := by
  have hnet : ∀ k : ℕ, ∃ F : Set P, F.Finite ∧ F ⊆ K ∧
      K ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      Metric.finite_approx_of_totallyBounded hK.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hFfin, hFsub, hFcov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  let D : Set P := {hKne.some} ∪ ⋃ k : ℕ, F k
  refine ⟨D, (countable_singleton _).union (countable_iUnion fun k ↦ (hF_fin k).countable),
    ⟨hKne.some, Or.inl rfl⟩, union_subset (singleton_subset_iff.mpr hKne.some_mem)
      (iUnion_subset hF_sub), fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hpc⟩ := mem_iUnion₂.mp (hF_cov k hp)
  refine ⟨c, Or.inr (mem_iUnion.mpr ⟨k, hcF⟩), ?_⟩
  rw [one_div] at hk
  exact (Metric.mem_ball.mp hpc).trans hk

/-- **Borel measurability of `lexArgmaxOn`**: if `K` is nonempty and compact, `g ω` is continuous
on `K` for every `ω`, and `ω ↦ g ω θ` is measurable for every `θ ∈ K`, then
`ω ↦ lexArgmaxOn K (g ω)` is Borel measurable. -/
theorem measurable_lexArgmaxOn {Ω : Type*} [MeasurableSpace Ω]
    {K : Set (EuclideanSpace ℝ (Fin 2))} {g : Ω → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hKne : K.Nonempty) (hK : IsCompact K)
    (hg_cont : ∀ ω, ContinuousOn (g ω) K)
    (hg_meas : ∀ θ ∈ K, Measurable (fun ω ↦ g ω θ)) :
    Measurable (fun ω ↦ lexArgmaxOn K (g ω)) := by
  obtain ⟨D, hD_cnt, hD_ne, hD_sub, hD_dense⟩ :=
    exists_countable_nonempty_dense_of_compact hKne hK
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_cnt.to_subtype
  let M : Ω → ℝ := fun ω ↦ sSup (g ω '' K)
  have hM_eq : ∀ ω, M ω = ⨆ d : D, g ω d.1 := fun ω ↦ by
    have hbddK : BddAbove (g ω '' K) := (hK.image_of_continuousOn (hg_cont ω)).bddAbove
    have hbddD : BddAbove (range fun d : D ↦ g ω d.1) := by
      refine hbddK.mono ?_; rintro _ ⟨d, rfl⟩; exact mem_image_of_mem _ (hD_sub d.2)
    refine le_antisymm (csSup_le (hKne.image _) ?_)
      (ciSup_le fun d ↦ le_csSup hbddK (mem_image_of_mem _ (hD_sub d.2)))
    rintro _ ⟨θ, hθK, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hg_cont ω) θ hθK ε hε
    obtain ⟨d, hdD, hd_dist⟩ := Metric.mem_closure_iff.mp (hD_dense hθK) δ hδ
    have h1 : |g ω d - g ω θ| < ε := hcont d (hD_sub hdD) (dist_comm θ d ▸ hd_dist)
    have h2 : g ω d ≤ ⨆ d' : D, g ω d'.1 := le_ciSup hbddD ⟨d, hdD⟩
    linarith [(abs_lt.mp h1).1]
  have hM_meas : Measurable M := by
    rw [funext hM_eq]; exact Measurable.iSup fun d : D ↦ hg_meas d.1 (hD_sub d.2)
  let aStar : Ω → ℝ := fun ω ↦
    sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' {θ ∈ K | g ω θ = M ω})
  have ha_iff : ∀ (ω : Ω) (t : ℝ), aStar ω ≤ t ↔
      ∀ k : ℕ, ∃ d : D, d.1 0 < t + ((k : ℝ) + 1)⁻¹ ∧ M ω - ((k : ℝ) + 1)⁻¹ < g ω d.1 := by
    intro ω t; constructor
    · intro hle k
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have himg := (hK.image_of_continuousOn (hg_cont ω)).sSup_mem (hKne.image _)
      have hA₁_ne : {θ ∈ K | g ω θ = M ω}.Nonempty := by
        obtain ⟨θ, hθK, hθM⟩ := himg; exact ⟨θ, hθK, hθM⟩
      have hA₁_comp := isCompact_eq_on_compact hK (hg_cont ω) (M ω)
      obtain ⟨θStar, ⟨hθK, hθM⟩, hθ0⟩ :=
        (hA₁_comp.image (PiLp.continuous_apply 2 _ 0)).sInf_mem (hA₁_ne.image _)
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hg_cont ω) θStar hθK _ hpos
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense hθK)
        (min δ ((k : ℝ) + 1)⁻¹) (lt_min hδ hpos)
      have hdist' : dist d θStar < min δ ((k : ℝ) + 1)⁻¹ := dist_comm θStar d ▸ hdist
      refine ⟨⟨d, hdD⟩, ?_, ?_⟩
      · have hc0 : |d 0 - θStar 0| ≤ dist d θStar := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (d - θStar) 0
        have hlt : dist d θStar < ((k : ℝ) + 1)⁻¹ := hdist'.trans_le (min_le_right _ _)
        have ha_le : θStar 0 ≤ t := hθ0.trans_le hle
        linarith [(abs_le.mp hc0).2]
      · have h1 := hcont d (hD_sub hdD) (hdist'.trans_le (min_le_left _ _))
        rw [Real.dist_eq, hθM] at h1; linarith [(abs_lt.mp h1).1]
    · intro hseq
      choose d hd1 hd2 using hseq
      obtain ⟨θStar, hθK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact fun k ↦ hD_sub (d k).2
      have hinv : Tendsto (fun m : ℕ ↦ (((φ m : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
      have hg_lim : Tendsto (fun m ↦ g ω (d (φ m)).1) atTop (𝓝 (g ω θStar)) :=
        (hg_cont ω θStar hθK).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Eventually.of_forall fun m ↦ hD_sub (d (φ m)).2))
      have hbddK := (hK.image_of_continuousOn (hg_cont ω)).bddAbove
      have hg_ub : ∀ m, g ω (d (φ m)).1 ≤ M ω := fun m ↦
        le_csSup hbddK (mem_image_of_mem _ (hD_sub (d (φ m)).2))
      have hg_lb : ∀ m, M ω - ((φ m : ℝ) + 1)⁻¹ ≤ g ω (d (φ m)).1 := fun m ↦ (hd2 (φ m)).le
      have hθM : g ω θStar = M ω := le_antisymm
        (le_of_tendsto hg_lim (Eventually.of_forall hg_ub))
        (le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub hinv) hg_lim
          (Eventually.of_forall hg_lb))
      have h0_lim : Tendsto (fun m ↦ (d (φ m)).1 0) atTop (𝓝 (θStar 0)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto θStar).comp hφ_lim
      have hθ0_le : θStar 0 ≤ t := le_of_tendsto_of_tendsto h0_lim
        (by simpa using tendsto_const_nhds.add hinv)
        (Eventually.of_forall fun m ↦ (hd1 (φ m)).le)
      have hbdd0 : BddBelow ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) '' {θ ∈ K | g ω θ = M ω}) :=
        (hK.image (PiLp.continuous_apply 2 _ 0)).bddBelow.mono (image_mono (sep_subset _ _))
      exact (csInf_le hbdd0 ⟨θStar, ⟨hθK, hθM⟩, rfl⟩).trans hθ0_le
  have ha_meas : Measurable aStar := measurable_of_Iic fun t ↦ by
    have hset : aStar ⁻¹' Iic t = ⋂ k : ℕ, ⋃ d : D,
        ({ω | d.1 0 < t + ((k : ℝ) + 1)⁻¹} ∩ {ω | M ω - ((k : ℝ) + 1)⁻¹ < g ω d.1}) := by
      ext ω; simp [ha_iff]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun d ↦
      (measurableSet_lt measurable_const measurable_const).inter
        (measurableSet_lt (hM_meas.sub measurable_const) (hg_meas d.1 (hD_sub d.2)))
  let bStar : Ω → ℝ := fun ω ↦
    sInf ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' {θ ∈ K | g ω θ = M ω ∧ θ 0 = aStar ω})
  have hb_iff : ∀ (ω : Ω) (t : ℝ), bStar ω ≤ t ↔
      ∀ k : ℕ, ∃ d : D, d.1 1 < t + ((k : ℝ) + 1)⁻¹ ∧
        |d.1 0 - aStar ω| < ((k : ℝ) + 1)⁻¹ ∧ M ω - ((k : ℝ) + 1)⁻¹ < g ω d.1 := by
    intro ω t; constructor
    · intro hle k
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hmax := isEmpiricalMaximizerOn_lexArgmaxOn hKne hK (hg_cont ω)
      let θStar := lexArgmaxOn K (g ω)
      have hθK : θStar ∈ K := hmax.1
      have hbddK := (hK.image_of_continuousOn (hg_cont ω)).bddAbove
      have hθM : g ω θStar = M ω := le_antisymm (le_csSup hbddK (mem_image_of_mem _ hθK))
        (csSup_le (hKne.image _) (by rintro _ ⟨p, hpK, rfl⟩; exact hmax.2 p hpK))
      have hθ0 : θStar 0 = aStar ω := rfl
      have hθ1 : θStar 1 = bStar ω := rfl
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hg_cont ω) θStar hθK _ hpos
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense hθK)
        (min δ ((k : ℝ) + 1)⁻¹) (lt_min hδ hpos)
      have hdist' : dist d θStar < min δ ((k : ℝ) + 1)⁻¹ := dist_comm θStar d ▸ hdist
      have hlt : dist d θStar < ((k : ℝ) + 1)⁻¹ := hdist'.trans_le (min_le_right _ _)
      have hc0 : |d 0 - θStar 0| ≤ dist d θStar := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (d - θStar) 0
      have hc1 : |d 1 - θStar 1| ≤ dist d θStar := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (d - θStar) 1
      refine ⟨⟨d, hdD⟩, ?_, ?_, ?_⟩
      · have hb_le : θStar 1 ≤ t := hθ1.trans_le hle
        linarith [(abs_le.mp hc1).2]
      · rw [← hθ0]; exact hc0.trans_lt hlt
      · have h1 := hcont d (hD_sub hdD) (hdist'.trans_le (min_le_left _ _))
        rw [Real.dist_eq, hθM] at h1; linarith [(abs_lt.mp h1).1]
    · intro hseq
      choose d hd1 hd0 hd2 using hseq
      obtain ⟨θStar, hθK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact fun k ↦ hD_sub (d k).2
      have hinv : Tendsto (fun m : ℕ ↦ (((φ m : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
      have hg_lim : Tendsto (fun m ↦ g ω (d (φ m)).1) atTop (𝓝 (g ω θStar)) :=
        (hg_cont ω θStar hθK).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Eventually.of_forall fun m ↦ hD_sub (d (φ m)).2))
      have hbddK := (hK.image_of_continuousOn (hg_cont ω)).bddAbove
      have hθM : g ω θStar = M ω := le_antisymm
        (le_of_tendsto hg_lim (Eventually.of_forall fun m ↦
          le_csSup hbddK (mem_image_of_mem _ (hD_sub (d (φ m)).2))))
        (le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub hinv) hg_lim
          (Eventually.of_forall fun m ↦ (hd2 (φ m)).le))
      have h0_lim : Tendsto (fun m ↦ |(d (φ m)).1 0 - aStar ω|) atTop (𝓝 |θStar 0 - aStar ω|) :=
        (((PiLp.continuous_apply 2 _ 0).tendsto θStar).comp hφ_lim |>.sub_const (aStar ω)).abs
      have hθ0 : θStar 0 = aStar ω := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        (le_of_tendsto_of_tendsto h0_lim hinv (Eventually.of_forall fun m ↦ (hd0 (φ m)).le))
        (abs_nonneg _)))
      have h1_lim : Tendsto (fun m ↦ (d (φ m)).1 1) atTop (𝓝 (θStar 1)) :=
        ((PiLp.continuous_apply 2 _ 1).tendsto θStar).comp hφ_lim
      have hθ1_le : θStar 1 ≤ t := le_of_tendsto_of_tendsto h1_lim
        (by simpa using tendsto_const_nhds.add hinv)
        (Eventually.of_forall fun m ↦ (hd1 (φ m)).le)
      have hbdd1 : BddBelow
          ((fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) '' {θ ∈ K | g ω θ = M ω ∧ θ 0 = aStar ω}) :=
        (hK.image (PiLp.continuous_apply 2 _ 1)).bddBelow.mono (image_mono (sep_subset _ _))
      exact (csInf_le hbdd1 ⟨θStar, ⟨hθK, hθM, hθ0⟩, rfl⟩).trans hθ1_le
  have hb_meas : Measurable bStar := measurable_of_Iic fun t ↦ by
    have hset : bStar ⁻¹' Iic t = ⋂ k : ℕ, ⋃ d : D,
        (({ω | d.1 1 < t + ((k : ℝ) + 1)⁻¹} ∩
          {ω | |d.1 0 - aStar ω| < ((k : ℝ) + 1)⁻¹}) ∩
          {ω | M ω - ((k : ℝ) + 1)⁻¹ < g ω d.1}) := by
      ext ω; simp [hb_iff, and_assoc]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun d ↦
      ((measurableSet_lt measurable_const measurable_const).inter
        (measurableSet_lt (continuous_abs.measurable.comp
          (measurable_const.sub ha_meas)) measurable_const)).inter
        (measurableSet_lt (hM_meas.sub measurable_const) (hg_meas d.1 (hD_sub d.2)))
  have hpi : Measurable (fun ω (i : Fin 2) ↦ ![aStar ω, bStar ω] i) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i; exacts [ha_meas, hb_meas]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp hpi

/-- Minimal maximizer of a real-valued function `g` on a nonempty compact subset `K ⊆ ℝ`, obtained
by embedding `K` onto the first axis of `EuclideanSpace ℝ (Fin 2)`. -/
def minArgmaxOn (K : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  (lexArgmaxOn ((fun a : ℝ ↦ !₂[a, (0 : ℝ)]) '' K) (fun θ ↦ g (θ 0))) 0

/-- Definitional unfolding of `minArgmaxOn`. -/
theorem minArgmaxOn_def (K : Set ℝ) (g : ℝ → ℝ) :
    minArgmaxOn K g =
      (lexArgmaxOn ((fun a : ℝ ↦ !₂[a, (0 : ℝ)]) '' K) (fun θ ↦ g (θ 0))) 0 := by rfl

private lemma continuous_embed_axis0 : Continuous (fun a : ℝ ↦ (!₂[a, (0 : ℝ)] :
    EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])

/-- `minArgmaxOn K g` is an exact empirical maximizer of `g` on any nonempty compact `K ⊆ ℝ`. -/
theorem isEmpiricalMaximizerOn_minArgmaxOn {K : Set ℝ} {g : ℝ → ℝ}
    (hKne : K.Nonempty) (hK : IsCompact K) (hg : ContinuousOn g K) :
    IsEmpiricalMaximizerOn K g (minArgmaxOn K g) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun a ↦ !₂[a, 0]
  have hmax := isEmpiricalMaximizerOn_lexArgmaxOn (hKne.image emb)
    (hK.image continuous_embed_axis0)
    (hg.comp (PiLp.continuous_apply 2 _ 0).continuousOn fun _ ⟨a, ha, h⟩ ↦ by simpa [emb, ← h])
  obtain ⟨aStar, haStarK, heq⟩ := hmax.1
  have heq' : emb aStar = lexArgmaxOn (emb '' K) (fun θ ↦ g (θ 0)) := heq
  have ha0 : minArgmaxOn K g = aStar := by rw [minArgmaxOn_def, ← heq']; simp [emb]
  rw [isEmpiricalMaximizerOn_iff, ha0]
  refine ⟨haStarK, fun a ha ↦ ?_⟩
  have h := hmax.2 (emb a) (mem_image_of_mem emb ha)
  simpa [← heq, emb] using h

/-- Borel measurability of `ω ↦ minArgmaxOn K (g ω)` on a nonempty compact `K ⊆ ℝ`. -/
theorem measurable_minArgmaxOn {Ω : Type*} [MeasurableSpace Ω] {K : Set ℝ}
    {g : Ω → ℝ → ℝ} (hKne : K.Nonempty) (hK : IsCompact K)
    (hg_cont : ∀ ω, ContinuousOn (g ω) K)
    (hg_meas : ∀ a ∈ K, Measurable (fun ω ↦ g ω a)) :
    Measurable (fun ω ↦ minArgmaxOn K (g ω)) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun a ↦ !₂[a, 0]
  have h2 := measurable_lexArgmaxOn (K := emb '' K) (g := fun ω θ ↦ g ω (θ 0))
    (hKne.image emb) (hK.image continuous_embed_axis0)
    (fun ω ↦ (hg_cont ω).comp (PiLp.continuous_apply 2 _ 0).continuousOn
      fun _ ⟨a, ha, h⟩ ↦ by simpa [emb, ← h])
    (fun _ ⟨a, ha, h⟩ ↦ by simpa [emb, ← h] using hg_meas a ha)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp h2

/-! ### 2. Concrete Borel-Measurable Joint, Univariate, and Restricted MDPDEs -/

private lemma continuousAt_gamma_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m ↦ by
    linarith [hx, Nat.cast_nonneg (α := ℝ) m]).continuousAt

private lemma continuousAt_finset_sum {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → E → ℝ} {x₀ : E} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) X` on the valid parameter domain
whenever all sample observations `X i` are strictly positive. -/
theorem continuousOn_llEmpiricalDPDObjective {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ i, 0 < X i) :
    ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) X)
      {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ} := by
  intro θ₀ hθ₀
  have hc0 : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) θ₀ :=
    (PiLp.continuous_apply 2 _ 0).continuousAt
  have hc1 : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) θ₀ :=
    (PiLp.continuous_apply 2 _ 1).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  rcases hτ.eq_or_lt with rfl | hτpos
  · simp only [llEmpiricalDPDObjective_zero]
    refine continuousAt_const.mul (continuousAt_finset_sum Finset.univ fun i _ ↦ ?_)
    have hxa : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ X i / θ 0) θ₀ :=
      continuousAt_const.div hc0 hθ₀.1.ne'
    have hpow : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (X i / θ 0) ^ (θ 1)) θ₀ :=
      ContinuousAt.rpow hxa hc1 (Or.inl (div_pos (hX i) hθ₀.1).ne')
    exact (((hc1.log hθ₀.2.1.ne').add
      (hc1.mul (hxa.log (div_pos (hX i) hθ₀.1).ne'))).sub
      (continuousAt_const.mul ((continuousAt_const.add hpow).log
        (add_pos zero_lt_one (Real.rpow_pos_of_pos (div_pos (hX i) hθ₀.1) (θ₀ 1))).ne'))).sub
      continuousAt_const
  · simp only [llEmpiricalDPDObjective_pos hτpos]
    have hP : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llBetaP (θ 1) τ) θ₀ := by
      simp only [llBetaP_def]
      exact (((hc1.mul continuousAt_const).add continuousAt_const).add hc1).div hc1 hθ₀.2.1.ne'
    have hQ : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llBetaQ (θ 1) τ) θ₀ := by
      simp only [llBetaQ_def]
      exact (((hc1.mul continuousAt_const).sub continuousAt_const).add hc1).div hc1 hθ₀.2.1.ne'
    have hPpos := llBetaP_pos hθ₀.2.1 hτpos.le
    have hQpos := llBetaQ_pos hθ₀.2.1 hθ₀.2.2
    have hΓ : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContinuousAt f θ₀ → 0 < f θ₀ →
        ContinuousAt (fun θ ↦ Real.Gamma (f θ)) θ₀ := fun hf hpos ↦ by
      simpa only [Function.comp_def] using (continuousAt_gamma_pos hpos).comp hf
    have hGP := hΓ hP hPpos
    have hGQ := hΓ hQ hQpos
    have hGPQ := hΓ (f := fun θ ↦ llBetaP (θ 1) τ + llBetaQ (θ 1) τ) (hP.add hQ)
      (add_pos hPpos hQpos)
    have hbeta : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.beta (llBetaP (θ 1) τ) (llBetaQ (θ 1) τ)) θ₀ := by
      simpa [ProbabilityTheory.beta] using show ContinuousAt
        (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          Real.Gamma (llBetaP (θ 1) τ) * Real.Gamma (llBetaQ (θ 1) τ) /
            Real.Gamma (llBetaP (θ 1) τ + llBetaQ (θ 1) τ)) θ₀ by
        fun_prop (disch := exact (Real.Gamma_pos_of_pos (add_pos hPpos hQpos)).ne')
    have hpen : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (θ 1 / θ 0) ^ τ * ProbabilityTheory.beta (llBetaP (θ 1) τ) (llBetaQ (θ 1) τ)) θ₀ :=
      ((hc1.div hc0 hθ₀.1.ne').rpow_const (Or.inl (div_pos hθ₀.2.1 hθ₀.1).ne')).mul hbeta
    refine continuousAt_const.mul (continuousAt_finset_sum Finset.univ fun i _ ↦ ?_)
    have hnum : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (1 + 1 / τ) * (θ 1) ^ τ * (θ 0) ^ (τ * θ 1) * (X i) ^ (τ * (θ 1 - 1))) θ₀ :=
      (((continuousAt_const.mul (hc1.rpow_const (Or.inl hθ₀.2.1.ne'))).mul
        (hc0.rpow (continuousAt_const.mul hc1) (Or.inl hθ₀.1.ne'))).mul
        (continuousAt_const.rpow (continuousAt_const.mul (hc1.sub continuousAt_const))
          (Or.inl (hX i).ne')))
    have hden_pos : 0 < (X i) ^ (θ₀ 1) + (θ₀ 0) ^ (θ₀ 1) := by
      have := Real.rpow_pos_of_pos (hX i) (θ₀ 1)
      have := Real.rpow_pos_of_pos hθ₀.1 (θ₀ 1)
      positivity
    have hden : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ((X i) ^ (θ 1) + (θ 0) ^ (θ 1)) ^ (2 * τ)) θ₀ :=
      ((continuousAt_const.rpow hc1 (Or.inl (hX i).ne')).add
        (hc0.rpow hc1 (Or.inl hθ₀.1.ne'))).rpow_const (Or.inl hden_pos.ne')
    exact ((hnum.div hden (Real.rpow_pos_of_pos hden_pos (2 * τ)).ne').sub hpen).sub
      continuousAt_const

/-- Sample measurability of `X ↦ llEmpiricalDPDObjective τ α β X`. -/
theorem measurable_llEmpiricalDPDObjective_sample {Ω : Type*} [MeasurableSpace Ω]
    (τ α β : ℝ) {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ llEmpiricalDPDObjective τ α β (fun i ↦ X i ω)) := by
  by_cases hτ : τ = 0
  · subst hτ; simp only [llEmpiricalDPDObjective_zero]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hi := hX i; fun_prop
  · simp only [llEmpiricalDPDObjective_def, ite_eq_right hτ]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hi := hX i; fun_prop

/-- Guarded empirical DPD objective (equal to `llEmpiricalDPDObjective` whenever all sample points
are positive, and `0` otherwise so that parameter continuity holds for all `ω`). -/
def llGuardedEmpiricalDPDObjective (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  if ∀ i, 0 < X i then llEmpiricalDPDObjective τ α β X else 0

/-- Definitional unfolding of `llGuardedEmpiricalDPDObjective`. -/
theorem llGuardedEmpiricalDPDObjective_def (τ α β : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    llGuardedEmpiricalDPDObjective τ α β X =
      if ∀ i, 0 < X i then llEmpiricalDPDObjective τ α β X else 0 := by rfl

/-- Concrete Borel-measurable joint MDPDE $(\hat{\alpha}_{n,\tau}, \hat{\beta}_{n,\tau})$ on a
compact parameter set `K ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def mdpdeJointOn (τ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  lexArgmaxOn K (fun θ ↦ llGuardedEmpiricalDPDObjective τ (θ 0) (θ 1) X)

/-- Definitional unfolding of `mdpdeJointOn`. -/
theorem mdpdeJointOn_def (τ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (X : Fin n → ℝ) :
    mdpdeJointOn τ K X =
      lexArgmaxOn K (fun θ ↦ llGuardedEmpiricalDPDObjective τ (θ 0) (θ 1) X) := by rfl

/-- Concrete Borel-measurable 1D scale MDPDE $\hat{\alpha}_{n,\tau}$ (for known shape $\beta_0$) on
a compact set `Kα ⊆ ℝ`. -/
def mdpdeAlphaOn (τ β₀ : ℝ) (Kα : Set ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  minArgmaxOn Kα (fun α ↦ llGuardedEmpiricalDPDObjective τ α β₀ X)

/-- Definitional unfolding of `mdpdeAlphaOn`. -/
theorem mdpdeAlphaOn_def (τ β₀ : ℝ) (Kα : Set ℝ) {n : ℕ} (X : Fin n → ℝ) :
    mdpdeAlphaOn τ β₀ Kα X =
      minArgmaxOn Kα (fun α ↦ llGuardedEmpiricalDPDObjective τ α β₀ X) := by rfl

/-- Concrete Borel-measurable 1D shape MDPDE $\hat{\beta}_{n,\tau}$ (for known scale $\alpha_0$) on
a compact set `Kβ ⊆ ℝ`. -/
def mdpdeBetaOn (τ α₀ : ℝ) (Kβ : Set ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  minArgmaxOn Kβ (fun β ↦ llGuardedEmpiricalDPDObjective τ α₀ β X)

/-- Definitional unfolding of `mdpdeBetaOn`. -/
theorem mdpdeBetaOn_def (τ α₀ : ℝ) (Kβ : Set ℝ) {n : ℕ} (X : Fin n → ℝ) :
    mdpdeBetaOn τ α₀ Kβ X =
      minArgmaxOn Kβ (fun β ↦ llGuardedEmpiricalDPDObjective τ α₀ β X) := by rfl

/-- Concrete Borel-measurable composite-null restricted MDPDE $\tilde{\theta}_{n,\tau}$ maximizing
`llEmpiricalDPDObjective` over `K ∩ {θ | m θ = 0}`. -/
def rmdpdeOn (τ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)) {n : ℕ} (X : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  mdpdeJointOn τ (K ∩ {θ | m θ = 0}) X

/-- Definitional unfolding of `rmdpdeOn`. -/
theorem rmdpdeOn_def (τ : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) {r : ℕ}
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)) {n : ℕ} (X : Fin n → ℝ) :
    rmdpdeOn τ K m X = mdpdeJointOn τ (K ∩ {θ | m θ = 0}) X := by rfl

private lemma measurableSet_forall_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    MeasurableSet {ω : Ω | ∀ i : Fin n, 0 < X i ω} := by
  have heq : {ω : Ω | ∀ i : Fin n, 0 < X i ω} = ⋂ i : Fin n, {ω | 0 < X i ω} := by ext ω; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hX i)

/-- Borel measurability of `ω ↦ mdpdeJointOn τ K (fun i ↦ X i ω)`. -/
theorem measurable_mdpdeJointOn {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty) (hK : IsCompact K)
    (hKdom : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ})
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ mdpdeJointOn τ K (fun i ↦ X i ω)) := by
  refine measurable_lexArgmaxOn hKne hK (fun ω ↦ ?_) (fun θ _ ↦ ?_)
  · by_cases hpos : ∀ i, 0 < X i ω
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_left hpos]
      exact (continuousOn_llEmpiricalDPDObjective hτ hpos).mono hKdom
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_right hpos]; exact continuousOn_const
  · simp only [llGuardedEmpiricalDPDObjective_def]
    exact Measurable.ite (measurableSet_forall_pos hX)
      (measurable_llEmpiricalDPDObjective_sample τ (θ 0) (θ 1) hX) measurable_const

/-- For any positive sample `∀ i, 0 < X i`, `mdpdeJointOn τ K X` maximizes `llEmpiricalDPDObjective`
on `K`. -/
theorem isEmpiricalMaximizerOn_mdpdeJointOn {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKne : K.Nonempty) (hK : IsCompact K)
    (hKdom : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ})
    {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    IsEmpiricalMaximizerOn K (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) X)
      (mdpdeJointOn τ K X) := by
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ llGuardedEmpiricalDPDObjective τ (θ 0) (θ 1) X) =
      fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) X := by
    ext θ; simp [llGuardedEmpiricalDPDObjective_def, hX]
  rw [mdpdeJointOn_def, hfn]
  exact isEmpiricalMaximizerOn_lexArgmaxOn hKne hK
    ((continuousOn_llEmpiricalDPDObjective hτ hX).mono hKdom)

/-- Borel measurability of `ω ↦ rmdpdeOn τ K m (fun i ↦ X i ω)` when `m` is continuous on `K`. -/
theorem measurable_rmdpdeOn {Ω : Type*} [MeasurableSpace Ω] {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hKne : (K ∩ {θ | m θ = 0}).Nonempty) (hK : IsCompact K) (hm_cont : ContinuousOn m K)
    (hKdom : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ})
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ rmdpdeOn τ K m (fun i ↦ X i ω)) :=
  measurable_mdpdeJointOn hτ hKne (isCompact_inter_eq_on_compact hK hm_cont 0)
    (inter_subset_left.trans hKdom) hX

/-- For any positive sample `∀ i, 0 < X i`, `rmdpdeOn τ K m X` maximizes `llEmpiricalDPDObjective`
on `K ∩ {θ | m θ = 0}`. -/
theorem isEmpiricalMaximizerOn_rmdpdeOn {τ : ℝ} (hτ : 0 ≤ τ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} {r : ℕ}
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin r)}
    (hKne : (K ∩ {θ | m θ = 0}).Nonempty) (hK : IsCompact K) (hm_cont : ContinuousOn m K)
    (hKdom : K ⊆ {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ})
    {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    IsEmpiricalMaximizerOn (K ∩ {θ | m θ = 0})
      (fun θ ↦ llEmpiricalDPDObjective τ (θ 0) (θ 1) X) (rmdpdeOn τ K m X) :=
  isEmpiricalMaximizerOn_mdpdeJointOn hτ hKne (isCompact_inter_eq_on_compact hK hm_cont 0)
    (inter_subset_left.trans hKdom) hX

/-- Borel measurability of `ω ↦ mdpdeAlphaOn τ β₀ Kα (fun i ↦ X i ω)`. -/
theorem measurable_mdpdeAlphaOn {Ω : Type*} [MeasurableSpace Ω] {τ β₀ : ℝ}
    (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {Kα : Set ℝ} (hKne : Kα.Nonempty) (hK : IsCompact Kα) (hKpos : Kα ⊆ Set.Ioi 0)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ mdpdeAlphaOn τ β₀ Kα (fun i ↦ X i ω)) := by
  refine measurable_minArgmaxOn hKne hK (fun ω ↦ ?_) (fun α _ ↦ ?_)
  · by_cases hpos : ∀ i, 0 < X i ω
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_left hpos]
      let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[α, β₀]
      have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
      exact (continuousOn_llEmpiricalDPDObjective hτ hpos).comp hemb.continuousOn
        fun α hα ↦ ⟨hKpos hα, hβ₀, hmom⟩
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_right hpos]; exact continuousOn_const
  · simp only [llGuardedEmpiricalDPDObjective_def]
    exact Measurable.ite (measurableSet_forall_pos hX)
      (measurable_llEmpiricalDPDObjective_sample τ α β₀ hX) measurable_const

/-- For any positive sample `∀ i, 0 < X i`, `mdpdeAlphaOn τ β₀ Kα X` maximizes
`α ↦ llEmpiricalDPDObjective τ α β₀ X` on `Kα`. -/
theorem isEmpiricalMaximizerOn_mdpdeAlphaOn {τ β₀ : ℝ} (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ τ) {Kα : Set ℝ} (hKne : Kα.Nonempty) (hK : IsCompact Kα)
    (hKpos : Kα ⊆ Set.Ioi 0) {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    IsEmpiricalMaximizerOn Kα (fun α ↦ llEmpiricalDPDObjective τ α β₀ X)
      (mdpdeAlphaOn τ β₀ Kα X) := by
  have hfn : (fun α : ℝ ↦ llGuardedEmpiricalDPDObjective τ α β₀ X) =
      fun α ↦ llEmpiricalDPDObjective τ α β₀ X := by
    ext α; simp [llGuardedEmpiricalDPDObjective_def, hX]
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[α, β₀]
  have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const])
  rw [mdpdeAlphaOn_def, hfn]
  exact isEmpiricalMaximizerOn_minArgmaxOn hKne hK
    ((continuousOn_llEmpiricalDPDObjective hτ hX).comp hemb.continuousOn
      fun α hα ↦ ⟨hKpos hα, hβ₀, hmom⟩)

/-- Borel measurability of `ω ↦ mdpdeBetaOn τ α₀ Kβ (fun i ↦ X i ω)`. -/
theorem measurable_mdpdeBetaOn {Ω : Type*} [MeasurableSpace Ω] {τ α₀ : ℝ}
    (hα₀ : 0 < α₀) (hτ : 0 ≤ τ) {Kβ : Set ℝ} (hKne : Kβ.Nonempty) (hK : IsCompact Kβ)
    (hKdom : Kβ ⊆ {β | 0 < β ∧ dpdMomentCondition β τ})
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ mdpdeBetaOn τ α₀ Kβ (fun i ↦ X i ω)) := by
  refine measurable_minArgmaxOn hKne hK (fun ω ↦ ?_) (fun β _ ↦ ?_)
  · by_cases hpos : ∀ i, 0 < X i ω
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_left hpos]
      let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[α₀, β]
      have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
      exact (continuousOn_llEmpiricalDPDObjective hτ hpos).comp hemb.continuousOn
        fun β hβ ↦ ⟨hα₀, (hKdom hβ).1, (hKdom hβ).2⟩
    · simp only [llGuardedEmpiricalDPDObjective_def, ite_eq_right hpos]; exact continuousOn_const
  · simp only [llGuardedEmpiricalDPDObjective_def]
    exact Measurable.ite (measurableSet_forall_pos hX)
      (measurable_llEmpiricalDPDObjective_sample τ α₀ β hX) measurable_const

/-- For any positive sample `∀ i, 0 < X i`, `mdpdeBetaOn τ α₀ Kβ X` maximizes
`β ↦ llEmpiricalDPDObjective τ α₀ β X` on `Kβ`. -/
theorem isEmpiricalMaximizerOn_mdpdeBetaOn {τ α₀ : ℝ} (hα₀ : 0 < α₀) (hτ : 0 ≤ τ)
    {Kβ : Set ℝ} (hKne : Kβ.Nonempty) (hK : IsCompact Kβ)
    (hKdom : Kβ ⊆ {β | 0 < β ∧ dpdMomentCondition β τ})
    {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, 0 < X i) :
    IsEmpiricalMaximizerOn Kβ (fun β ↦ llEmpiricalDPDObjective τ α₀ β X)
      (mdpdeBetaOn τ α₀ Kβ X) := by
  have hfn : (fun β : ℝ ↦ llGuardedEmpiricalDPDObjective τ α₀ β X) =
      fun β ↦ llEmpiricalDPDObjective τ α₀ β X := by
    ext β; simp [llGuardedEmpiricalDPDObjective_def, hX]
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun β ↦ !₂[α₀, β]
  have hemb : Continuous emb := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i; exacts [continuous_const, continuous_id])
  rw [mdpdeBetaOn_def, hfn]
  exact isEmpiricalMaximizerOn_minArgmaxOn hKne hK
    ((continuousOn_llEmpiricalDPDObjective hτ hX).comp hemb.continuousOn
      fun β hβ ↦ ⟨hα₀, (hKdom hβ).1, (hKdom hβ).2⟩)

end Papers.arxiv_2503_14447

end
