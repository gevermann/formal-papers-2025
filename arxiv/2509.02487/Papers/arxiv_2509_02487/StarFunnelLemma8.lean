module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02487.StarFunnelBehavior

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Funnel Exit Behavior (Lemma 8) and Radial-Separation Descent

Formalizes Lemma 8 (`\label{lemma:behaviour_of_x_in_Ri}`, Appendix A.11) and the consecutive
funnel exit/entry radial-separation decrease (`main.tex`, Section 5.3 / Appendix A.9) for
`arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».star_behaviour_in_funnel`: finite-time exit from `R_i` through
  `P(x_d, R_i)` for active obstacles (`i ∈ I_a`) and permanent escape from `R_i` for inactive
  obstacles (`i ∈ I \ I_a`) when `κ > κ_i` (Lemma 8).
* `Papers.«arxiv-2509.02487».star_radialSep_exit_le_entry`: non-increase of `d_s(x(t), x_d)`
  between entry into `R_i` and exit through `P(x_d, R_i)`.
* `Papers.«arxiv-2509.02487».star_radialSep_strictly_decreases_between_funnels`: strict decrease
  of `d_s(x(t), x_d)` along an excursion in `M_0 \ R` between consecutive funnels `R_i` and
  `R_j` (`j ≠ i`).

## Source correspondence

* Lemma 8 (`\label{lemma:behaviour_of_x_in_Ri}`, Appendix A.11):
  `Papers.«arxiv-2509.02487».star_behaviour_in_funnel`.
* Funnel exit/entry radial-separation bounds (`main.tex`, Appendix A.9):
  `Papers.«arxiv-2509.02487».star_radialSep_exit_le_entry`,
  `Papers.«arxiv-2509.02487».star_radialSep_strictly_decreases_between_funnels`.
-/

namespace Papers.arxiv_2509_02487

open Metric Set Filter Topology
open scoped RealInnerProductSpace Real

public section

section FunnelLemma8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma isClosed_erodedFreeSpace_eps (P : StarControlParams E ι) :
    IsClosed (erodedFreeSpace P.ε (combinedUnsafeSet P.U)) := by
  have heq : erodedFreeSpace P.ε (combinedUnsafeSet P.U) =
      {x : sphere (0 : E) 1 | ∀ a ∈ combinedUnsafeSet P.U, P.ε ≤ sphericalSep (x : E) (a : E)} := by
    ext x
    simp only [mem_erodedFreeSpace, mem_ofPred_eq, and_iff_right_iff_imp]
    intro hall hti
    have hmem : x ∈ combinedUnsafeSet P.U := interior_subset hti
    have hle := hall x hmem
    rw [sphericalSep_self x.2] at hle
    linarith [P.hε_pos]
  rw [heq]
  have hrew :
      {x : sphere (0 : E) 1 | ∀ a ∈ combinedUnsafeSet P.U, P.ε ≤ sphericalSep (x : E) (a : E)} =
        ⋂ a ∈ combinedUnsafeSet P.U,
          {x : sphere (0 : E) 1 | P.ε ≤ sphericalSep (x : E) (a : E)} := by
    ext x; simp
  rw [hrew]
  refine isClosed_biInter fun a _ ↦ isClosed_le continuous_const ?_
  simp only [sphericalSep_def]; fun_prop

private lemma not_tendsto_starVSet_in_funnel [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) (i : ι) :
    ∃ κ_i > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ') (_hκ_gt : κ_i < κ'),
      let P' := P.withKappa κ' hκ'
      ∀ {y₀ : sphere (0 : E) 1},
        y₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) →
        (∀ s ≥ 0, starFlow P' s y₀ ∈ starFunnelR P i) →
        ¬Tendsto (fun s : ℝ ↦ sphericalSetSep (starFlow P' s y₀) (starVSet P i)) atTop (𝓝 0) := by
  obtain ⟨κ_i, hκi_pos, hfact4⟩ := star_radialSep_deriv_le_neg_on_VSet P hsep i
  refine ⟨κ_i, hκi_pos, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  dsimp only
  set P' := P.withKappa κ' hκ'
  obtain ⟨ζ_i, hζi_pos, hV_bound⟩ := hfact4 hκ' hκ_gt
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hV_ne : (starVSet P i).Nonempty := ⟨P.g i, Or.inl (left_mem_geodesicSet (P.g i) P.xd)⟩
  let g_rate : sphere (0 : E) 1 → ℝ := fun x ↦
    ⟪(P.xd : E), sphereProj (x : E) (starControl P' x)⟫
  have hg_cont : ContinuousOn g_rate (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
    have hctrl_cont := continuousOn_starControl P'
    intro x hx
    have h1 : ContinuousWithinAt (fun z : sphere (0 : E) 1 ↦
        (starControl P' z) - ⟪(z : E), starControl P' z⟫ • (z : E))
        (erodedFreeSpace 0 (combinedUnsafeSet P.U)) x :=
      (hctrl_cont x hx).sub
        (((continuous_subtype_val.continuousWithinAt.inner (hctrl_cont x hx))).smul
          continuous_subtype_val.continuousWithinAt)
    have h2 : ContinuousWithinAt g_rate (erodedFreeSpace 0 (combinedUnsafeSet P.U)) x := by
      simpa only [g_rate, sphereProj_apply] using continuousWithinAt_const.inner h1
    exact h2
  obtain ⟨ν, hν_pos, hν_bound⟩ : ∃ ν > 0,
      ∀ x ∈ dilation ν (starVSet P i) ∩ starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U),
        ζ_i / 2 ≤ g_rate x := by
    by_contra! hall
    have hex_n : ∀ n : ℕ, ∃ x : sphere (0 : E) 1,
        x ∈ dilation (1 / ((n : ℝ) + 1)) (starVSet P i) ∩
          starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U) ∧
        g_rate x < ζ_i / 2 := fun n ↦ hall (1 / ((n : ℝ) + 1)) (by positivity)
    choose xn hxn_mem hxn_lt using hex_n
    obtain ⟨xStar, _, φ, hφ_mono, hx_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := xn) (fun _ ↦ mem_univ _)
    have hxStar_V : xStar ∈ starVSet P i := by
      have hsep_lim : Tendsto (fun n ↦ sphericalSetSep (xn (φ n)) (starVSet P i)) atTop
          (𝓝 (sphericalSetSep xStar (starVSet P i))) :=
        (lipschitzWith_sphericalSetSep hV_ne).continuous.continuousAt.tendsto.comp hx_lim
      have hsep_le : sphericalSetSep xStar (starVSet P i) ≤ 0 := by
        refine le_of_tendsto_of_tendsto (f := fun n ↦ sphericalSetSep (xn (φ n)) (starVSet P i))
          (g := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) hsep_lim
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ ?_)
        have h1 := (hxn_mem (φ n)).1.1.2
        have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          gcongr; exact_mod_cast hφ_mono.id_le n
        exact h1.trans h2
      obtain ⟨a, haV, ha_eq⟩ := exists_mem_sphericalSetSep_eq xStar (isClosed_starVSet P i) hV_ne
      have hxa : (xStar : E) = (a : E) :=
        (sphericalSep_eq_zero_iff xStar.2 a.2).1
          (le_antisymm (ha_eq ▸ hsep_le) (sphericalSep_nonneg xStar.2 a.2))
      exact Subtype.ext hxa ▸ haV
    have hxStar_R : xStar ∈ starFunnelR P i :=
      (isClosed_starFunnelR P i).isSeqClosed (fun n ↦ (hxn_mem (φ n)).1.2) hx_lim
    have hxStar_M₀ : xStar ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
      (isClosed_erodedFreeSpace 0 (combinedUnsafeSet P.U)).isSeqClosed
        (fun n ↦ (hxn_mem (φ n)).2) hx_lim
    have hlim_g : Tendsto (fun n ↦ g_rate (xn (φ n))) atTop (𝓝 (g_rate xStar)) :=
      (hg_cont xStar hxStar_M₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (Eventually.of_forall fun n ↦ (hxn_mem (φ n)).2))
    have hge : ζ_i ≤ g_rate xStar := by
      have := hV_bound xStar ⟨⟨hxStar_V, hxStar_R⟩, hxStar_M₀⟩
      dsimp only [g_rate]; linarith
    have hle : g_rate xStar ≤ ζ_i / 2 :=
      le_of_tendsto hlim_g (Eventually.of_forall fun n ↦ (hxn_lt (φ n)).le)
    linarith
  intro y₀ hy₀ hR htend
  have hM₀ : ∀ s ≥ 0, starFlow P' s y₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun s hs ↦ star_forwardInvariant_erodedFreeSpace_flow P' hy₀ hs
  have hev_nu := (tendsto_order.1 htend).2 ν hν_pos
  rw [eventually_atTop] at hev_nu
  obtain ⟨S₀, hS₀⟩ := hev_nu
  set S : ℝ := max 0 S₀
  have hS_nn : 0 ≤ S := le_max_left _ _
  have hderiv_sep : ∀ s ≥ 0,
      HasDerivAt (fun τ ↦ sphericalSep (starFlow P' τ y₀ : E) (P.xd : E))
        (-g_rate (starFlow P' s y₀)) s := fun s hs ↦ by
    have hd_flow := hasDerivAt_coe_starFlow P' hy₀ hs
    have hd_inner := (innerSL ℝ (P.xd : E)).hasFDerivAt.comp_hasDerivAt s hd_flow
    change HasDerivAt (fun τ ↦ ⟪(P.xd : E), (starFlow P' τ y₀ : E)⟫)
      ⟪(P.xd : E), sphereProj (starFlow P' s y₀ : E) (starControl P' (starFlow P' s y₀))⟫
      s at hd_inner
    have hd_sub := (hasDerivAt_const s (1 : ℝ)).sub hd_inner
    convert hd_sub using 1
    · ext τ; simp [real_inner_comm]
    · simp only [g_rate]; ring
  have hsepS_nn := sphericalSep_nonneg (starFlow P' S y₀).2 P.xd.2
  set T_end : ℝ := S + 2 * (sphericalSep (starFlow P' S y₀ : E) (P.xd : E) + 1) / (ζ_i / 2) + 1
  have hS_lt_T : S < T_end := by
    dsimp only [T_end]
    have hpos : 0 < 2 * (sphericalSep (starFlow P' S y₀ : E) (P.xd : E) + 1) / (ζ_i / 2) + 1 := by
      positivity
    linarith
  let lyap : ℝ → ℝ := fun τ ↦
    -(sphericalSep (starFlow P' τ y₀ : E) (P.xd : E) + (ζ_i / 2) * τ)
  have hlyap_mono := monotoneOn_of_deriv_nonneg (convex_Icc S T_end)
    (fun τ hτ ↦ ((hderiv_sep τ (hS_nn.trans hτ.1)).add
      ((hasDerivAt_id τ).const_mul (ζ_i / 2))).neg.continuousAt.continuousWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      exact ((hderiv_sep τ (hS_nn.trans hτ.1.le)).add
        ((hasDerivAt_id τ).const_mul (ζ_i / 2))).neg.differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hτ0 : 0 ≤ τ := hS_nn.trans hτ.1.le
      rw [((hderiv_sep τ hτ0).add ((hasDerivAt_id τ).const_mul (ζ_i / 2))).neg.deriv]
      have hmem_dil : starFlow P' τ y₀ ∈
          dilation ν (starVSet P i) ∩ starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
        ⟨⟨⟨hV_ne, (hS₀ τ ((le_max_right 0 S₀).trans hτ.1.le)).le⟩, hR τ hτ0⟩, hM₀ τ hτ0⟩
      have hgb := hν_bound _ hmem_dil
      simp only [mul_one]; linarith)
  have hlyap_le := hlyap_mono ⟨le_rfl, hS_lt_T.le⟩ ⟨hS_lt_T.le, le_rfl⟩ hS_lt_T.le
  have hsep_nn := sphericalSep_nonneg (starFlow P' T_end y₀).2 P.xd.2
  have hT_bound : (ζ_i / 2) * (T_end - S) ≤
      sphericalSep (starFlow P' S y₀ : E) (P.xd : E) := by
    simp only [Pi.neg_apply, Pi.add_apply, id_eq] at hlyap_le
    nlinarith
  have hT_sub : T_end - S =
      2 * (sphericalSep (starFlow P' S y₀ : E) (P.xd : E) + 1) / (ζ_i / 2) + 1 := by
    dsimp only [T_end]; ring
  rw [hT_sub, mul_add, mul_div_cancel₀ _ (by positivity)] at hT_bound
  linarith

private lemma starFlow_ne_neg_g_in_funnel [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) (i : ι)
    {y₀ : sphere (0 : E) 1}
    (hy₀ : y₀ ∈ (starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)) \ starZSet P i)
    {T : ℝ} (hT : 0 ≤ T)
    (hR : ∀ s ∈ Icc 0 T, starFlow P s y₀ ∈ starFunnelR P i) :
    starFlow P T y₀ ≠ -P.g i := by
  intro hng
  have hM₀ : ∀ s ≥ 0, starFlow P s y₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun s hs ↦ star_forwardInvariant_erodedFreeSpace_flow P hy₀.1.2 hs
  have hyF : y₀ ∈ starDomainF P i := starFunnelR_diff_starZSet_subset_starDomainF P hsep i hy₀
  have hVy0_gt : -1 < starAngleFunc P i y₀ :=
    lt_of_le_of_ne (starAngleFunc_mem_Icc P i hyF).1 fun h ↦
      hy₀.2 ((starAngleFunc_eq_neg_one_iff P i hyF).1 h.symm).1
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦
    hy₀.2 (by
      have h1 : y₀ = -P.g i := by simpa [← h0] using hng
      rw [h1]
      exact Or.inr (left_mem_geodesicSet (-P.g i) (-P.xd)))
  have hnoZ_before : ∀ {t : ℝ}, 0 ≤ t → t < T →
      starFlow P t y₀ ∈ starDomainF P i \ starZSet P i ∧
        starAngleFunc P i y₀ ≤ starAngleFunc P i (starFlow P t y₀) := fun {t} ht0 htT ↦ by
    obtain ⟨hd, hv⟩ := starAngleFunc_nondecreasing_in_funnel P hsep i hy₀ ht0
      (fun τ hτ ↦ hR τ ⟨hτ.1, hτ.2.trans htT.le⟩)
    exact ⟨hd t ⟨ht0, le_rfl⟩, hv t ⟨ht0, le_rfl⟩⟩
  let g : E := (P.g i : E)
  let pxd : E := sphereProj g (P.xd : E)
  have hpxd_ne : pxd ≠ 0 := (starAngleFunc_wellDefined P i).1
  have hsep_g : 0 < sphericalSetSep (-P.g i) (P.U i) := by
    refine (sphericalSetSep_nonneg (-P.g i) (P.unsafe_nonempty i)).lt_of_ne' fun h0 ↦ ?_
    obtain ⟨a, haU, ha_eq⟩ := exists_mem_sphericalSetSep_eq (-P.g i) (P.hU_closed i)
      (P.unsafe_nonempty i)
    have ha_g : (a : E) = (-P.g i : E) :=
      ((sphericalSep_eq_zero_iff (-P.g i).2 a.2).1 (ha_eq.trans h0)).symm
    exact (P.hg_star i).1.2.1 ((Subtype.ext ha_g : a = -P.g i) ▸ haU)
  have hb_pos : 0 < min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1 :=
    lt_min (div_pos hsep_g P.hε_pos) zero_lt_one
  set c : ℝ := P.k₁ * min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1
  have hc_pos : 0 < c := mul_pos P.hk₁ hb_pos
  have hctrl : starControl P (-P.g i) =
      c • (P.xd : E) -
        (P.k₁ * (1 / P.κ) * (1 - min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1)) • g := by
    by_cases hN : -P.g i ∈ pNeighborhood P.ε (P.U i)
    · simp only [c, starControl_eq_of_mem_pNeighborhood P hN, starIndividualControl_def,
        min_eq_left ((div_le_one P.hε_pos).2 hN.1.2), smul_sub, smul_smul, mul_assoc, g]
    · have hgt : P.ε < sphericalSetSep (-P.g i) (P.U i) := lt_of_not_ge fun hle ↦
        hN ⟨⟨P.unsafe_nonempty i, hle⟩, fun hti ↦ (P.hg_star i).1.2.1 (interior_subset hti)⟩
      simp only [c, min_eq_right ((one_le_div P.hε_pos).2 hgt.le), mul_one, sub_self, mul_zero,
        zero_smul, sub_zero]
      classical simp only [starControl_def]; split_ifs with hex
      · set j := Classical.choose hex
        have hj_mem : -P.g i ∈ pNeighborhood P.ε (P.U j) := Classical.choose_spec hex
        have hji : j ≠ i := fun hji ↦ hN (hji ▸ hj_mem)
        exact False.elim (Set.disjoint_left.1 ((sufficientSeparation_def P).1 hsep j i hji)
          (pNeighborhood_subset_starFunnelR P j hj_mem) (hng ▸ hR T ⟨hT, le_rfl⟩))
      · rfl
  have hproj_neg : sphereProj (-g) = sphereProj g := by ext v; simp [sphereProj_apply]
  have hvf : starVectorFieldAmbient P (-g) = c • pxd := by
    have hfree : -P.g i ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := hng ▸ hM₀ T hT
    rw [← coe_neg_sphere, starVectorFieldAmbient_coe P hfree, hctrl, coe_neg_sphere, hproj_neg,
      map_sub, map_smul, map_smul, sphereProj_self_of_mem (P.g i).2, smul_zero, sub_zero]
  let f : ℝ → E := fun u ↦ (starFlow P (T - u) y₀ : E)
  have hf0 : f 0 = -g := by simp only [f, sub_zero, hng, coe_neg_sphere, g]
  have hf_deriv : HasDerivAt f (-c • pxd) 0 := by
    have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) T).sub (hasDerivAt_id (0 : ℝ))
    have hd1 : HasDerivAt (fun s ↦ starAmbientFlow P s (y₀ : E))
        (starVectorFieldAmbient P (starAmbientFlow P (T - 0) (y₀ : E))) (T - 0) :=
      by simpa only [sub_zero] using hasDerivAt_starAmbientFlow P (y₀ : E) T
    have hd := hd1.scomp (0 : ℝ) hsub
    rw [sub_zero, ← coe_starFlow, hng, coe_neg_sphere, hvf] at hd
    convert hd using 1
    · rfl
    · rw [zero_sub, neg_one_smul, neg_smul]
  let q : ℝ → E := fun u ↦ sphereProj g (f u)
  have hq0 : q 0 = 0 := by
    rw [show q 0 = sphereProj g (f 0) from rfl, hf0, map_neg,
      sphereProj_self_of_mem (P.g i).2, neg_zero]
  have hq_deriv : HasDerivAt q (-c • pxd) 0 := by
    have hq_eq : q = fun u ↦ f u - ⟪g, f u⟫ • g := funext fun u ↦ sphereProj_apply g (f u)
    have hd : HasDerivAt (fun u ↦ f u - ⟪g, f u⟫ • g)
        (-c • pxd - ⟪g, -c • pxd⟫ • g) 0 :=
      hf_deriv.sub (((innerSL ℝ g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf_deriv).smul_const g)
    have horth : ⟪g, -c • pxd⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm,
        inner_sphereProj_self_of_mem (P.g i).2 (P.xd : E), mul_zero]
    rw [horth, zero_smul, sub_zero] at hd
    rwa [hq_eq]
  have hnhds : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ div_ne_zero one_ne_zero (by positivity))
  have hsl : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (-c • pxd)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hq_deriv).comp hnhds
    convert h1 using 1; ext n; simp [slope_def_module, hq0]
  have hlim_V : Tendsto (fun n : ℕ ↦ starAngleFunc P i (starFlow P (T - 1 / ((n : ℝ) + 1)) y₀))
      atTop (𝓝 (-1)) := by
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))‖) atTop
        (𝓝 ‖-c • pxd‖) := hsl.norm
    have hnum_lim : Tendsto (fun n : ℕ ↦ ⟪(P.xd : E), ((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))⟫)
        atTop (𝓝 ⟪(P.xd : E), -c • pxd⟫) := tendsto_const_nhds.inner hsl
    have hquot : Tendsto (fun n : ℕ ↦
        ⟪(P.xd : E), ((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))⟫ /
          (‖pxd‖ * ‖((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))‖)) atTop
        (𝓝 (⟪(P.xd : E), -c • pxd⟫ / (‖pxd‖ * ‖-c • pxd‖))) :=
      hnum_lim.div (tendsto_const_nhds.mul hnorm_lim)
        (mul_ne_zero (norm_ne_zero_iff.2 hpxd_ne)
          (norm_ne_zero_iff.2 (smul_ne_zero (neg_ne_zero.2 hc_pos.ne') hpxd_ne)))
    have hval_lim : ⟪(P.xd : E), -c • pxd⟫ / (‖pxd‖ * ‖-c • pxd‖) = -1 := by
      rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos,
        show ⟪(P.xd : E), pxd⟫ = ‖pxd‖ ^ 2 from by
          have horth_g : ⟪g, sphereProj g (P.xd : E)⟫ = 0 := by
            rw [real_inner_comm]
            exact inner_sphereProj_self_of_mem (P.g i).2 (P.xd : E)
          dsimp only [g, pxd] at horth_g ⊢
          calc ⟪(P.xd : E), sphereProj (P.g i : E) (P.xd : E)⟫
              = ⟪sphereProj (P.g i : E) (P.xd : E) +
                  ⟪(P.g i : E), (P.xd : E)⟫ • (P.g i : E),
                  sphereProj (P.g i : E) (P.xd : E)⟫ := by simp [sphereProj_apply]
            _ = ‖sphereProj (P.g i : E) (P.xd : E)‖ ^ 2 := by
                rw [inner_add_left, real_inner_smul_left, horth_g, mul_zero, add_zero,
                  real_inner_self_eq_norm_sq]]
      field_simp [hc_pos.ne', norm_ne_zero_iff.2 hpxd_ne]
    rw [hval_lim] at hquot
    refine hquot.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / T)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_lt_T : 1 / ((n : ℝ) + 1) < T := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : (1 : ℝ) < (N : ℝ) * T := (div_lt_iff₀ hT_pos).1 hN
      have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_add_of_le_of_nonneg hn zero_le_one
      nlinarith
    have hq_ne : q (1 / ((n : ℝ) + 1)) ≠ 0 :=
      (starAngleFunc_wellDefined P i).2 (starFlow P (T - 1 / ((n : ℝ) + 1)) y₀)
        (hnoZ_before (by linarith) (sub_lt_self T (one_div_pos.2 hn_pos))).1.1
    rw [starAngleFunc_eq_inner_div]
    change ⟪(P.xd : E), ((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))⟫ /
        (‖pxd‖ * ‖((n : ℝ) + 1) • q (1 / ((n : ℝ) + 1))‖) =
      ⟪(P.xd : E), q (1 / ((n : ℝ) + 1))⟫ / (‖pxd‖ * ‖q (1 / ((n : ℝ) + 1))‖)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hn_pos.le]
    field_simp [hn_pos.ne', norm_ne_zero_iff.2 hpxd_ne, norm_ne_zero_iff.2 hq_ne]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / T)
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      starAngleFunc P i y₀ ≤ starAngleFunc P i (starFlow P (T - 1 / ((n : ℝ) + 1)) y₀) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_lt_T : 1 / ((n : ℝ) + 1) < T := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : (1 : ℝ) < (N : ℝ) * T := (div_lt_iff₀ hT_pos).1 hN
      have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast le_add_of_le_of_nonneg hn zero_le_one
      nlinarith
    exact (hnoZ_before (by linarith) (sub_lt_self T (one_div_pos.2 hn_pos))).2
  linarith [ge_of_tendsto hlim_V hev_ge]

private lemma exists_exit_starFunnelR [FiniteDimensional ℝ E]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) (i : ι) :
    ∃ κ_i > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ') (_hκ_gt : κ_i < κ'),
      let P' := P.withKappa κ' hκ'
      ∀ {y₀ : sphere (0 : E) 1},
        y₀ ∈ (starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)) \ starZSet P i →
        ∃ s₁ > 0, starFlow P' s₁ y₀ ∉ starFunnelR P i := by
  obtain ⟨κ_i, hκi_pos, hnoV⟩ := not_tendsto_starVSet_in_funnel P hsep i
  refine ⟨κ_i, hκi_pos, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  dsimp only
  set P' := P.withKappa κ' hκ'
  have hsep' : SufficientSeparation P' :=
    (sufficientSeparation_def P').2 fun j k hjk ↦ (sufficientSeparation_def P).1 hsep j k hjk
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hV_ne : (starVSet P i).Nonempty := ⟨P.g i, Or.inl (left_mem_geodesicSet (P.g i) P.xd)⟩
  have hneg_g_V : -P.g i ∈ starVSet P i := Or.inr (left_mem_geodesicSet (-P.g i) P.xd)
  intro y₀ hy₀
  by_contra! hallR
  have hR_all : ∀ s ≥ 0, starFlow P' s y₀ ∈ starFunnelR P i := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · simpa only [starFlow_zero] using hy₀.1.1
    · exact hallR s hlt
  have hM₀ : ∀ s ≥ 0, starFlow P' s y₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun s hs ↦ star_forwardInvariant_erodedFreeSpace_flow P' hy₀.1.2 hs
  have hyF : y₀ ∈ starDomainF P' i := starFunnelR_diff_starZSet_subset_starDomainF P' hsep' i hy₀
  have hVy0_gt : -1 < starAngleFunc P' i y₀ :=
    lt_of_le_of_ne (starAngleFunc_mem_Icc P' i hyF).1 fun h ↦
      hy₀.2 ((starAngleFunc_eq_neg_one_iff P' i hyF).1 h.symm).1
  have hV_mono : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      starFlow P' t₁ y₀ ∈ starDomainF P' i \ starZSet P' i ∧
        starAngleFunc P' i y₀ ≤ starAngleFunc P' i (starFlow P' t₁ y₀) ∧
        starAngleFunc P' i (starFlow P' t₁ y₀) ≤ starAngleFunc P' i (starFlow P' t₂ y₀) := by
    intro t₁ t₂ ht₁ h12
    have ht₂ : 0 ≤ t₂ := ht₁.trans h12
    obtain ⟨hd₂, hm₂⟩ := starAngleFunc_nondecreasing_in_funnel P' hsep' i hy₀ ht₂
      (fun s hs ↦ hR_all s hs.1)
    have hy₁ : starFlow P' t₁ y₀ ∈
        (starFunnelR P' i ∩ erodedFreeSpace 0 (combinedUnsafeSet P'.U)) \ starZSet P' i :=
      ⟨⟨hR_all t₁ ht₁, hM₀ t₁ ht₁⟩, (hd₂ t₁ ⟨ht₁, h12⟩).2⟩
    obtain ⟨_, hm₁₂⟩ := starAngleFunc_nondecreasing_in_funnel P' hsep' i hy₁ (sub_nonneg.2 h12)
      (fun s hs ↦ by
        rw [← starFlow_add, add_comm]
        exact hR_all (t₁ + s) (add_nonneg ht₁ hs.1))
    have hstep := hm₁₂ (t₂ - t₁) ⟨sub_nonneg.2 h12, le_rfl⟩
    rw [← starFlow_add, add_comm, add_sub_cancel] at hstep
    exact ⟨hd₂ t₁ ⟨ht₁, h12⟩, hm₂ t₁ ⟨ht₁, h12⟩, hstep⟩
  set S_V : Set ℝ := Set.range (fun t : Ici (0 : ℝ) ↦ starAngleFunc P' i (starFlow P' t.1 y₀))
  have hSV_ne : S_V.Nonempty := ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩
  have hSV_bdd : BddAbove S_V := ⟨1, by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact (starAngleFunc_mem_Icc P' i (hV_mono ht le_rfl).1.1).2⟩
  set V_lim : ℝ := sSup S_V
  have hV_le_lim : ∀ t ≥ 0, starAngleFunc P' i (starFlow P' t y₀) ≤ V_lim :=
    fun t ht ↦ le_csSup hSV_bdd ⟨⟨t, ht⟩, rfl⟩
  have hV_tend : Tendsto (fun t : ℝ ↦ starAngleFunc P' i (starFlow P' t y₀)) atTop (𝓝 V_lim) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨⟨T, hT⟩, rfl⟩, haT⟩ := exists_lt_of_lt_csSup hSV_ne ha
      filter_upwards [eventually_ge_atTop T] with t ht
      exact haT.trans_le (hV_mono hT ht).2.2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      exact (hV_le_lim t ht0).trans_lt hb
  have hVlim_gt : -1 < V_lim := lt_of_lt_of_le hVy0_gt (by
    simpa only [starFlow_zero] using hV_le_lim 0 le_rfl)
  have hlimit_in_V : ∀ {ψ : ℕ → ℝ} {wStar : sphere (0 : E) 1},
      Tendsto ψ atTop atTop → Tendsto (fun n ↦ starFlow P' (ψ n) y₀) atTop (𝓝 wStar) →
      wStar ∈ starVSet P i := by
    intro ψ wStar hψ_top hw_lim
    by_contra hw_notV
    have hw_ne_ng : wStar ≠ -P.g i := fun h ↦ hw_notV (h ▸ hneg_g_V)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hψ_top.eventually_ge_atTop (0 : ℝ))
    have hw_R : wStar ∈ starFunnelR P' i :=
      (isClosed_starFunnelR P' i).isSeqClosed
        (fun n ↦ hR_all (ψ (n + N₀)) (hN₀ (n + N₀) (by omega)))
        (hw_lim.comp (tendsto_add_atTop_nat N₀))
    have hw_M₀ : wStar ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) :=
      (isClosed_erodedFreeSpace 0 (combinedUnsafeSet P'.U)).isSeqClosed
        (fun n ↦ hM₀ (ψ (n + N₀)) (hN₀ (n + N₀) (by omega)))
        (hw_lim.comp (tendsto_add_atTop_nat N₀))
    have hw_F : wStar ∈ starDomainF P' i := by
      refine ⟨?_, hw_ne_ng⟩
      by_cases hMε : wStar ∈ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U)
      · exact Or.inr hMε
      · left; rw [mem_erodedFreeSpace, not_and_or] at hMε
        rcases hMε with hxi | hall
        · exact False.elim (hw_M₀.1 (not_not.1 hxi))
        · push Not at hall; obtain ⟨a, haU, hlt⟩ := hall
          obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
          have hxNj : wStar ∈ pNeighborhood P'.ε (P'.U j) :=
            ⟨⟨P'.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩, fun hti ↦
              hw_M₀.1 (interior_mono (fun u hu ↦ mem_combinedUnsafeSet.2 ⟨j, hu⟩) hti)⟩
          by_cases hji : j = i
          · rwa [← hji]
          · exact False.elim (Set.disjoint_left.1 ((sufficientSeparation_def P').1 hsep' j i hji)
              (pNeighborhood_subset_starFunnelR P' j hxNj) hw_R)
    have hcont_V_at : ∀ z ∈ starDomainF P' i,
        ContinuousAt (fun x : sphere (0 : E) 1 ↦ starAngleFuncAmbient P' i (x : E)) z := by
      intro z hzF
      have hpz_ne : sphereProj (P'.g i : E) (z : E) ≠ 0 :=
        (starAngleFunc_wellDefined P' i).2 z hzF
      have hsub : Continuous fun x : sphere (0 : E) 1 ↦
          sphereProj (P'.g i : E) ((x : E) - (P'.g i : E)) := by
        simp only [sphereProj_apply]; fun_prop
      have hnorm_ne : ‖sphereProj (P'.g i : E) ((z : E) - (P'.g i : E))‖ ≠ 0 := by
        rw [map_sub, sphereProj_self_of_mem (P'.g i).2, sub_zero]
        exact norm_ne_zero_iff.2 hpz_ne
      simp only [starAngleFuncAmbient_def]
      exact tendsto_const_nhds.inner ((hsub.norm.continuousAt.inv₀ hnorm_ne).smul hsub.continuousAt)
    have hVw_eq : starAngleFunc P' i wStar = V_lim :=
      tendsto_nhds_unique ((hcont_V_at wStar hw_F).tendsto.comp hw_lim) (hV_tend.comp hψ_top)
    have hw_notZ : wStar ∉ starZSet P' i := fun hwZ ↦ by
      have hneg1 := (starAngleFunc_eq_neg_one_iff P' i hw_F).2 ⟨hwZ, hw_F⟩
      linarith
    have hflow_preserve : ∀ s ≥ 0, starFlow P' s wStar ∈ starFunnelR P' i ∧
        starFlow P' s wStar ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) ∧
        starFlow P' s wStar ∈ starDomainF P' i \ starZSet P' i ∧
        starAngleFunc P' i (starFlow P' s wStar) = V_lim := by
      intro s hs
      have hlim_shift : Tendsto (fun n ↦ starFlow P' (ψ n + s) y₀) atTop
          (𝓝 (starFlow P' s wStar)) := by
        have h1 : Tendsto (fun n ↦ starFlow P' s (starFlow P' (ψ n) y₀)) atTop
            (𝓝 (starFlow P' s wStar)) :=
          ((continuous_starFlow P').comp
            (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hw_lim
        convert h1 using 1; ext n; rw [add_comm, starFlow_add]
      have hRs : starFlow P' s wStar ∈ starFunnelR P' i :=
        (isClosed_starFunnelR P' i).isSeqClosed
          (fun n ↦ hR_all (ψ (n + N₀) + s) (by linarith [hN₀ (n + N₀) (by omega)]))
          (hlim_shift.comp (tendsto_add_atTop_nat N₀))
      have hM₀s : starFlow P' s wStar ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) :=
        star_forwardInvariant_erodedFreeSpace_flow P' hw_M₀ hs
      have hR_sub : ∀ τ ∈ Icc 0 s, starFlow P' τ wStar ∈ starFunnelR P' i := fun τ hτ ↦ by
        have hlim_τ : Tendsto (fun n ↦ starFlow P' (ψ n + τ) y₀) atTop
            (𝓝 (starFlow P' τ wStar)) := by
          have h1 : Tendsto (fun n ↦ starFlow P' τ (starFlow P' (ψ n) y₀)) atTop
              (𝓝 (starFlow P' τ wStar)) :=
            ((continuous_starFlow P').comp
              (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hw_lim
          convert h1 using 1; ext n; rw [add_comm, starFlow_add]
        exact (isClosed_starFunnelR P' i).isSeqClosed
          (fun n ↦ hR_all (ψ (n + N₀) + τ) (by linarith [hN₀ (n + N₀) (by omega), hτ.1]))
          (hlim_τ.comp (tendsto_add_atTop_nat N₀))
      obtain ⟨hd_s, _⟩ := starAngleFunc_nondecreasing_in_funnel P' hsep' i ⟨⟨hw_R, hw_M₀⟩, hw_notZ⟩
        hs hR_sub
      have hFs := hd_s s ⟨hs, le_rfl⟩
      have hVs : starAngleFunc P' i (starFlow P' s wStar) = V_lim :=
        tendsto_nhds_unique ((hcont_V_at _ hFs.1).tendsto.comp hlim_shift)
          (hV_tend.comp (hψ_top.atTop_add tendsto_const_nhds))
      exact ⟨hRs, hM₀s, hFs, hVs⟩
    obtain ⟨τ, hτ_nn, hτ_not_fr⟩ : ∃ τ ≥ 0, starFlow P' τ wStar ∉ frontier (P'.U i) := by
      by_contra! hall_fr
      have hw_fr : wStar ∈ frontier (P'.U i) := by
        simpa only [starFlow_zero] using hall_fr 0 le_rfl
      have hall_U : ∀ s ≥ 0, starFlow P' s wStar ∈ P'.U i := fun s hs ↦
        (P'.hU_closed i).frontier_subset (hall_fr s hs)
      set g := (P'.g i : E); set α := P'.k₁ / P'.κ; have hα_pos : 0 < α := div_pos P'.hk₁ P'.hκ
      have h1g_pos : 0 < 1 - ⟪(wStar : E), g⟫ := by
        have hne : wStar ≠ P'.g i := fun h ↦ hw_fr.2 (h ▸ (P'.hg_star i).2)
        linarith [(inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere wStar)
          (norm_eq_of_mem_sphere (P'.g i))).2 (Subtype.coe_ne_coe.2 hne)]
      set c := α * (1 - ⟪(wStar : E), g⟫); have hc_pos : 0 < c := mul_pos hα_pos h1g_pos
      let h : ℝ → ℝ := fun s ↦ 1 + ⟪(starFlow P' s wStar : E), g⟫
      have hh_deriv : ∀ s ≥ 0, HasDerivAt h (-α * (1 - ⟪(starFlow P' s wStar : E), g⟫ ^ 2)) s := by
        intro s hs
        have hd_flow := hasDerivAt_coe_starFlow P' hw_M₀ hs
        have hd := (((innerSL ℝ g).hasFDerivAt.comp_hasDerivAt s hd_flow).const_add 1)
        change HasDerivAt (fun u ↦ 1 + ⟪g, (starFlow P' u wStar : E)⟫)
          ⟪g, sphereProj (starFlow P' s wStar : E) (starControl P' (starFlow P' s wStar))⟫ s at hd
        rw [real_inner_comm, starControl_eq_of_mem_frontier P' (hall_fr s hs), map_smul,
          real_inner_smul_left] at hd
        have hproj_g : ⟪sphereProj (starFlow P' s wStar : E) (P'.g i : E), g⟫ =
            1 - ⟪(starFlow P' s wStar : E), g⟫ ^ 2 := by
          change ⟪sphereProj (starFlow P' s wStar : E) g, g⟫ =
            1 - ⟪(starFlow P' s wStar : E), g⟫ ^ 2
          rw [sphereProj_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere (P'.g i), one_pow,
            real_inner_comm g (starFlow P' s wStar : E)]
          ring
        rw [hproj_g] at hd
        convert hd using 1
        ext u; simp [h, real_inner_comm]
      have hh_le : ∀ s ≥ 0, h s ≤ h 0 := fun s hs ↦ by
        have hb := le_gronwallBound_of_liminf_deriv_right_le
          (fun u hu ↦ (hh_deriv u hu.1).continuousAt.continuousWithinAt)
          (fun u hu _ hr ↦ (hh_deriv u hu.1).hasDerivWithinAt.liminf_right_slope_le hr)
          (le_rfl : h 0 ≤ h 0) (K := 0) (fun u _ ↦ by
            have habs : |⟪(starFlow P' u wStar : E), g⟫| ≤ 1 :=
              (abs_real_inner_le_norm _ g).trans (by
                rw [norm_eq_of_mem_sphere (starFlow P' u wStar),
                  norm_eq_of_mem_sphere (P'.g i), mul_one])
            have hsq : ⟪(starFlow P' u wStar : E), g⟫ ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg ⟪(starFlow P' u wStar : E), g⟫]
            rw [zero_mul, add_zero]; nlinarith) s ⟨hs, le_rfl⟩
        simp only [gronwallBound, zero_mul, Real.exp_zero, mul_one, zero_div, add_zero] at hb
        exact hb
      have hgron : ∀ s ≥ 0, h s ≤ h 0 * Real.exp (-c * s) := fun s hs ↦ by
        have hb := le_gronwallBound_of_liminf_deriv_right_le
          (fun u hu ↦ (hh_deriv u hu.1).continuousAt.continuousWithinAt)
          (fun u hu _ hr ↦ (hh_deriv u hu.1).hasDerivWithinAt.liminf_right_slope_le hr)
          (le_rfl : h 0 ≤ h 0) (K := -c) (fun u hu ↦ by
            have h1s : 1 - ⟪(wStar : E), g⟫ ≤ 1 - ⟪(starFlow P' u wStar : E), g⟫ := by
              have := hh_le u hu.1; simp only [h, starFlow_zero] at this; linarith
            have hhs0 : 0 ≤ h u := by
              have := neg_one_le_real_inner_of_norm_eq_one
                (norm_eq_of_mem_sphere (starFlow P' u wStar))
                (norm_eq_of_mem_sphere (P'.g i))
              simp only [h]; linarith
            have hfac : 1 - ⟪(starFlow P' u wStar : E), g⟫ ^ 2 =
                (1 - ⟪(starFlow P' u wStar : E), g⟫) * h u := by simp [h]; ring
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1s hα_pos.le) hhs0
            rw [hfac, add_zero]; linarith) s ⟨hs, le_rfl⟩
        simp only [gronwallBound, neg_ne_zero.2 hc_pos.ne', ↓reduceIte, zero_div, add_zero,
          zero_mul, sub_zero] at hb
        exact hb
      have htends_neg_g : Tendsto (fun s ↦ starFlow P' s wStar) atTop (𝓝 (-P'.g i)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have h1 : Tendsto (fun s ↦ -c * s) atTop atBot := Filter.tendsto_atTop_atBot.2 fun b ↦
          ⟨-(b / c), fun s hs ↦ by
            have hdiv : -(b / c) ≤ s := hs
            rw [← neg_div, div_le_iff₀ hc_pos, mul_comm] at hdiv; linarith⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (((Real.tendsto_exp_atBot.comp h1).const_mul (h 0) |>.const_mul 2).sqrt.trans_eq
            (by simp))
          (Eventually.of_forall fun _ ↦ dist_nonneg)
          ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
        have hh0 : 0 ≤ h 0 := by
          have := neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (starFlow P' 0 wStar))
            (norm_eq_of_mem_sphere (P'.g i))
          simp only [h]; linarith
        have hdsq : dist (starFlow P' s wStar) (-P'.g i) ^ 2 ≤ 2 * (h 0 * Real.exp (-c * s)) := by
          rw [dist_sq_unitSphere_eq, coe_neg_sphere, inner_neg_right]
          have := mul_le_mul_of_nonneg_left (hgron s hs) zero_le_two
          dsimp only [h] at this ⊢; linarith
        rw [← Real.sq_sqrt (mul_nonneg zero_le_two (mul_nonneg hh0 (Real.exp_nonneg _)))] at hdsq
        exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 hdsq
      exact (P'.hg_star i).1.2.1 ((P'.hU_closed i).mem_of_tendsto htends_neg_g
        ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ hall_U s hs))
    obtain ⟨_, _, hFτ, hVτ⟩ := hflow_preserve τ hτ_nn
    have hzτ_notV : starFlow P' τ wStar ∉ starVSet P' i := by
      intro hzV
      have hV1 : starAngleFunc P' i (starFlow P' τ wStar) = 1 :=
        (starAngleFunc_eq_one_iff P' i hFτ.1).2 ⟨hzV, hFτ.1⟩
      have hwV1 : starAngleFunc P' i wStar = 1 := by linarith
      exact hw_notV ((starAngleFunc_eq_one_iff P' i hw_F).1 hwV1).1
    have hode_z : ∀ s ≥ 0, HasDerivAt (fun t ↦ (starFlow P' t (starFlow P' τ wStar) : E))
        (starVectorFieldAmbient P' (starFlow P' s (starFlow P' τ wStar) : E)) s :=
      fun s _ ↦ hasDerivAt_starAmbientFlow P' (starFlow P' τ wStar : E) s
    have hnot_sing : starFlow P' τ wStar ∉
        frontier (P'.U i) ∪ starZSet P' i ∪ starVSet P' i := by
      simp only [mem_union, not_or]
      exact ⟨⟨hτ_not_fr, hFτ.2⟩, hzτ_notV⟩
    obtain ⟨d, hd_pos, hd⟩ := starAngleFunc_deriv_pos P' i hode_z le_rfl
      ⟨starFlow P' τ wStar, ⟨hFτ.1, hnot_sing⟩, by rw [starFlow_zero]⟩
    have hlim_slope : Tendsto (fun t : ℝ ↦
        t⁻¹ • (starAngleFuncAmbient P' i (starFlow P' t (starFlow P' τ wStar) : E) -
          starAngleFuncAmbient P' i (starFlow P' 0 (starFlow P' τ wStar) : E)))
        (𝓝[≠] 0) (𝓝 d) := by
      simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        0 < t⁻¹ • (starAngleFuncAmbient P' i (starFlow P' t (starFlow P' τ wStar) : E) -
          starAngleFuncAmbient P' i (starFlow P' 0 (starFlow P' τ wStar) : E)) :=
      hlim_slope.eventually (Ioi_mem_nhds hd_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (nhdsWithin_hasBasis Metric.nhds_basis_ball ({(0 : ℝ)}ᶜ)).eventually_iff.1 hev_pos
    set t₀ := δ / 2
    have ht₀_pos : 0 < t₀ := half_pos hδ_pos
    have hslope_pos := hδ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp only [t₀]; linarith, ht₀_pos.ne'⟩
    simp only [smul_eq_mul, starFlow_zero] at hslope_pos
    have hdiff_pos : 0 < starAngleFunc P' i (starFlow P' t₀ (starFlow P' τ wStar)) -
        starAngleFunc P' i (starFlow P' τ wStar) := by
      have hmul := mul_pos ht₀_pos hslope_pos
      have hinv : t₀ * (t₀⁻¹ *
          (starAngleFuncAmbient P' i (starFlow P' t₀ (starFlow P' τ wStar) : E) -
            starAngleFuncAmbient P' i (starFlow P' τ wStar : E))) =
          starAngleFunc P' i (starFlow P' t₀ (starFlow P' τ wStar)) -
            starAngleFunc P' i (starFlow P' τ wStar) := by
        rw [← mul_assoc, mul_inv_cancel₀ ht₀_pos.ne', one_mul]; rfl
      linarith
    have hV_gt_lim : V_lim < starAngleFunc P' i (starFlow P' (τ + t₀) wStar) := by
      rw [add_comm, starFlow_add]; linarith
    have hV_eq_lim := (hflow_preserve (τ + t₀) (by positivity)).2.2.2
    linarith
  apply hnoV hκ' hκ_gt hy₀.1.2 hR_all
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun s ↦ ha.trans_le
    (sphericalSetSep_nonneg _ hV_ne), fun b hb ↦ ?_⟩
  by_contra! hnot_ev
  have hex_n : ∀ n : ℕ, ∃ s : ℝ, (n : ℝ) ≤ s ∧
      b ≤ sphericalSetSep (starFlow P' s y₀) (starVSet P i) := fun n ↦
    Filter.frequently_atTop.1 hnot_ev (n : ℝ)
  choose ψ hψ_ge hψ_sep using hex_n
  have hψ_top : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono hψ_ge tendsto_natCast_atTop_atTop
  obtain ⟨wStar, _, φ, hφ_mono, hw_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n ↦ starFlow P' (ψ n) y₀) (fun _ ↦ mem_univ _)
  have hwV : wStar ∈ starVSet P i := hlimit_in_V (hψ_top.comp hφ_mono.tendsto_atTop) hw_lim
  have hsep_zero : sphericalSetSep wStar (starVSet P i) = 0 := by
    have h1 := sphericalSetSep_le_of_mem (x := wStar) hwV
    rw [sphericalSep_self wStar.2] at h1
    exact le_antisymm h1 (sphericalSetSep_nonneg wStar hV_ne)
  have hsep_lim : Tendsto (fun n ↦ sphericalSetSep (starFlow P' (ψ (φ n)) y₀) (starVSet P i))
      atTop (𝓝 0) :=
    hsep_zero ▸ (lipschitzWith_sphericalSetSep hV_ne).continuous.continuousAt.tendsto.comp hw_lim
  linarith [ge_of_tendsto hsep_lim (Eventually.of_forall fun n ↦ hψ_sep (φ n))]

private lemma starFlow_stays_outside_funnel_of_mem_free_diff [FiniteDimensional ℝ E] [Finite ι]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) {i : ι}
    (hi : i ∉ starActiveIndexSet P)
    {x₀ : sphere (0 : E) 1} (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    {t₂ : ℝ} (ht₂ : 0 ≤ t₂)
    (hx₂ : starFlow P t₂ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i) :
    ∀ t ≥ t₂, starFlow P t x₀ ∉ starFunnelR P i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hM₀ : ∀ t ≥ 0, starFlow P t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun t ht ↦ star_forwardInvariant_erodedFreeSpace_flow P hx₀ ht
  have hflow_cont : Continuous (fun t : ℝ ↦ starFlow P t x₀) :=
    (continuous_starFlow P).comp (continuous_id.prodMk continuous_const)
  let K_other : Set (sphere (0 : E) 1) :=
    ⋃ j ∈ (Finset.univ.erase i), pNeighborhood P.ε (P.U j)
  have hKother_closed : IsClosed K_other :=
    isClosed_biUnion_finset fun j _ ↦
      (isClosed_dilation P.ε (P.U j)).inter isOpen_interior.isClosed_compl
  have hKother_disj : Disjoint K_other (starFunnelR P i) := by
    rw [Set.disjoint_left]
    intro w hwK hwR
    simp only [K_other, mem_iUnion, Finset.mem_erase] at hwK
    obtain ⟨j, ⟨hji, _⟩, hwNj⟩ := hwK
    exact Set.disjoint_left.1 ((sufficientSeparation_def P).1 hsep j i hji)
      (pNeighborhood_subset_starFunnelR P j hwNj) hwR
  have hnotMε_mem_Kother : ∀ {w : sphere (0 : E) 1},
      w ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i →
      w ∉ erodedFreeSpace P.ε (combinedUnsafeSet P.U) → w ∈ K_other := by
    intro w hw hw_notMε
    rw [mem_erodedFreeSpace, not_and_or] at hw_notMε
    rcases hw_notMε with hwi | hall
    · exact False.elim (hw.1.1 (not_not.1 hwi))
    · push Not at hall; obtain ⟨a, haU, hlt⟩ := hall
      obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
      have hwNj : w ∈ pNeighborhood P.ε (P.U j) :=
        ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩, fun hti ↦
          hw.1.1 (interior_mono (fun u hu ↦ mem_combinedUnsafeSet.2 ⟨j, hu⟩) hti)⟩
      have hji : j ≠ i := fun hji ↦ hw.2 (hji ▸ pNeighborhood_subset_starFunnelR P j hwNj)
      simp only [K_other, mem_iUnion, Finset.mem_erase]
      exact ⟨j, ⟨hji, Finset.mem_univ j⟩, hwNj⟩
  intro t₃ ht₃
  by_contra ht₃R
  let hit : Set ℝ := Icc t₂ t₃ ∩ (fun t ↦ starFlow P t x₀) ⁻¹' starFunnelR P i
  have hhit_closed : IsClosed hit :=
    isClosed_Icc.inter ((isClosed_starFunnelR P i).preimage hflow_cont)
  have hhit_ne : hit.Nonempty := ⟨t₃, ⟨ht₃, le_rfl⟩, ht₃R⟩
  have hhit_bdd : BddBelow hit := ⟨t₂, fun _ h ↦ h.1.1⟩
  set tStar := sInf hit
  have htStar_hit : tStar ∈ hit := hhit_closed.csInf_mem hhit_ne hhit_bdd
  have ht₂_lt_tStar : t₂ < tStar := lt_of_le_of_ne htStar_hit.1.1 fun h0 ↦
    hx₂.2 (by simpa [← h0] using htStar_hit.2)
  have hnotR_before : ∀ t ∈ Ico t₂ tStar, starFlow P t x₀ ∉ starFunnelR P i := fun t ht htR ↦
    not_lt_of_ge (csInf_le hhit_bdd ⟨⟨ht.1, ht.2.le.trans htStar_hit.1.2⟩, htR⟩) ht.2
  have htStar_Mε : starFlow P tStar x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
    by_contra hnotMε
    have htStar_notK : starFlow P tStar x₀ ∉ K_other := fun hwK ↦
      Set.disjoint_left.1 hKother_disj hwK htStar_hit.2
    have hopen1 : ∀ᶠ t in 𝓝 tStar,
        starFlow P t x₀ ∉ erodedFreeSpace P.ε (combinedUnsafeSet P.U) :=
      hflow_cont.continuousAt.eventually
        ((isClosed_erodedFreeSpace_eps P).isOpen_compl.mem_nhds hnotMε)
    have hopen2 : ∀ᶠ t in 𝓝 tStar, starFlow P t x₀ ∉ K_other :=
      hflow_cont.continuousAt.eventually (hKother_closed.isOpen_compl.mem_nhds htStar_notK)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hopen1.and hopen2)
    set t := max t₂ (tStar - δ / 2)
    have ht_lt : t < tStar := max_lt ht₂_lt_tStar (by linarith)
    have ht_mem : t ∈ Ico t₂ tStar := ⟨le_max_left _ _, ht_lt⟩
    obtain ⟨ht_notMε, ht_notK⟩ := hδ (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)]
      have : tStar - δ / 2 ≤ t := le_max_right _ _
      linarith)
    have ht_mem_K := hnotMε_mem_Kother ⟨hM₀ t (ht₂.trans ht_mem.1), hnotR_before t ht_mem⟩ ht_notMε
    exact ht_notK ht_mem_K
  let bad : Set ℝ := Icc t₂ tStar ∩ (fun t ↦ starFlow P t x₀) ⁻¹'
    (erodedFreeSpace P.ε (combinedUnsafeSet P.U))ᶜ
  by_cases hbad_empty : bad = ∅
  · have hallMε : ∀ s ∈ Icc 0 (tStar - t₂),
        starFlow P s (starFlow P t₂ x₀) ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
      intro s hs
      rw [← starFlow_add, add_comm]
      by_contra hnot
      have hmem : t₂ + s ∈ bad := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hnot⟩
      rw [hbad_empty] at hmem; exact hmem
    have hy₂_Mε :
        starFlow P t₂ x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) \ starFunnelR P i :=
      ⟨by simpa only [starFlow_zero] using hallMε 0 ⟨le_rfl, sub_nonneg.2 ht₂_lt_tStar.le⟩, hx₂.2⟩
    have hnotR := starFlow_notMem_starFunnelR_while_in_erodedFreeSpace_eps P hi hy₂_Mε
      (sub_nonneg.2 ht₂_lt_tStar.le) hallMε ⟨sub_nonneg.2 ht₂_lt_tStar.le, le_rfl⟩
    rw [← starFlow_add, add_comm, add_sub_cancel] at hnotR
    exact hnotR htStar_hit.2
  · have hbad_ne : bad.Nonempty := Set.nonempty_iff_ne_empty.2 hbad_empty
    have hbad_bdd : BddAbove bad := ⟨tStar, fun _ h ↦ h.1.2⟩
    set uStar := sSup bad
    have hu_ge : t₂ ≤ uStar := hbad_ne.some_mem.1.1.trans (le_csSup hbad_bdd hbad_ne.some_mem)
    have hu_le : uStar ≤ tStar := csSup_le hbad_ne fun _ h ↦ h.1.2
    have hu_not_bad : uStar ∉ bad := by
      intro hub
      have hu_lt : uStar < tStar := lt_of_le_of_ne hu_le fun heq ↦ hub.2 (heq ▸ htStar_Mε)
      have hopen : ∀ᶠ t in 𝓝 uStar,
          starFlow P t x₀ ∉ erodedFreeSpace P.ε (combinedUnsafeSet P.U) :=
        hflow_cont.continuousAt.eventually
          ((isClosed_erodedFreeSpace_eps P).isOpen_compl.mem_nhds hub.2)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hopen
      set t := min tStar (uStar + δ / 2)
      have hu_lt_t : uStar < t := lt_min hu_lt (by linarith)
      have ht_bad : t ∈ bad := ⟨⟨hu_ge.trans hu_lt_t.le, min_le_left _ _⟩, hδ (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu_lt_t)]
        have : t ≤ uStar + δ / 2 := min_le_right _ _
        linarith)⟩
      exact not_lt_of_ge (le_csSup hbad_bdd ht_bad) hu_lt_t
    have hu_Mε : starFlow P uStar x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
      by_contra hnot; exact hu_not_bad ⟨⟨hu_ge, hu_le⟩, hnot⟩
    have hu_K : starFlow P uStar x₀ ∈ K_other := by
      rw [← hKother_closed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hflow_cont.continuousAt r hr
      obtain ⟨b, hb, hb_gt⟩ := exists_lt_of_lt_csSup hbad_ne (sub_lt_self uStar hδ_pos)
      have hb_lt_tStar : b < tStar := lt_of_le_of_ne hb.1.2 fun heq ↦
        hb.2 (by dsimp only; rw [heq]; exact htStar_Mε)
      refine ⟨starFlow P b x₀,
        hnotMε_mem_Kother ⟨hM₀ b (ht₂.trans hb.1.1), hnotR_before b ⟨hb.1.1, hb_lt_tStar⟩⟩ hb.2, ?_⟩
      rw [dist_comm]
      exact hδ (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_csSup hbad_bdd hb))]
        linarith)
    have hu_notR : starFlow P uStar x₀ ∉ starFunnelR P i :=
      Set.disjoint_left.1 hKother_disj hu_K
    have hu_lt_tStar : uStar < tStar := lt_of_le_of_ne hu_le fun heq ↦
      hu_notR (heq ▸ htStar_hit.2)
    have hallMε_u : ∀ s ∈ Icc 0 (tStar - uStar),
        starFlow P s (starFlow P uStar x₀) ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
      intro s hs
      rw [← starFlow_add, add_comm]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa only [add_zero] using hu_Mε
      · by_contra hnot
        have hmem_bad : uStar + s ∈ bad := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hnot⟩
        exact not_lt_of_ge (le_csSup hbad_bdd hmem_bad) (by linarith)
    have hnotR := starFlow_notMem_starFunnelR_while_in_erodedFreeSpace_eps P hi
      ⟨hu_Mε, hu_notR⟩ (sub_nonneg.2 hu_lt_tStar.le) hallMε_u
      ⟨sub_nonneg.2 hu_lt_tStar.le, le_rfl⟩
    rw [← starFlow_add, add_comm, add_sub_cancel] at hnotR
    exact hnotR htStar_hit.2

private lemma geodesicSet_xd_subset_of_mem {z x xd : sphere (0 : E) 1} (hz : z ≠ -xd) (hx : x ≠ -xd)
    (hxz : x ∈ geodesicSet z xd) :
    geodesicSet x xd ⊆ geodesicSet xd z := by
  intro y hy
  obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hz).1 hxz)
  obtain ⟨d₁, d₂, hd1, hd2, hyc⟩ := mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hx).1 hy)
  rw [geodesicSet_comm]
  refine (mem_geodesicSet_iff_mem_convexCone hz).2 (mem_convexCone.2
    ⟨d₁ * c₁, d₁ * c₂ + d₂, by positivity, by positivity, ?_⟩)
  rw [hyc, hxc, smul_add, smul_smul, smul_smul, add_smul, add_assoc]

/-- **Lemma 8 (`\label{lemma:behaviour_of_x_in_Ri}`, Appendix A.11)**: if a closed-loop trajectory
satisfies `x(t₁) ∈ R_i \ Z_i` at some time `t₁ ≥ 0`, then for `κ > κ_i`:
1. If `i ∈ I_a` (`-x_d ∉ D_ε(U_i)`), `x(t)` stays in `R_i` on `[t₁, t₂]`, exits through
   `P(x_d, R_i)` at `t₂ ≥ t₁`, and lies in `M_0 \ R_i` on `(t₂, t₂ + γ]` for some `γ > 0`.
2. If `i ∈ I \ I_a` (`-x_d ∈ D_ε(U_i)`), `x(t)` reaches `M_0 \ R_i` at some `t₂ > t₁` and never
   re-enters `R_i` for any `t ≥ t₂`. -/
theorem star_behaviour_in_funnel [FiniteDimensional ℝ E] [Finite ι]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) (i : ι) :
    ∃ κ_i > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ') (_hκ_gt : κ_i < κ'),
      let P' := P.withKappa κ' hκ'
      ∀ {x₀ : sphere (0 : E) 1}, x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) →
        ∀ {t₁ : ℝ}, 0 ≤ t₁ →
          starFlow P' t₁ x₀ ∈ starFunnelR P i \ starZSet P i →
          (i ∈ starActiveIndexSet P →
            ∃ t₂ ≥ t₁, ∃ γ > 0,
              starFlow P' t₂ x₀ ∈ projSet P.xd (starFunnelR P i) ∧
              (∀ t ∈ Icc t₁ t₂, starFlow P' t x₀ ∈ starFunnelR P i) ∧
              (∀ t ∈ Ioc t₂ (t₂ + γ), starFlow P' t x₀ ∈
                erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i)) ∧
          (i ∉ starActiveIndexSet P →
            ∃ t₂ > t₁,
              starFlow P' t₂ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i ∧
              ∀ t ≥ t₂, starFlow P' t x₀ ∉ starFunnelR P i) := by
  obtain ⟨κ_i, hκi_pos, hexit⟩ := exists_exit_starFunnelR P hsep i
  refine ⟨κ_i, hκi_pos, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  dsimp only
  set P' := P.withKappa κ' hκ'
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro x₀ hx₀ t₁ ht₁ hx₁
  have hM₀ : ∀ t ≥ 0, starFlow P' t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) :=
    fun t ht ↦ star_forwardInvariant_erodedFreeSpace_flow P' hx₀ ht
  have hy₁ : starFlow P' t₁ x₀ ∈
      (starFunnelR P i ∩ erodedFreeSpace 0 (combinedUnsafeSet P.U)) \ starZSet P i :=
    ⟨⟨hx₁.1, hM₀ t₁ ht₁⟩, hx₁.2⟩
  obtain ⟨s₁, hs₁_pos, hs₁_notR⟩ := hexit hκ' hκ_gt hy₁
  have ht₁s₁_notR : starFlow P' (t₁ + s₁) x₀ ∉ starFunnelR P i := by
    rw [add_comm, starFlow_add]; exact hs₁_notR
  refine ⟨fun hi_act ↦ ?_, fun hi_inact ↦ ?_⟩
  · have hflow_cont : Continuous (fun t : ℝ ↦ starFlow P' t x₀) :=
      (continuous_starFlow P').comp (continuous_id.prodMk continuous_const)
    let outSet : Set ℝ := Icc t₁ (t₁ + s₁) ∩ (fun t ↦ starFlow P' t x₀) ⁻¹' (starFunnelR P i)ᶜ
    have hout_ne : outSet.Nonempty := ⟨t₁ + s₁, ⟨by linarith, le_rfl⟩, ht₁s₁_notR⟩
    have hout_bdd : BddBelow outSet := ⟨t₁, fun _ h ↦ h.1.1⟩
    set t₂ := sInf outSet
    have ht₂_ge : t₁ ≤ t₂ := le_csInf hout_ne fun _ h ↦ h.1.1
    have ht₂_le : t₂ ≤ t₁ + s₁ := csInf_le hout_bdd ⟨⟨by linarith, le_rfl⟩, ht₁s₁_notR⟩
    have hstay_before : ∀ t ∈ Ico t₁ t₂, starFlow P' t x₀ ∈ starFunnelR P i := fun t ht ↦ by
      by_contra hnotR
      exact not_lt_of_ge (csInf_le hout_bdd ⟨⟨ht.1, ht.2.le.trans ht₂_le⟩, hnotR⟩) ht.2
    have ht₂_R : starFlow P' t₂ x₀ ∈ starFunnelR P i := by
      rcases eq_or_lt_of_le ht₂_ge with heq | hlt
      · exact heq ▸ hx₁.1
      · suffices ∀ r > 0, ∃ y : sphere (0 : E) 1,
            y ∈ starFunnelR P i ∧ dist (starFlow P' t₂ x₀) y < r from
          (isClosed_starFunnelR P i).closure_subset (Metric.mem_closure_iff.2 fun r hr ↦ by
            obtain ⟨y, hyR, hyd⟩ := this r hr; exact ⟨y, hyR, hyd⟩)
        intro r hr
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hflow_cont.continuousAt r hr
        set t := max t₁ (t₂ - δ / 2)
        have ht_lt : t < t₂ := max_lt hlt (by linarith)
        refine ⟨starFlow P' t x₀, hstay_before t ⟨le_max_left _ _, ht_lt⟩, ?_⟩
        have h1 : |t - t₂| < δ := by
          have hle : t₂ - δ / 2 ≤ t := le_max_right _ _
          have habs : |t - t₂| = -(t - t₂) := abs_of_neg (sub_neg.2 ht_lt)
          linarith
        exact (dist_comm _ _).trans_lt (hδ (Real.dist_eq t t₂ ▸ h1))
    have ht₂_not_out : t₂ ∉ outSet := fun ho ↦ ho.2 ht₂_R
    have ht₂_lt_end : t₂ < t₁ + s₁ := lt_of_le_of_ne ht₂_le fun heq ↦ ht₁s₁_notR (heq ▸ ht₂_R)
    have hstay_Icc : ∀ t ∈ Icc t₁ t₂, starFlow P' t x₀ ∈ starFunnelR P i := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact ht₂_R
      · exact hstay_before t ⟨ht.1, hlt⟩
    set x₂ := starFlow P' t₂ x₀
    have hx₂_M₀ : x₂ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) := hM₀ t₂ (ht₁.trans ht₂_ge)
    have hx₂_not_otherR : ∀ j : ι, j ≠ i → x₂ ∉ starFunnelR P j := fun j hji hx₂Rj ↦
      Set.disjoint_left.1 ((sufficientSeparation_def P).1 hsep j i hji) hx₂Rj ht₂_R
    let K_otherR : Set (sphere (0 : E) 1) := ⋃ j ∈ (Finset.univ.erase i), starFunnelR P j
    have hKotherR_closed : IsClosed K_otherR :=
      isClosed_biUnion_finset fun j _ ↦ isClosed_starFunnelR P j
    have hx₂_not_KotherR : x₂ ∉ K_otherR := by
      simp only [K_otherR, mem_iUnion, Finset.mem_erase]
      rintro ⟨j, ⟨hji, _⟩, hj⟩
      exact hx₂_not_otherR j hji hj
    have hx₂_proj : x₂ ∈ projSet P.xd (starFunnelR P i) := by
      by_contra hnot_proj
      have hR_eq := starFunnelR_eq_of_mem_active hi_act
      have hx₂_eq := hR_eq ▸ ht₂_R
      have hx₂_sep_gt : sphericalSetSep P.xd (dilation P.ε (P.U i)) <
          sphericalSep (x₂ : E) (P.xd : E) :=
        lt_of_le_of_ne hx₂_eq.2 fun heq ↦
          hnot_proj ((mem_projSet_xd_starFunnelR_iff P hi_act).2 ⟨ht₂_R, heq.symm⟩)
      obtain ⟨z, hzD, hx₂_geo⟩ := mem_starGeodesicUnion.1 hx₂_eq.1.1
      have hsep_cont : Continuous fun w : sphere (0 : E) 1 ↦ sphericalSep (w : E) (P.xd : E) :=
        continuous_const.sub
          ((continuous_subtype_val (p := fun x : E ↦ x ∈ sphere (0 : E) 1)).inner continuous_const)
      have hopen_sep : ∀ᶠ (w : sphere (0 : E) 1) in 𝓝 x₂,
          sphericalSetSep P.xd (dilation P.ε (P.U i)) < sphericalSep (w : E) (P.xd : E) :=
        (Continuous.continuousAt hsep_cont).eventually (Ioi_mem_nhds hx₂_sep_gt)
      have hopen_K : ∀ᶠ (w : sphere (0 : E) 1) in 𝓝 x₂, w ∉ K_otherR :=
        hKotherR_closed.isOpen_compl.mem_nhds hx₂_not_KotherR
      have hopen_t : ∀ᶠ t in 𝓝 t₂,
          sphericalSetSep P.xd (dilation P.ε (P.U i)) <
            sphericalSep (starFlow P' t x₀ : E) (P.xd : E) ∧
            starFlow P' t x₀ ∉ K_otherR :=
        hflow_cont.continuousAt.eventually (hopen_sep.and hopen_K)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hopen_t
      have hlt_min : t₂ < min (t₁ + s₁) (t₂ + δ) := lt_min ht₂_lt_end (by linarith)
      obtain ⟨τ, hτ_out, hτ_lt⟩ := exists_lt_of_csInf_lt hout_ne hlt_min
      have ht₂_lt_τ : t₂ < τ := lt_of_le_of_ne (csInf_le hout_bdd hτ_out) fun heq ↦
        ht₂_not_out (heq ▸ hτ_out)
      have hlocal : ∀ u ∈ Icc t₂ τ,
          sphericalSetSep P.xd (dilation P.ε (P.U i)) <
            sphericalSep (starFlow P' u x₀ : E) (P.xd : E) ∧
            starFlow P' u x₀ ∉ K_otherR := fun u hu ↦
        hδ (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
          have : τ < t₂ + δ := lt_of_lt_of_le hτ_lt (min_le_right _ _)
          linarith [hu.2])
      let badMε : Set ℝ := Icc t₂ τ ∩ (fun u ↦ starFlow P' u x₀) ⁻¹'
        (erodedFreeSpace P'.ε (combinedUnsafeSet P'.U))ᶜ
      have hτ_in_R : starFlow P' τ x₀ ∈ starFunnelR P i := by
        by_cases hbad_emp : badMε = ∅
        · have hallMε : ∀ s ∈ Icc 0 (τ - t₂),
              starFlow P' s x₂ ∈ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) := by
            intro s hs
            dsimp only [x₂]; rw [← starFlow_add, add_comm]
            by_contra hnot
            have hmem : t₂ + s ∈ badMε := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hnot⟩
            rw [hbad_emp] at hmem; exact hmem
          have hx₂_ne_xd : x₂ ≠ P.xd := xd_notMem_starFunnelR P i ∘ (· ▸ ht₂_R)
          have hx₂_ne_nxd : x₂ ≠ -P.xd :=
            neg_xd_notMem_starFunnelR_of_mem_active P hi_act ∘ (· ▸ ht₂_R)
          have hτ_geo_x₂ : starFlow P' τ x₀ ∈ geodesicSet x₂ P.xd := by
            have h1 := starFlow_mem_geodesicSet_xd_of_mem_erodedFreeSpace_eps P' hx₂_ne_xd
              hx₂_ne_nxd (sub_nonneg.2 ht₂_lt_τ.le) hallMε ⟨sub_nonneg.2 ht₂_lt_τ.le, le_rfl⟩
            dsimp only [x₂] at h1; rw [← starFlow_add, sub_add_cancel] at h1; exact h1
          have hz_ne_nxd : z ≠ -P.xd := fun h ↦ hi_act (h ▸ hzD)
          have hsub_geo : geodesicSet x₂ P.xd ⊆ geodesicSet P.xd z :=
            geodesicSet_xd_subset_of_mem hz_ne_nxd hx₂_ne_nxd hx₂_geo
          have hτ_M₀ := hM₀ τ (ht₁.trans (ht₂_ge.trans ht₂_lt_τ.le))
          rw [starFunnelR_eq_of_mem_active hi_act]
          refine ⟨⟨mem_starGeodesicUnion.2 ⟨z, hzD, geodesicSet_comm P.xd z ▸ hsub_geo hτ_geo_x₂⟩,
            fun hti ↦ hτ_M₀.1 (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨i, hw⟩) hti)⟩,
            ?_⟩
          exact (hlocal τ ⟨ht₂_lt_τ.le, le_rfl⟩).1.le
        · have hbad_ne : badMε.Nonempty := Set.nonempty_iff_ne_empty.2 hbad_emp
          have hbad_bdd : BddAbove badMε := ⟨τ, fun _ h ↦ h.1.2⟩
          set uLast := sSup badMε
          have hu_ge : t₂ ≤ uLast := hbad_ne.some_mem.1.1.trans (le_csSup hbad_bdd hbad_ne.some_mem)
          have hu_le : uLast ≤ τ := csSup_le hbad_ne fun _ h ↦ h.1.2
          have hu_in_Ni : starFlow P' uLast x₀ ∈ pNeighborhood P'.ε (P'.U i) := by
            have hNi_closed : IsClosed (pNeighborhood P'.ε (P'.U i)) :=
              (isClosed_dilation P'.ε (P'.U i)).inter isOpen_interior.isClosed_compl
            have hbad_sub_Ni : ∀ u ∈ badMε, starFlow P' u x₀ ∈ pNeighborhood P'.ε (P'.U i) := by
              intro u hu
              have huM₀ := hM₀ u (ht₁.trans (ht₂_ge.trans hu.1.1))
              have hu_notMε : starFlow P' u x₀ ∉ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) :=
                hu.2
              rw [mem_erodedFreeSpace, not_and_or] at hu_notMε
              rcases hu_notMε with hwi | hall
              · exact False.elim (huM₀.1 (not_not.1 hwi))
              · push Not at hall; obtain ⟨a, haU, hlt⟩ := hall
                obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
                have huNj : starFlow P' u x₀ ∈ pNeighborhood P'.ε (P'.U j) :=
                  ⟨⟨P'.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩, fun hti ↦
                    huM₀.1 (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
                have hji : j = i := by
                  by_contra hne
                  apply (hlocal u hu.1).2
                  simp only [K_otherR, mem_iUnion, Finset.mem_erase]
                  exact ⟨j, ⟨hne, Finset.mem_univ j⟩, pNeighborhood_subset_starFunnelR P j huNj⟩
                rwa [← hji]
            suffices ∀ r > 0, ∃ y : sphere (0 : E) 1,
                y ∈ pNeighborhood P'.ε (P'.U i) ∧ dist (starFlow P' uLast x₀) y < r from
              hNi_closed.closure_subset (Metric.mem_closure_iff.2 fun r hr ↦ by
                obtain ⟨y, hyN, hyd⟩ := this r hr; exact ⟨y, hyN, hyd⟩)
            intro r hr
            obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.1 hflow_cont.continuousAt r hr
            obtain ⟨b, hb, hb_gt⟩ := exists_lt_of_lt_csSup hbad_ne (sub_lt_self uLast hδ'_pos)
            refine ⟨starFlow P' b x₀, hbad_sub_Ni b hb, ?_⟩
            have h1 : |b - uLast| < δ' := by
              have hle : b ≤ uLast := le_csSup hbad_bdd hb
              have habs : |b - uLast| = -(b - uLast) := abs_of_nonpos (sub_nonpos.2 hle)
              linarith
            exact (dist_comm _ _).trans_lt (hδ' (Real.dist_eq b uLast ▸ h1))
          have hu_in_R : starFlow P' uLast x₀ ∈ starFunnelR P i :=
            pNeighborhood_subset_starFunnelR P' i hu_in_Ni
          rcases eq_or_lt_of_le hu_le with heq | hu_lt_τ
          · exact heq ▸ hu_in_R
          · have hu_Mε : starFlow P' uLast x₀ ∈ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) := by
              by_contra hnot
              have hmem_bad : uLast ∈ badMε := ⟨⟨hu_ge, hu_le⟩, hnot⟩
              have hopen : ∀ᶠ u in 𝓝 uLast,
                  starFlow P' u x₀ ∉ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) :=
                hflow_cont.continuousAt.eventually
                  ((isClosed_erodedFreeSpace_eps P').isOpen_compl.mem_nhds hnot)
              obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.1 hopen
              set u' := min τ (uLast + δ' / 2)
              have hu_lt_u' : uLast < u' := lt_min hu_lt_τ (by linarith)
              have hu'_bad : u' ∈ badMε := ⟨⟨hu_ge.trans hu_lt_u'.le, min_le_left _ _⟩, hδ' (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu_lt_u')]
                have : u' ≤ uLast + δ' / 2 := min_le_right _ _
                linarith)⟩
              exact not_lt_of_ge (le_csSup hbad_bdd hu'_bad) hu_lt_u'
            have hallMε_u : ∀ s ∈ Icc 0 (τ - uLast),
                starFlow P' s (starFlow P' uLast x₀) ∈
                  erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) := by
              intro s hs
              rw [← starFlow_add, add_comm]
              rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
              · simpa only [add_zero] using hu_Mε
              · by_contra hnot
                have hmem_bad : uLast + s ∈ badMε :=
                  ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hnot⟩
                exact not_lt_of_ge (le_csSup hbad_bdd hmem_bad) (by linarith)
            have hu_ne_xd : starFlow P' uLast x₀ ≠ P.xd := xd_notMem_starFunnelR P i ∘ (· ▸ hu_in_R)
            have hu_ne_nxd : starFlow P' uLast x₀ ≠ -P.xd :=
              neg_xd_notMem_starFunnelR_of_mem_active P hi_act ∘ (· ▸ hu_in_R)
            have hτ_geo_u : starFlow P' τ x₀ ∈ geodesicSet (starFlow P' uLast x₀) P.xd := by
              have h1 := starFlow_mem_geodesicSet_xd_of_mem_erodedFreeSpace_eps P' hu_ne_xd
                hu_ne_nxd (sub_nonneg.2 hu_lt_τ.le) hallMε_u ⟨sub_nonneg.2 hu_lt_τ.le, le_rfl⟩
              rw [← starFlow_add, sub_add_cancel] at h1; exact h1
            have hu_R_act := starFunnelR_eq_of_mem_active hi_act ▸ hu_in_R
            obtain ⟨z', hz'D, hu_geo⟩ := mem_starGeodesicUnion.1 hu_R_act.1.1
            have hz'_ne_nxd : z' ≠ -P.xd := fun h ↦ hi_act (h ▸ hz'D)
            have hsub_geo : geodesicSet (starFlow P' uLast x₀) P.xd ⊆ geodesicSet P.xd z' :=
              geodesicSet_xd_subset_of_mem hz'_ne_nxd hu_ne_nxd hu_geo
            have hτ_M₀ := hM₀ τ (ht₁.trans (ht₂_ge.trans ht₂_lt_τ.le))
            rw [starFunnelR_eq_of_mem_active hi_act]
            refine ⟨⟨mem_starGeodesicUnion.2
              ⟨z', hz'D, geodesicSet_comm P.xd z' ▸ hsub_geo hτ_geo_u⟩,
              fun hti ↦ hτ_M₀.1 (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨i, hw⟩) hti)⟩,
              ?_⟩
            exact (hlocal τ ⟨ht₂_lt_τ.le, le_rfl⟩).1.le
      exact hτ_out.2 hτ_in_R
    have hsep' : SufficientSeparation P' :=
      (sufficientSeparation_def P').2 fun j k hjk ↦ (sufficientSeparation_def P).1 hsep j k hjk
    have hx₂_Mε : x₂ ∈ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) :=
      mem_erodedFreeSpace_eps_of_mem_projSet_xd_starFunnelR P' hsep' hi_act hx₂_proj hx₂_M₀
    have hx₂_sep_eq : sphericalSep (x₂ : E) (P.xd : E) =
        sphericalSetSep P.xd (dilation P.ε (P.U i)) :=
      ((mem_projSet_xd_starFunnelR_iff P hi_act).1 hx₂_proj).2
    have hx₂_ne_xd : x₂ ≠ P.xd := xd_notMem_starFunnelR P i ∘ (· ▸ ht₂_R)
    have hx₂_ne_nxd : x₂ ≠ -P.xd := neg_xd_notMem_starFunnelR_of_mem_active P hi_act ∘ (· ▸ ht₂_R)
    let g_rate : sphere (0 : E) 1 → ℝ := fun w ↦
      ⟪(P.xd : E), sphereProj (w : E) (starControl P' w)⟫
    have hg_cont : ContinuousOn g_rate (erodedFreeSpace 0 (combinedUnsafeSet P'.U)) := by
      have hctrl_cont := continuousOn_starControl P'
      intro w hw
      have hval_cont : ContinuousWithinAt (fun z : sphere (0 : E) 1 ↦ (z : E))
          (erodedFreeSpace 0 (combinedUnsafeSet P'.U)) w :=
        continuous_subtype_val.continuousWithinAt
      have h1 : ContinuousWithinAt (fun z : sphere (0 : E) 1 ↦
          (starControl P' z) - ⟪(z : E), starControl P' z⟫ • (z : E))
          (erodedFreeSpace 0 (combinedUnsafeSet P'.U)) w :=
        (hctrl_cont w hw).sub ((hval_cont.inner (hctrl_cont w hw)).smul hval_cont)
      simpa only [g_rate, sphereProj_apply] using continuousWithinAt_const.inner h1
    have hgx₂_pos : 0 < g_rate x₂ := by
      have hctrl : starControl P' x₂ = P.k₁ • (P.xd : E) := by
        classical
        simp only [P', StarControlParams.withKappa_def, starControl_def]; split_ifs with hex
        · set j := Classical.choose hex
          have hsep_eq : sphericalSetSep x₂ (P.U j) = P.ε :=
            le_antisymm (Classical.choose_spec hex).1.2
              (le_csInf ((P.unsafe_nonempty j).image _) fun _ ⟨a, ha, heq_a⟩ ↦
                heq_a ▸ hx₂_Mε.2 a (mem_combinedUnsafeSet.2 ⟨j, ha⟩))
          simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
        · rfl
      have hpx₂_ne : sphereProj (x₂ : E) (P.xd : E) ≠ 0 := fun h0 ↦ by
        obtain ⟨c, hc⟩ := (sphereProj_apply_eq_zero_iff x₂.2 (P.xd : E)).1 h0
        have hn := norm_eq_of_mem_sphere P.xd
        rw [hc, norm_smul, norm_eq_of_mem_sphere x₂, mul_one, Real.norm_eq_abs] at hn
        rcases abs_eq zero_le_one |>.1 hn with rfl | rfl
        · exact hx₂_ne_xd (Subtype.ext (by simpa using hc.symm))
        · exact hx₂_ne_nxd (Subtype.ext (by simp [hc, coe_neg_sphere]))
      have horth_x₂ : ⟪(x₂ : E), sphereProj (x₂ : E) (P.xd : E)⟫ = 0 := by
        rw [real_inner_comm]
        exact inner_sphereProj_self_of_mem x₂.2 (P.xd : E)
      have hinner_proj : ⟪(P.xd : E), sphereProj (x₂ : E) (P.xd : E)⟫ =
          ‖sphereProj (x₂ : E) (P.xd : E)‖ ^ 2 := by
        calc ⟪(P.xd : E), sphereProj (x₂ : E) (P.xd : E)⟫
            = ⟪sphereProj (x₂ : E) (P.xd : E) + ⟪(x₂ : E), (P.xd : E)⟫ • (x₂ : E),
                sphereProj (x₂ : E) (P.xd : E)⟫ := by simp [sphereProj_apply]
          _ = ‖sphereProj (x₂ : E) (P.xd : E)‖ ^ 2 := by
              rw [inner_add_left, real_inner_smul_left, horth_x₂, mul_zero, add_zero,
                real_inner_self_eq_norm_sq]
      have hval : g_rate x₂ = P.k₁ * ‖sphereProj (x₂ : E) (P.xd : E)‖ ^ 2 := by
        dsimp only [g_rate]
        rw [hctrl, map_smul, real_inner_smul_right, hinner_proj]
      rw [hval]
      exact mul_pos P.hk₁ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hpx₂_ne))
    have hcont_t : ContinuousWithinAt (fun t : ℝ ↦ g_rate (starFlow P' t x₀)) (Ici t₂) t₂ :=
      ContinuousWithinAt.comp (g := g_rate) (f := fun t : ℝ ↦ starFlow P' t x₀)
        (hg_cont x₂ hx₂_M₀) hflow_cont.continuousAt.continuousWithinAt
        (fun t ht ↦ hM₀ t (ht₁.trans (ht₂_ge.trans ht)))
    obtain ⟨γ, hγ_pos, hγ⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hcont_t.eventually (Ioi_mem_nhds hgx₂_pos)))
    refine ⟨t₂, ht₂_ge, γ / 2, half_pos hγ_pos, hx₂_proj, hstay_Icc, fun t ht ↦ ?_⟩
    refine ⟨hM₀ t (ht₁.trans (ht₂_ge.trans ht.1.le)), fun htR ↦ ?_⟩
    have ht_sep_ge : sphericalSetSep P.xd (dilation P.ε (P.U i)) ≤
        sphericalSep (starFlow P' t x₀ : E) (P.xd : E) := by
      have h1 := starFunnelR_eq_of_mem_active hi_act ▸ htR
      exact h1.2
    have hderiv_sep : ∀ s ≥ 0,
        HasDerivAt (fun τ ↦ sphericalSep (starFlow P' τ x₀ : E) (P.xd : E))
          (-g_rate (starFlow P' s x₀)) s := fun s hs ↦ by
      have hd_flow := hasDerivAt_coe_starFlow P' hx₀ hs
      have hd_inner := (innerSL ℝ (P.xd : E)).hasFDerivAt.comp_hasDerivAt s hd_flow
      change HasDerivAt (fun τ ↦ ⟪(P.xd : E), (starFlow P' τ x₀ : E)⟫)
        ⟪(P.xd : E), sphereProj (starFlow P' s x₀ : E)
          (starControl P' (starFlow P' s x₀))⟫ s at hd_inner
      have hd_sub := (hasDerivAt_const s (1 : ℝ)).sub hd_inner
      convert hd_sub using 1
      · ext τ; simp [real_inner_comm]
      · simp only [g_rate]; ring
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc t₂ t)
      (fun s hs ↦ (hderiv_sep s (ht₁.trans (ht₂_ge.trans hs.1))).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hderiv_sep s (ht₁.trans (ht₂_ge.trans hs.1.le))).deriv]
        have hs_pos : 0 < g_rate (starFlow P' s x₀) := hγ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
          linarith [hs.2, ht.2, half_lt_self hγ_pos]) hs.1.le
        linarith)
    have hlt_sep := hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    change sphericalSep (starFlow P' t x₀ : E) (P.xd : E) <
      sphericalSep (x₂ : E) (P.xd : E) at hlt_sep
    linarith
  · have hsep' : SufficientSeparation P' :=
      (sufficientSeparation_def P').2 fun j k hjk ↦ (sufficientSeparation_def P).1 hsep j k hjk
    exact ⟨t₁ + s₁, by linarith, ⟨hM₀ (t₁ + s₁) (by linarith), ht₁s₁_notR⟩,
      starFlow_stays_outside_funnel_of_mem_free_diff P' hsep' hi_inact hx₀
        (by linarith) ⟨hM₀ (t₁ + s₁) (by linarith), ht₁s₁_notR⟩⟩

/-- **Radial-separation non-increase across a funnel (`main.tex`, Appendix A.9)**: if a trajectory
enters `R_i` at `y₁ ∈ R_i` and exits through `y₂ ∈ P(x_d, R_i)`, then
`d_s(y₂, x_d) ≤ d_s(y₁, x_d)`. -/
theorem star_radialSep_exit_le_entry (P : StarControlParams E ι) {i : ι}
    {y₁ y₂ : sphere (0 : E) 1} (hy₁ : y₁ ∈ starFunnelR P i)
    (hy₂ : y₂ ∈ projSet P.xd (starFunnelR P i)) :
    sphericalSep (y₂ : E) (P.xd : E) ≤ sphericalSep (y₁ : E) (P.xd : E) := by
  have h1 := ((mem_projSet).1 hy₂).2
  have h2 := sphericalSetSep_le_of_mem (x := P.xd) hy₁
  rw [sphericalSep_comm (y₂ : E), sphericalSep_comm (y₁ : E)]
  linarith

/-- **Strict radial-separation decrease between consecutive funnels (`main.tex`, Appendix A.9)**:
if a closed-loop trajectory leaves `R_i` at `t₂ ≥ 0` (`x(t₂) ∈ M_0 \ R_i`), remains in `M_0 \ R`
on `(t₂, t₃)`, and enters a distinct funnel `R_j` (`j ≠ i`) at `t₃ > t₂`, then
`d_s(x(t₃), x_d) < d_s(x(t₂), x_d)`. -/
theorem star_radialSep_strictly_decreases_between_funnels [CompleteSpace E]
    (P : StarControlParams E ι) {i j : ι}
    {x₀ : sphere (0 : E) 1} {t₂ t₃ : ℝ} (_ht₂ : 0 ≤ t₂) (hlt : t₂ < t₃)
    (_hx₂ : starFlow P t₂ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i)
    (hx₃ : starFlow P t₃ x₀ ∈ starFunnelR P j)
    (hbetween : ∀ t ∈ Ioo t₂ t₃,
      starFlow P t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelUnion P) :
    sphericalSep (starFlow P t₃ x₀ : E) (P.xd : E) <
      sphericalSep (starFlow P t₂ x₀ : E) (P.xd : E) := by
  have hflow_cont : Continuous (fun t : ℝ ↦ starFlow P t x₀) :=
    (continuous_starFlow P).comp (continuous_id.prodMk continuous_const)
  have hMε_open : ∀ t ∈ Ioo t₂ t₃,
      starFlow P t x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
    intro t ht
    by_contra hnot
    have htM₀ := (hbetween t ht).1
    rw [mem_erodedFreeSpace, not_and_or] at hnot
    rcases hnot with hti | hall
    · exact htM₀.1 (not_not.1 hti)
    · push Not at hall; obtain ⟨a, haU, hlt_a⟩ := hall
      obtain ⟨k, hk⟩ := mem_combinedUnsafeSet.1 haU
      have htNk : starFlow P t x₀ ∈ pNeighborhood P.ε (P.U k) :=
        ⟨⟨P.unsafe_nonempty k, (sphericalSetSep_le_of_mem hk).trans hlt_a.le⟩, fun hti ↦
          htM₀.1 (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨k, hw⟩) hti)⟩
      exact (hbetween t ht).2 (mem_starFunnelUnion.2 ⟨k, pNeighborhood_subset_starFunnelR P k htNk⟩)
  have hMε_Icc : ∀ t ∈ Icc t₂ t₃,
      starFlow P t x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
    intro t ht
    rw [← (isClosed_erodedFreeSpace_eps P).closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hflow_cont.continuousAt r hr
    have hsub : (Metric.ball t δ ∩ Ioo t₂ t₃).Nonempty := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · refine ⟨min ((t₂ + t₃) / 2) (t₂ + δ / 2), ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 (by
            have h1 : t₂ < (t₂ + t₃) / 2 := by linarith
            have h2 : t₂ < t₂ + δ / 2 := by linarith
            exact lt_min h1 h2))]
          have : min ((t₂ + t₃) / 2) (t₂ + δ / 2) ≤ t₂ + δ / 2 := min_le_right _ _
          linarith
        · exact lt_min (by linarith) (by linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · refine ⟨max ((t₂ + t) / 2) (t - δ / 2), ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by
            have h1 : (t₂ + t) / 2 < t := by linarith
            have h2 : t - δ / 2 < t := by linarith
            linarith [max_lt h1 h2])]
          have : t - δ / 2 ≤ max ((t₂ + t) / 2) (t - δ / 2) := le_max_right _ _
          linarith
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · exact (max_lt (by linarith) (by linarith)).trans_le ht.2
    obtain ⟨u, hu_ball, hu_ioo⟩ := hsub
    exact ⟨starFlow P u x₀, hMε_open u hu_ioo, by rw [dist_comm]; exact hδ hu_ball⟩
  have hallMε_rel : ∀ s ∈ Icc 0 (t₃ - t₂),
      starFlow P s (starFlow P t₂ x₀) ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
    intro s hs
    rw [← starFlow_add, add_comm]
    exact hMε_Icc (t₂ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hx₂_ne_xd : starFlow P t₂ x₀ ≠ P.xd := fun h ↦ by
    have h1 : starFlow P t₃ x₀ = P.xd := by
      have h2 := congrArg (starFlow P (t₃ - t₂)) h
      rw [← starFlow_add, add_comm, add_sub_cancel, starFlow_xd] at h2
      exact h2
    exact xd_notMem_starFunnelR P j (h1 ▸ hx₃)
  have hx₂_ne_nxd : starFlow P t₂ x₀ ≠ -P.xd := fun h ↦ by
    have hnxd_M₀ : -P.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
      have h1 := hMε_Icc t₂ ⟨le_rfl, hlt.le⟩
      rw [h] at h1
      exact ⟨h1.1, fun a ha ↦ P.hε_pos.le.trans (h1.2 a ha)⟩
    have hfix : ∀ s ∈ Icc 0 (t₃ - t₂), starFlow P s (-P.xd) = -P.xd := fun s hs ↦ by
      refine (starFlow_unique_on_Icc P (sub_nonneg.2 hlt.le) (y := fun _ ↦ -P.xd) rfl
        (fun _ _ ↦ hnxd_M₀) (fun τ _ ↦ ?_) s hs).symm
      have hctrl : starControl P (-P.xd) = P.k₁ • (P.xd : E) := by
        classical simp only [starControl_def]; split_ifs with hex
        · set k := Classical.choose hex
          have hk_mem := Classical.choose_spec hex
          have hsep_eq : sphericalSetSep (-P.xd) (P.U k) = P.ε :=
            le_antisymm hk_mem.1.2 (le_csInf ((P.unsafe_nonempty k).image _) fun _ ⟨a, ha, heq_a⟩ ↦
              heq_a ▸ (h ▸ hMε_Icc t₂ ⟨le_rfl, hlt.le⟩).2 a (mem_combinedUnsafeSet.2 ⟨k, ha⟩))
          simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
        · rfl
      have hproj_neg : sphereProj (-(P.xd : E)) = sphereProj (P.xd : E) := by
        ext v; simp [sphereProj_apply]
      rw [hctrl, coe_neg_sphere, hproj_neg, map_smul, sphereProj_self_of_mem P.xd.2, smul_zero]
      exact hasDerivAt_const τ (-P.xd : E)
    have hmid_eq : starFlow P ((t₂ + t₃) / 2) x₀ = -P.xd := by
      have h1 : starFlow P ((t₂ + t₃) / 2) x₀ =
          starFlow P ((t₃ - t₂) / 2) (starFlow P t₂ x₀) := by
        rw [← starFlow_add, add_comm]
        congr 1; ring
      rw [h1, h, hfix ((t₃ - t₂) / 2) ⟨by linarith, by linarith⟩]
    have ht₃_eq : starFlow P t₃ x₀ = -P.xd := by
      have h1 : starFlow P t₃ x₀ = starFlow P (t₃ - t₂) (starFlow P t₂ x₀) := by
        rw [← starFlow_add, add_comm, add_sub_cancel]
      rw [h1, h, hfix (t₃ - t₂) ⟨sub_nonneg.2 hlt.le, le_rfl⟩]
    exact (hbetween ((t₂ + t₃) / 2) ⟨by linarith, by linarith⟩).2
      (mem_starFunnelUnion.2 ⟨j, hmid_eq ▸ ht₃_eq.symm ▸ hx₃⟩)
  have hanti := star_radialSep_strictAntiOn_erodedFreeSpace_eps P hx₂_ne_xd hx₂_ne_nxd
    (sub_nonneg.2 hlt.le) hallMε_rel ⟨le_rfl, sub_nonneg.2 hlt.le⟩
    ⟨sub_nonneg.2 hlt.le, le_rfl⟩ (sub_pos.2 hlt)
  rw [starFlow_zero, ← starFlow_add, add_comm, add_sub_cancel] at hanti
  exact hanti

end FunnelLemma8

end

end Papers.arxiv_2509_02487
